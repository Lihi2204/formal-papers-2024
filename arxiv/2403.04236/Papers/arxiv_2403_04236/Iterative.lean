module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Li, Hui Lan, Vasilis Syrgkanis,
   Mengdi Wang, Masatoshi Uehara, "Regularized DeepIV with Model Selection", arXiv:2403.04236
   (v1), https://arxiv.org/abs/2403.04236v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_04236.DensityEstimation
public import Papers.arxiv_2403_04236.DensityEstimationChi2
public import Papers.arxiv_2403_04236.StageTwoBounds

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Iterative Regularized DeepIV: Bias, Quadratic Recursion, and End-to-End Rates
Finite-sample convergence theory for iterative Regularized DeepIV (RDIV) under conditional MLE and
$\chi^2$-MLE Stage-1 density estimators from Section 9, Appendix B.3, Appendix F, and Appendix H of
Li, Lan, Syrgkanis, Wang, and Uehara (`arXiv:2403.04236v1`).
## Main declarations and source correspondence
Corresponds to `Sections/{method,appdx}.tex`:
- **Iterated Tikhonov bias (Lemma 31)**: `iterated_tikhonov_bias`.
- **Difference class & algebraic recursion helpers**: `fnDiffClass` (`_def`, `mem_fnDiffClass_iff`),
  `hasCountablePointwiseDense_fnDiffClass`, `isCriticalRadius_fnDiffClass_of_convex`,
  `iter_penalty_cross_eq`, `unroll_geometric_recursion`, `IsEmpIterTikhonovSeq.mem`.
- **Iterated Stage-2 quadratic recursion (Lemma 23)**:
  `iterQuadConst` (`_def`), `iterated_quadratic_recursion`.
- **Iterative RDIV with conditional MLE (Theorem 14)**:
  `iterMleConst` (`_def`), `iterated_rdiv_mle_rate`, `iterated_rdiv_mle_tuned_rate`,
  `iterated_rdiv_mle_tuned_rate_of_le_two_mul`.
- **Iterative RDIV with $\chi^2$-MLE (Theorem 19 & Remark 20)**:
  `iterChi2Const` (`_def`), `iterated_rdiv_chi2MLE_rate`, `iterated_rdiv_chi2MLE_tuned_rate`,
  `iterated_rdiv_chi2MLE_tuned_rate_of_le_two_mul`.
## Formalization notes
1. Theorem 19 in `arXiv:2403.04236v1` prints the unsquared $L_2$ norm on the left-hand side
   while the proof in Appendix F (`Sections/appdx.tex:462`) proves the squared-norm bound
   $\|\hat h_M - h_0\|_2^2 \le O(16^{2M} \delta_n^{2\min(\beta,2M)/(2+(2-\gamma)\min(\beta,2M))})$.
   The formalization proves the exact squared-norm inequality established by the proof. See
   `Papers/arxiv_2403_04236/README.md`.
2. End-to-end two-stage theorems assume joint measurability `hgHat_meas` of the Stage-1 estimator
   `gHat`, establishing both `1 - tail ≤ P.real G` and `P.real Gᶜ ≤ tail` directly.
-/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
namespace Papers.arxiv_2403_04236
/-! ### 1. Iterated Tikhonov Bias and Algebraic Recursion Helpers -/
section IteratedBiasAndAlgebra
/-- Unconstrained `m`-step iterated Tikhonov bias bounds in `L²(PX)` and prediction `L²(PZ)`. -/
theorem iterated_tikhonov_bias {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
    {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {α β : ℝ}
    {h₀ w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)} (m : ℕ) (hα : 0 < α) (hβ : 0 ≤ β)
    (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β h₀ w₀) :
    let T := condExpOp μX PZ g₀ hg₀; let hStar := ContinuousLinearMap.iteratedTikhonovSeq T α h₀ m
    ‖hStar - h₀‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min β (2 * (m : ℝ)) ∧
      ‖T (hStar - h₀)‖ ^ 2 ≤ ‖w₀‖ ^ 2 * α ^ min (β + 1) (2 * (m : ℝ)) := by
  intro T hStar; have hT := norm_condExpOp_le_one μX PZ g₀ hg₀
  exact ⟨ContinuousLinearMap.norm_iteratedTikhonovSeq_sub_sq_le T m hα hβ hT hsrc,
    ContinuousLinearMap.norm_apply_iteratedTikhonovSeq_sub_sq_le T m hα hβ hT hsrc⟩
/-- Every iterate of an empirical iterated Tikhonov sequence belongs to `ℋ` when `0 ∈ ℋ`. -/
theorem IsEmpIterTikhonovSeq.mem {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] {μX : Measure 𝒳} {n : ℕ}
    {ω : Fin n → 𝒳 × ℝ × 𝒵} {α : ℝ} {g : 𝒳 → 𝒵 → ℝ} {ℋ : Set (𝒳 → ℝ)} {hHat : ℕ → 𝒳 → ℝ}
    (hseq : IsEmpIterTikhonovSeq μX ω α g ℋ hHat) (h0 : (0 : 𝒳 → ℝ) ∈ ℋ) (j : ℕ) :
    hHat j ∈ ℋ := by cases j with | zero => simpa [hseq.1] using h0 | succ m => exact (hseq.2 m).1
/-- Exact Hilbert-space polarization identity for the iterative penalty cross term `I₁`. -/
theorem iter_penalty_cross_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : H) :
    (‖b - c‖ ^ 2 - ‖a - c‖ ^ 2) + (‖a - d‖ ^ 2 - ‖b - d‖ ^ 2) = 2 * ⟪a - b, c - d⟫_ℝ := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
    inner_sub_left, inner_sub_right, inner_sub_right]; ring
/-- Geometric recursion unroller: if `a 0 = 0` and `a (k + 1) ≤ B + q * a k` for all `k < M`
with `0 ≤ B` and `2 ≤ q`, then `a M ≤ q ^ M * B`. -/
theorem unroll_geometric_recursion {a : ℕ → ℝ} {M : ℕ} {B q : ℝ}
    (ha0 : a 0 = 0) (hB : 0 ≤ B) (hq : 2 ≤ q) (hstep : ∀ k < M, a (k + 1) ≤ B + q * a k) :
    a M ≤ q ^ M * B := by
  have hq1 : 0 < q - 1 := by linarith
  have hq_nn : 0 ≤ q := by linarith
  have hind : ∀ m ≤ M, a m ≤ ((q ^ m - 1) / (q - 1)) * B := fun m hm ↦ by
    induction m with
    | zero => simp [ha0]
    | succ k ih =>
      have hk : k < M := Nat.lt_of_succ_le hm
      refine (hstep k hk).trans ((add_le_add_right
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk)) hq_nn) B).trans_eq ?_)
      field_simp [hq1.ne']; ring
  refine (hind M le_rfl).trans (mul_le_mul_of_nonneg_right ?_ hB)
  rw [div_le_iff₀ hq1]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ q by linarith) (n := M)]
end IteratedBiasAndAlgebra
/-! ### 2. Difference Function Class and Convex Critical-Radius Bound -/
section DiffClass
variable {𝒳 : Type*}
/-- Pairwise difference class `ℋ - ℋ = { x ↦ h₁ x - h₂ x | h₁, h₂ ∈ ℋ }`. -/
def fnDiffClass (ℋ : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  { d | ∃ h₁ ∈ ℋ, ∃ h₂ ∈ ℋ, d = fun x ↦ h₁ x - h₂ x }
/-- Definitional formula for `fnDiffClass`. -/
theorem fnDiffClass_def (ℋ : Set (𝒳 → ℝ)) : fnDiffClass ℋ =
    { d | ∃ h₁ ∈ ℋ, ∃ h₂ ∈ ℋ, d = fun x ↦ h₁ x - h₂ x } := by rfl
/-- Membership characterization for `fnDiffClass`. -/
@[grind =] theorem mem_fnDiffClass_iff {ℋ : Set (𝒳 → ℝ)} {d : 𝒳 → ℝ} :
    d ∈ fnDiffClass ℋ ↔ ∃ h₁ ∈ ℋ, ∃ h₂ ∈ ℋ, d = fun x ↦ h₁ x - h₂ x := by rfl
/-- `fnDiffClass` preserves `HasCountablePointwiseDense`. -/
theorem hasCountablePointwiseDense_fnDiffClass {ℋ : Set (𝒳 → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) : HasCountablePointwiseDense (fnDiffClass ℋ) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun p : (𝒳 → ℝ) × (𝒳 → ℝ) ↦ fun x ↦ p.1 x - p.2 x) '' (𝒟 ×ˢ 𝒟),
    by rintro _ ⟨⟨h₁, h₂⟩, ⟨hh₁, hh₂⟩, rfl⟩; exact ⟨h₁, hsub hh₁, h₂, hsub hh₂, rfl⟩,
    (hcnt.prod hcnt).image _, ?_⟩
  rintro _ ⟨h₁, hh₁, h₂, hh₂, rfl⟩
  obtain ⟨u₁, hu₁, hu₁_lim⟩ := hlim h₁ hh₁; obtain ⟨u₂, hu₂, hu₂_lim⟩ := hlim h₂ hh₂
  exact ⟨fun k x ↦ u₁ k x - u₂ k x, fun k ↦ ⟨(u₁ k, u₂ k), ⟨hu₁ k, hu₂ k⟩, rfl⟩,
    fun x ↦ (hu₁_lim x).sub (hu₂_lim x)⟩
/-- For convex bounded measurable `ℋ`, `2 * δ` is a critical radius of `fnDiffClass ℋ`. -/
theorem isCriticalRadius_fnDiffClass_of_convex [MeasurableSpace 𝒳] (PX : Measure 𝒳)
    [IsProbabilityMeasure PX] {n : ℕ} {ℋ : Set (𝒳 → ℝ)} {B δ : ℝ} (hconv : Convex ℝ ℋ)
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h) (hB : 0 ≤ B)
    (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ B) (hcrit : IsCriticalRadius PX n ℋ δ) :
    IsCriticalRadius PX n (fnDiffClass ℋ) (2 * δ) := by
  have hδ := hcrit.1; refine ⟨by linarith, ?_⟩
  let S₁ : Set (𝒳 → ℝ) := { f ∈ symmStarHull (fnDiffClass ℋ) | l2Norm PX f ≤ 2 * δ }
  let S₀ : Set (𝒳 → ℝ) := { g ∈ symmStarHull ℋ | l2Norm PX g ≤ δ }
  have hsub : S₁ ⊆ ((2 : ℝ) • ·) '' S₀ := by
    rintro f ⟨hf_mem, hf_l2⟩
    obtain ⟨γ, hγ, d₁, hd₁, d₂, hd₂, rfl⟩ := mem_symmStarHull_iff.mp hf_mem
    obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_fnDiffClass_iff.mp hd₁
    obtain ⟨h₃, hh₃, h₄, hh₄, rfl⟩ := mem_fnDiffClass_iff.mp hd₂
    let g : 𝒳 → ℝ := fun x ↦ γ * (((1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₄) x -
      ((1 / 2 : ℝ) • h₂ + (1 / 2 : ℝ) • h₃) x)
    have hg_eq : (2 : ℝ) • g = fun x ↦ γ * ((h₁ x - h₂ x) - (h₃ x - h₄ x)) := by
      ext x; simp only [g, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have h2 : l2Norm PX ((2 : ℝ) • g) = 2 * l2Norm PX g := by
      rw [l2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ⟨g, ⟨mem_symmStarHull_iff.mpr ⟨γ, hγ, _, hconv hh₁ hh₄ (by norm_num) (by norm_num)
      (by norm_num), _, hconv hh₂ hh₃ (by norm_num) (by norm_num) (by norm_num), rfl⟩,
      by rw [hg_eq] at h2; linarith⟩, hg_eq⟩
  have hdiff_m : ∀ d ∈ fnDiffClass ℋ, Measurable d := by
    rintro _ ⟨h₁, hh₁, h₂, hh₂, rfl⟩; exact (hmeas h₁ hh₁).sub (hmeas h₂ hh₂)
  have hdiff_b : ∀ d ∈ fnDiffClass ℋ, ∀ x, |d x| ≤ 2 * B := fun _ ⟨h₁, hh₁, h₂, hh₂, hEq⟩ x ↦ by
    subst hEq; linarith [abs_sub (h₁ x) (h₂ x), hbdd h₁ hh₁ x, hbdd h₂ hh₂ x]
  have hint_of : ∀ {𝒢 : Set (𝒳 → ℝ)} {M r : ℝ}, 0 ≤ M → 0 < r → HasCountablePointwiseDense 𝒢 →
      (∀ g ∈ 𝒢, Measurable g) → (∀ g ∈ 𝒢, ∀ x, |g x| ≤ M) →
      Integrable (absEmpiricalRademacherComplexity { f ∈ symmStarHull 𝒢 | l2Norm PX f ≤ r } :
        (Fin n → 𝒳) → ℝ) (Measure.pi fun _ : Fin n ↦ PX) := fun {𝒢 M r} hM hr hsp hmG hbG ↦ by
    obtain ⟨𝒟, hsubD, hcntD, hlimD⟩ := hasCountablePointwiseDense_l2Ball_of_starShaped PX
      (B := 2 * M) (r := r) (fun _ hγ _ hf ↦ smul_mem_symmStarHull hγ hf)
      (hasCountablePointwiseDense_symmStarHull hsp)
      (fun _ hf ↦ measurable_of_mem_symmStarHull hmG hf)
      (fun _ hf x ↦ abs_le_of_mem_symmStarHull hbG hf x) hr
    exact (integrable_absEmpiricalRademacherComplexity_of_bdd PX hcntD
      (fun g hg ↦ measurable_of_mem_symmStarHull hmG (hsubD hg).1) (by positivity)
      (fun g hg x ↦ abs_le_of_mem_symmStarHull hbG (hsubD hg).1 x)).congr (ae_of_all _ fun x ↦
      (absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsubD
        (fun g hg z ↦ abs_le_of_mem_symmStarHull hbG hg.1 z) hlimD x).symm)
  have hpop : absPopulationRademacherComplexity (Fin n) PX S₁ ≤
      2 * absPopulationRademacherComplexity (Fin n) PX S₀ := by
    rw [absPopulationRademacherComplexity_def, absPopulationRademacherComplexity_def,
      ← integral_const_mul]
    refine integral_mono (hint_of (by positivity) (by linarith)
      (hasCountablePointwiseDense_fnDiffClass hsep) hdiff_m hdiff_b)
      ((hint_of hB hδ hsep hmeas hbdd).const_mul 2) fun x ↦ ?_
    refine (absEmpiricalRademacherComplexity_mono hsub ⟨4 * B, ?_⟩).trans_eq
      ((absEmpiricalRademacherComplexity_smul _ _ _).trans (by rw [abs_of_pos (by norm_num)]))
    rintro _ ⟨g, hg, rfl⟩ i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_le_of_mem_symmStarHull hbdd hg.1 (x i)]
  have hrad := hcrit.2; nlinarith [sq_nonneg δ]
end DiffClass
/-! ### 3. Iterated Stage-2 Quadratic Recursion -/
section ClipAndLip
private def clipIter (B u : ℝ) : ℝ := max (-B) (min B u)
private lemma measurable_clipIter (B : ℝ) : Measurable (clipIter B) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable
private lemma abs_clipIter_le {B : ℝ} (hB : 0 ≤ B) (u : ℝ) : |clipIter B u| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma clipIter_eq_self {B u : ℝ} (hu : |u| ≤ B) : clipIter B u = u := by
  have h := abs_le.mp hu; simp [clipIter, min_eq_right h.2, max_eq_right h.1]
private lemma abs_sub_clipIter_sq_sub_le {A B : ℝ} (hB : 0 ≤ B) {a : ℝ} (ha : |a| ≤ A) (u v : ℝ) :
    |(a - clipIter B u) ^ 2 - (a - clipIter B v) ^ 2| ≤ 2 * (A + B) * |u - v| := by
  have hlip : |clipIter B u - clipIter B v| ≤ |u - v| := by
    have h1 : ∀ c x y : ℝ, min c x - min c y ≤ |x - y| := fun c x y ↦ by
      rcases le_total c y with h | h
      · rw [min_eq_left h]; linarith [min_le_left c x, abs_nonneg (x - y)]
      · rw [min_eq_right h]; linarith [min_le_right c x, le_abs_self (x - y)]
    have h2 : ∀ c x y : ℝ, max c x - max c y ≤ |x - y| := fun c x y ↦ by
      rcases le_total c x with h | h
      · rw [max_eq_right h]; linarith [le_max_right c y, le_abs_self (x - y)]
      · rw [max_eq_left h]; linarith [le_max_left c y, abs_nonneg (x - y)]
    exact (abs_le.mpr ⟨by linarith [h2 (-B) (min B v) (min B u), abs_sub_comm (min B u) (min B v)],
      h2 (-B) _ _⟩).trans (abs_le.mpr ⟨by linarith [h1 B v u, abs_sub_comm u v], h1 B u v⟩)
  rw [show (a - clipIter B u) ^ 2 - (a - clipIter B v) ^ 2 =
      (clipIter B v - clipIter B u) * (2 * a - clipIter B u - clipIter B v) by ring,
    abs_mul, abs_sub_comm, mul_comm (2 * (A + B))]
  have h1 := abs_le.mp ha; have h2 := abs_le.mp (abs_clipIter_le hB u)
  have h3 := abs_le.mp (abs_clipIter_le hB v)
  exact mul_le_mul hlip (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (abs_nonneg _)
end ClipAndLip
section IteratedQuadraticRecursion
variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
/-- Explicit polynomial constant multiplying `δ_H ^ 2` in the iterated Stage-2 recursion. -/
def iterQuadConst (C_Y C_H : ℝ) : ℝ := 64 * C_Y + 736 * C_H + 41984 * C_H ^ 2
/-- Definitional formula for `iterQuadConst`. -/
theorem iterQuadConst_def (C_Y C_H : ℝ) : iterQuadConst C_Y C_H =
    64 * C_Y + 736 * C_H + 41984 * C_H ^ 2 := by rfl
private lemma map_liftXZ_eq (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX]
    [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {ψ : 𝒵 → ℝ}
    (hψ : Measurable ψ) :
    let PXYZ := (jointXZMeasure μX PZ g₀).map (fun p : 𝒳 × 𝒵 ↦ (p.1, ψ p.2, p.2))
    IsProbabilityMeasure PXYZ ∧ PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ ∧
      PXYZ.map (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.1, ω.2.2)) = jointXZMeasure μX PZ g₀ ∧
      ∀ᵐ ω ∂PXYZ, ω.2.1 = ψ ω.2.2 := by
  have := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  have hφ : Measurable (fun p : 𝒳 × 𝒵 ↦ (p.1, ψ p.2, p.2)) :=
    measurable_fst.prodMk ((hψ.comp measurable_snd).prodMk measurable_snd)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance,
    by rw [marginalXMeasure_def]; exact Measure.map_map measurable_fst hφ,
    (Measure.map_map (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hφ).trans
      Measure.map_id,
    (ae_map_iff hφ.aemeasurable (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (hψ.comp (measurable_snd.comp measurable_snd)))).mpr (ae_of_all _ fun _ ↦ rfl)⟩
private lemma norm_sq_toLpX_sub (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX]
    [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {h₁ h₂ : 𝒳 → ℝ}
    {C : ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hb₁ : ∀ x, |h₁ x| ≤ C)
    (hb₂ : ∀ x, |h₂ x| ≤ C) : ‖toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂‖ ^ 2 =
      ∫ x, (h₁ x - h₂ x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := by
  have := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  let PXYZ := (jointXZMeasure μX PZ g₀).map (fun p : 𝒳 × 𝒵 ↦ (p.1, (0 : ℝ), p.2))
  obtain ⟨hPXYZ, hpx, hjoint, h_ae⟩ := map_liftXZ_eq μX PZ hg₀ (ψ := 0) measurable_zero
  have hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ (0 : ℝ) := h_ae.mono fun ω hω ↦ by simp [hω]
  have hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) le_rfl hY_bdd := by
    refine ⟨0, ?_⟩; rw [map_zero]; symm
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_condExpY]
    exact integral_eq_zero_of_ae (h_ae.mono fun ω hω ↦ by change ω.2.1 * _ = 0; simp [hω])
  have hb0 : ∀ x, |(0 : 𝒳 → ℝ) x| ≤ C :=
    fun x ↦ le_trans (by simp) (le_trans (abs_nonneg (h₁ x)) (hb₁ x))
  have hu0 : toLpX μX PZ hg₀ measurable_zero hb0 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_toLpX]; simp
  have h1 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint le_rfl hY_bdd hex
    1 hh₂ hh₁ measurable_zero hb₂ hb₁ hb0
  have h0 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint le_rfl hY_bdd hex
    0 hh₂ hh₁ measurable_zero hb₂ hb₁ hb0
  simp only [ContinuousLinearMap.tikhonovResidualObj_apply, hu0, zero_sub, norm_neg,
    one_mul, zero_mul, add_zero] at h1 h0
  have hdiff : ∀ {f : 𝒳 → ℝ}, Measurable f → (∀ x, |f x| ≤ C) →
      popTikhonovRisk μX PXYZ 1 g₀ h₂ f - popTikhonovRisk μX PXYZ 0 g₀ h₂ f =
        ∫ x, (f x - h₂ x) ^ 2 ∂(marginalXMeasure μX PZ g₀) := fun {f} hf hfb ↦ by
    have hint1 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (ω.2.1 - condExpFn μX g₀ f ω.2.2) ^ 2) PXYZ :=
      Integrable.of_bound (((measurable_fst.comp measurable_snd).sub ((measurable_condExpFn μX hg₀
        hf).comp (measurable_snd.comp measurable_snd))).pow_const 2).aestronglyMeasurable
        (C ^ 2) (hY_bdd.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            linarith [abs_sub ω.2.1 (condExpFn μX g₀ f ω.2.2), hω,
              abs_condExpFn_le μX hg₀ hf hfb ω.2.2]) 2)
    have hint2 : Integrable (fun ω : 𝒳 × ℝ × 𝒵 ↦ (f ω.1 - h₂ ω.1) ^ 2) PXYZ :=
      Integrable.of_bound (((hf.sub hh₂).pow_const 2).comp measurable_fst).aestronglyMeasurable
        ((2 * C) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by linarith [abs_sub (f ω.1) (h₂ ω.1), hfb ω.1, hb₂ ω.1]) 2)
    simp only [popTikhonovRisk_def, one_mul, zero_mul, add_zero]
    rw [integral_add hint1 hint2, add_sub_cancel_left, ← hpx]
    exact (integral_map measurable_fst.aemeasurable
      ((hf.sub hh₂).pow_const 2).aestronglyMeasurable).symm
  have hB' : ∫ x, ((0 : 𝒳 → ℝ) x - h₂ x) ^ 2 ∂(marginalXMeasure μX PZ g₀) =
      ‖toLpX μX PZ hg₀ hh₂ hb₂‖ ^ 2 := by rw [norm_sq_toLpX]; simp
  linarith [h1, h0, hdiff hh₁ hb₁, hdiff measurable_zero hb0, hB']
private lemma norm_toLpX_sub_eq_l2Norm (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX]
    [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) {h₁ h₂ : 𝒳 → ℝ}
    {C : ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hb₁ : ∀ x, |h₁ x| ≤ C)
    (hb₂ : ∀ x, |h₂ x| ≤ C) : ‖toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂‖ =
      l2Norm (marginalXMeasure μX PZ g₀) (fun x ↦ h₁ x - h₂ x) := by
  nlinarith [norm_sq_toLpX_sub μX PZ hg₀ hh₁ hh₂ hb₁ hb₂,
    l2Norm_sq (marginalXMeasure μX PZ g₀) (fun x ↦ h₁ x - h₂ x),
    norm_nonneg (toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂),
    l2Norm_nonneg (marginalXMeasure μX PZ g₀) (fun x ↦ h₁ x - h₂ x)]
private lemma l2Norm_condExpFn_sub_le_norm_condExpOp_add (μX : Measure 𝒳) (PZ : Measure 𝒵)
    [IsFiniteMeasure μX] [IsProbabilityMeasure PZ] {g₀ gHat : 𝒳 → 𝒵 → ℝ}
    (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat) {h₁ h₂ : 𝒳 → ℝ} {C : ℝ}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hb₁ : ∀ x, |h₁ x| ≤ C) (hb₂ : ∀ x, |h₂ x| ≤ C) :
    l2Norm PZ (condExpFn μX gHat (fun x ↦ h₁ x - h₂ x)) ≤
      ‖condExpOp μX PZ g₀ hg₀ (toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂)‖ +
        l2Norm PZ (fun z ↦ condExpFn μX gHat (fun x ↦ h₁ x - h₂ x) z -
          condExpFn μX g₀ (fun x ↦ h₁ x - h₂ x) z) := by
  have hb12 : ∀ x, |(h₁ - h₂) x| ≤ 2 * C := fun x ↦ by
    rw [Pi.sub_apply]; linarith [abs_sub (h₁ x) (h₂ x), hb₁ x, hb₂ x]
  have hm0 := memLp_two_condExpFn_of_bdd μX PZ hg₀ (hh₁.sub hh₂) hb12
  have h1 := l2Norm_add_le hm0 ((memLp_two_condExpFn_of_bdd μX PZ hgHat (hh₁.sub hh₂) hb12).sub hm0)
  rw [add_sub_cancel] at h1
  have hsq : ‖condExpOp μX PZ g₀ hg₀ (toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂)‖ ^ 2 =
      (l2Norm PZ (condExpFn μX g₀ (h₁ - h₂))) ^ 2 := by
    have ⟨z₀⟩ : Nonempty 𝒵 := by_contra fun h ↦ zero_ne_one (α := ℝ≥0∞)
      (by simpa [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := PZ))
    have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (abs_condExpFn_le μX hg₀ hh₂ hb₂ z₀)
    let PXYZ := (jointXZMeasure μX PZ g₀).map (fun p : 𝒳 × 𝒵 ↦ (p.1, condExpFn μX g₀ h₂ p.2, p.2))
    obtain ⟨hPXYZ, _, hjoint, h_ae⟩ := map_liftXZ_eq μX PZ hg₀ (measurable_condExpFn μX hg₀ hh₂)
    have hY_bdd : ∀ᵐ ω ∂PXYZ, |ω.2.1| ≤ C :=
      h_ae.mono fun ω hω ↦ hω ▸ abs_condExpFn_le μX hg₀ hh₂ hb₂ ω.2.2
    have hPZ_map := map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint
    have hTh₂_mem := memLp_two_condExpFn_of_bdd μX PZ hg₀ hh₂ hb₂
    let y₂ := hTh₂_mem.toLp (condExpFn μX g₀ h₂)
    have hmap_int : ∀ {F : ℝ → 𝒵 → ℝ}, Measurable (fun z ↦ F (condExpFn μX g₀ h₂ z) z) →
        ∫ ω, F ω.2.1 ω.2.2 ∂PXYZ = ∫ z, F (condExpFn μX g₀ h₂ z) z ∂PZ := fun {F} hm ↦
      (integral_congr_ae (h_ae.mono fun ω hω ↦ by rw [hω]; rfl)).trans ((integral_map
        (measurable_snd.comp measurable_snd).aemeasurable hm.aestronglyMeasurable).symm.trans
        (congrArg (fun μ ↦ ∫ z, F (condExpFn μX g₀ h₂ z) z ∂μ) hPZ_map))
    have hy_eq : condExpY PZ PXYZ hPZ_map hC_nn hY_bdd = y₂ := by
      have h_eq : ∀ f : Lp ℝ 2 PZ, ⟪condExpY PZ PXYZ hPZ_map hC_nn hY_bdd, f⟫_ℝ = ⟪y₂, f⟫_ℝ :=
        fun f ↦ by
          rw [inner_condExpY, L2.inner_def]
          exact (hmap_int (F := fun u z ↦ u * (f : 𝒵 → ℝ) z) ((measurable_condExpFn μX hg₀
            hh₂).mul (Lp.stronglyMeasurable f).measurable)).trans (integral_congr_ae
              ((MemLp.coeFn_toLp hTh₂_mem).mono fun z hz ↦ by
                dsimp only [y₂]; rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]))
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
        inner_sub_left, h_eq, sub_self]
    have hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ hPZ_map hC_nn hY_bdd :=
      ⟨(memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hh₂ hb₂).toLp h₂,
        by rw [condExpOp_toLp μX PZ hg₀ _ hh₂, hy_eq]⟩
    let T := condExpOp μX PZ g₀ hg₀
    let h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hC_nn hY_bdd hex
    have hTh₀ : T h₀ = y₂ :=
      (apply_leastNormNPIV μX PZ g₀ hg₀ PXYZ hPZ_map hC_nn hY_bdd hex).trans hy_eq
    have hb0 : ∀ x, |(0 : 𝒳 → ℝ) x| ≤ C := fun _ ↦ (abs_zero (α := ℝ)).symm ▸ hC_nn
    have hu0 : toLpX μX PZ hg₀ measurable_zero hb0 = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_toLpX]; simp
    have hr_val : ∀ {f : 𝒳 → ℝ}, Measurable f → popTikhonovRisk μX PXYZ 0 g₀ 0 f =
        ∫ z, (condExpFn μX g₀ h₂ z - condExpFn μX g₀ f z) ^ 2 ∂PZ := fun {f} hf ↦ by
      simp only [popTikhonovRisk_def, zero_mul, add_zero]
      exact hmap_int (F := fun u z ↦ (u - condExpFn μX g₀ f z) ^ 2)
        (((measurable_condExpFn μX hg₀ hh₂).sub (measurable_condExpFn μX hg₀ hf)).pow_const 2)
    have hk20 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint hC_nn hY_bdd
      hex 0 measurable_zero hh₂ measurable_zero hb0 hb₂ hb0
    have hr0_zero : ∫ z, (condExpFn μX g₀ h₂ z - condExpFn μX g₀ 0 z) ^ 2 ∂PZ = ‖T h₀‖ ^ 2 := by
      rw [hTh₀, ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae ((MemLp.coeFn_toLp hTh₂_mem).mono fun z hz ↦ by
        dsimp only [y₂]; rw [hz, RCLike.inner_apply, conj_trivial, condExpFn_zero]; simp [sq])
    simp only [ContinuousLinearMap.tikhonovResidualObj_apply, zero_mul, add_zero, hu0, map_zero,
      zero_sub, norm_neg, hr_val hh₂, hr_val measurable_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, hr0_zero] at hk20
    have hTu2 : T (toLpX μX PZ hg₀ hh₂ hb₂) = T h₀ := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]; linarith
    have hk12 := popTikhonovRisk_sub_eq_tikhonovResidualObj_sub μX PZ hg₀ PXYZ hjoint hC_nn hY_bdd
      hex 0 measurable_zero hh₁ hh₂ hb0 hb₁ hb₂
    simp only [ContinuousLinearMap.tikhonovResidualObj_apply, zero_mul, add_zero, hr_val hh₁,
      hr_val hh₂, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, sub_zero] at hk12
    rw [← hTu2, sub_self, norm_zero, zero_pow (by norm_num), sub_zero, ← map_sub] at hk12
    rw [← hk12, l2Norm_sq]; congr 1; ext z
    rw [← neg_sub (condExpFn μX g₀ h₁ z), neg_sq, ← condExpFn_sub μX hg₀ hh₁ hh₂ hb₁ hb₂ z]; rfl
  have heq : ‖condExpOp μX PZ g₀ hg₀ (toLpX μX PZ hg₀ hh₁ hb₁ - toLpX μX PZ hg₀ hh₂ hb₂)‖ =
      l2Norm PZ (condExpFn μX g₀ (h₁ - h₂)) := by
    nlinarith [norm_nonneg (condExpOp μX PZ g₀ hg₀ (toLpX μX PZ hg₀ hh₁ hb₁ -
      toLpX μX PZ hg₀ hh₂ hb₂)), l2Norm_nonneg PZ (condExpFn μX g₀ (h₁ - h₂))]
  exact heq ▸ h1
private lemma map_projX_eq (μX : Measure 𝒳) (PZ : Measure 𝒵) {g₀ : 𝒳 → 𝒵 → ℝ}
    (PXYZ : Measure (𝒳 × ℝ × 𝒵))
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀) :
    PXYZ.map Prod.fst = marginalXMeasure μX PZ g₀ := by
  ext s hs
  have hφ : Measurable (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply measurable_fst hs, marginalXMeasure_def,
    Measure.map_apply measurable_fst hs, ← hjoint, Measure.map_apply hφ (measurable_fst hs)]; rfl
private lemma tendsto_condExpFn_of_bdd (μX : Measure 𝒳) {g : 𝒳 → 𝒵 → ℝ} (hg : IsCondDensity μX g)
    {C : ℝ} {u : ℕ → 𝒳 → ℝ} {h : 𝒳 → ℝ} (hum : ∀ k, Measurable (u k))
    (hub : ∀ k x, |u k x| ≤ C) (hulim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (h x))) (z : 𝒵) :
    Tendsto (fun k ↦ condExpFn μX g (u k) z) atTop (𝓝 (condExpFn μX g h z)) := by
  simp only [condExpFn_apply]
  exact tendsto_integral_of_dominated_convergence (fun x ↦ C * g x z)
    (fun k ↦ ((hg.measurable.comp measurable_prodMk_right).mul (hum k)).aestronglyMeasurable)
    ((hg.integrable z).const_mul C) (fun k ↦ ae_of_all μX fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg x z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hub k x) (hg.nonneg x z))
    (ae_of_all μX fun x ↦ tendsto_const_nhds.mul (hulim x))
private lemma l2Norm_comp_mp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure β} {φ : Ω → β} (hmp : MeasurePreserving φ P Q)
    {g : β → ℝ} (hg : Measurable g) : l2Norm P (g ∘ φ) = l2Norm Q g := by
  rw [l2Norm_def, l2Norm_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hg.pow_const 2).aestronglyMeasurable]; rfl
private def lipschitzGoodEvent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (ℱ : Set (Ω → ℝ)) (L δ : ℝ) (f₀ : Ω → ℝ) (ℓ : Ω → ℝ → ℝ) : Set (Fin n → Ω) :=
  { ω | ∀ f ∈ ℱ, |empiricalExpectation ω (fun x ↦ ℓ x (f x) - ℓ x (f₀ x)) -
      ∫ x, (ℓ x (f x) - ℓ x (f₀ x)) ∂μ| ≤ 32 * L * (δ * l2Norm μ (f - f₀) + δ ^ 2) }
private def iterGoodZ (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (g : 𝒳 → 𝒵 → ℝ)
    (ℋ : Set (𝒳 → ℝ)) (C_Y C_H δ_H : ℝ) (s₁ : 𝒳 → ℝ) {n : ℕ} : Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  lipschitzGoodEvent PXYZ n ((fun h : 𝒳 → ℝ ↦ fun p : 𝒳 × ℝ × 𝒵 ↦ condExpFn μX g h p.2.2) '' ℋ)
    (2 * (C_Y + C_H)) δ_H (fun p ↦ condExpFn μX g s₁ p.2.2)
    (fun p u ↦ (clipIter C_Y p.2.1 - clipIter C_H u) ^ 2)
private def iterGoodX (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (ℋ : Set (𝒳 → ℝ)) (C_H δ_H : ℝ)
    (s₁ s₀ : 𝒳 → ℝ) {n : ℕ} : Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  lipschitzGoodEvent PXYZ n ((fun h : 𝒳 → ℝ ↦ fun p : 𝒳 × ℝ × 𝒵 ↦ h p.1) '' ℋ)
    (4 * C_H) δ_H (fun p ↦ s₁ p.1) (fun p u ↦ (s₀ p.1 - clipIter C_H u) ^ 2)
private def iterStageTwoGood (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) (g : 𝒳 → 𝒵 → ℝ)
    (ℋ : Set (𝒳 → ℝ)) (C_Y C_H δ_H : ℝ) (M : ℕ) (hStarFn : ℕ → 𝒳 → ℝ) {n : ℕ} :
    Set (Fin n → 𝒳 × ℝ × 𝒵) :=
  { ω | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y } ∩ ⋂ k : Fin M,
    (iterGoodZ μX PXYZ g ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) ∩
      iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn k.1) ∩
      iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn (k.1 + 1)))
private lemma lipschitz_good_comp_mp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure β} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {φ : Ω → β}
    (hmp : MeasurePreserving φ P Q) {n : ℕ} (hn : 0 < n) {𝒢 : Set (β → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g) {B L δ : ℝ} (hB : 0 < B)
    (hL : 0 < L) (hbdd : ∀ g ∈ 𝒢, ∀ y, |g y| ≤ B) {g₀ : β → ℝ} (hg₀ : g₀ ∈ 𝒢) {ℓ : Ω → ℝ → ℝ}
    (hℓ_meas : ∀ u, Measurable (fun x ↦ ℓ x u)) (hℓ_lip : ∀ x u v, |ℓ x u - ℓ x v| ≤ L * |u - v|)
    (hcrit : IsCriticalRadius Q n 𝒢 δ) (hnδ : 2 * Real.log (2 + B / δ) ≤ (n : ℝ) * δ ^ 2)
    (hGm : MeasurableSet (lipschitzGoodEvent P n ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) L δ (g₀ ∘ φ) ℓ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
        (lipschitzGoodEvent P n ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) L δ (g₀ ∘ φ) ℓ)ᶜ ≤
      2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ ^ 2 / (1 + B)) := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := id hsep
  have hsep' : HasCountablePointwiseDense ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) :=
    ⟨(fun g : β → ℝ ↦ g ∘ φ) '' 𝒟, image_mono hsub, hcnt.image _, by
      rintro _ ⟨g, hg, rfl⟩; obtain ⟨u, hu, hu_lim⟩ := hlim g hg
      exact ⟨fun k ↦ u k ∘ φ, fun k ↦ mem_image_of_mem _ (hu k), fun ω ↦ hu_lim (φ ω)⟩⟩
  have hm' : ∀ f ∈ (fun g : β → ℝ ↦ g ∘ φ) '' 𝒢, Measurable f := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).comp hmp.measurable
  have hb' : ∀ f ∈ (fun g : β → ℝ ↦ g ∘ φ) '' 𝒢, ∀ x, |f x| ≤ B := by
    rintro _ ⟨g, hg, rfl⟩ x; exact hbdd g hg (φ x)
  have hcrit' : IsCriticalRadius P n ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) δ := by
    refine ⟨hcrit.1, ?_⟩; let S : Set (β → ℝ) := { g ∈ symmStarHull 𝒢 | l2Norm Q g ≤ δ }
    have hsymm : symmStarHull ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) =
        (fun g : β → ℝ ↦ g ∘ φ) '' symmStarHull 𝒢 := by
      ext f; simp only [mem_symmStarHull_iff, mem_image]
      exact ⟨by rintro ⟨γ, hγ, _, ⟨g₁, hg₁, rfl⟩, _, ⟨g₂, hg₂, rfl⟩, rfl⟩
                exact ⟨fun y ↦ γ * (g₁ y - g₂ y), ⟨γ, hγ, g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩,
             by rintro ⟨_, ⟨γ, hγ, g₁, hg₁, g₂, hg₂, rfl⟩, rfl⟩
                exact ⟨γ, hγ, g₁ ∘ φ, ⟨g₁, hg₁, rfl⟩, g₂ ∘ φ, ⟨g₂, hg₂, rfl⟩, rfl⟩⟩
    have hball : { f ∈ symmStarHull ((fun g : β → ℝ ↦ g ∘ φ) '' 𝒢) | l2Norm P f ≤ δ } =
        (fun g : β → ℝ ↦ g ∘ φ) '' S := by
      ext f; constructor
      · rintro ⟨hf, hfl2⟩; rw [hsymm] at hf; obtain ⟨g, hg, rfl⟩ := hf
        exact ⟨g, ⟨hg, (l2Norm_comp_mp hmp (measurable_of_mem_symmStarHull hmeas hg)) ▸ hfl2⟩, rfl⟩
      · rintro ⟨g, ⟨hg, hgl2⟩, rfl⟩
        exact ⟨hsymm ▸ mem_image_of_mem _ hg,
          (l2Norm_comp_mp hmp (measurable_of_mem_symmStarHull hmeas hg)).symm ▸ hgl2⟩
    obtain ⟨𝒟₀, h𝒟_sub, h𝒟_cnt, h𝒟_lim⟩ := hasCountablePointwiseDense_l2Ball_of_starShaped Q
      (fun _ hγ _ hg ↦ smul_mem_symmStarHull hγ hg) (hasCountablePointwiseDense_symmStarHull hsep)
      (fun _ hg ↦ measurable_of_mem_symmStarHull hmeas hg)
      (fun _ hg y ↦ abs_le_of_mem_symmStarHull hbdd hg y) hcrit.1
    have hrad_m : Measurable (absEmpiricalRademacherComplexity S : (Fin n → β) → ℝ) := by
      rw [show (absEmpiricalRademacherComplexity S : (Fin n → β) → ℝ) =
          absEmpiricalRademacherComplexity 𝒟₀ from funext fun y ↦
        absEmpiricalRademacherComplexity_eq_of_pointwiseDense h𝒟_sub
          (fun g hg z ↦ abs_le_of_mem_symmStarHull hbdd hg.1 z) h𝒟_lim y]
      exact measurable_absEmpiricalRademacherComplexity h𝒟_cnt
        (fun g hg ↦ measurable_of_mem_symmStarHull hmeas (h𝒟_sub hg).1)
    have hmp_pi := measurePreserving_pi (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ Q) (fun _ ↦ hmp)
    rw [hball, absPopulationRademacherComplexity_def]
    simp_rw [show ∀ ω : Fin n → Ω, absEmpiricalRademacherComplexity ((fun g : β → ℝ ↦ g ∘ φ) '' S)
      ω = absEmpiricalRademacherComplexity S (fun i ↦ φ (ω i)) from fun ω ↦ by
        simp only [absEmpiricalRademacherComplexity_def, Set.image_image]; rfl]
    rw [← integral_map hmp_pi.measurable.aemeasurable hrad_m.aestronglyMeasurable, hmp_pi.map_eq]
    exact hcrit.2
  rw [probReal_compl_eq_one_sub hGm]
  have hc := (localized_lipschitz_concentration P hn hsep' hm' hB hb' (mem_image_of_mem _ hg₀)
    hℓ_meas hL hℓ_lip hcrit' hnδ).trans
    (measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ P) (fun _ h ↦ h) (measure_ne_top _ _))
  dsimp only [lipschitzGoodEvent] at *; linarith [hc]
private lemma measurable_iterZ_loss {C_Y C_H : ℝ} :
    Measurable (fun q : (𝒳 × ℝ × 𝒵) × ℝ ↦ (clipIter C_Y q.1.2.1 - clipIter C_H q.2) ^ 2) :=
  (((measurable_clipIter C_Y).comp ((measurable_fst.comp measurable_snd).comp measurable_fst)).sub
    ((measurable_clipIter C_H).comp measurable_snd)).pow_const 2
private lemma measurable_iterX_loss {C_H : ℝ} {s₀ : 𝒳 → ℝ} (hs₀ : Measurable s₀) :
    Measurable (fun q : (𝒳 × ℝ × 𝒵) × ℝ ↦ (s₀ q.1.1 - clipIter C_H q.2) ^ 2) :=
  ((hs₀.comp (measurable_fst.comp measurable_fst)).sub
    ((measurable_clipIter C_H).comp measurable_snd)).pow_const 2
private lemma iterStageTwoGood_joint_meas {Θ : Type*} [MeasurableSpace Θ]
    (μX : Measure 𝒳) (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsFiniteMeasure μX]
    [IsProbabilityMeasure PXYZ] (gHat : Θ → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : Θ × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_dens : ∀ θ, IsCondDensity μX (gHat θ)) {C_Y C_H δ_H : ℝ} (hCY : 0 ≤ C_Y)
    (hCH : 0 < C_H) {n M : ℕ} {ℋ : Set (𝒳 → ℝ)} (hsep : HasCountablePointwiseDense ℋ)
    (hmeas : ∀ h ∈ ℋ, Measurable h) (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
    {hStarFn : ℕ → 𝒳 → ℝ} (hhStar_mem : ∀ k ≤ M, hStarFn k ∈ ℋ) :
    (∀ k : Fin M, MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ iterGoodZ μX PXYZ (gHat p.1) ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) }) ∧
    (∀ k : Fin M, ∀ {s₀ : 𝒳 → ℝ}, s₀ ∈ ℋ →
      MeasurableSet (iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) s₀ (n := n))) ∧
    MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ iterStageTwoGood μX PXYZ (gHat p.1) ℋ C_Y C_H δ_H M hStarFn } := by
  obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep; have : Countable 𝒟 := hcnt.to_subtype
  have hZ : ∀ k : Fin M, MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ iterGoodZ μX PXYZ (gHat p.1) ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) } := fun k ↦ by
    have h0 := measurableSet_joint_condExp_lipschitz_good μX PXYZ gHat hgHat_meas hgHat_dens
      (fun _ ↦ ℋ) (fun _ (i : 𝒟) ↦ i.1) (fun _ ↦ hStarFn (k.1 + 1)) (fun _ i ↦ hsub i.2)
      (fun _ h hh ↦ let ⟨u, hu, hu_lim⟩ := hlim h hh; ⟨fun j ↦ ⟨u j, hu j⟩, hu_lim⟩)
      (fun i ↦ (hmeas _ (hsub i.2)).comp measurable_snd) (fun _ ↦ hhStar_mem _ k.2)
      ((hmeas _ (hhStar_mem _ k.2)).comp measurable_snd) (fun _ ↦ hmeas) (by positivity)
      (fun _ ↦ hbdd) (ℓ := fun p u ↦ (clipIter C_Y p.2.1 - clipIter C_H u) ^ 2)
      measurable_iterZ_loss (fun p u v ↦ abs_sub_clipIter_sq_sub_le hCH.le (abs_clipIter_le hCY
      p.2.1) u v) (δ := δ_H) (c := 32 * (2 * (C_Y + C_H))) (n := n)
    simpa only [iterGoodZ, lipschitzGoodEvent, mem_ofPred_eq] using h0
  have hX : ∀ k : Fin M, ∀ {s₀ : 𝒳 → ℝ}, s₀ ∈ ℋ →
      MeasurableSet (iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) s₀ (n := n)) :=
    fun k s₀ hs₀ ↦ by
    have h0 := (measurableSet_joint_x_lipschitz_good PXYZ n (fun _ : Unit ↦ ℋ)
      (fun _ (i : 𝒟) ↦ i.1) (fun _ ↦ hStarFn (k.1 + 1)) (fun _ i ↦ hsub i.2)
      (fun _ h hh ↦ let ⟨u, hu, hu_lim⟩ := hlim h hh; ⟨fun j ↦ ⟨u j, hu j⟩, hu_lim⟩)
      (fun i ↦ (hmeas _ (hsub i.2)).comp measurable_snd) (fun _ ↦ hhStar_mem _ k.2)
      ((hmeas _ (hhStar_mem _ k.2)).comp measurable_snd) (fun _ ↦ hmeas) (L := 4 * C_H)
      (by positivity) (fun _ ↦ hbdd) (ℓ := fun p u ↦ (s₀ p.1 - clipIter C_H u) ^ 2)
      (measurable_iterX_loss (hmeas s₀ hs₀)) (fun p u v ↦
        (abs_sub_clipIter_sq_sub_le hCH.le (hbdd s₀ hs₀ p.1) u v).trans_eq (by ring))
      (δ := δ_H) (c := 32 * (4 * C_H))).preimage ((measurable_const (a := ())).prodMk measurable_id)
    simpa only [iterGoodX, lipschitzGoodEvent, preimage_ofPred_eq, mem_ofPred_eq, id_eq] using h0
  have hY_m : MeasurableSet { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | ∀ i : Fin n, |(p.2 i).2.1| ≤ C_Y } := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply i).comp measurable_snd)))
      measurable_const
  refine ⟨hZ, hX, ?_⟩
  rw [show { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.2 ∈ iterStageTwoGood μX PXYZ (gHat p.1) ℋ C_Y C_H δ_H M hStarFn } =
      { p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) | ∀ i : Fin n, |(p.2 i).2.1| ≤ C_Y } ∩
        ⋂ k : Fin M, ({ p : Θ × (Fin n → 𝒳 × ℝ × 𝒵) |
          p.2 ∈ iterGoodZ μX PXYZ (gHat p.1) ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) } ∩
          ((iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn k.1) (n := n)).preimage
            Prod.snd) ∩
          ((iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn (k.1 + 1)) (n := n)).preimage
            Prod.snd)) by
    ext ⟨θ, ω⟩; simp only [iterStageTwoGood, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_preimage]]
  exact hY_m.inter (MeasurableSet.iInter fun k ↦
    ((hZ k).inter ((hX k (hhStar_mem k.1 (Nat.le_of_lt k.2))).preimage measurable_snd)).inter
      ((hX k (hhStar_mem (k.1 + 1) k.2)).preimage measurable_snd))
section IterStageTwoParams
variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
  {g₀ gHat : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀) (hgHat : IsCondDensity μX gHat)
  (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
  (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
  {C_Y C_H δ_H : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) {n M : ℕ} {ℋ : Set (𝒳 → ℝ)}
  (hmeas : ∀ h ∈ ℋ, Measurable h) (hbdd : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H)
  {hStarFn : ℕ → 𝒳 → ℝ} (hhStar_mem : ∀ k ≤ M, hStarFn k ∈ ℋ)
include hg₀ hgHat hjoint hCY hCH hmeas hbdd hhStar_mem
private lemma iterStageTwoGood_compl_le (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hn : 0 < n)
    (hsep : HasCountablePointwiseDense ℋ)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_H)
    (hcrit_Z : IsCriticalRadius PZ n (condExpFn μX gHat '' ℋ) δ_H)
    (hnδ : 2 * Real.log (2 + 2 * C_H / δ_H) ≤ (n : ℝ) * δ_H ^ 2) :
    (Measure.pi fun _ : Fin n ↦ PXYZ).real
        (iterStageTwoGood μX PXYZ gHat ℋ C_Y C_H δ_H M hStarFn)ᶜ ≤
      6 * (M : ℝ) * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + 2 * C_H)))) := by
  let Pn := Measure.pi fun _ : Fin n ↦ PXYZ; let PX := marginalXMeasure μX PZ g₀
  have hPX_prob := isProbabilityMeasure_marginalXMeasure μX PZ hg₀
  have hmpX : MeasurePreserving Prod.fst PXYZ PX := ⟨measurable_fst, map_projX_eq μX PZ PXYZ hjoint⟩
  have hmpZ : MeasurePreserving (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) PXYZ PZ :=
    ⟨measurable_snd.comp measurable_snd, map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint⟩
  have hδ := hcrit_X.1; have hnδ₁ : 2 * Real.log (2 + C_H / δ_H) ≤ (n : ℝ) * δ_H ^ 2 :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right (by linarith) hδ.le) 2))
      (by norm_num)).trans hnδ
  have hexp_le : Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_H ^ 2 / (1 + C_H)) ≤
      Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + 2 * C_H)))) := Real.exp_le_exp.mpr <| by
    rw [show -(1 / 40 : ℝ) * (n : ℝ) * δ_H ^ 2 / (1 + C_H) = -((n : ℝ) * δ_H ^ 2 / (40 * (1 + C_H)))
      by field_simp [(by positivity : 0 < 1 + C_H).ne']]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have hT_sep : HasCountablePointwiseDense (condExpFn μX gHat '' ℋ) := by
    obtain ⟨𝒟, hsub, hcnt, hlim⟩ := hsep
    refine ⟨condExpFn μX gHat '' 𝒟, image_mono hsub, hcnt.image _, ?_⟩
    rintro _ ⟨h, hh, rfl⟩; obtain ⟨u, hu, hu_lim⟩ := hlim h hh
    exact ⟨fun k ↦ condExpFn μX gHat (u k), fun k ↦ mem_image_of_mem _ (hu k),
      tendsto_condExpFn_of_bdd μX hgHat (fun k ↦ hmeas _ (hsub (hu k)))
        (fun k x ↦ hbdd _ (hsub (hu k)) x) hu_lim⟩
  have hT_m : ∀ f ∈ condExpFn μX gHat '' ℋ, Measurable f := by
    rintro _ ⟨h, hh, rfl⟩; exact measurable_condExpFn μX hgHat (hmeas h hh)
  have hT_b : ∀ f ∈ condExpFn μX gHat '' ℋ, ∀ z, |f z| ≤ C_H := by
    rintro _ ⟨h, hh, rfl⟩ z; exact abs_condExpFn_le μX hgHat (hmeas h hh) (hbdd h hh) z
  have hBadY_zero : Pn.real { ω : Fin n → 𝒳 × ℝ × 𝒵 | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y }ᶜ = 0 := by
    have hnull : Pn { ω : Fin n → 𝒳 × ℝ × 𝒵 | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y }ᶜ = 0 :=
      ae_iff.mp <| ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ PXYZ) i).map_eq.symm ▸ hY_bdd)
    simp [measureReal_def, hnull]
  obtain ⟨hZ_m, hX_m, _⟩ := iterStageTwoGood_joint_meas (Θ := Unit) μX PXYZ (fun _ ↦ gHat)
    (hgHat.measurable.comp measurable_snd) (fun _ ↦ hgHat) hCY hCH hsep hmeas hbdd hhStar_mem
    (δ_H := δ_H) (n := n)
  have hstep_k : ∀ k : Fin M, Pn.real (iterGoodZ μX PXYZ gHat ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) ∩
        iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn k.1) ∩
        iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn (k.1 + 1)))ᶜ ≤
      6 * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + 2 * C_H)))) := by
    intro k; have hs1 := hhStar_mem (k.1 + 1) k.2; have hs0 := hhStar_mem k.1 (Nat.le_of_lt k.2)
    have hZ_eq : iterGoodZ μX PXYZ gHat ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) (n := n) =
        lipschitzGoodEvent PXYZ n ((fun g : 𝒵 → ℝ ↦ g ∘ fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) ''
            (condExpFn μX gHat '' ℋ))
          (2 * (C_Y + C_H)) δ_H
          (condExpFn μX gHat (hStarFn (k.1 + 1)) ∘ fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2)
          (fun p u ↦ (clipIter C_Y p.2.1 - clipIter C_H u) ^ 2) := by
      dsimp only [iterGoodZ]; rw [Set.image_image]; rfl
    have hZk_m : MeasurableSet (iterGoodZ μX PXYZ gHat ℋ C_Y C_H δ_H
        (hStarFn (k.1 + 1)) (n := n)) := by
      simpa only [preimage_ofPred_eq, mem_ofPred_eq, id_eq, Set.ofPred_mem_eq] using
        (hZ_m k).preimage ((measurable_const (a := ())).prodMk measurable_id)
    have hZ := lipschitz_good_comp_mp hmpZ hn hT_sep hT_m hCH (by positivity) hT_b
      (mem_image_of_mem _ hs1) (ℓ := fun p u ↦ (clipIter C_Y p.2.1 - clipIter C_H u) ^ 2)
      (fun _ ↦ (((measurable_clipIter C_Y).comp (measurable_fst.comp measurable_snd)).sub
        measurable_const).pow_const 2)
      (fun p u v ↦ abs_sub_clipIter_sq_sub_le hCH.le (abs_clipIter_le hCY p.2.1) u v)
      hcrit_Z hnδ₁ (by rw [← hZ_eq]; exact hZk_m)
    have hX_good : ∀ {s₀ : 𝒳 → ℝ} (hs0_mem : s₀ ∈ ℋ),
        (Measure.pi fun _ : Fin n ↦ PXYZ).real
            (iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) s₀)ᶜ ≤
          2 * Real.exp (-(1 / 40 : ℝ) * (n : ℝ) * δ_H ^ 2 / (1 + C_H)) := fun {s₀} hs0_mem ↦
      lipschitz_good_comp_mp hmpX hn hsep hmeas hCH (by positivity) hbdd hs1
        (L := 4 * C_H) (ℓ := fun p u ↦ (s₀ p.1 - clipIter C_H u) ^ 2)
        (fun _ ↦ (((hmeas _ hs0_mem).comp measurable_fst).sub measurable_const).pow_const 2)
        (fun p u v ↦ (abs_sub_clipIter_sq_sub_le hCH.le (hbdd _ hs0_mem p.1) u v).trans_eq
          (by ring))
        hcrit_X hnδ₁ (hX_m k hs0_mem)
    rw [compl_inter, compl_inter, hZ_eq]
    have h2 := hZ.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
    have h3 := (hX_good hs0).trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
    have h4 := (hX_good hs1).trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
    exact ((measureReal_union_le (μ := Pn) _ _).trans
      (add_le_add ((measureReal_union_le (μ := Pn) _ _).trans (add_le_add h2 h3)) h4)).trans_eq
      (by ring)
  rw [show (iterStageTwoGood μX PXYZ gHat ℋ C_Y C_H δ_H M hStarFn)ᶜ =
      { ω : Fin n → 𝒳 × ℝ × 𝒵 | ∀ i : Fin n, |(ω i).2.1| ≤ C_Y }ᶜ ∪
        ⋃ k ∈ (Finset.univ : Finset (Fin M)),
          (iterGoodZ μX PXYZ gHat ℋ C_Y C_H δ_H (hStarFn (k.1 + 1)) ∩
            iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn k.1) ∩
            iterGoodX PXYZ ℋ C_H δ_H (hStarFn (k.1 + 1)) (hStarFn (k.1 + 1)))ᶜ by
    ext ω; simp [iterStageTwoGood]]
  exact (measureReal_union_le _ _).trans <| by
    rw [hBadY_zero, zero_add]; exact (measureReal_biUnion_finset_le Finset.univ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ hstep_k k).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
private lemma iterated_quadratic_step_of_mem_good {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hδ : 0 ≤ δ_H) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hhStar0 : hStarFn 0 = 0) (hhStar_eq : ∀ k (hk : k ≤ M),
      toLpX μX PZ hg₀ (hmeas _ (hhStar_mem k hk)) (hbdd _ (hhStar_mem k hk)) =
        ContinuousLinearMap.iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α
          (leastNormNPIV μX PZ g₀ hg₀ PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) k)
    {ω : Fin n → 𝒳 × ℝ × 𝒵} (hω : ω ∈ iterStageTwoGood μX PXYZ gHat ℋ C_Y C_H δ_H M hStarFn)
    {hHat : ℕ → 𝒳 → ℝ} (hseq : IsEmpIterTikhonovSeq μX ω α gHat ℋ hHat) {k : ℕ} (hk : k < M) :
    let h0_mem : (0 : 𝒳 → ℝ) ∈ ℋ := hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)
    let u₁ := toLpX μX PZ hg₀ (hmeas _ (hseq.mem h0_mem (k + 1)))
        (hbdd _ (hseq.mem h0_mem (k + 1))) -
      toLpX μX PZ hg₀ (hmeas _ (hhStar_mem (k + 1) hk)) (hbdd _ (hhStar_mem (k + 1) hk))
    let u₀ := toLpX μX PZ hg₀ (hmeas _ (hseq.mem h0_mem k)) (hbdd _ (hseq.mem h0_mem k)) -
      toLpX μX PZ hg₀ (hmeas _ (hhStar_mem k (Nat.le_of_lt hk)))
        (hbdd _ (hhStar_mem k (Nat.le_of_lt hk)))
    (α / 2) * ‖u₁‖ ^ 2 + ‖condExpOp μX PZ g₀ hg₀ u₁‖ ^ 2 ≤ iterQuadConst C_Y C_H * δ_H ^ 2 +
      64 * (C_Y + C_H) * δ_H *
        l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x)) +
      (2 * C_Y + 4 * C_H) * ∫ z, |condExpFn μX gHat (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x) z -
          condExpFn μX g₀ (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x) z| ∂PZ +
      2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x)) *
        l2Norm PZ (fun z ↦ condExpFn μX gHat (hStarFn (k + 1)) z -
          condExpFn μX g₀ (hStarFn (k + 1)) z) + 8 * α * ‖u₀‖ ^ 2 := by
  intro h0_mem u₁ u₀
  have hmpX : MeasurePreserving Prod.fst PXYZ (marginalXMeasure μX PZ g₀) :=
    ⟨measurable_fst, map_projX_eq μX PZ PXYZ hjoint⟩
  have hmpZ : MeasurePreserving (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) PXYZ PZ :=
    ⟨measurable_snd.comp measurable_snd, map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint⟩
  have hh1_mem := hseq.mem h0_mem (k + 1); have hh0_mem := hseq.mem h0_mem k
  have hs1_mem := hhStar_mem (k + 1) hk; have hs0_mem := hhStar_mem k (Nat.le_of_lt hk)
  have hh1_m := hmeas _ hh1_mem; have hh1_b := hbdd _ hh1_mem; have hh0_m := hmeas _ hh0_mem
  have hh0_b := hbdd _ hh0_mem; have hs1_m := hmeas _ hs1_mem; have hs1_b := hbdd _ hs1_mem
  have hs0_m := hmeas _ hs0_mem; have hs0_b := hbdd _ hs0_mem
  set hH1 := toLpX μX PZ hg₀ hh1_m hh1_b; set hH0 := toLpX μX PZ hg₀ hh0_m hh0_b
  set hS1 := toLpX μX PZ hg₀ hs1_m hs1_b; set hS0 := toLpX μX PZ hg₀ hs0_m hs0_b
  let dH : 𝒳 → ℝ := fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x; let TdH := condExpFn μX gHat dH
  have hωk := (mem_iInter.mp hω.2) ⟨k, hk⟩
  dsimp only [iterGoodZ, iterGoodX, lipschitzGoodEvent] at hωk
  have hωZ := hωk.1.1 _ (mem_image_of_mem _ hh1_mem)
  have hωXCross := hωk.1.2 _ (mem_image_of_mem _ hh1_mem)
  have hωX1 := hωk.2 _ (mem_image_of_mem _ hh1_mem)
  rw [show 32 * (2 * (C_Y + C_H)) = 64 * (C_Y + C_H) by ring] at hωZ
  rw [show 32 * (4 * C_H) = 128 * C_H by ring] at hωXCross hωX1
  have hsc := popTikhonovRisk_sub_unconstrained_eq μX PZ hg₀ PXYZ hjoint hCY hY_bdd hex hα hs0_m
    hh1_m hs1_m hs0_b hh1_b hs1_b (by rw [hhStar_eq (k + 1) hk, hhStar_eq k (Nat.le_of_lt hk)]; rfl)
  have hdet0 := popTikhonovRisk_sub_le_emp_add_operator_err_centered μX PZ hg₀ hgHat PXYZ
    hmpZ.map_eq hY_bdd le_rfl ω (hPrev := 0) measurable_zero hh1_m hs1_m
    (fun _ ↦ by simp : ∀ x : 𝒳, |(0 : 𝒳 → ℝ) x| ≤ 0) hh1_b hs1_b
  simp only [zero_mul, add_zero] at hdet0
  have hemp_opt : empTikhonovRisk μX ω α gHat (hHat k) (hHat (k + 1)) -
      empTikhonovRisk μX ω α gHat (hHat k) (hStarFn (k + 1)) ≤ 0 :=
    sub_nonpos.mpr ((hseq.2 k).2 _ hs1_mem)
  have hintY : ∀ {f : 𝒳 → ℝ}, Measurable f → (∀ x, |f x| ≤ C_H) →
      Integrable (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.2.1 - condExpFn μX g₀ f p.2.2) ^ 2) PXYZ := fun hf hb ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using ((MemLp.of_bound
      (measurable_fst.comp measurable_snd).aestronglyMeasurable C_Y
      (hY_bdd.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)).sub (MemLp.of_bound
      ((measurable_condExpFn μX hg₀ hf).comp hmpZ.measurable).aestronglyMeasurable C_H
      (ae_of_all PXYZ fun p ↦ (Real.norm_eq_abs _).trans_le
        (abs_condExpFn_le μX hg₀ hf hb p.2.2)))).integrable_sq
  have hfst : ∀ {f₁ f₂ : 𝒳 → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
      (hb₁ : ∀ x, |f₁ x| ≤ C_H) (hb₂ : ∀ x, |f₂ x| ≤ C_H),
      Integrable (fun p : 𝒳 × ℝ × 𝒵 ↦ (f₁ p.1 - f₂ p.1) ^ 2) PXYZ ∧
        ∫ p, (f₁ p.1 - f₂ p.1) ^ 2 ∂PXYZ =
          ‖toLpX μX PZ hg₀ hf₁ hb₁ - toLpX μX PZ hg₀ hf₂ hb₂‖ ^ 2 := by
    intro f₁ f₂ hf₁ hf₂ hb₁ hb₂
    have hb12 : ∀ p : 𝒳 × ℝ × 𝒵, |(f₁ p.1 - f₂ p.1) ^ 2| ≤ (2 * C_H) ^ 2 := fun p ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_sub (f₁ p.1) (f₂ p.1), hb₁ p.1, hb₂ p.1]) 2
    refine ⟨Integrable.of_bound
      (((hf₁.sub hf₂).pow_const 2).comp measurable_fst).aestronglyMeasurable ((2 * C_H) ^ 2)
      (ae_of_all PXYZ fun p ↦ (Real.norm_eq_abs _).trans_le (hb12 p)), ?_⟩
    rw [norm_toLpX_sub_eq_l2Norm, l2Norm_sq]
    change ∫ p, (f₁ p.1 - f₂ p.1) ^ 2 ∂PXYZ = ∫ x, (f₁ x - f₂ x) ^ 2 ∂marginalXMeasure μX PZ g₀
    rw [← hmpX.map_eq]; exact (integral_map hmpX.measurable.aemeasurable
      ((hf₁.sub hf₂).pow_const 2).aestronglyMeasurable).symm
  have hp1 := hfst hh1_m hs0_m hh1_b hs0_b; have hp3b := hfst hs1_m hs0_m hs1_b hs0_b
  have hpU1 := hfst hh1_m hs1_m hh1_b hs1_b
  have hpop_split : popTikhonovRisk μX PXYZ α g₀ (hStarFn k) (hHat (k + 1)) -
      popTikhonovRisk μX PXYZ α g₀ (hStarFn k) (hStarFn (k + 1)) =
      (popTikhonovRisk μX PXYZ 0 g₀ 0 (hHat (k + 1)) -
        popTikhonovRisk μX PXYZ 0 g₀ 0 (hStarFn (k + 1))) +
      α * (‖hH1 - hS0‖ ^ 2 - ‖hS1 - hS0‖ ^ 2) := by
    simp only [popTikhonovRisk_def, zero_mul, add_zero]
    rw [integral_add (hintY hh1_m hh1_b) (hp1.1.const_mul α),
      integral_add (hintY hs1_m hs1_b) (hp3b.1.const_mul α),
      integral_const_mul, integral_const_mul, hp1.2, hp3b.2]; ring
  have hemp_split : empTikhonovRisk μX ω α gHat (hHat k) (hHat (k + 1)) -
      empTikhonovRisk μX ω α gHat (hHat k) (hStarFn (k + 1)) =
      (empTikhonovRisk μX ω 0 gHat 0 (hHat (k + 1)) -
        empTikhonovRisk μX ω 0 gHat 0 (hStarFn (k + 1))) +
      α * (empiricalExpectation ω (fun p ↦ (hHat (k + 1) p.1 - hHat k p.1) ^ 2) -
        empiricalExpectation ω (fun p ↦ (hStarFn (k + 1) p.1 - hHat k p.1) ^ 2)) := by
    simp only [empTikhonovRisk_def, zero_mul, add_zero]
    rw [empiricalExpectation_add, empiricalExpectation_add, empiricalExpectation_const_mul,
      empiricalExpectation_const_mul]; ring
  have hZ_pt : ∀ p : 𝒳 × ℝ × 𝒵, |p.2.1| ≤ C_Y →
      (clipIter C_Y p.2.1 - clipIter C_H (condExpFn μX gHat (hHat (k + 1)) p.2.2)) ^ 2 -
        (clipIter C_Y p.2.1 - clipIter C_H (condExpFn μX gHat (hStarFn (k + 1)) p.2.2)) ^ 2 =
      (p.2.1 - condExpFn μX gHat (hHat (k + 1)) p.2.2) ^ 2 -
        (p.2.1 - condExpFn μX gHat (hStarFn (k + 1)) p.2.2) ^ 2 := fun p hp ↦ by
    rw [clipIter_eq_self hp, clipIter_eq_self (abs_condExpFn_le μX hgHat hh1_m hh1_b _),
      clipIter_eq_self (abs_condExpFn_le μX hgHat hs1_m hs1_b _)]
  rw [show empiricalExpectation ω (fun p ↦ (clipIter C_Y p.2.1 -
          clipIter C_H (condExpFn μX gHat (hHat (k + 1)) p.2.2)) ^ 2 -
        (clipIter C_Y p.2.1 - clipIter C_H (condExpFn μX gHat (hStarFn (k + 1)) p.2.2)) ^ 2) =
      empiricalExpectation ω (fun p ↦ (p.2.1 - condExpFn μX gHat (hHat (k + 1)) p.2.2) ^ 2 -
        (p.2.1 - condExpFn μX gHat (hStarFn (k + 1)) p.2.2) ^ 2) by
    simp only [empiricalExpectation_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hZ_pt (ω i) (hω.1 i),
    integral_congr_ae (hY_bdd.mono fun p hp ↦ hZ_pt p hp),
    show l2Norm PXYZ ((fun p ↦ condExpFn μX gHat (hHat (k + 1)) p.2.2) -
        fun p ↦ condExpFn μX gHat (hStarFn (k + 1)) p.2.2) = l2Norm PZ TdH by
      rw [show ((fun p : 𝒳 × ℝ × 𝒵 ↦ condExpFn μX gHat (hHat (k + 1)) p.2.2) -
            fun p ↦ condExpFn μX gHat (hStarFn (k + 1)) p.2.2) =
          TdH ∘ (fun p : 𝒳 × ℝ × 𝒵 ↦ p.2.2) from
        funext fun p ↦ (condExpFn_sub μX hgHat hh1_m hs1_m hh1_b hs1_b p.2.2).symm]
      exact l2Norm_comp_mp hmpZ (measurable_condExpFn μX hgHat (hh1_m.sub hs1_m))] at hωZ
  have hu1_l2 : l2Norm PXYZ ((fun p : 𝒳 × ℝ × 𝒵 ↦ hHat (k + 1) p.1) -
      fun p ↦ hStarFn (k + 1) p.1) = ‖u₁‖ :=
    (l2Norm_comp_mp hmpX (hh1_m.sub hs1_m)).trans
      (norm_toLpX_sub_eq_l2Norm μX PZ hg₀ hh1_m hs1_m hh1_b hs1_b).symm
  rw [show (fun p : 𝒳 × ℝ × 𝒵 ↦ (hStarFn k p.1 - clipIter C_H (hHat (k + 1) p.1)) ^ 2 -
        (hStarFn k p.1 - clipIter C_H (hStarFn (k + 1) p.1)) ^ 2) =
      fun p ↦ (hHat (k + 1) p.1 - hStarFn k p.1) ^ 2 - (hStarFn (k + 1) p.1 - hStarFn k p.1) ^ 2
      from funext fun p ↦ by rw [clipIter_eq_self (hh1_b p.1), clipIter_eq_self (hs1_b p.1)]; ring,
    hu1_l2, empiricalExpectation_sub, integral_sub hp1.1 hp3b.1, hp1.2, hp3b.2] at hωXCross
  rw [show (fun p : 𝒳 × ℝ × 𝒵 ↦ (hStarFn (k + 1) p.1 - clipIter C_H (hHat (k + 1) p.1)) ^ 2 -
        (hStarFn (k + 1) p.1 - clipIter C_H (hStarFn (k + 1) p.1)) ^ 2) =
      fun p ↦ (hHat (k + 1) p.1 - hStarFn (k + 1) p.1) ^ 2
      from funext fun p ↦ by rw [clipIter_eq_self (hh1_b p.1), clipIter_eq_self (hs1_b p.1)]; ring,
    hu1_l2, hpU1.2] at hωX1
  have hX0_le : empiricalExpectation ω (fun p ↦ (hHat k p.1 - hStarFn k p.1) ^ 2) ≤
      ‖u₀‖ ^ 2 + 128 * C_H * (δ_H * ‖u₀‖ + δ_H ^ 2) := by
    cases k with
    | zero =>
      have hz : empiricalExpectation ω (fun p ↦ (hHat 0 p.1 - hStarFn 0 p.1) ^ 2) = 0 := by
        simp [hseq.1, hhStar0, empiricalExpectation_def]
      rw [hz]; positivity
    | succ m =>
      have hωm := (mem_iInter.mp hω.2) ⟨m, Nat.lt_of_succ_lt hk⟩
      have hωX0 := hωm.2 _ (mem_image_of_mem _ hh0_mem)
      dsimp only [iterGoodX, lipschitzGoodEvent] at hωX0
      rw [show 32 * (4 * C_H) = 128 * C_H by ring] at hωX0
      have hpU0 := hfst hh0_m hs0_m hh0_b hs0_b
      rw [show (fun p : 𝒳 × ℝ × 𝒵 ↦ (hStarFn (m + 1) p.1 - clipIter C_H (hHat (m + 1) p.1)) ^ 2 -
            (hStarFn (m + 1) p.1 - clipIter C_H (hStarFn (m + 1) p.1)) ^ 2) =
          fun p ↦ (hHat (m + 1) p.1 - hStarFn (m + 1) p.1) ^ 2
          from funext fun p ↦ by
            rw [clipIter_eq_self (hh0_b p.1), clipIter_eq_self (hs0_b p.1)]; ring,
        show l2Norm PXYZ ((fun p : 𝒳 × ℝ × 𝒵 ↦ hHat (m + 1) p.1) -
            fun p ↦ hStarFn (m + 1) p.1) = ‖u₀‖ from
          (l2Norm_comp_mp hmpX (hh0_m.sub hs0_m)).trans
            (norm_toLpX_sub_eq_l2Norm μX PZ hg₀ hh0_m hs0_m hh0_b hs0_b).symm,
        hpU0.2] at hωX0
      linarith [(le_abs_self _).trans hωX0]
  have hemp_young :
      empiricalExpectation ω (fun p ↦ (hStarFn (k + 1) p.1 - hHat k p.1) ^ 2) -
        empiricalExpectation ω (fun p ↦ (hHat (k + 1) p.1 - hHat k p.1) ^ 2) ≤
      -(empiricalExpectation ω (fun p ↦ (hHat (k + 1) p.1 - hStarFn k p.1) ^ 2) -
          empiricalExpectation ω (fun p ↦ (hStarFn (k + 1) p.1 - hStarFn k p.1) ^ 2)) +
        (1 / 4) * empiricalExpectation ω (fun p ↦ (hHat (k + 1) p.1 - hStarFn (k + 1) p.1) ^ 2) +
        4 * empiricalExpectation ω (fun p ↦ (hHat k p.1 - hStarFn k p.1) ^ 2) := by
    have hmono : empiricalExpectation ω (fun p ↦
          (hStarFn (k + 1) p.1 - hHat k p.1) ^ 2 - (hHat (k + 1) p.1 - hHat k p.1) ^ 2) ≤
        empiricalExpectation ω (fun p ↦
          -((hHat (k + 1) p.1 - hStarFn k p.1) ^ 2 - (hStarFn (k + 1) p.1 - hStarFn k p.1) ^ 2) +
            (1 / 4) * (hHat (k + 1) p.1 - hStarFn (k + 1) p.1) ^ 2 +
            4 * (hHat k p.1 - hStarFn k p.1) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
        nlinarith [sq_nonneg ((hHat (k + 1) (ω i).1 - hStarFn (k + 1) (ω i).1) / 2 -
          2 * (hHat k (ω i).1 - hStarFn k (ω i).1))]) (by positivity)
    simpa only [empiricalExpectation_sub, empiricalExpectation_add, empiricalExpectation_neg,
      empiricalExpectation_const_mul] using hmono
  have hCross_le := (neg_le_abs _).trans hωXCross
  have hX1_le := (le_abs_self _).trans hωX1
  have hpen_sc : α * ((‖hH1 - hS0‖ ^ 2 - ‖hS1 - hS0‖ ^ 2) +
      (empiricalExpectation ω (fun p ↦ (hStarFn (k + 1) p.1 - hHat k p.1) ^ 2) -
        empiricalExpectation ω (fun p ↦ (hHat (k + 1) p.1 - hHat k p.1) ^ 2))) ≤
      (α / 2) * ‖u₁‖ ^ 2 + 8 * α * ‖u₀‖ ^ 2 + (672 * C_H + 41984 * C_H ^ 2) * δ_H ^ 2 := by
    have hsum : (‖hH1 - hS0‖ ^ 2 - ‖hS1 - hS0‖ ^ 2) +
        (empiricalExpectation ω (fun p ↦ (hStarFn (k + 1) p.1 - hHat k p.1) ^ 2) -
          empiricalExpectation ω (fun p ↦ (hHat (k + 1) p.1 - hHat k p.1) ^ 2)) ≤
        (1 / 2) * ‖u₁‖ ^ 2 + 8 * ‖u₀‖ ^ 2 + (672 * C_H + 41984 * C_H ^ 2) * δ_H ^ 2 := by
      nlinarith [sq_nonneg (‖u₁‖ / 2 - 160 * C_H * δ_H), sq_nonneg (2 * ‖u₀‖ - 128 * C_H * δ_H)]
    linarith [mul_le_mul_of_nonneg_left hsum hα.le, (mul_le_mul_of_nonneg_right hα1
      (by positivity : 0 ≤ (672 * C_H + 41984 * C_H ^ 2) * δ_H ^ 2)).trans_eq (one_mul _)]
  dsimp only [iterQuadConst, TdH, dH] at hωZ ⊢
  linarith [show popTikhonovRisk μX PXYZ α g₀ (hStarFn k) (hHat (k + 1)) -
      popTikhonovRisk μX PXYZ α g₀ (hStarFn k) (hStarFn (k + 1)) =
      ‖condExpOp μX PZ g₀ hg₀ u₁‖ ^ 2 + α * ‖u₁‖ ^ 2 from hsc,
    hpop_split, hemp_split, hemp_opt, hdet0, hωZ, hpen_sc]
/-- High-probability iterated Stage-2 quadratic recursion for all empirical sequences and
`k < M`. -/
theorem iterated_quadratic_recursion {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    (hn : 0 < n) (hsep : HasCountablePointwiseDense ℋ) (hhStar0 : hStarFn 0 = 0)
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ hg₀ (hmeas _ (hhStar_mem k hk))
      (hbdd _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ hg₀) α (leastNormNPIV μX PZ g₀ hg₀ PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) k)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_H)
    (hcrit_Z : IsCriticalRadius PZ n (condExpFn μX gHat '' ℋ) δ_H)
    (hnδ : 2 * Real.log (2 + 2 * C_H / δ_H) ≤ (n : ℝ) * δ_H ^ 2) :
    let h0_mem : (0 : 𝒳 → ℝ) ∈ ℋ := hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)
    1 - 6 * (M : ℝ) * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + 2 * C_H)))) ≤
      (Measure.pi fun _ : Fin n ↦ PXYZ).real { ω | ∀ hHat
          (hseq : IsEmpIterTikhonovSeq μX ω α gHat ℋ hHat) (k : ℕ) (hk : k < M),
          let u₁ := toLpX μX PZ hg₀ (hmeas _ (hseq.mem h0_mem (k + 1)))
              (hbdd _ (hseq.mem h0_mem (k + 1))) -
            toLpX μX PZ hg₀ (hmeas _ (hhStar_mem (k + 1) hk)) (hbdd _ (hhStar_mem (k + 1) hk))
          let u₀ := toLpX μX PZ hg₀ (hmeas _ (hseq.mem h0_mem k)) (hbdd _ (hseq.mem h0_mem k)) -
            toLpX μX PZ hg₀ (hmeas _ (hhStar_mem k (Nat.le_of_lt hk)))
              (hbdd _ (hhStar_mem k (Nat.le_of_lt hk)))
          (α / 2) * ‖u₁‖ ^ 2 + ‖condExpOp μX PZ g₀ hg₀ u₁‖ ^ 2 ≤ iterQuadConst C_Y C_H * δ_H ^ 2 +
            64 * (C_Y + C_H) * δ_H *
              l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x)) +
            (2 * C_Y + 4 * C_H) *
              ∫ z, |condExpFn μX gHat (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x) z -
                condExpFn μX g₀ (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x) z| ∂PZ +
            2 * l2Norm PZ (condExpFn μX gHat (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x)) *
              l2Norm PZ (fun z ↦ condExpFn μX gHat (hStarFn (k + 1)) z -
                condExpFn μX g₀ (hStarFn (k + 1)) z) + 8 * α * ‖u₀‖ ^ 2 } := by
  intro h0_mem; let Pn := Measure.pi fun _ : Fin n ↦ PXYZ
  let G := iterStageTwoGood μX PXYZ gHat ℋ C_Y C_H δ_H M hStarFn (n := n)
  have hcompl := iterStageTwoGood_compl_le μX PZ hg₀ hgHat PXYZ hjoint hCY hCH hmeas hbdd
    hhStar_mem hY_bdd hn hsep hcrit_X hcrit_Z hnδ
  have hG_ge : 1 - 6 * (M : ℝ) * Real.exp (-((n : ℝ) * δ_H ^ 2 / (40 * (1 + 2 * C_H)))) ≤
      Pn.real G := by
    have hu : (univ : Set _) ⊆ G ∪ Gᶜ := fun ω _ ↦ Classical.em (ω ∈ G)
    linarith [(probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono hu).trans (measureReal_union_le G Gᶜ))]
  exact hG_ge.trans (measureReal_mono fun ω hω hHat hseq k hk ↦
    iterated_quadratic_step_of_mem_good μX PZ hg₀ hgHat PXYZ hjoint hCY hCH hmeas hbdd hhStar_mem
      hα hα1 hcrit_X.1.le hY_bdd hex hhStar0 hhStar_eq hω hseq hk)
end IterStageTwoParams
end IteratedQuadraticRecursion
/-! ### 4. Shared End-to-End Sample-Split & Bias Combination Helpers -/
section SharedEndToEnd
variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
private lemma pos_of_condDensity_le (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsProbabilityMeasure PZ]
    {g : 𝒳 → 𝒵 → ℝ} {C : ℝ} (hg : IsCondDensity μX g) (hC : ∀ x z, g x z ≤ C) : 0 < C := by
  have ⟨z₀⟩ : Nonempty 𝒵 := by_contra fun h ↦ zero_ne_one (α := ℝ≥0∞)
    (by simpa [univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)] using measure_univ (μ := PZ))
  by_contra hle; push Not at hle; have hi := hg.integral_eq_one z₀
  rw [show (fun x ↦ g x z₀) = 0 from funext fun x ↦ le_antisymm ((hC x z₀).trans hle)
    (hg.nonneg x z₀)] at hi; simp at hi
private lemma exp_neg_div_le_of_le {num d₁ d₂ : ℝ} (hnum : 0 ≤ num) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    Real.exp (-(num / d₁)) ≤ Real.exp (-(num / d₂)) :=
  Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left hnum hd₁ hd))
private lemma iter_rate_of_est_step (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX]
    [IsProbabilityMeasure PZ] {g₀ : 𝒳 → 𝒵 → ℝ} (hg₀ : IsCondDensity μX g₀)
    (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
    (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
    {C_G C_Y C_H α β δ_n C_est rate q : ℝ} (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hα : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hδ : 0 ≤ δ_n) (hC_est : 0 ≤ C_est) (hrate : 0 ≤ rate)
    (hq2 : 2 ≤ q) (hq256 : q ≤ 256) (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y)
    (hex : HasNPIVSolution μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd)
    {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
    (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ hg₀) β
      (leastNormNPIV μX PZ g₀ hg₀ PXYZ
        (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) w₀)
    {n M : ℕ} (hn : 0 < n) {𝒢 : Set (𝒳 → 𝒵 → ℝ)}
    (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G) {ℋ : Set (𝒳 → ℝ)}
    (hsep_H : HasCountablePointwiseDense ℋ) (hmeas_H : ∀ h ∈ ℋ, Measurable h)
    (hbdd_H : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hStarFn : ℕ → 𝒳 → ℝ} (hhStar0 : hStarFn 0 = 0)
    (hhStar_mem : ∀ k ≤ M, hStarFn k ∈ ℋ) (hhStar_eq : ∀ k (hk : k ≤ M),
      toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem k hk)) (hbdd_H _ (hhStar_mem k hk)) =
        ContinuousLinearMap.iteratedTikhonovSeq (condExpOp μX PZ g₀ hg₀) α
          (leastNormNPIV μX PZ g₀ hg₀ PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex) k)
    (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
    (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
    (hnδ_H : 2 * Real.log (2 + 2 * C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
    (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
    (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
    (hgHat_mem : ∀ ω₁, gHat ω₁ ∈ 𝒢) {E₁ : Set (Fin n → 𝒳 × 𝒵)} (hE₁_m : MeasurableSet E₁)
    (hE₁ : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤
      2 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H))))))
    (hStep : ∀ {ω₁ : Fin n → 𝒳 × 𝒵}, ω₁ ∈ E₁ → ∀ {hHat : ℕ → 𝒳 → ℝ}, hHat 0 = 0 →
      ∀ (hhHat_mem : ∀ k ≤ M, hHat k ∈ ℋ) {k : ℕ} (hk : k < M),
      let u₁ := toLpX μX PZ hg₀ (hmeas_H _ (hhHat_mem (k + 1) hk))
          (hbdd_H _ (hhHat_mem (k + 1) hk)) -
        toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem (k + 1) hk)) (hbdd_H _ (hhStar_mem (k + 1) hk))
      let u₀ := toLpX μX PZ hg₀ (hmeas_H _ (hhHat_mem k (Nat.le_of_lt hk)))
          (hbdd_H _ (hhHat_mem k (Nat.le_of_lt hk))) -
        toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem k (Nat.le_of_lt hk)))
          (hbdd_H _ (hhStar_mem k (Nat.le_of_lt hk)))
      ((α / 2) * ‖u₁‖ ^ 2 + ‖condExpOp μX PZ g₀ hg₀ u₁‖ ^ 2 ≤ iterQuadConst C_Y C_H * δ_n ^ 2 +
        64 * (C_Y + C_H) * δ_n *
          l2Norm PZ (condExpFn μX (gHat ω₁) (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x)) +
        (2 * C_Y + 4 * C_H) *
          ∫ z, |condExpFn μX (gHat ω₁) (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x) z -
            condExpFn μX g₀ (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x) z| ∂PZ +
        2 * l2Norm PZ (condExpFn μX (gHat ω₁) (fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x)) *
          l2Norm PZ (fun z ↦ condExpFn μX (gHat ω₁) (hStarFn (k + 1)) z -
            condExpFn μX g₀ (hStarFn (k + 1)) z) + 8 * α * ‖u₀‖ ^ 2) →
      ‖u₁‖ ^ 2 ≤ C_est * rate + q * ‖u₀‖ ^ 2) :
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail := (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G_out := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2 α (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ hg₀ (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) - leastNormNPIV μX PZ g₀ hg₀ PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint)
            hCY hY_bdd hex‖ ^ 2 ≤
          (2 * C_est + 2 * ‖w₀‖ ^ 2) * (16 ^ (2 * M) * rate + α ^ min β (2 * (M : ℝ))) }
    1 - tail ≤ P_joint.real G_out ∧ P_joint.real G_outᶜ ≤ tail := by
  intro P_joint tail G_out
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀
  set h0_mem : (0 : 𝒳 → ℝ) ∈ ℋ := hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)
  let P₁ := Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀
  let P₂ := Measure.pi fun _ : Fin n ↦ PXYZ
  let E_tail := Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
  have hE₂_m := (iterStageTwoGood_joint_meas (Θ := Fin n → 𝒳 × 𝒵) μX PXYZ gHat hgHat_meas
    (fun ω₁ ↦ (h𝒢 _ (hgHat_mem ω₁)).1) hCY hCH hsep_H hmeas_H hbdd_H hhStar_mem
    (δ_H := δ_n) (n := n)).2.2
  have hE₂_c : ∀ ω₁ ∈ E₁, P₂.real (iterStageTwoGood μX PXYZ (gHat ω₁) ℋ C_Y C_H δ_n M hStarFn)ᶜ ≤
      6 * (M : ℝ) * E_tail := fun ω₁ _ ↦
    (iterStageTwoGood_compl_le μX PZ hg₀ (h𝒢 _ (hgHat_mem ω₁)).1 PXYZ hjoint hCY hCH hmeas_H
      hbdd_H hhStar_mem hY_bdd hn hsep_H hcrit_X (hcrit_Z _ (hgHat_mem ω₁)) hnδ_H).trans
      (mul_le_mul_of_nonneg_left (exp_neg_div_le_of_le (by positivity) (by positivity)
        (show 40 * (1 + 2 * C_H) ≤ 40 * (1 + max C_G (2 * C_H))
          by linarith [le_max_right C_G (2 * C_H)])) (by positivity))
  have hdet_sub : { p : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      p.1 ∈ E₁ ∧ p.2 ∈ iterStageTwoGood μX PXYZ (gHat p.1) ℋ C_Y C_H δ_n M hStarFn } ⊆
      G_out := by
    rintro ⟨ω₁, ω₂⟩ ⟨hω₁, hω₂⟩ hHat hseq
    let a : ℕ → ℝ := fun j ↦ if hj : j ≤ M then
        ‖toLpX μX PZ hg₀ (hmeas_H _ (hseq.mem h0_mem j)) (hbdd_H _ (hseq.mem h0_mem j)) -
          toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem j hj)) (hbdd_H _ (hhStar_mem j hj))‖ ^ 2
      else 0
    have ha0 : a 0 = 0 := by
      have hz : ∀ {f : 𝒳 → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ C_H), f = 0 →
          toLpX μX PZ hg₀ hf hb = 0 := fun hf hb h ↦ by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_toLpX]; simp [h]
      simp [a, hz _ _ hseq.1, hz _ _ hhStar0]
    have hunroll := unroll_geometric_recursion ha0 (mul_nonneg hC_est hrate) hq2 fun k hk ↦ by
      simpa only [a, show k + 1 ≤ M from hk, Nat.le_of_lt (m := M) hk, ↓reduceDIte] using
        hStep hω₁ hseq.1 (fun j _ ↦ hseq.mem h0_mem j) hk
          (iterated_quadratic_step_of_mem_good μX PZ hg₀ (h𝒢 _ (hgHat_mem ω₁)).1 PXYZ hjoint hCY
            hCH hmeas_H hbdd_H hhStar_mem hα hα1 hδ hY_bdd hex hhStar0 hhStar_eq hω₂ hseq hk)
    simp only [a, le_rfl, ↓reduceDIte] at hunroll; have hpow : q ^ M ≤ (16 : ℝ) ^ (2 * M) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) M
    have hbias := (iterated_tikhonov_bias μX PZ hg₀ M hα hβ hsrc).1
    rw [← hhStar_eq M le_rfl] at hbias
    set hM := toLpX μX PZ hg₀ (hmeas_H _ (hseq.mem h0_mem M)) (hbdd_H _ (hseq.mem h0_mem M))
    set sM := toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem M le_rfl)) (hbdd_H _ (hhStar_mem M le_rfl))
    set h₀ := leastNormNPIV μX PZ g₀ hg₀ PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ hg₀ PXYZ hjoint) hCY hY_bdd hex
    have htri : ‖hM - h₀‖ ^ 2 ≤ 2 * ‖hM - sM‖ ^ 2 + 2 * ‖sM - h₀‖ ^ 2 := by
      have h1 := norm_sub_le (hM - sM) (h₀ - sM)
      rw [show (hM - sM) - (h₀ - sM) = hM - h₀ by abel, norm_sub_rev h₀ sM] at h1
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖hM - sM‖ - ‖sM - h₀‖)]
    have h1 : ‖hM - sM‖ ^ 2 ≤ 16 ^ (2 * M) * (C_est * rate) :=
      hunroll.trans (mul_le_mul_of_nonneg_right hpow (mul_nonneg hC_est hrate))
    have h2 : 0 ≤ 2 * C_est * α ^ min β (2 * (M : ℝ)) := by positivity
    have h3 : 0 ≤ 2 * ‖w₀‖ ^ 2 * (16 ^ (2 * M) * rate) := by positivity
    linarith only [htri, show 2 * ‖hM - sM‖ ^ 2 ≤ 2 * C_est * (16 ^ (2 * M) * rate) by linarith,
      show 2 * ‖sM - h₀‖ ^ 2 ≤ 2 * ‖w₀‖ ^ 2 * α ^ min β (2 * (M : ℝ)) by linarith, h2, h3]
  have hprod := measureReal_prod_subset_bounds P₁ P₂ hE₁_m hE₁ (by positivity) hE₂_m hE₂_c hdet_sub
  rw [show 2 * E_tail + 6 * (M : ℝ) * E_tail = tail by dsimp only [tail, E_tail]; ring] at hprod
  exact hprod
private lemma probReal_both_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} {tail : ℝ}
    (h : 1 - tail ≤ P.real A ∧ P.real Aᶜ ≤ tail) (hsub : A ⊆ B) :
    1 - tail ≤ P.real B ∧ P.real Bᶜ ≤ tail :=
  ⟨h.1.trans (measureReal_mono hsub), (measureReal_mono (compl_subset_compl.mpr hsub)).trans h.2⟩
private lemma tuned_rate_bound_of_rpow_eq {C rate α b γ δ_n : ℝ} {M : ℕ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ_n) (hrate : rate = δ_n ^ (2 * b / (2 + (2 - γ) * b)))
    (hαb : α ^ b = δ_n ^ (2 * b / (2 + (2 - γ) * b))) : C * (16 ^ (2 * M) * rate + α ^ b) ≤
      2 * C * 16 ^ (2 * M) * δ_n ^ (2 * b / (2 + (2 - γ) * b)) := by
  rw [hrate, hαb]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := 2 * M))
    (Real.rpow_nonneg hδ (2 * b / (2 + (2 - γ) * b)))]
end SharedEndToEnd
/-! ### 5. Iterative Regularized DeepIV with Conditional MLE -/
section IterativeMLE
variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
/-- Explicit polynomial prefactor for the iterative RDIV error bound under conditional MLE. -/
def iterMleConst (C₀ C_G C_Y C_H wNorm : ℝ) : ℝ := let C_mle := (1024 * C_G / C₀) ^ 2 + 1024 / C₀
  let A := 64 * (C_Y + C_H) * Real.sqrt (C_G / C₀) +
    (2 * C_Y + 4 * C_H) * (Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle +
    4 * C_H * Real.sqrt (C_G / C₀) * Real.sqrt C_mle
  8 * (iterQuadConst C_Y C_H + A ^ 2) + 2 * wNorm ^ 2
/-- Definitional formula for `iterMleConst`. -/
theorem iterMleConst_def (C₀ C_G C_Y C_H wNorm : ℝ) :
    iterMleConst C₀ C_G C_Y C_H wNorm = let C_mle := (1024 * C_G / C₀) ^ 2 + 1024 / C₀
      let A := 64 * (C_Y + C_H) * Real.sqrt (C_G / C₀) +
        (2 * C_Y + 4 * C_H) * (Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle +
        4 * C_H * Real.sqrt (C_G / C₀) * Real.sqrt C_mle
      8 * (iterQuadConst C_Y C_H + A ^ 2) + 2 * wNorm ^ 2 := by rfl
private lemma mle_iter_step_alg {α δ Q A x₁ x₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hQ : 0 ≤ Q)
    (hstep : (α / 2) * x₁ ^ 2 ≤ Q * δ ^ 2 + A * δ * x₁ + 8 * α * x₀ ^ 2) :
    x₁ ^ 2 ≤ 4 * (Q + A ^ 2) * (δ ^ 2 / α ^ 2) + 32 * x₀ ^ 2 := by
  have ham : A * δ * x₁ ≤ (α / 4) * x₁ ^ 2 + A ^ 2 * (δ ^ 2 / α) := by
    have hdiv := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (α * x₁ - 2 * A * δ)] :
      4 * α * (A * δ * x₁) ≤ α ^ 2 * x₁ ^ 2 + 4 * A ^ 2 * δ ^ 2) (by positivity : 0 ≤ 4 * α)
    have hL : 4 * α * (A * δ * x₁) / (4 * α) = A * δ * x₁ := by field_simp [hα.ne']
    have hR : (α ^ 2 * x₁ ^ 2 + 4 * A ^ 2 * δ ^ 2) / (4 * α) =
        (α / 4) * x₁ ^ 2 + A ^ 2 * (δ ^ 2 / α) := by field_simp [hα.ne']
    linarith only [hdiv, hL, hR]
  have hQ_le : Q * δ ^ 2 ≤ Q * (δ ^ 2 / α) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hα).mpr (by nlinarith [sq_nonneg δ])) hQ
  have hmul := mul_le_mul_of_nonneg_left (show (α / 4) * x₁ ^ 2 ≤
      (Q + A ^ 2) * (δ ^ 2 / α) + 8 * α * x₀ ^ 2 by linarith only [hstep, ham, hQ_le])
    (by positivity : 0 ≤ 4 / α)
  have hL' : (4 / α) * ((α / 4) * x₁ ^ 2) = x₁ ^ 2 := by field_simp [hα.ne']
  have hR' : (4 / α) * ((Q + A ^ 2) * (δ ^ 2 / α) + 8 * α * x₀ ^ 2) =
      4 * (Q + A ^ 2) * (δ ^ 2 / α ^ 2) + 32 * x₀ ^ 2 := by
    rw [mul_add, show (4 / α) * ((Q + A ^ 2) * (δ ^ 2 / α)) =
        4 * (Q + A ^ 2) * (δ ^ 2 / α ^ 2) by field_simp [hα.ne'],
      show (4 / α) * (8 * α * x₀ ^ 2) = 32 * x₀ ^ 2 by field_simp [hα.ne']; ring]
  linarith only [hmul, hL', hR']
section MleParams
variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
  {g₀ : 𝒳 → 𝒵 → ℝ} (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
  (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
  {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C₀ C_G C_Y C_H : ℝ} (hg₀_mem : g₀ ∈ 𝒢) (hC₀ : 0 < C₀)
  (hg₀_lb : ∀ x z, C₀ ≤ g₀ x z) (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
  (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) {β δ_n : ℝ} (hβ : 0 ≤ β)
  (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hex : HasNPIVSolution μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
    (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd)
  {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
  (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) β
    (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) w₀)
  {n M : ℕ} (hn : 0 < n) {ℋ : Set (𝒳 → ℝ)}
  (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
  (hsep_H : HasCountablePointwiseDense ℋ) (hmeas_H : ∀ h ∈ ℋ, Measurable h)
  (hbdd_H : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hStarFn : ℕ → 𝒳 → ℝ} (hhStar0 : hStarFn 0 = 0)
  (hhStar_mem : ∀ k ≤ M, hStarFn k ∈ ℋ)
  (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
  (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
  (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
  (hnδ : 2 * Real.log (2 + max C_G (2 * C_H) / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
  (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
  (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
  (hgHat_mle : ∀ ω₁, IsConditionalMLE ω₁ 𝒢 (gHat ω₁))
include hC₀ hg₀_lb hCH hβ hsrc hn hsep_G hsep_H hcrit_G hcrit_X hcrit_Z hnδ
  hgHat_meas hgHat_mle
/-- Finite-sample `L²(PX)` convergence rate for iterative RDIV with Stage-1 conditional MLE. -/
theorem iterated_rdiv_mle_rate {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hhStar_mem k hk))
      (hbdd_H _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) α (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) k) :
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail := (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2 α (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) - leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint)
            hCY hY_bdd hex‖ ^ 2 ≤ iterMleConst C₀ C_G C_Y C_H ‖w₀‖ *
            (16 ^ (2 * M) * (δ_n ^ 2 / α ^ 2) + α ^ min β (2 * (M : ℝ))) }
    1 - tail ≤ P_joint.real G ∧ P_joint.real Gᶜ ≤ tail := by
  intro P_joint tail G
  set hg₀ := (h𝒢 g₀ hg₀_mem).1; have hCG := pos_of_condDensity_le μX PZ hg₀ (h𝒢 g₀ hg₀_mem).2
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; have hδ := hcrit_G.1
  let C_mle := (1024 * C_G / C₀) ^ 2 + 1024 / C₀
  let A : ℝ := 64 * (C_Y + C_H) * Real.sqrt (C_G / C₀) +
    (2 * C_Y + 4 * C_H) * (Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle +
    4 * C_H * Real.sqrt (C_G / C₀) * Real.sqrt C_mle
  have hlog_le : ∀ {K : ℝ}, 0 ≤ K → K ≤ max C_G (2 * C_H) →
      2 * Real.log (2 + K / δ_n) ≤ (n : ℝ) * δ_n ^ 2 := fun hK hKM ↦
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right hKM hδ.le) 2)) (by norm_num)).trans hnδ
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := mle_wellSpecified_good_subset μX PZ hn hg₀_mem hC₀ hg₀_lb
    h𝒢 hsep_G hcrit_G (hlog_le hCG.le (le_max_left _ _))
  have hE₁_c' : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤
      2 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H))))) := by
    have hexp := exp_neg_div_le_of_le (num := (n : ℝ) * δ_n ^ 2) (by positivity) (by positivity)
      (show 40 * (1 + C_G) ≤ 40 * (1 + max C_G (2 * C_H)) by linarith [le_max_left C_G (2 * C_H)])
    rw [show -(1 / 40 : ℝ) * (n : ℝ) * δ_n ^ 2 / (1 + C_G) = -((n : ℝ) * δ_n ^ 2 / (40 * (1 + C_G)))
      by field_simp [(by positivity : 0 < 1 + C_G).ne']] at hE₁_c
    exact hE₁_c.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have hrate_raw := iter_rate_of_est_step μX PZ hg₀ PXYZ hjoint hCY hCH hα hα1 hβ hδ.le
    (C_est := 4 * (iterQuadConst C_Y C_H + A ^ 2)) (rate := δ_n ^ 2 / α ^ 2) (q := 32)
    (by dsimp only [iterQuadConst]; positivity) (by positivity) (by norm_num) (by norm_num)
    hY_bdd hex hsrc hn h𝒢 hsep_H hmeas_H hbdd_H hhStar0 hhStar_mem hhStar_eq hcrit_X
    hcrit_Z (hlog_le (by positivity) (le_max_right _ _))
    gHat hgHat_meas (fun ω₁ ↦ (hgHat_mle ω₁).1) hE₁_m hE₁_c' fun {ω₁} hω₁ {hHat} _ hhHat_mem
    {k} hk hrec ↦ by
      have hgH := (h𝒢 _ (hgHat_mle ω₁).1).1; have hgH_ub := (h𝒢 _ (hgHat_mle ω₁).1).2
      have hsqrtH : Real.sqrt (condSqHellinger μX PZ g₀ (gHat ω₁)) ≤ Real.sqrt C_mle * δ_n :=
        (Real.sqrt_le_sqrt (hE₁_sub hω₁ (gHat ω₁) (hgHat_mle ω₁))).trans_eq
          (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le])
      have hh1_mem := hhHat_mem (k + 1) hk; have hs1_mem := hhStar_mem (k + 1) hk
      have hh1_m := hmeas_H _ hh1_mem; have hh1_b := hbdd_H _ hh1_mem
      have hs1_m := hmeas_H _ hs1_mem; have hs1_b := hbdd_H _ hs1_mem
      set u₁ := toLpX μX PZ hg₀ hh1_m hh1_b - toLpX μX PZ hg₀ hs1_m hs1_b
      set u₀ := toLpX μX PZ hg₀ (hmeas_H _ (hhHat_mem k hk.le)) (hbdd_H _ (hhHat_mem k hk.le)) -
        toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem k hk.le)) (hbdd_H _ (hhStar_mem k hk.le))
      let dH : 𝒳 → ℝ := fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x; have hdiff_m := hh1_m.sub hs1_m
      have hdiff_b : ∀ x, |dH x| ≤ 2 * C_H := fun x ↦ by
        linarith [abs_sub (hHat (k + 1) x) (hStarFn (k + 1) x), hh1_b x, hs1_b x]
      have hl2_eq : l2Norm (marginalXMeasure μX PZ g₀) dH = ‖u₁‖ :=
        (norm_toLpX_sub_eq_l2Norm μX PZ hg₀ hh1_m hs1_m hh1_b hs1_b).symm
      have hT_bd : l2Norm PZ (condExpFn μX (gHat ω₁) dH) ≤ Real.sqrt (C_G / C₀) * ‖u₁‖ :=
        hl2_eq ▸ l2Norm_condExpFn_sub_le_sqrt_div μX PZ hg₀ hgH hC₀ hCG.le hg₀_lb hgH_ub
          hdiff_m hdiff_b
      have hL1_bd : ∫ z, |condExpFn μX (gHat ω₁) dH z - condExpFn μX g₀ dH z| ∂PZ ≤
          (Real.sqrt (C_G / C₀) + 1) * Real.sqrt C_mle * δ_n * ‖u₁‖ :=
        (hl2_eq ▸ mle_operator_l1_error_of_hellinger μX PZ hg₀ hgH hC₀ hg₀_lb hgH_ub hdiff_m
          (memLp_two_marginalXMeasure_of_bdd μX PZ hg₀ hdiff_m hdiff_b)).trans
          ((mul_le_mul_of_nonneg_left hsqrtH (by positivity)).trans_eq (by ring))
      have hRef_bd : l2Norm PZ (fun z ↦ condExpFn μX (gHat ω₁) (hStarFn (k + 1)) z -
          condExpFn μX g₀ (hStarFn (k + 1)) z) ≤ 2 * C_H * (Real.sqrt C_mle * δ_n) :=
        (condSqHellinger_def μX PZ g₀ (gHat ω₁) ▸ l2Norm_condExpFn_diff_le_two_mul_sqrt_hellinger
          μX PZ hg₀ hgH hs1_m hCH.le hs1_b).trans (mul_le_mul_of_nonneg_left hsqrtH (by positivity))
      have hlin : (α / 2) * ‖u₁‖ ^ 2 ≤
          iterQuadConst C_Y C_H * δ_n ^ 2 + A * δ_n * ‖u₁‖ + 8 * α * ‖u₀‖ ^ 2 := by
        have ht1 := mul_le_mul_of_nonneg_left hT_bd (by positivity : 0 ≤ 64 * (C_Y + C_H) * δ_n)
        have ht2 := mul_le_mul_of_nonneg_left hL1_bd (by positivity : 0 ≤ 2 * C_Y + 4 * C_H)
        have ht3 := mul_le_mul hT_bd hRef_bd (l2Norm_nonneg _ _) (by positivity)
        dsimp only [A, dH] at ht1 ht2 ht3 ⊢
        linarith only [hrec, ht1, ht2, ht3, sq_nonneg ‖condExpOp μX PZ g₀ hg₀ u₁‖]
      exact mle_iter_step_alg hα hα1 (by dsimp only [iterQuadConst]; positivity) hlin
  have hC : 2 * (4 * (iterQuadConst C_Y C_H + A ^ 2)) + 2 * ‖w₀‖ ^ 2 =
      iterMleConst C₀ C_G C_Y C_H ‖w₀‖ := by dsimp only [iterMleConst, A, C_mle]; ring
  exact probReal_both_mono P_joint hrate_raw fun ω hω hHat hseq ↦
    (hω hHat hseq).trans_eq (by rw [hC])
/-- Tuned iterative RDIV conditional-MLE rate with `α = δ_n ^ (2 / (2 + min β (2 * M)))`. -/
theorem iterated_rdiv_mle_tuned_rate (hδ1 : δ_n ≤ 1)
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hhStar_mem k hk))
      (hbdd_H _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) (δ_n ^ (2 / (2 + min β (2 * (M : ℝ)))))
        (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) k) :
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail := (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2
            (δ_n ^ (2 / (2 + min β (2 * (M : ℝ))))) (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) - leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint)
            hCY hY_bdd hex‖ ^ 2 ≤ 2 * iterMleConst C₀ C_G C_Y C_H ‖w₀‖ * 16 ^ (2 * M) *
            δ_n ^ (2 * min β (2 * (M : ℝ)) / (2 + min β (2 * (M : ℝ)))) }
    1 - tail ≤ P_joint.real G ∧ P_joint.real Gᶜ ≤ tail := by
  intro P_joint tail G
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ (h𝒢 g₀ hg₀_mem).1
  have hδ := hcrit_G.1; set b := min β (2 * (M : ℝ)); set α := δ_n ^ (2 / (2 + b))
  have hb : 0 ≤ b := le_min hβ (by positivity); have h2b : 0 < 2 + b := by linarith
  refine probReal_both_mono P_joint (iterated_rdiv_mle_rate μX PZ PXYZ hjoint hg₀_mem hC₀ hg₀_lb
    h𝒢 hCY hCH hβ hY_bdd hex hsrc hn hsep_G hsep_H hmeas_H hbdd_H hhStar0 hhStar_mem hcrit_G hcrit_X
    hcrit_Z hnδ gHat hgHat_meas hgHat_mle (Real.rpow_pos_of_pos hδ _)
    (Real.rpow_le_one hδ.le hδ1 (by positivity)) hhStar_eq) fun ω hω hHat hseq ↦
      (hω hHat hseq).trans ?_
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
    tuned_rate_bound_of_rpow_eq (by dsimp only [iterMleConst, iterQuadConst]; positivity) hδ.le
      (show δ_n ^ 2 / α ^ 2 = δ_n ^ (2 * b / (2 + (2 - 1) * b)) by
        rw [← Real.rpow_natCast δ_n 2, ← Real.rpow_natCast α 2,
          show α ^ ((2 : ℕ) : ℝ) = δ_n ^ (4 / (2 + b)) by
            dsimp only [α]; rw [← Real.rpow_mul hδ.le]; congr 1; push_cast; ring,
          ← Real.rpow_sub hδ]
        congr 1; push_cast; field_simp [h2b.ne']; ring)
      (by rw [← Real.rpow_mul hδ.le]; congr 1; ring) (M := M)
/-- Regime `β ≤ 2 * M` specialization of the tuned iterative RDIV conditional-MLE rate. -/
theorem iterated_rdiv_mle_tuned_rate_of_le_two_mul (hδ1 : δ_n ≤ 1) (hβM : β ≤ 2 * (M : ℝ))
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hhStar_mem k hk))
      (hbdd_H _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) (δ_n ^ (2 / (2 + β)))
        (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) k) :
    let P_joint :=
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail :=
      (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2 (δ_n ^ (2 / (2 + β))) (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ (h𝒢 g₀ hg₀_mem).1
            (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)) M))
            (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)) M)) -
          leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤
          2 * iterMleConst C₀ C_G C_Y C_H ‖w₀‖ * 16 ^ (2 * M) * δ_n ^ (2 * β / (2 + β)) }
    1 - tail ≤ P_joint.real G ∧ P_joint.real Gᶜ ≤ tail := by
  have hmin : min β (2 * (M : ℝ)) = β := min_eq_left hβM
  simpa only [hmin] using iterated_rdiv_mle_tuned_rate μX PZ PXYZ hjoint hg₀_mem hC₀ hg₀_lb h𝒢 hCY
    hCH hβ hY_bdd hex hsrc hn hsep_G hsep_H hmeas_H hbdd_H hhStar0 hhStar_mem hcrit_G hcrit_X
    hcrit_Z hnδ gHat hgHat_meas hgHat_mle hδ1 (by simpa only [hmin] using hhStar_eq)
end MleParams
end IterativeMLE
/-! ### 6. Iterative Regularized DeepIV with $\chi^2$-MLE -/
section IterativeChi2MLE
variable {𝒳 𝒵 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
/-- Explicit polynomial prefactor for iterative RDIV under conditional `χ²`-MLE. -/
def iterChi2Const (μXUniv C_G C_Y C_H wNorm : ℝ) : ℝ :=
  let R := Real.sqrt (μXUniv * (54 + 5184 * C_G)); let K₁ := 64 * (C_Y + C_H) + 2 * C_H * R
  let D₁ := iterQuadConst C_Y C_H + (1 / 4) * K₁ ^ 2 + 2 * C_H * K₁ * R
  let D₂ := (2 * C_Y + 4 * C_H) * R; 2 * (18 * D₁ + 9 + 36 * D₂ ^ 2) + 2 * wNorm ^ 2
/-- Definitional formula for `iterChi2Const`. -/
theorem iterChi2Const_def (μXUniv C_G C_Y C_H wNorm : ℝ) : iterChi2Const μXUniv C_G C_Y C_H wNorm =
      let R := Real.sqrt (μXUniv * (54 + 5184 * C_G)); let K₁ := 64 * (C_Y + C_H) + 2 * C_H * R
      let D₁ := iterQuadConst C_Y C_H + (1 / 4) * K₁ ^ 2 + 2 * C_H * K₁ * R
      let D₂ := (2 * C_Y + 4 * C_H) * R; 2 * (18 * D₁ + 9 + 36 * D₂ ^ 2) + 2 * wNorm ^ 2 := by rfl
private lemma chi2_iter_step_root {α γ δ_n D₁ D₂ x₁ x₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hδ : 0 ≤ δ_n) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hx₁ : 0 ≤ x₁)
    (hstep : (α / 2) * x₁ ^ 2 ≤ D₁ * δ_n ^ 2 + D₂ * δ_n * x₁ ^ γ + 8 * α * x₀ ^ 2) :
    x₁ ^ 2 ≤ (18 * D₁ + 9 + 36 * D₂ ^ 2) *
      max (δ_n ^ 2 / α ^ 2) ((δ_n / α) ^ (2 / (2 - γ))) + 144 * x₀ ^ 2 := by
  let c₁ := 2 * D₁ * (δ_n ^ 2 / α ^ 2) + 16 * x₀ ^ 2; let c₃ := 2 * D₂ * (δ_n / α)
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁]; positivity
  have hc₃ : 0 ≤ c₃ := by dsimp only [c₃]; positivity
  have h2γ : 0 < 2 - γ := by linarith
  have hdiv : x₁ ^ 2 ≤ c₁ + 0 * x₁ ^ (0 : ℝ) + c₃ * x₁ ^ γ := by
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 / α)
    have hL : (2 / α) * ((α / 2) * x₁ ^ 2) = x₁ ^ 2 := by field_simp [hα.ne']
    have hR : (2 / α) * (D₁ * δ_n ^ 2 + D₂ * δ_n * x₁ ^ γ + 8 * α * x₀ ^ 2) =
        2 * D₁ * (δ_n ^ 2 / α) + 2 * D₂ * (δ_n / α) * x₁ ^ γ + 16 * x₀ ^ 2 := by
      field_simp [hα.ne']; ring
    have hda : δ_n ^ 2 / α ≤ δ_n ^ 2 / α ^ 2 :=
      (div_le_div_iff₀ hα (sq_pos_of_pos hα)).mpr
        (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg δ_n))
    have hd1 := mul_le_mul_of_nonneg_left hda (by positivity : 0 ≤ 2 * D₁)
    linarith only [hmul, hL, hR, hd1, show (0 : ℝ) * x₁ ^ (0 : ℝ) = 0 from zero_mul _,
      show c₁ = 2 * D₁ * (δ_n ^ 2 / α ^ 2) + 16 * x₀ ^ 2 from rfl,
      show c₃ = 2 * D₂ * (δ_n / α) from rfl]
  have hroot := le_three_mul_max_of_sq_le_add_rpow hc₁ le_rfl hc₃ ⟨le_rfl, zero_le_one⟩
    ⟨hγ0, hγ1⟩ hdiv
  rw [Real.zero_rpow (by norm_num : (1 : ℝ) / (2 - 0) ≠ 0),
    max_eq_right (Real.rpow_nonneg hc₃ _)] at hroot
  have hsq_u : x₁ ^ 2 ≤ 9 * c₁ + 9 * c₃ ^ (2 / (2 - γ)) := by
    have hpow2 : (c₃ ^ (1 / (2 - γ))) ^ 2 = c₃ ^ (2 / (2 - γ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc₃]; congr 1; push_cast; ring
    have hmax_sq : (max (Real.sqrt c₁) (c₃ ^ (1 / (2 - γ)))) ^ 2 ≤ c₁ + c₃ ^ (2 / (2 - γ)) := by
      rcases le_total (Real.sqrt c₁) (c₃ ^ (1 / (2 - γ))) with h1 | h1
      · rw [max_eq_right h1, hpow2]; linarith only [hc₁]
      · rw [max_eq_left h1, Real.sq_sqrt hc₁]; linarith only [Real.rpow_nonneg hc₃ (2 / (2 - γ))]
    have hsq3 : x₁ ^ 2 ≤ (3 * max (Real.sqrt c₁) (c₃ ^ (1 / (2 - γ)))) ^ 2 :=
      pow_le_pow_left₀ hx₁ hroot 2
    linarith only [hsq3, hmax_sq, show (3 * max (Real.sqrt c₁) (c₃ ^ (1 / (2 - γ)))) ^ 2 =
      9 * (max (Real.sqrt c₁) (c₃ ^ (1 / (2 - γ)))) ^ 2 by ring]
  have hc₃_le : c₃ ^ (2 / (2 - γ)) ≤ (1 + 4 * D₂ ^ 2) * (δ_n / α) ^ (2 / (2 - γ)) := by
    rw [show c₃ = (2 * D₂) * (δ_n / α) by rfl, Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    rcases le_total (2 * D₂) 1 with hle | hge
    · exact (Real.rpow_le_one (by positivity) hle (by positivity)).trans
        (by linarith [sq_nonneg D₂])
    · exact (Real.rpow_le_rpow_of_exponent_le hge
        (show 2 / (2 - γ) ≤ 2 from (div_le_iff₀ h2γ).mpr (by linarith))).trans
        (by rw [Real.rpow_two]; linarith)
  have hc3m := mul_le_mul_of_nonneg_left hc₃_le (by norm_num : (0 : ℝ) ≤ 9)
  have hmL := mul_le_mul_of_nonneg_left
    (le_max_left (δ_n ^ 2 / α ^ 2) ((δ_n / α) ^ (2 / (2 - γ)))) (by positivity : 0 ≤ 18 * D₁)
  have hmR := mul_le_mul_of_nonneg_left (le_max_right (δ_n ^ 2 / α ^ 2) ((δ_n / α) ^ (2 / (2 - γ))))
    (by positivity : 0 ≤ 9 + 36 * D₂ ^ 2)
  dsimp only [c₁] at hsq_u; linarith only [hsq_u, hc3m, hmL, hmR]
section Chi2Params
variable (μX : Measure 𝒳) (PZ : Measure 𝒵) [IsFiniteMeasure μX] [IsProbabilityMeasure PZ]
  {g₀ : 𝒳 → 𝒵 → ℝ} (PXYZ : Measure (𝒳 × ℝ × 𝒵)) [IsProbabilityMeasure PXYZ]
  (hjoint : PXYZ.map (fun p : 𝒳 × ℝ × 𝒵 ↦ (p.1, p.2.2)) = jointXZMeasure μX PZ g₀)
  {𝒢 : Set (𝒳 → 𝒵 → ℝ)} {C_G C_Y C_H β γ δ_n : ℝ} (hg₀_mem : g₀ ∈ 𝒢)
  (h𝒢 : ∀ g ∈ 𝒢, IsCondDensity μX g ∧ ∀ x z, g x z ≤ C_G)
  (hCY : 0 ≤ C_Y) (hCH : 0 < C_H) (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hY_bdd : ∀ᵐ p ∂PXYZ, |p.2.1| ≤ C_Y) (hex : HasNPIVSolution μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
    (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd)
  {w₀ : Lp ℝ 2 (marginalXMeasure μX PZ g₀)}
  (hsrc : ContinuousLinearMap.SatisfiesSourceCond (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) β
    (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
      (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) w₀)
  {n M : ℕ} (hn : 0 < n) {ℋ : Set (𝒳 → ℝ)} (hsmooth : IsGammaSmooth μX PZ g₀ ℋ γ)
  (hsep_G : HasCountablePointwiseDense (Function.uncurry '' 𝒢))
  (hsep_H : HasCountablePointwiseDense ℋ) (hmeas_H : ∀ h ∈ ℋ, Measurable h)
  (hbdd_H : ∀ h ∈ ℋ, ∀ x, |h x| ≤ C_H) {hStarFn : ℕ → 𝒳 → ℝ} (hhStar0 : hStarFn 0 = 0)
  (hhStar_mem : ∀ k ≤ M, hStarFn k ∈ ℋ)
  (hcrit_G : IsCriticalRadius (jointXZMeasure μX PZ g₀) n (Function.uncurry '' 𝒢) δ_n)
  (hcrit_sq : IsCriticalRadius PZ n (condDensitySqNorm μX '' 𝒢) δ_n)
  (hcrit_X : IsCriticalRadius (marginalXMeasure μX PZ g₀) n ℋ δ_n)
  (hcrit_Z : ∀ g ∈ 𝒢, IsCriticalRadius PZ n (condExpFn μX g '' ℋ) δ_n)
  (hnδ : 2 * Real.log (2 + 2 * C_H / δ_n) ≤ (n : ℝ) * δ_n ^ 2)
  (gHat : (Fin n → 𝒳 × 𝒵) → 𝒳 → 𝒵 → ℝ)
  (hgHat_meas : Measurable (fun p : (Fin n → 𝒳 × 𝒵) × 𝒳 × 𝒵 ↦ gHat p.1 p.2.1 p.2.2))
  (hgHat_chi2 : ∀ ω₁, IsChi2MLE μX ω₁ 𝒢 (gHat ω₁))
include hCH hβ hγ0 hγ1 hsrc hn hsmooth hsep_G hsep_H hcrit_G hcrit_sq hcrit_X hcrit_Z hnδ
  hgHat_meas hgHat_chi2
/-- Finite-sample `L²(PX)` convergence rate for iterative RDIV with Stage-1 `χ²`-MLE. -/
theorem iterated_rdiv_chi2MLE_rate {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hhStar_mem k hk))
      (hbdd_H _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) α (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) k) :
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail := (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2 α (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) - leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint)
            hCY hY_bdd hex‖ ^ 2 ≤ iterChi2Const (μX.real univ) C_G C_Y C_H ‖w₀‖ *
            (16 ^ (2 * M) * max (δ_n ^ 2 / α ^ 2) ((δ_n / α) ^ (2 / (2 - γ))) +
              α ^ min β (2 * (M : ℝ))) }
    1 - tail ≤ P_joint.real G ∧ P_joint.real Gᶜ ≤ tail := by
  intro P_joint tail G
  set hg₀ := (h𝒢 g₀ hg₀_mem).1; have hg₀_ub := (h𝒢 g₀ hg₀_mem).2
  have hCG := pos_of_condDensity_le μX PZ hg₀ hg₀_ub
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ hg₀; have hδ := hcrit_G.1
  let R := Real.sqrt (μX.real univ * (54 + 5184 * C_G)); let K₁ := 64 * (C_Y + C_H) + 2 * C_H * R
  let D₁ := iterQuadConst C_Y C_H + (1 / 4) * K₁ ^ 2 + 2 * C_H * K₁ * R
  let D₂ := (2 * C_Y + 4 * C_H) * R
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _; have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hD₁_nn : 0 ≤ D₁ := by dsimp only [D₁, iterQuadConst]; positivity
  have hD₂_nn : 0 ≤ D₂ := by dsimp only [D₂]; positivity
  obtain ⟨E₁, hE₁_m, hE₁_c, hE₁_sub⟩ := chi2MLE_l2_good_subset μX PZ hn hg₀ hg₀_ub h𝒢 hg₀_mem
    (by simp [condL2DensitySq_def] : condL2DensitySq μX PZ g₀ g₀ ≤ 0) hsep_G hcrit_G hcrit_sq
  have hE₁_c' : (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).real E₁ᶜ ≤
      2 * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H))))) := by
    have hexp := exp_neg_div_le_of_le (num := (n : ℝ) * δ_n ^ 2) (by positivity) (by positivity)
      (show 2 * (1 + 18 * C_G) ≤ 40 * (1 + max C_G (2 * C_H))
        by linarith [le_max_left C_G (2 * C_H)])
    rw [show -(1 / (2 * (1 + 18 * C_G))) * (n : ℝ) * δ_n ^ 2 =
      -((n : ℝ) * δ_n ^ 2 / (2 * (1 + 18 * C_G)))
      by field_simp [(by positivity : 0 < 1 + 18 * C_G).ne']] at hE₁_c
    exact hE₁_c.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have hrate_raw := iter_rate_of_est_step μX PZ hg₀ PXYZ hjoint hCY hCH hα hα1 hβ hδ.le
    (C_est := 18 * D₁ + 9 + 36 * D₂ ^ 2)
    (rate := max (δ_n ^ 2 / α ^ 2) ((δ_n / α) ^ (2 / (2 - γ)))) (q := 144) (by positivity)
    (le_trans (by positivity) (le_max_left _ _)) (by norm_num) (by norm_num) hY_bdd hex hsrc hn
    h𝒢 hsep_H hmeas_H hbdd_H hhStar0 hhStar_mem hhStar_eq hcrit_X hcrit_Z hnδ
    gHat hgHat_meas (fun ω₁ ↦ (hgHat_chi2 ω₁).1) hE₁_m hE₁_c' fun {ω₁} hω₁ {hHat} _ hhHat_mem
    {k} hk hrec ↦ by
      have hω₁' : condL2DensitySq μX PZ g₀ (gHat ω₁) ≤ (54 + 5184 * C_G) * δ_n ^ 2 :=
        (hE₁_sub hω₁ (gHat ω₁) (hgHat_chi2 ω₁)).trans_eq (by ring)
      have hgH := (h𝒢 _ (hgHat_chi2 ω₁).1).1; have hgH_ub := (h𝒢 _ (hgHat_chi2 ω₁).1).2
      have hop_l2 : ∀ {f : 𝒳 → ℝ} {Mf : ℝ}, Measurable f → 0 ≤ Mf → (∀ x, |f x| ≤ Mf) →
          l2Norm PZ (fun z ↦ condExpFn μX (gHat ω₁) f z - condExpFn μX g₀ f z) ≤ Mf * (R * δ_n) :=
        fun {f Mf} hf hMf hfb ↦ by
          have hbr := chi2MLE_operator_l2_error_of_l2 μX PZ hg₀ hgH hg₀_ub hgH_ub hf hfb
          have hsq : (l2Norm PZ (fun z ↦ condExpFn μX (gHat ω₁) f z - condExpFn μX g₀ f z)) ^ 2 ≤
              (Mf * (R * δ_n)) ^ 2 := by
            rw [l2Norm_sq, mul_pow, mul_pow,
              Real.sq_sqrt (mul_nonneg measureReal_nonneg (by positivity))]
            exact (hbr.1.trans hbr.2).trans ((mul_le_mul_of_nonneg_left hω₁'
              (mul_nonneg measureReal_nonneg (sq_nonneg Mf))).trans_eq (by ring))
          nlinarith [l2Norm_nonneg PZ (fun z ↦ condExpFn μX (gHat ω₁) f z - condExpFn μX g₀ f z),
            mul_nonneg hMf (mul_nonneg hR_nn hδ.le)]
      have hh1_mem := hhHat_mem (k + 1) hk; have hs1_mem := hhStar_mem (k + 1) hk
      have hh1_m := hmeas_H _ hh1_mem; have hh1_b := hbdd_H _ hh1_mem
      have hs1_m := hmeas_H _ hs1_mem; have hs1_b := hbdd_H _ hs1_mem
      set u₁ := toLpX μX PZ hg₀ hh1_m hh1_b - toLpX μX PZ hg₀ hs1_m hs1_b
      set u₀ := toLpX μX PZ hg₀ (hmeas_H _ (hhHat_mem k hk.le)) (hbdd_H _ (hhHat_mem k hk.le)) -
        toLpX μX PZ hg₀ (hmeas_H _ (hhStar_mem k hk.le)) (hbdd_H _ (hhStar_mem k hk.le))
      let dH : 𝒳 → ℝ := fun x ↦ hHat (k + 1) x - hStarFn (k + 1) x; have hdiff_m := hh1_m.sub hs1_m
      have hdiff_b : ∀ x, |dH x| ≤ 2 * C_H := fun x ↦ by
        linarith [abs_sub (hHat (k + 1) x) (hStarFn (k + 1) x), hh1_b x, hs1_b x]
      have hl2_eq : l2Norm (marginalXMeasure μX PZ g₀) dH = ‖u₁‖ :=
        (norm_toLpX_sub_eq_l2Norm μX PZ hg₀ hh1_m hs1_m hh1_b hs1_b).symm
      have hL1_sm : ∫ z, |condExpFn μX (gHat ω₁) dH z - condExpFn μX g₀ dH z| ∂PZ ≤
          R * δ_n * ‖u₁‖ ^ γ := by
        have hcs := integral_abs_mul_le_l2Norm_mul (memLp_const (1 : ℝ) (μ := PZ))
          ((memLp_two_condExpFn_of_bdd μX PZ hgH hdiff_m hdiff_b).sub
            (memLp_two_condExpFn_of_bdd μX PZ hg₀ hdiff_m hdiff_b))
        rw [show l2Norm PZ (fun _ : 𝒵 ↦ (1 : ℝ)) = 1 by simp [l2Norm_def], one_mul] at hcs
        simp only [one_mul, Pi.sub_apply] at hcs
        exact hcs.trans ((hop_l2 hdiff_m (Real.rpow_nonneg (norm_nonneg u₁) γ) fun x ↦
          hl2_eq ▸ hsmooth _ hh1_mem _ hs1_mem x).trans_eq (mul_comm _ _))
      have hTri : l2Norm PZ (condExpFn μX (gHat ω₁) dH) ≤
          ‖condExpOp μX PZ g₀ hg₀ u₁‖ + 2 * C_H * (R * δ_n) :=
        (l2Norm_condExpFn_sub_le_norm_condExpOp_add μX PZ hg₀ hgH hh1_m hs1_m hh1_b hs1_b).trans
          (add_le_add_right (hop_l2 hdiff_m (by positivity : 0 ≤ 2 * C_H) hdiff_b) _)
      have hcross : 64 * (C_Y + C_H) * δ_n * l2Norm PZ (condExpFn μX (gHat ω₁) dH) +
          2 * l2Norm PZ (condExpFn μX (gHat ω₁) dH) *
            l2Norm PZ (fun z ↦ condExpFn μX (gHat ω₁) (hStarFn (k + 1)) z -
              condExpFn μX g₀ (hStarFn (k + 1)) z) ≤
          ‖condExpOp μX PZ g₀ hg₀ u₁‖ ^ 2 + ((1 / 4) * K₁ ^ 2 + 2 * C_H * K₁ * R) * δ_n ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_left (hop_l2 hs1_m hCH.le hs1_b)
          (mul_nonneg zero_le_two (l2Norm_nonneg PZ (condExpFn μX (gHat ω₁) dH)))
        have hm2 := mul_le_mul_of_nonneg_left hTri (mul_nonneg hK₁_nn hδ.le)
        dsimp only [K₁] at hm2 ⊢
        nlinarith [sq_nonneg (‖condExpOp μX PZ g₀ hg₀ u₁‖ - (1 / 2) * K₁ * δ_n)]
      have hα_u₁ : (α / 2) * ‖u₁‖ ^ 2 ≤ D₁ * δ_n ^ 2 + D₂ * δ_n * ‖u₁‖ ^ γ + 8 * α * ‖u₀‖ ^ 2 := by
        have hL1_mul := mul_le_mul_of_nonneg_left hL1_sm (by positivity : 0 ≤ 2 * C_Y + 4 * C_H)
        dsimp only [D₁, D₂, dH] at hL1_mul hcross ⊢; linarith only [hrec, hL1_mul, hcross]
      exact chi2_iter_step_root hα hα1 hγ0 hγ1 hδ.le hD₁_nn hD₂_nn (norm_nonneg u₁) hα_u₁
  exact probReal_both_mono P_joint hrate_raw fun ω hω hHat hseq ↦ (hω hHat hseq).trans_eq
    (by dsimp only [iterChi2Const, D₁, D₂, K₁, R])
/-- Tuned iterative RDIV `χ²`-MLE rate with `α = δ_n ^ (2 / (2 + (2 - γ) * min β (2 * M)))`. -/
theorem iterated_rdiv_chi2MLE_tuned_rate (hδ1 : δ_n ≤ 1)
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hhStar_mem k hk))
      (hbdd_H _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) (δ_n ^ (2 / (2 + (2 - γ) * min β (2 * (M : ℝ)))))
        (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) k) :
    let P_joint := (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod
      (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail := (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2
            (δ_n ^ (2 / (2 + (2 - γ) * min β (2 * (M : ℝ))))) (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0
            (Nat.zero_le M)) M)) - leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint)
            hCY hY_bdd hex‖ ^ 2 ≤
          2 * iterChi2Const (μX.real univ) C_G C_Y C_H ‖w₀‖ * 16 ^ (2 * M) *
            δ_n ^ (2 * min β (2 * (M : ℝ)) / (2 + (2 - γ) * min β (2 * (M : ℝ)))) }
    1 - tail ≤ P_joint.real G ∧ P_joint.real Gᶜ ≤ tail := by
  intro P_joint tail G
  have hPXZ_prob := isProbabilityMeasure_jointXZMeasure μX PZ (h𝒢 g₀ hg₀_mem).1
  have hδ := hcrit_G.1; set b := min β (2 * (M : ℝ)); set α := δ_n ^ (2 / (2 + (2 - γ) * b))
  have hb : 0 ≤ b := le_min hβ (by positivity); have h2γ : 0 < 2 - γ := by linarith
  have hden : 0 < 2 + (2 - γ) * b := by nlinarith
  have hα : 0 < α := Real.rpow_pos_of_pos hδ _; have hδ_le_α : δ_n ≤ α := by
    conv_lhs => rw [← Real.rpow_one δ_n]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ((div_le_one hden).mpr (by nlinarith))
  refine probReal_both_mono P_joint (iterated_rdiv_chi2MLE_rate μX PZ PXYZ hjoint hg₀_mem h𝒢 hCY
    hCH hβ hγ0 hγ1 hY_bdd hex hsrc hn hsmooth hsep_G hsep_H hmeas_H hbdd_H hhStar0 hhStar_mem
    hcrit_G hcrit_sq hcrit_X hcrit_Z hnδ gHat hgHat_meas hgHat_chi2 hα
    (Real.rpow_le_one hδ.le hδ1 (by positivity)) hhStar_eq) fun ω hω hHat hseq ↦
      (hω hHat hseq).trans ?_
  refine tuned_rate_bound_of_rpow_eq (by dsimp only [iterChi2Const, iterQuadConst]; positivity)
    hδ.le ?_ (by rw [show α = δ_n ^ (2 / (2 + (2 - γ) * b)) by rfl, ← Real.rpow_mul hδ.le]
                 congr 1; ring) (M := M)
  have hsq_le : δ_n ^ 2 / α ^ 2 ≤ (δ_n / α) ^ (2 / (2 - γ)) := by
    rw [← div_pow, ← Real.rpow_natCast (δ_n / α) 2]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hδ hα) ((div_le_one hα).mpr hδ_le_α)
      (by push_cast; exact (div_le_iff₀ h2γ).mpr (by linarith))
  have hratio : δ_n / α = δ_n ^ ((2 - γ) * b / (2 + (2 - γ) * b)) := by
    rw [show δ_n / α = δ_n ^ (1 : ℝ) / δ_n ^ (2 / (2 + (2 - γ) * b)) by rw [Real.rpow_one],
      ← Real.rpow_sub hδ]; congr 1; field_simp [hden.ne']; ring
  rw [max_eq_right hsq_le, hratio, ← Real.rpow_mul hδ.le]; congr 1; dsimp only [b]
  field_simp [h2γ.ne', hden.ne']
/-- Regime `β ≤ 2 * M` specialization of the tuned iterative RDIV `χ²`-MLE rate. -/
theorem iterated_rdiv_chi2MLE_tuned_rate_of_le_two_mul (hδ1 : δ_n ≤ 1) (hβM : β ≤ 2 * (M : ℝ))
    (hhStar_eq : ∀ k (hk : k ≤ M), toLpX μX PZ (h𝒢 g₀ hg₀_mem).1 (hmeas_H _ (hhStar_mem k hk))
      (hbdd_H _ (hhStar_mem k hk)) = ContinuousLinearMap.iteratedTikhonovSeq
        (condExpOp μX PZ g₀ (h𝒢 g₀ hg₀_mem).1) (δ_n ^ (2 / (2 + (2 - γ) * β)))
        (leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
          (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex) k) :
    let P_joint :=
      (Measure.pi fun _ : Fin n ↦ jointXZMeasure μX PZ g₀).prod (Measure.pi fun _ : Fin n ↦ PXYZ)
    let tail :=
      (2 + 6 * (M : ℝ)) * Real.exp (-((n : ℝ) * δ_n ^ 2 / (40 * (1 + max C_G (2 * C_H)))))
    let G := { ω : (Fin n → 𝒳 × 𝒵) × (Fin n → 𝒳 × ℝ × 𝒵) |
      ∀ hHat (hseq : IsEmpIterTikhonovSeq μX ω.2 (δ_n ^ (2 / (2 + (2 - γ) * β))) (gHat ω.1) ℋ hHat),
        ‖toLpX μX PZ (h𝒢 g₀ hg₀_mem).1
            (hmeas_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)) M))
            (hbdd_H _ (hseq.mem (hhStar0 ▸ hhStar_mem 0 (Nat.zero_le M)) M)) -
          leastNormNPIV μX PZ g₀ (h𝒢 g₀ hg₀_mem).1 PXYZ
            (map_projZ_eq_of_map_projXZ μX PZ (h𝒢 g₀ hg₀_mem).1 PXYZ hjoint) hCY hY_bdd hex‖ ^ 2 ≤
          2 * iterChi2Const (μX.real univ) C_G C_Y C_H ‖w₀‖ * 16 ^ (2 * M) *
            δ_n ^ (2 * β / (2 + (2 - γ) * β)) }
    1 - tail ≤ P_joint.real G ∧ P_joint.real Gᶜ ≤ tail := by
  have hmin : min β (2 * (M : ℝ)) = β := min_eq_left hβM
  simpa only [hmin] using iterated_rdiv_chi2MLE_tuned_rate μX PZ PXYZ hjoint hg₀_mem h𝒢 hCY hCH
    hβ hγ0 hγ1 hY_bdd hex hsrc hn hsmooth hsep_G hsep_H hmeas_H hbdd_H hhStar0 hhStar_mem hcrit_G
    hcrit_sq hcrit_X hcrit_Z hnδ gHat hgHat_meas hgHat_chi2 hδ1
    (by simpa only [hmin] using hhStar_eq)
end Chi2Params
end IterativeChi2MLE
end Papers.arxiv_2403_04236
