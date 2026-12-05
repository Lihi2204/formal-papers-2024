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

public import Papers.arxiv_2405_20737.ExactCalculations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Generalized Composition, Product, Quotient, and Reciprocal Rules

This module formalizes Theorems 5.1 and Corollary 5.2 from Section 5 of Le Phuoc Hai, Felipe Lara,
and Boris S. Mordukhovich, *Regular Subgradients of Marginal Functions with Applications to Calculus
and Bilevel Programming* (`arXiv:2405.20737`), under standard Lean axioms across real
seminormed and normed spaces. Theorems 5.3–5.4, Lemma 5.5, and Corollary 5.6 live in
`Papers.«arxiv-2405.20737».ScalarChainCalculus`.

## Main declarations

- Generalized compositions: `frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_hasFDerivAt`,
  `frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_hasFDerivAt`,
  `frechetSingularSubdiff_comp_coe_eq_zero_of_hasFDerivAt`, and `DifferentiableAt`/`toReal` forms.
- Product, quotient, and reciprocal rules: `frechetSubdiff_mul_eq`,
  `frechetSingularSubdiff_mul_eq_zero`, `frechetSubdiff_mul_eq_of_hasFDerivAt`,
  `frechetSubdiff_div_eq`, `frechetSingularSubdiff_div_eq_zero`,
  `frechetSubdiff_div_eq_of_hasFDerivAt`, `frechetSubdiff_inv_eq`,
  `frechetSingularSubdiff_inv_eq_zero`, and `IsERealCalmAt` counterparts.

## Source correspondence

Read against `main.tex` (Section 5, lines 975–1060):
- Theorem 5.1 (`\label{Theo12232023}`, lines 990–1011): generalized composition equalities.
- Corollary 5.2 (`\label{product}`, lines 1015–1060): product, quotient, and reciprocal rules.

## Formalization notes

None for Theorems 5.1 and Corollary 5.2.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_2405_20737

/-! ### Private Helpers -/

private lemma clm_apply_eq_zero_of_norm_eq_zero {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : E →L[ℝ] ℝ) {v : E} (hv : ‖v‖ = 0) : ξ v = 0 :=
  norm_le_zero_iff.1 (by simpa [hv] using ξ.le_opNorm v)

private lemma clm_apply_nonpos_of_eventually_le_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : E →L[ℝ] ℝ} {xBar : E}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar, ξ (y - xBar) ≤ ε * ‖y - xBar‖) (v : E) :
    ξ v ≤ 0 := by
  by_cases hv : ‖v‖ = 0
  · rw [clm_apply_eq_zero_of_norm_eq_zero ξ hv]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (h (η / ‖v‖) (div_pos hη hv_pos))
    let t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have htv_lt : dist (xBar + t • v) xBar < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        show t * ‖v‖ = δ / 2 by dsimp [t]; field_simp [hv_pos.ne']]
      exact half_lt_self hδ
    have hineq := hball htv_lt
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hineq
    have hineq' : t * ξ v ≤ t * η := by
      calc t * ξ v ≤ (η / ‖v‖) * (t * ‖v‖) := hineq
        _ = t * η := by field_simp [hv_pos.ne']
    linarith [(mul_le_mul_iff_right₀ ht_pos).1 hineq']

/-- A continuous linear functional bounded above by $\varepsilon \|y - \bar{x}\|$ near
$\bar{x}$ for every $\varepsilon > 0$ vanishes identically. -/
theorem clm_eq_zero_of_eventually_le_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : E →L[ℝ] ℝ} {xBar : E}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar, ξ (y - xBar) ≤ ε * ‖y - xBar‖) :
    ξ = 0 := by
  ext v
  have h1 := clm_apply_nonpos_of_eventually_le_norm h v
  have h2 := clm_apply_nonpos_of_eventually_le_norm h (-v)
  rw [ξ.map_neg] at h2; change ξ v = 0; linarith

private lemma mem_singleton_add_iff {E : Type*} [AddCommGroup E] {a u : E} {S : Set E} :
    u ∈ ({a} : Set E) + S ↔ u - a ∈ S := by
  rw [Set.singleton_add, Set.mem_image]
  exact ⟨fun ⟨w, hw, hwu⟩ ↦ by subst hwu; simpa [add_sub_cancel_left] using hw,
    fun h ↦ ⟨u - a, h, add_sub_cancel a u⟩⟩

private lemma smul_neg_set {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (S : Set E) :
    c • (-S) = (-c) • S := by
  ext x; simp only [Set.mem_smul_set, Set.mem_neg]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ ⟨-w, by simpa using hw, by simpa [smul_neg, neg_smul] using hwx⟩,
    fun ⟨w, hw, hwx⟩ ↦ ⟨-w, by simpa using hw, by simpa [smul_neg, neg_smul] using hwx⟩⟩

private lemma hasFDerivAt_const_mul_seminormed {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {xBar : E} (hf : HasFDerivAt f f' xBar)
    (c : ℝ) : HasFDerivAt (fun x ↦ c * f x) (c • f') xBar := by
  rw [hasFDerivAt_iff_isLittleO] at hf ⊢
  refine (hf.const_smul_left c).congr_left fun x ↦ ?_
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]; ring

/-- Local invariance of `VariationalAnalysis.frechetSubdiff` under eventually equal functions. -/
theorem frechetSubdiff_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    VariationalAnalysis.frechetSubdiff f x = VariationalAnalysis.frechetSubdiff g x := by
  ext ξ; simp only [VariationalAnalysis.mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

/-- Local invariance of `frechetSingularSubdiff` under eventually equal functions. -/
theorem frechetSingularSubdiff_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → EReal} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    frechetSingularSubdiff f x = frechetSingularSubdiff g x := by
  suffices hsub : ∀ {a b : E → EReal}, a =ᶠ[𝓝 x] b →
      frechetSingularSubdiff a x ⊆ frechetSingularSubdiff b x from
    Subset.antisymm (hsub hfg) (hsub hfg.symm)
  intro a b hab ξ hξ
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hab
  rw [mem_frechetSingularSubdiff_iff_exists_pos] at hξ ⊢
  refine ⟨hab.eq_of_nhds ▸ hξ.1, hab.eq_of_nhds ▸ hξ.2.1, fun ε hε ↦ ?_⟩
  obtain ⟨γ, hγ, hγ_ineq⟩ := hξ.2.2 ε hε
  refine ⟨min γ r, lt_min hγ hr, fun y β hby hmax ↦ ?_⟩
  have hyr : dist y x < r := by
    rw [dist_eq_norm]; exact (le_max_left _ _).trans_lt (hmax.trans_le (min_le_right _ _))
  rw [← hab.eq_of_nhds] at hmax ⊢
  exact hγ_ineq y β ((hball hyr).symm ▸ hby) (hmax.trans_le (min_le_left _ _))

/-- The regular subdifferential of any constant real-valued function is `{0}`. -/
theorem frechetSubdiff_const_coe {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (xBar : E) :
    VariationalAnalysis.frechetSubdiff (fun _ : E ↦ (c : EReal)) xBar = {0} := by
  ext ξ; rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff, mem_singleton_iff]
  refine ⟨fun h ↦ clm_eq_zero_of_eventually_le_norm fun ε hε ↦ (h ε hε).mono fun _ hy ↦ by linarith,
    fun h _ _ ↦ Eventually.of_forall fun _ ↦ by
      rw [h]; simp only [zero_apply, add_zero, tsub_le_iff_right, le_add_iff_nonneg_right]
      positivity⟩

private lemma ereal_coe_mul_le_iff_of_pos {lam : ℝ} (hlam : 0 < lam) (r : ℝ) (z : EReal) :
    ((lam * r : ℝ) : EReal) ≤ (lam : EReal) * z ↔ (r : EReal) ≤ z := by
  induction z with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hlam)]
    simp only [le_bot_iff, EReal.coe_ne_bot]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hlam)]; simp only [le_top]
  | coe s => rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
      mul_le_mul_iff_right₀ hlam]

private lemma ereal_coe_mul_ne_bot_iff_of_pos {lam : ℝ} (hlam : 0 < lam) (z : EReal) :
    (lam : EReal) * z ≠ ⊥ ↔ z ≠ ⊥ := by
  induction z with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hlam)]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hlam)]
  | coe s => rw [← EReal.coe_mul]; simp only [ne_eq, EReal.coe_ne_bot]

private lemma ereal_coe_mul_ne_top_iff_of_pos {lam : ℝ} (hlam : 0 < lam) (z : EReal) :
    (lam : EReal) * z ≠ ⊤ ↔ z ≠ ⊤ := by
  induction z with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hlam)]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hlam)]
  | coe s => rw [← EReal.coe_mul]; simp only [ne_eq, EReal.coe_ne_top]

private lemma ereal_coe_mul_toReal_of_pos {lam : ℝ} (hlam : 0 < lam) (z : EReal) :
    ((lam : EReal) * z).toReal = lam * z.toReal := by
  induction z with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hlam)]; simp
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hlam)]; simp
  | coe s => rw [← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]

/-- Positive homogeneous scaling of `VariationalAnalysis.frechetSubdiff` for extended-real
functions on seminormed spaces. -/
theorem frechetSubdiff_smul_ereal_of_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → EReal) (xBar : E) {lam : ℝ} (hlam : 0 < lam) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (lam : EReal) * f x) xBar =
      lam • VariationalAnalysis.frechetSubdiff f xBar := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne', VariationalAnalysis.mem_frechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_iff, ereal_coe_mul_ne_bot_iff_of_pos hlam,
    ereal_coe_mul_ne_top_iff_of_pos hlam]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [h (lam * ε) (mul_pos hlam hε)] with y hy
    refine (ereal_coe_mul_le_iff_of_pos hlam _ _).1 (le_trans ?_ hy)
    rw [ereal_coe_mul_toReal_of_pos hlam, EReal.coe_le_coe_iff]
    have hsc : lam * ((lam⁻¹ • ξ) (y - xBar)) = ξ (y - xBar) := by
      rw [smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    linarith [show lam * ((f xBar).toReal + (lam⁻¹ • ξ) (y - xBar) - ε * ‖y - xBar‖) =
      lam * (f xBar).toReal + ξ (y - xBar) - lam * ε * ‖y - xBar‖ by
        rw [mul_sub, mul_add, hsc]; ring]
  · filter_upwards [h (ε / lam) (div_pos hε hlam)] with y hy
    refine le_trans ?_ ((ereal_coe_mul_le_iff_of_pos hlam _ _).2 hy)
    rw [ereal_coe_mul_toReal_of_pos hlam, EReal.coe_le_coe_iff]
    have hsc : lam * ((lam⁻¹ • ξ) (y - xBar)) = ξ (y - xBar) := by
      rw [smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    have hε' : lam * (ε / lam) = ε := mul_div_cancel₀ ε hlam.ne'
    linarith [show lam * ((f xBar).toReal + (lam⁻¹ • ξ) (y - xBar) - (ε / lam) * ‖y - xBar‖) =
      lam * (f xBar).toReal + ξ (y - xBar) - ε * ‖y - xBar‖ by
        rw [mul_sub, mul_add, hsc, ← mul_assoc, hε']]

/-- Positive homogeneous scaling of `VariationalAnalysis.frechetSubdiff` for coerced real-valued
functions. -/
theorem frechetSubdiff_smul_coe_of_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (xBar : E) {lam : ℝ} (hlam : 0 < lam) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((lam * g x : ℝ) : EReal)) xBar =
      lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar := by
  have hfun : (fun x ↦ ((lam * g x : ℝ) : EReal)) = fun x ↦ (lam : EReal) * (g x : EReal) :=
    funext fun x ↦ EReal.coe_mul lam (g x)
  rw [hfun]
  exact frechetSubdiff_smul_ereal_of_pos (fun x ↦ (g x : EReal)) xBar hlam

/-- Negative homogeneous scaling of `VariationalAnalysis.frechetSubdiff` for coerced real-valued
functions, returning `lam • upperFrechetSubdiff`. -/
theorem frechetSubdiff_smul_coe_of_neg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (g : E → ℝ) (xBar : E) {lam : ℝ} (hlam : lam < 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((lam * g x : ℝ) : EReal)) xBar =
      lam • upperFrechetSubdiff (fun x ↦ (g x : EReal)) xBar := by
  have hfun : (fun x ↦ ((lam * g x : ℝ) : EReal)) =
      fun x ↦ (((-lam) * (-g x) : ℝ) : EReal) := funext fun _ ↦ by ring_nf
  have hneg : -(fun x ↦ (g x : EReal)) = fun x ↦ ((-g x : ℝ) : EReal) := funext fun _ ↦ rfl
  rw [hfun, frechetSubdiff_smul_coe_of_pos (fun x ↦ -g x) xBar (neg_pos.2 hlam),
    ← smul_neg_set, ← hneg, ← upperFrechetSubdiff_def]

/-- Marginal value of a singleton constraint map equals evaluation at the single map value. -/
theorem marginalFun_singleton {X Y : Type*} (φ : X × Y → EReal) (g : X → Y) (x : X) :
    marginalFun φ (fun z ↦ {g z}) x = φ (x, g x) := by
  rw [marginalFun_def, iInf_singleton]

/-- Every single-valued map belongs to its own marginal solution map. -/
theorem mem_solutionMap_singleton {X Y : Type*} (φ : X × Y → EReal) (g : X → Y) (x : X) :
    g x ∈ solutionMap φ (fun z ↦ {g z}) x :=
  mem_solutionMap_iff.2 ⟨mem_singleton _, (marginalFun_singleton φ g x).symm⟩

/-- Calmness of a single-valued map induces semilocal nearly-isolated calmness of its singleton
set-valued map. -/
theorem isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {g : X → Y} {xBar : X}
    (hg : IsCalmOnAt g Set.univ xBar) :
    IsSemilocallyNearlyIsolatedCalmAt (fun x ↦ {g x}) xBar (g xBar) := by
  rcases isCalmOnAt_iff.1 hg with ⟨ℓ, _, _, _, r, hr, hcalm⟩
  refine isSemilocallyNearlyIsolatedCalmAt_iff.2
    ⟨ℓ + 1, by positivity, mem_singleton _, by positivity, r, hr, fun u hu _ y hy ↦ ?_⟩
  rw [mem_singleton_iff] at hy; subst hy
  exact (hcalm u ⟨hu, trivial⟩).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private lemma isCalmOnAt_univ_prod {X Y₁ Y₂ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] {φ₁ : X → Y₁} {φ₂ : X → Y₂}
    {xBar : X} (h₁ : IsCalmOnAt φ₁ Set.univ xBar) (h₂ : IsCalmOnAt φ₂ Set.univ xBar) :
    IsCalmOnAt (fun x ↦ (φ₁ x, φ₂ x)) Set.univ xBar := by
  rcases isCalmOnAt_iff.1 h₁ with ⟨ℓ₁, _, _, hℓ₁, r₁, hr₁, hb₁⟩
  rcases isCalmOnAt_iff.1 h₂ with ⟨ℓ₂, _, _, _, r₂, hr₂, hb₂⟩
  refine ⟨max ℓ₁ ℓ₂, le_max_of_le_left hℓ₁, trivial, le_max_of_le_left hℓ₁,
    min r₁ r₂, lt_min hr₁ hr₂, fun x ⟨hx, _⟩ ↦ ?_⟩
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le
    ((hb₁ x ⟨Metric.ball_subset_ball (min_le_left _ _) hx, trivial⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    ((hb₂ x ⟨Metric.ball_subset_ball (min_le_right _ _) hx, trivial⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-- `IsERealCalmAt f xBar` implies `IsCalmOnAt (fun x ↦ (f x).toReal) Set.univ xBar`. -/
theorem isCalmOnAt_univ_toReal_of_isERealCalmAt {X : Type*} [SeminormedAddCommGroup X]
    {f : X → EReal} {xBar : X} (hf : IsERealCalmAt f xBar) :
    IsCalmOnAt (fun x ↦ (f x).toReal) Set.univ xBar := by
  rcases isERealCalmAt_iff.1 hf with ⟨ℓ, _, hℓ0, r, hr, hball⟩
  exact ⟨ℓ, hℓ0, trivial, hℓ0, r, hr, fun x ⟨hx, _⟩ ↦ by
    simpa [Real.norm_eq_abs] using (hball x hx).2.2⟩

/-- Seminormed characterization of regular subgradients via the epigraph normal cone. -/
theorem mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal} {xBar : E}
    (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) {ξ : E →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.frechetSubdiff f xBar ↔
      VariationalAnalysis.epigraphLinear ξ ∈
        VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
          (xBar, (f xBar).toReal) := by
  constructor
  · intro hξ
    obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hξ
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
    refine ⟨VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_toReal htop hbot).ge,
      fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hineq⟩ := hball ε hε
    refine ⟨δ, hδ, fun p hp hpnorm ↦ ?_⟩
    have hfst : ‖p.1 - xBar‖ ≤ ‖p - (xBar, (f xBar).toReal)‖ :=
      norm_fst_le (p - (xBar, (f xBar).toReal))
    have hle := EReal.coe_le_coe_iff.1 <|
      (hineq p.1 (hfst.trans_lt hpnorm)).trans (VariationalAnalysis.mem_epigraphSet_iff.1 hp)
    rw [VariationalAnalysis.epigraphLinear_apply, Prod.fst_sub, Prod.snd_sub]
    linarith [mul_le_mul_of_nonneg_left hfst hε.le]
  · intro h
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at h
    rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos]
    set r : ℝ := (f xBar).toReal
    refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
    let M : ℝ := 1 + ‖ξ‖ + ε / 2
    have hM_pos : 0 < M := by positivity
    let ε' : ℝ := min (1 / 2) (ε / (4 * M))
    obtain ⟨δ, hδ, hball⟩ := h.2 ε' (lt_min (by norm_num) (div_pos hε (by positivity)))
    refine ⟨δ / M, div_pos hδ hM_pos, fun y hy_norm ↦ ?_⟩
    by_cases hy0 : ‖y - xBar‖ = 0
    · rw [clm_apply_eq_zero_of_norm_eq_zero ξ hy0, hy0, add_zero, mul_zero, sub_zero]
      by_contra! hlt
      have hex_t : ∃ t : ℝ, f y ≤ (t : EReal) ∧ t < r ∧ r - t < δ := by
        rcases eq_or_ne (f y) ⊥ with hyb | hyb
        · exact ⟨r - δ / 2, by simp [hyb], by linarith, by linarith⟩
        · have hyt : f y ≠ ⊤ := fun htop' ↦ EReal.coe_ne_top _ (top_le_iff.1 (htop' ▸ hlt.le))
          have htr_lt : (f y).toReal < r :=
            EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal hyt hyb).symm ▸ hlt)
          refine ⟨max (f y).toReal (r - δ / 2), ?_, max_lt htr_lt (by linarith),
            by linarith [le_max_right (f y).toReal (r - δ / 2)]⟩
          rw [← EReal.coe_toReal hyt hyb, EReal.coe_le_coe_iff]; exact le_max_left _ _
      obtain ⟨t, hfyt, htr, hrt_δ⟩ := hex_t
      have ht_pos : 0 < r - t := sub_pos.2 htr
      have hnorm_eq : ‖(y, t) - (xBar, r)‖ = r - t := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hy0, Real.norm_eq_abs, abs_sub_comm,
          abs_of_pos ht_pos, max_eq_right ht_pos.le]
      have hineq := hball (y, t) (VariationalAnalysis.mem_epigraphSet_iff.2 hfyt)
        (by rw [hnorm_eq]; exact hrt_δ)
      rw [VariationalAnalysis.epigraphLinear_apply, Prod.fst_sub, Prod.snd_sub,
        clm_apply_eq_zero_of_norm_eq_zero ξ hy0, hnorm_eq] at hineq
      nlinarith [min_le_left (1 / 2) (ε / (4 * M))]
    · have hpos : 0 < ‖y - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      by_contra! hlt
      let s : ℝ := r + ξ (y - xBar) - (ε / 2) * ‖y - xBar‖
      have hs_epi : (y, s) ∈ VariationalAnalysis.epigraphSet f :=
        VariationalAnalysis.mem_epigraphSet_iff.2 <| hlt.le.trans <| EReal.coe_le_coe_iff.2 <| by
          dsimp [s]; linarith [mul_nonneg hε.le (norm_nonneg (y - xBar))]
      have hsr_norm : ‖s - r‖ ≤ M * ‖y - xBar‖ := by
        rw [show s - r = ξ (y - xBar) - (ε / 2) * ‖y - xBar‖ by dsimp [s]; ring]
        calc ‖ξ (y - xBar) - (ε / 2) * ‖y - xBar‖‖
            ≤ ‖ξ (y - xBar)‖ + ‖(ε / 2) * ‖y - xBar‖‖ := norm_sub_le _ _
          _ ≤ ‖ξ‖ * ‖y - xBar‖ + (ε / 2) * ‖y - xBar‖ :=
              add_le_add (ξ.le_opNorm _) (by rw [Real.norm_of_nonneg (by positivity)])
          _ ≤ M * ‖y - xBar‖ := by dsimp [M]; nlinarith
      have hprod_le : ‖(y, s) - (xBar, r)‖ ≤ M * ‖y - xBar‖ := by
        rw [Prod.norm_def]
        exact max_le
          (by change ‖y - xBar‖ ≤ M * ‖y - xBar‖; dsimp [M]; nlinarith [norm_nonneg ξ]) hsr_norm
      have hprod_lt : ‖(y, s) - (xBar, r)‖ < δ :=
        hprod_le.trans_lt ((mul_lt_mul_of_pos_left hy_norm hM_pos).trans_eq
          (mul_div_cancel₀ _ hM_pos.ne'))
      have hineq := hball (y, s) hs_epi hprod_lt
      have hphi : VariationalAnalysis.epigraphLinear ξ ((y, s) - (xBar, r)) =
          (ε / 2) * ‖y - xBar‖ := by
        rw [VariationalAnalysis.epigraphLinear_apply, Prod.fst_sub, Prod.snd_sub]; dsimp [s]; ring
      have hrhs : ε' * ‖(y, s) - (xBar, r)‖ ≤ (ε / 4) * ‖y - xBar‖ := calc
        ε' * ‖(y, s) - (xBar, r)‖ ≤ (ε / (4 * M)) * (M * ‖y - xBar‖) :=
          mul_le_mul (min_le_right _ _) hprod_le (norm_nonneg _) (by positivity)
        _ = (ε / 4) * ‖y - xBar‖ := by field_simp [hM_pos.ne']
      rw [hphi] at hineq
      linarith [hineq.trans hrhs, mul_pos hε hpos]

private lemma frechetNormalCone_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ : Set E} {x : E} (h : ∀ᶠ z in 𝓝 x, (z ∈ S₁) ↔ (z ∈ S₂)) :
    VariationalAnalysis.frechetNormalCone S₁ x = VariationalAnalysis.frechetNormalCone S₂ x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  ext ξ
  simp only [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine and_congr (hball (Metric.mem_ball_self hr)) ⟨fun h₁ ε hε ↦ ?_, fun h₂ ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hcone⟩ := h₁ ε hε
    refine ⟨min δ r, lt_min hδ hr, fun y hy hnorm ↦ ?_⟩
    have hyr : dist y x < r := by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)
    exact hcone y ((hball hyr).2 hy) (hnorm.trans_le (min_le_left _ _))
  · obtain ⟨δ, hδ, hcone⟩ := h₂ ε hε
    refine ⟨min δ r, lt_min hδ hr, fun y hy hnorm ↦ ?_⟩
    have hyr : dist y x < r := by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)
    exact hcone y ((hball hyr).1 hy) (hnorm.trans_le (min_le_left _ _))

/-- Local invariance of `SatisfiesMQC2` for `frechetSubdiff` under eventually coinciding set
memberships near `xBar`. -/
theorem satisfiesMQC2_congr_of_eventuallyEq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {C₁ C₂ D₁ D₂ : Set E} {xBar : E}
    (hC : ∀ᶠ z in 𝓝 xBar, z ∈ C₁ ↔ z ∈ C₂) (hD : ∀ᶠ z in 𝓝 xBar, z ∈ D₁ ↔ z ∈ D₂) :
    SatisfiesMQC2 VariationalAnalysis.frechetSubdiff C₁ D₁ xBar ↔
      SatisfiesMQC2 VariationalAnalysis.frechetSubdiff C₂ D₂ xBar := by
  have hCD : ∀ᶠ z in 𝓝 xBar, z ∈ C₁ ∩ D₁ ↔ z ∈ C₂ ∩ D₂ :=
    (hC.and hD).mono fun _ ⟨hzc, hzd⟩ ↦ and_congr hzc hzd
  rw [satisfiesMQC2_iff, satisfiesMQC2_iff]
  constructor
  · rintro ⟨hx₁, a, ha, hsub⟩
    have hx₂ : xBar ∈ C₂ ∩ D₂ := hCD.self_of_nhds.1 hx₁
    refine ⟨hx₂, a, ha, ?_⟩
    rwa [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₂,
      frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₂.1,
      frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₂.2,
      ← frechetNormalCone_congr_of_eventuallyEq hCD,
      ← frechetNormalCone_congr_of_eventuallyEq hC,
      ← frechetNormalCone_congr_of_eventuallyEq hD,
      ← frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₁,
      ← frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₁.1,
      ← frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₁.2]
  · rintro ⟨hx₂, a, ha, hsub⟩
    have hx₁ : xBar ∈ C₁ ∩ D₁ := hCD.self_of_nhds.2 hx₂
    refine ⟨hx₁, a, ha, ?_⟩
    rwa [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₁,
      frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₁.1,
      frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₁.2,
      frechetNormalCone_congr_of_eventuallyEq hCD,
      frechetNormalCone_congr_of_eventuallyEq hC,
      frechetNormalCone_congr_of_eventuallyEq hD,
      ← frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₂,
      ← frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₂.1,
      ← frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hx₂.2]

private lemma opNorm_comp_linearIsometryEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    (ξ : F →L[ℝ] ℝ) : ‖ξ.comp (e : E →L[ℝ] F)‖ = ‖ξ‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun v ↦ by
      simpa [e.norm_map] using ξ.le_opNorm (e v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_)
  have heq : ξ w = (ξ.comp (e : E →L[ℝ] F)) (e.symm w) := by simp
  rw [heq]; simpa [e.symm.norm_map] using (ξ.comp (e : E →L[ℝ] F)).le_opNorm (e.symm w)

/-- Preimage invariance of `SatisfiesMQC2` for `frechetSubdiff` under a linear isometry
equivalence. -/
theorem satisfiesMQC2_preimage_linearIsometryEquiv {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {C D : Set F} {xBar : E}
    (h : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff C D (e xBar)) :
    SatisfiesMQC2 VariationalAnalysis.frechetSubdiff (e ⁻¹' C) (e ⁻¹' D) xBar := by
  rcases satisfiesMQC2_iff.1 h with ⟨hxCD', a, ha, hsub⟩
  have hxCD : xBar ∈ (e ⁻¹' C) ∩ (e ⁻¹' D) := hxCD'
  refine satisfiesMQC2_iff.2 ⟨hxCD, a, ha, ?_⟩
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD,
    frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD.1,
    frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD.2]
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD',
    frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD'.1,
    frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD'.2] at hsub
  let ec : E ≃L[ℝ] F := e.toContinuousLinearEquiv
  intro ξ ⟨hξ_ball, hξ_cone⟩
  have hξ'_cone : ξ.comp (ec.symm : F →L[ℝ] E) ∈
      VariationalAnalysis.frechetNormalCone (C ∩ D) (ec xBar) :=
    (VariationalAnalysis.mem_frechetNormalCone_preimage_iff ec).1 hξ_cone
  have hξ'_ball : ξ.comp (ec.symm : F →L[ℝ] E) ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖ξ.comp (e.symm : F →L[ℝ] E)‖ ≤ 1
    rw [opNorm_comp_linearIsometryEquiv e.symm]
    rwa [Metric.mem_closedBall, dist_zero_right] at hξ_ball
  obtain ⟨_, ⟨ηC, ⟨hηC1, hηC2⟩, rfl⟩, _, ⟨ηD, ⟨hηD1, hηD2⟩, rfl⟩, hsum⟩ :=
    Set.mem_add.1 (hsub ⟨hξ'_ball, hξ'_cone⟩)
  refine Set.mem_add.2 ⟨a • ηC.comp (ec : E →L[ℝ] F),
    ⟨ηC.comp (ec : E →L[ℝ] F), ⟨?_, ?_⟩, rfl⟩,
    a • ηD.comp (ec : E →L[ℝ] F),
    ⟨ηD.comp (ec : E →L[ℝ] F), ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hηC1 ⊢
    change ‖ηC.comp (e : E →L[ℝ] F)‖ ≤ 1
    rwa [opNorm_comp_linearIsometryEquiv e]
  · refine (VariationalAnalysis.mem_frechetNormalCone_preimage_iff ec).2 ?_
    have hcomp : (ηC.comp (ec : E →L[ℝ] F)).comp (ec.symm : F →L[ℝ] E) = ηC := by ext v; simp
    rw [hcomp]; exact hηC2
  · rw [Metric.mem_closedBall, dist_zero_right] at hηD1 ⊢
    change ‖ηD.comp (e : E →L[ℝ] F)‖ ≤ 1
    rwa [opNorm_comp_linearIsometryEquiv e]
  · refine (VariationalAnalysis.mem_frechetNormalCone_preimage_iff ec).2 ?_
    have hcomp : (ηD.comp (ec : E →L[ℝ] F)).comp (ec.symm : F →L[ℝ] E) = ηD := by ext v; simp
    rw [hcomp]; exact hηD2
  · ext v
    have hev := DFunLike.congr_fun hsum (ec v)
    simpa [smul_eq_mul] using hev

/-! ### Section 1: Generalized Compositions -/

section GeneralizedCompositions

section Seminormed

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Extended-real regular subdifferential of $x \mapsto \varphi(x, g(x))$ in coderivative form on
seminormed spaces (`IsCalmOnAt` and `HasFDerivAt` on `toReal` form). -/
theorem frechetSubdiff_comp_eq_add_regularCoderivative_of_isCalmOnAt_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, g xBar))
    (hg : IsCalmOnAt g Set.univ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ (x, g x)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar
        (g xBar) (φ'.comp (.inr ℝ X Y)) := by
  have hmu : (fun x ↦ φ (x, g x)) = marginalFun φ (fun x ↦ {g x}) :=
    funext fun x ↦ (marginalFun_singleton φ g x).symm
  rw [hmu]
  exact frechetSubdiff_marginalFun_eq_of_hasFDerivAt_toReal (mem_solutionMap_singleton φ g xBar)
    hfin hφ (isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ
      hg).satisfiesMarginalLowerQualification

/-- Extended-real regular subdifferential of $x \mapsto \varphi(x, g(x))$ in scalarized form on
seminormed spaces (`IsCalmOnAt` and `HasFDerivAt` on `toReal` form). -/
theorem frechetSubdiff_comp_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, g xBar))
    (hg : IsCalmOnAt g Set.univ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ (x, g x)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ'.comp (.inr ℝ X Y) (g x) : ℝ) : EReal)) xBar := by
  rw [frechetSubdiff_comp_eq_add_regularCoderivative_of_isCalmOnAt_of_hasFDerivAt_toReal
      hfin hφ hg,
    regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ hg]

/-- Extended-real singular regular subdifferential of $x \mapsto \varphi(x, g(x))$ on seminormed
spaces (`IsCalmOnAt` and `HasFDerivAt` on `toReal` form). -/
theorem frechetSingularSubdiff_comp_eq_zero_of_isCalmOnAt_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, g xBar))
    (hg : IsCalmOnAt g Set.univ xBar) :
    frechetSingularSubdiff (fun x ↦ φ (x, g x)) xBar = {0} := by
  have hmu : (fun x ↦ φ (x, g x)) = marginalFun φ (fun x ↦ {g x}) :=
    funext fun x ↦ (marginalFun_singleton φ g x).symm
  rw [hmu, frechetSingularSubdiff_marginalFun_eq_of_hasFDerivAt_toReal
      (mem_solutionMap_singleton φ g xBar) hfin hφ
      (isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ
        hg).satisfiesMarginalLowerQualification,
    regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ hg 0]
  simpa using frechetSubdiff_const_coe (E := X) 0 xBar

/-- Regular subdifferential of $x \mapsto \varphi(x, g(x))$ in coderivative form on seminormed
spaces (`IsCalmOnAt` and `HasFDerivAt` form). -/
theorem frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_isCalmOnAt_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hφ : HasFDerivAt φ φ' (xBar, g xBar)) (hg : IsCalmOnAt g Set.univ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar
        (g xBar) (φ'.comp (.inr ℝ X Y)) :=
  frechetSubdiff_comp_eq_add_regularCoderivative_of_isCalmOnAt_of_hasFDerivAt_toReal
    (Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hφ hg

/-- Regular subdifferential of $x \mapsto \varphi(x, g(x))$ in scalarized form on seminormed
spaces (`IsCalmOnAt` and `HasFDerivAt` form). -/
theorem frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hφ : HasFDerivAt φ φ' (xBar, g xBar)) (hg : IsCalmOnAt g Set.univ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ'.comp (.inr ℝ X Y) (g x) : ℝ) : EReal)) xBar :=
  frechetSubdiff_comp_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt_toReal
    (Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hφ hg

/-- Singular regular subdifferential of $x \mapsto \varphi(x, g(x))$ on seminormed spaces
(`IsCalmOnAt` and `HasFDerivAt` form). -/
theorem frechetSingularSubdiff_comp_coe_eq_zero_of_isCalmOnAt_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hφ : HasFDerivAt φ φ' (xBar, g xBar)) (hg : IsCalmOnAt g Set.univ xBar) :
    frechetSingularSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_comp_eq_zero_of_isCalmOnAt_of_hasFDerivAt_toReal
    (Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hφ hg

end Seminormed

section Normed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Regular subdifferential of $x \mapsto \varphi(x, g(x))$ in coderivative form (`HasFDerivAt`). -/
theorem frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hφ : HasFDerivAt φ φ' (xBar, g xBar)) (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar
        (g xBar) (φ'.comp (.inr ℝ X Y)) :=
  frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_isCalmOnAt_of_hasFDerivAt hφ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg)

/-- Regular subdifferential of $x \mapsto \varphi(x, g(x))$ in scalarized form (`HasFDerivAt`). -/
theorem frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hφ : HasFDerivAt φ φ' (xBar, g xBar)) (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ'.comp (.inr ℝ X Y) (g x) : ℝ) : EReal)) xBar :=
  frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt hφ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg)

/-- Singular regular subdifferential of $x \mapsto \varphi(x, g(x))$ (`HasFDerivAt`). -/
theorem frechetSingularSubdiff_comp_coe_eq_zero_of_hasFDerivAt
    {φ : X × Y → ℝ} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hφ : HasFDerivAt φ φ' (xBar, g xBar)) (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    frechetSingularSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_comp_coe_eq_zero_of_isCalmOnAt_of_hasFDerivAt hφ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg)

/-- Regular subdifferential of $x \mapsto \varphi(x, g(x))$ in coderivative form
(`DifferentiableAt`). -/
theorem frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_differentiableAt
    {φ : X × Y → ℝ} {g : X → Y} {xBar : X}
    (hφ : DifferentiableAt ℝ φ (xBar, g xBar)) (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar =
      {(fderiv ℝ φ (xBar, g xBar)).comp (.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar)
          ((fderiv ℝ φ (xBar, g xBar)).comp (.inr ℝ X Y)) :=
  frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_hasFDerivAt hφ.hasFDerivAt hg

/-- Regular subdifferential of $x \mapsto \varphi(x, g(x))$ in scalarized form
(`DifferentiableAt`). -/
theorem frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_differentiableAt
    {φ : X × Y → ℝ} {g : X → Y} {xBar : X}
    (hφ : DifferentiableAt ℝ φ (xBar, g xBar)) (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar =
      {(fderiv ℝ φ (xBar, g xBar)).comp (.inl ℝ X Y)} + VariationalAnalysis.frechetSubdiff
        (fun x ↦ (((fderiv ℝ φ (xBar, g xBar)).comp (.inr ℝ X Y) (g x) : ℝ) : EReal)) xBar :=
  frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_hasFDerivAt hφ.hasFDerivAt hg

/-- Singular regular subdifferential of $x \mapsto \varphi(x, g(x))$ (`DifferentiableAt`). -/
theorem frechetSingularSubdiff_comp_coe_eq_zero_of_differentiableAt
    {φ : X × Y → ℝ} {g : X → Y} {xBar : X}
    (hφ : DifferentiableAt ℝ φ (xBar, g xBar)) (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    frechetSingularSubdiff (fun x ↦ (φ (x, g x) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_comp_coe_eq_zero_of_hasFDerivAt hφ.hasFDerivAt hg

/-- Extended-real regular subdifferential of $x \mapsto \varphi(x, g(x))$ in coderivative form
(`HasFDerivAt` on `toReal`). -/
theorem frechetSubdiff_comp_eq_add_regularCoderivative_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, g xBar))
    (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ (x, g x)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar
        (g xBar) (φ'.comp (.inr ℝ X Y)) :=
  frechetSubdiff_comp_eq_add_regularCoderivative_of_isCalmOnAt_of_hasFDerivAt_toReal hfin hφ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg)

/-- Extended-real regular subdifferential of $x \mapsto \varphi(x, g(x))$ in scalarized form
(`HasFDerivAt` on `toReal`). -/
theorem frechetSubdiff_comp_eq_add_frechetSubdiff_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, g xBar))
    (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ (x, g x)) xBar =
      {φ'.comp (.inl ℝ X Y)} + VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ'.comp (.inr ℝ X Y) (g x) : ℝ) : EReal)) xBar :=
  frechetSubdiff_comp_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt_toReal hfin hφ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg)

/-- Extended-real singular regular subdifferential of $x \mapsto \varphi(x, g(x))$
(`HasFDerivAt` on `toReal`). -/
theorem frechetSingularSubdiff_comp_eq_zero_of_hasFDerivAt_toReal
    {φ : X × Y → EReal} {φ' : (X × Y) →L[ℝ] ℝ} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : HasFDerivAt (fun p ↦ (φ p).toReal) φ' (xBar, g xBar))
    (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    frechetSingularSubdiff (fun x ↦ φ (x, g x)) xBar = {0} :=
  frechetSingularSubdiff_comp_eq_zero_of_isCalmOnAt_of_hasFDerivAt_toReal hfin hφ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg)

/-- Extended-real regular subdifferential of $x \mapsto \varphi(x, g(x))$ in coderivative form
(`DifferentiableAt` on `toReal`). -/
theorem frechetSubdiff_comp_eq_add_regularCoderivative_of_differentiableAt_toReal
    {φ : X × Y → EReal} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : DifferentiableAt ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar))
    (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ (x, g x)) xBar =
      {(fderiv ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar)).comp (.inl ℝ X Y)} +
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar)
          ((fderiv ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar)).comp (.inr ℝ X Y)) :=
  frechetSubdiff_comp_eq_add_regularCoderivative_of_hasFDerivAt_toReal hfin hφ.hasFDerivAt hg

/-- Extended-real regular subdifferential of $x \mapsto \varphi(x, g(x))$ in scalarized form
(`DifferentiableAt` on `toReal`). -/
theorem frechetSubdiff_comp_eq_add_frechetSubdiff_of_differentiableAt_toReal
    {φ : X × Y → EReal} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : DifferentiableAt ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar))
    (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ (x, g x)) xBar =
      {(fderiv ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar)).comp (.inl ℝ X Y)} +
        VariationalAnalysis.frechetSubdiff
          (fun x ↦ (((fderiv ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar)).comp (.inr ℝ X Y) (g x) :
            ℝ) : EReal)) xBar :=
  frechetSubdiff_comp_eq_add_frechetSubdiff_of_hasFDerivAt_toReal hfin hφ.hasFDerivAt hg

/-- Extended-real singular regular subdifferential of $x \mapsto \varphi(x, g(x))$
(`DifferentiableAt` on `toReal`). -/
theorem frechetSingularSubdiff_comp_eq_zero_of_differentiableAt_toReal
    {φ : X × Y → EReal} {g : X → Y} {xBar : X}
    (hfin : ∀ᶠ p in 𝓝 (xBar, g xBar), φ p ≠ ⊥ ∧ φ p ≠ ⊤)
    (hφ : DifferentiableAt ℝ (fun p ↦ (φ p).toReal) (xBar, g xBar))
    (hg : VariationalAnalysis.IsMapCalmAt g xBar) :
    frechetSingularSubdiff (fun x ↦ φ (x, g x)) xBar = {0} :=
  frechetSingularSubdiff_comp_eq_zero_of_hasFDerivAt_toReal hfin hφ.hasFDerivAt hg

end Normed

end GeneralizedCompositions

/-! ### Section 2: Product, Quotient, and Reciprocal Rules -/

section ProductQuotientRules

private lemma hasFDerivAt_prod_mul {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (xBar : X) (a b : ℝ) :
    HasFDerivAt (fun p : X × (ℝ × ℝ) ↦ p.2.1 * p.2.2)
      ((b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (.snd ℝ X (ℝ × ℝ)))
      (xBar, (a, b)) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (xBar, (a, b)) hc] with p hp
  have hd : ‖p - (xBar, (a, b))‖ < c := by simpa [dist_eq_norm] using hp
  have h₁ : |p.2.1 - a| ≤ ‖p - (xBar, (a, b))‖ :=
    (norm_fst_le (p.2 - (a, b))).trans (norm_snd_le (p - (xBar, (a, b))))
  have h₂ : |p.2.2 - b| ≤ ‖p - (xBar, (a, b))‖ :=
    (norm_snd_le (p.2 - (a, b))).trans (norm_snd_le (p - (xBar, (a, b))))
  have heq : p.2.1 * p.2.2 - a * b -
      ((b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (.snd ℝ X (ℝ × ℝ))) (p - (xBar, (a, b))) = (p.2.1 - a) * (p.2.2 - b) := by
    change p.2.1 * p.2.2 - a * b - (b * (p.2.1 - a) + a * (p.2.2 - b)) = _
    ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  calc |p.2.1 - a| * |p.2.2 - b| ≤ c * ‖p - (xBar, (a, b))‖ :=
    mul_le_mul (h₁.trans hd.le) h₂ (abs_nonneg _) hc.le

private lemma hasFDerivAt_prod_div {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (xBar : X) (a b : ℝ) (hb : b ≠ 0) :
    HasFDerivAt (fun p : X × (ℝ × ℝ) ↦ p.2.1 / p.2.2)
      (((1 / b) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (a / b ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (.snd ℝ X (ℝ × ℝ)))
      (xBar, (a, b)) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hb_pos : 0 < |b| := abs_pos.2 hb
  let M : ℝ := (|b| + |a|) / (b ^ 2 * (|b| / 2))
  have hM_nonneg : 0 ≤ M := div_nonneg (by positivity) (mul_nonneg (sq_nonneg b) (by positivity))
  let δ : ℝ := min (|b| / 2) (c / (M + 1))
  have hδ : 0 < δ := lt_min (half_pos hb_pos) (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (xBar, (a, b)) hδ] with p hp
  set d : ℝ := ‖p - (xBar, (a, b))‖
  have hd : d < δ := by simpa [d, dist_eq_norm] using hp
  have h₁ : |p.2.1 - a| ≤ d :=
    (norm_fst_le (p.2 - (a, b))).trans (norm_snd_le (p - (xBar, (a, b))))
  have h₂ : |p.2.2 - b| ≤ d :=
    (norm_snd_le (p.2 - (a, b))).trans (norm_snd_le (p - (xBar, (a, b))))
  have h₂_lt : |p.2.2 - b| < |b| / 2 := h₂.trans_lt (hd.trans_le (min_le_left _ _))
  have hp2_lb : |b| / 2 < |p.2.2| := by
    have htri : |b| - |p.2.2 - b| ≤ |p.2.2| := by
      have := abs_sub_abs_le_abs_sub b (b - p.2.2)
      rw [sub_sub_cancel, abs_sub_comm] at this; exact this
    linarith
  have hp2_pos : 0 < |p.2.2| := (half_pos hb_pos).trans hp2_lb
  have hp2_ne : p.2.2 ≠ 0 := abs_pos.1 hp2_pos
  have heq : p.2.1 / p.2.2 - a / b -
      (((1 / b) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (a / b ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (.snd ℝ X (ℝ × ℝ))) (p - (xBar, (a, b))) =
      (-(b * (p.2.1 - a) * (p.2.2 - b)) + a * (p.2.2 - b) ^ 2) / (b ^ 2 * p.2.2) := by
    change p.2.1 / p.2.2 - a / b - ((1 / b) * (p.2.1 - a) - (a / b ^ 2) * (p.2.2 - b)) = _
    field_simp [hb, hp2_ne]; ring
  rw [heq, Real.norm_eq_abs, abs_div, abs_mul, abs_sq]
  have hnum : |-(b * (p.2.1 - a) * (p.2.2 - b)) + a * (p.2.2 - b) ^ 2| ≤ (|b| + |a|) * d ^ 2 := by
    calc |-(b * (p.2.1 - a) * (p.2.2 - b)) + a * (p.2.2 - b) ^ 2|
        ≤ |-(b * (p.2.1 - a) * (p.2.2 - b))| + |a * (p.2.2 - b) ^ 2| := abs_add_le _ _
      _ = |b| * (|p.2.1 - a| * |p.2.2 - b|) + |a| * |p.2.2 - b| ^ 2 := by
          rw [abs_neg, abs_mul, abs_mul, mul_assoc, abs_mul, abs_pow]
      _ ≤ |b| * (d * d) + |a| * d ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _))
            (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₂ 2) (abs_nonneg _))
      _ = (|b| + |a|) * d ^ 2 := by ring
  have hden : b ^ 2 * (|b| / 2) ≤ b ^ 2 * |p.2.2| :=
    mul_le_mul_of_nonneg_left hp2_lb.le (sq_nonneg b)
  have hden_pos : 0 < b ^ 2 * (|b| / 2) := mul_pos (sq_pos_of_ne_zero hb) (half_pos hb_pos)
  calc |-(b * (p.2.1 - a) * (p.2.2 - b)) + a * (p.2.2 - b) ^ 2| / (b ^ 2 * |p.2.2|)
      ≤ ((|b| + |a|) * d ^ 2) / (b ^ 2 * (|b| / 2)) :=
        div_le_div₀ (mul_nonneg (by positivity) (sq_nonneg d)) hnum hden_pos hden
    _ = (M * d) * d := by dsimp [M]; ring
    _ ≤ ((M + 1) * (c / (M + 1))) * d := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc M * d ≤ (M + 1) * d := by nlinarith [norm_nonneg (p - (xBar, (a, b)))]
          _ ≤ (M + 1) * (c / (M + 1)) :=
              mul_le_mul_of_nonneg_left (hd.le.trans (min_le_right _ _)) (by positivity)
    _ = c * d := by rw [mul_div_cancel₀ _ (by positivity)]

private lemma frechetSubdiff_mul_coe_eq_of_isCalmOnAt {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : IsCalmOnAt φ₁ Set.univ xBar) (hφ₂ : IsCalmOnAt φ₂ Set.univ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x * φ₂ x : ℝ) : EReal)) xBar =
      VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar := by
  let ψ' : (X × (ℝ × ℝ)) →L[ℝ] ℝ := (φ₂ xBar • ContinuousLinearMap.fst ℝ ℝ ℝ +
    φ₁ xBar • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ X (ℝ × ℝ))
  have h := frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt
    (φ := fun p : X × (ℝ × ℝ) ↦ p.2.1 * p.2.2) (φ' := ψ')
    (hasFDerivAt_prod_mul xBar (φ₁ xBar) (φ₂ xBar)) (isCalmOnAt_univ_prod hφ₁ hφ₂)
  have hinl : ψ'.comp (.inl ℝ X (ℝ × ℝ)) = 0 := by ext; simp [ψ']
  have hinr : (fun x ↦ ((ψ'.comp (.inr ℝ X (ℝ × ℝ)) (φ₁ x, φ₂ x) : ℝ) : EReal)) =
      fun x ↦ ((φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x : ℝ) : EReal) := by
    ext x; congr 1
  rw [hinl, Set.singleton_zero, zero_add, hinr] at h
  exact h

private lemma frechetSingularSubdiff_mul_coe_eq_zero_of_isCalmOnAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : IsCalmOnAt φ₁ Set.univ xBar) (hφ₂ : IsCalmOnAt φ₂ Set.univ xBar) :
    frechetSingularSubdiff (fun x ↦ ((φ₁ x * φ₂ x : ℝ) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_comp_coe_eq_zero_of_isCalmOnAt_of_hasFDerivAt
    (hasFDerivAt_prod_mul xBar (φ₁ xBar) (φ₂ xBar)) (isCalmOnAt_univ_prod hφ₁ hφ₂)

private lemma frechetSubdiff_div_coe_eq_of_isCalmOnAt {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : IsCalmOnAt φ₁ Set.univ xBar) (hφ₂ : IsCalmOnAt φ₂ Set.univ xBar)
    (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x / φ₂ x : ℝ) : EReal)) xBar =
      ((φ₂ xBar) ^ 2)⁻¹ • VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar := by
  let ψ' : (X × (ℝ × ℝ)) →L[ℝ] ℝ := ((1 / φ₂ xBar) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (φ₁ xBar / (φ₂ xBar) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ X (ℝ × ℝ))
  have h := frechetSubdiff_comp_coe_eq_add_frechetSubdiff_of_isCalmOnAt_of_hasFDerivAt
    (φ := fun p : X × (ℝ × ℝ) ↦ p.2.1 / p.2.2) (φ' := ψ')
    (hasFDerivAt_prod_div xBar (φ₁ xBar) (φ₂ xBar) hφ₂_ne) (isCalmOnAt_univ_prod hφ₁ hφ₂)
  have hinl : ψ'.comp (.inl ℝ X (ℝ × ℝ)) = 0 := by ext; simp [ψ']
  have hinr : (fun x ↦ ((ψ'.comp (.inr ℝ X (ℝ × ℝ)) (φ₁ x, φ₂ x) : ℝ) : EReal)) =
      fun x ↦ ((((φ₂ xBar) ^ 2)⁻¹ * (φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x) : ℝ) : EReal) := by
    ext x; congr 1
    change (1 / φ₂ xBar) * φ₁ x - (φ₁ xBar / (φ₂ xBar) ^ 2) * φ₂ x = _
    field_simp [hφ₂_ne]
  rw [hinl, Set.singleton_zero, zero_add, hinr,
    frechetSubdiff_smul_coe_of_pos _ xBar (inv_pos.2 (sq_pos_of_ne_zero hφ₂_ne))] at h
  exact h

private lemma frechetSingularSubdiff_div_coe_eq_zero_of_isCalmOnAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : IsCalmOnAt φ₁ Set.univ xBar) (hφ₂ : IsCalmOnAt φ₂ Set.univ xBar)
    (hφ₂_ne : φ₂ xBar ≠ 0) :
    frechetSingularSubdiff (fun x ↦ ((φ₁ x / φ₂ x : ℝ) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_comp_coe_eq_zero_of_isCalmOnAt_of_hasFDerivAt
    (hasFDerivAt_prod_div xBar (φ₁ xBar) (φ₂ xBar) hφ₂_ne) (isCalmOnAt_univ_prod hφ₁ hφ₂)

private lemma frechetSubdiff_inv_coe_eq_of_isCalmOnAt {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ : X → ℝ} {xBar : X}
    (hφ : IsCalmOnAt φ Set.univ xBar) (hφ_ne : φ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((1 / φ x : ℝ) : EReal)) xBar =
      (-((φ xBar) ^ 2)⁻¹) • upperFrechetSubdiff (fun x ↦ (φ x : EReal)) xBar := by
  have h1 : IsCalmOnAt (fun _ : X ↦ (1 : ℝ)) Set.univ xBar :=
    ⟨0, le_rfl, trivial, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩
  rw [frechetSubdiff_div_coe_eq_of_isCalmOnAt h1 hφ hφ_ne]
  have hshift : (fun x ↦ ((φ xBar * 1 - 1 * φ x : ℝ) : EReal)) =
      fun x ↦ ((-φ x : ℝ) : EReal) + ((φ xBar : ℝ) : EReal) := by
    ext x; rw [← EReal.coe_add]; congr 1; ring
  have hsub : VariationalAnalysis.frechetSubdiff
      (fun x ↦ ((-φ x : ℝ) : EReal) + ((φ xBar : ℝ) : EReal)) xBar =
      VariationalAnalysis.frechetSubdiff (fun x ↦ ((-φ x : ℝ) : EReal)) xBar := by
    ext ξ
    simpa using VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (f := fun x ↦ ((-φ x : ℝ) : EReal)) (hasFDerivAt_const (φ xBar) xBar) (ξ := ξ)
  have hneg : -(fun x ↦ (φ x : EReal)) = fun x ↦ ((-φ x : ℝ) : EReal) := funext fun _ ↦ rfl
  rw [hshift, hsub, ← hneg, upperFrechetSubdiff_def, smul_neg_set (-((φ xBar) ^ 2)⁻¹), neg_neg]

section RealFunctions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Product rule for regular subgradients**: if $\varphi_1, \varphi_2 : X \to \mathbb{R}$ are
calm at $\bar{x}$, then $\widehat{\partial}(\varphi_1 \cdot \varphi_2)(\bar{x}) =
\widehat{\partial}(\varphi_2(\bar{x}) \varphi_1 + \varphi_1(\bar{x}) \varphi_2)(\bar{x})$. -/
theorem frechetSubdiff_mul_eq {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : VariationalAnalysis.IsMapCalmAt φ₁ xBar)
    (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x * φ₂ x : ℝ) : EReal)) xBar =
      VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar :=
  frechetSubdiff_mul_coe_eq_of_isCalmOnAt (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₁)
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₂)

/-- **Product rule for singular regular subgradients**. -/
theorem frechetSingularSubdiff_mul_eq_zero {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : VariationalAnalysis.IsMapCalmAt φ₁ xBar)
    (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar) :
    frechetSingularSubdiff (fun x ↦ ((φ₁ x * φ₂ x : ℝ) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_mul_coe_eq_zero_of_isCalmOnAt (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₁)
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₂)

/-- **Product rule with Fréchet differentiable first factor (`HasFDerivAt` form)**. -/
theorem frechetSubdiff_mul_eq_of_hasFDerivAt {φ₁ φ₂ : X → ℝ} {φ₁' : X →L[ℝ] ℝ} {xBar : X}
    (hφ₁ : HasFDerivAt φ₁ φ₁' xBar) (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x * φ₂ x : ℝ) : EReal)) xBar =
      {φ₂ xBar • φ₁'} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar := by
  rw [frechetSubdiff_mul_eq hφ₁.isMapCalmAt hφ₂]
  have hadd : (fun x ↦ ((φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x : ℝ) : EReal)) =
      fun x ↦ ((φ₁ xBar * φ₂ x : ℝ) : EReal) + ((φ₂ xBar * φ₁ x : ℝ) : EReal) := by
    ext x; rw [← EReal.coe_add, add_comm]
  rw [hadd]
  ext ξ
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_const_mul_seminormed hφ₁ (φ₂ xBar)), mem_singleton_add_iff]

/-- **Product rule with Fréchet differentiable first factor (`DifferentiableAt` form)**. -/
theorem frechetSubdiff_mul_eq_of_differentiableAt {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : DifferentiableAt ℝ φ₁ xBar) (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x * φ₂ x : ℝ) : EReal)) xBar =
      {φ₂ xBar • fderiv ℝ φ₁ xBar} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar :=
  frechetSubdiff_mul_eq_of_hasFDerivAt hφ₁.hasFDerivAt hφ₂

/-- **Quotient rule for regular subgradients**: if $\varphi_1, \varphi_2 : X \to \mathbb{R}$ are
calm at $\bar{x}$ and $\varphi_2(\bar{x}) \neq 0$, then
$\widehat{\partial}(\varphi_1 / \varphi_2)(\bar{x}) = [\varphi_2(\bar{x})]^{-2}
\widehat{\partial}(\varphi_2(\bar{x}) \varphi_1 - \varphi_1(\bar{x}) \varphi_2)(\bar{x})$. -/
theorem frechetSubdiff_div_eq {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : VariationalAnalysis.IsMapCalmAt φ₁ xBar)
    (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar) (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x / φ₂ x : ℝ) : EReal)) xBar =
      ((φ₂ xBar) ^ 2)⁻¹ • VariationalAnalysis.frechetSubdiff
        (fun x ↦ ((φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar :=
  frechetSubdiff_div_coe_eq_of_isCalmOnAt (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₁)
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₂) hφ₂_ne

/-- **Quotient rule for singular regular subgradients**. -/
theorem frechetSingularSubdiff_div_eq_zero {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : VariationalAnalysis.IsMapCalmAt φ₁ xBar)
    (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar) (hφ₂_ne : φ₂ xBar ≠ 0) :
    frechetSingularSubdiff (fun x ↦ ((φ₁ x / φ₂ x : ℝ) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_div_coe_eq_zero_of_isCalmOnAt (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₁)
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₂) hφ₂_ne

/-- **Quotient rule with Fréchet differentiable numerator (`HasFDerivAt` form)**. -/
theorem frechetSubdiff_div_eq_of_hasFDerivAt {φ₁ φ₂ : X → ℝ} {φ₁' : X →L[ℝ] ℝ} {xBar : X}
    (hφ₁ : HasFDerivAt φ₁ φ₁' xBar) (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar)
    (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x / φ₂ x : ℝ) : EReal)) xBar =
      ((φ₂ xBar) ^ 2)⁻¹ • ({φ₂ xBar • φ₁'} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ ((-φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar) := by
  rw [frechetSubdiff_div_eq hφ₁.isMapCalmAt hφ₂ hφ₂_ne]
  congr 1
  have hadd : (fun x ↦ ((φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x : ℝ) : EReal)) =
      fun x ↦ ((-φ₁ xBar * φ₂ x : ℝ) : EReal) + ((φ₂ xBar * φ₁ x : ℝ) : EReal) := by
    ext x; rw [← EReal.coe_add]; congr 1; ring
  rw [hadd]
  ext ξ
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_const_mul_seminormed hφ₁ (φ₂ xBar)), mem_singleton_add_iff]

/-- **Quotient rule with Fréchet differentiable numerator (`DifferentiableAt` form)**. -/
theorem frechetSubdiff_div_eq_of_differentiableAt {φ₁ φ₂ : X → ℝ} {xBar : X}
    (hφ₁ : DifferentiableAt ℝ φ₁ xBar) (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar)
    (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((φ₁ x / φ₂ x : ℝ) : EReal)) xBar =
      ((φ₂ xBar) ^ 2)⁻¹ • ({φ₂ xBar • fderiv ℝ φ₁ xBar} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ ((-φ₁ xBar * φ₂ x : ℝ) : EReal)) xBar) :=
  frechetSubdiff_div_eq_of_hasFDerivAt hφ₁.hasFDerivAt hφ₂ hφ₂_ne

/-- **Reciprocal rule for regular subgradients**: if $\varphi : X \to \mathbb{R}$ is calm at
$\bar{x}$ and $\varphi(\bar{x}) \neq 0$, then $\widehat{\partial}(1 / \varphi)(\bar{x}) =
-[\varphi(\bar{x})]^{-2} \widehat{\partial}^+ \varphi(\bar{x})$. -/
theorem frechetSubdiff_inv_eq {φ : X → ℝ} {xBar : X}
    (hφ : VariationalAnalysis.IsMapCalmAt φ xBar) (hφ_ne : φ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((1 / φ x : ℝ) : EReal)) xBar =
      (-((φ xBar) ^ 2)⁻¹) • upperFrechetSubdiff (fun x ↦ (φ x : EReal)) xBar :=
  frechetSubdiff_inv_coe_eq_of_isCalmOnAt (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ) hφ_ne

/-- **Reciprocal rule for singular regular subgradients**. -/
theorem frechetSingularSubdiff_inv_eq_zero {φ : X → ℝ} {xBar : X}
    (hφ : VariationalAnalysis.IsMapCalmAt φ xBar) (hφ_ne : φ xBar ≠ 0) :
    frechetSingularSubdiff (fun x ↦ ((1 / φ x : ℝ) : EReal)) xBar = {0} :=
  frechetSingularSubdiff_div_eq_zero (hasFDerivAt_const (1 : ℝ) xBar).isMapCalmAt hφ hφ_ne

end RealFunctions

section ERealFunctions

private lemma ereal_toReal_ne_zero {z : EReal} (hb : z ≠ ⊥) (ht : z ≠ ⊤) (hz : z ≠ 0) :
    z.toReal ≠ 0 := fun h0 ↦ hz <| by rw [← EReal.coe_toReal ht hb, h0, EReal.coe_zero]

private lemma eventuallyEq_mul_coe_toReal {X : Type*} [SeminormedAddCommGroup X]
    {φ₁ φ₂ : X → EReal} {xBar : X} (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) :
    (fun x ↦ φ₁ x * φ₂ x) =ᶠ[𝓝 xBar] fun x ↦ (((φ₁ x).toReal * (φ₂ x).toReal : ℝ) : EReal) := by
  filter_upwards [hφ₁.eventually_finite, hφ₂.eventually_finite] with x hx₁ hx₂
  conv_lhs => rw [← EReal.coe_toReal hx₁.2 hx₁.1, ← EReal.coe_toReal hx₂.2 hx₂.1]
  exact (EReal.coe_mul _ _).symm

private lemma eventuallyEq_linear_comb_toReal {X : Type*} [SeminormedAddCommGroup X]
    {φ₁ φ₂ : X → EReal} {xBar : X} (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar)
    (c₁ c₂ : ℝ) :
    (fun x ↦ (c₁ : EReal) * φ₁ x + (c₂ : EReal) * φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ ((c₁ * (φ₁ x).toReal + c₂ * (φ₂ x).toReal : ℝ) : EReal) := by
  filter_upwards [hφ₁.eventually_finite, hφ₂.eventually_finite] with x hx₁ hx₂
  conv_lhs => rw [← EReal.coe_toReal hx₁.2 hx₁.1, ← EReal.coe_toReal hx₂.2 hx₂.1,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

private lemma eventuallyEq_div_coe_toReal {X : Type*} [SeminormedAddCommGroup X]
    {φ₁ φ₂ : X → EReal} {xBar : X} (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) :
    (fun x ↦ φ₁ x / φ₂ x) =ᶠ[𝓝 xBar] fun x ↦ (((φ₁ x).toReal / (φ₂ x).toReal : ℝ) : EReal) := by
  filter_upwards [hφ₁.eventually_finite, hφ₂.eventually_finite] with x hx₁ hx₂
  conv_lhs => rw [← EReal.coe_toReal hx₁.2 hx₁.1, ← EReal.coe_toReal hx₂.2 hx₂.1]
  exact (EReal.coe_div _ _).symm

private lemma eventuallyEq_inv_coe_toReal {X : Type*} [SeminormedAddCommGroup X]
    {φ : X → EReal} {xBar : X} (hφ : IsERealCalmAt φ xBar) :
    (fun x ↦ (1 : EReal) / φ x) =ᶠ[𝓝 xBar] fun x ↦ ((1 / (φ x).toReal : ℝ) : EReal) := by
  filter_upwards [hφ.eventually_finite] with x hx
  conv_lhs => rw [← EReal.coe_toReal hx.2 hx.1, ← EReal.coe_one, ← EReal.coe_div]

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Extended-real product rule for regular subgradients**. -/
theorem frechetSubdiff_mul_ereal_eq {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x * φ₂ x) xBar =
      VariationalAnalysis.frechetSubdiff (fun x ↦ φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x) xBar := by
  have heq₂ : (fun x ↦ φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ (((φ₂ xBar).toReal * (φ₁ x).toReal +
        (φ₁ xBar).toReal * (φ₂ x).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_toReal hφ₁.ne_top hφ₁.ne_bot, EReal.coe_toReal hφ₂.ne_top hφ₂.ne_bot] using
      eventuallyEq_linear_comb_toReal hφ₁ hφ₂ (φ₂ xBar).toReal (φ₁ xBar).toReal
  rw [frechetSubdiff_congr_of_eventuallyEq (eventuallyEq_mul_coe_toReal hφ₁ hφ₂),
    frechetSubdiff_congr_of_eventuallyEq heq₂]
  exact frechetSubdiff_mul_coe_eq_of_isCalmOnAt (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₁)
    (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₂)

/-- **Extended-real product rule for singular regular subgradients**. -/
theorem frechetSingularSubdiff_mul_ereal_eq_zero {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) :
    frechetSingularSubdiff (fun x ↦ φ₁ x * φ₂ x) xBar = {0} := by
  rw [frechetSingularSubdiff_congr_of_eventuallyEq (eventuallyEq_mul_coe_toReal hφ₁ hφ₂)]
  exact frechetSingularSubdiff_mul_coe_eq_zero_of_isCalmOnAt
    (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₁) (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₂)

/-- **Extended-real product rule with Fréchet differentiable first factor (`HasFDerivAt` form)**. -/
theorem frechetSubdiff_mul_ereal_eq_of_hasFDerivAt {φ₁ φ₂ : X → EReal} {φ₁' : X →L[ℝ] ℝ}
    {xBar : X} (hφ₁_cal : IsERealCalmAt φ₁ xBar)
    (hφ₁ : HasFDerivAt (fun x ↦ (φ₁ x).toReal) φ₁' xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x * φ₂ x) xBar =
      {(φ₂ xBar).toReal • φ₁'} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ xBar * φ₂ x) xBar := by
  rw [frechetSubdiff_mul_ereal_eq hφ₁_cal hφ₂]
  have hev₁ : (fun x ↦ φ₂ xBar * φ₁ x + φ₁ xBar * φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ φ₁ xBar * φ₂ x + (((φ₂ xBar).toReal * (φ₁ x).toReal : ℝ) : EReal) := by
    filter_upwards [hφ₁_cal.eventually_finite] with x hx₁
    have ht1 : φ₂ xBar = ((φ₂ xBar).toReal : EReal) :=
      (EReal.coe_toReal hφ₂.ne_top hφ₂.ne_bot).symm
    conv_lhs => rw [ht1, ← EReal.coe_toReal hx₁.2 hx₁.1, ← EReal.coe_mul, add_comm]
  rw [frechetSubdiff_congr_of_eventuallyEq hev₁]
  ext ξ
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_const_mul_seminormed hφ₁ (φ₂ xBar).toReal), mem_singleton_add_iff]

/-- **Extended-real product rule with Fréchet differentiable first factor (`DifferentiableAt`
form)**. -/
theorem frechetSubdiff_mul_ereal_eq_of_differentiableAt {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₁_cal : IsERealCalmAt φ₁ xBar)
    (hφ₁ : DifferentiableAt ℝ (fun x ↦ (φ₁ x).toReal) xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x * φ₂ x) xBar =
      {(φ₂ xBar).toReal • fderiv ℝ (fun x ↦ (φ₁ x).toReal) xBar} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ xBar * φ₂ x) xBar :=
  frechetSubdiff_mul_ereal_eq_of_hasFDerivAt hφ₁_cal hφ₁.hasFDerivAt hφ₂

/-- **Extended-real quotient rule for regular subgradients**. -/
theorem frechetSubdiff_div_ereal_eq {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x / φ₂ x) xBar =
      ((φ₂ xBar).toReal ^ 2)⁻¹ •
        VariationalAnalysis.frechetSubdiff (fun x ↦ φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x) xBar := by
  have heq₂ : (fun x ↦ φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ (((φ₂ xBar).toReal * (φ₁ x).toReal -
        (φ₁ xBar).toReal * (φ₂ x).toReal : ℝ) : EReal) := by
    filter_upwards [hφ₁.eventually_finite, hφ₂.eventually_finite] with x hx₁ hx₂
    have ht1 := (EReal.coe_toReal hφ₁.ne_top hφ₁.ne_bot).symm
    have ht2 := (EReal.coe_toReal hφ₂.ne_top hφ₂.ne_bot).symm
    conv_lhs => rw [ht1, ht2, ← EReal.coe_toReal hx₁.2 hx₁.1, ← EReal.coe_toReal hx₂.2 hx₂.1,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
  rw [frechetSubdiff_congr_of_eventuallyEq (eventuallyEq_div_coe_toReal hφ₁ hφ₂),
    frechetSubdiff_congr_of_eventuallyEq heq₂]
  exact frechetSubdiff_div_coe_eq_of_isCalmOnAt (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₁)
    (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₂)
    (ereal_toReal_ne_zero hφ₂.ne_bot hφ₂.ne_top hφ₂_ne)

/-- **Extended-real quotient rule for singular regular subgradients**. -/
theorem frechetSingularSubdiff_div_ereal_eq_zero {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₁ : IsERealCalmAt φ₁ xBar) (hφ₂ : IsERealCalmAt φ₂ xBar) (hφ₂_ne : φ₂ xBar ≠ 0) :
    frechetSingularSubdiff (fun x ↦ φ₁ x / φ₂ x) xBar = {0} := by
  rw [frechetSingularSubdiff_congr_of_eventuallyEq (eventuallyEq_div_coe_toReal hφ₁ hφ₂)]
  exact frechetSingularSubdiff_div_coe_eq_zero_of_isCalmOnAt
    (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₁) (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₂)
    (ereal_toReal_ne_zero hφ₂.ne_bot hφ₂.ne_top hφ₂_ne)

/-- **Extended-real quotient rule with Fréchet differentiable numerator (`HasFDerivAt` form)**. -/
theorem frechetSubdiff_div_ereal_eq_of_hasFDerivAt {φ₁ φ₂ : X → EReal} {φ₁' : X →L[ℝ] ℝ}
    {xBar : X} (hφ₁_cal : IsERealCalmAt φ₁ xBar)
    (hφ₁ : HasFDerivAt (fun x ↦ (φ₁ x).toReal) φ₁' xBar) (hφ₂ : IsERealCalmAt φ₂ xBar)
    (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x / φ₂ x) xBar =
      ((φ₂ xBar).toReal ^ 2)⁻¹ • ({(φ₂ xBar).toReal • φ₁'} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ -φ₁ xBar * φ₂ x) xBar) := by
  rw [frechetSubdiff_div_ereal_eq hφ₁_cal hφ₂ hφ₂_ne]; congr 1
  have hev₁ : (fun x ↦ φ₂ xBar * φ₁ x - φ₁ xBar * φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ (-φ₁ xBar * φ₂ x) + (((φ₂ xBar).toReal * (φ₁ x).toReal : ℝ) : EReal) := by
    filter_upwards [hφ₁_cal.eventually_finite, hφ₂.eventually_finite] with x hx₁ hx₂
    have ht1 := (EReal.coe_toReal hφ₁_cal.ne_top hφ₁_cal.ne_bot).symm
    have ht2 := (EReal.coe_toReal hφ₂.ne_top hφ₂.ne_bot).symm
    conv_lhs => rw [ht1, ht2, ← EReal.coe_toReal hx₁.2 hx₁.1, ← EReal.coe_toReal hx₂.2 hx₂.1,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_sub]
    conv_rhs => rw [ht1, ← EReal.coe_toReal hx₂.2 hx₂.1, ← EReal.coe_neg, ← EReal.coe_mul,
      ← EReal.coe_add]
    congr 1; ring
  rw [frechetSubdiff_congr_of_eventuallyEq hev₁]
  ext ξ
  rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_const_mul_seminormed hφ₁ (φ₂ xBar).toReal), mem_singleton_add_iff]

/-- **Extended-real quotient rule with Fréchet differentiable numerator (`DifferentiableAt`
form)**. -/
theorem frechetSubdiff_div_ereal_eq_of_differentiableAt {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₁_cal : IsERealCalmAt φ₁ xBar)
    (hφ₁ : DifferentiableAt ℝ (fun x ↦ (φ₁ x).toReal) xBar) (hφ₂ : IsERealCalmAt φ₂ xBar)
    (hφ₂_ne : φ₂ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x / φ₂ x) xBar =
      ((φ₂ xBar).toReal ^ 2)⁻¹ • ({(φ₂ xBar).toReal • fderiv ℝ (fun x ↦ (φ₁ x).toReal) xBar} +
        VariationalAnalysis.frechetSubdiff (fun x ↦ -φ₁ xBar * φ₂ x) xBar) :=
  frechetSubdiff_div_ereal_eq_of_hasFDerivAt hφ₁_cal hφ₁.hasFDerivAt hφ₂ hφ₂_ne

/-- **Extended-real reciprocal rule for regular subgradients**. -/
theorem frechetSubdiff_inv_ereal_eq {φ : X → EReal} {xBar : X}
    (hφ : IsERealCalmAt φ xBar) (hφ_ne : φ xBar ≠ 0) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (1 : EReal) / φ x) xBar =
      (-((φ xBar).toReal ^ 2)⁻¹) • upperFrechetSubdiff φ xBar := by
  have heq₂ : (fun x ↦ ((φ x).toReal : EReal)) =ᶠ[𝓝 xBar] φ :=
    hφ.eventually_finite.mono fun _ hx ↦ EReal.coe_toReal hx.2 hx.1
  rw [frechetSubdiff_congr_of_eventuallyEq (eventuallyEq_inv_coe_toReal hφ),
    frechetSubdiff_inv_coe_eq_of_isCalmOnAt (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ)
      (ereal_toReal_ne_zero hφ.ne_bot hφ.ne_top hφ_ne),
    upperFrechetSubdiff_congr_of_eventuallyEq heq₂]

/-- **Extended-real reciprocal rule for singular regular subgradients**. -/
theorem frechetSingularSubdiff_inv_ereal_eq_zero {φ : X → EReal} {xBar : X}
    (hφ : IsERealCalmAt φ xBar) (hφ_ne : φ xBar ≠ 0) :
    frechetSingularSubdiff (fun x ↦ (1 : EReal) / φ x) xBar = {0} := by
  rw [frechetSingularSubdiff_congr_of_eventuallyEq (eventuallyEq_inv_coe_toReal hφ)]
  have h1 : IsCalmOnAt (fun _ : X ↦ (1 : ℝ)) Set.univ xBar :=
    ⟨0, le_rfl, trivial, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩
  exact frechetSingularSubdiff_div_coe_eq_zero_of_isCalmOnAt h1
    (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ)
    (ereal_toReal_ne_zero hφ.ne_bot hφ.ne_top hφ_ne)

end ERealFunctions

end ProductQuotientRules

end Papers.arxiv_2405_20737
