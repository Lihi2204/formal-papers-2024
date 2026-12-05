module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.BaseExpansions
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
/-! # Asymptotic Expansions and Viscosity Characterization for $p > 2$ (`arXiv:2412.19410v1`)
Asymptotic expansion for $C^2$ functions (`pro:asexp-greater2`), quantitative $C^3$ expansion
(`pro:asexp-greater2-quantitative`, `thm:main-p-greater2`, uniform-on-set bounds) with explicit
positive universal constants (`expansionErrConst₁_def`, `expansionErrConst₂_def`,
`expansionErrConst₁_pos`, `expansionErrConst₂_pos`), smooth sub/supersolution equivalence
(`prop:subsupersmooth`, `thm:subsupersmooth-bis`), and asymptotic mean value characterization of
viscosity solutions (`teo-f>0-sect`, `teo-f>0-intro-bis`), proved under standard Lean axioms. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  Viscosity
open scoped ContDiff Gradient InnerProductSpace Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "bvol(" x ", " r ")" => volume.restrict (ball x r)
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
local notation "negCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sInf (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x

/-! ### Section 1: Algebraic, Derivative, and Infimum Helpers -/

private lemma rpow_anti_of_nonpos' {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b) (hq : q ≤ 0) :
    b ^ q ≤ a ^ q := by
  rw [← neg_neg q, Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (neg_nonneg.mpr hq))

private lemma rTow_sq (p ε : ℝ) {c : ℝ} (hc : 0 < c) :
    rTow(p, ε, c) ^ 2 = ε ^ 2 * c ^ (-alphaParam p) := by
  rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le]; congr 2; push_cast; ring

private lemma rTow_cube (p ε : ℝ) {c : ℝ} (hc : 0 < c) :
    rTow(p, ε, c) ^ 3 = ε ^ 2 * (ε * c ^ (-(3 / 2 : ℝ) * alphaParam p)) := by
  rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le]
  rw [show (-alphaParam p / 2) * (3 : ℕ) = -(3 / 2 : ℝ) * alphaParam p by push_cast; ring]; ring

private lemma rPos_sq (p ε : ℝ) {c : ℝ} (hc : 0 < c) :
    rPos(p, ε, c) ^ 2 = ε ^ 2 * (ε ^ 2 * c ^ (2 * (1 - alphaParam p))) := by
  rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul hc.le]
  rw [show (1 - alphaParam p) * (2 : ℕ) = 2 * (1 - alphaParam p) by push_cast; ring]; ring

private lemma truncUpper_step_eq {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    rPos(p, ε, truncUpper p ε) = ε ^ (2 * (p - 1) / p) := by
  rw [truncUpper_def, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε,
    alphaParam_def]; congr 1; push_cast; grind

private lemma truncLower_step_eq {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    rTow(p, ε, truncLower p ε) = ε ^ ((2 * p - 2) / (3 * p - 4)) := by
  rw [truncLower_def, ← Real.rpow_mul hε.le]; conv_lhs => enter [1]; rw [← Real.rpow_one ε]
  rw [← Real.rpow_add hε, alphaParam_def]; congr 1; grind

private lemma norm_gradient_eq_norm_iteratedFDeriv_one {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) :
    ‖∇ φ x‖ = ‖iteratedFDeriv ℝ 1 φ x‖ := by
  rw [norm_iteratedFDeriv_one, ← toDual_gradient, LinearIsometryEquiv.norm_map]

private lemma norm_hessianOperator_le_norm_iteratedFDeriv_two {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) :
    ‖hessianOperator φ x‖ ≤ ‖iteratedFDeriv ℝ 2 φ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  set w := hessianOperator φ x v
  rcases eq_or_ne w 0 with hw | hw
  · rw [hw, norm_zero]; positivity
  · have hsq : ‖w‖ ^ 2 = iteratedFDeriv ℝ 2 φ x ![v, w] := by
      rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, ← inner_hessianOperator_left, real_inner_self_eq_norm_sq]
    have hle : |iteratedFDeriv ℝ 2 φ x ![v, w]| ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v‖ * ‖w‖) := by
      have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 φ x) ![v, w]
      simpa [Real.norm_eq_abs, Fin.prod_univ_two] using h1
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h2 : ‖w‖ ^ 2 ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ * ‖w‖ :=
      calc ‖w‖ ^ 2 = iteratedFDeriv ℝ 2 φ x ![v, w] := hsq
        _ ≤ |iteratedFDeriv ℝ 2 φ x ![v, w]| := le_abs_self _
        _ ≤ ‖iteratedFDeriv ℝ 2 φ x‖ * (‖v‖ * ‖w‖) := hle
        _ = ‖iteratedFDeriv ℝ 2 φ x‖ * ‖v‖ * ‖w‖ := by ring
    nlinarith

private lemma abs_normalizedPLaplacian_le {d : ℕ} {p : ℝ} (hp : 2 ≤ p) {φ : Euc d → ℝ} {x : Euc d}
    (hg : ∇ φ x ≠ 0) :
    |normalizedPLaplacian p φ x| ≤ ((d : ℝ) + (p - 2)) * ‖hessianOperator φ x‖ := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  set H := hessianOperator φ x
  set e : Euc d := (‖∇ φ x‖)⁻¹ • ∇ φ x
  have he : ‖e‖ = 1 := by simp [e, norm_smul, (norm_pos_iff.mpr hg).ne']
  have htr : |LinearMap.trace ℝ (Euc d) (H : Euc d →ₗ[ℝ] Euc d)| ≤ (d : ℝ) * ‖H‖ := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin d, |⟪b i, (H : Euc d →ₗ[ℝ] Euc d) (b i)⟫_ℝ| ≤ ‖H‖ := fun i ↦ by
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      exact (abs_real_inner_le_norm _ _).trans (by simpa [hbi] using H.le_opNorm (b i))
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp)
  have hdir : |⟪H e, e⟫_ℝ| ≤ ‖H‖ :=
    (abs_real_inner_le_norm _ _).trans (by simpa [he] using H.le_opNorm e)
  rw [normalizedPLaplacian_def]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ p - 2)]
  nlinarith [htr, hdir]

private lemma classicalPLaplacian_eq_zero_of_gradient_eq_zero {d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Euc d → ℝ} {x : Euc d} (hg : ∇ φ x = 0) : classicalPLaplacian p φ x = 0 := by
  rw [classicalPLaplacian_eq_trace_add, infinityLaplacian_def, hg, norm_zero,
    Real.zero_rpow (by linarith : p - 2 ≠ 0), map_zero, inner_zero_left, zero_mul, mul_zero,
    add_zero]

private lemma grad_ne_zero_of_classicalPLaplacian_ne_zero {d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Euc d → ℝ} {x : Euc d} (hΔ : classicalPLaplacian p φ x ≠ 0) : ∇ φ x ≠ 0 :=
  fun hg ↦ hΔ (classicalPLaplacian_eq_zero_of_gradient_eq_zero hp hg)

private lemma signedPower_classicalPLaplacian_eq_geom {d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Euc d → ℝ} {x : Euc d} (hg : ∇ φ x ≠ 0) (hΔ : 0 ≤ classicalPLaplacian p φ x) :
    signedPower p (classicalPLaplacian p φ x) =
      ‖∇ φ x‖ ^ alphaParam p * (normalizedPLaplacian p φ x) ^ (1 - alphaParam p) := by
  have hgn : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hg
  have hL : 0 ≤ normalizedPLaplacian p φ x := by
    rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg] at hΔ
    exact nonneg_of_mul_nonneg_right hΔ (Real.rpow_pos_of_pos hgn _)
  rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg,
    signedPower_of_nonneg p (mul_nonneg (Real.rpow_nonneg hgn.le _) hL),
    mul_rpow_one_div_sub_one_eq hp hgn hL]

private lemma sInf_image_sub_const' {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddBelow (f '' s)) (k : ℝ) : sInf ((fun c ↦ f c - k) '' s) = sInf (f '' s) - k := by
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine le_csInf (hs.image _) fun _ ⟨c, hc, h⟩ ↦ h ▸ ?_
    have hbk : BddBelow ((fun c ↦ f c - k) '' s) :=
      ⟨hb.some - k, by rintro _ ⟨y, hy, rfl⟩; linarith [hb.some_mem ⟨y, hy, rfl⟩]⟩
    linarith [csInf_le hbk ⟨c, hc, rfl⟩]
  · refine le_csInf (hs.image _) fun _ ⟨c, hc, h⟩ ↦
      h ▸ sub_le_sub_right (csInf_le hb ⟨c, hc, rfl⟩) k

private lemma sInf_image_const_mul' {α : Type*} {s : Set α} (hs : s.Nonempty) {f : α → ℝ}
    (hb : BddBelow (f '' s)) {a : ℝ} (ha : 0 < a) :
    sInf ((fun c ↦ a * f c) '' s) = a * sInf (f '' s) := by
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' ha]
    refine le_csInf (hs.image _) fun _ ⟨c, hc, h⟩ ↦ h ▸ (div_le_iff₀' ha).mpr ?_
    exact csInf_le ⟨a * hb.some, by
      rintro _ ⟨y, hy, rfl⟩; exact mul_le_mul_of_nonneg_left (hb.some_mem ⟨y, hy, rfl⟩) ha.le⟩
      ⟨c, hc, rfl⟩
  · refine le_csInf (hs.image _) fun _ ⟨c, hc, h⟩ ↦
      h ▸ mul_le_mul_of_nonneg_left (csInf_le hb ⟨c, hc, rfl⟩) ha.le

private lemma abs_sInf_sub_sInf_le {α : Type*} {s : Set α} (hs : s.Nonempty) {f g : α → ℝ}
    (hf : BddBelow (f '' s)) (hg : BddBelow (g '' s)) {E : ℝ}
    (hfg : ∀ c ∈ s, |f c - g c| ≤ E) : |sInf (f '' s) - sInf (g '' s)| ≤ E := by
  have h1 {u v : α → ℝ} (hu : BddBelow (u '' s)) (huv : ∀ c ∈ s, u c - v c ≤ E) :
      sInf (u '' s) - sInf (v '' s) ≤ E := by
    rw [sub_le_iff_le_add]
    have : ∀ c ∈ s, sInf (u '' s) - E ≤ v c := fun c hc ↦ by
      linarith [csInf_le hu ⟨c, hc, rfl⟩, huv c hc]
    linarith [le_csInf (hs.image _) (by rintro _ ⟨c, hc, rfl⟩; exact this c hc)]
  exact abs_le.mpr ⟨by
      have h2 := h1 (u := g) (v := f) hg fun c hc ↦ by linarith [(abs_le.mp (hfg c hc)).1]
      linarith,
    h1 (u := f) (v := g) hf fun c hc ↦ (abs_le.mp (hfg c hc)).2⟩

private lemma exists_bdd_on_half_ball {d : ℕ} {R : ℝ} (hR : 0 < R) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContinuousOn φ (ball x R)) :
    AEStronglyMeasurable φ bvol(x, R / 2) ∧ ∃ B, ∀ y ∈ ball x (R / 2), |φ y| ≤ B := by
  have hsub : closedBall x (R / 2) ⊆ ball x R := closedBall_subset_ball (half_lt_self hR)
  have hmeas : AEStronglyMeasurable φ bvol(x, R / 2) :=
    (hφ.mono (ball_subset_closedBall.trans hsub)).aestronglyMeasurable measurableSet_ball
  obtain ⟨B, hB⟩ := (isCompact_closedBall x (R / 2)).bddAbove_image ((hφ.mono hsub).abs)
  exact ⟨hmeas, B, fun y hy ↦ hB ⟨y, ball_subset_closedBall hy, rfl⟩⟩

private lemma bddBelow_posCand_eventually {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {x : Euc d} {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {φ : Euc d → ℝ}
    (hφ : ContinuousOn φ (ball x R)) :
    ∀ᶠ ε in 𝓝[>] 0, BddBelow ((fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε)) := by
  set R₁ : ℝ := min (R / 2) (1 / 2)
  have hR₁ : R₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (half_pos hR) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨hmeas, hbdd⟩ := exists_bdd_on_half_ball hR hφ
  have hsub : ball x R₁ ⊆ ball x (R / 2) := ball_subset_ball (min_le_left _ _)
  obtain ⟨ε_bar, hε_bar, hwd⟩ := exists_eps_wellDefined_avgOp hd hp hR₁ x hT
    (hmeas.mono_set hsub) ⟨hbdd.choose, fun y hy ↦ hbdd.choose_spec y (hsub hy)⟩
  filter_upwards [Ioo_mem_nhdsGT hε_bar.1] with ε hε using (hwd ε hε).2.2.2.2.2.2.1

/-! ### Section 2: $C^2$ Asymptotic Expansion (`pro:asexp-greater2`, `main.tex` L955–1012) -/

/-- Pointwise $C^2$ asymptotic expansion for $\mathcal{A}_\varepsilon^+[\varphi](x)$ when
$\Delta_p\varphi(x) > 0$ (`\label{pro:asexp-greater2}`, Step 1). -/
theorem avgOpPos_sub_isLittleO_of_contDiffAt {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ∇ φ x ≠ 0) (hΔ : 0 < classicalPLaplacian p φ x) :
    (fun ε ↦ avgOpPos d p m M ε φ x - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  set α := alphaParam p; set g := ‖∇ φ x‖; set L := normalizedPLaplacian p φ x
  have hα0 : 0 < α := alphaParam_pos hp; have hα1 : α < 1 := alphaParam_lt_one (by linarith)
  have hgn : 0 < g := norm_pos_iff.mpr hg
  have hLn : 0 < L := by
    rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg] at hΔ
    exact pos_of_mul_pos_right hΔ (Real.rpow_nonneg hgn.le _)
  have hJ : signedPower p (classicalPLaplacian p φ x) = g ^ α * L ^ (1 - α) :=
    signedPower_classicalPLaplacian_eq_geom hp hg hΔ.le
  rw [isLittleO_iff]; intro η hη
  have hcont : ContinuousAt (fun t : ℝ ↦ (g + t) ^ α * (L + t) ^ (1 - α)) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by rw [Pi.add_apply, id_eq, add_zero]; exact hgn.ne'))).mul
      ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by rw [Pi.add_apply, id_eq, add_zero]; exact hLn.ne')))
  obtain ⟨δ₀, hδ₀, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  set δ : ℝ := min (min (g / 2) (L / 2)) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hgn) (half_pos hLn)) (half_pos hδ₀)
  have hgδ : 0 < g - δ := by
    linarith [min_le_left (g / 2) (L / 2), min_le_left (min (g / 2) (L / 2)) (δ₀ / 2)]
  have hLδ : 0 < L - δ := by
    linarith [min_le_right (g / 2) (L / 2), min_le_left (min (g / 2) (L / 2)) (δ₀ / 2)]
  have hlo_diff : g ^ α * L ^ (1 - α) - (g - δ) ^ α * (L - δ) ^ (1 - α) ≤ η / 2 := by
    have hb := hδ_ball (y := -δ) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₀))
    dsimp only at hb
    rw [Real.dist_eq, add_zero, add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg] at hb
    have := (abs_le.mp hb.le).1; linarith
  have hhi_diff : (g + δ) ^ α * (L + δ) ^ (1 - α) - g ^ α * L ^ (1 - α) ≤ η / 2 := by
    have hb := hδ_ball (y := δ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₀))
    dsimp only at hb; rw [Real.dist_eq, add_zero, add_zero] at hb
    exact (abs_le.mp hb.le).2
  obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((sup_ball_sub_isLittleO_grad_of_contDiffAt hφ).bound hδ))
  obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tugOfWarMean_sub_isLittleO_of_contDiffAt hd hp.le hφ hg).bound hδ))
  have htrunc_err : Tendsto (fun ε ↦ α * (g + δ) * (m ε) ^ (1 - α) +
      (1 - α) * (L + δ) * (M ε) ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hT.tendsto_m_rpow_one_sub_alpha hp).const_mul (α * (g + δ))).add
      ((hT.tendsto_M_rpow_neg_alpha hp).const_mul ((1 - α) * (L + δ)))
  filter_upwards [self_mem_nhdsWithin, hT.eventually_le,
    hT.tendsto_step_M.eventually (Iio_mem_nhds hr₁),
    hT.tendsto_step_m.eventually (Iio_mem_nhds hr₂),
    htrunc_err.eventually (Iio_mem_nhds (half_pos hη))] with ε hε hmM hM_r₁ hm_r₂ herr
  have hε0 : (0 : ℝ) < ε := hε
  have hm0 : 0 < m ε := hT.m_pos hε0
  set F_hi : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * (g + δ) + (1 - α) * c ^ (-α) * (L + δ)
  have hpt : ∀ c ∈ Icc (m ε) (M ε),
      φ x + ε ^ 2 * ((g - δ) ^ α * (L - δ) ^ (1 - α)) ≤ posCand(d, p, ε, φ, x, c) ∧
      posCand(d, p, ε, φ, x, c) ≤ φ x + ε ^ 2 * F_hi c := fun c hc ↦ by
    have hc0 : 0 < c := hm0.trans_le hc.1
    have hrc1_pos : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε0) (Real.rpow_pos_of_pos hc0 _)
    have hrc1_lt : rPos(p, ε, c) < r₁ := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hc0.le hc.2 (by linarith : 0 ≤ 1 - α)) (sq_nonneg ε)).trans_lt hM_r₁
    have hrc2_pos : 0 < rTow(p, ε, c) := mul_pos hε0 (Real.rpow_pos_of_pos hc0 _)
    have hrc2_lt : rTow(p, ε, c) < r₂ := (mul_le_mul_of_nonneg_left
      (rpow_anti_of_nonpos' hm0 hc.1 (by linarith)) hε0.le).trans_lt hm_r₂
    have hb1 := hr₁p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc1_pos]) hrc1_pos
    have hb2 := hr₂p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc2_pos]) hrc2_pos
    rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hrc1_pos.le] at hb1
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), rTow_sq p ε hc0] at hb2
    have hgm : (g - δ) ^ α * (L - δ) ^ (1 - α) ≤
        α * c ^ (1 - α) * (g - δ) + (1 - α) * c ^ (-α) * (L - δ) := by
      have hbd := geom_mean_le_csInf_Icc hgδ.le hLδ.le hα0 hα1 hm0 hmM
      exact hbd.trans (csInf_le ⟨0, by
        rintro _ ⟨y, hy, rfl⟩
        have hy0 : 0 ≤ y := (hm0.trans_le hy.1).le
        exact add_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hy0 _)) hgδ.le)
          (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hy0 _)) hLδ.le)⟩ ⟨c, hc, rfl⟩)
    have hb1_lo : φ x + rPos(p, ε, c) * (g - δ) ≤ sSup (φ '' ball x rPos(p, ε, c)) := by
      linarith [(abs_le.mp hb1).1, show rPos(p, ε, c) * (g - δ) =
        rPos(p, ε, c) * g - δ * rPos(p, ε, c) by dsimp [g]; ring]
    have hb2_lo : φ x + ε ^ 2 * c ^ (-α) * (L - δ) ≤
        tugOfWarMean d p rTow(p, ε, c) φ x := by
      linarith [(abs_le.mp hb2).1, show ε ^ 2 * c ^ (-α) * (L - δ) =
        ε ^ 2 * c ^ (-alphaParam p) * normalizedPLaplacian p φ x -
          δ * (ε ^ 2 * c ^ (-alphaParam p)) by dsimp [α, L]; ring]
    have hlow : φ x + ε ^ 2 * (α * c ^ (1 - α) * (g - δ) + (1 - α) * c ^ (-α) * (L - δ)) ≤
        posCand(d, p, ε, φ, x, c) := by
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1_lo hα0.le)
        (mul_le_mul_of_nonneg_left hb2_lo (by linarith : 0 ≤ 1 - α))
      dsimp only [α] at hcomb
      calc φ x + ε ^ 2 * (α * c ^ (1 - α) * (g - δ) + (1 - α) * c ^ (-α) * (L - δ))
          = α * (φ x + rPos(p, ε, c) * (g - δ)) +
              (1 - α) * (φ x + ε ^ 2 * c ^ (-α) * (L - δ)) := by dsimp [α]; ring
        _ ≤ posCand(d, p, ε, φ, x, c) := hcomb
    have hb1_hi : sSup (φ '' ball x rPos(p, ε, c)) ≤ φ x + rPos(p, ε, c) * (g + δ) := by
      linarith [(abs_le.mp hb1).2, show rPos(p, ε, c) * (g + δ) =
        rPos(p, ε, c) * g + δ * rPos(p, ε, c) by dsimp [g]; ring]
    have hb2_hi : tugOfWarMean d p rTow(p, ε, c) φ x ≤
        φ x + ε ^ 2 * c ^ (-α) * (L + δ) := by
      linarith [(abs_le.mp hb2).2, show ε ^ 2 * c ^ (-α) * (L + δ) =
        ε ^ 2 * c ^ (-alphaParam p) * normalizedPLaplacian p φ x +
          δ * (ε ^ 2 * c ^ (-alphaParam p)) by dsimp [α, L]; ring]
    have hup : posCand(d, p, ε, φ, x, c) ≤ φ x + ε ^ 2 * F_hi c := by
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hb1_hi hα0.le)
        (mul_le_mul_of_nonneg_left hb2_hi (by linarith : 0 ≤ 1 - α))
      dsimp only [α] at hcomb
      calc posCand(d, p, ε, φ, x, c)
          ≤ alphaParam p * (φ x + rPos(p, ε, c) * (g + δ)) +
              (1 - alphaParam p) * (φ x + ε ^ 2 * c ^ (-α) * (L + δ)) := hcomb
        _ = φ x + ε ^ 2 * F_hi c := by dsimp [F_hi, α]; ring
    exact ⟨(add_le_add_right (mul_le_mul_of_nonneg_left hgm (sq_nonneg ε)) _).trans hlow, hup⟩
  have hne : (Icc (m ε) (M ε)).Nonempty := nonempty_Icc.mpr hmM
  have hlo_inf : φ x + ε ^ 2 * ((g - δ) ^ α * (L - δ) ^ (1 - α)) ≤ avgOpPos d p m M ε φ x := by
    rw [avgOpPos_def]
    exact le_csInf (hne.image _) fun _ ⟨c, hc, h⟩ ↦ h ▸ (hpt c hc).1
  have hbdd : BddBelow ((fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε)) :=
    ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact (hpt c hc).1⟩
  have hhi_inf : avgOpPos d p m M ε φ x ≤ φ x + ε ^ 2 * sInf (F_hi '' Icc (m ε) (M ε)) := by
    rw [avgOpPos_def, ← sub_le_iff_le_add', ← div_le_iff₀' (sq_pos_of_pos hε0)]
    refine le_csInf (hne.image _) fun _ ⟨c, hc, h⟩ ↦ h ▸ (div_le_iff₀' (sq_pos_of_pos hε0)).mpr ?_
    linarith [csInf_le hbdd ⟨c, hc, rfl⟩, (hpt c hc).2]
  have hA2 := abs_geom_mean_sub_csInf_Icc_le (by linarith : 0 ≤ g + δ) (by linarith : 0 ≤ L + δ)
    hα0 hα1 hm0 hmM
  have hsInf_le : sInf (F_hi '' Icc (m ε) (M ε)) ≤ (g + δ) ^ α * (L + δ) ^ (1 - α) +
      α * (g + δ) * (m ε) ^ (1 - α) + (1 - α) * (L + δ) * (M ε) ^ (-α) := by
    have := (abs_le.mp hA2).1; dsimp [F_hi]; linarith
  have hl : g ^ α * L ^ (1 - α) - η ≤ (g - δ) ^ α * (L - δ) ^ (1 - α) := by linarith
  have hu : sInf (F_hi '' Icc (m ε) (M ε)) ≤ g ^ α * L ^ (1 - α) + η := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε), hJ]
  have h1 := mul_le_mul_of_nonneg_left hl (sq_nonneg ε)
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg ε)
  exact abs_le.mpr ⟨by
      linarith [hlo_inf, h1, show ε ^ 2 * (g ^ α * L ^ (1 - α) - η) =
        ε ^ 2 * (g ^ α * L ^ (1 - α)) - ε ^ 2 * η by ring],
    by linarith [hhi_inf, h2, show ε ^ 2 * (g ^ α * L ^ (1 - α) + η) =
        ε ^ 2 * (g ^ α * L ^ (1 - α)) + ε ^ 2 * η by ring]⟩

/-- Pointwise $C^2$ asymptotic expansion for $\mathcal{A}_\varepsilon^-[\varphi](x)$ when
$\Delta_p\varphi(x) < 0$ (`\label{pro:asexp-greater2}`, Step 2). -/
theorem avgOpNeg_sub_isLittleO_of_contDiffAt {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ∇ φ x ≠ 0) (hΔ : classicalPLaplacian p φ x < 0) :
    (fun ε ↦ avgOpNeg d p m M ε φ x - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  have h := avgOpPos_sub_isLittleO_of_contDiffAt hd hp hT (φ := -φ) hφ.neg
    (by simpa [TauCeti.gradient_neg] using hg) (by rw [classicalPLaplacian_neg]; linarith)
  refine h.neg_left.congr_left fun ε ↦ ?_
  rw [avgOpPos_neg, classicalPLaplacian_neg, signedPower_neg (by linarith)]
  simp only [Pi.neg_apply]; ring

/-- Pointwise $C^2$ asymptotic expansion for $\mathcal{A}_\varepsilon[\varphi](x)$ under
`ContDiffAt ℝ 2 φ x` (`\label{pro:asexp-greater2}`). -/
theorem avgOpSmooth_sub_isLittleO_of_contDiffAt {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ∇ φ x ≠ 0) (hΔ : classicalPLaplacian p φ x ≠ 0) :
    (fun ε ↦ avgOpSmooth d p m M ε φ x - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · refine (avgOpNeg_sub_isLittleO_of_contDiffAt hd hp hT hφ hg hlt).congr_left fun ε ↦ ?_
    simp [avgOpSmooth_def, not_le.mpr hlt]
  · refine (avgOpPos_sub_isLittleO_of_contDiffAt hd hp hT hφ hg hgt).congr_left fun ε ↦ ?_
    simp [avgOpSmooth_def, hgt.le]

/-- **Proposition 3.3 (`\label{pro:asexp-greater2}`, `main.tex` L955–966)** — positive sign case. -/
theorem avgOpPos_sub_isLittleO {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d}
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0)
    (hΔ : 0 < classicalPLaplacian p φ x) :
    (fun ε ↦ avgOpPos d p m M ε φ x - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
  avgOpPos_sub_isLittleO_of_contDiffAt hd hp hT (hφ.contDiffAt (ball_mem_nhds x hε₀.1)) hg hΔ

/-- **Proposition 3.3 (`\label{pro:asexp-greater2}`, `main.tex` L955–966)** — negative sign case. -/
theorem avgOpNeg_sub_isLittleO {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d}
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0)
    (hΔ : classicalPLaplacian p φ x < 0) :
    (fun ε ↦ avgOpNeg d p m M ε φ x - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
  avgOpNeg_sub_isLittleO_of_contDiffAt hd hp hT (hφ.contDiffAt (ball_mem_nhds x hε₀.1)) hg hΔ

/-- **Proposition 3.3** (`\label{pro:asexp-greater2}`, `main.tex` L955–966): $C^2$ asymptotic
expansion under `(H_T)`. -/
theorem avgOpSmooth_sub_isLittleO {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d}
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0)
    (hΔ : classicalPLaplacian p φ x ≠ 0) :
    (fun ε ↦ avgOpSmooth d p m M ε φ x - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
      =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
  avgOpSmooth_sub_isLittleO_of_contDiffAt hd hp hT (hφ.contDiffAt (ball_mem_nhds x hε₀.1)) hg hΔ

/-! ### Section 3: Quantitative $C^3$ Expansions (`pro:asexp-greater2-quantitative`,
`thm:main-p-greater2`, and Uniform-on-Set Bounds) -/

/-- Universal error constant $K_1(d, p) = d + p > 0$ in Theorem 2.1(c) and Proposition 3.6. -/
def expansionErrConst₁ (d : ℕ) (p : ℝ) : ℝ := (d : ℝ) + p

/-- Universal error constant $K_2(d, p) = 1 + K_{\mathrm{ToW}}(d, p) > 0$ in Theorem 2.1(c) and
Proposition 3.6. -/
def expansionErrConst₂ (d : ℕ) (p : ℝ) : ℝ := 1 + tugOfWarErrorConst d p

/-- Explicit step-size threshold $\overline{\varepsilon}(d, p, R, \rho, B_2) > 0$ for the uniform
quantitative $C^3$ expansion on a set with buffer radius $R$, gradient lower bound $\rho$, and
Hessian upper bound $B_2$. -/
def expansionEpsBar (d : ℕ) (p R ρ B₂ : ℝ) : ℝ :=
  min (min (R / 2) (1 / 2))
    ((min (R / (2 * gammaParam d p)) (ρ / (2 * gammaParam d p * (B₂ + 1)))) ^
      ((3 * p - 4) / (2 * p - 2)))

section QuantConstantsAPI
variable (d : ℕ) {p R ρ B₂ : ℝ}

theorem expansionErrConst₁_def (p : ℝ) : expansionErrConst₁ d p = (d : ℝ) + p := by rfl

theorem expansionErrConst₂_def (p : ℝ) :
    expansionErrConst₂ d p = 1 + tugOfWarErrorConst d p := by rfl

theorem expansionEpsBar_def (p R ρ B₂ : ℝ) : expansionEpsBar d p R ρ B₂ =
    min (min (R / 2) (1 / 2))
      ((min (R / (2 * gammaParam d p)) (ρ / (2 * gammaParam d p * (B₂ + 1)))) ^
        ((3 * p - 4) / (2 * p - 2))) := by rfl

theorem expansionErrConst₁_pos (hp : 2 < p) : 0 < expansionErrConst₁ d p := by
  rw [expansionErrConst₁_def]; linarith [d.cast_nonneg (α := ℝ)]

theorem expansionErrConst₂_pos (hp : 2 < p) : 0 < expansionErrConst₂ d p := by
  rw [expansionErrConst₂_def]; linarith [tugOfWarErrorConst_pos d hp.le]

theorem expansionEpsBar_pos (hp : 2 < p) (hR : 0 < R) (hρ : 0 < ρ) (hB₂ : 0 ≤ B₂) :
    0 < expansionEpsBar d p R ρ B₂ := by
  have hγ := gammaParam_pos d hp.le
  rw [expansionEpsBar_def]
  exact lt_min (lt_min (half_pos hR) (by norm_num))
    (Real.rpow_pos_of_pos (lt_min (by positivity) (by positivity)) _)

theorem expansionEpsBar_le_half_R (p R ρ B₂ : ℝ) : expansionEpsBar d p R ρ B₂ ≤ R / 2 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem expansionEpsBar_lt_one (p R ρ B₂ : ℝ) : expansionEpsBar d p R ρ B₂ < 1 :=
  ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)

end QuantConstantsAPI

private lemma abs_avgOpPos_sub_le_core {d : ℕ} (hd : 0 < d) {p R_grad R_tow ε B₁ B₂ B₃ : ℝ}
    (hp : 2 < p) (hRg : 0 < R_grad) (hRt : 0 < R_tow) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {x : Euc d} {φ : Euc d → ℝ}
    (hφg : ContDiffOn ℝ 3 φ (ball x R_grad)) (hφt : ContDiffOn ℝ 3 φ (ball x R_tow))
    (hg : ∇ φ x ≠ 0) (hΔ : 0 ≤ classicalPLaplacian p φ x)
    (hB₁ : ‖∇ φ x‖ ≤ B₁) (hB₂_pt : ‖hessianOperator φ x‖ ≤ B₂)
    (hB₂_sup : supNormFDeriv 2 φ x (R_grad / 2) ≤ B₂)
    (hB₃_sup : supNormFDeriv 3 φ x (gammaParam d p * tugOfWarRadius d p R_tow φ x) ≤ B₃)
    (hr₁_hi : rPos(p, ε, truncUpper p ε) < R_grad / 2)
    (hr₂_hi : rTow(p, ε, truncLower p ε) < tugOfWarRadius d p R_tow φ x) :
    |avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x -
        ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
      ε ^ 2 * (expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
        (B₁ + tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖)) *
          ε ^ (2 / (3 * p - 4))) := by
  set α := alphaParam p; set m := truncLower p ε; set M := truncUpper p ε
  set g := ‖∇ φ x‖; set L := normalizedPLaplacian p φ x
  have hα0 : 0 < α := alphaParam_pos hp; have hα1 : α < 1 := alphaParam_lt_one (by linarith)
  have hm0 : 0 < m := truncLower_pos p hε0
  have hmM : m ≤ M := truncLower_le_truncUpper hp hε0 hε1
  have hne : (Icc m M).Nonempty := nonempty_Icc.mpr hmM
  have hgn : 0 < g := norm_pos_iff.mpr hg
  have hL0 : 0 ≤ L := by
    rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg] at hΔ
    exact nonneg_of_mul_nonneg_right hΔ (Real.rpow_pos_of_pos hgn _)
  have hL_le : L ≤ ((d : ℝ) + (p - 2)) * B₂ :=
    (le_abs_self L).trans ((abs_normalizedPLaplacian_le hp.le hg).trans
      (mul_le_mul_of_nonneg_left hB₂_pt (by linarith [d.cast_nonneg (α := ℝ)])))
  set F₀ : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * g + (1 - α) * c ^ (-α) * L
  have hF₀_nn : ∀ c ∈ Icc m M, 0 ≤ F₀ c := fun c hc ↦ by
    have hc0 : 0 ≤ c := (hm0.trans_le hc.1).le
    exact add_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hc0 _)) hgn.le)
      (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hc0 _)) hL0)
  have hF₀_bdd : BddBelow (F₀ '' Icc m M) := ⟨0, by rintro _ ⟨c, hc, rfl⟩; exact hF₀_nn c hc⟩
  have hE3 := abs_geom_mean_sub_csInf_Icc_le hgn.le hL0 hα0 hα1 hm0 hmM
  rw [truncLower_rpow_one_sub_alphaParam hp hε0, truncUpper_rpow_neg_alphaParam hp hε0] at hE3
  set E₄ : ℝ := (1 / 2 : ℝ) * B₂ * ε ^ (2 * (p - 2) / p) +
    tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g) * ε ^ (2 / (3 * p - 4))
  have hpt : ∀ c ∈ Icc m M, |(posCand(d, p, ε, φ, x, c) - φ x) - ε ^ 2 * F₀ c| ≤ ε ^ 2 * E₄ := by
    intro c hc
    have hc0 : 0 < c := hm0.trans_le hc.1
    have hr1 : rPos(p, ε, c) ∈ Ioo 0 (R_grad / 2) :=
      ⟨mul_pos (sq_pos_of_pos hε0) (Real.rpow_pos_of_pos hc0 _),
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hc0.le hc.2 (by linarith : 0 ≤ 1 - α)) (sq_nonneg ε)).trans_lt hr₁_hi⟩
    have hr2 : rTow(p, ε, c) ∈ Ioo 0 (tugOfWarRadius d p R_tow φ x) :=
      ⟨mul_pos hε0 (Real.rpow_pos_of_pos hc0 _),
        (mul_le_mul_of_nonneg_left
          (rpow_anti_of_nonpos' hm0 hc.1 (by linarith)) hε0.le).trans_lt hr₂_hi⟩
    have hb1 := abs_sup_ball_sub_grad_le hRg x hφg hr1
    have hb2 := abs_tugOfWarMean_sub_le_of_le hd hp.le hRt x hφt hg hr2
    rw [rPos_sq p ε hc0] at hb1
    rw [rTow_sq p ε hc0, rTow_cube p ε hc0] at hb2
    have hpow1 : ε ^ 2 * c ^ (2 * (1 - α)) ≤ ε ^ (2 * (p - 2) / p) := by
      rw [← sq_mul_truncUpper_rpow_two_mul_one_sub_alphaParam hp hε0]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc0.le hc.2 (by linarith : 0 ≤ 2 * (1 - α))) (sq_nonneg ε)
    have hpow2 : ε * c ^ (-(3 / 2 : ℝ) * α) ≤ ε ^ (2 / (3 * p - 4)) := by
      rw [← mul_truncLower_rpow_neg_three_halves_alphaParam hp hε0]
      exact mul_le_mul_of_nonneg_left
        (rpow_anti_of_nonpos' hm0 hc.1 (by linarith)) hε0.le
    have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans hB₂_pt
    have hγRb_lt : gammaParam d p * tugOfWarRadius d p R_tow φ x < R_tow := by
      have hγ := gammaParam_pos d hp.le
      have hm : gammaParam d p * tugOfWarRadius d p R_tow φ x ≤
          gammaParam d p * (R_tow / (2 * gammaParam d p)) :=
        mul_le_mul_of_nonneg_left (by rw [tugOfWarRadius_def]; exact min_le_left _ _) hγ.le
      rw [show gammaParam d p * (R_tow / (2 * gammaParam d p)) = R_tow / 2 by
        field_simp [hγ.ne']] at hm
      exact hm.trans_lt (half_lt_self hRt)
    have hB₃_nn : 0 ≤ B₃ + ‖hessianOperator φ x‖ ^ 2 / g := by
      have h30 := (bddAbove_supNormFDeriv
        (mul_pos (gammaParam_pos d hp.le) (tugOfWarRadius_pos hp.le hRt hg)) hγRb_lt hφt).2.1
      linarith [hB₃_sup, show 0 ≤ ‖hessianOperator φ x‖ ^ 2 / g by positivity]
    have h1' : |sSup (φ '' ball x rPos(p, ε, c)) - φ x - rPos(p, ε, c) * g| ≤
        ε ^ 2 * ((1 / 2 : ℝ) * B₂ * ε ^ (2 * (p - 2) / p)) := by
      calc |sSup (φ '' ball x rPos(p, ε, c)) - φ x - rPos(p, ε, c) * g|
          ≤ (1 / 2 : ℝ) * B₂ * (ε ^ 2 * (ε ^ 2 * c ^ (2 * (1 - α)))) :=
            hb1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB₂_sup (by norm_num)) (by positivity))
        _ ≤ (1 / 2 : ℝ) * B₂ * (ε ^ 2 * ε ^ (2 * (p - 2) / p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow1 (sq_nonneg ε))
              (by positivity)
        _ = ε ^ 2 * ((1 / 2 : ℝ) * B₂ * ε ^ (2 * (p - 2) / p)) := by ring
    have h2' : |tugOfWarMean d p rTow(p, ε, c) φ x - φ x - ε ^ 2 * c ^ (-α) * L| ≤
        ε ^ 2 * (tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g) *
          ε ^ (2 / (3 * p - 4))) := by
      have hK := (tugOfWarErrorConst_pos d hp.le).le
      calc |tugOfWarMean d p rTow(p, ε, c) φ x - φ x - ε ^ 2 * c ^ (-α) * L|
          ≤ tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g) *
              (ε ^ 2 * (ε * c ^ (-(3 / 2 : ℝ) * α))) :=
            hb2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (add_le_add_left hB₃_sup _) hK) (by positivity))
        _ ≤ tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g) *
              (ε ^ 2 * ε ^ (2 / (3 * p - 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (sq_nonneg ε))
              (mul_nonneg hK hB₃_nn)
        _ = ε ^ 2 * (tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g) *
              ε ^ (2 / (3 * p - 4))) := by ring
    rw [show (posCand(d, p, ε, φ, x, c) - φ x) - ε ^ 2 * F₀ c =
        α * (sSup (φ '' ball x rPos(p, ε, c)) - φ x - rPos(p, ε, c) * g) +
        (1 - α) * (tugOfWarMean d p rTow(p, ε, c) φ x - φ x - ε ^ 2 * c ^ (-α) * L) by
      dsimp [F₀]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0.le, abs_of_nonneg (by linarith : 0 ≤ 1 - α)]
    have ha1 := mul_le_mul_of_nonneg_left h1' hα0.le
    have ha2 := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ 1 - α)
    have hnn1 : 0 ≤ ε ^ 2 * ((1 / 2 : ℝ) * B₂ * ε ^ (2 * (p - 2) / p)) := by positivity
    have hnn2 : 0 ≤ ε ^ 2 * (tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g) *
        ε ^ (2 / (3 * p - 4))) := mul_nonneg (sq_nonneg ε) (mul_nonneg
          (mul_nonneg (tugOfWarErrorConst_pos d hp.le).le hB₃_nn) (Real.rpow_nonneg hε0.le _))
    dsimp [E₄]; nlinarith [ha1, ha2, hα0, hα1, hnn1, hnn2]
  have hpos_bdd : BddBelow ((fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc m M) :=
    ⟨φ x - ε ^ 2 * E₄, by
      rintro _ ⟨c, hc, rfl⟩
      have hF0 := hF₀_nn c hc
      have := (abs_le.mp (hpt c hc)).1; nlinarith [sq_nonneg ε]⟩
  have hpos_sub_bdd : BddBelow ((fun c ↦ posCand(d, p, ε, φ, x, c) - φ x) '' Icc m M) :=
    ⟨-ε ^ 2 * E₄, by
      rintro _ ⟨c, hc, rfl⟩
      have hF0 := hF₀_nn c hc
      have := (abs_le.mp (hpt c hc)).1; nlinarith [sq_nonneg ε]⟩
  have hF_mul_bdd : BddBelow ((fun c ↦ ε ^ 2 * F₀ c) '' Icc m M) :=
    ⟨0, by rintro _ ⟨c, hc, rfl⟩; exact mul_nonneg (sq_nonneg ε) (hF₀_nn c hc)⟩
  have hinf_diff := abs_sInf_sub_sInf_le hne hpos_sub_bdd hF_mul_bdd hpt
  rw [sInf_image_sub_const' hne hpos_bdd (φ x),
    sInf_image_const_mul' hne hF₀_bdd (sq_pos_of_pos hε0)] at hinf_diff
  rw [signedPower_classicalPLaplacian_eq_geom hp hg hΔ]
  have htri : |avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x -
      ε ^ 2 * (g ^ α * L ^ (1 - α))| ≤
      |(avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x) - ε ^ 2 * sInf (F₀ '' Icc m M)| +
      ε ^ 2 * |g ^ α * L ^ (1 - α) - sInf (F₀ '' Icc m M)| := by
    have h1 := abs_sub_le (avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x)
      (ε ^ 2 * sInf (F₀ '' Icc m M)) (ε ^ 2 * (g ^ α * L ^ (1 - α)))
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ε), abs_sub_comm (sInf _)] at h1
    exact h1
  refine htri.trans ?_
  have h_ep1 : 0 ≤ ε ^ (2 * (p - 2) / p) := Real.rpow_nonneg hε0.le _
  have h_ep2 : 0 ≤ ε ^ (2 / (3 * p - 4)) := Real.rpow_nonneg hε0.le _
  have hB₂_nn : 0 ≤ B₂ := (norm_nonneg _).trans hB₂_pt
  have hE3_bound : |g ^ α * L ^ (1 - α) - sInf (F₀ '' Icc m M)| ≤
      B₁ * ε ^ (2 / (3 * p - 4)) + ((d : ℝ) + (p - 2)) * B₂ * ε ^ (2 * (p - 2) / p) := by
    have ha : α * g * ε ^ (2 / (3 * p - 4)) ≤ B₁ * ε ^ (2 / (3 * p - 4)) :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hgn.le hα1.le).trans hB₁) h_ep2
    have hb : (1 - α) * L * ε ^ (2 * (p - 2) / p) ≤
        ((d : ℝ) + (p - 2)) * B₂ * ε ^ (2 * (p - 2) / p) :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hL0 (by linarith)).trans hL_le) h_ep1
    exact hE3.trans (add_le_add ha hb)
  have h_inner : E₄ + (B₁ * ε ^ (2 / (3 * p - 4)) +
      ((d : ℝ) + (p - 2)) * B₂ * ε ^ (2 * (p - 2) / p)) ≤
      expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
        (B₁ + tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g)) *
          ε ^ (2 / (3 * p - 4)) := by
    rw [expansionErrConst₁_def]; dsimp [E₄]
    have hcoeff : ((1 / 2 : ℝ) + ((d : ℝ) + (p - 2))) * B₂ * ε ^ (2 * (p - 2) / p) ≤
        ((d : ℝ) + p) * B₂ * ε ^ (2 * (p - 2) / p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB₂_nn) h_ep1
    linarith
  calc |(avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x) - ε ^ 2 * sInf (F₀ '' Icc m M)| +
        ε ^ 2 * |g ^ α * L ^ (1 - α) - sInf (F₀ '' Icc m M)|
      ≤ ε ^ 2 * E₄ + ε ^ 2 * (B₁ * ε ^ (2 / (3 * p - 4)) +
          ((d : ℝ) + (p - 2)) * B₂ * ε ^ (2 * (p - 2) / p)) := by
        rw [avgOpPos_def]
        exact add_le_add hinf_diff (mul_le_mul_of_nonneg_left hE3_bound (sq_nonneg ε))
    _ = ε ^ 2 * (E₄ + (B₁ * ε ^ (2 / (3 * p - 4)) +
          ((d : ℝ) + (p - 2)) * B₂ * ε ^ (2 * (p - 2) / p))) := by ring
    _ ≤ ε ^ 2 * (expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
          (B₁ + tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ x‖ ^ 2 / g)) *
            ε ^ (2 / (3 * p - 4))) := mul_le_mul_of_nonneg_left h_inner (sq_nonneg ε)

private lemma exists_abs_avgOpPos_sub_le_of_cap {d : ℕ} (hd : 0 < d) {p ε₀ ε_cap : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < ε_cap) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) (hΔ : 0 ≤ classicalPLaplacian p φ x) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) (min ε₀ ε_cap), ∀ ε ∈ Ioo 0 ε_bar,
      |avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x -
          ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
        ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
          expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
            ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4))) := by
  have hgn : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hg
  have hcont3 : ContinuousAt (fun y ↦ ‖iteratedFDeriv ℝ 3 φ y‖) x :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hφ isOpen_ball le_rfl).norm).continuousAt
      (ball_mem_nhds x hε₀.1)
  obtain ⟨r₃, hr₃, hr₃p⟩ := Metric.eventually_nhds_iff.mp
    (hcont3.eventually (Metric.ball_mem_nhds _ hgn))
  set R_tow : ℝ := min (ε₀ / 2) r₃
  have hRt : 0 < R_tow := lt_min (half_pos hε₀.1) hr₃
  have hRt_lt : R_tow < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀.1)
  set r_min : ℝ := tugOfWarRadius d p R_tow φ x
  have hr_min : 0 < r_min := tugOfWarRadius_pos hp.le hRt hg
  have hT := isTruncationPair_truncLower_truncUpper hp
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hT.tendsto_step_m.eventually (Iio_mem_nhds hr_min)))
  set ε_bar : ℝ := min (min (ε₀ / 2) δ) (ε_cap / 2)
  have hεb0 : 0 < ε_bar := lt_min (lt_min (half_pos hε₀.1) hδ) (half_pos hcap)
  have hεb_lt_ε₀ : ε_bar < ε₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀.1)
  have hεb_lt_cap : ε_bar < ε_cap := (min_le_right _ _).trans_lt (half_lt_self hcap)
  have hεb1 : ε_bar < 1 := hεb_lt_ε₀.trans hε₀.2
  have h2εb : 2 * ε_bar ≤ ε₀ := by
    linarith [(min_le_left _ _ : ε_bar ≤ min (ε₀ / 2) δ), min_le_left (ε₀ / 2) δ]
  refine ⟨ε_bar, ⟨hεb0, lt_min hεb_lt_ε₀ hεb_lt_cap⟩, fun ε hε ↦ ?_⟩
  have hb1 := bddAbove_supNormFDeriv hεb0 hεb_lt_ε₀ (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hb2 := bddAbove_supNormFDeriv hεb0 hεb_lt_ε₀ (hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  have hb3 := bddAbove_supNormFDeriv hεb0 hεb_lt_ε₀ hφ
  have hB₁ : ‖∇ φ x‖ ≤ supNormFDeriv 1 φ x ε_bar := by
    rw [norm_gradient_eq_norm_iteratedFDeriv_one]; exact hb1.2.2 x (mem_ball_self hεb0)
  have hB₂_pt : ‖hessianOperator φ x‖ ≤ supNormFDeriv 2 φ x ε_bar :=
    (norm_hessianOperator_le_norm_iteratedFDeriv_two φ x).trans (hb2.2.2 x (mem_ball_self hεb0))
  have hB₃_sup : supNormFDeriv 3 φ x (gammaParam d p * r_min) ≤
      supNormFDeriv 3 φ x ε_bar + supNormFDeriv 1 φ x ε_bar := by
    have hγ := gammaParam_pos d hp.le
    rw [supNormFDeriv_def]
    refine csSup_le ((nonempty_ball.mpr (mul_pos hγ hr_min)).image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_
    have hy_r₃ : dist y x < r₃ := by
      have hm : gammaParam d p * r_min ≤ gammaParam d p * (R_tow / (2 * gammaParam d p)) :=
        mul_le_mul_of_nonneg_left
          (by rw [show r_min = tugOfWarRadius d p R_tow φ x from rfl, tugOfWarRadius_def]
              exact min_le_left _ _) hγ.le
      rw [show gammaParam d p * (R_tow / (2 * gammaParam d p)) = R_tow / 2 by
        field_simp [hγ.ne']] at hm
      exact (mem_ball.mp hy).trans_le (hm.trans ((half_lt_self hRt).le.trans (min_le_right _ _)))
    have h3y := (abs_le.mp (Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hr₃p hy_r₃)).le).2
    linarith [hb3.2.2 x (mem_ball_self hεb0), hB₁]
  have hr₁_hi : rPos(p, ε, truncUpper p ε) < (2 * ε_bar) / 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, truncUpper_step_eq hp hε.1]
    have hexp : 1 ≤ 2 * (p - 1) / p := by rw [le_div_iff₀ (by linarith)]; linarith
    exact ((Real.rpow_le_rpow_of_exponent_ge hε.1 (hε.2.trans hεb1).le hexp).trans_eq
      (Real.rpow_one ε)).trans_lt hε.2
  have hr₂_hi : rTow(p, ε, truncLower p ε) < r_min :=
    hδp (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
      exact hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hε.1
  have hcore := abs_avgOpPos_sub_le_core hd hp (by positivity : 0 < 2 * ε_bar) hRt hε.1
    (hε.2.trans hεb1).le (hφ.mono (ball_subset_ball h2εb)) (hφ.mono (ball_subset_ball hRt_lt.le))
    hg hΔ hB₁ hB₂_pt (by rw [mul_div_cancel_left₀ _ two_ne_zero]) hB₃_sup hr₁_hi hr₂_hi
  refine hcore.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg ε))
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.1.le _)
  rw [expansionErrConst₂_def]
  have hnn : 0 ≤ supNormFDeriv 3 φ x ε_bar + ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖ := by
    linarith [hb3.2.1, show 0 ≤ ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖ by positivity]
  have hdiff : (1 + tugOfWarErrorConst d p) *
        (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
          ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) -
      (supNormFDeriv 1 φ x ε_bar + tugOfWarErrorConst d p *
        (supNormFDeriv 3 φ x ε_bar + supNormFDeriv 1 φ x ε_bar +
          ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖)) =
      supNormFDeriv 3 φ x ε_bar + ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖ := by ring
  linarith [hnn, hdiff]

private lemma exists_abs_avgOpNeg_sub_le_of_cap {d : ℕ} (hd : 0 < d) {p ε₀ ε_cap : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) (hcap : 0 < ε_cap) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) (hΔ : classicalPLaplacian p φ x ≤ 0) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) (min ε₀ ε_cap), ∀ ε ∈ Ioo 0 ε_bar,
      |avgOpNeg d p (truncLower p) (truncUpper p) ε φ x - φ x -
          ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
        ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
          expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
            ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4))) := by
  obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpPos_sub_le_of_cap hd hp hε₀ hcap (φ := -φ) hφ.neg
    (by simpa [TauCeti.gradient_neg] using hg) (by rw [classicalPLaplacian_neg]; linarith)
  refine ⟨ε_bar, hεb, fun ε hε ↦ ?_⟩
  have h := hbd ε hε
  rw [avgOpPos_neg, classicalPLaplacian_neg, signedPower_neg (by linarith),
    supNormFDeriv_neg, supNormFDeriv_neg, supNormFDeriv_neg,
    show hessianOperator (-φ) x = -hessianOperator φ x by
      rw [← fderiv_gradient, ← fderiv_gradient,
        show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg],
    TauCeti.gradient_neg, norm_neg, norm_neg] at h
  simp only [Pi.neg_apply] at h
  rwa [show -avgOpNeg d p (truncLower p) (truncUpper p) ε φ x - -φ x -
      ε ^ 2 * -signedPower p (classicalPLaplacian p φ x) =
      -(avgOpNeg d p (truncLower p) (truncUpper p) ε φ x - φ x -
      ε ^ 2 * signedPower p (classicalPLaplacian p φ x)) by ring, abs_neg] at h

/-- **Proposition 3.6 (`\label{pro:asexp-greater2-quantitative}`, `main.tex` L1042–1059)** —
positive / zero $p$-Laplacian case ($\Delta_p \varphi(x) \ge 0$, $\nabla \varphi(x) \ne 0$). -/
theorem exists_abs_avgOpPos_sub_le {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) (hΔ : 0 ≤ classicalPLaplacian p φ x) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε_bar,
      |avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x -
          ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
        ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
          expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
            ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4))) := by
  obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpPos_sub_le_of_cap hd hp hε₀ hε₀.1 hφ hg hΔ
  exact ⟨ε_bar, ⟨hεb.1, hεb.2.trans_le (min_le_left _ _)⟩, hbd⟩

/-- **Proposition 3.6 (`\label{pro:asexp-greater2-quantitative}`, Remark L635)** —
negative / zero $p$-Laplacian case ($\Delta_p \varphi(x) \le 0$, $\nabla \varphi(x) \ne 0$). -/
theorem exists_abs_avgOpNeg_sub_le {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) (hΔ : classicalPLaplacian p φ x ≤ 0) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε_bar,
      |avgOpNeg d p (truncLower p) (truncUpper p) ε φ x - φ x -
          ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
        ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
          expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
            ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4))) := by
  obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpNeg_sub_le_of_cap hd hp hε₀ hε₀.1 hφ hg hΔ
  exact ⟨ε_bar, ⟨hεb.1, hεb.2.trans_le (min_le_left _ _)⟩, hbd⟩

/-- **Proposition 3.6** (`\label{pro:asexp-greater2-quantitative}`, `main.tex` L1042–1059):
quantitative $C^3$ asymptotic expansion for $\mathcal{A}_\varepsilon[\varphi](x)$ (including
$\Delta_p\varphi(x) = 0$). -/
theorem exists_abs_avgOpSmooth_sub_le {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε_bar,
      |avgOpSmooth d p (truncLower p) (truncUpper p) ε φ x - φ x -
          ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
        ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
          expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
            ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4))) := by
  rcases le_or_gt 0 (classicalPLaplacian p φ x) with hΔ | hΔ
  · obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpPos_sub_le hd hp hε₀ hφ hg hΔ
    exact ⟨ε_bar, hεb, fun ε hε ↦ by
      simp only [avgOpSmooth_def, hΔ, ↓reduceIte]; exact hbd ε hε⟩
  · obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpNeg_sub_le hd hp hε₀ hφ hg hΔ.le
    exact ⟨ε_bar, hεb, fun ε hε ↦ by
      simp only [avgOpSmooth_def, not_le.mpr hΔ, ↓reduceIte]; exact hbd ε hε⟩

/-- **Theorem 2.1** (`\label{thm:main-p-greater2}`, `main.tex` L610–633): combined well-definedness,
$C^2$ asymptotic expansion, and quantitative $C^3$ expansion for $\mathcal{A}_\varepsilon[\varphi]$.
-/
theorem main_asymptotic_expansion_p_gt_two {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) :
    ∃ ε_bar ∈ Ioo (0 : ℝ) ε₀,
      (∀ ε ∈ Ioo 0 ε_bar,
        let m := truncLower p; let M := truncUpper p
        let I := Icc (m ε) (M ε)
        let F₁ := fun c ↦ posCand(d, p, ε, φ, x, c)
        let F₂ := fun c ↦ negCand(d, p, ε, φ, x, c)
        I.Nonempty ∧ m ε ≤ M ε ∧ rPos(p, ε, M ε) < ε₀ ∧
          gammaParam d p * rTow(p, ε, m ε) < ε₀ ∧
          (F₁ '' I).Nonempty ∧ BddBelow (F₁ '' I) ∧ BddAbove (F₁ '' I) ∧
          (F₂ '' I).Nonempty ∧ BddBelow (F₂ '' I) ∧ BddAbove (F₂ '' I)) ∧
      (classicalPLaplacian p φ x ≠ 0 →
        (fun ε ↦ avgOpSmooth d p (truncLower p) (truncUpper p) ε φ x - φ x -
          ε ^ 2 * signedPower p (classicalPLaplacian p φ x)) =o[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
      (ContDiffOn ℝ 3 φ (ball x ε₀) → ∀ ε ∈ Ioo 0 ε_bar,
        |avgOpSmooth d p (truncLower p) (truncUpper p) ε φ x - φ x -
            ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
          ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
            expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
              ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4)))) := by
  have hT := isTruncationPair_truncLower_truncUpper hp
  obtain ⟨hmeas, hbdd⟩ := exists_bdd_on_half_ball hε₀.1 hφ.continuousOn
  have hε₀2 : ε₀ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hε₀.1, (half_lt_self hε₀.1).trans hε₀.2⟩
  obtain ⟨ε₁, hε₁, hwd₁⟩ := exists_eps_wellDefined_avgOp hd hp hε₀2 x hT hmeas hbdd
  have hwd_of : ∀ ε ∈ Ioo 0 ε₁,
      let m := truncLower p; let M := truncUpper p; let I := Icc (m ε) (M ε)
      let F₁ := fun c ↦ posCand(d, p, ε, φ, x, c); let F₂ := fun c ↦ negCand(d, p, ε, φ, x, c)
      I.Nonempty ∧ m ε ≤ M ε ∧ rPos(p, ε, M ε) < ε₀ ∧
        gammaParam d p * rTow(p, ε, m ε) < ε₀ ∧
        (F₁ '' I).Nonempty ∧ BddBelow (F₁ '' I) ∧ BddAbove (F₁ '' I) ∧
        (F₂ '' I).Nonempty ∧ BddBelow (F₂ '' I) ∧ BddAbove (F₂ '' I) := fun ε hε ↦ by
    obtain ⟨h1, h2, h3, h4, _, h5, h6, h7, h8, h9, h10⟩ := hwd₁ ε hε
    exact ⟨h1, h2, h3.trans (half_lt_self hε₀.1), h4.trans (half_lt_self hε₀.1),
      h5, h6, h7, h8, h9, h10⟩
  have hb := fun hΔ ↦ avgOpSmooth_sub_isLittleO hd hp hε₀ hT hφ hg hΔ
  by_cases hφ3 : ContDiffOn ℝ 3 φ (ball x ε₀)
  · rcases le_or_gt 0 (classicalPLaplacian p φ x) with hΔ | hΔ
    · obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpPos_sub_le_of_cap hd hp hε₀ hε₁.1 hφ3 hg hΔ
      refine ⟨ε_bar, ⟨hεb.1, hεb.2.trans_le (min_le_left _ _)⟩,
        fun ε hε ↦ hwd_of ε ⟨hε.1, hε.2.trans (hεb.2.trans_le (min_le_right _ _))⟩, hb,
        fun _ ε hε ↦ by simp only [avgOpSmooth_def, hΔ, ↓reduceIte]; exact hbd ε hε⟩
    · obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpNeg_sub_le_of_cap hd hp hε₀ hε₁.1 hφ3 hg hΔ.le
      refine ⟨ε_bar, ⟨hεb.1, hεb.2.trans_le (min_le_left _ _)⟩,
        fun ε hε ↦ hwd_of ε ⟨hε.1, hε.2.trans (hεb.2.trans_le (min_le_right _ _))⟩, hb,
        fun _ ε hε ↦ by
          simp only [avgOpSmooth_def, not_le.mpr hΔ, ↓reduceIte]; exact hbd ε hε⟩
  · exact ⟨ε₁, ⟨hε₁.1, hε₁.2.trans (half_lt_self hε₀.1)⟩, hwd_of, hb, fun h ↦ absurd h hφ3⟩

/-- **Remark (`main.tex` L635–637)**: choosing $\mathcal{A}_\varepsilon^-[\varphi](x)$ when
$\Delta_p\varphi(x) = 0$ yields the exact same $C^2$ asymptotic expansion and quantitative $C^3$
error estimate. -/
theorem avgOpSmooth_neg_at_zero_asymptotic_expansion {d : ℕ} (hd : 0 < d) {p ε₀ : ℝ} (hp : 2 < p)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 3 φ (ball x ε₀)) (hg : ∇ φ x ≠ 0) :
    let A_alt := fun ε ↦ if 0 < classicalPLaplacian p φ x
      then avgOpPos d p (truncLower p) (truncUpper p) ε φ x
      else avgOpNeg d p (truncLower p) (truncUpper p) ε φ x
    (classicalPLaplacian p φ x ≠ 0 →
      (fun ε ↦ A_alt ε - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x))
        =o[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
    ∃ ε_bar ∈ Ioo (0 : ℝ) ε₀, ∀ ε ∈ Ioo 0 ε_bar,
      |A_alt ε - φ x - ε ^ 2 * signedPower p (classicalPLaplacian p φ x)| ≤
        ε ^ 2 * (expansionErrConst₁ d p * supNormFDeriv 2 φ x ε_bar * ε ^ (2 * (p - 2) / p) +
          expansionErrConst₂ d p * (supNormFDeriv 1 φ x ε_bar + supNormFDeriv 3 φ x ε_bar +
            ‖hessianOperator φ x‖ ^ 2 / ‖∇ φ x‖) * ε ^ (2 / (3 * p - 4))) := by
  intro A_alt
  refine ⟨fun hΔ ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hΔ with hlt | hgt
    · refine (avgOpNeg_sub_isLittleO hd hp hε₀ (isTruncationPair_truncLower_truncUpper hp)
        (hφ.of_le (by norm_num)) hg hlt).congr_left fun ε ↦ ?_
      simp only [A_alt, not_lt.mpr hlt.le, ↓reduceIte]
    · refine (avgOpPos_sub_isLittleO hd hp hε₀ (isTruncationPair_truncLower_truncUpper hp)
        (hφ.of_le (by norm_num)) hg hgt).congr_left fun ε ↦ ?_
      simp only [A_alt, hgt, ↓reduceIte]
  · rcases lt_or_ge 0 (classicalPLaplacian p φ x) with hgt | hle
    · obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpPos_sub_le hd hp hε₀ hφ hg hgt.le
      exact ⟨ε_bar, hεb, fun ε hε ↦ by
        simp only [A_alt, hgt, ↓reduceIte]; exact hbd ε hε⟩
    · obtain ⟨ε_bar, hεb, hbd⟩ := exists_abs_avgOpNeg_sub_le hd hp hε₀ hφ hg hle
      exact ⟨ε_bar, hεb, fun ε hε ↦ by
        simp only [A_alt, not_lt.mpr hle, ↓reduceIte]; exact hbd ε hε⟩

/-- **Uniform-on-set quantitative $C^3$ expansion for $\mathcal{A}_\varepsilon^+$**: the threshold
`expansionEpsBar d p r_buf ρ B₂` and error bound depend only on `d, p, r_buf, ρ, B₁, B₂, B₃` and
not on the point `y ∈ S`. -/
theorem abs_avgOpPos_sub_le_uniform {d : ℕ} (hd : 0 < d) {p r_buf ρ B₁ B₂ B₃ : ℝ} (hp : 2 < p)
    (hr : 0 < r_buf) (hρ : 0 < ρ) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂) (hB₃_nn : 0 ≤ B₃)
    {U S : Set (Euc d)} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ U)
    (hbuf : ∀ y ∈ S, ball y r_buf ⊆ U) (hgrad_lo : ∀ y ∈ S, ρ ≤ ‖∇ φ y‖)
    (hD₁ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 1 φ z‖ ≤ B₁)
    (hD₂ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ B₂)
    (hD₃ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ B₃)
    {y : Euc d} (hy : y ∈ S) (hΔ : 0 ≤ classicalPLaplacian p φ y)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (expansionEpsBar d p r_buf ρ B₂)) :
    |avgOpPos d p (truncLower p) (truncUpper p) ε φ y - φ y -
        ε ^ 2 * signedPower p (classicalPLaplacian p φ y)| ≤
      ε ^ 2 * (expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
        expansionErrConst₂ d p * (B₁ + B₃ + B₂ ^ 2 / ρ) * ε ^ (2 / (3 * p - 4))) := by
  have hγ := gammaParam_pos d hp.le
  have hφy : ContDiffOn ℝ 3 φ (ball y r_buf) := hφ.mono (hbuf y hy)
  have hgy_ge : ρ ≤ ‖∇ φ y‖ := hgrad_lo y hy
  have hgy : ∇ φ y ≠ 0 := norm_pos_iff.mp (hρ.trans_le hgy_ge)
  have hy_mem : y ∈ ⋃ w ∈ S, ball w r_buf := mem_biUnion hy (mem_ball_self hr)
  have hB₁_y : ‖∇ φ y‖ ≤ B₁ := by
    rw [norm_gradient_eq_norm_iteratedFDeriv_one]; exact hD₁ y hy_mem
  have hB₂_y : ‖hessianOperator φ y‖ ≤ B₂ :=
    (norm_hessianOperator_le_norm_iteratedFDeriv_two φ y).trans (hD₂ y hy_mem)
  have hB₂_sup : supNormFDeriv 2 φ y (r_buf / 2) ≤ B₂ := by
    rw [supNormFDeriv_def]
    exact csSup_le ((nonempty_ball.mpr (half_pos hr)).image _) fun _ ⟨z, hz, h⟩ ↦
      h ▸ hD₂ z (mem_biUnion hy (ball_subset_ball (half_lt_self hr).le hz))
  have hγRb_lt : gammaParam d p * tugOfWarRadius d p r_buf φ y < r_buf := by
    have hm : gammaParam d p * tugOfWarRadius d p r_buf φ y ≤
        gammaParam d p * (r_buf / (2 * gammaParam d p)) :=
      mul_le_mul_of_nonneg_left (by rw [tugOfWarRadius_def]; exact min_le_left _ _) hγ.le
    rw [show gammaParam d p * (r_buf / (2 * gammaParam d p)) = r_buf / 2 by
      field_simp [hγ.ne']] at hm
    exact hm.trans_lt (half_lt_self hr)
  have hB₃_sup : supNormFDeriv 3 φ y (gammaParam d p * tugOfWarRadius d p r_buf φ y) ≤ B₃ := by
    rw [supNormFDeriv_def]
    exact csSup_le ((nonempty_ball.mpr (mul_pos hγ (tugOfWarRadius_pos hp.le hr hgy))).image _)
      fun _ ⟨z, hz, h⟩ ↦ h ▸ hD₃ z (mem_biUnion hy (ball_subset_ball hγRb_lt.le hz))
  have hε1 : ε < 1 := hε.2.trans (expansionEpsBar_lt_one d p r_buf ρ B₂)
  have hr₁_hi : rPos(p, ε, truncUpper p ε) < r_buf / 2 := by
    rw [truncUpper_step_eq hp hε.1]
    have hexp : 1 ≤ 2 * (p - 1) / p := by rw [le_div_iff₀ (by linarith)]; linarith
    exact ((Real.rpow_le_rpow_of_exponent_ge hε.1 hε1.le hexp).trans_eq (Real.rpow_one ε)).trans_lt
      (hε.2.trans_le (expansionEpsBar_le_half_R d p r_buf ρ B₂))
  have hr₂_hi : rTow(p, ε, truncLower p ε) < tugOfWarRadius d p r_buf φ y := by
    rw [truncLower_step_eq hp hε.1]
    set r_unif := min (r_buf / (2 * gammaParam d p)) (ρ / (2 * gammaParam d p * (B₂ + 1)))
    have hr_unif_pos : 0 < r_unif := lt_min (by positivity) (by positivity)
    have hlt_unif : ε ^ ((2 * p - 2) / (3 * p - 4)) < r_unif := by
      have hε_lt : ε < r_unif ^ ((3 * p - 4) / (2 * p - 2)) :=
        hε.2.trans_le (by rw [expansionEpsBar_def]; exact min_le_right _ _)
      have hpow := Real.rpow_lt_rpow hε.1.le hε_lt (div_pos (by linarith) (by linarith) :
        0 < (2 * p - 2) / (3 * p - 4))
      have h2p : (2 * p - 2 : ℝ) ≠ 0 := by linarith
      have h3p : (3 * p - 4 : ℝ) ≠ 0 := by linarith
      rwa [← Real.rpow_mul hr_unif_pos.le,
        show ((3 * p - 4) / (2 * p - 2)) * ((2 * p - 2) / (3 * p - 4)) = 1 by
          rw [div_mul_div_cancel₀ h2p, div_self h3p], Real.rpow_one] at hpow
    refine hlt_unif.trans_le ?_
    rw [tugOfWarRadius_def]
    refine le_min (min_le_left _ _) ((min_le_right _ _).trans ?_)
    exact div_le_div₀ (hρ.le.trans hgy_ge) hgy_ge (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add hB₂_y le_rfl) (by positivity))
  have hcore := abs_avgOpPos_sub_le_core hd hp hr hr hε.1 hε1.le hφy hφy hgy hΔ
    hB₁_y hB₂_y hB₂_sup hB₃_sup hr₁_hi hr₂_hi
  refine hcore.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sq_nonneg ε))
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.1.le _)
  have hquot : ‖hessianOperator φ y‖ ^ 2 / ‖∇ φ y‖ ≤ B₂ ^ 2 / ρ :=
    div_le_div₀ (sq_nonneg B₂) (pow_le_pow_left₀ (norm_nonneg _) hB₂_y 2) hρ hgy_ge
  have hK := (tugOfWarErrorConst_pos d hp.le).le
  rw [expansionErrConst₂_def]
  have hdiff : (1 + tugOfWarErrorConst d p) * (B₁ + B₃ + B₂ ^ 2 / ρ) -
      (B₁ + tugOfWarErrorConst d p * (B₃ + ‖hessianOperator φ y‖ ^ 2 / ‖∇ φ y‖)) =
      B₃ + B₂ ^ 2 / ρ + tugOfWarErrorConst d p * B₁ +
        tugOfWarErrorConst d p * (B₂ ^ 2 / ρ - ‖hessianOperator φ y‖ ^ 2 / ‖∇ φ y‖) := by ring
  have h0 : 0 ≤ B₃ + B₂ ^ 2 / ρ := by positivity
  have h1 := mul_nonneg hK hB₁_nn
  have h2 := mul_nonneg hK (sub_nonneg.mpr hquot)
  linarith [hdiff, h0, h1, h2]

/-- **Uniform-on-set quantitative $C^3$ expansion for $\mathcal{A}_\varepsilon^-$**. -/
theorem abs_avgOpNeg_sub_le_uniform {d : ℕ} (hd : 0 < d) {p r_buf ρ B₁ B₂ B₃ : ℝ} (hp : 2 < p)
    (hr : 0 < r_buf) (hρ : 0 < ρ) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂) (hB₃_nn : 0 ≤ B₃)
    {U S : Set (Euc d)} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ U)
    (hbuf : ∀ y ∈ S, ball y r_buf ⊆ U) (hgrad_lo : ∀ y ∈ S, ρ ≤ ‖∇ φ y‖)
    (hD₁ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 1 φ z‖ ≤ B₁)
    (hD₂ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ B₂)
    (hD₃ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ B₃)
    {y : Euc d} (hy : y ∈ S) (hΔ : classicalPLaplacian p φ y ≤ 0)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (expansionEpsBar d p r_buf ρ B₂)) :
    |avgOpNeg d p (truncLower p) (truncUpper p) ε φ y - φ y -
        ε ^ 2 * signedPower p (classicalPLaplacian p φ y)| ≤
      ε ^ 2 * (expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
        expansionErrConst₂ d p * (B₁ + B₃ + B₂ ^ 2 / ρ) * ε ^ (2 / (3 * p - 4))) := by
  have h := abs_avgOpPos_sub_le_uniform hd hp hr hρ hB₁_nn hB₂_nn hB₃_nn (φ := -φ) hφ.neg hbuf
    (fun w hw ↦ by simpa [TauCeti.gradient_neg] using hgrad_lo w hw)
    (fun z hz ↦ by simpa [iteratedFDeriv_neg_apply] using hD₁ z hz)
    (fun z hz ↦ by simpa [iteratedFDeriv_neg_apply] using hD₂ z hz)
    (fun z hz ↦ by simpa [iteratedFDeriv_neg_apply] using hD₃ z hz)
    hy (by rw [classicalPLaplacian_neg]; linarith) hε
  rw [avgOpPos_neg, classicalPLaplacian_neg, signedPower_neg (by linarith)] at h
  simp only [Pi.neg_apply] at h
  rwa [show -avgOpNeg d p (truncLower p) (truncUpper p) ε φ y - -φ y -
      ε ^ 2 * -signedPower p (classicalPLaplacian p φ y) =
      -(avgOpNeg d p (truncLower p) (truncUpper p) ε φ y - φ y -
      ε ^ 2 * signedPower p (classicalPLaplacian p φ y)) by ring, abs_neg] at h

/-- **Uniform-on-set quantitative $C^3$ expansion for $\mathcal{A}_\varepsilon$**. -/
theorem abs_avgOpSmooth_sub_le_uniform {d : ℕ} (hd : 0 < d) {p r_buf ρ B₁ B₂ B₃ : ℝ} (hp : 2 < p)
    (hr : 0 < r_buf) (hρ : 0 < ρ) (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂) (hB₃_nn : 0 ≤ B₃)
    {U S : Set (Euc d)} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ U)
    (hbuf : ∀ y ∈ S, ball y r_buf ⊆ U) (hgrad_lo : ∀ y ∈ S, ρ ≤ ‖∇ φ y‖)
    (hD₁ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 1 φ z‖ ≤ B₁)
    (hD₂ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ B₂)
    (hD₃ : ∀ z ∈ ⋃ y ∈ S, ball y r_buf, ‖iteratedFDeriv ℝ 3 φ z‖ ≤ B₃)
    {y : Euc d} (hy : y ∈ S) {ε : ℝ} (hε : ε ∈ Ioo 0 (expansionEpsBar d p r_buf ρ B₂)) :
    |avgOpSmooth d p (truncLower p) (truncUpper p) ε φ y - φ y -
        ε ^ 2 * signedPower p (classicalPLaplacian p φ y)| ≤
      ε ^ 2 * (expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
        expansionErrConst₂ d p * (B₁ + B₃ + B₂ ^ 2 / ρ) * ε ^ (2 / (3 * p - 4))) := by
  rcases le_or_gt 0 (classicalPLaplacian p φ y) with hΔ | hΔ
  · simp only [avgOpSmooth_def, hΔ, ↓reduceIte]
    exact abs_avgOpPos_sub_le_uniform hd hp hr hρ hB₁_nn hB₂_nn hB₃_nn hφ hbuf hgrad_lo hD₁ hD₂
      hD₃ hy hΔ hε
  · simp only [avgOpSmooth_def, not_le.mpr hΔ, ↓reduceIte]
    exact abs_avgOpNeg_sub_le_uniform hd hp hr hρ hB₁_nn hB₂_nn hB₃_nn hφ hbuf hgrad_lo hD₁ hD₂
      hD₃ hy hΔ.le hε

/-- **Uniform-on-closed-ball quantitative $C^3$ expansion** near a non-critical point
$\nabla \varphi(x_0) \ne 0$: yields $\delta > 0$, $\overline{\varepsilon} > 0$, and $C \ge 0$
independent of $y \in \overline{B}_\delta(x_0)$ controlling $\mathcal{A}_\varepsilon^+$,
$\mathcal{A}_\varepsilon^-$, and $\mathcal{A}_\varepsilon$ simultaneously. -/
theorem exists_uniform_expansion_closedBall {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x₀ : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x₀ R))
    (hg : ∇ φ x₀ ≠ 0) :
    ∃ δ > 0, ∃ ε_bar > 0, ∃ C ≥ 0, closedBall x₀ δ ⊆ ball x₀ R ∧
      ∀ y ∈ closedBall x₀ δ, ∀ ε ∈ Ioo 0 ε_bar,
        (0 ≤ classicalPLaplacian p φ y →
          |avgOpPos d p (truncLower p) (truncUpper p) ε φ y - φ y -
              ε ^ 2 * signedPower p (classicalPLaplacian p φ y)| ≤
            ε ^ 2 * C * (ε ^ (2 * (p - 2) / p) + ε ^ (2 / (3 * p - 4)))) ∧
        (classicalPLaplacian p φ y ≤ 0 →
          |avgOpNeg d p (truncLower p) (truncUpper p) ε φ y - φ y -
              ε ^ 2 * signedPower p (classicalPLaplacian p φ y)| ≤
            ε ^ 2 * C * (ε ^ (2 * (p - 2) / p) + ε ^ (2 / (3 * p - 4)))) ∧
        |avgOpSmooth d p (truncLower p) (truncUpper p) ε φ y - φ y -
            ε ^ 2 * signedPower p (classicalPLaplacian p φ y)| ≤
          ε ^ 2 * C * (ε ^ (2 * (p - 2) / p) + ε ^ (2 / (3 * p - 4))) := by
  have hgn : 0 < ‖∇ φ x₀‖ := norm_pos_iff.mpr hg
  have hcont_g : ContinuousAt (fun y ↦ ‖∇ φ y‖) x₀ := by
    have h1 := ((ContinuousOn.continuousOn_iteratedFDeriv
      (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)) isOpen_ball le_rfl).norm).continuousAt
      (ball_mem_nhds x₀ hR)
    simpa [norm_gradient_eq_norm_iteratedFDeriv_one] using h1
  obtain ⟨r_g, hr_g, hrgp⟩ := Metric.eventually_nhds_iff.mp
    (hcont_g.eventually (Ioi_mem_nhds (half_lt_self hgn)))
  set δ : ℝ := min (R / 4) (r_g / 2)
  have hδ : 0 < δ := lt_min (by positivity) (half_pos hr_g)
  have hδ_lt_R4 : δ ≤ R / 4 := min_le_left _ _
  have hbuf : ∀ y ∈ closedBall x₀ δ, ball y (R / 4) ⊆ ball x₀ (R / 2) := fun y hy z hz ↦ by
    rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hy
    linarith [dist_triangle z y x₀]
  have hbufU : ∀ y ∈ closedBall x₀ δ, ball y (R / 4) ⊆ ball x₀ R := fun y hy ↦
    (hbuf y hy).trans (ball_subset_ball (half_lt_self hR).le)
  have hgrad_lo : ∀ y ∈ closedBall x₀ δ, ‖∇ φ x₀‖ / 2 ≤ ‖∇ φ y‖ := fun y hy ↦
    (hrgp ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_g)))).le
  have hb1 := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR)
    (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hb2 := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR)
    (hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  have hb3 := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR) hφ
  set B₁ := supNormFDeriv 1 φ x₀ (R / 2)
  set B₂ := supNormFDeriv 2 φ x₀ (R / 2)
  set B₃ := supNormFDeriv 3 φ x₀ (R / 2)
  set ρ := ‖∇ φ x₀‖ / 2
  set C := max (expansionErrConst₁ d p * B₂) (expansionErrConst₂ d p * (B₁ + B₃ + B₂ ^ 2 / ρ))
  have hC : 0 ≤ C := le_max_of_le_left (mul_nonneg (expansionErrConst₁_pos d hp).le hb2.2.1)
  have hD₁ : ∀ z ∈ ⋃ y ∈ closedBall x₀ δ, ball y (R / 4), ‖iteratedFDeriv ℝ 1 φ z‖ ≤ B₁ := by
    rintro z hz; obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz; exact hb1.2.2 z (hbuf y hy hzy)
  have hD₂ : ∀ z ∈ ⋃ y ∈ closedBall x₀ δ, ball y (R / 4), ‖iteratedFDeriv ℝ 2 φ z‖ ≤ B₂ := by
    rintro z hz; obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz; exact hb2.2.2 z (hbuf y hy hzy)
  have hD₃ : ∀ z ∈ ⋃ y ∈ closedBall x₀ δ, ball y (R / 4), ‖iteratedFDeriv ℝ 3 φ z‖ ≤ B₃ := by
    rintro z hz; obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz; exact hb3.2.2 z (hbuf y hy hzy)
  have hcomb : ∀ {ε : ℝ}, 0 < ε →
      ε ^ 2 * (expansionErrConst₁ d p * B₂ * ε ^ (2 * (p - 2) / p) +
        expansionErrConst₂ d p * (B₁ + B₃ + B₂ ^ 2 / ρ) * ε ^ (2 / (3 * p - 4))) ≤
      ε ^ 2 * C * (ε ^ (2 * (p - 2) / p) + ε ^ (2 / (3 * p - 4))) := fun {ε} hε ↦ by
    have he1 := Real.rpow_nonneg hε.le (2 * (p - 2) / p)
    have he2 := Real.rpow_nonneg hε.le (2 / (3 * p - 4))
    have hc1 : expansionErrConst₁ d p * B₂ ≤ C := le_max_left _ _
    have hc2 : expansionErrConst₂ d p * (B₁ + B₃ + B₂ ^ 2 / ρ) ≤ C := le_max_right _ _
    nlinarith [sq_nonneg ε, mul_le_mul_of_nonneg_right hc1 he1, mul_le_mul_of_nonneg_right hc2 he2]
  refine ⟨δ, hδ, expansionEpsBar d p (R / 4) ρ B₂,
    expansionEpsBar_pos d hp (by positivity) (half_pos hgn) hb2.2.1, C, hC,
    closedBall_subset_ball (by linarith), fun y hy ε hε ↦ ⟨fun hΔ ↦ ?_, fun hΔ ↦ ?_, ?_⟩⟩
  · exact (abs_avgOpPos_sub_le_uniform hd hp (by positivity) (half_pos hgn) hb1.2.1 hb2.2.1
      hb3.2.1 hφ hbufU hgrad_lo hD₁ hD₂ hD₃ hy hΔ hε).trans (hcomb hε.1)
  · exact (abs_avgOpNeg_sub_le_uniform hd hp (by positivity) (half_pos hgn) hb1.2.1 hb2.2.1
      hb3.2.1 hφ hbufU hgrad_lo hD₁ hD₂ hD₃ hy hΔ hε).trans (hcomb hε.1)
  · exact (abs_avgOpSmooth_sub_le_uniform hd hp (by positivity) (half_pos hgn) hb1.2.1 hb2.2.1
      hb3.2.1 hφ hbufU hgrad_lo hD₁ hD₂ hD₃ hy hε).trans (hcomb hε.1)

/-! ### Section 4: Characterization of Smooth Sub- and Supersolutions (`prop:subsupersmooth`,
`thm:subsupersmooth-bis`, `main.tex` L643–659, L1101–1155) -/

private lemma tugOfWarMean_sub_le_of_grad_eq_zero {d : ℕ} {p R r : ℝ} (hp : 2 ≤ p) (hR : 0 < R)
    (hr : 0 < r) (hγr : gammaParam d p * r < R / 2) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball x R)) (hg : ∇ φ x = 0) :
    tugOfWarMean d p r φ x - φ x ≤
      ((1 / 2 : ℝ) * supNormFDeriv 2 φ x (R / 2) * gammaParam d p ^ 2) * r ^ 2 := by
  set γ := gammaParam d p; set M₂ := supNormFDeriv 2 φ x (R / 2)
  have hb := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR) hφ
  have hγ := gammaParam_pos d hp
  set K : ℝ := (1 / 2 : ℝ) * M₂ * γ ^ 2 * r ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity [hb.2.1]
  have hball : ∀ y ∈ gball(d, p, x, r), |φ y - φ x| ≤ K := fun y hy ↦ by
    have ht := taylor_ball_bound 1 (half_pos hR) (half_lt_self hR) hφ
      (z := y - x) (mem_ball_zero_iff.mpr ((mem_ball_iff_norm.mp hy).trans hγr))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, one_mul, add_sub_cancel, ← toDual_gradient, toDual_apply_apply,
      hg, inner_zero_left, add_zero] at ht
    rw [show ((1 + 1 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 by norm_num, show (1 + 1 : ℕ) = 2 from rfl] at ht
    refine ht.trans ?_
    have hnorm := pow_le_pow_left₀ (norm_nonneg (y - x)) (mem_ball_iff_norm.mp hy).le 2
    rw [mul_pow] at hnorm
    dsimp [K, M₂, γ]; nlinarith [hb.2.1, hnorm]
  have hsub : gball(d, p, x, r) ⊆ ball x R := ball_subset_ball (hγr.le.trans (half_lt_self hR).le)
  have hmeas : AEStronglyMeasurable φ (volume.restrict (gball(d, p, x, r))) :=
    (hφ.continuousOn.mono hsub).aestronglyMeasurable measurableSet_ball
  have hbdd_φ : ∃ B, ∀ y ∈ gball(d, p, x, r), |φ y| ≤ B :=
    ⟨|φ x| + K, fun y hy ↦ by
      have := hball y hy; linarith [abs_sub_abs_le_abs_sub (φ y) (φ x)]⟩
  have hmono := tugOfWarMean_mono hp hr hmeas aestronglyMeasurable_const hbdd_φ
    ⟨|φ x + K|, fun _ _ ↦ le_rfl⟩ fun y hy ↦ by linarith [(abs_le.mp (hball y hy)).2]
  have hconst : tugOfWarMean d p r (fun _ ↦ φ x + K) x = φ x + K := by
    have hne := nonempty_ball (x := x).mpr (mul_pos hγ hr)
    rw [tugOfWarMean_def, hne.image_const, csSup_singleton, csInf_singleton,
      setAverage_const (volume_ball_ne_zero x (mul_pos hγ hr)) measure_ball_lt_top.ne]; ring
  change tugOfWarMean d p r φ x - φ x ≤ K
  linarith

private lemma avgOpPos_sub_eventually_le_of_le_zero {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball x R)) (hΔ : classicalPLaplacian p φ x ≤ 0) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, avgOpPos d p m M ε φ x - φ x ≤ ε ^ 2 * η := by
  intro η hη; set α := alphaParam p
  have hα0 : 0 < α := alphaParam_pos hp; have hα1 : α < 1 := alphaParam_lt_one (by linarith)
  have hbdd_ev := bddBelow_posCand_eventually hd hp hR hT hφ.continuousOn
  by_cases hg : ∇ φ x = 0
  · set K : ℝ := (1 / 2 : ℝ) * supNormFDeriv 2 φ x (R / 2) * gammaParam d p ^ 2 + 1
    have hb := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR) hφ
    have hK : 0 < K := by dsimp [K]; positivity [hb.2.1]
    set δ : ℝ := (η / (2 * K ^ (1 - α))) ^ (1 / α)
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    have hgm_le : δ ^ α * K ^ (1 - α) = η / 2 := by
      dsimp [δ]; rw [← Real.rpow_mul (by positivity : 0 ≤ η / (2 * K ^ (1 - α))),
        one_div_mul_cancel hα0.ne', Real.rpow_one]
      have hKpow : K ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
      field_simp [hKpow]
    obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((sup_ball_sub_isLittleO_grad hR x hφ).bound hδ))
    have hs2 : Tendsto (fun ε ↦ gammaParam d p * rTow(p, ε, m ε)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hT.tendsto_step_m.const_mul (gammaParam d p)
    have htrunc_err : Tendsto (fun ε ↦ α * δ * (m ε) ^ (1 - α) + (1 - α) * K * (M ε) ^ (-α))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hT.tendsto_m_rpow_one_sub_alpha hp).const_mul (α * δ)).add
        ((hT.tendsto_M_rpow_neg_alpha hp).const_mul ((1 - α) * K))
    filter_upwards [self_mem_nhdsWithin, hT.eventually_le, hbdd_ev,
      hT.tendsto_step_M.eventually (Iio_mem_nhds hr₁),
      hs2.eventually (Iio_mem_nhds (half_pos hR)),
      htrunc_err.eventually (Iio_mem_nhds (half_pos hη))] with ε hε hmM hbdd hM_r₁ hm_R herr
    have hε0 : (0 : ℝ) < ε := hε; have hm0 : 0 < m ε := hT.m_pos hε0
    set F : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * δ + (1 - α) * c ^ (-α) * K
    have hpt : ∀ c ∈ Icc (m ε) (M ε), posCand(d, p, ε, φ, x, c) - φ x ≤ ε ^ 2 * F c := fun c hc ↦ by
      have hc0 : 0 < c := hm0.trans_le hc.1
      have hrc1_pos : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε0) (Real.rpow_pos_of_pos hc0 _)
      have hrc1_lt : rPos(p, ε, c) < r₁ := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc0.le hc.2 (by linarith : 0 ≤ 1 - α)) (sq_nonneg ε)).trans_lt hM_r₁
      have hrc2_pos : 0 < rTow(p, ε, c) := mul_pos hε0 (Real.rpow_pos_of_pos hc0 _)
      have hγr2 : gammaParam d p * rTow(p, ε, c) < R / 2 := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rpow_anti_of_nonpos' hm0 hc.1 (by linarith)) hε0.le)
        (gammaParam_nonneg d p)).trans_lt hm_R
      have hb1 := hr₁p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc1_pos]) hrc1_pos
      rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hrc1_pos.le, hg, norm_zero, mul_zero,
        sub_zero] at hb1
      have hb2 := tugOfWarMean_sub_le_of_grad_eq_zero hp.le hR hrc2_pos hγr2 hφ hg
      rw [rTow_sq p ε hc0] at hb2
      have hb2' : tugOfWarMean d p rTow(p, ε, c) φ x - φ x ≤ K * (ε ^ 2 * c ^ (-α)) := by
        dsimp [K]; nlinarith [sq_nonneg ε, Real.rpow_nonneg hc0.le (-α)]
      dsimp [F]; nlinarith [(abs_le.mp hb1).2, hb2', hα0, hα1]
    have hhi : avgOpPos d p m M ε φ x - φ x ≤ ε ^ 2 * sInf (F '' Icc (m ε) (M ε)) := by
      rw [avgOpPos_def, ← div_le_iff₀' (sq_pos_of_pos hε0)]
      refine le_csInf ((nonempty_Icc.mpr hmM).image _) fun _ ⟨c, hc, h⟩ ↦
        h ▸ (div_le_iff₀' (sq_pos_of_pos hε0)).mpr ?_
      linarith [csInf_le hbdd ⟨c, hc, rfl⟩, hpt c hc]
    have hA2 := (abs_le.mp (abs_geom_mean_sub_csInf_Icc_le hδ.le hK.le hα0 hα1 hm0 hmM)).1
    dsimp [F] at hhi; nlinarith [sq_nonneg ε, hhi, hA2, hgm_le, herr]
  · set K : ℝ := ‖∇ φ x‖ + 1
    have hK : 0 < K := by positivity
    have hL : normalizedPLaplacian p φ x ≤ 0 := by
      rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg] at hΔ
      exact nonpos_of_mul_nonpos_right hΔ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _)
    set δ : ℝ := (η / (2 * K ^ α)) ^ (1 / (1 - α))
    have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    have hgm_le : K ^ α * δ ^ (1 - α) = η / 2 := by
      dsimp [δ]; rw [← Real.rpow_mul (by positivity : 0 ≤ η / (2 * K ^ α)),
        one_div_mul_cancel (by linarith : 1 - α ≠ 0), Real.rpow_one]
      have hKpow : K ^ α ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
      field_simp [hKpow]
    obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((sup_ball_sub_isLittleO_grad hR x hφ).bound one_pos))
    obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((tugOfWarMean_sub_isLittleO hd hp.le hR x hφ hg).bound hδ))
    have htrunc_err : Tendsto (fun ε ↦ α * K * (m ε) ^ (1 - α) + (1 - α) * δ * (M ε) ^ (-α))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hT.tendsto_m_rpow_one_sub_alpha hp).const_mul (α * K)).add
        ((hT.tendsto_M_rpow_neg_alpha hp).const_mul ((1 - α) * δ))
    filter_upwards [self_mem_nhdsWithin, hT.eventually_le, hbdd_ev,
      hT.tendsto_step_M.eventually (Iio_mem_nhds hr₁),
      hT.tendsto_step_m.eventually (Iio_mem_nhds hr₂),
      htrunc_err.eventually (Iio_mem_nhds (half_pos hη))] with ε hε hmM hbdd hM_r₁ hm_r₂ herr
    have hε0 : (0 : ℝ) < ε := hε; have hm0 : 0 < m ε := hT.m_pos hε0
    set F : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * K + (1 - α) * c ^ (-α) * δ
    have hpt : ∀ c ∈ Icc (m ε) (M ε), posCand(d, p, ε, φ, x, c) - φ x ≤ ε ^ 2 * F c := fun c hc ↦ by
      have hc0 : 0 < c := hm0.trans_le hc.1
      have hrc1_pos : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε0) (Real.rpow_pos_of_pos hc0 _)
      have hrc1_lt : rPos(p, ε, c) < r₁ := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hc0.le hc.2 (by linarith : 0 ≤ 1 - α)) (sq_nonneg ε)).trans_lt hM_r₁
      have hrc2_pos : 0 < rTow(p, ε, c) := mul_pos hε0 (Real.rpow_pos_of_pos hc0 _)
      have hrc2_lt : rTow(p, ε, c) < r₂ := (mul_le_mul_of_nonneg_left
        (rpow_anti_of_nonpos' hm0 hc.1 (by linarith)) hε0.le).trans_lt hm_r₂
      have hb1 := hr₁p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc1_pos]) hrc1_pos
      have hb2 := hr₂p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc2_pos]) hrc2_pos
      rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hrc1_pos.le] at hb1
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), rTow_sq p ε hc0] at hb2
      have hL_term : ε ^ 2 * c ^ (-α) * normalizedPLaplacian p φ x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hL
      dsimp [F, K]; nlinarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2, hα0, hα1, hL_term]
    have hhi : avgOpPos d p m M ε φ x - φ x ≤ ε ^ 2 * sInf (F '' Icc (m ε) (M ε)) := by
      rw [avgOpPos_def, ← div_le_iff₀' (sq_pos_of_pos hε0)]
      refine le_csInf ((nonempty_Icc.mpr hmM).image _) fun _ ⟨c, hc, h⟩ ↦
        h ▸ (div_le_iff₀' (sq_pos_of_pos hε0)).mpr ?_
      linarith [csInf_le hbdd ⟨c, hc, rfl⟩, hpt c hc]
    have hA2 := (abs_le.mp (abs_geom_mean_sub_csInf_Icc_le hK.le hδ.le hα0 hα1 hm0 hmM)).1
    dsimp [F] at hhi; nlinarith [sq_nonneg ε, hhi, hA2, hgm_le, herr]

/-- **Proposition 3.7 / Theorem 2.2** (`\label{prop:subsupersmooth}`,
`\label{thm:subsupersmooth-bis}`, `main.tex` L643–659, L1101–1155) — supersolution
equivalence for $f(x) \ge 0$ with $\mathcal{A}_\varepsilon^+$. -/
theorem classicalPLaplacian_le_iff_avgOpPos {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x : Euc d} {φ f : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x R))
    (hf : 0 ≤ f x) (_hf0 : f x = 0 → ∇ φ x ≠ 0 ∧ classicalPLaplacian p φ x ≠ 0) :
    classicalPLaplacian p φ x ≤ f x ↔
      ∃ r : ℝ → ℝ, r =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] 0, avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x ≤
          ε ^ 2 * signedPower p (f x) + r ε := by
  have hT := isTruncationPair_truncLower_truncUpper hp
  rcases lt_or_ge 0 (classicalPLaplacian p φ x) with hΔ | hΔ
  · have hg := grad_ne_zero_of_classicalPLaplacian_ne_zero hp hΔ.ne'
    have ho := avgOpPos_sub_isLittleO_of_contDiffAt hd hp hT
      ((hφ.of_le (by norm_num)).contDiffAt (ball_mem_nhds x hR)) hg hΔ
    have hsm := (strictMono_signedPower (by linarith : 1 < p)).le_iff_le
      (a := classicalPLaplacian p φ x) (b := f x)
    rw [← hsm, ← sub_nonneg, nonneg_iff_exists_isLittleO_pow 2
      (g := fun ε ↦ ε ^ 2 * signedPower p (f x) -
        (avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x)) (by
      refine ho.neg_left.congr_left fun ε ↦ ?_; ring)]
    exact exists_congr fun r ↦ and_congr_right fun _ ↦
      eventually_congr (.of_forall fun _ ↦ by constructor <;> intro h <;> linarith)
  · rw [exists_le_isLittleO_iff_forall_pos_eventually]
    refine ⟨fun _ δ hδ ↦ ?_, fun _ ↦ hΔ.trans hf⟩
    have hJf : 0 ≤ signedPower p (f x) := by
      rw [signedPower_of_nonneg p hf]; exact Real.rpow_nonneg hf _
    filter_upwards [avgOpPos_sub_eventually_le_of_le_zero hd hp hR hT
      (hφ.of_le (by norm_num)) hΔ δ hδ] with ε hε
    nlinarith [sq_nonneg ε, hJf]

/-- **Proposition 3.7 / Theorem 2.2** (`\label{prop:subsupersmooth}`,
`\label{thm:subsupersmooth-bis}`) — subsolution equivalence for $f(x) \ge 0$ with
$\mathcal{A}_\varepsilon^+$. -/
theorem le_classicalPLaplacian_iff_avgOpPos {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x : Euc d} {φ f : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x R))
    (hf : 0 ≤ f x) (hf0 : f x = 0 → ∇ φ x ≠ 0 ∧ classicalPLaplacian p φ x ≠ 0) :
    f x ≤ classicalPLaplacian p φ x ↔
      ∃ r : ℝ → ℝ, r =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] 0, ε ^ 2 * signedPower p (f x) + r ε ≤
          avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x := by
  have hT := isTruncationPair_truncLower_truncUpper hp
  rcases lt_or_ge 0 (classicalPLaplacian p φ x) with hΔ | hΔ
  · have hg := grad_ne_zero_of_classicalPLaplacian_ne_zero hp hΔ.ne'
    have ho := avgOpPos_sub_isLittleO_of_contDiffAt hd hp hT
      ((hφ.of_le (by norm_num)).contDiffAt (ball_mem_nhds x hR)) hg hΔ
    have hsm := (strictMono_signedPower (by linarith : 1 < p)).le_iff_le
      (a := f x) (b := classicalPLaplacian p φ x)
    rw [← hsm, ← sub_nonneg, nonneg_iff_exists_isLittleO_pow 2
      (g := fun ε ↦ avgOpPos d p (truncLower p) (truncUpper p) ε φ x - φ x -
        ε ^ 2 * signedPower p (f x)) (by
      refine ho.congr_left fun ε ↦ ?_; ring)]
    exact ⟨fun ⟨e, he, hge⟩ ↦ ⟨-e, he.neg_left,
        hge.mono fun _ h ↦ by simp only [Pi.neg_apply]; linarith⟩,
      fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left,
        hle.mono fun _ h ↦ by simp only [Pi.neg_apply]; linarith⟩⟩
  · rw [exists_isLittleO_le_iff_forall_pos_eventually]
    refine ⟨fun hle ↦ ?_, fun hsub ↦ ?_⟩
    · exfalso
      have hf_eq : f x = 0 := le_antisymm (hle.trans hΔ) hf
      have hΔ_eq : classicalPLaplacian p φ x = 0 := le_antisymm hΔ (hf_eq ▸ hle)
      exact (hf0 hf_eq).2 hΔ_eq
    · exfalso
      rcases hΔ.lt_or_eq with hΔlt | hΔeq
      · have hg := grad_ne_zero_of_classicalPLaplacian_ne_zero hp hΔlt.ne
        set g := ‖∇ φ x‖; set L := normalizedPLaplacian p φ x; set α := alphaParam p
        have hgn : 0 < g := norm_pos_iff.mpr hg
        have hLn : L < 0 := by
          rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg] at hΔlt
          exact neg_of_mul_neg_right hΔlt (Real.rpow_nonneg hgn.le _)
        have hα0 : 0 < α := alphaParam_pos hp; have hα1 : α < 1 := alphaParam_lt_one (by linarith)
        have hbdd_ev := bddBelow_posCand_eventually hd hp hR hT hφ.continuousOn
        obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          ((sup_ball_sub_isLittleO_grad hR x (hφ.of_le (by norm_num))).bound hgn))
        obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          ((tugOfWarMean_sub_isLittleO hd hp.le hR x (hφ.of_le (by norm_num)) hg).bound
            (by linarith : 0 < -L / 2)))
        have hterm1 : Tendsto (fun ε ↦ α * (2 * g) * (truncLower p ε) ^ (1 - α))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using (hT.tendsto_m_rpow_one_sub_alpha hp).const_mul (α * (2 * g))
        have hm_pow_inv : Tendsto (fun ε ↦ (truncLower p ε) ^ (-α)) (𝓝[>] 0) atTop := by
          have hm_pow0 : Tendsto (fun ε ↦ (truncLower p ε) ^ α) (𝓝[>] 0) (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, eventually_nhdsWithin_of_forall fun _ hε ↦
              Real.rpow_pos_of_pos (truncLower_pos p hε) _⟩
            have hc : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 :=
              continuousAt_id.rpow_const (Or.inr hα0.le)
            rw [ContinuousAt, Real.zero_rpow hα0.ne'] at hc
            exact hc.comp hT.tendsto_m
          exact (Tendsto.inv_tendsto_nhdsGT_zero hm_pow0).congr'
            (eventually_nhdsWithin_of_forall fun ε hε ↦ by
              dsimp only [Pi.inv_apply]
              exact (Real.rpow_neg (truncLower_pos p hε).le α).symm)
        have hcoeff_pos : 0 < (1 - α) * (-L / 2) := by nlinarith
        have hbig : ∀ᶠ ε in 𝓝[>] 0, 2 / ((1 - α) * (-L / 2)) < (truncLower p ε) ^ (-α) :=
          hm_pow_inv.eventually (eventually_gt_atTop _)
        have hsmall : ∀ᶠ ε in 𝓝[>] 0, α * (2 * g) * (truncLower p ε) ^ (1 - α) < 1 :=
          hterm1.eventually (Iio_mem_nhds one_pos)
        obtain ⟨ε, hε0, hmM, hbdd, hM_r₁, hm_r₂, hsm, hbg, hlo⟩ :=
          (eventually_mem_nhdsWithin.and (hT.eventually_le.and (hbdd_ev.and
            ((hT.tendsto_step_M.eventually (Iio_mem_nhds hr₁)).and
              ((hT.tendsto_step_m.eventually (Iio_mem_nhds hr₂)).and
                (hsmall.and (hbig.and (hsub (1 / 2) (by norm_num))))))))).exists
        have hm0 : 0 < truncLower p ε := truncLower_pos p hε0
        have hrc1_pos : 0 < rPos(p, ε, truncLower p ε) :=
          mul_pos (sq_pos_of_pos hε0) (Real.rpow_pos_of_pos hm0 _)
        have hrc1_lt : rPos(p, ε, truncLower p ε) < r₁ := (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hm0.le hmM (by linarith : 0 ≤ 1 - α)) (sq_nonneg ε)).trans_lt hM_r₁
        have hrc2_pos : 0 < rTow(p, ε, truncLower p ε) :=
          mul_pos hε0 (Real.rpow_pos_of_pos hm0 _)
        have hb1 := hr₁p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc1_pos]) hrc1_pos
        have hb2 := hr₂p (by rwa [Real.dist_eq, sub_zero, abs_of_pos hrc2_pos]) hrc2_pos
        rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg hrc1_pos.le] at hb1
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), rTow_sq p ε hm0] at hb2
        have hinf_le : avgOpPos d p (truncLower p) (truncUpper p) ε φ x ≤
            posCand(d, p, ε, φ, x, truncLower p ε) := by
          rw [avgOpPos_def]; exact csInf_le hbdd ⟨truncLower p ε, ⟨le_rfl, hmM⟩, rfl⟩
        have hcand_le : posCand(d, p, ε, φ, x, truncLower p ε) - φ x ≤
            ε ^ 2 * (α * (2 * g) * (truncLower p ε) ^ (1 - α) +
              (1 - α) * (L / 2) * (truncLower p ε) ^ (-α)) := by
          nlinarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2, hα0, hα1]
        have hterm2_lt : (1 - α) * (L / 2) * (truncLower p ε) ^ (-α) < -2 := by
          have := (div_lt_iff₀ hcoeff_pos).mp hbg; linarith
        have hJf : 0 ≤ signedPower p (f x) := by
          rw [signedPower_of_nonneg p hf]; exact Real.rpow_nonneg hf _
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
        nlinarith
      · have hf_pos : 0 < f x := lt_of_le_of_ne hf fun h ↦ (hf0 h.symm).2 hΔeq
        have hJf : 0 < signedPower p (f x) := by
          rw [signedPower_of_nonneg p hf]; exact Real.rpow_pos_of_pos hf_pos _
        set η : ℝ := signedPower p (f x) / 3
        have hη : 0 < η := by positivity
        obtain ⟨ε, hε0, hlo, hhi⟩ := (eventually_mem_nhdsWithin.and
          ((hsub η hη).and (avgOpPos_sub_eventually_le_of_le_zero hd hp hR hT
            (hφ.of_le (by norm_num)) hΔeq.le η hη))).exists
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
        dsimp [η] at hlo hhi; nlinarith

/-- **Proposition 3.7 / Theorem 2.2** (`main.tex` L658) — supersolution equivalence for $f(x) \le 0$
with $\mathcal{A}_\varepsilon^-$. -/
theorem classicalPLaplacian_le_iff_avgOpNeg {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x : Euc d} {φ f : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x R))
    (hf : f x ≤ 0) (hf0 : f x = 0 → ∇ φ x ≠ 0 ∧ classicalPLaplacian p φ x ≠ 0) :
    classicalPLaplacian p φ x ≤ f x ↔
      ∃ r : ℝ → ℝ, r =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] 0, avgOpNeg d p (truncLower p) (truncUpper p) ε φ x - φ x ≤
          ε ^ 2 * signedPower p (f x) + r ε := by
  have h := le_classicalPLaplacian_iff_avgOpPos hd hp hR (φ := -φ) hφ.neg (f := -f)
    (by simp; linarith) (fun h0 ↦ by
      have hfx : f x = 0 := by simp at h0; linarith
      obtain ⟨h1, h2⟩ := hf0 hfx
      exact ⟨by simpa [TauCeti.gradient_neg] using h1,
        by simpa [classicalPLaplacian_neg] using h2⟩)
  rw [classicalPLaplacian_neg] at h
  simp only [Pi.neg_apply, neg_le_neg_iff, avgOpPos_neg, signedPower_neg (by linarith : 1 < p)] at h
  refine h.trans ⟨fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left, hle.mono fun _ hε ↦ by
      simp only [Pi.neg_apply]; linarith⟩,
    fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left, hle.mono fun _ hε ↦ by
      simp only [Pi.neg_apply]; linarith⟩⟩

/-- **Proposition 3.7 / Theorem 2.2** (`main.tex` L658) — subsolution equivalence for $f(x) \le 0$
with $\mathcal{A}_\varepsilon^-$. -/
theorem le_classicalPLaplacian_iff_avgOpNeg {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x : Euc d} {φ f : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x R))
    (hf : f x ≤ 0) (hf0 : f x = 0 → ∇ φ x ≠ 0 ∧ classicalPLaplacian p φ x ≠ 0) :
    f x ≤ classicalPLaplacian p φ x ↔
      ∃ r : ℝ → ℝ, r =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
        ∀ᶠ ε in 𝓝[>] 0, ε ^ 2 * signedPower p (f x) + r ε ≤
          avgOpNeg d p (truncLower p) (truncUpper p) ε φ x - φ x := by
  have h := classicalPLaplacian_le_iff_avgOpPos hd hp hR (φ := -φ) hφ.neg (f := -f)
    (by simp; linarith) (fun h0 ↦ by
      have hfx : f x = 0 := by simp at h0; linarith
      obtain ⟨h1, h2⟩ := hf0 hfx
      exact ⟨by simpa [TauCeti.gradient_neg] using h1,
        by simpa [classicalPLaplacian_neg] using h2⟩)
  rw [classicalPLaplacian_neg] at h
  simp only [Pi.neg_apply, neg_le_neg_iff, avgOpPos_neg, signedPower_neg (by linarith : 1 < p)] at h
  refine h.trans ⟨fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left, hle.mono fun _ hε ↦ by
      simp only [Pi.neg_apply]; linarith⟩,
    fun ⟨r, hr, hle⟩ ↦ ⟨-r, hr.neg_left, hle.mono fun _ hε ↦ by
      simp only [Pi.neg_apply]; linarith⟩⟩

/-! ### Section 5: Asymptotic Mean Value Characterization of Viscosity Solutions
(`teo-f>0-sect`, `teo-f>0-intro-bis`, `main.tex` L677–690, L1160–1182) -/

/-- Subsolution characterization for $\overline{\mathcal{A}}_\varepsilon[\cdot; f]$
(`teo-f>0-sect`). -/
theorem isPLaplaceSubsolOn_iff_isAMVPSubsolOn_avgOpUpper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      IsAMVPSubsolOn p (avgOpUpper d p (truncLower p) (truncUpper p)) Ω f u := by
  rw [isPLaplaceSubsolOn_iff_ball_smooth_ne_zero hd hp, isAMVPSubsolOn_iff_forall_pos_eventually]
  refine forall₂_congr fun x₀ _ ↦ forall₂_congr fun R hR ↦ forall_congr' fun φ ↦
    imp_congr_right fun hφ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hf0 ↦ ?_
  rw [← exists_isLittleO_le_iff_forall_pos_eventually]
  have hφ3 : ContDiffOn ℝ 3 φ (ball x₀ R) := hφ.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)
  by_cases hfx : 0 ≤ f x₀
  · simp only [avgOpUpper_def, hfx, ↓reduceIte]
    exact le_classicalPLaplacian_iff_avgOpPos hd hp hR hφ3 hfx hf0
  · simp only [avgOpUpper_def, hfx, ↓reduceIte]
    exact le_classicalPLaplacian_iff_avgOpNeg hd hp hR hφ3 (not_le.mp hfx).le hf0

/-- Supersolution characterization for $\overline{\mathcal{A}}_\varepsilon[\cdot; f]$
(`teo-f>0-sect`). -/
theorem isPLaplaceSupersolOn_iff_isAMVPSupersolOn_avgOpUpper {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      IsAMVPSupersolOn p (avgOpUpper d p (truncLower p) (truncUpper p)) Ω f u := by
  rw [isPLaplaceSupersolOn_iff_ball_smooth_ne_zero hd hp,
    isAMVPSupersolOn_iff_forall_pos_eventually]
  refine forall₂_congr fun x₀ _ ↦ forall₂_congr fun R hR ↦ forall_congr' fun φ ↦
    imp_congr_right fun hφ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hf0 ↦ ?_
  rw [← exists_le_isLittleO_iff_forall_pos_eventually]
  have hφ3 : ContDiffOn ℝ 3 φ (ball x₀ R) := hφ.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)
  by_cases hfx : 0 ≤ f x₀
  · simp only [avgOpUpper_def, hfx, ↓reduceIte]
    exact classicalPLaplacian_le_iff_avgOpPos hd hp hR hφ3 hfx hf0
  · simp only [avgOpUpper_def, hfx, ↓reduceIte]
    exact classicalPLaplacian_le_iff_avgOpNeg hd hp hR hφ3 (not_le.mp hfx).le hf0

/-- **Corollary 2.3 / Corollary 3.8** (`\label{teo-f>0-intro-bis}`, `\label{teo-f>0-sect}`):
viscosity solution equivalence for $\overline{\mathcal{A}}_\varepsilon[\cdot; f]$. -/
theorem isPLaplaceSolOn_iff_isAMVPSolOn_avgOpUpper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSolOn p Ω f u ↔
      IsAMVPSolOn p (avgOpUpper d p (truncLower p) (truncUpper p)) Ω f u := by
  rw [isPLaplaceSolOn_iff, isAMVPSolOn_iff,
    isPLaplaceSubsolOn_iff_isAMVPSubsolOn_avgOpUpper hd hp,
    isPLaplaceSupersolOn_iff_isAMVPSupersolOn_avgOpUpper hd hp]

/-- Subsolution characterization for $\underline{\mathcal{A}}_\varepsilon[\cdot; f]$
(`teo-f>0-sect`). -/
theorem isPLaplaceSubsolOn_iff_isAMVPSubsolOn_avgOpLower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSubsolOn p Ω f u ↔
      IsAMVPSubsolOn p (avgOpLower d p (truncLower p) (truncUpper p)) Ω f u := by
  rw [isPLaplaceSubsolOn_iff_ball_smooth_ne_zero hd hp, isAMVPSubsolOn_iff_forall_pos_eventually]
  refine forall₂_congr fun x₀ _ ↦ forall₂_congr fun R hR ↦ forall_congr' fun φ ↦
    imp_congr_right fun hφ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hf0 ↦ ?_
  rw [← exists_isLittleO_le_iff_forall_pos_eventually]
  have hφ3 : ContDiffOn ℝ 3 φ (ball x₀ R) := hφ.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)
  by_cases hfx : 0 < f x₀
  · simp only [avgOpLower_def, hfx, ↓reduceIte]
    exact le_classicalPLaplacian_iff_avgOpPos hd hp hR hφ3 hfx.le hf0
  · simp only [avgOpLower_def, hfx, ↓reduceIte]
    exact le_classicalPLaplacian_iff_avgOpNeg hd hp hR hφ3 (not_lt.mp hfx) hf0

/-- Supersolution characterization for $\underline{\mathcal{A}}_\varepsilon[\cdot; f]$
(`teo-f>0-sect`). -/
theorem isPLaplaceSupersolOn_iff_isAMVPSupersolOn_avgOpLower {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSupersolOn p Ω f u ↔
      IsAMVPSupersolOn p (avgOpLower d p (truncLower p) (truncUpper p)) Ω f u := by
  rw [isPLaplaceSupersolOn_iff_ball_smooth_ne_zero hd hp,
    isAMVPSupersolOn_iff_forall_pos_eventually]
  refine forall₂_congr fun x₀ _ ↦ forall₂_congr fun R hR ↦ forall_congr' fun φ ↦
    imp_congr_right fun hφ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hf0 ↦ ?_
  rw [← exists_le_isLittleO_iff_forall_pos_eventually]
  have hφ3 : ContDiffOn ℝ 3 φ (ball x₀ R) := hφ.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)
  by_cases hfx : 0 < f x₀
  · simp only [avgOpLower_def, hfx, ↓reduceIte]
    exact classicalPLaplacian_le_iff_avgOpPos hd hp hR hφ3 hfx.le hf0
  · simp only [avgOpLower_def, hfx, ↓reduceIte]
    exact classicalPLaplacian_le_iff_avgOpNeg hd hp hR hφ3 (not_lt.mp hfx) hf0

/-- **Corollary 2.3 / Corollary 3.8** (`\label{teo-f>0-intro-bis}`, `\label{teo-f>0-sect}`):
viscosity solution equivalence for $\underline{\mathcal{A}}_\varepsilon[\cdot; f]$. -/
theorem isPLaplaceSolOn_iff_isAMVPSolOn_avgOpLower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} {f u : Euc d → ℝ} :
    IsPLaplaceSolOn p Ω f u ↔
      IsAMVPSolOn p (avgOpLower d p (truncLower p) (truncUpper p)) Ω f u := by
  rw [isPLaplaceSolOn_iff, isAMVPSolOn_iff,
    isPLaplaceSubsolOn_iff_isAMVPSubsolOn_avgOpLower hd hp,
    isPLaplaceSupersolOn_iff_isAMVPSupersolOn_avgOpLower hd hp]

end Papers.arxiv_2412_19410
