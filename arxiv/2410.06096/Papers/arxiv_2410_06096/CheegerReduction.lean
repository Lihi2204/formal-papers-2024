module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko,
   "Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius",
   arXiv:2410.06096, https://arxiv.org/abs/2410.06096, DOI: https://doi.org/10.1112/blms.70292.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06096.Defs
public import Papers.arxiv_2410_06096.ExponentOptimality
public import PaperLib.Geometry.Convex.InnerParallel.PlanarCheeger
public import PaperLib.Geometry.Convex.InnerParallel.ReverseIsoperimetric
public import PaperLib.Geometry.Convex.InnerParallel.PlanarComparison

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lens Cheeger Quotient, Reverse Cheeger Rigidity, and Stability Reduction to Inradius

Classical planar Cheeger inequality and disk rigidity, the planar lens Cheeger profile
$\mathcal{H}_\lambda(x)$ and lens Cheeger quotient $\mathrm{Ch}(K)$, the Kawohl–Lachand-Robert
inner-parallel characterization, the reverse Cheeger inequality with lens rigidity, inner-parallel
area and homothety deficit estimates, chord-parabola small-perimeter asymptotics, the universal
ratio bound $t_L |\partial L| / |L| < 2$, and the quantitative reduction from Cheeger stability to
inradius stability for `arXiv:2410.06096`, verified under standard Lean axioms.

## Source correspondence

- `Stability_Lambda_convex_final.tex`:
  - Section 1.1 (lines 295–329): classical Cheeger inequality, $\mathcal{H}(x)$, $\mathrm{Ch}(K)$,
    and Part 1 of `\label{Thm:C}`.
  - Section 3 (`\label{Sec:ProofThmC}`, lines 494–650): Theorem 3.1 (`\label{Thm:Cheeger}`),
    Section 3.1 reverse Cheeger inequality and rigidity, and Section 3.2 quantitative reduction to
    inradius stability (`\eqref{Eq:T0}`, `\eqref{Eq:T1}`, `\eqref{Eq:1}`, `\eqref{Eq:LensBasic}`,
    `\eqref{Eq:LAss}`, and universal bounds on $t_L |\partial L| / |L|$).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Classical Planar Cheeger Inequality, Lens Cheeger Profile, and Cheeger Quotient -/

/-- **Classical Planar Cheeger Inequality and Disk Rigidity** on equal-perimeter convex bodies. -/
theorem classical_planar_cheeger_inequality {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (c : E₂) {R : ℝ} (hR : 0 < R)
    (hper : (μHE[1] (frontier Ω)).toReal = (μHE[1] (frontier (Metric.closedBall c R))).toReal) :
    Convex.cheegerConstant (Metric.closedBall c R) ≤ Convex.cheegerConstant Ω ∧
      (Convex.cheegerConstant Ω = Convex.cheegerConstant (Metric.closedBall c R) ↔
        ∃ o : E₂, Ω = Metric.closedBall o R) :=
  ⟨Convex.classical_planar_cheeger_le_of_frontier_eq hΩc hΩ hΩi c hR hper,
    Convex.classical_planar_cheeger_eq_iff_closedBall hΩc hΩ hΩi c hR hper⟩

/-- Planar lens Cheeger profile $\mathcal{H}_\lambda(x)$ on $(0, 2\pi / \lambda]$ ($0$ else). -/
def lensCheegerProfile (lam x : ℝ) : ℝ :=
  if 0 < lam ∧ x ∈ Set.Ioc 0 (2 * Real.pi / lam) then
    Convex.cheegerConstant (Convex.euclideanLens lam (0 : E₂)
      ⟨EuclideanSpace.single 0 1, by simp⟩ ((1 / lam) * (1 - Real.cos (lam * x / 4))))
  else 0
/-- Defining equation for `lensCheegerProfile`. -/
theorem lensCheegerProfile_def (lam x : ℝ) : lensCheegerProfile lam x =
    if 0 < lam ∧ x ∈ Set.Ioc 0 (2 * Real.pi / lam) then
      Convex.cheegerConstant (Convex.euclideanLens lam (0 : E₂)
        ⟨EuclideanSpace.single 0 1, by simp⟩ ((1 / lam) * (1 - Real.cos (lam * x / 4))))
    else 0 := by rfl
/-- Evaluation of `lensCheegerProfile` on $(0, 2\pi / \lambda]$. -/
theorem lensCheegerProfile_of_mem {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Ioc 0 (2 * Real.pi / lam)) : lensCheegerProfile lam x =
      Convex.cheegerConstant (Convex.euclideanLens lam (0 : E₂)
        ⟨EuclideanSpace.single 0 1, by simp⟩ ((1 / lam) * (1 - Real.cos (lam * x / 4)))) := by
  rw [lensCheegerProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlam, hx⟩ h]
/-- Vanishing of `lensCheegerProfile` for $\lambda \le 0$. -/
@[simp] theorem lensCheegerProfile_of_nonpos_left {lam : ℝ} (hlam : lam ≤ 0) (x : ℝ) :
    lensCheegerProfile lam x = 0 := by
  rw [lensCheegerProfile_def, ite_eq_right_iff]; rintro ⟨hpos, -⟩; linarith
/-- Vanishing of `lensCheegerProfile` outside $(0, 2\pi / \lambda]$. -/
theorem lensCheegerProfile_of_notMem {lam x : ℝ} (hx : x ∉ Set.Ioc 0 (2 * Real.pi / lam)) :
    lensCheegerProfile lam x = 0 := by
  rw [lensCheegerProfile_def, ite_eq_right_iff]; rintro ⟨-, hmem⟩; exact absurd hmem hx
/-- On the perimeter of any planar $\lambda$-convex lens $L$, `lensCheegerProfile` equals $h(L)$. -/
theorem lensCheegerProfile_of_isLambdaLens {lam : ℝ} (hlam : 0 < lam) {L : Set E₂}
    (hL : Convex.IsLambdaLens lam L) :
    lensCheegerProfile lam (μHE[1] (frontier L)).toReal = Convex.cheegerConstant L := by
  rw [lensCheegerProfile_of_mem hlam (Convex.frontier_planar_isLambdaLens_mem_Ioc hlam hL),
    ← Convex.inradius_planar_isLambdaLens_eq hlam hL]
  obtain ⟨Φ, hΦ⟩ := Convex.exists_isometryEquiv_euclideanLens_of_isLambdaLens (by decide) hlam hL
    ⟨EuclideanSpace.single 0 1, by simp⟩
  conv_rhs => rw [hΦ]
  exact (Convex.cheegerConstant_image_isometryEquiv Φ _).symm
/-- Strict positivity of `lensCheegerProfile` at the perimeter of a planar $\lambda$-convex body. -/
theorem lensCheegerProfile_pos_of_isLambdaConvexBody {lam : ℝ} (hlam : 0 < lam) {K : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) :
    0 < lensCheegerProfile lam (μHE[1] (frontier K)).toReal := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) hlam hK
  rw [← hp, lensCheegerProfile_of_isLambdaLens hlam hL,
    (Convex.kawohl_lachand_robert_planar hL.1.1 hL.1.2.1 hL.1.2.2.1).1]
  exact one_div_pos.mpr (Convex.planarCheegerRadius_pos hL.1.1 hL.1.2.1 hL.1.2.2.1)

/-- Planar lens Cheeger quotient $\mathrm{Ch}(K) = h(K) / \mathcal{H}_\lambda(|\partial K|)$. -/
def lensCheegerQuotient (lam : ℝ) (K : Set E₂) : ℝ :=
  Convex.cheegerConstant K / lensCheegerProfile lam (μHE[1] (frontier K)).toReal
/-- Function-level unfolding of `lensCheegerQuotient`. -/
theorem lensCheegerQuotient_def (lam : ℝ) : lensCheegerQuotient lam =
    fun K ↦ Convex.cheegerConstant K / lensCheegerProfile lam (μHE[1] (frontier K)).toReal := by
  rfl
/-- Pointwise unfolding of `lensCheegerQuotient`. -/
@[simp] theorem lensCheegerQuotient_apply (lam : ℝ) (K : Set E₂) : lensCheegerQuotient lam K =
    Convex.cheegerConstant K / lensCheegerProfile lam (μHE[1] (frontier K)).toReal := by rfl
/-- Equal-perimeter ratio for `lensCheegerQuotient` against a $\lambda$-convex lens $L$. -/
theorem lensCheegerQuotient_eq_div_of_same_perimeter {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hL : Convex.IsLambdaLens lam L)
    (hperim : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    lensCheegerQuotient lam K = Convex.cheegerConstant K / Convex.cheegerConstant L := by
  rw [lensCheegerQuotient_apply, hperim, lensCheegerProfile_of_isLambdaLens hlam hL]
/-- Every planar $\lambda$-convex lens $L$ ($\lambda > 0$) satisfies $\mathrm{Ch}(L) = 1$. -/
theorem lensCheegerQuotient_isLambdaLens {lam : ℝ} (hlam : 0 < lam) {L : Set E₂}
    (hL : Convex.IsLambdaLens lam L) : lensCheegerQuotient lam L = 1 := by
  have hpos : 0 < Convex.cheegerConstant L := lensCheegerProfile_of_isLambdaLens hlam hL ▸
    lensCheegerProfile_pos_of_isLambdaConvexBody hlam hL.isLambdaConvexBody
  rw [lensCheegerQuotient_eq_div_of_same_perimeter hlam hL rfl, div_self hpos.ne']

private lemma frontier_image_isometryEquiv_finTwo (Φ : E₂ ≃ᵢ E₂) (K : Set E₂) :
    (μHE[1] (frontier (Φ '' K))).toReal = (μHE[1] (frontier K)).toReal := by
  have hfr : Φ '' frontier K = frontier (Φ '' K) := Φ.toHomeomorph.image_frontier K
  rw [← hfr, Φ.isometry.euclideanHausdorffMeasure_image]
private lemma frontier_smul_pos_finTwo {c : ℝ} (hc : 0 < c) (K : Set E₂) :
    (μHE[1] (frontier (c • K))).toReal = c * (μHE[1] (frontier K)).toReal := by
  let H : E₂ ≃ₜ E₂ := Homeomorph.smulOfNeZero c hc.ne'
  have himg (s : Set E₂) : (H : E₂ → E₂) '' s = c • s := by
    change (fun x ↦ c • x) '' s = c • s; exact Set.image_smul
  rw [← himg K, ← H.image_frontier, himg (frontier K),
    MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ 1 hc.ne', ENNReal.toReal_smul,
    NNReal.smul_def, NNReal.coe_pow, pow_one, coe_nnNorm, Real.norm_of_nonneg hc.le, smul_eq_mul]
/-- Euclidean isometry invariance of `lensCheegerQuotient`. -/
theorem lensCheegerQuotient_image_isometryEquiv (Φ : E₂ ≃ᵢ E₂) (lam : ℝ) (K : Set E₂) :
    lensCheegerQuotient lam (Φ '' K) = lensCheegerQuotient lam K := by
  rw [lensCheegerQuotient_apply, lensCheegerQuotient_apply,
    Convex.cheegerConstant_image_isometryEquiv, frontier_image_isometryEquiv_finTwo]
/-- Positive homothety invariance of `lensCheegerQuotient`. -/
theorem lensCheegerQuotient_smul_pos {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {K : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) :
    lensCheegerQuotient (lam / c) (c • K) = lensCheegerQuotient lam K := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) hlam hK
  have hpc : (μHE[1] (frontier (c • K))).toReal = (μHE[1] (frontier (c • L))).toReal := by
    rw [frontier_smul_pos_finTwo hc K, frontier_smul_pos_finTwo hc L, hp]
  rw [lensCheegerQuotient_eq_div_of_same_perimeter (div_pos hlam hc)
      ((Convex.isLambdaLens_smul_pos hc).mpr hL) hpc,
    lensCheegerQuotient_eq_div_of_same_perimeter hlam hL hp.symm,
    Convex.cheegerConstant_smul_pos hc K, Convex.cheegerConstant_smul_pos hc L,
    mul_div_mul_left _ _ (inv_ne_zero hc.ne')]

/-! ### 2. Kawohl–Lachand-Robert Characterization and Reverse Cheeger Inequality with Rigidity -/

/-- **Kawohl–Lachand-Robert Inner-Parallel Characterization** for planar convex bodies. -/
theorem kawohl_lachand_robert_characterization {Ω : Set E₂} (hΩc : IsCompact Ω) (hΩ : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) :
    (∃! t : ℝ, 0 < t ∧ volume.real (Convex.innerParallel t Ω) = Real.pi * t ^ 2) ∧
      0 < Convex.planarCheegerRadius Ω ∧
      volume.real (Convex.innerParallel (Convex.planarCheegerRadius Ω) Ω) =
        Real.pi * Convex.planarCheegerRadius Ω ^ 2 ∧
      Convex.cheegerConstant Ω = 1 / Convex.planarCheegerRadius Ω :=
  ⟨Convex.existsUnique_planarCheegerRadius hΩc hΩ hΩi, Convex.planarCheegerRadius_pos hΩc hΩ hΩi,
    Convex.volume_real_innerParallel_planarCheegerRadius hΩc hΩ hΩi,
    (Convex.kawohl_lachand_robert_planar hΩc hΩ hΩi).1⟩
/-- Equal-perimeter Cheeger radius ratio: $\mathrm{Ch}(K) = t_\star(L) / t_\star(K)$. -/
theorem lensCheegerQuotient_eq_planarCheegerRadius_div {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    lensCheegerQuotient lam K = Convex.planarCheegerRadius L / Convex.planarCheegerRadius K := by
  have htK := Convex.planarCheegerRadius_pos hK.1 hK.2.1 hK.2.2.1
  have htL := Convex.planarCheegerRadius_pos hL.1.1 hL.1.2.1 hL.1.2.2.1
  rw [lensCheegerQuotient_eq_div_of_same_perimeter hlam hL hper,
    (Convex.kawohl_lachand_robert_planar hK.1 hK.2.1 hK.2.2.1).1,
    (Convex.kawohl_lachand_robert_planar hL.1.1 hL.1.2.1 hL.1.2.2.1).1]
  field_simp [htK.ne', htL.ne']
/-- Planar Cheeger radius comparison against a perimeter-matched $\lambda$-convex lens. -/
theorem planarCheegerRadius_ge_of_same_perimeter {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    Convex.planarCheegerRadius L ≤ Convex.planarCheegerRadius K ∧
      (Convex.planarCheegerRadius K = Convex.planarCheegerRadius L ↔
        Convex.IsLambdaLens lam K) := by
  have hLb := hL.isLambdaConvexBody
  have htK_pos := Convex.planarCheegerRadius_pos hK.1 hK.2.1 hK.2.2.1
  have htL_pos := Convex.planarCheegerRadius_pos hLb.1 hLb.2.1 hLb.2.2.1
  have htK_lt := Convex.planarCheegerRadius_lt_inradius hK.1 hK.2.1 hK.2.2.1
  have htL_lt := Convex.planarCheegerRadius_lt_inradius hLb.1 hLb.2.1 hLb.2.2.1
  have hr_le := (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hper).1
  have hvol_ge := (Convex.volume_real_innerParallel_planarCheegerRadius hLb.1 hLb.2.1
    hLb.2.2.1).symm.trans_le
      (Convex.planar_lambda_innerParallel_volume_real_le hlam hK hL hper ⟨htL_pos.le, htL_lt.le⟩)
  have htL_le : Convex.planarCheegerRadius L ≤ Convex.planarCheegerRadius K := by
    by_contra! hlt
    have hvol_lt := Convex.strictAntiOn_volume_real_innerParallel_planar hK.1 hK.2.1 hK.2.2.1
      ⟨htK_pos.le, htK_lt.le⟩ ⟨htL_pos.le, htL_lt.le.trans hr_le⟩ hlt
    dsimp only at hvol_lt
    rw [Convex.volume_real_innerParallel_planarCheegerRadius hK.1 hK.2.1 hK.2.2.1] at hvol_lt
    linarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt htK_pos.le two_ne_zero) Real.pi_pos]
  refine ⟨htL_le, ⟨fun heq ↦ (Convex.planar_lambda_innerParallel_volume_real_eq_iff hlam hK hL hper
      ⟨htL_pos.le, htL_lt⟩).mp ?_, fun hK_lens ↦ ?_⟩⟩
  · rw [← heq, Convex.volume_real_innerParallel_planarCheegerRadius hK.1 hK.2.1 hK.2.2.1, heq,
      Convex.volume_real_innerParallel_planarCheegerRadius hLb.1 hLb.2.1 hLb.2.2.1]
  · have hch_eq : Convex.cheegerConstant K = Convex.cheegerConstant L := by
      rw [← lensCheegerProfile_of_isLambdaLens hlam hK_lens, hper,
        lensCheegerProfile_of_isLambdaLens hlam hL]
    rw [(Convex.kawohl_lachand_robert_planar hK.1 hK.2.1 hK.2.2.1).1,
      (Convex.kawohl_lachand_robert_planar hLb.1 hLb.2.1 hLb.2.2.1).1] at hch_eq
    exact inv_inj.mp (by simpa [one_div] using hch_eq)
/-- Equal-perimeter reverse Cheeger inequality and rigidity: $h(K) \le h(L)$. -/
theorem reverse_cheeger_same_perimeter {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    Convex.cheegerConstant K ≤ Convex.cheegerConstant L ∧
      (Convex.cheegerConstant K = Convex.cheegerConstant L ↔ Convex.IsLambdaLens lam K) := by
  have htL := Convex.planarCheegerRadius_pos hL.1.1 hL.1.2.1 hL.1.2.2.1
  obtain ⟨hle, hrig⟩ := planarCheegerRadius_ge_of_same_perimeter hlam hK hL hper
  rw [(Convex.kawohl_lachand_robert_planar hK.1 hK.2.1 hK.2.2.1).1,
    (Convex.kawohl_lachand_robert_planar hL.1.1 hL.1.2.1 hL.1.2.2.1).1]
  exact ⟨one_div_le_one_div_of_le htL hle, by simp only [one_div, inv_inj]; exact hrig⟩
/-- **Reverse Cheeger Inequality and Lens Rigidity**: $\mathrm{Ch}(K) \le 1$, with equality iff $K$
is a $\lambda$-convex lens. -/
theorem reverse_cheeger_inequality {lam : ℝ} (hlam : 0 < lam) {K : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) :
    lensCheegerQuotient lam K ≤ 1 ∧
      (lensCheegerQuotient lam K = 1 ↔ Convex.IsLambdaLens lam K) := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) hlam hK
  have hpos : 0 < Convex.cheegerConstant L :=
    (Convex.kawohl_lachand_robert_planar hL.1.1 hL.1.2.1 hL.1.2.2.1).1.symm ▸
      one_div_pos.mpr (Convex.planarCheegerRadius_pos hL.1.1 hL.1.2.1 hL.1.2.2.1)
  obtain ⟨hle, hrig⟩ := reverse_cheeger_same_perimeter hlam hK hL hp.symm
  rw [lensCheegerQuotient_eq_div_of_same_perimeter hlam hL hp.symm]
  exact ⟨(div_le_one hpos).mpr hle, (div_eq_one_iff_eq hpos.ne').trans hrig⟩

/-! ### 3. Stability Reduction in the Reverse Cheeger Inequality -/

/-- Cheeger radius deficit bounds under $\mathrm{Ch}(K) \ge 1 - \varepsilon$. -/
theorem planarCheegerRadius_deficit_le_of_quotient_ge {lam ε : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    (hch : 1 - ε ≤ lensCheegerQuotient lam K) :
    (1 - ε) * Convex.planarCheegerRadius K ≤ Convex.planarCheegerRadius L ∧
      Convex.planarCheegerRadius L ≤ Convex.planarCheegerRadius K ∧
      Convex.planarCheegerRadius K - Convex.planarCheegerRadius L ≤
        ε * Convex.planarCheegerRadius K := by
  have htK := Convex.planarCheegerRadius_pos hK.1 hK.2.1 hK.2.2.1
  have hle := (planarCheegerRadius_ge_of_same_perimeter hlam hK hL hper).1
  rw [lensCheegerQuotient_eq_planarCheegerRadius_div hlam hK hL hper, le_div_iff₀ htK] at hch
  exact ⟨hch, hle, by linarith⟩

private lemma intervalIntegrable_frontier_ip_body {lam : ℝ} {A : Set E₂}
    (hA : Convex.IsLambdaConvexBody lam A) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ SpaceForm.inradius A) :
    IntervalIntegrable (fun s ↦ (μHE[1] (frontier (Convex.innerParallel s A))).toReal)
      volume a b :=
  ((Convex.antitoneOn_frontier_innerParallel_planar hA.1 hA.2.1 hA.2.2.1).mono
    (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
private lemma vol_ip_sub_eq_integral {lam : ℝ} {A : Set E₂}
    (hA : Convex.IsLambdaConvexBody lam A) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ SpaceForm.inradius A) :
    volume.real (Convex.innerParallel a A) - volume.real (Convex.innerParallel b A) =
      ∫ s in a..b, (μHE[1] (frontier (Convex.innerParallel s A))).toReal := by
  have hva := Convex.volume_real_innerParallel_eq_integral_frontier (by decide) hA.1 hA.2.1
    ⟨ha, hab.trans hb⟩
  have hvb := Convex.volume_real_innerParallel_eq_integral_frontier (by decide) hA.1 hA.2.1
    ⟨ha.trans hab, hb⟩
  rw [show (2 : ℕ) - 1 = 1 by rfl] at hva hvb
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_frontier_ip_body hA hab ha hb)
    (intervalIntegrable_frontier_ip_body hA hb (ha.trans hab) le_rfl)).symm
  linarith
private lemma vol_ip_sub_le_mul_perimeter {lam : ℝ} {A : Set E₂}
    (hA : Convex.IsLambdaConvexBody lam A) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hb : b ≤ SpaceForm.inradius A) :
    volume.real (Convex.innerParallel a A) - volume.real (Convex.innerParallel b A) ≤
      (b - a) * (μHE[1] (frontier A)).toReal := by
  rw [vol_ip_sub_eq_integral hA hab ha hb]
  have hanti := Convex.antitoneOn_frontier_innerParallel_planar hA.1 hA.2.1 hA.2.2.1
  refine (intervalIntegral.integral_mono_on hab
    (intervalIntegrable_frontier_ip_body hA hab ha hb) intervalIntegrable_const
    fun s hs ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
  simpa [Convex.innerParallel_zero] using
    hanti ⟨le_rfl, (ha.trans hab).trans hb⟩ ⟨ha.trans hs.1, hs.2.trans hb⟩ (ha.trans hs.1)
/-- Inner-parallel residual area comparison at $r(L)$ when $t_\star(K) \le r(L)$. -/
theorem innerParallel_area_at_lens_inradius_le_sub {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    (htK_le : Convex.planarCheegerRadius K ≤ SpaceForm.inradius L) :
    volume.real (Convex.innerParallel (SpaceForm.inradius L) K) ≤
      volume.real (Convex.innerParallel (Convex.planarCheegerRadius K) K) -
        volume.real (Convex.innerParallel (Convex.planarCheegerRadius K) L) := by
  have hLb := hL.isLambdaConvexBody; have htK_pos := Convex.planarCheegerRadius_pos hK.1 hK.2.1
    hK.2.2.1
  have hr_le := (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hper).1
  have hK_sub := vol_ip_sub_eq_integral hK htK_le htK_pos.le hr_le
  have hL_sub := vol_ip_sub_eq_integral hLb htK_le htK_pos.le le_rfl
  rw [Convex.volume_real_innerParallel_eq_zero_of_inradius_le (by decide) hLb.1 hLb.2.1 le_rfl,
    sub_zero] at hL_sub
  have hcmp := intervalIntegral.integral_mono_on htK_le
    (intervalIntegrable_frontier_ip_body hLb htK_le htK_pos.le le_rfl)
    (intervalIntegrable_frontier_ip_body hK htK_le htK_pos.le hr_le) fun s hs ↦
      Convex.planar_lambda_innerParallel_frontier_le hlam hK hL hper ⟨htK_pos.le.trans hs.1, hs.2⟩
  linarith
/-- Unconditional upper bound on $|K_{r(L)}|$ under $\mathrm{Ch}(K) \ge 1 - \varepsilon$:
$|K_{r(L)}| \le \varepsilon \, t_\star(K) \, (2\pi r(K) + |\partial K|)$. -/
theorem innerParallel_area_at_lens_inradius_le_gap {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    {K L : Set E₂} (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    (hch : 1 - ε ≤ lensCheegerQuotient lam K) :
    volume.real (Convex.innerParallel (SpaceForm.inradius L) K) ≤
      ε * Convex.planarCheegerRadius K *
        (2 * Real.pi * SpaceForm.inradius K + (μHE[1] (frontier K)).toReal) := by
  have hLb := hL.isLambdaConvexBody
  set tK := Convex.planarCheegerRadius K; set tL := Convex.planarCheegerRadius L
  set rK := SpaceForm.inradius K; set rL := SpaceForm.inradius L
  have htK_pos : 0 < tK := Convex.planarCheegerRadius_pos hK.1 hK.2.1 hK.2.2.1
  have htL_pos : 0 < tL := Convex.planarCheegerRadius_pos hLb.1 hLb.2.1 hLb.2.2.1
  have htK_lt : tK < rK := Convex.planarCheegerRadius_lt_inradius hK.1 hK.2.1 hK.2.2.1
  have htL_lt : tL < rL := Convex.planarCheegerRadius_lt_inradius hLb.1 hLb.2.1 hLb.2.2.1
  obtain ⟨-, htL_le_tK, hdiff_le⟩ :=
    planarCheegerRadius_deficit_le_of_quotient_ge hlam hK hL hper hch
  have hpi_term : volume.real (Convex.innerParallel tK K) -
      volume.real (Convex.innerParallel tL L) ≤ ε * tK * (2 * Real.pi * rK) := by
    rw [Convex.volume_real_innerParallel_planarCheegerRadius hK.1 hK.2.1 hK.2.2.1,
      Convex.volume_real_innerParallel_planarCheegerRadius hLb.1 hLb.2.1 hLb.2.2.1,
      show Real.pi * tK ^ 2 - Real.pi * tL ^ 2 = Real.pi * (tK - tL) * (tK + tL) by ring]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul hdiff_le (show tK + tL ≤ 2 * rK by linarith) (by positivity) (by positivity))
      Real.pi_pos.le]
  have hP_nn : 0 ≤ (μHE[1] (frontier K)).toReal := ENNReal.toReal_nonneg
  by_cases htK_rL : tK ≤ rL
  · have hsub := innerParallel_area_at_lens_inradius_le_sub hlam hK hL hper htK_rL
    have hbd := vol_ip_sub_le_mul_perimeter hLb htL_le_tK htL_pos.le htK_rL
    rw [← hper] at hbd; linarith [mul_le_mul_of_nonneg_right hdiff_le hP_nn]
  · push Not at htK_rL
    have hbdK := vol_ip_sub_le_mul_perimeter hK htK_rL.le (htL_pos.trans htL_lt).le htK_lt.le
    have hbdL := vol_ip_sub_le_mul_perimeter hLb htL_lt.le htL_pos.le le_rfl
    rw [Convex.volume_real_innerParallel_eq_zero_of_inradius_le (by decide) hLb.1 hLb.2.1 le_rfl,
      sub_zero, ← hper] at hbdL
    have hsum : (tK - rL) * (μHE[1] (frontier K)).toReal +
        (rL - tL) * (μHE[1] (frontier K)).toReal = (tK - tL) * (μHE[1] (frontier K)).toReal := by
      ring
    linarith [mul_le_mul_of_nonneg_right hdiff_le hP_nn]

/-- Homothety lower bound on $|K_{r(L)}|$: $((r(K) - r(L)) / r(K))^2 |K| \le |K_{r(L)}|$. -/
theorem homothety_area_le_innerParallel_volume {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal) :
    ((SpaceForm.inradius K - SpaceForm.inradius L) / SpaceForm.inradius K) ^ 2 * volume.real K ≤
      volume.real (Convex.innerParallel (SpaceForm.inradius L) K) := by
  set rK := SpaceForm.inradius K; set rL := SpaceForm.inradius L
  have hrK_pos : 0 < rK := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hK
  have hrL_pos : 0 < rL := Convex.inradius_pos_of_isLambdaConvexBody (by decide)
    hL.isLambdaConvexBody
  have hr_le : rL ≤ rK := (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hper).1
  rcases hr_le.eq_or_lt with heq | hlt
  · rw [heq, sub_self, zero_div, zero_pow two_ne_zero, zero_mul]; exact measureReal_nonneg
  · obtain ⟨o, -, hball⟩ := Convex.exists_closedBall_inradius_subset hK.1
      (hK.2.2.1.mono interior_subset)
    have hsub := Convex.homothety_subset_innerParallel_of_closedBall_subset hK.2.1 hrK_pos hball
      ⟨hrL_pos.le, hr_le⟩
    set c := 1 - rL / rK; have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one hrK_pos).mpr hlt)
    have hvadd : c • K + (rL / rK) • ({o} : Set E₂) = ((rL / rK) • o) +ᵥ (c • K) := by
      ext x; refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ?_,
        fun ⟨a, ha, h⟩ ↦ ⟨a, ha, (rL / rK) • o, by simp, (add_comm a _).trans h⟩⟩
      rw [Set.smul_set_singleton, Set.mem_singleton_iff] at hb; subst hb
      exact ⟨a, ha, (add_comm _ a).trans h⟩
    have hmono := measureReal_mono (μ := volume) hsub
      (((measure_mono (Convex.innerParallel_subset_self hrL_pos.le K)).trans_lt
        hK.1.measure_lt_top).ne)
    rw [hvadd, measureReal_def, measure_vadd, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ 2 hc_pos.ne', ENNReal.toReal_smul,
      NNReal.smul_def, NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg hc_pos.le, smul_eq_mul,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← measureReal_def,
      show c = (rK - rL) / rK by dsimp only [c]; field_simp [hrK_pos.ne']] at hmono
    exact hmono
/-- Homothety inradius quotient bound: for $q = \sqrt{|K_{r(L)}| / |K|} < 1$,
$\mathrm{in}(K) - 1 \le q / (1 - q)$. -/
theorem inradiusQuotient_sub_one_le_div_sqrt {lam : ℝ} (hlam : 0 < lam) {K L : Set E₂}
    (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    (hq_lt : Real.sqrt (volume.real (Convex.innerParallel (SpaceForm.inradius L) K) /
      volume.real K) < 1) :
    let q := Real.sqrt (volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K)
    lensInradiusQuotient lam K - 1 ≤ q / (1 - q) := by
  intro q; set rK := SpaceForm.inradius K; set rL := SpaceForm.inradius L
  have hrK_pos : 0 < rK := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hK
  have hrL_pos : 0 < rL := Convex.inradius_pos_of_isLambdaConvexBody (by decide)
    hL.isLambdaConvexBody
  have hr_le : rL ≤ rK := (Convex.euclidean_reverse_inradius (by decide) hlam hK hL hper).1
  have hle_q : (rK - rL) / rK ≤ q :=
    (Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hr_le) hrK_pos.le)).symm.trans_le (Real.sqrt_le_sqrt
      ((le_div_iff₀ (volume_real_pos_of_isLambdaConvexBody hK)).mpr
        (homothety_area_le_innerParallel_volume hlam hK hL hper)))
  rw [lensInradiusQuotient_eq_div_of_same_perimeter (by decide) hlam hL hper]
  have h := mul_le_mul_of_nonneg_right hle_q (div_pos hrK_pos hrL_pos).le
  rw [show ((rK - rL) / rK) * (rK / rL) = (rK / rL) - 1 by field_simp [hrK_pos.ne', hrL_pos.ne']]
    at h
  exact (le_div_iff₀ (sub_pos.mpr hq_lt)).mpr (by nlinarith)

private lemma two_pi_mul_inradius_le_frontier_planar {K : Set E₂} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) :
    2 * Real.pi * SpaceForm.inradius K ≤ (μHE[1] (frontier K)).toReal := by
  obtain ⟨hr_pos, o, -, hball⟩ := Convex.exists_inscribed_ball_euclidean (by decide) hKc hKi
  let BK : ConvexBody E₂ := ⟨K, hK, hKc, hKi.mono interior_subset⟩
  have hmono := ConvexBody.planarCauchyPerimeter_mono
    (A := ConvexBody.closedBall o (SpaceForm.inradius K) hr_pos.le)
    (B := BK) (by simpa [BK, ConvexBody.coe_closedBall] using hball)
  rwa [ConvexBody.planarCauchyPerimeter_closedBall,
    BK.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hKi] at hmono
/-- Upper bound on $|K_{r(L)}| / |K|$ in terms of $t_\star(L) |\partial L| / |L|$. -/
theorem innerParallel_area_ratio_le_lens_ratio {lam ε : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioo 0 1) {K L : Set E₂} (hK : Convex.IsLambdaConvexBody lam K)
    (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    (hch : 1 - ε ≤ lensCheegerQuotient lam K) :
    volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K ≤
      (2 * ε / (1 - ε)) *
        (Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L) := by
  have hgap := innerParallel_area_at_lens_inradius_le_gap hlam hε.1.le hK hL hper hch
  have hvolK_pos := volume_real_pos_of_isLambdaConvexBody hK
  have hvolL_pos := volume_real_pos_of_isLambdaConvexBody hL.isLambdaConvexBody
  have hvol_le := (Convex.euclidean_reverse_isoperimetric (by decide) hlam hK hL hper).1
  have htK_pos := Convex.planarCheegerRadius_pos hK.1 hK.2.1 hK.2.2.1
  have h2pi := two_pi_mul_inradius_le_frontier_planar hK.1 hK.2.1 hK.2.2.1
  have hε_pos : 0 < ε := hε.1; have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  obtain ⟨htK_le, -, -⟩ := planarCheegerRadius_deficit_le_of_quotient_ge hlam hK hL hper hch
  have htK_div : Convex.planarCheegerRadius K ≤ Convex.planarCheegerRadius L / (1 - ε) :=
    (le_div_iff₀ h1e_pos).mpr (by linarith)
  have hstep1 : volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K ≤
      2 * ε * Convex.planarCheegerRadius K * ((μHE[1] (frontier K)).toReal / volume.real K) := by
    rw [div_le_iff₀ hvolK_pos]
    refine hgap.trans ((?_ : _ ≤ 2 * ε * Convex.planarCheegerRadius K *
      (μHE[1] (frontier K)).toReal).trans_eq (by field_simp [hvolK_pos.ne']))
    nlinarith [mul_nonneg hε_pos.le htK_pos.le]
  have hper_div : (μHE[1] (frontier K)).toReal / volume.real K ≤
      (μHE[1] (frontier L)).toReal / volume.real L :=
    hper ▸ div_le_div_of_nonneg_left ENNReal.toReal_nonneg hvolL_pos hvol_le
  have htL_pos := Convex.planarCheegerRadius_pos hL.1.1 hL.1.2.1 hL.1.2.2.1
  have h2e : 2 * ε * Convex.planarCheegerRadius K ≤
      2 * ε * (Convex.planarCheegerRadius L / (1 - ε)) :=
    mul_le_mul_of_nonneg_left htK_div (by positivity)
  exact hstep1.trans ((mul_le_mul h2e hper_div
    (div_nonneg ENNReal.toReal_nonneg hvolK_pos.le)
    (mul_nonneg (by positivity) (div_nonneg htL_pos.le h1e_pos.le))).trans_eq (by ring))
/-- Parametric inradius quotient bound under $t_\star(L) |\partial L| / |L| \le A$. -/
theorem inradiusQuotient_sub_one_le_of_lens_ratio_bound {lam A ε₀ ε : ℝ} (hlam : 0 < lam)
    (hA : 0 < A) (hε₀ : ε₀ ∈ Set.Ioo 0 (1 / (2 * A + 1))) (hε : ε ∈ Set.Ioc 0 ε₀)
    {K L : Set E₂} (hK : Convex.IsLambdaConvexBody lam K) (hL : Convex.IsLambdaLens lam L)
    (hper : (μHE[1] (frontier K)).toReal = (μHE[1] (frontier L)).toReal)
    (hA_bd : Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L ≤ A)
    (hch : 1 - ε ≤ lensCheegerQuotient lam K) :
    lensInradiusQuotient lam K - 1 ≤
      Real.sqrt ε * (Real.sqrt (2 * A) / (Real.sqrt (1 - ε₀) - Real.sqrt (2 * ε₀ * A))) := by
  have hε₀_pos : 0 < ε₀ := hε₀.1; have hε_pos : 0 < ε := hε.1
  have h2e0A_lt : 2 * ε₀ * A < 1 - ε₀ := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * A + 1)).mp hε₀.2]
  have h1e0_pos : 0 < 1 - ε₀ := by linarith [mul_pos (mul_pos two_pos hε₀_pos) hA]
  have h1e_pos : 0 < 1 - ε := by linarith [hε.2]
  have hrat := innerParallel_area_ratio_le_lens_ratio hlam ⟨hε_pos, by linarith⟩ hK hL hper hch
  have h1 : (2 * ε / (1 - ε)) *
      (Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L) ≤
        (2 * ε * A) / (1 - ε) :=
    (mul_le_mul_of_nonneg_left hA_bd (by positivity)).trans_eq (by ring)
  have hq_sq_le : volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K ≤
      (2 * ε * A) / (1 - ε₀) :=
    hrat.trans (h1.trans (div_le_div_of_nonneg_left (by positivity) h1e0_pos (by linarith [hε.2])))
  set q := Real.sqrt (volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K)
  have hq_le : q ≤ Real.sqrt ε * (Real.sqrt (2 * A) / Real.sqrt (1 - ε₀)) :=
    (Real.sqrt_le_sqrt hq_sq_le).trans_eq (by
      rw [Real.sqrt_div (by positivity), show 2 * ε * A = ε * (2 * A) by ring,
        Real.sqrt_mul hε_pos.le, mul_div_assoc])
  have hq_le_e0 : q ≤ Real.sqrt (2 * ε₀ * A) / Real.sqrt (1 - ε₀) :=
    hq_le.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hε.2) (by positivity)).trans_eq
      (by rw [← mul_div_assoc, ← Real.sqrt_mul hε₀_pos.le, show ε₀ * (2 * A) = 2 * ε₀ * A by ring]))
  have hsqrt_lt : Real.sqrt (2 * ε₀ * A) < Real.sqrt (1 - ε₀) :=
    Real.sqrt_lt_sqrt (by positivity) h2e0A_lt
  have hdt : Real.sqrt (2 * ε₀ * A) / Real.sqrt (1 - ε₀) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr h1e0_pos)).mpr hsqrt_lt
  have hmain := inradiusQuotient_sub_one_le_div_sqrt hlam hK hL hper (hq_le_e0.trans_lt hdt)
  dsimp only at hmain
  refine hmain.trans ((div_le_div₀ (by positivity) hq_le (sub_pos.mpr hdt) (by linarith)).trans_eq
    ?_)
  field_simp [(Real.sqrt_pos.mpr h1e0_pos).ne', (sub_pos.mpr hsqrt_lt).ne']

/-! ### 4. Chord-Parabola Bound, Small-Perimeter Asymptotics, and Universal Ratio Bound -/

/-- Chord-parabola root $t'(L)$ intersecting $t \mapsto \pi t^2$ with the chord on $[0, r(L)]$. -/
def lensChordRoot (L : Set E₂) : ℝ :=
  (1 / (2 * Real.pi)) * (-(volume.real L / SpaceForm.inradius L) +
    Real.sqrt ((volume.real L / SpaceForm.inradius L) ^ 2 + 4 * Real.pi * volume.real L))
/-- Function-level unfolding of `lensChordRoot`. -/
theorem lensChordRoot_def : lensChordRoot = fun L ↦ (1 / (2 * Real.pi)) *
    (-(volume.real L / SpaceForm.inradius L) +
      Real.sqrt ((volume.real L / SpaceForm.inradius L) ^ 2 + 4 * Real.pi * volume.real L)) := by
  rfl
/-- Pointwise unfolding of `lensChordRoot`. -/
@[simp] theorem lensChordRoot_apply (L : Set E₂) : lensChordRoot L = (1 / (2 * Real.pi)) *
    (-(volume.real L / SpaceForm.inradius L) +
      Real.sqrt ((volume.real L / SpaceForm.inradius L) ^ 2 + 4 * Real.pi * volume.real L)) := by
  rfl
/-- Convexity chord upper bound on the planar Cheeger radius: $t_\star(L) \le t'(L)$. -/
theorem planarCheegerRadius_le_lensChordRoot {L : Set E₂} (hLc : IsCompact L) (hL : Convex ℝ L)
    (hLi : (interior L).Nonempty) : Convex.planarCheegerRadius L ≤ lensChordRoot L := by
  set tL := Convex.planarCheegerRadius L; set A := volume.real L; set r := SpaceForm.inradius L
  have htL_pos : 0 < tL := Convex.planarCheegerRadius_pos hLc hL hLi
  have htL_lt : tL < r := Convex.planarCheegerRadius_lt_inradius hLc hL hLi
  have hr_pos : 0 < r := htL_pos.trans htL_lt
  have hline := (Convex.convexOn_volume_real_innerParallel_planar hLc hL hLi).2
    ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ (sub_nonneg.mpr ((div_le_one hr_pos).mpr htL_lt.le))
    (div_nonneg htL_pos.le hr_pos.le) (by ring)
  have hvr : volume.real (Convex.innerParallel r L) = 0 :=
    Convex.volume_real_innerParallel_eq_zero_of_inradius_le (by decide) hLc hL le_rfl
  have hvt : volume.real (Convex.innerParallel tL L) = Real.pi * tL ^ 2 :=
    Convex.volume_real_innerParallel_planarCheegerRadius hLc hL hLi
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hr_pos.ne',
    Convex.innerParallel_zero, hvr, add_zero, hvt] at hline
  have hmul := mul_le_mul_of_nonneg_left hline (by positivity : 0 ≤ 4 * Real.pi)
  have hquad : (2 * Real.pi * tL + A / r) ^ 2 ≤ (A / r) ^ 2 + 4 * Real.pi * A := by
    nlinarith [show 4 * Real.pi * ((1 - tL / r) * A) =
      4 * Real.pi * A - 4 * Real.pi * tL * (A / r) by ring]
  have hsqrt : 2 * Real.pi * tL + A / r ≤ Real.sqrt ((A / r) ^ 2 + 4 * Real.pi * A) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hquad)
  rw [lensChordRoot_apply, one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  linarith
/-- Explicit perimeter evaluation of `lensChordRoot L` for any planar $1$-convex lens $L$. -/
theorem lensChordRoot_isLambdaLens_one_eq {L : Set E₂} (hL : Convex.IsLambdaLens 1 L) :
    let p := (μHE[1] (frontier L)).toReal
    let A := p / 2 - Real.sin (p / 2); let r := 1 - Real.cos (p / 4)
    lensChordRoot L =
      (1 / (2 * Real.pi)) * (-(A / r) + Real.sqrt ((A / r) ^ 2 + 4 * Real.pi * A)) := by
  intro p A r
  have hv := Convex.volume_real_planar_isLambdaLens_eq zero_lt_one hL
  have hr := Convex.inradius_planar_isLambdaLens_eq zero_lt_one hL
  simp only [one_pow, div_one, one_mul] at hv hr; rw [lensChordRoot_apply, hv, hr]

private lemma ioo_mem_nhdsWithin_zero {b : ℝ} (hb : 0 < b) :
    Set.Ioo (0 : ℝ) b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
  mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, Set.mem_Iio.mpr hb, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩

/-- Small-perimeter Taylor asymptotics for planar $1$-convex lenses as $p \to 0^+$. -/
theorem tendsto_planar_lens_area_and_inradius_asymptotics :
    Filter.Tendsto (fun p : ℝ ↦ (p / 2 - Real.sin (p / 2)) / (p ^ 3 / 48))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun p : ℝ ↦ (1 - Real.cos (p / 4)) / (p ^ 2 / 32))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hp_sq_zero : Filter.Tendsto (fun p : ℝ ↦ p ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  refine ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_, Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  · filter_upwards [ioo_mem_nhdsWithin_zero zero_lt_two, hp_sq_zero.eventually
      (Metric.ball_mem_nhds 0 (mul_pos (by norm_num : (0 : ℝ) < 200 / 3) hδ))] with p hp hpsq
    simp only [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg p)] at hpsq
    rw [Real.dist_eq]; have hp0 : 0 < p := hp.1; have hp3_pos : 0 < p ^ 3 / 48 := by positivity
    have hsb := Real.sin_bound (x := p / 2) (by rw [abs_of_pos (half_pos hp0)]; linarith [hp.2])
    rw [abs_of_pos (half_pos hp0)] at hsb
    have hdiff : |(p / 2 - Real.sin (p / 2)) / (p ^ 3 / 48) - 1| ≤ (3 / 200 : ℝ) * p ^ 2 := by
      rw [div_sub_one hp3_pos.ne', abs_div, abs_of_pos hp3_pos, div_le_iff₀ hp3_pos,
        show p / 2 - Real.sin (p / 2) - p ^ 3 / 48 =
          -(Real.sin (p / 2) - (p / 2 - (p / 2) ^ 3 / 6)) by ring, abs_neg]
      exact hsb.trans_eq (by ring)
    linarith
  · filter_upwards [ioo_mem_nhdsWithin_zero zero_lt_two, hp_sq_zero.eventually
      (Metric.ball_mem_nhds 0 (mul_pos (by norm_num : (0 : ℝ) < 768 / 5) hδ))] with p hp hpsq
    simp only [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg p)] at hpsq
    rw [Real.dist_eq]; have hp0 : 0 < p := hp.1; have hp2_pos : 0 < p ^ 2 / 32 := by positivity
    have hcb := Real.cos_bound (x := p / 4)
      (by rw [abs_of_pos (by positivity : 0 < p / 4)]; linarith [hp.2])
    rw [abs_of_pos (by positivity : 0 < p / 4)] at hcb
    have hdiff : |(1 - Real.cos (p / 4)) / (p ^ 2 / 32) - 1| ≤ (5 / 768 : ℝ) * p ^ 2 := by
      rw [div_sub_one hp2_pos.ne', abs_div, abs_of_pos hp2_pos, div_le_iff₀ hp2_pos,
        show 1 - Real.cos (p / 4) - p ^ 2 / 32 =
          -(Real.cos (p / 4) - (1 - (p / 4) ^ 2 / 2)) by ring, abs_neg]
      exact hcb.trans_eq (by ring)
    linarith
/-- Small-perimeter limit of the chord-parabola ratio: $t'(p) p / A(p) \to 3 / 2$ as $p \to 0^+$. -/
theorem tendsto_lensChordRoot_mul_perimeter_div_area :
    let A : ℝ → ℝ := fun p ↦ p / 2 - Real.sin (p / 2)
    let r : ℝ → ℝ := fun p ↦ 1 - Real.cos (p / 4)
    let t' : ℝ → ℝ := fun p ↦
      (1 / (2 * Real.pi)) * (-(A p / r p) + Real.sqrt ((A p / r p) ^ 2 + 4 * Real.pi * A p))
    Filter.Tendsto (fun p ↦ t' p * p / A p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 2)) := by
  intro A r t'; obtain ⟨hA_lim, hr_lim⟩ := tendsto_planar_lens_area_and_inradius_asymptotics
  set Q : ℝ → ℝ := fun p ↦ A p / (p * r p); set R : ℝ → ℝ := fun p ↦ A p / p ^ 2
  have hQ_lim : Filter.Tendsto Q (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3)) := by
    have hraw : Filter.Tendsto (fun p ↦ (2 / 3 : ℝ) *
        (((p / 2 - Real.sin (p / 2)) / (p ^ 3 / 48)) / ((1 - Real.cos (p / 4)) / (p ^ 2 / 32))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 / 3 : ℝ) * (1 / 1))) :=
      (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (hA_lim.div hr_lim one_ne_zero)
    rw [div_one, mul_one] at hraw; refine hraw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
    dsimp only [Q, A, r]; field_simp [hp.ne']; ring
  have hR_lim : Filter.Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hraw : Filter.Tendsto (fun p ↦ (p / 48) * ((p / 2 - Real.sin (p / 2)) / (p ^ 3 / 48)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 / 48) * 1)) :=
      (((continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto).div_const 48).mul hA_lim
    norm_num at hraw; refine hraw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p); dsimp only [R, A]; field_simp [hp.ne']
  have hden_lim : Filter.Tendsto (fun p ↦ Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 / 3)) := by
    have hrad := (hQ_lim.pow 2).add ((tendsto_const_nhds (x := 4 * Real.pi)).mul hR_lim)
    have htot : Filter.Tendsto (fun p ↦ Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 3 + Real.sqrt ((2 / 3 : ℝ) ^ 2 + 4 * Real.pi * 0))) :=
      hQ_lim.add (Real.continuous_sqrt.continuousAt.tendsto.comp hrad)
    rwa [mul_zero, add_zero, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3),
      show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num] at htot
  have hcomb : Filter.Tendsto (fun p ↦ (2 : ℝ) / (Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℝ) / (4 / 3))) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div hden_lim (by norm_num)
  rw [show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [ioo_mem_nhdsWithin_zero (mul_pos two_pos Real.pi_pos)] with p hp
  have hp0 : 0 < p := hp.1
  have hA_pos : 0 < A p := by dsimp only [A]; linarith [Real.sin_lt (show 0 < p / 2 by positivity)]
  have hr_pos : 0 < r p := by
    dsimp only [r]
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨by positivity, by linarith [hp.2, Real.pi_pos]⟩ (show 0 < p / 4 by positivity)
    rw [Real.cos_zero] at hlt; linarith
  have hQ_pos : 0 < Q p := div_pos hA_pos (mul_pos hp0 hr_pos)
  have hR_pos : 0 < R p := div_pos hA_pos (pow_pos hp0 2)
  have hsqrt_scale : Real.sqrt ((A p / r p) ^ 2 + 4 * Real.pi * A p) =
      p * Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p) := by
    rw [show (A p / r p) ^ 2 + 4 * Real.pi * A p = p ^ 2 * (Q p ^ 2 + 4 * Real.pi * R p) by
      dsimp only [Q, R]; field_simp [hp0.ne', hr_pos.ne'],
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  have hsum_pos : 0 < Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p) := by positivity
  dsimp only [t']
  rw [hsqrt_scale, show A p / r p = p * Q p by dsimp only [Q]; field_simp [hp0.ne', hr_pos.ne']]
  have hprod : (-(p * Q p) + p * Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p)) *
      (Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p)) = 4 * Real.pi * (A p / p) := by
    have h1 := calc (-(p * Q p) + p * Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p)) *
          (Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p))
        = p * (Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p) ^ 2 - Q p ^ 2) := by ring
      _ = 4 * Real.pi * (p * R p) := by rw [Real.sq_sqrt (by positivity)]; ring
    exact h1.trans (by dsimp only [R]; field_simp [hp0.ne'])
  rw [div_eq_iff hsum_pos.ne']; symm
  calc 1 / (2 * Real.pi) * (-(p * Q p) + p * Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p)) * p /
        A p * (Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p))
      = 1 / (2 * Real.pi) * ((-(p * Q p) + p * Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p)) *
          (Q p + Real.sqrt (Q p ^ 2 + 4 * Real.pi * R p))) * p / A p := by ring
    _ = 2 := by rw [hprod]; field_simp [Real.pi_ne_zero, hp0.ne', hA_pos.ne']; ring
/-- Two-regime small- and large-perimeter upper bound on $t_\star(L) |\partial L| / |L|$. -/
theorem exists_delta_two_regime_lens_cheegerRadius_bound :
    ∃ δ ∈ Set.Ioo 0 (2 * Real.pi), 0 < δ / 2 - Real.sin (δ / 2) ∧
      ∀ L : Set E₂, Convex.IsLambdaLens 1 L →
        ((μHE[1] (frontier L)).toReal < δ →
          Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L ≤ 2) ∧
        (δ ≤ (μHE[1] (frontier L)).toReal →
          Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L ≤
            2 * Real.pi / (δ / 2 - Real.sin (δ / 2))) ∧
        Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L ≤
          max 2 (2 * Real.pi / (δ / 2 - Real.sin (δ / 2))) := by
  have hlim := tendsto_lensChordRoot_mul_perimeter_div_area; dsimp only at hlim
  have hev := (Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).and
    (ioo_mem_nhdsWithin_zero (mul_pos two_pos Real.pi_pos))
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp hev
  set δ := min (r₀ / 2) Real.pi
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) Real.pi_pos
  have hδ_lt_2pi : δ < 2 * Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hδ_area_pos : 0 < δ / 2 - Real.sin (δ / 2) := by linarith [Real.sin_lt (half_pos hδ_pos)]
  refine ⟨δ, ⟨hδ_pos, hδ_lt_2pi⟩, hδ_area_pos, fun L hL ↦ ?_⟩
  have hLb := hL.isLambdaConvexBody; have hp_mem := Convex.frontier_planar_isLambdaLens_mem_Ioc
    zero_lt_one hL
  have hsmall : (μHE[1] (frontier L)).toReal < δ →
      Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L ≤ 2 := by
    intro hp_lt
    have hp_dist : dist (μHE[1] (frontier L)).toReal 0 < r₀ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hp_mem.1]
      exact hp_lt.trans_le ((min_le_left _ _).trans (by linarith))
    obtain ⟨hclose, -⟩ := hr₀_ball hp_dist hp_mem.1; rw [Real.dist_eq] at hclose
    have ht'_le_two := (abs_lt.mp hclose).2
    have hvol_eq := Convex.volume_real_planar_isLambdaLens_eq zero_lt_one hL
    simp only [one_pow, div_one, one_mul] at hvol_eq
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (planarCheegerRadius_le_lensChordRoot hLb.1 hLb.2.1 hLb.2.2.1) hp_mem.1.le)
      (volume_real_pos_of_isLambdaConvexBody hLb).le).trans ?_
    have hcr := lensChordRoot_isLambdaLens_one_eq hL; dsimp only at hcr; rw [hcr, hvol_eq]; linarith
  have hlarge : δ ≤ (μHE[1] (frontier L)).toReal →
      Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L ≤
        2 * Real.pi / (δ / 2 - Real.sin (δ / 2)) := by
    intro hp_ge
    have ht_lt1 : Convex.planarCheegerRadius L ≤ 1 := by
      linarith [(Convex.planarCheegerRadius_lt_inradius hLb.1 hLb.2.1 hLb.2.2.1).le,
        Convex.inradius_le_one_div_of_isLambdaConvexBody (by decide) zero_lt_one hLb,
        div_one (1 : ℝ)]
    have hδ_Icc : δ ∈ Set.Icc 0 (2 * Real.pi / 1) :=
      ⟨hδ_pos.le, by rw [div_one]; exact hδ_lt_2pi.le⟩
    have hvol_mono : δ / 2 - Real.sin (δ / 2) ≤ volume.real L := by
      have h := (strictMonoOn_planar_lensVolumeProfile zero_lt_one).monotoneOn hδ_Icc
        ⟨hp_mem.1.le, hp_mem.2⟩ hp_ge
      rw [planar_lensVolumeProfile_eq zero_lt_one hδ_Icc,
        lensVolumeProfile_of_isLambdaLens (by decide) zero_lt_one hL] at h
      simpa using h
    rw [div_one] at hp_mem
    have hprod_le : Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal ≤ 2 * Real.pi := by
      nlinarith [Convex.planarCheegerRadius_pos hLb.1 hLb.2.1 hLb.2.2.1, hp_mem.1, hp_mem.2]
    exact (div_le_div_of_nonneg_right hprod_le (volume_real_pos_of_isLambdaConvexBody hLb).le).trans
      (div_le_div_of_nonneg_left (by positivity) hδ_area_pos hvol_mono)
  exact ⟨hsmall, hlarge, (lt_or_ge (μHE[1] (frontier L)).toReal δ).elim
    (fun h ↦ le_max_of_le_left (hsmall h)) (fun h ↦ le_max_of_le_right (hlarge h))⟩
/-- **Sharp Universal Planar Lens Ratio Bound** ($\lambda > 0$):
$t_\star(L) |\partial L| / |L| < 2$. -/
theorem planar_lens_cheegerRadius_mul_perimeter_div_area_lt_two_lam {lam : ℝ} (hlam : 0 < lam)
    {L : Set E₂} (hL : Convex.IsLambdaLens lam L) :
    Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L < 2 := by
  have hLb := hL.isLambdaConvexBody; set P := (μHE[1] (frontier L)).toReal
  have ht_lt := Convex.planarCheegerRadius_lt_inradius hLb.1 hLb.2.1 hLb.2.2.1
  have hP_pos : 0 < P := Convex.frontier_pos_of_isLambdaConvexBody (by decide) hLb
  have hPr_le : P * SpaceForm.inradius L ≤ 2 * volume.real L :=
    (one_le_div (mul_pos hP_pos (Convex.inradius_pos_of_isLambdaConvexBody (by decide) hLb))).mp
      (planar_lens_area_perimeter_inradius_ratio_bounds hlam hL).1
  exact (div_lt_iff₀ (volume_real_pos_of_isLambdaConvexBody hLb)).mpr (by nlinarith)
/-- **Sharp Universal Unit-Curvature Lens Ratio Bound**: $t_\star(L) |\partial L| / |L| < 2$. -/
theorem planar_lens_cheegerRadius_mul_perimeter_div_area_lt_two {L : Set E₂}
    (hL : Convex.IsLambdaLens 1 L) :
    Convex.planarCheegerRadius L * (μHE[1] (frontier L)).toReal / volume.real L < 2 :=
  planar_lens_cheegerRadius_mul_perimeter_div_area_lt_two_lam zero_lt_one hL

/-! ### 5. Quantitative Reduction of Cheeger Stability to Inradius Stability -/

/-- **Cheeger-to-Inradius Stability Reduction ($\lambda = 1$)**: for $\varepsilon \in (0, 1 / 16]$
and $\mathrm{Ch}(K) \ge 1 - \varepsilon$, $\mathrm{in}(K) \le 1 + 6 \sqrt{\varepsilon}$. -/
theorem cheeger_stability_reduces_to_inradius {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 16))
    {K : Set E₂} (hK : Convex.IsLambdaConvexBody 1 K)
    (hch : 1 - ε ≤ lensCheegerQuotient 1 K) :
    lensInradiusQuotient 1 K ≤ 1 + 6 * Real.sqrt ε := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) zero_lt_one hK
  have hA_bd := (planar_lens_cheegerRadius_mul_perimeter_div_area_lt_two hL).le
  have hε_pos : 0 < ε := hε.1; have h1e_pos : 0 < 1 - ε := by linarith [hε.2]
  have hrat :=
    innerParallel_area_ratio_le_lens_ratio zero_lt_one ⟨hε_pos, by linarith⟩ hK hL hp.symm hch
  have hq_sq_le : volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K ≤
      5 * ε :=
    hrat.trans ((mul_le_mul_of_nonneg_left hA_bd (by positivity : 0 ≤ 2 * ε / (1 - ε))).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ h1e_pos]; nlinarith [hε.1, hε.2]))
  set q := Real.sqrt (volume.real (Convex.innerParallel (SpaceForm.inradius L) K) / volume.real K)
  have hq_le : q ≤ Real.sqrt 5 * Real.sqrt ε :=
    (Real.sqrt_le_sqrt hq_sq_le).trans_eq (Real.sqrt_mul (by norm_num) ε)
  have hq_lt_35 : q < 3 / 5 :=
    (Real.sqrt_le_sqrt hq_sq_le).trans_lt ((Real.sqrt_lt_sqrt (by positivity)
      (show 5 * ε < (3 / 5 : ℝ) ^ 2 by linarith [hε.2])).trans_eq (Real.sqrt_sq (by norm_num)))
  have hmain := inradiusQuotient_sub_one_le_div_sqrt zero_lt_one hK hL hp.symm
    (hq_lt_35.trans (by norm_num))
  dsimp only at hmain
  have hc_le : (5 / 2 : ℝ) * Real.sqrt 5 ≤ 6 := (Real.sqrt_sq (by positivity)).symm.trans_le
    ((Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num)))
  have hdiv_le : q / (1 - q) ≤ 6 * Real.sqrt ε :=
    (div_le_div₀ (by positivity) hq_le (by norm_num : (0 : ℝ) < 2 / 5) (by linarith)).trans
      ((le_of_eq (by ring : (Real.sqrt 5 * Real.sqrt ε) / (2 / 5 : ℝ) =
        ((5 / 2 : ℝ) * Real.sqrt 5) * Real.sqrt ε)).trans
          (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg ε)))
  linarith
/-- **Scale-Invariant Cheeger-to-Inradius Stability Reduction ($\lambda > 0$)** for
$\varepsilon \in (0, 1 / 16]$. -/
theorem cheeger_stability_reduces_to_inradius_lam {lam ε : ℝ} (hlam : 0 < lam)
    (hε : ε ∈ Set.Ioc 0 (1 / 16)) {K : Set E₂} (hK : Convex.IsLambdaConvexBody lam K)
    (hch : 1 - ε ≤ lensCheegerQuotient lam K) :
    lensInradiusQuotient lam K ≤ 1 + 6 * Real.sqrt ε := by
  have hK' : Convex.IsLambdaConvexBody 1 (lam • K) :=
    div_self hlam.ne' ▸ (Convex.isLambdaConvexBody_smul_pos hlam).mpr hK
  have hq_eq : lensCheegerQuotient 1 (lam • K) = lensCheegerQuotient lam K := by
    simpa [div_self hlam.ne'] using lensCheegerQuotient_smul_pos hlam hlam hK
  have hi_eq : lensInradiusQuotient 1 (lam • K) = lensInradiusQuotient lam K := by
    simpa [div_self hlam.ne'] using lensInradiusQuotient_smul_pos (by decide) hlam hlam hK
  exact hi_eq ▸ cheeger_stability_reduces_to_inradius hε hK' (hq_eq.symm ▸ hch)

/-- Non-vacuity witness on the non-lens $1$-convex body $K_0 = \overline{B}(0, 99 / 100)$ jointly
satisfying $\mathrm{Ch}(K_0) < 1$ and $\mathrm{Ch}(K_0) \ge 1 - 1 / 40$. -/
theorem cheeger_stability_nonvacuity_witness :
    let K₀ : Set E₂ := diskExample (1 / 100)
    Convex.IsLambdaConvexBody 1 K₀ ∧ ¬ Convex.IsLambdaLens 1 K₀ ∧
      1 - (1 / 40 : ℝ) ≤ lensCheegerQuotient 1 K₀ ∧ lensCheegerQuotient 1 K₀ < 1 ∧
      lensInradiusQuotient 1 K₀ ≤ 1 + 6 * Real.sqrt (1 / 40) := by
  intro K₀; have hδ : (1 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hK₀ : Convex.IsLambdaConvexBody 1 K₀ := isLambdaConvexBody_diskExample hδ
  have hnot_lens : ¬ Convex.IsLambdaLens 1 K₀ := fun hlens ↦ by
    have h1 := lensIsoperimetricQuotient_isLambdaLens (by decide) zero_lt_one hlens
    have h2 := (lensIsoperimetricQuotient_diskExample_bounds (δ := 1 / 100)
      ⟨by norm_num, by norm_num⟩).2
    rw [show diskExample (1 / 100) = K₀ from rfl, h1] at h2; linarith [(abs_le.mp h2).1]
  let e₀ : Metric.sphere (0 : E₂) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let L₀ : Set E₂ := concentricMatchedLens (1 / 100) e₀
  obtain ⟨hL₀, hinr_L₀, hfr_L₀⟩ := isLambdaLens_and_frontier_concentricMatchedLens hδ e₀
  have hper : (μHE[1] (frontier K₀)).toReal = (μHE[1] (frontier L₀)).toReal := by
    rw [frontier_diskExample hδ, hfr_L₀]
  set θ := Real.pi * (1 - (1 / 100 : ℝ)) / 2
  have hcos_eq : Real.cos θ = Real.sin (Real.pi / 200) := by
    rw [show θ = Real.pi / 2 - Real.pi / 200 by dsimp only [θ]; ring, Real.cos_pi_div_two_sub]
  have hsin_lt : Real.sin (Real.pi / 200) < 1 / 50 :=
    (Real.sin_lt (by positivity)).trans (by linarith [Real.pi_lt_four])
  have hrL₀_pos := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hL₀.isLambdaConvexBody
  have hrL₀_le :=
    Convex.inradius_le_one_div_of_isLambdaConvexBody (by decide) zero_lt_one hL₀.isLambdaConvexBody
  have htK₀ : Convex.planarCheegerRadius K₀ = 99 / 200 := by
    dsimp only [K₀]; rw [diskExample_apply, show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num,
      Convex.planarCheegerRadius_closedBall 0 (by norm_num)]; norm_num
  have hball_sub : Metric.closedBall (0 : E₂) (SpaceForm.inradius L₀) ⊆ L₀ := by
    have hle : 1 - Real.cos θ ≤ 1 / 1 := hinr_L₀ ▸ hrL₀_le
    rw [show SpaceForm.inradius L₀ = 1 - Real.cos θ from hinr_L₀]
    dsimp only [L₀, θ] at hle ⊢; rw [concentricMatchedLens_apply]
    exact Convex.closedBall_subset_euclideanLens hle 0 e₀
  have htL₀_ge : SpaceForm.inradius L₀ / 2 ≤ Convex.planarCheegerRadius L₀ :=
    Convex.planarCheegerRadius_closedBall 0 hrL₀_pos ▸
      Convex.planarCheegerRadius_mono hball_sub hL₀.isLambdaConvexBody.1.isBounded
  have hch_ge : 1 - (1 / 40 : ℝ) ≤ lensCheegerQuotient 1 K₀ := by
    rw [lensCheegerQuotient_eq_planarCheegerRadius_div zero_lt_one hK₀ hL₀ hper, htK₀]
    have hge : (1 - Real.sin (Real.pi / 200)) / 2 ≤ Convex.planarCheegerRadius L₀ := by
      rwa [show SpaceForm.inradius L₀ = 1 - Real.cos θ from hinr_L₀, hcos_eq] at htL₀_ge
    linarith
  obtain ⟨hle1, hrig1⟩ := reverse_cheeger_inequality zero_lt_one hK₀
  exact ⟨hK₀, hnot_lens, hch_ge, lt_of_le_of_ne hle1 fun heq ↦ hnot_lens (hrig1.mp heq),
    cheeger_stability_reduces_to_inradius ⟨by norm_num, by norm_num⟩ hK₀ hch_ge⟩

end Papers.arxiv_2410_06096
