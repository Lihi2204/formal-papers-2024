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

public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner
public import PaperLib.Geometry.Convex.InnerParallel.LambdaConvexBody
public import PaperLib.Geometry.Convex.InnerParallel.LambdaLens
public import PaperLib.Geometry.Convex.InnerParallel.ReverseInradius

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lens Profiles, Isoperimetric and Inradius Quotients, and Hausdorff Proximity Preliminaries

Shared geometric definitions, lens profile functions, scaling and rigidity identities, Hausdorff
distance decomposition lemmas, and planar lens proximity bounds for `arXiv:2410.06096`, verified
under standard Lean axioms.

## Source correspondence

- `Stability_Lambda_convex_final.tex`: Section 1.1 (lines 241–249,
  277–281, 336–348) and Section 4.1 (`\label{Lem:HPieces}` lines 664–671, `\label{Lem:Proximity}`
  lines 675–703, near-disk reduction lines 705–725).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

/-! ### 1. Lens Inradius and Volume Profile Functions -/

/-- The lens inradius profile $\mathcal{G}(x)$ in $\mathbb{R}^n$: supremum of lens inradii
$r \in (0, 1 / \lambda]$ with lens surface area at most $x$ for $x > 0$, and $0$ for $x \le 0$. -/
def lensInradiusProfile (n : ℕ) (lam x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else sSup {r : ℝ | r ∈ Set.Ioc 0 (1 / lam) ∧ SpaceForm.cutoffArea n 0 lam r (Real.pi / 2) ≤ x}
theorem lensInradiusProfile_def (n : ℕ) (lam x : ℝ) :
    lensInradiusProfile n lam x = if x ≤ 0 then 0
      else sSup {r : ℝ | r ∈ Set.Ioc 0 (1 / lam) ∧
        SpaceForm.cutoffArea n 0 lam r (Real.pi / 2) ≤ x} := by rfl
@[simp] theorem lensInradiusProfile_of_nonpos {n : ℕ} {lam x : ℝ} (hx : x ≤ 0) :
    lensInradiusProfile n lam x = 0 := by simp [lensInradiusProfile, hx]
theorem lensInradiusProfile_of_pos {n : ℕ} {lam x : ℝ} (hx : 0 < x) :
    lensInradiusProfile n lam x = sSup {r : ℝ | r ∈ Set.Ioc 0 (1 / lam) ∧
      SpaceForm.cutoffArea n 0 lam r (Real.pi / 2) ≤ x} := by
  simp [lensInradiusProfile, hx.not_ge]

/-- The lens volume profile $\mathcal{F}(x)$ in $\mathbb{R}^n$: volume of a $\lambda$-convex lens
of inradius `lensInradiusProfile n lam x` for $x > 0$, and $0$ for $x \le 0$. -/
def lensVolumeProfile (n : ℕ) (lam x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else SpaceForm.cutoffVol n 0 lam (lensInradiusProfile n lam x) (Real.pi / 2)
theorem lensVolumeProfile_def (n : ℕ) (lam x : ℝ) :
    lensVolumeProfile n lam x = if x ≤ 0 then 0
      else SpaceForm.cutoffVol n 0 lam (lensInradiusProfile n lam x) (Real.pi / 2) := by rfl
@[simp] theorem lensVolumeProfile_of_nonpos {n : ℕ} {lam x : ℝ} (hx : x ≤ 0) :
    lensVolumeProfile n lam x = 0 := by simp [lensVolumeProfile, hx]
theorem lensVolumeProfile_of_pos {n : ℕ} {lam x : ℝ} (hx : 0 < x) : lensVolumeProfile n lam x =
    SpaceForm.cutoffVol n 0 lam (lensInradiusProfile n lam x) (Real.pi / 2) := by
  simp [lensVolumeProfile, hx.not_ge]

private lemma cutoffArea_zero_pi_div_two_pos {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioc 0 (1 / lam)) : 0 < SpaceForm.cutoffArea n 0 lam r (Real.pi / 2) := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
  have hL := Convex.isLambdaLens_euclideanLens hlam hr.1 hr.2 0 e₀
  have harea := Convex.euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL
  rw [Convex.inradius_euclideanLens (by omega) hlam hr.1 hr.2 0 e₀] at harea
  exact harea ▸ Convex.frontier_pos_of_isLambdaConvexBody hn hL.isLambdaConvexBody
/-- Evaluating `lensInradiusProfile` at the lens surface area at inradius $r$ recovers $r$. -/
theorem lensInradiusProfile_cutoffArea_eq {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioc 0 (1 / lam)) :
    lensInradiusProfile n lam (SpaceForm.cutoffArea n 0 lam r (Real.pi / 2)) = r := by
  rw [lensInradiusProfile_of_pos (cutoffArea_zero_pi_div_two_pos hn hlam hr)]
  have hstrict := Convex.strictMonoOn_cutoffArea_zero_pi_div_two hn hlam
  exact le_antisymm (csSup_le ⟨r, hr, le_rfl⟩ fun _ hs ↦ (hstrict.le_iff_le hs.1 hr).mp hs.2)
    (le_csSup ⟨1 / lam, fun _ hs ↦ hs.1.2⟩ ⟨hr, le_rfl⟩)
/-- On the boundary measure of a $\lambda$-convex lens, `lensInradiusProfile` equals inradius. -/
theorem lensInradiusProfile_of_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex.IsLambdaLens lam L) :
    lensInradiusProfile n lam (μHE[n - 1] (frontier L)).toReal = SpaceForm.inradius L := by
  obtain ⟨hr0, hr, -⟩ := Convex.exists_euclideanLens_of_isLambdaLens (by omega) hlam hL
  rw [Convex.euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL]
  exact lensInradiusProfile_cutoffArea_eq hn hlam ⟨hr0, hr⟩
/-- On the boundary measure of a $\lambda$-convex lens, `lensVolumeProfile` equals volume. -/
theorem lensVolumeProfile_of_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex.IsLambdaLens lam L) :
    lensVolumeProfile n lam (μHE[n - 1] (frontier L)).toReal = volume.real L := by
  have hx := Convex.frontier_pos_of_isLambdaConvexBody hn hL.isLambdaConvexBody
  rw [lensVolumeProfile_of_pos hx, lensInradiusProfile_of_isLambdaLens hn hlam hL,
    Convex.volume_real_isLambdaLens hn hlam hL]
/-- Closed-form planar formula for the lens inradius profile on $[0, 2\pi / \lambda]$. -/
theorem planar_lensInradiusProfile_eq {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Icc 0 (2 * Real.pi / lam)) :
    lensInradiusProfile 2 lam x = (1 / lam) * (1 - Real.cos (lam * x / 4)) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  · obtain ⟨L, hL, hp⟩ := Convex.exists_planar_isLambdaLens_with_perimeter hlam ⟨hx_pos, hx.2⟩
    rw [← hp, lensInradiusProfile_of_isLambdaLens (by decide) hlam hL,
      Convex.inradius_planar_isLambdaLens_eq hlam hL]
/-- Closed-form planar formula for the lens area profile on $[0, 2\pi / \lambda]$. -/
theorem planar_lensVolumeProfile_eq {lam x : ℝ} (hlam : 0 < lam)
    (hx : x ∈ Set.Icc 0 (2 * Real.pi / lam)) :
    lensVolumeProfile 2 lam x = (1 / lam ^ 2) * (lam * x / 2 - Real.sin (lam * x / 2)) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp
  · obtain ⟨L, hL, hp⟩ := Convex.exists_planar_isLambdaLens_with_perimeter hlam ⟨hx_pos, hx.2⟩
    rw [← hp, lensVolumeProfile_of_isLambdaLens (by decide) hlam hL,
      Convex.volume_real_planar_isLambdaLens_eq hlam hL]
/-- Every $\lambda$-convex body in $\mathbb{R}^n$ has strictly positive Euclidean volume. -/
theorem volume_real_pos_of_isLambdaConvexBody {n : ℕ} {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    0 < volume.real K :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hK.2.2.1).trans_le (measure_mono interior_subset)).ne'
    hK.1.measure_lt_top.ne
/-- Strict monotonicity of the planar lens inradius profile on $[0, 2\pi / \lambda]$. -/
theorem strictMonoOn_planar_lensInradiusProfile {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (lensInradiusProfile 2 lam) (Set.Icc 0 (2 * Real.pi / lam)) := by
  intro x hx y hy hxy
  obtain ⟨Ly, hLy, hpy⟩ :=
    Convex.exists_planar_isLambdaLens_with_perimeter hlam ⟨hx.1.trans_lt hxy, hy.2⟩
  rw [← hpy, lensInradiusProfile_of_isLambdaLens (by decide) hlam hLy]
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · exact (lensInradiusProfile_of_nonpos le_rfl).symm ▸
      Convex.inradius_pos_of_isLambdaConvexBody (by decide) hLy.isLambdaConvexBody
  · obtain ⟨Lx, hLx, hpx⟩ := Convex.exists_planar_isLambdaLens_with_perimeter hlam ⟨hx_pos, hx.2⟩
    rw [← hpx, lensInradiusProfile_of_isLambdaLens (by decide) hlam hLx]
    by_contra! hle
    linarith [hpx, hpy,
      (Convex.inradius_le_iff_frontier_le_of_isLambdaLens (by decide) hlam hLy hLx).mp hle]
/-- Strict monotonicity of the planar lens volume profile on $[0, 2\pi / \lambda]$. -/
theorem strictMonoOn_planar_lensVolumeProfile {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (lensVolumeProfile 2 lam) (Set.Icc 0 (2 * Real.pi / lam)) := by
  intro x hx y hy hxy
  obtain ⟨Ly, hLy, hpy⟩ :=
    Convex.exists_planar_isLambdaLens_with_perimeter hlam ⟨hx.1.trans_lt hxy, hy.2⟩
  rw [← hpy, lensVolumeProfile_of_isLambdaLens (by decide) hlam hLy]
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · exact (lensVolumeProfile_of_nonpos le_rfl).symm ▸
      volume_real_pos_of_isLambdaConvexBody hLy.isLambdaConvexBody
  · obtain ⟨Lx, hLx, hpx⟩ := Convex.exists_planar_isLambdaLens_with_perimeter hlam ⟨hx_pos, hx.2⟩
    rw [← hpx, lensVolumeProfile_of_isLambdaLens (by decide) hlam hLx]
    have h := strictMonoOn_planar_lensInradiusProfile hlam hx hy hxy
    rw [← hpx, ← hpy, lensInradiusProfile_of_isLambdaLens (by decide) hlam hLx,
      lensInradiusProfile_of_isLambdaLens (by decide) hlam hLy] at h
    exact (Convex.frontier_and_volume_lt_of_isLambdaLens_lt_inradius (by decide) hlam hLx hLy h).2
/-- Positivity of `lensInradiusProfile` at the boundary measure of a $\lambda$-convex body. -/
theorem lensInradiusProfile_pos_of_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    0 < lensInradiusProfile n lam (μHE[n - 1] (frontier K)).toReal := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter hn hlam hK
  rw [← hp, lensInradiusProfile_of_isLambdaLens hn hlam hL]
  exact Convex.inradius_pos_of_isLambdaConvexBody (by omega) hL.isLambdaConvexBody
/-- Positivity of `lensVolumeProfile` at the boundary measure of a $\lambda$-convex body. -/
theorem lensVolumeProfile_pos_of_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    0 < lensVolumeProfile n lam (μHE[n - 1] (frontier K)).toReal := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter hn hlam hK
  rw [← hp, lensVolumeProfile_of_isLambdaLens hn hlam hL]
  exact volume_real_pos_of_isLambdaConvexBody hL.isLambdaConvexBody

/-! ### 2. Lens Quotients, Scaling, Reverse Inradius Rigidity, and Blaschke Bounds -/

/-- The lens isoperimetric quotient $\mathcal{I}(K) = |K| / \mathcal{F}(|\partial K|)$. -/
def lensIsoperimetricQuotient {n : ℕ} (lam : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  volume.real K / lensVolumeProfile n lam (μHE[n - 1] (frontier K)).toReal
theorem lensIsoperimetricQuotient_def {n : ℕ} (lam : ℝ) :
    lensIsoperimetricQuotient (n := n) lam =
      fun K ↦ volume.real K / lensVolumeProfile n lam (μHE[n - 1] (frontier K)).toReal := by rfl
@[simp] theorem lensIsoperimetricQuotient_apply {n : ℕ} (lam : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : lensIsoperimetricQuotient lam K =
      volume.real K / lensVolumeProfile n lam (μHE[n - 1] (frontier K)).toReal := by rfl

/-- The lens inradius quotient $\mathrm{in}(K) = r(K) / \mathcal{G}(|\partial K|)$. -/
def lensInradiusQuotient {n : ℕ} (lam : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  SpaceForm.inradius K / lensInradiusProfile n lam (μHE[n - 1] (frontier K)).toReal
theorem lensInradiusQuotient_def {n : ℕ} (lam : ℝ) :
    lensInradiusQuotient (n := n) lam = fun K ↦
      SpaceForm.inradius K / lensInradiusProfile n lam (μHE[n - 1] (frontier K)).toReal := by rfl
@[simp] theorem lensInradiusQuotient_apply {n : ℕ} (lam : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : lensInradiusQuotient lam K =
      SpaceForm.inradius K / lensInradiusProfile n lam (μHE[n - 1] (frontier K)).toReal := by rfl

/-- Equal-perimeter ratio for `lensIsoperimetricQuotient` against a $\lambda$-convex lens. -/
theorem lensIsoperimetricQuotient_eq_div_of_same_perimeter {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex.IsLambdaLens lam L)
    (hperim : (μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal) :
    lensIsoperimetricQuotient lam K = volume.real K / volume.real L := by
  rw [lensIsoperimetricQuotient_apply, hperim, lensVolumeProfile_of_isLambdaLens hn hlam hL]
/-- Equal-perimeter ratio for `lensInradiusQuotient` against a $\lambda$-convex lens. -/
theorem lensInradiusQuotient_eq_div_of_same_perimeter {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex.IsLambdaLens lam L)
    (hperim : (μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal) :
    lensInradiusQuotient lam K = SpaceForm.inradius K / SpaceForm.inradius L := by
  rw [lensInradiusQuotient_apply, hperim, lensInradiusProfile_of_isLambdaLens hn hlam hL]
/-- Every $\lambda$-convex lens $L \subseteq \mathbb{R}^n$ satisfies $\mathcal{I}(L) = 1$. -/
theorem lensIsoperimetricQuotient_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex.IsLambdaLens lam L) :
    lensIsoperimetricQuotient lam L = 1 :=
  (lensIsoperimetricQuotient_eq_div_of_same_perimeter hn hlam hL rfl).trans
    (div_self (volume_real_pos_of_isLambdaConvexBody hL.isLambdaConvexBody).ne')
/-- Every $\lambda$-convex lens $L \subseteq \mathbb{R}^n$ satisfies $\mathrm{in}(L) = 1$. -/
theorem lensInradiusQuotient_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Convex.IsLambdaLens lam L) :
    lensInradiusQuotient lam L = 1 :=
  (lensInradiusQuotient_eq_div_of_same_perimeter hn hlam hL rfl).trans
    (div_self (Convex.inradius_pos_of_isLambdaConvexBody (by omega) hL.isLambdaConvexBody).ne')

private lemma frontier_image_isometryEquiv_toReal {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    (μHE[n - 1] (frontier (Φ '' K))).toReal = (μHE[n - 1] (frontier K)).toReal := by
  have hfr : Φ '' frontier K = frontier (Φ '' K) := Φ.toHomeomorph.image_frontier K
  rw [← hfr, Φ.isometry.euclideanHausdorffMeasure_image]
private lemma volume_real_image_isometryEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) : volume.real (Φ '' K) = volume.real K := by
  simp only [measureReal_def, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Φ.isometry.euclideanHausdorffMeasure_image]
/-- Euclidean isometry invariance of `lensIsoperimetricQuotient`. -/
theorem lensIsoperimetricQuotient_image_isometryEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    lensIsoperimetricQuotient lam (Φ '' K) = lensIsoperimetricQuotient lam K := by
  rw [lensIsoperimetricQuotient_apply, lensIsoperimetricQuotient_apply,
    volume_real_image_isometryEquiv, frontier_image_isometryEquiv_toReal]
/-- Euclidean isometry invariance of `lensInradiusQuotient`. -/
theorem lensInradiusQuotient_image_isometryEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    lensInradiusQuotient lam (Φ '' K) = lensInradiusQuotient lam K := by
  rw [lensInradiusQuotient_apply, lensInradiusQuotient_apply,
    SpaceForm.inradius_image_isometryEquiv, frontier_image_isometryEquiv_toReal]

private lemma euclideanHausdorffMeasure_toReal_smul_pos {n : ℕ} (d : ℕ) {c : ℝ} (hc : 0 < c)
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    (μHE[d] (c • s)).toReal = c ^ d * (μHE[d] s).toReal := by
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ d hc.ne' s, ENNReal.toReal_smul,
    NNReal.smul_def, NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg hc.le, smul_eq_mul]
private lemma frontier_toReal_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    (μHE[n - 1] (frontier (c • K))).toReal = c ^ (n - 1) * (μHE[n - 1] (frontier K)).toReal := by
  let H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := Homeomorph.smulOfNeZero c hc.ne'
  have himg : ∀ s : Set (EuclideanSpace ℝ (Fin n)), (H : _ → _) '' s = c • s := fun s ↦ by
    change (fun x ↦ c • x) '' s = c • s
    exact image_smul
  rw [← himg K, ← H.image_frontier, himg (frontier K),
    euclideanHausdorffMeasure_toReal_smul_pos (n - 1) hc]
private lemma volume_real_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (K : Set (EuclideanSpace ℝ (Fin n))) : volume.real (c • K) = c ^ n * volume.real K := by
  simp only [measureReal_def, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact euclideanHausdorffMeasure_toReal_smul_pos n hc K
/-- Positive homothety invariance of `lensIsoperimetricQuotient`. -/
theorem lensIsoperimetricQuotient_smul_pos {n : ℕ} (hn : 2 ≤ n) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    lensIsoperimetricQuotient (lam / c) (c • K) = lensIsoperimetricQuotient lam K := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter hn hlam hK
  have hpc : (μHE[n - 1] (frontier (c • K))).toReal = (μHE[n - 1] (frontier (c • L))).toReal := by
    rw [frontier_toReal_smul_pos hc K, frontier_toReal_smul_pos hc L, hp]
  rw [lensIsoperimetricQuotient_eq_div_of_same_perimeter hn (div_pos hlam hc)
      ((Convex.isLambdaLens_smul_pos hc).mpr hL) hpc,
    lensIsoperimetricQuotient_eq_div_of_same_perimeter hn hlam hL hp.symm,
    volume_real_smul_pos hc K, volume_real_smul_pos hc L,
    mul_div_mul_left _ _ (pow_ne_zero n hc.ne')]
/-- Positive homothety invariance of `lensInradiusQuotient`. -/
theorem lensInradiusQuotient_smul_pos {n : ℕ} (hn : 2 ≤ n) {lam c : ℝ} (hlam : 0 < lam)
    (hc : 0 < c) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    lensInradiusQuotient (lam / c) (c • K) = lensInradiusQuotient lam K := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter hn hlam hK
  have hpc : (μHE[n - 1] (frontier (c • K))).toReal = (μHE[n - 1] (frontier (c • L))).toReal := by
    rw [frontier_toReal_smul_pos hc K, frontier_toReal_smul_pos hc L, hp]
  rw [lensInradiusQuotient_eq_div_of_same_perimeter hn (div_pos hlam hc)
      ((Convex.isLambdaLens_smul_pos hc).mpr hL) hpc,
    lensInradiusQuotient_eq_div_of_same_perimeter hn hlam hL hp.symm,
    Convex.inradius_smul_pos hc K, Convex.inradius_smul_pos hc L, mul_div_mul_left _ _ hc.ne']

/-- **Reverse Inradius Inequality and Rigidity**: for every $\lambda$-convex body $K$,
$\mathrm{in}(K) \ge 1$, with equality iff $K$ is a $\lambda$-convex lens. -/
theorem reverse_inradius_quotient_ge_one {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    1 ≤ lensInradiusQuotient lam K ∧
      (lensInradiusQuotient lam K = 1 ↔ Convex.IsLambdaLens lam K) := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter hn hlam hK
  have hrL := Convex.inradius_pos_of_isLambdaConvexBody (by omega) hL.isLambdaConvexBody
  obtain ⟨hle, hrig⟩ := Convex.euclidean_reverse_inradius hn hlam hK hL hp.symm
  rw [lensInradiusQuotient_eq_div_of_same_perimeter hn hlam hL hp.symm]
  exact ⟨(one_le_div hrL).mpr hle, (div_eq_one_iff_eq hrL.ne').trans hrig⟩

private lemma frontier_nonempty_of_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    (frontier K).Nonempty := by
  by_contra hem
  have hpos := Convex.frontier_pos_of_isLambdaConvexBody hn hK
  simp [Set.not_nonempty_iff_eq_empty.mp hem] at hpos
/-- **Blaschke Rolling Ball Upper Bounds**: volume and boundary measure of a $\lambda$-convex body
in $\mathbb{R}^n$ are bounded above by those of the closed ball of radius $1 / \lambda$. -/
theorem volume_and_frontier_le_lambdaBall {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    volume.real K ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / lam)) ∧
      (μHE[n - 1] (frontier K)).toReal ≤ (μHE[n - 1]
        (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / lam)))).toReal := by
  obtain ⟨p, hp⟩ := frontier_nonempty_of_isLambdaConvexBody hn hK
  obtain ⟨z, -, hsub⟩ := hK.isGloballyLambdaConvex hn hlam p hp
  let Φ := IsometryEquiv.addLeft z
  have himg : Φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / lam) =
      Metric.closedBall z (1 / lam) := by
    ext x; simp [Φ, mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm]
  have hR_pos : 0 < 1 / lam := one_div_pos.mpr hlam
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1,
    fun h ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h⟩
  have hfin : μHE[n - 1] (frontier (Metric.closedBall z (1 / lam))) < ⊤ := by
    have hlt := (convex_ball z (1 / lam)).euclideanHausdorffMeasure_frontier_lt_top_of_isOpen
      isOpen_ball Metric.isBounded_ball
    rwa [finrank_euclideanSpace_fin, frontier_ball z hR_pos.ne',
      ← frontier_closedBall z hR_pos.ne'] at hlt
  have hfr_le :
      μHE[n - 1] (frontier K) ≤ μHE[n - 1] (frontier (Metric.closedBall z (1 / lam))) := by
    have hle := hK.2.1.euclideanHausdorffMeasure_frontier_le_of_subset
      (convex_closedBall z (1 / lam)) hK.2.2.1 Metric.isBounded_closedBall hsub
    rwa [finrank_euclideanSpace_fin] at hle
  refine ⟨(measureReal_mono hsub Metric.isBounded_closedBall.measure_lt_top.ne).trans_eq ?_,
    (ENNReal.toReal_mono hfin.ne hfr_le).trans_eq ?_⟩
  · rw [← himg, volume_real_image_isometryEquiv]
  · rw [← himg, frontier_image_isometryEquiv_toReal]
/-- Every planar $\lambda$-convex body ($\lambda > 0$) has perimeter in $(0, 2\pi / \lambda]$. -/
theorem planar_frontier_mem_Ioc_of_isLambdaConvexBody {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsLambdaConvexBody lam K) :
    (μHE[1] (frontier K)).toReal ∈ Set.Ioc 0 (2 * Real.pi / lam) := by
  obtain ⟨L, hL, hp⟩ := Convex.exists_isLambdaLens_same_perimeter (by decide) hlam hK
  exact hp ▸ Convex.frontier_planar_isLambdaLens_mem_Ioc hlam hL

/-! ### 3. Minkowski Characterization of Hausdorff Distance and Union of Pieces -/

private lemma subset_add_smul_unitClosedBall_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} {μ : ℝ} (hμ : 0 ≤ μ) :
    A ⊆ B + μ • Metric.closedBall (0 : E) 1 ↔ ∀ x ∈ A, ∃ y ∈ B, dist x y ≤ μ := by
  refine ⟨fun hsub x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases hsub hx with ⟨y, hy, _, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ]
    exact mul_le_of_le_one_right hμ (mem_closedBall_zero_iff.mp hu)
  · obtain ⟨y, hy, hxy⟩ := h x hx
    rcases hμ.eq_or_lt with rfl | hμ_pos
    · exact ⟨y, hy, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩,
        by simp [dist_le_zero.mp hxy]⟩
    · refine ⟨y, hy, μ • (μ⁻¹ • (x - y)), ⟨μ⁻¹ • (x - y), ?_, rfl⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le),
          inv_mul_le_iff₀ hμ_pos, mul_one, ← dist_eq_norm]; exact hxy
      · dsimp only; rw [smul_inv_smul₀ hμ_pos.ne', add_sub_cancel]
private lemma exists_dist_le_of_hausdorffDist_le {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L) (hLne : L.Nonempty) {μ : ℝ}
    (hd : Metric.hausdorffDist K L ≤ μ) : ∀ x ∈ K, ∃ y ∈ L, dist x y ≤ μ := fun x hx ↦ by
  have hfin :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hKne hLne hK.isBounded hL.isBounded
  obtain ⟨y, hyL, hdist⟩ := hL.exists_infDist_eq_dist hLne x
  exact ⟨y, hyL, hdist.symm.trans_le ((Metric.infDist_le_hausdorffDist_of_mem hx hfin).trans hd)⟩
/-- Minkowski sum characterization of `Metric.hausdorffDist K L ≤ μ` on nonempty compact sets. -/
theorem hausdorffDist_le_iff_subset_add_smul_closedBall {n : ℕ}
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty) {μ : ℝ} (hμ : 0 ≤ μ) :
    Metric.hausdorffDist K L ≤ μ ↔
      K ⊆ L + μ • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
        L ⊆ K + μ • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [subset_add_smul_unitClosedBall_iff hμ, subset_add_smul_unitClosedBall_iff hμ]
  exact ⟨fun hd ↦ ⟨exists_dist_le_of_hausdorffDist_le hK hKne hL hLne hd,
      exists_dist_le_of_hausdorffDist_le hL hLne hK hKne (Metric.hausdorffDist_comm.trans_le hd)⟩,
    fun ⟨h1, h2⟩ ↦ Metric.hausdorffDist_le_of_mem_dist hμ h1 h2⟩
/-- **Minkowski Characterization of Hausdorff Distance** on nonempty compact sets. -/
theorem hausdorffDist_isLeast_minkowski {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKne : K.Nonempty) (hL : IsCompact L) (hLne : L.Nonempty) :
    IsLeast {μ : ℝ | 0 ≤ μ ∧ K ⊆ L + μ • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      L ⊆ K + μ • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
      (Metric.hausdorffDist K L) :=
  ⟨⟨Metric.hausdorffDist_nonneg, (hausdorffDist_le_iff_subset_add_smul_closedBall hK hKne hL hLne
      Metric.hausdorffDist_nonneg).mp le_rfl⟩, fun _ ⟨hμ0, hsub⟩ ↦
    (hausdorffDist_le_iff_subset_add_smul_closedBall hK hKne hL hLne hμ0).mpr hsub⟩

private lemma infDist_biUnion_le_of_hausdorffDist {ι : Type*} {E : Type*} [PseudoMetricSpace E]
    (I : Finset ι) {Ω Ω' : ι → Set E} {δ : ℝ} (hΩ_ne : ∀ i ∈ I, (Ω i).Nonempty)
    (hΩ'_ne : ∀ i ∈ I, (Ω' i).Nonempty) (hΩ_bdd : ∀ i ∈ I, Bornology.IsBounded (Ω i))
    (hΩ'_bdd : ∀ i ∈ I, Bornology.IsBounded (Ω' i))
    (hd : ∀ i ∈ I, Metric.hausdorffDist (Ω i) (Ω' i) ≤ δ) :
    ∀ x ∈ ⋃ i ∈ I, Ω i, Metric.infDist x (⋃ i ∈ I, Ω' i) ≤ δ := fun x hx ↦ by
  rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hΩ_ne i hi) (hΩ'_ne i hi) (hΩ_bdd i hi) (hΩ'_bdd i hi)
  exact (Metric.infDist_le_infDist_of_subset (subset_biUnion_of_mem hi) (hΩ'_ne i hi)).trans
    ((Metric.infDist_le_hausdorffDist_of_mem hxi hfin).trans (hd i hi))
/-- **Hausdorff Distance from Pieces (indexed family)** for nonempty bounded pieces. -/
theorem hausdorffDist_biUnion_le {ι : Type*} {E : Type*} [PseudoMetricSpace E] (I : Finset ι)
    {Ω Ω' : ι → Set E} {δ : ℝ} (hδ : 0 ≤ δ) (hΩ_ne : ∀ i ∈ I, (Ω i).Nonempty)
    (hΩ'_ne : ∀ i ∈ I, (Ω' i).Nonempty) (hΩ_bdd : ∀ i ∈ I, Bornology.IsBounded (Ω i))
    (hΩ'_bdd : ∀ i ∈ I, Bornology.IsBounded (Ω' i))
    (hd : ∀ i ∈ I, Metric.hausdorffDist (Ω i) (Ω' i) ≤ δ) :
    Metric.hausdorffDist (⋃ i ∈ I, Ω i) (⋃ i ∈ I, Ω' i) ≤ δ :=
  Metric.hausdorffDist_le_of_infDist hδ
    (infDist_biUnion_le_of_hausdorffDist I hΩ_ne hΩ'_ne hΩ_bdd hΩ'_bdd hd)
    (infDist_biUnion_le_of_hausdorffDist I hΩ'_ne hΩ_ne hΩ'_bdd hΩ_bdd fun i hi ↦
      Metric.hausdorffDist_comm.trans_le (hd i hi))
/-- **Hausdorff Distance from Pieces (`Fin N` decomposition)** in $\mathbb{R}^n$. -/
theorem hausdorffDist_iUnion_fin_le {n N : ℕ} {Ω Ω' : Fin N → Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} (hδ : 0 ≤ δ) (hΩ_ne : ∀ i, (Ω i).Nonempty) (hΩ'_ne : ∀ i, (Ω' i).Nonempty)
    (hΩ_bdd : ∀ i, Bornology.IsBounded (Ω i)) (hΩ'_bdd : ∀ i, Bornology.IsBounded (Ω' i))
    (hd : ∀ i, Metric.hausdorffDist (Ω i) (Ω' i) ≤ δ) :
    Metric.hausdorffDist (⋃ i, Ω i) (⋃ i, Ω' i) ≤ δ := by
  simpa using hausdorffDist_biUnion_le Finset.univ hδ (fun i _ ↦ hΩ_ne i)
    (fun i _ ↦ hΩ'_ne i) (fun i _ ↦ hΩ_bdd i) (fun i _ ↦ hΩ'_bdd i) (fun i _ ↦ hd i)

/-! ### 4. Proximity of Planar Lenses and the Near-Disk Regime -/

private lemma arccos_one_sub_div_le {x x' ε : ℝ} (hx'0 : 0 < x') (hxx' : x' ≤ x) (hx1 : x ≤ 1)
    (hε : 0 ≤ ε) (hratio : x / x' ≤ 1 + ε) :
    Real.arccos (1 - x) / Real.arccos (1 - x') ≤ 1 + ε := by
  have hx'1 : x' ≤ 1 := hxx'.trans hx1
  have hθ_pos : 0 < Real.arccos (1 - x') := Real.arccos_pos.mpr (by linarith)
  rcases hxx'.eq_or_lt with rfl | hlt
  · rw [div_self hθ_pos.ne']; linarith
  · set g : ℝ → ℝ := fun t ↦ Real.arccos (1 - t)
    set g' : ℝ → ℝ := fun t ↦ 1 / Real.sqrt (2 * t - t ^ 2)
    have hg_cont : ContinuousOn g (Set.Icc x' x) :=
      (Real.continuous_arccos.comp (continuous_const.sub continuous_id)).continuousOn
    have hg_deriv : ∀ t ∈ Set.Ioo x' x, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hd := (Real.hasDerivAt_arccos (x := 1 - t) (by linarith [hx'0.trans ht.1, ht.2])
        (by linarith [hx'0.trans ht.1])).comp t ((hasDerivAt_id t).const_sub 1)
      rwa [show -(1 / Real.sqrt (1 - (1 - t) ^ 2)) * -1 = g' t by
        dsimp only [g']; rw [show 1 - (1 - t) ^ 2 = 2 * t - t ^ 2 by ring]; ring] at hd
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
    have hrad_pos : 0 < 2 * x' - x' ^ 2 := by nlinarith
    have hrad_le : 2 * x' - x' ^ 2 ≤ 2 * c - c ^ 2 := by
      nlinarith [hc_mem.2.le.trans hx1,
        mul_nonneg (sub_nonneg.mpr hc_mem.1.le) (show 0 ≤ 2 - c - x' by linarith [hc_mem.2])]
    have hslope_le : (g x - g x') / (x - x') ≤ 1 / Real.sqrt (2 * x' - x' ^ 2) :=
      hc_eq ▸ one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos) (Real.sqrt_le_sqrt hrad_le)
    have hdiff_le : (g x - g x') * Real.sqrt (2 * x' - x' ^ 2) ≤ x - x' := by
      have h1 := mul_le_mul_of_nonneg_right hslope_le (sub_pos.mpr hlt).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne', one_div_mul_eq_div] at h1
      exact (le_div_iff₀ (Real.sqrt_pos.mpr hrad_pos)).mp h1
    have hxx'_eps : x - x' ≤ ε * x' := by linarith [(div_le_iff₀ hx'0).mp hratio]
    set θ := g x'
    set u := θ / 2
    have hu_pos : 0 < u := half_pos hθ_pos
    have hu_le : u ≤ Real.pi / 4 := by
      dsimp only [u, θ, g]; linarith [Real.arccos_le_pi_div_two.mpr (show 0 ≤ 1 - x' by linarith)]
    have h2u : θ = 2 * u := by dsimp only [u]; ring
    have hx'_eq : x' = 2 * Real.sin u ^ 2 := by
      have h1 : Real.cos (2 * u) = 1 - x' := h2u ▸ Real.cos_arccos (by linarith) (by linarith)
      linarith [h1, Real.cos_two_mul u, Real.cos_sq' u]
    have hsin_2u : Real.sqrt (2 * x' - x' ^ 2) = 2 * Real.sin u * Real.cos u := by
      rw [← Real.sin_two_mul, ← h2u, Real.sin_arccos]; congr 1; ring
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos u := Real.cos_pi_div_three ▸
      Real.strictAntiOn_cos.antitoneOn ⟨hu_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hsin_nn : 0 ≤ Real.sin u :=
      (Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])).le
    have hkey : x' ≤ θ * Real.sqrt (2 * x' - x' ^ 2) := by
      rw [hsin_2u, hx'_eq, h2u]
      have hle : Real.sin u ≤ 2 * u * Real.cos u := (Real.sin_le hu_pos.le).trans (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left hle hsin_nn]
    have hmul := hdiff_le.trans (hxx'_eps.trans (mul_le_mul_of_nonneg_left hkey hε))
    rw [← mul_assoc] at hmul
    exact (div_le_iff₀ hθ_pos).mpr
      (by linarith [le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hrad_pos)])
/-- Explicit planar lens proximity bound ($T = 1$, $\lambda > 0$, $\varepsilon \ge 0$). -/
theorem proximity_of_lenses_explicit {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    {L L' : Set (EuclideanSpace ℝ (Fin 2))} (hL : Convex.IsLambdaLens lam L)
    (hL' : Convex.IsLambdaLens lam L') (hlo : 1 ≤ SpaceForm.inradius L / SpaceForm.inradius L')
    (hhi : SpaceForm.inradius L / SpaceForm.inradius L' ≤ 1 + ε) :
    1 ≤ (μHE[1] (frontier L)).toReal / (μHE[1] (frontier L')).toReal ∧
      (μHE[1] (frontier L)).toReal / (μHE[1] (frontier L')).toReal ≤ 1 + ε := by
  have hrL' := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hL'.isLambdaConvexBody
  have hrL_le :=
    Convex.inradius_le_one_div_of_isLambdaConvexBody (by decide) hlam hL.isLambdaConvexBody
  have hperim_pos := Convex.frontier_pos_of_isLambdaConvexBody (by decide) hL'.isLambdaConvexBody
  have hinr_le : SpaceForm.inradius L' ≤ SpaceForm.inradius L := (one_le_div hrL').mp hlo
  refine ⟨(one_le_div hperim_pos).mpr
    ((Convex.inradius_le_iff_frontier_le_of_isLambdaLens (by decide) hlam hL' hL).mp hinr_le), ?_⟩
  rw [Convex.frontier_planar_isLambdaLens_eq hlam hL,
    Convex.frontier_planar_isLambdaLens_eq hlam hL',
    mul_div_mul_left _ _ (div_ne_zero four_ne_zero hlam.ne')]
  have hx1 : lam * SpaceForm.inradius L ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hrL_le hlam.le; rwa [mul_one_div_cancel hlam.ne'] at this
  exact arccos_one_sub_div_le (mul_pos hlam hrL') (mul_le_mul_of_nonneg_left hinr_le hlam.le)
    hx1 hε (by rwa [mul_div_mul_left _ _ hlam.ne'])
/-- **Proximity of Lenses**: relative inradius proximity implies relative perimeter proximity. -/
theorem proximity_of_lenses :
    ∃ ε₀ > 0, ∃ T ≥ (1 : ℝ), ∀ ε ∈ Set.Ioc 0 ε₀, ∀ L L' : Set (EuclideanSpace ℝ (Fin 2)),
      Convex.IsLambdaLens 1 L → Convex.IsLambdaLens 1 L' →
      1 ≤ SpaceForm.inradius L / SpaceForm.inradius L' →
      SpaceForm.inradius L / SpaceForm.inradius L' ≤ 1 + ε →
      1 ≤ (μHE[1] (frontier L)).toReal / (μHE[1] (frontier L')).toReal ∧
        (μHE[1] (frontier L)).toReal / (μHE[1] (frontier L')).toReal ≤ 1 + T * ε :=
  ⟨1, zero_lt_one, 1, le_rfl, fun _ hε _ _ hL hL' hlo hhi ↦ by
    simpa only [one_mul] using proximity_of_lenses_explicit zero_lt_one hε.1.le hL hL' hlo hhi⟩

private lemma dist_centers_le_sub_of_closedBall_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {o z₁ : E} {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.closedBall o r ⊆ Metric.closedBall z₁ R) : dist o z₁ ≤ R - r := by
  by_cases hoz : o = z₁
  · subst hoz; rw [dist_self]; linarith
  · let u : E := ‖o - z₁‖⁻¹ • (o - z₁)
    have hnorm_pos : 0 < ‖o - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hoz)
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hy_R : dist (o + r • u) z₁ ≤ R := mem_closedBall.mp (hsub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0.le, hu_norm, mul_one]))
    rw [dist_eq_norm, show o + r • u - z₁ = (‖o - z₁‖ + r) • u by
      dsimp only [u]; rw [add_smul, smul_inv_smul₀ hnorm_pos.ne']; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one] at hy_R
    rw [dist_eq_norm]; linarith
/-- Radial clamping Hausdorff bound when $\overline{B}(o, r) \subseteq K \subseteq B(z_1, R)$. -/
theorem hausdorffDist_closedBall_le_two_mul_sub {n : ℕ} {o z₁ : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {r R : ℝ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hball : Metric.closedBall o r ⊆ K) (houter : K ⊆ Metric.closedBall z₁ R) :
    Metric.hausdorffDist K (Metric.closedBall z₁ R) ≤ 2 * (R - r) := by
  have hd_zo : dist z₁ o ≤ R - r := by
    rw [dist_comm]; exact dist_centers_le_sub_of_closedBall_subset hr0 hrR (hball.trans houter)
  refine Metric.hausdorffDist_le_of_mem_dist (by linarith)
    (fun x hx ↦ ⟨x, houter hx, by simp; linarith⟩) (fun x hx ↦ ?_)
  by_cases hxo : dist x o ≤ r
  · exact ⟨x, hball (mem_closedBall.mpr hxo), by simp; linarith⟩
  · push Not at hxo
    have hnorm_pos : 0 < ‖x - o‖ := hr0.trans (dist_eq_norm x o ▸ hxo)
    let y : EuclideanSpace ℝ (Fin n) := o + (r / ‖x - o‖) • (x - o)
    have hy_ball : y ∈ Metric.closedBall o r := by
      rw [mem_closedBall, dist_eq_norm, show y - o = (r / ‖x - o‖) • (x - o) by simp [y],
        norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le hnorm_pos.le),
        div_mul_cancel₀ r hnorm_pos.ne']
    have h1_nn : 0 ≤ 1 - r / ‖x - o‖ :=
      sub_nonneg.mpr ((div_le_one hnorm_pos).mpr (dist_eq_norm x o ▸ hxo).le)
    have hdist_xy : dist x y = dist x o - r := by
      rw [dist_eq_norm, show x - y = (1 - r / ‖x - o‖) • (x - o) by
        dsimp only [y]; rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg h1_nn,
        sub_mul, one_mul, div_mul_cancel₀ r hnorm_pos.ne', ← dist_eq_norm]
    exact ⟨y, hball hy_ball, by linarith [dist_triangle x z₁ o, mem_closedBall.mp hx]⟩
/-- Unique supporting $\lambda$-ball at an inball contact $p \in \partial K \cap S(o, r)$. -/
theorem unique_supporting_lambdaBall_at_inscribed_contact {n : ℕ} (hn : 2 ≤ n) {lam r : ℝ}
    (hlam : 0 < lam) (hr0 : 0 < r) (hr_le : r ≤ 1 / lam) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex.IsLambdaConvexBody lam K) {o p : EuclideanSpace ℝ (Fin n)}
    (hball : Metric.closedBall o r ⊆ K) (hp_fr : p ∈ frontier K)
    (hp_sph : p ∈ Metric.sphere o r) :
    K ⊆ Metric.closedBall (o - ((1 / lam - r) / r) • (p - o)) (1 / lam) := by
  obtain ⟨z, hpz, hsub⟩ := hK.isGloballyLambdaConvex hn hlam p hp_fr
  have hd_oz := dist_centers_le_sub_of_closedBall_subset hr0 hr_le (hball.trans hsub)
  set v := p - o
  set w := o - z
  have hv : ‖v‖ = r := by simpa [v, mem_sphere, dist_eq_norm] using hp_sph
  have hw : ‖w‖ ≤ 1 / lam - r := by simpa [w, dist_eq_norm] using hd_oz
  have hvw : ‖v + w‖ = 1 / lam := by
    rw [show v + w = p - z by dsimp only [v, w]; abel]; simpa [mem_sphere, dist_eq_norm] using hpz
  have hinner_le : ⟪v, w⟫ ≤ r * (1 / lam - r) :=
    (real_inner_le_norm v w).trans (by rw [hv]; exact mul_le_mul_of_nonneg_left hw hr0.le)
  have hsum_sq : r ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2 = (1 / lam) ^ 2 := by
    rw [← hv, ← norm_add_sq_real, hvw]
  have hdiff_zero : ‖w - ((1 / lam - r) / r) • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v w, norm_smul,
      Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hr_le) hr0.le), hv,
      div_mul_cancel₀ _ hr0.ne', show ⟪v, w⟫ = r * (1 / lam - r) by nlinarith [norm_nonneg w],
      show ‖w‖ ^ 2 = (1 / lam - r) ^ 2 by nlinarith [norm_nonneg w]]
    field_simp [hr0.ne']; ring
  have hw_eq : w = ((1 / lam - r) / r) • v :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))
  rwa [← show z = o - ((1 / lam - r) / r) • (p - o) by
    rw [← show o - w = z by dsimp only [w]; abel, hw_eq]]
/-- Every $\lambda$-convex body lies in a $\lambda$-ball within distance $2(1/\lambda - r(K))$. -/
theorem hausdorffDist_closedBall_le_two_sub_inradius {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex.IsLambdaConvexBody lam K) :
    ∃ z₁ : EuclideanSpace ℝ (Fin n), K ⊆ Metric.closedBall z₁ (1 / lam) ∧
      Metric.hausdorffDist K (Metric.closedBall z₁ (1 / lam)) ≤
        2 * (1 / lam - SpaceForm.inradius K) := by
  obtain ⟨hr0, o, -, hball⟩ := Convex.exists_inscribed_ball_euclidean (by omega) hK.1 hK.2.2.1
  obtain ⟨p, hp⟩ := frontier_nonempty_of_isLambdaConvexBody hn hK
  obtain ⟨z₁, -, houter⟩ := hK.isGloballyLambdaConvex hn hlam p hp
  exact ⟨z₁, houter, hausdorffDist_closedBall_le_two_mul_sub hr0
    (Convex.inradius_le_one_div_of_isLambdaConvexBody hn hlam hK) hball houter⟩
/-- Near-disk Hausdorff proximity via a shared containing unit ball $\overline{B}(z_1, 1)$. -/
theorem hausdorffDist_le_four_sqrt_of_common_ball {n : ℕ} {o z₁ : EuclideanSpace ℝ (Fin n)}
    {K L : Set (EuclideanSpace ℝ (Fin n))} {r ε' : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hge : 1 - Real.sqrt ε' ≤ r) (hballK : Metric.closedBall o r ⊆ K)
    (hballL : Metric.closedBall o r ⊆ L) (houterK : K ⊆ Metric.closedBall z₁ 1)
    (houterL : L ⊆ Metric.closedBall z₁ 1) :
    Metric.hausdorffDist K (Metric.closedBall z₁ 1) ≤ 2 * Real.sqrt ε' ∧
      Metric.hausdorffDist L (Metric.closedBall z₁ 1) ≤ 2 * Real.sqrt ε' ∧
      Metric.hausdorffDist K L ≤ 4 * Real.sqrt ε' := by
  have hdK : Metric.hausdorffDist K (Metric.closedBall z₁ 1) ≤ 2 * Real.sqrt ε' :=
    (hausdorffDist_closedBall_le_two_mul_sub hr0 hr1 hballK houterK).trans (by linarith)
  have hdL : Metric.hausdorffDist L (Metric.closedBall z₁ 1) ≤ 2 * Real.sqrt ε' :=
    (hausdorffDist_closedBall_le_two_mul_sub hr0 hr1 hballL houterL).trans (by linarith)
  have hfin : Metric.hausdorffEDist K (Metric.closedBall z₁ 1) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨o, hballK (Metric.mem_closedBall_self hr0.le)⟩ ⟨z₁, Metric.mem_closedBall_self zero_le_one⟩
      (Metric.isBounded_closedBall.subset houterK) Metric.isBounded_closedBall
  have htri := Metric.hausdorffDist_triangle (u := L) hfin
  rw [Metric.hausdorffDist_comm (s := Metric.closedBall z₁ 1)] at htri
  exact ⟨hdK, hdL, by linarith⟩
/-- **Near-Disk Regime Hausdorff Bound** for a $1$-convex body and lens with shared contact. -/
theorem hausdorffDist_le_four_sqrt_of_inradius_ge {K L : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsLambdaConvexBody 1 K) (hL : Convex.IsLambdaLens 1 L)
    {o p : EuclideanSpace ℝ (Fin 2)} {ε' : ℝ} (hge : 1 - Real.sqrt ε' ≤ SpaceForm.inradius K)
    (hballK : Metric.closedBall o (SpaceForm.inradius K) ⊆ K)
    (hballL : Metric.closedBall o (SpaceForm.inradius K) ⊆ L) (hpK : p ∈ frontier K)
    (hpL : p ∈ frontier L) (hp_sph : p ∈ Metric.sphere o (SpaceForm.inradius K)) :
    Metric.hausdorffDist K L ≤ 4 * Real.sqrt ε' := by
  have hr0 := Convex.inradius_pos_of_isLambdaConvexBody (by decide) hK
  have hr_le := Convex.inradius_le_one_div_of_isLambdaConvexBody (by decide) zero_lt_one hK
  have houterK := unique_supporting_lambdaBall_at_inscribed_contact (by decide) zero_lt_one hr0
    hr_le hK hballK hpK hp_sph
  have houterL := unique_supporting_lambdaBall_at_inscribed_contact (by decide) zero_lt_one hr0
    hr_le hL.isLambdaConvexBody hballL hpL hp_sph
  rw [one_div_one] at hr_le houterK houterL
  exact (hausdorffDist_le_four_sqrt_of_common_ball
    hr0 hr_le hge hballK hballL houterK houterL).2.2

/-- Non-vacuity witness instantiating the lens quotients and strict reverse inradius bound. -/
theorem planar_lens_quotient_witness :
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let L : Set (EuclideanSpace ℝ (Fin 2)) := Convex.euclideanLens 1 0 e₀ (1 / 2)
    Convex.IsLambdaLens 1 L ∧ lensIsoperimetricQuotient 1 L = 1 ∧ lensInradiusQuotient 1 L = 1 ∧
      ∃ K : Set (EuclideanSpace ℝ (Fin 2)), Convex.IsLambdaConvexBody 1 K ∧
        ¬ Convex.IsLambdaLens 1 K ∧ 1 < lensInradiusQuotient 1 K := by
  intro e₀ L
  have hL : Convex.IsLambdaLens 1 L :=
    Convex.isLambdaLens_euclideanLens zero_lt_one (by norm_num) (by norm_num) 0 e₀
  obtain ⟨hK, hnot, -⟩ := Convex.isLambdaConvexBody_not_isLambdaLens_witness
  obtain ⟨hle, hrig⟩ := reverse_inradius_quotient_ge_one (by decide) zero_lt_one hK
  exact ⟨hL, lensIsoperimetricQuotient_isLambdaLens (by decide) zero_lt_one hL,
    lensInradiusQuotient_isLambdaLens (by decide) zero_lt_one hL, Metric.closedBall 0 (1 / 2),
    hK, hnot, lt_of_le_of_ne hle (fun heq ↦ hnot (hrig.mp heq.symm))⟩

end Papers.arxiv_2410_06096
