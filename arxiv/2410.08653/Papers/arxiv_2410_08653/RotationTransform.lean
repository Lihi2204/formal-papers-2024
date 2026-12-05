module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.ConstrainedDynamics
public import Papers.arxiv_2410_08653.CylinderTransform
public import Papers.arxiv_2410_08653.LevelBandGeometry
public import Papers.arxiv_2410_08653.OscillationIntegral
public import Papers.arxiv_2410_08653.GainLoseLemma

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Rotation Coordinate Transformations and Energy Gain/Loss Theorem (Section 7.3 & Theorem 5)

Formalizes the supercritical rotation domains $\mathcal{U}^\pm$, cylindrical diffeomorphisms
$T^\pm : \mathcal{U}^\pm \to \mathcal{V}$ (`eq:T2`), transformed constrained vector field
$(f_r, f_\theta)$, first-order drift derivative $\partial_I (f_r / f_\theta)|_{I=0} = b(r, \theta)$,
Theorem 5 (`thm:acrobot-rotations`, `acrobot_rotations_energy`), and a joint non-vacuity witness on
`unitAcrobot` for Moran-MacDonald, Maggiore, and Wang, *From gymnastics to virtual nonholonomic
constraints: energy injection, dissipation, and regulation for the acrobot* (`arXiv:2410.08653v1`).

## Main declarations

* `rotRLow`, `rotDomain`, `energyGt_Rbar_subset_rotDomain_union`,
  `energyBand_subset_rotDomain_union`: supercritical radial threshold
  $\underline{r} = \sqrt{60 m^2 g l^3} = \sqrt{10 m l^2 \bar{R}}$ and signed open domains
  $\mathcal{U}^\pm = E_{> \bar{R}} \cap \{ \pm p_u > 0 \}$.
* `rotAngleSign`, `rotChartDiffeo`, `rotInverseLift`, `rotChartDiffeo_energyLevel_image`:
  smooth diffeomorphisms $T^\pm : \mathcal{U}^\pm \to ]\underline{r}, \infty[ \times \mathbb{S}^1$
  (`eq:T2`) mapping energy levels $E_R$ to constant-radius circles $r = \sqrt{10 m l^2 R}$.
* `frRot`, `fθRot`, `transformsConstrainedDynamics_rot`, `frRot_I_zero`, `fθRot_I_zero`,
  `fθRot_I_zero_pos`, `deriv_frRot_div_fθRot_zero`: transformed constrained dynamics and exact
  first-order drift $\partial_I (f_r / f_\theta)|_{I=0} = b(r, \theta)$.
* `acrobot_rotations_energy`: Theorem 5 (`thm:acrobot-rotations`).
* `rotation_energy_nonvacuous`: joint non-vacuity witness on `unitAcrobot` with $\bar{q}_a = 1$.

## Source correspondence

* `main.tex`:
  - `\label{eq:T2}` (Section 7.3, lines 1600–1620): `rotRLow`, `rotDomain`, `rotChartDiffeo`,
    `rotInverseLift`, `rotChartDiffeo_energyLevel_image`.
  - Section 7.3 (lines 1622–1637): `frRot`, `fθRot`, `transformsConstrainedDynamics_rot`,
    `frRot_I_zero`, `fθRot_I_zero`, `deriv_frRot_div_fθRot_zero`.
  - `\label{thm:acrobot-rotations}` (lines 882–893): `acrobot_rotations_energy`.

All proofs use standard Lean axioms. Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

local instance instRTTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Supercritical Radial Threshold and Signed Rotation Domains -/

/-- Supercritical radial lower bound $\underline{r} = \sqrt{60 m^2 g l^3} = \sqrt{10 m l^2 \bar{R}}$
for the rotation cylindrical charts (`main.tex:1600`). -/
noncomputable def rotRLow (P : Acrobot) : ℝ :=
  Real.sqrt (60 * P.m ^ 2 * P.g * P.l ^ 3)

theorem rotRLow_def :
    rotRLow = fun P : Acrobot ↦ Real.sqrt (60 * P.m ^ 2 * P.g * P.l ^ 3) := by
  rfl

@[simp]
theorem rotRLow_apply (P : Acrobot) :
    rotRLow P = Real.sqrt (60 * P.m ^ 2 * P.g * P.l ^ 3) := by
  rfl

theorem rotRLow_pos (P : Acrobot) : 0 < rotRLow P := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  rw [rotRLow_apply]
  exact Real.sqrt_pos.mpr (by positivity)

theorem rotRLow_sq (P : Acrobot) : rotRLow P ^ 2 = 60 * P.m ^ 2 * P.g * P.l ^ 3 := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  rw [rotRLow_apply, Real.sq_sqrt (by positivity)]

theorem rotRLow_eq_sqrt_Rbar (P : Acrobot) :
    rotRLow P = Real.sqrt (10 * P.m * P.l ^ 2 * Rbar P) := by
  rw [rotRLow_apply, Rbar_apply]
  congr 1
  ring

/-- Signed open rotation domain $\mathcal{U}^\sigma = \{x \in E_{> \bar{R}} \mid \sigma p_u > 0\}$,
giving $\mathcal{U}^+$ at $\sigma = 1$ and $\mathcal{U}^-$ at $\sigma = -1$ (`main.tex:1600`). -/
def rotDomain (P : Acrobot) (σ : ℝ) : TopologicalSpace.Opens TorsoPhase where
  carrier := {x : TorsoPhase | Rbar P < nominalEnergy P x ∧ 0 < σ * x.2}
  is_open' :=
    (isOpen_Ioi.preimage (continuous_nominalEnergy P)).inter
      (isOpen_Ioi.preimage (continuous_const.mul continuous_snd))

theorem rotDomain_def (P : Acrobot) (σ : ℝ) :
    (rotDomain P σ : Set TorsoPhase) =
      {x : TorsoPhase | Rbar P < nominalEnergy P x ∧ 0 < σ * x.2} := by
  rfl

@[simp]
theorem mem_rotDomain_iff {P : Acrobot} {σ : ℝ} {x : TorsoPhase} :
    x ∈ rotDomain P σ ↔ Rbar P < nominalEnergy P x ∧ 0 < σ * x.2 := by
  rfl

/-- The supercritical energy region $E_{> \bar{R}}$ is covered by $\mathcal{U}^+ \cup \mathcal{U}^-$
(`main.tex:1637`). -/
theorem energyGt_Rbar_subset_rotDomain_union (P : Acrobot) :
    energyGt P (Rbar P) ⊆
      (rotDomain P 1 : Set TorsoPhase) ∪ (rotDomain P (-1) : Set TorsoPhase) := by
  intro x hx
  have hE : Rbar P < nominalEnergy P x := mem_energyGt_iff.mp hx
  have hp_ne : x.2 ≠ 0 := by
    intro hp0
    have hm := P.hm; have hl := P.hl; have hg := P.hg
    have hc : -1 ≤ angleCos x.1 := (abs_le.mp (abs_angleCos_le_one x.1)).1
    rw [nominalEnergy_apply, hp0, zero_pow two_ne_zero, zero_div, zero_add, Rbar_apply] at hE
    nlinarith [mul_pos (mul_pos hm hg) hl]
  rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
  · right
    exact ⟨hE, by linarith⟩
  · left
    exact ⟨hE, by linarith⟩

/-- Every supercritical energy band $E_{[R_1, R_2]}$ with $\bar{R} < R_1$ is covered by
$\mathcal{U}^+ \cup \mathcal{U}^-$. -/
theorem energyBand_subset_rotDomain_union (P : Acrobot) {R₁ R₂ : ℝ} (hR₁ : Rbar P < R₁) :
    energyBand P R₁ R₂ ⊆
      (rotDomain P 1 : Set TorsoPhase) ∪ (rotDomain P (-1) : Set TorsoPhase) := by
  intro x hx
  exact energyGt_Rbar_subset_rotDomain_union P
    (mem_energyGt_iff.mpr (hR₁.trans_le (mem_energyBand_iff.mp hx).1))

/-! ### 2. Signed Rotation Cylindrical Charts (`eq:T2`) -/

/-- Sign action on $\mathbb{S}^1 = \mathbb{R} / 2\pi\mathbb{Z}$ sending $q \mapsto q$ when
$\sigma \ge 0$ and $q \mapsto -q$ when $\sigma < 0$. -/
noncomputable def rotAngleSign (σ : ℝ) (q : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi) :=
  if 0 ≤ σ then q else -q

theorem rotAngleSign_def (σ : ℝ) :
    rotAngleSign σ = fun q : AddCircle (2 * Real.pi) ↦ if 0 ≤ σ then q else -q := by
  rfl

@[simp]
theorem rotAngleSign_apply (σ : ℝ) (q : AddCircle (2 * Real.pi)) :
    rotAngleSign σ q = if 0 ≤ σ then q else -q := by
  rfl

theorem rotAngleSign_involutive (σ : ℝ) (q : AddCircle (2 * Real.pi)) :
    rotAngleSign σ (rotAngleSign σ q) = q := by
  rw [rotAngleSign_apply, rotAngleSign_apply]
  split_ifs <;> simp

theorem angleCos_rotAngleSign (σ : ℝ) (q : AddCircle (2 * Real.pi)) :
    angleCos (rotAngleSign σ q) = angleCos q := by
  rw [rotAngleSign_apply]
  split_ifs
  · rfl
  · rw [angleCos_apply, angleCos_apply]
    exact Real.Angle.cos_neg q

theorem rotAngleSign_coe {σ : ℝ} (hσ : σ ^ 2 = 1) (t : ℝ) :
    rotAngleSign σ (t : AddCircle (2 * Real.pi)) = ((σ * t : ℝ) : AddCircle (2 * Real.pi)) := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp [rotAngleSign_apply]
  · simp only [rotAngleSign_apply, show ¬ ((0 : ℝ) ≤ -1) by norm_num, ↓reduceIte, neg_one_mul]
    exact (Real.Angle.coe_neg t).symm

private lemma contMDiff_angleCos : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ angleCos := by
  intro θ₀
  have hmem : θ₀ ∈ (chartAt ℝ θ₀).source := mem_chart_source ℝ θ₀
  have hev : angleCos =ᶠ[𝓝 θ₀] fun θ ↦ Real.cos (extChartAt 𝓘(ℝ) θ₀ θ) := by
    filter_upwards [(chartAt ℝ θ₀).open_source.mem_nhds hmem] with θ hθ
    have hθ_ext : θ ∈ (extChartAt 𝓘(ℝ) θ₀).source := by simpa [extChartAt_source] using hθ
    conv_lhs => rw [← AddCircle.coe_extChartAt_apply θ₀ hθ_ext]
    exact angleCos_coe _
  exact ((Real.contDiff_cos.contMDiff.contMDiffAt.comp θ₀
    (contMDiffAt_extChartAt' (n := ∞) hmem)).congr_of_eventuallyEq hev)

private lemma contMDiff_addCircle_neg :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun θ : AddCircle (2 * Real.pi) ↦ -θ) := by
  intro θ₀
  have hmem : θ₀ ∈ (chartAt ℝ θ₀).source := mem_chart_source ℝ θ₀
  have hev : (fun θ : AddCircle (2 * Real.pi) ↦ -θ) =ᶠ[𝓝 θ₀]
      fun θ ↦ ((-extChartAt 𝓘(ℝ) θ₀ θ : ℝ) : AddCircle (2 * Real.pi)) := by
    filter_upwards [(chartAt ℝ θ₀).open_source.mem_nhds hmem] with θ hθ
    have hθ_ext : θ ∈ (extChartAt 𝓘(ℝ) θ₀).source := by simpa [extChartAt_source] using hθ
    conv_lhs => rw [← AddCircle.coe_extChartAt_apply θ₀ hθ_ext]
    exact (Real.Angle.coe_neg _).symm
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun θ : AddCircle (2 * Real.pi) ↦ ((-extChartAt 𝓘(ℝ) θ₀ θ : ℝ) : AddCircle (2 * Real.pi)))
      θ₀ :=
    (AddCircle.contMDiff_coe (2 * Real.pi) ∞).contMDiffAt.comp θ₀
      (contDiff_neg.contMDiff.contMDiffAt.comp θ₀ (contMDiffAt_extChartAt' (n := ∞) hmem))
  exact hcomp.congr_of_eventuallyEq hev

private lemma contMDiff_rotAngleSign (σ : ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (rotAngleSign σ) := by
  by_cases h : 0 ≤ σ
  · have heq : rotAngleSign σ = id := by funext q; simp [rotAngleSign_apply, h]
    rw [heq]; exact contMDiff_id
  · have heq : rotAngleSign σ = fun q ↦ -q := by funext q; simp [rotAngleSign_apply, h]
    rw [heq]; exact contMDiff_addCircle_neg

private lemma rotRadFwd_eq_ten_mul_energy (P : Acrobot) (x : TorsoPhase) :
    x.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos x.1) =
      10 * P.m * P.l ^ 2 * nominalEnergy P x := by
  have hm := P.hm.ne'; have hl := P.hl.ne'
  rw [nominalEnergy_apply]
  field_simp [hm, hl]
  ring

private lemma rotRadFwd_gt_sq (P : Acrobot) {x : TorsoPhase} (hE : Rbar P < nominalEnergy P x) :
    rotRLow P ^ 2 < x.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos x.1) := by
  have hm := P.hm; have hl := P.hl
  rw [rotRadFwd_eq_ten_mul_energy, rotRLow_sq]
  have hR : 10 * P.m * P.l ^ 2 * Rbar P = 60 * P.m ^ 2 * P.g * P.l ^ 3 := by
    rw [Rbar_apply]; ring
  rw [← hR]
  exact mul_lt_mul_of_pos_left hE (by positivity)

private lemma rotRadInv_pos (P : Acrobot) {r : ℝ} (hr : rotRLow P < r)
    (θ : AddCircle (2 * Real.pi)) :
    0 < r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos θ) := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have hr_sq : 60 * P.m ^ 2 * P.g * P.l ^ 3 < r ^ 2 := by
    rw [← rotRLow_sq]
    exact sq_lt_sq₀ (rotRLow_pos P).le ((rotRLow_pos P).trans hr).le |>.mpr hr
  have hc : -1 ≤ angleCos θ := (abs_le.mp (abs_angleCos_le_one θ)).1
  have hM : 0 < P.m ^ 2 * P.g * P.l ^ 3 := by positivity
  nlinarith

private lemma rotRadInv_real_pos (P : Acrobot) {r : ℝ} (hr : rotRLow P < r) (θ : ℝ) :
    0 < r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ) := by
  simpa only [angleCos_coe] using rotRadInv_pos P hr (θ : AddCircle (2 * Real.pi))

private noncomputable def rotChartFun (P : Acrobot) (σ : ℝ) (x : TorsoPhase) :
    ℝ × AddCircle (2 * Real.pi) :=
  (Real.sqrt (x.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos x.1)),
    rotAngleSign σ x.1)

private noncomputable def rotChartInvFun (P : Acrobot) (σ : ℝ) (v : ℝ × AddCircle (2 * Real.pi)) :
    TorsoPhase :=
  (rotAngleSign σ v.2,
    σ * Real.sqrt (v.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos v.2)))

private lemma rotChartFun_mem (P : Acrobot) (σ : ℝ) {x : TorsoPhase} (hx : x ∈ rotDomain P σ) :
    rotChartFun P σ x ∈ cylinderSet (rotRLow P : EReal) ⊤ := by
  rw [mem_cylinderSet_iff, openRadialInterval_coe_top, mem_Ioi]
  dsimp only [rotChartFun]
  have hgt := rotRadFwd_gt_sq P hx.1
  calc
    rotRLow P = Real.sqrt (rotRLow P ^ 2) := (Real.sqrt_sq (rotRLow_pos P).le).symm
    _ < Real.sqrt (x.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos x.1)) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) hgt

private lemma rotChartInvFun_mem (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {v : ℝ × AddCircle (2 * Real.pi)} (hv : v ∈ cylinderSet (rotRLow P : EReal) ⊤) :
    rotChartInvFun P σ v ∈ rotDomain P σ := by
  rw [mem_cylinderSet_iff, openRadialInterval_coe_top, mem_Ioi] at hv
  have hrad := rotRadInv_pos P hv v.2
  have hm := P.hm; have hl := P.hl
  have hr_sq : 60 * P.m ^ 2 * P.g * P.l ^ 3 < v.1 ^ 2 := by
    rw [← rotRLow_sq]
    exact (sq_lt_sq₀ (rotRLow_pos P).le ((rotRLow_pos P).trans hv).le).mpr hv
  rw [mem_rotDomain_iff]
  dsimp only [rotChartInvFun]
  refine ⟨?_, ?_⟩
  · rw [nominalEnergy_apply, angleCos_rotAngleSign, mul_pow, hσ, one_mul,
      Real.sq_sqrt hrad.le, Rbar_apply]
    have hsimp :
        (v.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos v.2)) / (10 * P.m * P.l ^ 2) +
          3 * P.m * P.g * P.l * (1 - angleCos v.2) = v.1 ^ 2 / (10 * P.m * P.l ^ 2) := by
      field_simp [hm.ne', hl.ne']
      ring
    rw [hsimp, lt_div_iff₀ (by positivity)]
    linarith
  · rw [← mul_assoc, ← sq, hσ, one_mul]
    exact Real.sqrt_pos.mpr hrad

private lemma rotChart_left_inv (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1) (u : rotDomain P σ) :
    rotChartInvFun P σ (rotChartFun P σ u.1) = u.1 := by
  have hrad : 0 ≤ u.1.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos u.1.1) :=
    (sq_nonneg _).trans (rotRadFwd_gt_sq P u.2.1).le
  dsimp only [rotChartInvFun, rotChartFun]
  refine Prod.ext (rotAngleSign_involutive σ u.1.1) ?_
  rw [angleCos_rotAngleSign, Real.sq_sqrt hrad, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  have hσp : 0 < σ * u.1.2 := u.2.2
  have habs : |u.1.2| = σ * u.1.2 := by
    have h1 : |σ| = 1 := by
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> norm_num
    calc
      |u.1.2| = |σ| * |u.1.2| := by rw [h1, one_mul]
      _ = |σ * u.1.2| := (abs_mul σ u.1.2).symm
      _ = σ * u.1.2 := abs_of_pos hσp
  rw [habs, ← mul_assoc, ← sq, hσ, one_mul]

private lemma rotChart_right_inv (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (v : cylinderSet (rotRLow P : EReal) ⊤) :
    rotChartFun P σ (rotChartInvFun P σ v.1) = v.1 := by
  have hv : rotRLow P < v.1.1 := by
    simpa [mem_cylinderSet_iff, openRadialInterval_coe_top] using v.2
  have hrad := rotRadInv_pos P hv v.1.2
  dsimp only [rotChartFun, rotChartInvFun]
  refine Prod.ext ?_ (rotAngleSign_involutive σ v.1.2)
  rw [angleCos_rotAngleSign, mul_pow, hσ, one_mul, Real.sq_sqrt hrad.le, sub_add_cancel,
    Real.sqrt_sq ((rotRLow_pos P).trans hv).le]

private lemma contMDiffAt_rotChartFun (P : Acrobot) (σ : ℝ) {x : TorsoPhase}
    (hx : x ∈ rotDomain P σ) :
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (rotChartFun P σ) x := by
  have hrad_pos : 0 < x.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos x.1) :=
    lt_of_le_of_lt (sq_nonneg _) (rotRadFwd_gt_sq P hx.1)
  have hrad_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : TorsoPhase ↦ z.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos z.1)) := by
    have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun z : TorsoPhase ↦ z.2 ^ 2) :=
      (contDiff_id.pow 2).contMDiff.comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : TorsoPhase ↦ 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos z.1)) :=
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
        (contMDiff_angleCos.comp contMDiff_fst)
    exact h1.add h2
  have hsqrt_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : TorsoPhase ↦
        Real.sqrt (z.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos z.1))) x :=
    (Real.contDiffAt_sqrt hrad_pos.ne').contMDiffAt.comp x hrad_md.contMDiffAt
  have hang_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun z : TorsoPhase ↦ rotAngleSign σ z.1) x :=
    ((contMDiff_rotAngleSign σ).comp contMDiff_fst).contMDiffAt
  exact hsqrt_md.prodMk hang_md

private lemma contMDiffAt_rotChartInvFun (P : Acrobot) (σ : ℝ)
    {v : ℝ × AddCircle (2 * Real.pi)} (hv : v ∈ cylinderSet (rotRLow P : EReal) ⊤) :
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (rotChartInvFun P σ) v := by
  have hvr : rotRLow P < v.1 := by
    simpa [mem_cylinderSet_iff, openRadialInterval_coe_top] using hv
  have hrad_pos := rotRadInv_pos P hvr v.2
  have hrad_md : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun w : ℝ × AddCircle (2 * Real.pi) ↦
        w.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos w.2)) := by
    have h1 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun w : ℝ × AddCircle (2 * Real.pi) ↦ w.1 ^ 2) :=
      (contDiff_id.pow 2).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun w : ℝ × AddCircle (2 * Real.pi) ↦
          30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos w.2)) :=
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
        (contMDiff_angleCos.comp contMDiff_snd)
    exact h1.sub h2
  have hang_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun w : ℝ × AddCircle (2 * Real.pi) ↦ rotAngleSign σ w.2) v :=
    ((contMDiff_rotAngleSign σ).comp contMDiff_snd).contMDiffAt
  have hp_md : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun w : ℝ × AddCircle (2 * Real.pi) ↦
        σ * Real.sqrt (w.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos w.2))) v :=
    (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt.comp v
      ((Real.contDiffAt_sqrt hrad_pos.ne').contMDiffAt.comp v hrad_md.contMDiffAt)
  exact hang_md.prodMk hp_md

/-- Smooth cylindrical diffeomorphism
$T^\sigma : \mathcal{U}^\sigma \xrightarrow{\sim} ]\underline{r}, \infty[ \times \mathbb{S}^1$
(`eq:T2`) for $\sigma \in \{1, -1\}$. -/
noncomputable def rotChartDiffeo (P : Acrobot) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    rotDomain P σ ≃ₘ^∞⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯
      cylinderSet (rotRLow P : EReal) ⊤ where
  toFun u := ⟨rotChartFun P σ u.1, rotChartFun_mem P σ u.2⟩
  invFun v := ⟨rotChartInvFun P σ v.1, rotChartInvFun_mem P hσ v.2⟩
  left_inv u := Subtype.ext (rotChart_left_inv P hσ u)
  right_inv v := Subtype.ext (rotChart_right_inv P hσ v)
  contMDiff_toFun := by
    intro u
    change ChartedSpace.LiftPropWithinAt
      (ContDiffWithinAtProp (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞)
      (fun u' : rotDomain P σ ↦ (⟨rotChartFun P σ u'.1, rotChartFun_mem P σ u'.2⟩ :
        cylinderSet (rotRLow P : EReal) ⊤)) univ u
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    exact (contMDiffAt_rotChartFun P σ u.2).comp u contMDiff_subtype_val.contMDiffAt
  contMDiff_invFun := by
    intro v
    change ChartedSpace.LiftPropWithinAt
      (ContDiffWithinAtProp (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞)
      (fun v' : cylinderSet (rotRLow P : EReal) ⊤ ↦
        (⟨rotChartInvFun P σ v'.1, rotChartInvFun_mem P hσ v'.2⟩ : rotDomain P σ)) univ v
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    exact (contMDiffAt_rotChartInvFun P σ v.2).comp v contMDiff_subtype_val.contMDiffAt

@[simp]
theorem rotChartDiffeo_apply (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1) (u : rotDomain P σ) :
    (rotChartDiffeo P σ hσ u).1 =
      (Real.sqrt (u.1.2 ^ 2 + 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos u.1.1)),
        rotAngleSign σ u.1.1) := by
  rfl

@[simp]
theorem rotChartDiffeo_symm_apply (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (v : cylinderSet (rotRLow P : EReal) ⊤) :
    ((rotChartDiffeo P σ hσ).symm v).1 =
      (rotAngleSign σ v.1.2,
        σ * Real.sqrt (v.1.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - angleCos v.1.2))) := by
  rfl

/-- Euclidean lift $\Psi^\sigma : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}$
of $(T^\sigma)^{-1}$ (`main.tex:1613–1618`). -/
noncomputable def rotInverseLift (P : Acrobot) (σ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (σ * y.2, σ * Real.sqrt (y.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos y.2)))

theorem rotInverseLift_def (P : Acrobot) (σ : ℝ) :
    rotInverseLift P σ = fun y : ℝ × ℝ ↦
      (σ * y.2, σ * Real.sqrt (y.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos y.2))) := by
  rfl

@[simp]
theorem rotInverseLift_apply (P : Acrobot) (σ : ℝ) (y : ℝ × ℝ) :
    rotInverseLift P σ y =
      (σ * y.2, σ * Real.sqrt (y.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos y.2))) := by
  rfl

theorem liftToTorsoPhase_rotInverseLift (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1) {r : ℝ}
    (hr : r ∈ openRadialInterval (rotRLow P : EReal) ⊤) (θ : ℝ) :
    liftToTorsoPhase (rotInverseLift P σ (r, θ)) =
      ((rotChartDiffeo P σ hσ).symm
        ⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩).1 := by
  rw [liftToTorsoPhase_apply, rotInverseLift_apply, rotChartDiffeo_symm_apply]
  exact Prod.ext (rotAngleSign_coe hσ θ).symm (by simp)

/-- Each supercritical level set $E_R$ ($R > \bar{R}$) maps under $T^\sigma$ onto the
constant-radius circle $\{r = \sqrt{10 m l^2 R}\}$ in $\mathcal{V}$ (`main.tex:1620`). -/
theorem rotChartDiffeo_energyLevel_image (P : Acrobot) {σ : ℝ} (hσ : σ ^ 2 = 1) {R : ℝ}
    (hR : Rbar P < R) :
    Subtype.val ''
        (rotChartDiffeo P σ hσ '' {u : rotDomain P σ | (u : TorsoPhase) ∈ energyLevel P R}) =
      {v : ℝ × AddCircle (2 * Real.pi) |
        v ∈ (cylinderSet (rotRLow P : EReal) ⊤ : Set _) ∧
          v.1 = Real.sqrt (10 * P.m * P.l ^ 2 * R)} := by
  have hm := P.hm; have hl := P.hl
  have hR_pos : 0 < R := (Rbar_pos P).trans hR
  ext v
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(rotChartDiffeo P σ hσ u).2, ?_⟩
    rw [rotChartDiffeo_apply, rotRadFwd_eq_ten_mul_energy, mem_energyLevel_iff.mp hu]
  · rintro ⟨hv, hvr⟩
    let w : cylinderSet (rotRLow P : EReal) ⊤ := ⟨v, hv⟩
    let u : rotDomain P σ := (rotChartDiffeo P σ hσ).symm w
    refine ⟨rotChartDiffeo P σ hσ u, ⟨u, ?_, rfl⟩, ?_⟩
    · rw [mem_ofPred_eq, mem_energyLevel_iff]
      have hT : rotChartDiffeo P σ hσ u = w := (rotChartDiffeo P σ hσ).apply_symm_apply w
      have hrad : (rotChartDiffeo P σ hσ u).1.1 = v.1 := congrArg (fun z ↦ z.1.1) hT
      rw [rotChartDiffeo_apply, rotRadFwd_eq_ten_mul_energy, hvr] at hrad
      have hsq : 10 * P.m * P.l ^ 2 * nominalEnergy P u.1 = 10 * P.m * P.l ^ 2 * R := by
        have h1 := congrArg (fun t : ℝ ↦ t ^ 2) hrad
        dsimp only at h1
        rwa [Real.sq_sqrt (mul_nonneg (by positivity) (nominalEnergy_nonneg P u.1)),
          Real.sq_sqrt (by positivity)] at h1
      exact mul_left_cancel₀ (by positivity : 10 * P.m * P.l ^ 2 ≠ 0) hsq
    · exact congrArg Subtype.val ((rotChartDiffeo P σ hσ).apply_symm_apply w)

/-! ### 3. Transformed Rotation Vector Field and First-Order Drift Derivative -/

/-- Transformed radial vector field $f_r(r, \theta, I)$ under $T^\sigma$ (`main.tex:1622–1625`). -/
noncomputable def frRot (P : Acrobot) (qBar σ r θ I : ℝ) : ℝ :=
  let y := rotInverseLift P σ (r, θ)
  let F := acrobotConstrainedFieldLift P qBar I y
  (y.2 * F.2 + 15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1 * F.1) / r

theorem frRot_def :
    frRot = fun P qBar σ r θ I ↦
      let y := rotInverseLift P σ (r, θ)
      let F := acrobotConstrainedFieldLift P qBar I y
      (y.2 * F.2 + 15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1 * F.1) / r := by
  rfl

@[simp]
theorem frRot_apply (P : Acrobot) (qBar σ r θ I : ℝ) :
    frRot P qBar σ r θ I =
      (let y := rotInverseLift P σ (r, θ)
      let F := acrobotConstrainedFieldLift P qBar I y
      (y.2 * F.2 + 15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1 * F.1) / r) := by
  rfl

/-- Transformed angular vector field $f_\theta(r, \theta, I)$ under $T^\sigma$
(`main.tex:1622–1629`). -/
noncomputable def fθRot (P : Acrobot) (qBar σ r θ I : ℝ) : ℝ :=
  σ * (acrobotConstrainedFieldLift P qBar I (rotInverseLift P σ (r, θ))).1

theorem fθRot_def :
    fθRot = fun P qBar σ r θ I ↦
      σ * (acrobotConstrainedFieldLift P qBar I (rotInverseLift P σ (r, θ))).1 := by
  rfl

@[simp]
theorem fθRot_apply (P : Acrobot) (qBar σ r θ I : ℝ) :
    fθRot P qBar σ r θ I =
      σ * (acrobotConstrainedFieldLift P qBar I (rotInverseLift P σ (r, θ))).1 := by
  rfl

private lemma sin_mul_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) (θ : ℝ) :
    Real.sin (σ * θ) = σ * Real.sin θ := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp

private lemma cos_mul_of_sq_eq_one {σ : ℝ} (hσ : σ ^ 2 = 1) (θ : ℝ) :
    Real.cos (σ * θ) = Real.cos θ := by
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> simp

private lemma hasFDerivAt_rotInverseLift (P : Acrobot) (σ : ℝ) {r : ℝ} (hr : rotRLow P < r)
    (θ : ℝ) :
    let w := r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)
    let L₁ : ℝ × ℝ →L[ℝ] ℝ := σ • ContinuousLinearMap.snd ℝ ℝ ℝ
    let L₂ : ℝ × ℝ →L[ℝ] ℝ :=
      (σ / Real.sqrt w) •
        (r • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (rotInverseLift P σ) (L₁.prod L₂) (r, θ) := by
  intro w L₁ L₂
  have hw_pos : 0 < w := rotRadInv_real_pos P hr θ
  have hsqrt_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ σ * y.2) L₁ (r, θ) := by
    simpa [L₁] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul σ
  have hsq : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 ^ 2)
      ((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) := by
    have h := (hasDerivAt_pow 2 r).hasFDerivAt.comp (r, θ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hL : ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * r ^ (2 - 1)) ∘L
        ContinuousLinearMap.fst ℝ ℝ ℝ = (2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp; ring
    exact hL ▸ h
  have hcos : HasFDerivAt (fun y : ℝ × ℝ ↦ 1 - Real.cos y.2)
      ((Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
    have h := ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).hasFDerivAt.comp
      (r, θ) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hL : ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ) - -Real.sin θ) ∘L
        ContinuousLinearMap.snd ℝ ℝ ℝ = (Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp; ring
    exact hL ▸ h
  have hw_fd : HasFDerivAt
      (fun y : ℝ × ℝ ↦ y.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos y.2))
      ((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (30 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := by
    have h := hsq.sub (hcos.const_mul (30 * P.m ^ 2 * P.g * P.l ^ 3))
    have hL : (2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (30 * P.m ^ 2 * P.g * P.l ^ 3) • (Real.sin θ • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (30 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp; ring
    exact hL ▸ h
  have hsqrt_fd : HasFDerivAt
      (fun y : ℝ × ℝ ↦
        σ * Real.sqrt (y.1 ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos y.2)))
      L₂ (r, θ) := by
    have h := ((Real.hasDerivAt_sqrt hw_pos.ne').hasFDerivAt.comp (r, θ) hw_fd).const_mul σ
    have hL : σ • (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt w)) ∘L
        ((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (30 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) = L₂ :=
      ContinuousLinearMap.ext fun v ↦ by
        simp only [L₂, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, sub_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        field_simp [hsqrt_ne]
        ring
    exact hL ▸ h
  exact h1.prodMk hsqrt_fd

/-- Both signed charts $T^+$ and $T^-$ transform the constrained dynamics into
$(\dot{r}, \dot{\theta}) = (f_r, f_\theta)$ (`main.tex:1622–1625`). -/
theorem transformsConstrainedDynamics_rot (P : Acrobot) (qBar : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    TransformsConstrainedDynamics P qBar (rotDomain P σ) (rotRLow P : EReal) ⊤
      (rotChartDiffeo P σ hσ) (frRot P qBar σ) (fθRot P qBar σ) := by
  refine transformsConstrainedDynamics_of_symm_lift P qBar (rotDomain P σ) (rotRLow P : EReal) ⊤
    (by simp) (rotChartDiffeo P σ hσ) (frRot P qBar σ) (fθRot P qBar σ) (rotInverseLift P σ)
    (fun r hr θ ↦ liftToTorsoPhase_rotInverseLift P hσ hr θ)
    (fun r hr θ ↦ ?_) (fun r hr θ I ↦ ?_)
  · have hrl : rotRLow P < r := by simpa [openRadialInterval_coe_top] using hr
    exact (hasFDerivAt_rotInverseLift P σ hrl θ).differentiableAt
  · have hrl : rotRLow P < r := by simpa [openRadialInterval_coe_top] using hr
    have hr_pos : 0 < r := (rotRLow_pos P).trans hrl
    have hw_pos : 0 < r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ) :=
      rotRadInv_real_pos P hrl θ
    have hsqrt_ne : Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hw_pos).ne'
    rw [(hasFDerivAt_rotInverseLift P σ hrl θ).fderiv]
    set F := acrobotConstrainedFieldLift P qBar I (rotInverseLift P σ (r, θ))
    have hy1 : (rotInverseLift P σ (r, θ)).1 = σ * θ := rfl
    have hy2 : (rotInverseLift P σ (r, θ)).2 =
        σ * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) := rfl
    ext
    · change σ * fθRot P qBar σ r θ I = F.1
      rw [fθRot_apply]
      calc
        σ * (σ * F.1) = σ ^ 2 * F.1 := by ring
        _ = F.1 := by rw [hσ, one_mul]
    · change (σ / Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ))) *
          (r * frRot P qBar σ r θ I -
            15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin θ * fθRot P qBar σ r θ I) = F.2
      rw [frRot_apply, fθRot_apply]
      dsimp only
      rw [hy1, hy2, sin_mul_of_sq_eq_one hσ θ]
      have hnum :
          r * ((σ * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) * F.2 +
              15 * P.m ^ 2 * P.g * P.l ^ 3 * (σ * Real.sin θ) * F.1) / r) -
            15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin θ * (σ * F.1) =
          σ * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) * F.2 := by
        rw [mul_div_cancel₀ _ hr_pos.ne']
        ring
      rw [hnum]
      calc
        (σ / Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ))) *
            (σ * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) * F.2)
          = σ ^ 2 * F.2 := by field_simp [hsqrt_ne]
        _ = F.2 := by rw [hσ, one_mul]

/-- At $I = 0$, the transformed radial velocity vanishes identically: $f_r(r, \theta, 0) = 0$
(`main.tex:1625`). -/
theorem frRot_I_zero (P : Acrobot) (qBar σ r θ : ℝ) :
    frRot P qBar σ r θ 0 = 0 := by
  have hm := P.hm.ne'; have hl := P.hl.ne'
  rw [frRot_apply]
  dsimp only
  rw [acrobotConstrainedFieldLift_I_zero]
  have hzero :
      (rotInverseLift P σ (r, θ)).2 *
          (-3 * P.m * P.g * P.l * Real.sin (rotInverseLift P σ (r, θ)).1) +
        15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin (rotInverseLift P σ (r, θ)).1 *
          ((rotInverseLift P σ (r, θ)).2 / (5 * P.m * P.l ^ 2)) = 0 := by
    field_simp [hm, hl]
    ring
  rw [hzero, zero_div]

/-- At $I = 0$, the transformed angular velocity equals
$\frac{1}{5 m l^2} \sqrt{r^2 - 30 m^2 g l^3 (1 - \cos\theta)}$ (`main.tex:1627`). -/
theorem fθRot_I_zero (P : Acrobot) (qBar : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (r θ : ℝ) :
    fθRot P qBar σ r θ 0 =
      Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) /
        (5 * P.m * P.l ^ 2) := by
  rw [fθRot_apply, acrobotConstrainedFieldLift_I_zero, rotInverseLift_apply]
  dsimp only
  calc
    σ * (σ * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) /
        (5 * P.m * P.l ^ 2))
      = σ ^ 2 * (Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) /
          (5 * P.m * P.l ^ 2)) := by ring
    _ = Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) /
          (5 * P.m * P.l ^ 2) := by rw [hσ, one_mul]

/-- Strict positivity $f_\theta(r, \theta, 0) > 0$ throughout the supercritical cylinder
$r > \underline{r}$ (`main.tex:1630`). -/
theorem fθRot_I_zero_pos (P : Acrobot) (qBar : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {r : ℝ}
    (hr : r ∈ openRadialInterval (rotRLow P : EReal) ⊤) (θ : ℝ) :
    0 < fθRot P qBar σ r θ 0 := by
  have hm := P.hm; have hl := P.hl
  have hrl : rotRLow P < r := by simpa [openRadialInterval_coe_top] using hr
  rw [fθRot_I_zero P qBar hσ r θ]
  exact div_pos (Real.sqrt_pos.mpr (rotRadInv_real_pos P hrl θ)) (by positivity)

private lemma hasDerivAt_acrobotConstrainedFieldLift_I_zero (P : Acrobot) (qBar : ℝ) (y : ℝ × ℝ) :
    HasDerivAt (fun I' ↦ (acrobotConstrainedFieldLift P qBar I' y).1)
      ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar * Real.sin y.1) 0 ∧
    HasDerivAt (fun I' ↦ (acrobotConstrainedFieldLift P qBar I' y).2)
      (-P.m * P.g * P.l * qBar * y.2 * Real.cos y.1) 0 := by
  have hm := P.hm.ne'; have hl := P.hl.ne'
  have hqa : HasDerivAt (fun I' : ℝ ↦ acrobotConstraintF qBar I' y.2) (qBar * y.2) 0 := by
    simp only [acrobotConstraintF_apply]
    have hmul : HasDerivAt (fun I' : ℝ ↦ I' * y.2) y.2 0 :=
      ((hasDerivAt_id' (0 : ℝ)).mul_const y.2).congr_deriv (one_mul _)
    have harctan : HasDerivAt (fun I' : ℝ ↦ Real.arctan (I' * y.2)) y.2 0 :=
      hmul.arctan.congr_deriv (by ring)
    exact (harctan.const_mul qBar).congr_deriv rfl
  have hqa0 : acrobotConstraintF qBar 0 y.2 = 0 := by simp
  have hca : HasDerivAt (fun I' : ℝ ↦ Real.cos (acrobotConstraintF qBar I' y.2)) 0 0 := by
    have h1 := (Real.hasDerivAt_cos (acrobotConstraintF qBar 0 y.2)).comp (0 : ℝ) hqa
    exact h1.congr_deriv (by simp)
  have hsua : HasDerivAt
      (fun I' : ℝ ↦ 2 * Real.sin y.1 + Real.sin (y.1 + acrobotConstraintF qBar I' y.2))
      (Real.cos y.1 * (qBar * y.2)) 0 := by
    have hadd : HasDerivAt (fun I' : ℝ ↦ y.1 + acrobotConstraintF qBar I' y.2) (qBar * y.2) 0 :=
      hqa.const_add y.1
    have hsin := (Real.hasDerivAt_sin (y.1 + acrobotConstraintF qBar 0 y.2)).comp (0 : ℝ) hadd
    exact (hsin.const_add (2 * Real.sin y.1)).congr_deriv (by simp)
  have hIp : HasDerivAt (fun I' : ℝ ↦ 1 + I' ^ 2 * y.2 ^ 2) 0 0 := by
    have hsq : HasDerivAt (fun I' : ℝ ↦ I' ^ 2) 0 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)
    exact ((hsq.mul_const (y.2 ^ 2)).const_add (1 : ℝ)).congr_deriv (by ring)
  have hnum : HasDerivAt
      (fun I' : ℝ ↦ (1 + I' ^ 2 * y.2 ^ 2) * y.2 +
        P.m ^ 2 * P.g * P.l ^ 3 * qBar * I' *
          (2 * Real.sin y.1 + Real.sin (y.1 + acrobotConstraintF qBar I' y.2)) *
          (1 + Real.cos (acrobotConstraintF qBar I' y.2)))
      (6 * P.m ^ 2 * P.g * P.l ^ 3 * qBar * Real.sin y.1) 0 := by
    have hpart1 : HasDerivAt (fun I' : ℝ ↦ (1 + I' ^ 2 * y.2 ^ 2) * y.2) 0 0 :=
      (hIp.mul_const y.2).congr_deriv (by ring)
    have hI_s : HasDerivAt
        (fun I' : ℝ ↦ P.m ^ 2 * P.g * P.l ^ 3 * qBar * I')
        (P.m ^ 2 * P.g * P.l ^ 3 * qBar) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul (P.m ^ 2 * P.g * P.l ^ 3 * qBar)).congr_deriv (mul_one _)
    have hprod := (hI_s.mul hsua).mul (hca.const_add (1 : ℝ))
    refine (hpart1.add hprod).congr_deriv ?_
    simp only [hqa0, add_zero, Real.cos_zero, mul_zero, zero_mul, zero_add]
    ring
  have hden : HasDerivAt
      (fun I' : ℝ ↦ P.m * P.l ^ 2 * (1 + I' ^ 2 * y.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar I' y.2)))
      0 0 := by
    have h32 : HasDerivAt
        (fun I' : ℝ ↦ 3 + 2 * Real.cos (acrobotConstraintF qBar I' y.2)) 0 0 :=
      ((hca.const_mul 2).const_add 3).congr_deriv (by ring)
    exact ((hIp.const_mul (P.m * P.l ^ 2)).mul h32).congr_deriv (by ring)
  have hden0 :
      P.m * P.l ^ 2 * (1 + (0 : ℝ) ^ 2 * y.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar 0 y.2)) = 5 * P.m * P.l ^ 2 := by
    simp only [hqa0, Real.cos_zero]; ring
  have hden0_ne :
      P.m * P.l ^ 2 * (1 + (0 : ℝ) ^ 2 * y.2 ^ 2) *
        (3 + 2 * Real.cos (acrobotConstraintF qBar 0 y.2)) ≠ 0 := by
    rw [hden0]; exact mul_ne_zero (mul_ne_zero (by norm_num) hm) (pow_ne_zero 2 hl)
  refine ⟨?_, ?_⟩
  · simp only [acrobotConstrainedFieldLift_apply]
    refine (hnum.div hden hden0_ne).congr_deriv ?_
    rw [hden0]
    field_simp [hm, hl]
    ring
  · simp only [acrobotConstrainedFieldLift_apply]
    refine (hsua.const_mul (-P.m * P.g * P.l)).congr_deriv ?_
    ring

/-- First-order Poincaré drift integrand identity
$\partial_I (f_r / f_\theta)|_{I=0} = b(r, \theta)$ on $r > \underline{r}$ for $\bar{q}_a \ne 0$
and $\sigma \in \{1, -1\}$ (`main.tex:1633`). -/
theorem deriv_frRot_div_fθRot_zero (P : Acrobot) {qBar σ r : ℝ} (hqBar : qBar ≠ 0)
    (hσ : σ ^ 2 = 1) (hr : r ∈ openRadialInterval (rotRLow P : EReal) ⊤) (θ : ℝ) :
    deriv (fun I' ↦ frRot P qBar σ r θ I' / fθRot P qBar σ r θ I') 0 =
      bIntegrand P qBar r θ := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have hrl : rotRLow P < r := by simpa [openRadialInterval_coe_top] using hr
  have hr_pos : 0 < r := (rotRLow_pos P).trans hrl
  have hw_pos : 0 < r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ) :=
    rotRadInv_real_pos P hrl θ
  have hsqrt_ne : Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) ≠ 0 :=
    (Real.sqrt_pos.mpr hw_pos).ne'
  set y := rotInverseLift P σ (r, θ)
  obtain ⟨hF1, hF2⟩ := hasDerivAt_acrobotConstrainedFieldLift_I_zero P qBar y
  have hfr_d : HasDerivAt (fun I' ↦ frRot P qBar σ r θ I')
      ((y.2 * (-P.m * P.g * P.l * qBar * y.2 * Real.cos y.1) +
        15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1 *
          ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar * Real.sin y.1)) / r) 0 := by
    simp only [frRot_apply]
    exact ((hF2.const_mul y.2).add
      (hF1.const_mul (15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1))).div_const r
  have hfθ_d : HasDerivAt (fun I' ↦ fθRot P qBar σ r θ I')
      (σ * ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar * Real.sin y.1)) 0 := by
    simp only [fθRot_apply]
    exact hF1.const_mul σ
  have hfθ0_pos : 0 < fθRot P qBar σ r θ 0 := fθRot_I_zero_pos P qBar hσ hr θ
  have hdiv_d := hfr_d.div hfθ_d hfθ0_pos.ne'
  change deriv ((fun I' ↦ frRot P qBar σ r θ I') / (fun I' ↦ fθRot P qBar σ r θ I')) 0 = _
  rw [hdiv_d.deriv, frRot_I_zero, zero_mul, sub_zero,
    fθRot_I_zero P qBar hσ r θ, bIntegrand_eq_of_ne_zero P hqBar r θ, abs_of_pos hr_pos]
  have hy1 : y.1 = σ * θ := rfl
  have hy2_sq : y.2 ^ 2 = r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ) := by
    change (σ * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ))) ^ 2 = _
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt hw_pos.le]
  have hsin_sq : Real.sin y.1 ^ 2 = Real.sin θ ^ 2 := by
    rw [hy1, sin_mul_of_sq_eq_one hσ θ, mul_pow, hσ, one_mul]
  have hcos_y : Real.cos y.1 = Real.cos θ := by
    rw [hy1, cos_mul_of_sq_eq_one hσ θ]
  have hnum_eq :
      y.2 * (-P.m * P.g * P.l * qBar * y.2 * Real.cos y.1) +
          15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1 *
            ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar * Real.sin y.1) =
        P.m * P.g * P.l * qBar *
          (P.m ^ 2 * P.g * P.l ^ 3 *
              (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) -
            Real.cos θ * r ^ 2) := by
    have h1 : y.2 * (-P.m * P.g * P.l * qBar * y.2 * Real.cos y.1) =
        -P.m * P.g * P.l * qBar * Real.cos θ * y.2 ^ 2 := by
      rw [hcos_y]; ring
    have h2 : 15 * P.m ^ 2 * P.g * P.l ^ 3 * Real.sin y.1 *
          ((6 / 5 : ℝ) * P.m * P.g * P.l * qBar * Real.sin y.1) =
        18 * P.m ^ 3 * P.g ^ 2 * P.l ^ 4 * qBar * Real.sin y.1 ^ 2 := by ring
    rw [h1, h2, hy2_sq, hsin_sq]
    ring
  rw [hnum_eq]
  field_simp [hm.ne', hl.ne', hr_pos.ne', hsqrt_ne]

/-! ### 4. Theorem 5 (`thm:acrobot-rotations`) and Joint Non-Vacuity Witness -/

private lemma acrobot_rotations_energy_sign (P : Acrobot) {qBar R₁ R₂ ε σ : ℝ}
    (hR₁ : Rbar P < R₁) (hR₁₂ : R₁ < R₂) (hε : 0 < ε) (hqBar : qBar ≠ 0) (hσ : σ ^ 2 = 1)
    (hS : ∀ r ∈ Icc (Real.sqrt (10 * P.m * P.l ^ 2 * R₁))
      (Real.sqrt (10 * P.m * P.l ^ 2 * R₂)), ε ≤ SIntegral P qBar r) :
    ∃ IStar > 0,
      (∀ I ∈ Ioc 0 IStar, ∀ x₀ : rotDomain P σ, (x₀ : TorsoPhase) ∈ energyBand P R₁ R₂ →
        ∃ tBar ≥ 0, acrobotSol P qBar I x₀.1 tBar ∈ energyLevel P R₂ ∧
          RotationGainsEnergy P (acrobotSol P qBar I x₀.1) tBar) ∧
      (∀ I ∈ Ico (-IStar) 0, ∀ x₀ : rotDomain P σ, (x₀ : TorsoPhase) ∈ energyBand P R₁ R₂ →
        ∃ tBar ≥ 0, acrobotSol P qBar I x₀.1 tBar ∈ energyLevel P R₁ ∧
          RotationLosesEnergy P (acrobotSol P qBar I x₀.1) tBar) := by
  have hm := P.hm; have hl := P.hl
  let s : ℝ → ℝ := fun R ↦ Real.sqrt (10 * P.m * P.l ^ 2 * R)
  have hs_mem : ∀ R ∈ Icc R₁ R₂, s R ∈ openRadialInterval (rotRLow P : EReal) ⊤ := by
    intro R hR
    rw [openRadialInterval_coe_top, mem_Ioi, rotRLow_eq_sqrt_Rbar]
    exact Real.sqrt_lt_sqrt (mul_nonneg (by positivity) (Rbar_pos P).le)
      (mul_lt_mul_of_pos_left (hR₁.trans_le hR.1) (by positivity))
  have hs_mono : MonotoneOn s (Icc R₁ R₂) := fun a _ b _ hab ↦
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab (by positivity))
  have hT_level : ∀ R ∈ Icc R₁ R₂,
      Subtype.val ''
          (rotChartDiffeo P σ hσ '' {u : rotDomain P σ | (u : TorsoPhase) ∈ energyLevel P R}) =
        {v : ℝ × AddCircle (2 * Real.pi) |
          v ∈ (cylinderSet (rotRLow P : EReal) ⊤ : Set _) ∧ v.1 = s R} :=
    fun R hR ↦ rotChartDiffeo_energyLevel_image P hσ (hR₁.trans_le hR.1)
  have hDrift_pos : ∀ r ∈ Icc (s R₁) (s R₂),
      0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun I' ↦ frRot P qBar σ r θ I' / fθRot P qBar σ r θ I') 0 := by
    intro r hr
    have hr_int : r ∈ openRadialInterval (rotRLow P : EReal) ⊤ :=
      (ordConnected_openRadialInterval (rotRLow P : EReal) ⊤).out
        (hs_mem R₁ ⟨le_rfl, hR₁₂.le⟩) (hs_mem R₂ ⟨hR₁₂.le, le_rfl⟩) hr
    have hfun : (fun θ ↦ deriv (fun I' ↦ frRot P qBar σ r θ I' / fθRot P qBar σ r θ I') 0) =
        bIntegrand P qBar r := by
      funext θ
      exact deriv_frRot_div_fθRot_zero P hqBar hσ hr_int θ
    rw [hfun, ← SIntegral_apply]
    exact hε.trans_le (hS r hr)
  obtain ⟨IStar, hIStar, hGain, hLose⟩ := gain_lose_lemma P qBar R₁ R₂
    ((Rbar_pos P).trans hR₁) hR₁₂ (rotDomain P σ) (rotRLow P : EReal) ⊤ (by simp)
    (rotChartDiffeo P σ hσ) hs_mem hs_mono hT_level
    (transformsConstrainedDynamics_rot P qBar hσ)
    (fun r _ θ ↦ frRot_I_zero P qBar σ r θ)
    (fun r hr θ ↦ fθRot_I_zero_pos P qBar hσ hr θ) hDrift_pos
  exact ⟨IStar, hIStar,
    fun I hI x₀ hx₀ ↦ (hGain I hI x₀ hx₀).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2 hR₁⟩,
    fun I hI x₀ hx₀ ↦ (hLose I hI x₀ hx₀).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.2 hR₁⟩⟩

/-- **Theorem 5** (`\label{thm:acrobot-rotations}`, `main.tex:882–893`): for supercritical energy
levels $\bar{R} < R_1 < R_2$ on which $S(r) \ge \varepsilon > 0$ throughout
$[\sqrt{10 m l^2 R_1}, \sqrt{10 m l^2 R_2}]$, there exists $I^\star > 0$ such that every trajectory
starting in $E_{[R_1, R_2]}$ reaches $E_{R_2}$ as a rotation gaining energy for $I \in (0, I^\star]$
and reaches $E_{R_1}$ as a rotation losing energy for $I \in [-I^\star, 0)$. -/
theorem acrobot_rotations_energy (P : Acrobot) {qBar R₁ R₂ ε : ℝ}
    (hR₁ : Rbar P < R₁) (hR₁₂ : R₁ < R₂) (hε : 0 < ε)
    (hS : ∀ r ∈ Icc (Real.sqrt (10 * P.m * P.l ^ 2 * R₁))
      (Real.sqrt (10 * P.m * P.l ^ 2 * R₂)), ε ≤ SIntegral P qBar r) :
    ∃ IStar > 0,
      (∀ I ∈ Ioc 0 IStar, ∀ x₀ ∈ energyBand P R₁ R₂,
        ∃ tBar ≥ 0, acrobotSol P qBar I x₀ tBar ∈ energyLevel P R₂ ∧
          RotationGainsEnergy P (acrobotSol P qBar I x₀) tBar) ∧
      (∀ I ∈ Ico (-IStar) 0, ∀ x₀ ∈ energyBand P R₁ R₂,
        ∃ tBar ≥ 0, acrobotSol P qBar I x₀ tBar ∈ energyLevel P R₁ ∧
          RotationLosesEnergy P (acrobotSol P qBar I x₀) tBar) := by
  have hm := P.hm; have hl := P.hl
  have hqBar : qBar ≠ 0 := by
    intro hq0
    subst hq0
    have hr₁_le : Real.sqrt (10 * P.m * P.l ^ 2 * R₁) ≤ Real.sqrt (10 * P.m * P.l ^ 2 * R₂) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR₁₂.le (by positivity))
    have hS0 := hS (Real.sqrt (10 * P.m * P.l ^ 2 * R₁)) ⟨le_rfl, hr₁_le⟩
    simp only [SIntegral_apply, bIntegrand_apply, mul_zero, zero_mul, zero_div,
      intervalIntegral.integral_zero] at hS0
    linarith
  obtain ⟨IStarPos, hIStarPos, hGainPos, hLosePos⟩ :=
    acrobot_rotations_energy_sign P hR₁ hR₁₂ hε hqBar (by norm_num : (1 : ℝ) ^ 2 = 1) hS
  obtain ⟨IStarNeg, hIStarNeg, hGainNeg, hLoseNeg⟩ :=
    acrobot_rotations_energy_sign P hR₁ hR₁₂ hε hqBar (by norm_num : (-1 : ℝ) ^ 2 = 1) hS
  refine ⟨min IStarPos IStarNeg, lt_min hIStarPos hIStarNeg, ?_, ?_⟩
  · intro I hI x₀ hx₀
    rcases energyBand_subset_rotDomain_union P hR₁ hx₀ with hxPos | hxNeg
    · exact hGainPos I ⟨hI.1, hI.2.trans (min_le_left _ _)⟩ ⟨x₀, hxPos⟩ hx₀
    · exact hGainNeg I ⟨hI.1, hI.2.trans (min_le_right _ _)⟩ ⟨x₀, hxNeg⟩ hx₀
  · intro I hI x₀ hx₀
    rcases energyBand_subset_rotDomain_union P hR₁ hx₀ with hxPos | hxNeg
    · exact hLosePos I ⟨(neg_le_neg (min_le_left _ _)).trans hI.1, hI.2⟩ ⟨x₀, hxPos⟩ hx₀
    · exact hLoseNeg I ⟨(neg_le_neg (min_le_right _ _)).trans hI.1, hI.2⟩ ⟨x₀, hxNeg⟩ hx₀

/-- Joint non-vacuity witness for Theorem 5 (`acrobot_rotations_energy`) on the concrete physical
acrobot `unitAcrobot` with $\bar{q}_a = 1$: all hypotheses of `acrobot_rotations_energy` hold
simultaneously on a nonempty supercritical energy band $E_{[R_1, R_2]}$. -/
theorem rotation_energy_nonvacuous :
    ∃ (R₁ R₂ ε IStar : ℝ) (x₀ : TorsoPhase),
      Rbar unitAcrobot < R₁ ∧ R₁ < R₂ ∧ 0 < ε ∧ 0 < IStar ∧
      x₀ ∈ energyBand unitAcrobot R₁ R₂ ∧
      (∀ r ∈ Icc (Real.sqrt (10 * unitAcrobot.m * unitAcrobot.l ^ 2 * R₁))
        (Real.sqrt (10 * unitAcrobot.m * unitAcrobot.l ^ 2 * R₂)),
        ε ≤ SIntegral unitAcrobot 1 r) ∧
      (∀ I ∈ Ioc 0 IStar,
        ∃ tBar ≥ 0, acrobotSol unitAcrobot 1 I x₀ tBar ∈ energyLevel unitAcrobot R₂ ∧
          RotationGainsEnergy unitAcrobot (acrobotSol unitAcrobot 1 I x₀) tBar) ∧
      (∀ I ∈ Ico (-IStar) 0,
        ∃ tBar ≥ 0, acrobotSol unitAcrobot 1 I x₀ tBar ∈ energyLevel unitAcrobot R₁ ∧
          RotationLosesEnergy unitAcrobot (acrobotSol unitAcrobot 1 I x₀) tBar) := by
  obtain ⟨R₁, R₂, ε, hR₁, hR₁₂, hε, hS⟩ :=
    exists_rotation_band_SIntegral_ge_pos unitAcrobot one_pos
  obtain ⟨IStar, hIStar, hGain, hLose⟩ :=
    acrobot_rotations_energy unitAcrobot hR₁ hR₁₂ hε hS
  let x₀ : TorsoPhase := (0, Real.sqrt (10 * unitAcrobot.m * unitAcrobot.l ^ 2 * R₁))
  have hR₁_pos : 0 < R₁ := (Rbar_pos unitAcrobot).trans hR₁
  have hx₀_E : nominalEnergy unitAcrobot x₀ = R₁ := by
    have hm := unitAcrobot.hm; have hl := unitAcrobot.hl
    rw [nominalEnergy_apply]
    dsimp only [x₀]
    rw [angleCos_zero, sub_self, mul_zero, add_zero, Real.sq_sqrt (by positivity),
      mul_div_cancel_left₀ _ (by positivity)]
  have hx₀_band : x₀ ∈ energyBand unitAcrobot R₁ R₂ :=
    mem_energyBand_iff.mpr ⟨hx₀_E.ge, hx₀_E.le.trans hR₁₂.le⟩
  exact ⟨R₁, R₂, ε, IStar, x₀, hR₁, hR₁₂, hε, hIStar, hx₀_band, hS,
    fun I hI ↦ hGain I hI x₀ hx₀_band, fun I hI ↦ hLose I hI x₀ hx₀_band⟩

end Papers.arxiv_2410_08653
