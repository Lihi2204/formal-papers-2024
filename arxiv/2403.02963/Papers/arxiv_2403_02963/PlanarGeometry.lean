module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar RIS Geometry and Indirect Free-Space Path Loss

This module formalizes the 2D horizontal planar geometry and indirect RIS free-space path-loss
model of Section II (`\eqref{path_loss_angle}`, Remark 4, and Fig. 1–2 parameters) in
`arXiv:2403.02963v1`.

## Main declarations

- `Papers.«arxiv-2403.02963».risNormal`, `Papers.«arxiv-2403.02963».norm_risNormal`: unit normal
  vector `(0, 1)` to the RIS plane in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2403.02963».RisPlanarGeometry`: geometric configuration of source, RIS center,
  user cluster, and eavesdropper cluster in `EuclideanSpace ℝ (Fin 2)`, with Euclidean distances
  `distSR`, `distRU`, `distRE`, inner-product incidence/reflection cosines `cosInc`, `cosRefU`,
  `cosRefE`, and indirect free-space path losses `zetaSU`, `zetaSE`.
- `Papers.«arxiv-2403.02963».RisPlanarGeometry.zetaSU_div_zetaSE_eq`: angular-distance ratio
  formula for $\zeta_{\text{SU}} / \zeta_{\text{SE}}$ (Remark 4).
- `Papers.«arxiv-2403.02963».fig2Geometry` and
  `Papers.«arxiv-2403.02963».fig2Geometry_zetaSU_div_zetaSE_lt_one`: concrete geometric instance
  from Section VII satisfying $0 < \zeta_{\text{SU}} / \zeta_{\text{SE}} < 1$.

## Source correspondence

- Fig. 1 and `\eqref{path_loss_angle}`: `Papers.«arxiv-2403.02963».RisPlanarGeometry`,
  `Papers.«arxiv-2403.02963».RisPlanarGeometry.zetaSU`,
  `Papers.«arxiv-2403.02963».RisPlanarGeometry.zetaSE`.
- Remark 4 (`RIS.tex:868–873`):
  `Papers.«arxiv-2403.02963».RisPlanarGeometry.zetaSU_div_zetaSE_eq`.
- Fig. 2–3 geometry (`RIS.tex:1192`): `Papers.«arxiv-2403.02963».fig2Geometry`.
-/

@[expose] public section

noncomputable section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2403_02963

/-- Unit normal vector `(0, 1)` to the RIS plane in the 2D horizontal projection
`EuclideanSpace ℝ (Fin 2)`. -/
def risNormal : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Definitional expansion of `risNormal`. -/
theorem risNormal_def : risNormal = WithLp.toLp 2 ![0, 1] := rfl

@[simp]
theorem norm_risNormal : ‖risNormal‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [risNormal]

/-- Planar node geometry and operating wavelength for an RIS-aided wiretap system in the 2D
horizontal projection (`EuclideanSpace ℝ (Fin 2)`). -/
@[ext]
structure RisPlanarGeometry where
  /-- Horizontal distance between the source plane and the RIS center ($\delta_{\text{SR}}$). -/
  deltaSR : ℝ
  /-- Horizontal distance between the source plane and the user plane ($\delta_{\text{SU}}$). -/
  deltaSU : ℝ
  /-- Horizontal distance between the source plane and eavesdropper plane ($\delta_{\text{SE}}$).
  -/
  deltaSE : ℝ
  /-- Perpendicular distance from the source to the RIS plane ($\delta_{\text{RS}} > 0$). -/
  deltaRS : ℝ
  /-- Perpendicular distance from the users to the RIS plane ($\delta_{\text{RU}} > 0$). -/
  deltaRU : ℝ
  /-- Perpendicular distance from eavesdroppers to the RIS plane ($\delta_{\text{RE}} > 0$). -/
  deltaRE : ℝ
  /-- Carrier wavelength $\lambda > 0$. -/
  wavelength : ℝ
  /-- Positivity of $\delta_{\text{RS}}$. -/
  deltaRS_pos : 0 < deltaRS
  /-- Positivity of $\delta_{\text{RU}}$. -/
  deltaRU_pos : 0 < deltaRU
  /-- Positivity of $\delta_{\text{RE}}$. -/
  deltaRE_pos : 0 < deltaRE
  /-- Positivity of the carrier wavelength $\lambda$. -/
  wavelength_pos : 0 < wavelength

namespace RisPlanarGeometry

variable (g : RisPlanarGeometry)

/-- Horizontal position `(0, δ_RS)` of the source S in `EuclideanSpace ℝ (Fin 2)`. -/
def sourcePos : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, g.deltaRS]

/-- Horizontal position `(δ_SR, 0)` of the RIS center in `EuclideanSpace ℝ (Fin 2)`. -/
def risCenterPos : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![g.deltaSR, 0]

/-- Horizontal position `(δ_SU, δ_RU)` of the user cluster in `EuclideanSpace ℝ (Fin 2)`. -/
def userPos : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![g.deltaSU, g.deltaRU]

/-- Horizontal position `(δ_SE, δ_RE)` of the eavesdropper cluster in `EuclideanSpace ℝ (Fin 2)`.
-/
def eavesdropperPos : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![g.deltaSE, g.deltaRE]

/-- Euclidean distance $d_{\text{SR}} = \|S - R\|$ between the source and the RIS center. -/
def distSR : ℝ :=
  ‖g.sourcePos - g.risCenterPos‖

/-- Euclidean distance $d_{\text{RU}} = \|U - R\|$ between the RIS center and the users. -/
def distRU : ℝ :=
  ‖g.userPos - g.risCenterPos‖

/-- Euclidean distance $d_{\text{RE}} = \|E - R\|$ between the RIS center and the eavesdroppers. -/
def distRE : ℝ :=
  ‖g.eavesdropperPos - g.risCenterPos‖

private lemma norm_toLp_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![x₂, y₂]‖ =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_sub_normal (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ ((WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![x₂, y₂])
      risNormal = y₁ - y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [risNormal]

/-- Coordinate formula $d_{\text{SR}} = \sqrt{\delta_{\text{SR}}^2 + \delta_{\text{RS}}^2}$. -/
theorem distSR_eq : g.distSR = Real.sqrt (g.deltaSR ^ 2 + g.deltaRS ^ 2) := by
  rw [distSR, sourcePos, risCenterPos, norm_toLp_sub]
  ring_nf

/-- Coordinate formula $d_{\text{RU}} = \sqrt{(\delta_{\text{SU}} - \delta_{\text{SR}})^2 +
\delta_{\text{RU}}^2}$. -/
theorem distRU_eq : g.distRU = Real.sqrt ((g.deltaSU - g.deltaSR) ^ 2 + g.deltaRU ^ 2) := by
  rw [distRU, userPos, risCenterPos, norm_toLp_sub, sub_zero]

/-- Coordinate formula $d_{\text{RE}} = \sqrt{(\delta_{\text{SE}} - \delta_{\text{SR}})^2 +
\delta_{\text{RE}}^2}$. -/
theorem distRE_eq : g.distRE = Real.sqrt ((g.deltaSE - g.deltaSR) ^ 2 + g.deltaRE ^ 2) := by
  rw [distRE, eavesdropperPos, risCenterPos, norm_toLp_sub, sub_zero]

/-- Strict positivity $d_{\text{SR}} > 0$. -/
theorem distSR_pos : 0 < g.distSR := by
  rw [g.distSR_eq]
  exact Real.sqrt_pos.mpr (by positivity [g.deltaRS_pos])

/-- Strict positivity $d_{\text{RU}} > 0$. -/
theorem distRU_pos : 0 < g.distRU := by
  rw [g.distRU_eq]
  exact Real.sqrt_pos.mpr (by positivity [g.deltaRU_pos])

/-- Strict positivity $d_{\text{RE}} > 0$. -/
theorem distRE_pos : 0 < g.distRE := by
  rw [g.distRE_eq]
  exact Real.sqrt_pos.mpr (by positivity [g.deltaRE_pos])

/-- Cosine $\cos \gamma^{(\text{inc})} = \frac{\langle S - R, n_{\text{RIS}}\rangle}{\|S - R\|}$ of
the angle of incidence at the RIS. -/
def cosInc : ℝ :=
  inner ℝ (g.sourcePos - g.risCenterPos) risNormal / g.distSR

/-- Cosine $\cos \gamma_{\text{U}}^{(\text{ref})} =
\frac{\langle U - R, n_{\text{RIS}}\rangle}{\|U - R\|}$ of the reflection angle toward the users. -/
def cosRefU : ℝ :=
  inner ℝ (g.userPos - g.risCenterPos) risNormal / g.distRU

/-- Cosine $\cos \gamma_{\text{E}}^{(\text{ref})} =
\frac{\langle E - R, n_{\text{RIS}}\rangle}{\|E - R\|}$ of the reflection angle toward the
eavesdroppers. -/
def cosRefE : ℝ :=
  inner ℝ (g.eavesdropperPos - g.risCenterPos) risNormal / g.distRE

/-- Coordinate formula $\cos \gamma^{(\text{inc})} = \delta_{\text{RS}} / d_{\text{SR}}$. -/
theorem cosInc_eq : g.cosInc = g.deltaRS / g.distSR := by
  rw [cosInc, sourcePos, risCenterPos, inner_toLp_sub_normal, sub_zero]

/-- Coordinate formula $\cos \gamma_{\text{U}}^{(\text{ref})} =
\delta_{\text{RU}} / d_{\text{RU}}$. -/
theorem cosRefU_eq : g.cosRefU = g.deltaRU / g.distRU := by
  rw [cosRefU, userPos, risCenterPos, inner_toLp_sub_normal, sub_zero]

/-- Coordinate formula $\cos \gamma_{\text{E}}^{(\text{ref})} =
\delta_{\text{RE}} / d_{\text{RE}}$. -/
theorem cosRefE_eq : g.cosRefE = g.deltaRE / g.distRE := by
  rw [cosRefE, eavesdropperPos, risCenterPos, inner_toLp_sub_normal, sub_zero]

/-- Strict positivity $\cos \gamma^{(\text{inc})} > 0$. -/
theorem cosInc_pos : 0 < g.cosInc := by
  rw [g.cosInc_eq]
  exact div_pos g.deltaRS_pos g.distSR_pos

/-- Strict positivity $\cos \gamma_{\text{U}}^{(\text{ref})} > 0$. -/
theorem cosRefU_pos : 0 < g.cosRefU := by
  rw [g.cosRefU_eq]
  exact div_pos g.deltaRU_pos g.distRU_pos

/-- Strict positivity $\cos \gamma_{\text{E}}^{(\text{ref})} > 0$. -/
theorem cosRefE_pos : 0 < g.cosRefE := by
  rw [g.cosRefE_eq]
  exact div_pos g.deltaRE_pos g.distRE_pos

/-- Free-space path loss $\zeta_{\text{SU}}$ for the indirect S–RIS–U link
(`\eqref{path_loss_angle}`). -/
def zetaSU : ℝ :=
  g.wavelength ^ 4 / (256 * Real.pi ^ 2) *
    ((g.cosInc + g.cosRefU) ^ 2 / (g.distSR ^ 2 * g.distRU ^ 2))

/-- Definitional expansion of `RisPlanarGeometry.zetaSU`. -/
theorem zetaSU_def :
    g.zetaSU = g.wavelength ^ 4 / (256 * Real.pi ^ 2) *
      ((g.cosInc + g.cosRefU) ^ 2 / (g.distSR ^ 2 * g.distRU ^ 2)) := rfl

/-- Free-space path loss $\zeta_{\text{SE}}$ for the indirect S–RIS–E link
(`\eqref{path_loss_angle}`). -/
def zetaSE : ℝ :=
  g.wavelength ^ 4 / (256 * Real.pi ^ 2) *
    ((g.cosInc + g.cosRefE) ^ 2 / (g.distSR ^ 2 * g.distRE ^ 2))

/-- Definitional expansion of `RisPlanarGeometry.zetaSE`. -/
theorem zetaSE_def :
    g.zetaSE = g.wavelength ^ 4 / (256 * Real.pi ^ 2) *
      ((g.cosInc + g.cosRefE) ^ 2 / (g.distSR ^ 2 * g.distRE ^ 2)) := rfl

/-- Strict positivity $\zeta_{\text{SU}} > 0$. -/
theorem zetaSU_pos : 0 < g.zetaSU := by
  rw [zetaSU_def]
  have h1 : 0 < g.cosInc + g.cosRefU := add_pos g.cosInc_pos g.cosRefU_pos
  have h2 : 0 < g.distSR := g.distSR_pos
  have h3 : 0 < g.distRU := g.distRU_pos
  have h4 : 0 < g.wavelength := g.wavelength_pos
  positivity

/-- Strict positivity $\zeta_{\text{SE}} > 0$. -/
theorem zetaSE_pos : 0 < g.zetaSE := by
  rw [zetaSE_def]
  have h1 : 0 < g.cosInc + g.cosRefE := add_pos g.cosInc_pos g.cosRefE_pos
  have h2 : 0 < g.distSR := g.distSR_pos
  have h3 : 0 < g.distRE := g.distRE_pos
  have h4 : 0 < g.wavelength := g.wavelength_pos
  positivity

/-- Ratio $\zeta_{\text{SU}} / \zeta_{\text{SE}}$ of the indirect path losses (Remark 4), showing
cancellation of $\lambda^4 / (256 \pi^2 d_{\text{SR}}^2)$. -/
theorem zetaSU_div_zetaSE_eq :
    g.zetaSU / g.zetaSE =
      ((g.cosInc + g.cosRefU) / (g.cosInc + g.cosRefE)) ^ 2 * (g.distRE ^ 2 / g.distRU ^ 2) := by
  rw [zetaSU_def, zetaSE_def]
  have h1 : g.wavelength ≠ 0 := g.wavelength_pos.ne'
  have h2 : g.distSR ≠ 0 := g.distSR_pos.ne'
  have h3 : g.distRU ≠ 0 := g.distRU_pos.ne'
  have h4 : g.distRE ≠ 0 := g.distRE_pos.ne'
  have h5 : g.cosInc + g.cosRefE ≠ 0 := (add_pos g.cosInc_pos g.cosRefE_pos).ne'
  field_simp

end RisPlanarGeometry

/-- Concrete geometric configuration from Fig. 2 and Fig. 3 ($f = 2$ GHz, $\delta_{\text{SR}} =
\delta_{\text{RS}} = \delta_{\text{RU}} = \delta_{\text{RE}} = 200$ m, $\delta_{\text{SU}} =
900$ m, $\delta_{\text{SE}} = 300$ m). -/
def fig2Geometry : RisPlanarGeometry where
  deltaSR := 200
  deltaSU := 900
  deltaSE := 300
  deltaRS := 200
  deltaRU := 200
  deltaRE := 200
  wavelength := 3 / 20
  deltaRS_pos := by norm_num
  deltaRU_pos := by norm_num
  deltaRE_pos := by norm_num
  wavelength_pos := by norm_num

/-- On `fig2Geometry`, the path-loss ratio $\zeta_{\text{SU}} / \zeta_{\text{SE}}$ satisfies
$0 < \zeta_{\text{SU}} / \zeta_{\text{SE}} < 1$. -/
theorem fig2Geometry_zetaSU_div_zetaSE_lt_one :
    fig2Geometry.zetaSU / fig2Geometry.zetaSE < 1 := by
  rw [fig2Geometry.zetaSU_div_zetaSE_eq]
  have hdRU : fig2Geometry.distRU = Real.sqrt 530000 := by
    rw [fig2Geometry.distRU_eq]
    norm_num [fig2Geometry]
  have hdRE : fig2Geometry.distRE = Real.sqrt 50000 := by
    rw [fig2Geometry.distRE_eq]
    norm_num [fig2Geometry]
  have hd_lt : fig2Geometry.distRE < fig2Geometry.distRU := by
    rw [hdRE, hdRU]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have href_lt : fig2Geometry.cosRefU < fig2Geometry.cosRefE := by
    rw [fig2Geometry.cosRefU_eq, fig2Geometry.cosRefE_eq]
    have h200 : fig2Geometry.deltaRU = 200 := rfl
    have h200' : fig2Geometry.deltaRE = 200 := rfl
    rw [h200, h200']
    exact div_lt_div_of_pos_left (by norm_num) fig2Geometry.distRE_pos hd_lt
  have hratio1 :
      ((fig2Geometry.cosInc + fig2Geometry.cosRefU) /
          (fig2Geometry.cosInc + fig2Geometry.cosRefE)) ^ 2 < 1 := by
    have hnum_pos : 0 < fig2Geometry.cosInc + fig2Geometry.cosRefU :=
      add_pos fig2Geometry.cosInc_pos fig2Geometry.cosRefU_pos
    have hden_pos : 0 < fig2Geometry.cosInc + fig2Geometry.cosRefE :=
      add_pos fig2Geometry.cosInc_pos fig2Geometry.cosRefE_pos
    have hdiv_lt :
        (fig2Geometry.cosInc + fig2Geometry.cosRefU) /
            (fig2Geometry.cosInc + fig2Geometry.cosRefE) < 1 :=
      (div_lt_one hden_pos).mpr (by linarith)
    exact pow_lt_one₀ (div_pos hnum_pos hden_pos).le hdiv_lt two_ne_zero
  have hratio2 : fig2Geometry.distRE ^ 2 / fig2Geometry.distRU ^ 2 < 1 := by
    rw [hdRE, hdRU, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hratio2_nn : 0 ≤ fig2Geometry.distRE ^ 2 / fig2Geometry.distRU ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2403_02963
