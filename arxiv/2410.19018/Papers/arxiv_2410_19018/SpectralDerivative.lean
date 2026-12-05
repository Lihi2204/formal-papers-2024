module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   Domingo Alberto Tarzia, "Bilayer one-dimensional Convection-Diffusion-Reaction-Source
   problem. Analytical and numerical solution", arXiv:2410.19018 (v1),
   https://arxiv.org/abs/2410.19018, DOI: https://doi.org/10.1016/j.ijthermalsci.2024.109471.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19018.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Function Derivatives and Asymptotic Sign Analysis

Formalization of the continuity, derivative, and large-frequency sign analysis of the bilayer
characteristic function in Section 4 of Guillermo Federico Umbricht, Diana Rubio, and Domingo
Alberto Tarzia, *Bilayer one-dimensional Convection-Diffusion-Reaction-Source problem. Analytical
and numerical solution*, `arXiv:2410.19018v1` (DOI: `10.1016/j.ijthermalsci.2024.109471`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19018.PhysicalParams.specP`,
  `Papers.arxiv_2410_19018.PhysicalParams.specQ`,
  `Papers.arxiv_2410_19018.PhysicalParams.specPDeriv`: sine/cosine envelope coefficients `P(λ)`,
  `Q(λ)` of `charFn` and the derivative `P'(λ)`.
- `Papers.arxiv_2410_19018.PhysicalParams.charFn_eq_specP_specQ`: decomposition of `charFn`
  in terms of `specP` and `specQ`.
- `Papers.arxiv_2410_19018.PhysicalParams.charFn_continuousOn`: continuity of `charFn` on
  closed intervals where `λ² + ψ₁ > 0` and `λ² + ψ₂ > 0`.
- `Papers.arxiv_2410_19018.PhysicalParams.hasDerivAt_specP`: differentiability of `specP` with
  derivative `specPDeriv`.
- `Papers.arxiv_2410_19018.PhysicalParams.specPDeriv_sign_of_root`: asymptotic root-derivative
  sign alternation for `specP` when `1 + \bar{R} Pe₁ / \bar{\alpha} > 0`.

## Source correspondence

- `Paper_GUDRDT_23Oct2024.tex`:
  - Section 4 (`\eqref{Tangbis}`--`\eqref{OtroAuxbis}`, lines 560--714): `specP`, `specQ`,
    `specPDeriv`, `charFn_continuousOn`, `hasDerivAt_specP`, `specPDeriv_sign_of_root`.
-/

namespace Papers.arxiv_2410_19018

public section

namespace PhysicalParams
/-! ### Continuity and Derivatives of the Spectral Envelope (`Section \ref{Autovalores}`) -/

private lemma continuousOn_iface_lin (p : PhysicalParams) (a b : ℝ) {s : Set ℝ}
    (hω1 : ContinuousOn p.omega1 s) (hω1_ne : ∀ x ∈ s, p.omega1 x ≠ 0) :
    ContinuousOn (fun x ↦ Real.sin (p.omega1 x * p.lBar) *
        (a * (p.biBar1 / p.omega1 x) - b * p.omega1 x) +
        Real.cos (p.omega1 x * p.lBar) * (a + b * p.biBar1)) s :=
  ((Real.continuous_sin.continuousOn.comp (hω1.mul continuousOn_const) (Set.mapsTo_univ _ _)).mul
    ((continuousOn_const.mul (continuousOn_const.div hω1 hω1_ne)).sub
      (continuousOn_const.mul hω1))).add
    ((Real.continuous_cos.continuousOn.comp (hω1.mul continuousOn_const)
      (Set.mapsTo_univ _ _)).mul continuousOn_const)

/-- Continuity of `charFn` on any closed interval `[a, b]` with `a ≥ 0`, `a² + ψ₁ > 0`, and
`a² + ψ₂ > 0`. -/
theorem charFn_continuousOn (p : PhysicalParams) {a b : ℝ}
    (ha1 : 0 < a ^ 2 + p.psi1) (ha2 : 0 < a ^ 2 + p.psi2) (ha0 : 0 ≤ a) :
    ContinuousOn p.charFn (Set.Icc a b) := by
  have hpos1 : ∀ x ∈ Set.Icc a b, 0 < x ^ 2 + p.psi1 := fun x hx ↦ by
    linarith only [ha1, pow_le_pow_left₀ ha0 hx.1 2]
  have hpos2 : ∀ x ∈ Set.Icc a b, 0 < x ^ 2 + p.psi2 := fun x hx ↦ by
    linarith only [ha2, pow_le_pow_left₀ ha0 hx.1 2]
  have hω1_cont : ContinuousOn p.omega1 (Set.Icc a b) := by
    rw [show p.omega1 = fun x ↦ Real.sqrt ((x ^ 2 + p.psi1) / p.alphaBar) from
      funext p.omega1_def]
    exact (((continuous_pow 2).add continuous_const).div_const p.alphaBar).sqrt.continuousOn
  have hω2_cont : ContinuousOn p.omega2 (Set.Icc a b) := by
    rw [show p.omega2 = fun x ↦ Real.sqrt (x ^ 2 + p.psi2) from funext p.omega2_def]
    exact ((continuous_pow 2).add continuous_const).sqrt.continuousOn
  have hω1_ne : ∀ x ∈ Set.Icc a b, p.omega1 x ≠ 0 :=
    fun x hx ↦ ne_of_gt (p.omega1_pos (hpos1 x hx))
  have hω2_ne : ∀ x ∈ Set.Icc a b, p.omega2 x ≠ 0 :=
    fun x hx ↦ ne_of_gt (p.omega2_pos (hpos2 x hx))
  have hC0 : ContinuousOn p.interfaceC0 (Set.Icc a b) := by
    rw [show p.interfaceC0 = _ from funext p.interfaceC0_def]
    exact p.continuousOn_iface_lin p.phi p.mu hω1_cont hω1_ne
  have hD0 : ContinuousOn p.interfaceD0 (Set.Icc a b) := by
    rw [show p.interfaceD0 = _ from funext p.interfaceD0_def]
    exact p.continuousOn_iface_lin p.eta p.varphi hω1_cont hω1_ne
  rw [show p.charFn = fun x ↦
      (p.omega2 x * p.interfaceC0 x + p.biBar2 * (p.interfaceD0 x / p.omega2 x)) *
        Real.sin (p.omega2 x * (1 - p.lBar)) +
      (p.biBar2 * p.interfaceC0 x - p.omega2 x * (p.interfaceD0 x / p.omega2 x)) *
        Real.cos (p.omega2 x * (1 - p.lBar)) from funext p.charFn_def]
  exact (((hω2_cont.mul hC0).add (continuousOn_const.mul (hD0.div hω2_cont hω2_ne))).mul
      (Real.continuous_sin.continuousOn.comp (hω2_cont.mul continuousOn_const)
        (Set.mapsTo_univ _ _))).add
    (((continuousOn_const.mul hC0).sub (hω2_cont.mul (hD0.div hω2_cont hω2_ne))).mul
      (Real.continuous_cos.continuousOn.comp (hω2_cont.mul continuousOn_const)
        (Set.mapsTo_univ _ _)))

private lemma hasDerivAt_omega1 (p : PhysicalParams) {x : ℝ} (hx : 0 < x ^ 2 + p.psi1) :
    HasDerivAt p.omega1 (x / (p.alphaBar * p.omega1 x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + p.psi1) / p.alphaBar)
      ((2 * x) / p.alphaBar) x := by
    simpa using (((hasDerivAt_pow 2 x).add_const p.psi1).div_const p.alphaBar)
  have hω : p.omega1 x ≠ 0 := ne_of_gt (p.omega1_pos hx)
  have h2 := h1.sqrt (ne_of_gt (div_pos hx p.alphaBar_pos))
  rw [show p.omega1 = fun t ↦ Real.sqrt ((t ^ 2 + p.psi1) / p.alphaBar) from funext p.omega1_def]
  convert h2 using 1; field_simp [hω, ne_of_gt p.alphaBar_pos]

private lemma hasDerivAt_omega2 (p : PhysicalParams) {x : ℝ} (hx : 0 < x ^ 2 + p.psi2) :
    HasDerivAt p.omega2 (x / p.omega2 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + p.psi2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const p.psi2
  have hω : p.omega2 x ≠ 0 := ne_of_gt (p.omega2_pos hx)
  have h2 := h1.sqrt (ne_of_gt hx)
  rw [show p.omega2 = fun t ↦ Real.sqrt (t ^ 2 + p.psi2) from funext p.omega2_def]
  convert h2 using 1; field_simp [hω]

private noncomputable def modeU (p : PhysicalParams) (x : ℝ) : ℝ :=
  Real.cos (p.omega1 x * p.lBar) + (p.biBar1 / p.omega1 x) * Real.sin (p.omega1 x * p.lBar)

private noncomputable def modeV (p : PhysicalParams) (x : ℝ) : ℝ :=
  -p.omega1 x * Real.sin (p.omega1 x * p.lBar) + p.biBar1 * Real.cos (p.omega1 x * p.lBar)

private noncomputable def modeUDeriv (p : PhysicalParams) (x : ℝ) : ℝ :=
  (x / (p.alphaBar * p.omega1 x)) *
    ((p.lBar / p.omega1 x) * p.modeV x -
      (p.biBar1 / p.omega1 x ^ 2) * Real.sin (p.omega1 x * p.lBar))

private noncomputable def modeVDeriv (p : PhysicalParams) (x : ℝ) : ℝ :=
  (x / (p.alphaBar * p.omega1 x)) *
    (-p.omega1 x * p.lBar * p.modeU x - Real.sin (p.omega1 x * p.lBar))

private lemma hasDerivAt_modeU (p : PhysicalParams) {x : ℝ} (hx : 0 < x ^ 2 + p.psi1) :
    HasDerivAt p.modeU (p.modeUDeriv x) x := by
  have hω1 := p.hasDerivAt_omega1 hx
  have hω1_ne : p.omega1 x ≠ 0 := ne_of_gt (p.omega1_pos hx)
  have harg := hω1.mul_const p.lBar
  have hinv := (hasDerivAt_const x p.biBar1).fun_div hω1 hω1_ne
  refine (harg.cos.fun_add (hinv.fun_mul harg.sin)).congr_deriv ?_
  dsimp only [modeUDeriv, modeV]; field_simp [hω1_ne, ne_of_gt p.alphaBar_pos]; ring

private lemma hasDerivAt_modeV (p : PhysicalParams) {x : ℝ} (hx : 0 < x ^ 2 + p.psi1) :
    HasDerivAt p.modeV (p.modeVDeriv x) x := by
  have hω1 := p.hasDerivAt_omega1 hx
  have hω1_ne : p.omega1 x ≠ 0 := ne_of_gt (p.omega1_pos hx)
  have harg := hω1.mul_const p.lBar
  refine ((hω1.fun_neg.fun_mul harg.sin).fun_add (harg.cos.const_mul p.biBar1)).congr_deriv ?_
  dsimp only [modeVDeriv, modeU]; field_simp [hω1_ne, ne_of_gt p.alphaBar_pos]; ring

/-- Sine-coefficient envelope `P(λ) = ω₂(λ) C₀(λ) + \bar{Bi}₂ D₀(λ) / ω₂(λ)` of `charFn`. -/
noncomputable def specP (p : PhysicalParams) (x : ℝ) : ℝ :=
  p.omega2 x * p.interfaceC0 x + p.biBar2 * (p.interfaceD0 x / p.omega2 x)

/-- Cosine-coefficient envelope `Q(λ) = \bar{Bi}₂ C₀(λ) - D₀(λ)` of `charFn`. -/
noncomputable def specQ (p : PhysicalParams) (x : ℝ) : ℝ :=
  p.biBar2 * p.interfaceC0 x - p.omega2 x * (p.interfaceD0 x / p.omega2 x)

/-- Derivative `P'(λ)` of the spectral sine-coefficient envelope `specP`. -/
noncomputable def specPDeriv (p : PhysicalParams) (x : ℝ) : ℝ :=
  ((x / p.omega2 x) * p.phi - p.biBar2 * p.eta * (x / p.omega2 x) / p.omega2 x ^ 2) *
      p.modeU x +
    (p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) * p.modeUDeriv x +
    ((x / p.omega2 x) * p.mu - p.biBar2 * p.varphi * (x / p.omega2 x) / p.omega2 x ^ 2) *
      p.modeV x +
    (p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeVDeriv x

/-- Unapplied definition lemma for `specP`. -/
theorem specP_def (p : PhysicalParams) (x : ℝ) :
    p.specP x = p.omega2 x * p.interfaceC0 x + p.biBar2 * (p.interfaceD0 x / p.omega2 x) := by
  rfl

/-- Unapplied definition lemma for `specQ`. -/
theorem specQ_def (p : PhysicalParams) (x : ℝ) :
    p.specQ x = p.biBar2 * p.interfaceC0 x - p.omega2 x * (p.interfaceD0 x / p.omega2 x) := by
  rfl

/-- Unapplied definition lemma for `specPDeriv`. -/
theorem specPDeriv_def (p : PhysicalParams) (x : ℝ) :
    p.specPDeriv x =
      ((x / p.omega2 x) * p.phi - p.biBar2 * p.eta * (x / p.omega2 x) / p.omega2 x ^ 2) *
          (Real.cos (p.omega1 x * p.lBar) +
            (p.biBar1 / p.omega1 x) * Real.sin (p.omega1 x * p.lBar)) +
        (p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) *
          ((x / (p.alphaBar * p.omega1 x)) *
            ((p.lBar / p.omega1 x) * (-p.omega1 x * Real.sin (p.omega1 x * p.lBar) +
                p.biBar1 * Real.cos (p.omega1 x * p.lBar)) -
              (p.biBar1 / p.omega1 x ^ 2) * Real.sin (p.omega1 x * p.lBar))) +
        ((x / p.omega2 x) * p.mu - p.biBar2 * p.varphi * (x / p.omega2 x) / p.omega2 x ^ 2) *
          (-p.omega1 x * Real.sin (p.omega1 x * p.lBar) +
            p.biBar1 * Real.cos (p.omega1 x * p.lBar)) +
        (p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) *
          ((x / (p.alphaBar * p.omega1 x)) * (-p.omega1 x * p.lBar *
              (Real.cos (p.omega1 x * p.lBar) +
                (p.biBar1 / p.omega1 x) * Real.sin (p.omega1 x * p.lBar)) -
              Real.sin (p.omega1 x * p.lBar))) := by
  rfl

/-- Envelope decomposition of `charFn` in terms of `specP` and `specQ`. -/
theorem charFn_eq_specP_specQ (p : PhysicalParams) (x : ℝ) :
    p.charFn x =
      p.specP x * Real.sin (p.omega2 x * (1 - p.lBar)) +
        p.specQ x * Real.cos (p.omega2 x * (1 - p.lBar)) := by
  rw [p.charFn_def, p.specP_def, p.specQ_def]

private lemma specP_eq_mode (p : PhysicalParams) (x : ℝ) :
    p.specP x =
      (p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) * p.modeU x +
        (p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeV x := by
  dsimp only [specP, modeU, modeV]; rw [p.interfaceC0_def, p.interfaceD0_def]; ring

/-- Differentiability of `specP` with derivative `specPDeriv` whenever `x² + ψ₁ > 0` and
`x² + ψ₂ > 0`. -/
theorem hasDerivAt_specP (p : PhysicalParams) {x : ℝ}
    (hx1 : 0 < x ^ 2 + p.psi1) (hx2 : 0 < x ^ 2 + p.psi2) :
    HasDerivAt p.specP (p.specPDeriv x) x := by
  have hω2 := p.hasDerivAt_omega2 hx2
  have hω2_ne : p.omega2 x ≠ 0 := ne_of_gt (p.omega2_pos hx2)
  have hA := (hω2.mul_const p.phi).fun_add
    ((hasDerivAt_const x (p.biBar2 * p.eta)).fun_div hω2 hω2_ne)
  have hB := (hω2.mul_const p.mu).fun_add
    ((hasDerivAt_const x (p.biBar2 * p.varphi)).fun_div hω2 hω2_ne)
  have htot := (hA.fun_mul (p.hasDerivAt_modeU hx1)).fun_add (hB.fun_mul (p.hasDerivAt_modeV hx1))
  rw [show (fun t ↦ (p.omega2 t * p.phi + p.biBar2 * p.eta / p.omega2 t) * p.modeU t +
      (p.omega2 t * p.mu + p.biBar2 * p.varphi / p.omega2 t) * p.modeV t) = p.specP from
    funext fun t ↦ (p.specP_eq_mode t).symm] at htot
  exact htot.congr_deriv (by dsimp only [specPDeriv]; ring)

/-! ### Asymptotic Estimates and Root-Derivative Sign Analysis -/

private noncomputable def specDet (p : PhysicalParams) : ℝ := p.varphi * p.phi - p.eta * p.mu
private noncomputable def specInvMu (p : PhysicalParams) : ℝ := if p.mu = 0 then 0 else 1 / p.mu
private noncomputable def specBoundM (p : PhysicalParams) : ℝ :=
  1 + |p.biBar1| + |p.biBar2| + p.phi + p.mu + |p.eta| + |p.varphi| + 1
private noncomputable def specBoundP (p : PhysicalParams) : ℝ :=
  1 + p.specDet + 1 / p.specDet + 1 / p.phi + 1 / p.lBar + p.specInvMu
private noncomputable def specAlphaFac (p : PhysicalParams) : ℝ := 1 + p.alphaBar + 1 / p.alphaBar
private noncomputable def specThreshold (p : PhysicalParams) : ℝ :=
  1 + 4 * |p.psi1| + 4 * |p.psi2| + 8192 * p.specAlphaFac ^ 2 * p.specBoundM ^ 8 * p.specBoundP ^ 6

private structure LargeFreqBounds (p : PhysicalParams) (x : ℝ) : Prop where
  hx1 : 1 ≤ x
  hp1 : 0 < x ^ 2 + p.psi1
  hp2 : 0 < x ^ 2 + p.psi2
  hω1_pos : 0 < p.omega1 x
  hω2_pos : 0 < p.omega2 x
  hω1_ge1 : 1 ≤ p.omega1 x
  hω2_ge1 : 1 ≤ p.omega2 x
  hx_div_ω2 : x / p.omega2 x ≤ 2
  hω2_le_2x : p.omega2 x ≤ 2 * x
  hx_sq_ω1 : x ^ 2 ≤ 2 * (p.alphaBar * p.omega1 x ^ 2)
  hratio_ge : 1 / 2 ≤ (p.omega2 x / p.omega1 x) * (x / (p.alphaBar * p.omega1 x))
  hω2_big : 4096 * p.specAlphaFac ^ 2 * p.specBoundM ^ 8 * p.specBoundP ^ 6 ≤ p.omega2 x ^ 2
  hω1_big : 4096 * p.specAlphaFac * p.specBoundM ^ 8 * p.specBoundP ^ 6 ≤ p.omega1 x ^ 2
  hD_pos : 0 < p.specDet
  hphi_pos : 0 < p.phi
  hmu_nn : 0 ≤ p.mu
  hinvMu_nn : 0 ≤ p.specInvMu
  hM_ge1 : 1 ≤ p.specBoundM
  hP_ge1 : 1 ≤ p.specBoundP
  hα_ge1 : 1 ≤ p.specAlphaFac
  hbi1_le : |p.biBar1| ≤ p.specBoundM
  hbi2_le : |p.biBar2| ≤ p.specBoundM
  hphi_le : p.phi ≤ p.specBoundM
  hmu_le : p.mu ≤ p.specBoundM
  heta_le : |p.eta| ≤ p.specBoundM
  hvarphi_le : |p.varphi| ≤ p.specBoundM
  hD_le : p.specDet ≤ p.specBoundP
  hDinv_le : 1 / p.specDet ≤ p.specBoundP
  hphiInv_le : 1 / p.phi ≤ p.specBoundP
  hlInv_le : 1 / p.lBar ≤ p.specBoundP
  hinvMu_le : p.specInvMu ≤ p.specBoundP

private lemma abs_mul_le_sq {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a * b| ≤ M ^ 2 := by
  rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) hM

private lemma bound_le_omega1_sq (p : PhysicalParams) {x c : ℝ} {a b : ℕ}
    (hs : LargeFreqBounds p x) (hc : c ≤ 4096) (ha : a ≤ 8) (hb : b ≤ 6) :
    c * p.specBoundM ^ a * p.specBoundP ^ b ≤ p.omega1 x ^ 2 := by
  have hM_nn : 0 ≤ p.specBoundM := by linarith only [hs.hM_ge1]
  have hP_nn : 0 ≤ p.specBoundP := by linarith only [hs.hP_ge1]
  have ha' := pow_le_pow_right₀ hs.hM_ge1 ha; have hb' := pow_le_pow_right₀ hs.hP_ge1 hb
  calc c * p.specBoundM ^ a * p.specBoundP ^ b
      ≤ 4096 * p.specBoundM ^ 8 * p.specBoundP ^ 6 := by gcongr
    _ = 4096 * 1 * p.specBoundM ^ 8 * p.specBoundP ^ 6 := by ring
    _ ≤ 4096 * p.specAlphaFac * p.specBoundM ^ 8 * p.specBoundP ^ 6 := by gcongr; exact hs.hα_ge1
    _ ≤ p.omega1 x ^ 2 := hs.hω1_big

private lemma bound_le_omega2_sq (p : PhysicalParams) {x c : ℝ} {k a b : ℕ}
    (hs : LargeFreqBounds p x) (hc : c ≤ 4096) (hk : k ≤ 2) (ha : a ≤ 8) (hb : b ≤ 6) :
    c * p.specAlphaFac ^ k * p.specBoundM ^ a * p.specBoundP ^ b ≤ p.omega2 x ^ 2 := by
  have hα_nn : 0 ≤ p.specAlphaFac := by linarith only [hs.hα_ge1]
  have hM_nn : 0 ≤ p.specBoundM := by linarith only [hs.hM_ge1]
  have hP_nn : 0 ≤ p.specBoundP := by linarith only [hs.hP_ge1]
  have hk' := pow_le_pow_right₀ hs.hα_ge1 hk
  have ha' := pow_le_pow_right₀ hs.hM_ge1 ha; have hb' := pow_le_pow_right₀ hs.hP_ge1 hb
  calc c * p.specAlphaFac ^ k * p.specBoundM ^ a * p.specBoundP ^ b
      ≤ 4096 * p.specAlphaFac ^ 2 * p.specBoundM ^ 8 * p.specBoundP ^ 6 := by gcongr
    _ ≤ p.omega2 x ^ 2 := hs.hω2_big

private lemma phi_pos_of_det (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) : 0 < p.phi := by
  have hδ_eq : p.delta = 1 + p.RBar * (p.pe1 / (2 * p.alphaBar)) := rfl
  have hphi_eq : p.phi = p.xi * p.delta := rfl
  have hδ : 0 < p.delta := by
    rw [hδ_eq]
    linarith only [hdet, show p.RBar * (p.pe1 / (2 * p.alphaBar)) =
      (p.RBar * p.pe1 / p.alphaBar) / 2 by ring]
  rw [hphi_eq]; exact mul_pos p.xi_pos hδ

private lemma largeFreqBounds_of_ge (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) {x : ℝ} (hx : p.specThreshold ≤ x) :
    LargeFreqBounds p x := by
  have hα := p.alphaBar_pos; have hl := p.lBar_pos; have hξ := p.xi_pos
  have hmu_nn : 0 ≤ p.mu := mul_nonneg (le_of_lt hξ) p.RBar_nonneg
  have hphi_pos : 0 < p.phi := p.phi_pos_of_det hdet
  have hD_pos : 0 < p.specDet := (div_pos_iff_of_pos_right hα).mp (p.weight_det_pos hdet)
  have hinvMu_nn : 0 ≤ p.specInvMu := by dsimp only [specInvMu]; split_ifs <;> positivity
  set αF := p.specAlphaFac; set M := p.specBoundM; set P_aux := p.specBoundP
  have hα_ge1 : 1 ≤ αF := by
    dsimp only [αF, specAlphaFac]
    linarith only [show 0 ≤ p.alphaBar + 1 / p.alphaBar by positivity]
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M, specBoundM]
    linarith only [show 0 ≤ |p.biBar1| + |p.biBar2| + p.phi + p.mu + |p.eta| + |p.varphi| + 1 by
      positivity]
  have hP_ge1 : 1 ≤ P_aux := by
    dsimp only [P_aux, specBoundP]
    linarith only [show 0 ≤ p.specDet + 1 / p.specDet + 1 / p.phi + 1 / p.lBar + p.specInvMu by
      positivity]
  have hcore_nn : 0 ≤ 8192 * αF ^ 2 * M ^ 8 * P_aux ^ 6 := by positivity
  have hK1 : 1 ≤ p.specThreshold := by
    dsimp only [specThreshold]; linarith only [abs_nonneg p.psi1, abs_nonneg p.psi2, hcore_nn]
  have hx1 : 1 ≤ x := le_trans hK1 hx
  have hx_sq : p.specThreshold ≤ x ^ 2 := by
    have h1 := le_mul_of_one_le_right (by linarith only [hK1]) hK1
    have h2 := mul_le_mul hx hx (by linarith only [hK1]) (by linarith only [hx1])
    linarith only [h1, h2, show x * x = x ^ 2 by ring]
  have hψ1_sq : 4 * |p.psi1| ≤ x ^ 2 := by
    dsimp only [specThreshold] at hx_sq; linarith only [hx_sq, abs_nonneg p.psi2, hcore_nn]
  have hψ2_sq : 4 * |p.psi2| ≤ x ^ 2 := by
    dsimp only [specThreshold] at hx_sq; linarith only [hx_sq, abs_nonneg p.psi1, hcore_nn]
  have hC_sq : 8192 * αF ^ 2 * M ^ 8 * P_aux ^ 6 ≤ x ^ 2 := by
    dsimp only [specThreshold] at hx_sq; linarith only [hx_sq, abs_nonneg p.psi1, abs_nonneg p.psi2]
  have hp1_low : (3 / 4) * x ^ 2 ≤ x ^ 2 + p.psi1 := by linarith only [hψ1_sq, neg_abs_le p.psi1]
  have hp1_high : x ^ 2 + p.psi1 ≤ (5 / 4) * x ^ 2 := by linarith only [hψ1_sq, le_abs_self p.psi1]
  have hp2_low : (3 / 4) * x ^ 2 ≤ x ^ 2 + p.psi2 := by linarith only [hψ2_sq, neg_abs_le p.psi2]
  have hp2_high : x ^ 2 + p.psi2 ≤ (5 / 4) * x ^ 2 := by linarith only [hψ2_sq, le_abs_self p.psi2]
  have hx_sq_ge1 : 1 ≤ x ^ 2 := by nlinarith only [hx1]
  have hp1 : 0 < x ^ 2 + p.psi1 := by linarith only [hp1_low, hx_sq_ge1]
  have hp2 : 0 < x ^ 2 + p.psi2 := by linarith only [hp2_low, hx_sq_ge1]
  have hω1_pos := p.omega1_pos hp1; have hω2_pos := p.omega2_pos hp2
  have hω2_sq_ge : (1 / 2) * x ^ 2 ≤ p.omega2 x ^ 2 := by
    rw [p.omega2_sq (le_of_lt hp2)]; linarith only [hp2_low, hx_sq_ge1]
  have hω2_big : 4096 * αF ^ 2 * M ^ 8 * P_aux ^ 6 ≤ p.omega2 x ^ 2 := by
    linarith only [hC_sq, hω2_sq_ge]
  have hω1_sq_prod : (1 / 2) * x ^ 2 ≤ p.alphaBar * p.omega1 x ^ 2 := by
    rw [p.alphaBar_mul_omega1_sq (le_of_lt hp1)]; linarith only [hp1_low, hx_sq_ge1]
  have hω1_big : 4096 * αF * M ^ 8 * P_aux ^ 6 ≤ p.omega1 x ^ 2 := by
    have hα_le : p.alphaBar ≤ αF := by
      dsimp only [αF, specAlphaFac]; linarith only [show 0 ≤ 1 + 1 / p.alphaBar by positivity]
    have hmul : p.alphaBar * (4096 * αF * M ^ 8 * P_aux ^ 6) ≤ p.alphaBar * p.omega1 x ^ 2 := by
      calc p.alphaBar * (4096 * αF * M ^ 8 * P_aux ^ 6)
          ≤ αF * (4096 * αF * M ^ 8 * P_aux ^ 6) := by gcongr
        _ = 4096 * αF ^ 2 * M ^ 8 * P_aux ^ 6 := by ring
        _ ≤ (1 / 2) * x ^ 2 := by linarith only [hC_sq]
        _ ≤ p.alphaBar * p.omega1 x ^ 2 := hω1_sq_prod
    exact (mul_le_mul_iff_right₀ hα).mp hmul
  have hM8 : 1 ≤ M ^ 8 := one_le_pow₀ hM_ge1; have hP6 : 1 ≤ P_aux ^ 6 := one_le_pow₀ hP_ge1
  have hω1_ge1 : 1 ≤ p.omega1 x := by
    have h1 : (1 : ℝ) ≤ 4096 * αF * M ^ 8 * P_aux ^ 6 := by
      calc (1 : ℝ) = (1 * 1) * 1 * 1 := by norm_num
        _ ≤ (4096 * αF) * M ^ 8 * P_aux ^ 6 := by gcongr; norm_num
        _ = 4096 * αF * M ^ 8 * P_aux ^ 6 := by ring
    nlinarith only [hω1_pos, show (1 : ℝ) ^ 2 ≤ p.omega1 x ^ 2 by linarith only [h1, hω1_big]]
  have hω2_ge1 : 1 ≤ p.omega2 x := by
    have hα2 : 1 ≤ αF ^ 2 := one_le_pow₀ hα_ge1
    have h1 : (1 : ℝ) ≤ 4096 * αF ^ 2 * M ^ 8 * P_aux ^ 6 := by
      calc (1 : ℝ) = (1 * 1) * 1 * 1 := by norm_num
        _ ≤ (4096 * αF ^ 2) * M ^ 8 * P_aux ^ 6 := by gcongr; norm_num
        _ = 4096 * αF ^ 2 * M ^ 8 * P_aux ^ 6 := by ring
    nlinarith only [hω2_pos, show (1 : ℝ) ^ 2 ≤ p.omega2 x ^ 2 by linarith only [h1, hω2_big]]
  have hx_div_ω2 : x / p.omega2 x ≤ 2 := by
    rw [div_le_iff₀ hω2_pos]
    have hsq : x ^ 2 ≤ (2 * p.omega2 x) ^ 2 := by
      linarith only [hω2_sq_ge, sq_nonneg x, show (2 * p.omega2 x) ^ 2 = 4 * p.omega2 x ^ 2 by ring]
    nlinarith only [hx1, hω2_pos, hsq]
  have hω2_le_2x : p.omega2 x ≤ 2 * x := by
    have hsq : p.omega2 x ^ 2 ≤ (2 * x) ^ 2 := by
      rw [p.omega2_sq (le_of_lt hp2)]; linarith only [hp2_high, hx_sq_ge1]
    nlinarith only [hx1, hω2_pos, hsq]
  have hratio_ge : 1 / 2 ≤ (p.omega2 x / p.omega1 x) * (x / (p.alphaBar * p.omega1 x)) := by
    have h34 : (3 / 4) * x ≤ p.omega2 x := by
      have hsq : ((3 / 4) * x) ^ 2 ≤ p.omega2 x ^ 2 := by
        rw [p.omega2_sq (le_of_lt hp2)]; linarith only [hp2_low, hx_sq_ge1]
      nlinarith only [hx1, hω2_pos, hsq]
    have hαω_le : p.alphaBar * p.omega1 x ^ 2 ≤ (3 / 2) * x ^ 2 := by
      rw [p.alphaBar_mul_omega1_sq (le_of_lt hp1)]; linarith only [hp1_high, hx_sq_ge1]
    have hprod : (1 / 2) * (p.alphaBar * p.omega1 x ^ 2) ≤ p.omega2 x * x := by
      calc (1 / 2) * (p.alphaBar * p.omega1 x ^ 2)
          ≤ (3 / 4) * x ^ 2 := by linarith only [hαω_le]
        _ = (3 / 4) * x * x := by ring
        _ ≤ p.omega2 x * x := mul_le_mul_of_nonneg_right h34 (by linarith only [hx1])
    calc 1 / 2 ≤ (p.omega2 x * x) / (p.alphaBar * p.omega1 x ^ 2) :=
          (le_div_iff₀ (mul_pos hα (sq_pos_of_pos hω1_pos))).mpr hprod
      _ = (p.omega2 x / p.omega1 x) * (x / (p.alphaBar * p.omega1 x)) := by ring
  refine ⟨hx1, hp1, hp2, hω1_pos, hω2_pos, hω1_ge1, hω2_ge1, hx_div_ω2, hω2_le_2x,
    by linarith only [hω1_sq_prod], hratio_ge, hω2_big, hω1_big, hD_pos, hphi_pos, hmu_nn,
    hinvMu_nn, hM_ge1, hP_ge1, hα_ge1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (dsimp only [specBoundM]; linarith only [abs_nonneg p.biBar1, abs_nonneg p.biBar2,
        hphi_pos, hmu_nn, abs_nonneg p.eta, abs_nonneg p.varphi])
    | (dsimp only [specBoundP]; linarith only [hD_pos, div_pos one_pos hD_pos,
        div_pos one_pos hphi_pos, div_pos one_pos hl, hinvMu_nn])

private lemma two_M_sq_le_mul_omega2_sq {p : PhysicalParams} {x c : ℝ}
    (hs : LargeFreqBounds p x) (hc_pos : 0 < c) (hc_inv : 1 / c ≤ p.specBoundP) :
    2 * p.specBoundM ^ 2 ≤ c * p.omega2 x ^ 2 := by
  have hM_nn : 0 ≤ p.specBoundM := by linarith only [hs.hM_ge1]
  have hmul : 2 * p.specBoundM ^ 2 * (1 / c) ≤ p.omega2 x ^ 2 := by
    calc 2 * p.specBoundM ^ 2 * (1 / c) ≤ 2 * p.specBoundM ^ 2 * p.specBoundP := by gcongr
      _ = 2 * p.specAlphaFac ^ 0 * p.specBoundM ^ 2 * p.specBoundP ^ 1 := by ring
      _ ≤ p.omega2 x ^ 2 := p.bound_le_omega2_sq hs (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
  calc 2 * p.specBoundM ^ 2 = c * (2 * p.specBoundM ^ 2 * (1 / c)) := by
        field_simp [ne_of_gt hc_pos]
    _ ≤ c * p.omega2 x ^ 2 := mul_le_mul_of_nonneg_left hmul (le_of_lt hc_pos)

private lemma cramer_abs_bound {a b ω₂ bi2 W D M q : ℝ}
    (hD_pos : 0 < D) (hq_pos : 0 < q) (hW_pos : 0 < W) (hW_ge : ω₂ ^ 2 ≤ W)
    (hM_ge1 : 1 ≤ M) (hM2_le : M ^ 2 ≤ ω₂ ^ 2) (ha : |a| ≤ M) (hb : |b| ≤ M) (hbi2 : |bi2| ≤ M) :
    |((a * ω₂ ^ 2 + b * bi2) / (D * W)) * q| ≤ ((2 * M) / D) * q := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  rw [abs_mul, abs_of_pos hq_pos, abs_div, abs_of_pos (mul_pos hD_pos hW_pos)]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos)
  rw [div_le_div_iff₀ (mul_pos hD_pos hW_pos) hD_pos]
  have hprod : |b * bi2| ≤ M * ω₂ ^ 2 := by
    have hM_le : M ≤ ω₂ ^ 2 := le_trans (le_self_pow₀ hM_ge1 (by norm_num)) hM2_le
    calc |b * bi2| ≤ M ^ 2 := abs_mul_le_sq (le_of_lt hM_pos) hb hbi2
      _ = M * M := sq M
      _ ≤ M * ω₂ ^ 2 := by gcongr
  have haω : |a * ω₂ ^ 2| ≤ M * ω₂ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ω₂)]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have hnum : |a * ω₂ ^ 2 + b * bi2| ≤ 2 * M * ω₂ ^ 2 :=
    le_trans (abs_add_le _ _) (by linarith only [haω, hprod])
  calc |a * ω₂ ^ 2 + b * bi2| * D ≤ (2 * M * ω₂ ^ 2) * D :=
        mul_le_mul_of_nonneg_right hnum (le_of_lt hD_pos)
    _ = 2 * M * (D * ω₂ ^ 2) := by ring
    _ ≤ 2 * M * (D * W) := by gcongr

private lemma root_c0_d0_eq (p : PhysicalParams) {x s q : ℝ}
    (hω2_ne : p.omega2 x ≠ 0) (hP0 : p.specP x = 0) (hq_def : -p.specQ x = s * q) :
    p.interfaceC0 x = -(s * ((p.biBar2 / (p.omega2 x ^ 2 + p.biBar2 ^ 2)) * q)) ∧
    p.interfaceD0 x = s * ((p.omega2 x ^ 2 / (p.omega2 x ^ 2 + p.biBar2 ^ 2)) * q) := by
  set C₀ := p.interfaceC0 x; set D₀ := p.interfaceD0 x; set W := p.omega2 x ^ 2 + p.biBar2 ^ 2
  have hW_ne : W ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hω2_ne) (sq_nonneg _))
  have hP_rel : p.omega2 x ^ 2 * C₀ + p.biBar2 * D₀ = 0 := by
    have h1 : p.omega2 x * C₀ + p.biBar2 * (D₀ / p.omega2 x) = 0 := by
      dsimp only [C₀, D₀]; rw [← p.specP_def]; exact hP0
    calc p.omega2 x ^ 2 * C₀ + p.biBar2 * D₀
        = p.omega2 x * (p.omega2 x * C₀ + p.biBar2 * (D₀ / p.omega2 x)) := by field_simp [hω2_ne]
      _ = 0 := by rw [h1, mul_zero]
  have hQ_rel : p.biBar2 * C₀ - D₀ = -(s * q) := by
    have h1 : p.biBar2 * C₀ - D₀ = p.specQ x := by
      dsimp only [specQ, C₀, D₀]; rw [mul_div_cancel₀ _ hω2_ne]
    linarith only [h1, hq_def]
  refine ⟨?_, ?_⟩
  · apply (mul_right_inj' hW_ne).mp; dsimp only [W]; field_simp [hW_ne]
    linear_combination hP_rel + p.biBar2 * hQ_rel
  · apply (mul_right_inj' hW_ne).mp; dsimp only [W]; field_simp [hW_ne]
    linear_combination p.biBar2 * hP_rel - p.omega2 x ^ 2 * hQ_rel

private lemma cramer_solve {D W c1 c2 a b U C₀ D₀ : ℝ}
    (hD : D ≠ 0) (hW : W ≠ 0) (h1 : D * U = a * C₀ + b * D₀)
    (hC : C₀ = -(c1 / W)) (hD0 : D₀ = c2 / W) :
    U = (b * c2 - a * c1) / (D * W) := by
  apply (mul_right_inj' (mul_ne_zero hD hW)).mp
  calc (D * W) * U = W * (D * U) := by ring
    _ = a * (W * C₀) + b * (W * D₀) := by rw [h1]; ring
    _ = b * c2 - a * c1 := by rw [hC, hD0]; field_simp [hW]; ring
    _ = (D * W) * ((b * c2 - a * c1) / (D * W)) := by field_simp [hD, hW]

private structure ModeBoundsAtRoot (p : PhysicalParams) (x s q : ℝ) : Prop where
  hq_pos : 0 < q
  hW_pos : 0 < p.omega2 x ^ 2 + p.biBar2 ^ 2
  hW_ge : p.omega2 x ^ 2 ≤ p.omega2 x ^ 2 + p.biBar2 ^ 2
  hW_le : p.omega2 x ^ 2 + p.biBar2 ^ 2 ≤ 2 * p.omega2 x ^ 2
  hC0_eq : p.interfaceC0 x = -(s * ((p.biBar2 / (p.omega2 x ^ 2 + p.biBar2 ^ 2)) * q))
  hU_eq : s * p.modeU x =
    -((p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) /
      (p.specDet * (p.omega2 x ^ 2 + p.biBar2 ^ 2))) * q
  hV_eq : s * p.modeV x =
    ((p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) /
      (p.specDet * (p.omega2 x ^ 2 + p.biBar2 ^ 2))) * q
  hV_lb : (p.phi / (4 * p.specDet)) * q ≤ s * p.modeV x
  hU_abs : |p.modeU x| ≤ ((2 * p.specBoundM) / p.specDet) * q
  hV_abs : |p.modeV x| ≤ ((2 * p.specBoundM) / p.specDet) * q
  hsin_q : |Real.sin (p.omega1 x * p.lBar)| ≤
    ((6 * p.specBoundM ^ 2) / (p.specDet * p.omega1 x)) * q

private lemma modeBoundsAtRoot_of_bounds (p : PhysicalParams) {x s : ℝ} (hs : LargeFreqBounds p x)
    (hspm : s = 1 ∨ s = -1) (hP0 : p.specP x = 0) (hq_pos : 0 < s * (-p.specQ x)) :
    ModeBoundsAtRoot p x s (s * (-p.specQ x)) := by
  set q := s * (-p.specQ x); set D := p.specDet; set M := p.specBoundM
  set W := p.omega2 x ^ 2 + p.biBar2 ^ 2
  have hD_pos : 0 < D := hs.hD_pos
  have hphi_pos := hs.hphi_pos; have hω1_pos := hs.hω1_pos; have hω2_pos := hs.hω2_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hs.hM_ge1
  have hs_sq : s ^ 2 = 1 := by rcases hspm with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hspm with rfl | rfl <;> norm_num
  have hQ_eq_sq : -p.specQ x = s * q := by
    calc -p.specQ x = s ^ 2 * (-p.specQ x) := by rw [hs_sq, one_mul]
      _ = s * q := by dsimp only [q]; ring
  have hω1_ne : p.omega1 x ≠ 0 := ne_of_gt hω1_pos
  have hω2_ne : p.omega2 x ≠ 0 := ne_of_gt hω2_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  obtain ⟨hC0_eq, hD0_eq⟩ := p.root_c0_d0_eq hω2_ne hP0 hQ_eq_sq
  have hW_pos : 0 < W := add_pos_of_pos_of_nonneg (sq_pos_of_pos hω2_pos) (sq_nonneg _)
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  have hW_ge : p.omega2 x ^ 2 ≤ W := by dsimp only [W]; linarith only [sq_nonneg p.biBar2]
  have hM2_le_ω2 : M ^ 2 ≤ p.omega2 x ^ 2 := by
    simpa using p.bound_le_omega2_sq hs (c := 1) (k := 0) (a := 2) (b := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2M2_le_phiω2 := two_M_sq_le_mul_omega2_sq hs hphi_pos hs.hphiInv_le
  have hW_le : W ≤ 2 * p.omega2 x ^ 2 := by
    have hbi2 : p.biBar2 ^ 2 ≤ M ^ 2 := by
      calc p.biBar2 ^ 2 = |p.biBar2| ^ 2 := (sq_abs _).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs.hbi2_le 2
    dsimp only [W]; linarith only [hbi2, hM2_le_ω2]
  have hC0_uv : p.interfaceC0 x = p.phi * p.modeU x + p.mu * p.modeV x := by
    dsimp only [modeU, modeV]; rw [p.interfaceC0_def]; ring
  have hD0_uv : p.interfaceD0 x = p.eta * p.modeU x + p.varphi * p.modeV x := by
    dsimp only [modeU, modeV]; rw [p.interfaceD0_def]; ring
  have hC0_w : p.interfaceC0 x = -((s * p.biBar2 * q) / W) := by rw [hC0_eq]; ring
  have hD0_w : p.interfaceD0 x = (s * p.omega2 x ^ 2 * q) / W := by rw [hD0_eq]; ring
  have hU_eq : s * p.modeU x =
      -((p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) / (D * W)) * q := by
    have h1 : D * (s * p.modeU x) =
        (s * p.varphi) * p.interfaceC0 x + (-s * p.mu) * p.interfaceD0 x := by
      dsimp only [D, specDet]; rw [hC0_uv, hD0_uv]; ring
    rw [cramer_solve hD_ne hW_ne h1 hC0_w hD0_w]
    calc ((-s * p.mu) * (s * p.omega2 x ^ 2 * q) - (s * p.varphi) * (s * p.biBar2 * q)) / (D * W)
        = -(s ^ 2 * ((p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) / (D * W)) * q) := by ring
      _ = -((p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) / (D * W)) * q := by rw [hs_sq]; ring
  have hV_eq : s * p.modeV x =
      ((p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) / (D * W)) * q := by
    have h1 : D * (s * p.modeV x) =
        (-s * p.eta) * p.interfaceC0 x + (s * p.phi) * p.interfaceD0 x := by
      dsimp only [D, specDet]; rw [hC0_uv, hD0_uv]; ring
    rw [cramer_solve hD_ne hW_ne h1 hC0_w hD0_w]
    calc ((s * p.phi) * (s * p.omega2 x ^ 2 * q) - (-s * p.eta) * (s * p.biBar2 * q)) / (D * W)
        = s ^ 2 * ((p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) / (D * W)) * q := by ring
      _ = ((p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) / (D * W)) * q := by rw [hs_sq]; ring
  have hV_lb : (p.phi / (4 * D)) * q ≤ s * p.modeV x := by
    rw [hV_eq]
    have hηb := abs_mul_le_sq (le_of_lt hM_pos) hs.heta_le hs.hbi2_le
    have hnum : (p.phi / 2) * p.omega2 x ^ 2 ≤ p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2 := by
      linarith only [neg_abs_le (p.eta * p.biBar2), hηb, h2M2_le_phiω2]
    have hfrac : p.phi / (4 * D) ≤ (p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) / (D * W) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : p.phi * (D * W) ≤ p.phi * (D * (2 * p.omega2 x ^ 2)) := by gcongr
      have h2 : (p.phi / 2) * p.omega2 x ^ 2 * (4 * D) ≤
          (p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) * (4 * D) := by gcongr
      linarith only [h1, h2]
    exact mul_le_mul_of_nonneg_right hfrac (le_of_lt hq_pos)
  have hU_abs : |p.modeU x| ≤ ((2 * M) / D) * q := by
    have hsu : |p.modeU x| = |((p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) / (D * W)) * q| := by
      rw [← one_mul |p.modeU x|, ← hs_abs, ← abs_mul, hU_eq, neg_mul, abs_neg]
    rw [hsu]; exact cramer_abs_bound hD_pos hq_pos hW_pos hW_ge hs.hM_ge1 hM2_le_ω2
      (by rw [abs_of_nonneg hs.hmu_nn]; exact hs.hmu_le) hs.hvarphi_le hs.hbi2_le
  have hV_abs : |p.modeV x| ≤ ((2 * M) / D) * q := by
    have hsv : |p.modeV x| = |((p.phi * p.omega2 x ^ 2 + p.eta * p.biBar2) / (D * W)) * q| := by
      rw [← one_mul |p.modeV x|, ← hs_abs, ← abs_mul, hV_eq]
    rw [hsv]; exact cramer_abs_bound hD_pos hq_pos hW_pos hW_ge hs.hM_ge1 hM2_le_ω2
      (by rw [abs_of_pos hphi_pos]; exact hs.hphi_le) hs.heta_le hs.hbi2_le
  have h1_le_q : 1 ≤ ((4 * M) / D) * q := by
    have hid : p.modeU x ^ 2 + (p.modeV x / p.omega1 x) ^ 2 = 1 + (p.biBar1 / p.omega1 x) ^ 2 := by
      dsimp only [modeU, modeV]
      have hsc := Real.sin_sq_add_cos_sq (p.omega1 x * p.lBar)
      field_simp [hω1_ne]; linear_combination (p.omega1 x ^ 2 + p.biBar1 ^ 2) * hsc
    have hv_div : |p.modeV x / p.omega1 x| ≤ |p.modeV x| := by
      rw [abs_div, abs_of_pos hω1_pos]; exact div_le_self (abs_nonneg _) hs.hω1_ge1
    have hsum_sq : 1 ≤ (|p.modeU x| + |p.modeV x|) ^ 2 := by
      have h1 : 1 ≤ p.modeU x ^ 2 + (p.modeV x / p.omega1 x) ^ 2 := by
        linarith only [hid, sq_nonneg (p.biBar1 / p.omega1 x)]
      have h2 : (p.modeV x / p.omega1 x) ^ 2 ≤ |p.modeV x| ^ 2 := by
        rw [← sq_abs (p.modeV x / p.omega1 x)]; exact pow_le_pow_left₀ (abs_nonneg _) hv_div 2
      have h3 : p.modeU x ^ 2 = |p.modeU x| ^ 2 := (sq_abs _).symm
      nlinarith only [h1, h2, h3, abs_nonneg (p.modeU x), abs_nonneg (p.modeV x)]
    have h1_le : 1 ≤ |p.modeU x| + |p.modeV x| := by
      nlinarith only [hsum_sq, abs_nonneg (p.modeU x), abs_nonneg (p.modeV x)]
    linarith only [h1_le, hU_abs, hV_abs,
      show ((2 * M) / D) * q + ((2 * M) / D) * q = ((4 * M) / D) * q by ring]
  have hsin_bound : |Real.sin (p.omega1 x * p.lBar)| ≤ (|p.biBar1| + |p.modeV x|) / p.omega1 x := by
    have hsin_eq : p.omega1 x * Real.sin (p.omega1 x * p.lBar) =
        p.biBar1 * Real.cos (p.omega1 x * p.lBar) - p.modeV x := by dsimp only [modeV]; ring
    rw [le_div_iff₀ hω1_pos, mul_comm]; nth_rw 1 [← abs_of_pos hω1_pos]; rw [← abs_mul, hsin_eq]
    calc |p.biBar1 * Real.cos (p.omega1 x * p.lBar) - p.modeV x|
        ≤ |p.biBar1 * Real.cos (p.omega1 x * p.lBar)| + |p.modeV x| := abs_sub _ _
      _ = |p.biBar1| * |Real.cos (p.omega1 x * p.lBar)| + |p.modeV x| := by rw [abs_mul]
      _ ≤ |p.biBar1| * 1 + |p.modeV x| := by gcongr; exact Real.abs_cos_le_one _
      _ = |p.biBar1| + |p.modeV x| := by ring
  have hsin_q : |Real.sin (p.omega1 x * p.lBar)| ≤ ((6 * M ^ 2) / (D * p.omega1 x)) * q := by
    have hM12 : M ≤ M ^ 2 := le_self_pow₀ hs.hM_ge1 (by norm_num)
    have hnum1 : |p.biBar1| ≤ ((4 * M ^ 2) / D) * q := by
      calc |p.biBar1| ≤ M * 1 := by linarith only [hs.hbi1_le]
        _ ≤ M * (((4 * M) / D) * q) := by gcongr
        _ = ((4 * M ^ 2) / D) * q := by ring
    have hnum2 : |p.modeV x| ≤ ((2 * M ^ 2) / D) * q := by
      calc |p.modeV x| ≤ ((2 * M) / D) * q := hV_abs
        _ ≤ ((2 * M ^ 2) / D) * q := by gcongr
    calc |Real.sin (p.omega1 x * p.lBar)| ≤ (|p.biBar1| + |p.modeV x|) / p.omega1 x := hsin_bound
      _ ≤ (((4 * M ^ 2) / D) * q + ((2 * M ^ 2) / D) * q) / p.omega1 x := by gcongr
      _ = ((6 * M ^ 2) / (D * p.omega1 x)) * q := by ring
  exact ⟨hq_pos, hW_pos, hW_ge, hW_le, hC0_eq, hU_eq, hV_eq, hV_lb, hU_abs, hV_abs, hsin_q⟩

private lemma specPDeriv_piece1_bound (p : PhysicalParams) {x s q : ℝ}
    (hs : LargeFreqBounds p x) (hspm : s = 1 ∨ s = -1) (hr : ModeBoundsAtRoot p x s q) :
    -(((16 * p.specBoundM ^ 3 * (1 + p.specDet)) / (p.specDet * p.omega2 x ^ 2)) * q) ≤
      s * (((x / p.omega2 x) * p.phi - p.biBar2 * p.eta * (x / p.omega2 x) / p.omega2 x ^ 2) *
          p.modeU x +
        ((x / p.omega2 x) * p.mu - p.biBar2 * p.varphi * (x / p.omega2 x) / p.omega2 x ^ 2) *
          p.modeV x) := by
  set D := p.specDet; set M := p.specBoundM; set W := p.omega2 x ^ 2 + p.biBar2 ^ 2
  have hD_pos : 0 < D := hs.hD_pos
  have hω2_pos := hs.hω2_pos; have hq_pos := hr.hq_pos; have hW_pos := hr.hW_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hs.hM_ge1
  have hs_abs : |s| = 1 := by rcases hspm with rfl | rfl <;> norm_num
  have hx_div_nn : 0 ≤ x / p.omega2 x := div_nonneg (by linarith only [hs.hx1]) (le_of_lt hω2_pos)
  set t1 := (x / p.omega2 x) * -(s * ((p.biBar2 / W) * q))
  set t2 := (x / p.omega2 x) * (p.biBar2 / p.omega2 x ^ 2) *
    (p.eta * p.modeU x + p.varphi * p.modeV x)
  have hrew :
      ((x / p.omega2 x) * p.phi - p.biBar2 * p.eta * (x / p.omega2 x) / p.omega2 x ^ 2) *
        p.modeU x +
      ((x / p.omega2 x) * p.mu - p.biBar2 * p.varphi * (x / p.omega2 x) / p.omega2 x ^ 2) *
        p.modeV x =
      (x / p.omega2 x) * p.interfaceC0 x - t2 := by
    dsimp only [t2, modeU, modeV]; rw [p.interfaceC0_def]; ring
  rw [hrew, hr.hC0_eq]
  have hb1 : |s * t1| ≤ ((2 * M) / p.omega2 x ^ 2) * q := by
    have hmul_abs : |s * t1| = (x / p.omega2 x) * (|p.biBar2| / W) * q := by
      dsimp only [t1]
      rw [abs_mul, hs_abs, one_mul, abs_mul, abs_of_nonneg hx_div_nn, abs_neg, abs_mul,
        hs_abs, one_mul, abs_mul, abs_div, abs_of_pos hW_pos, abs_of_pos hq_pos]; ring
    rw [hmul_abs]
    have hdiv : |p.biBar2| / W ≤ M / p.omega2 x ^ 2 :=
      div_le_div₀ (by positivity) hs.hbi2_le (sq_pos_of_pos hω2_pos) hr.hW_ge
    calc (x / p.omega2 x) * (|p.biBar2| / W) * q
        ≤ 2 * (M / p.omega2 x ^ 2) * q := by gcongr; exact hs.hx_div_ω2
      _ = ((2 * M) / p.omega2 x ^ 2) * q := by ring
  have hb2 : |s * t2| ≤ ((8 * M ^ 3) / (D * p.omega2 x ^ 2)) * q := by
    dsimp only [t2]
    rw [abs_mul, hs_abs, one_mul, abs_mul, abs_mul, abs_of_nonneg hx_div_nn,
      abs_div, abs_of_pos (sq_pos_of_pos hω2_pos)]
    have huv : |p.eta * p.modeU x + p.varphi * p.modeV x| ≤ ((4 * M ^ 2) / D) * q := by
      calc |p.eta * p.modeU x + p.varphi * p.modeV x|
          ≤ |p.eta| * |p.modeU x| + |p.varphi| * |p.modeV x| := by
            simpa [abs_mul] using abs_add_le (p.eta * p.modeU x) (p.varphi * p.modeV x)
        _ ≤ M * (((2 * M) / D) * q) + M * (((2 * M) / D) * q) := by
            gcongr; · exact hs.heta_le
            · exact hr.hU_abs
            · exact hs.hvarphi_le
            · exact hr.hV_abs
        _ = ((4 * M ^ 2) / D) * q := by ring
    calc (x / p.omega2 x) * (|p.biBar2| / p.omega2 x ^ 2) *
          |p.eta * p.modeU x + p.varphi * p.modeV x|
        ≤ (2 * (M / p.omega2 x ^ 2)) * (((4 * M ^ 2) / D) * q) := by
          gcongr; · exact hs.hx_div_ω2
          · exact hs.hbi2_le
      _ = ((8 * M ^ 3) / (D * p.omega2 x ^ 2)) * q := by ring
  have htot_abs : |s * (t1 - t2)| ≤ ((16 * M ^ 3 * (1 + D)) / (D * p.omega2 x ^ 2)) * q := by
    have htri : |s * (t1 - t2)| ≤
        ((2 * M) / p.omega2 x ^ 2) * q + ((8 * M ^ 3) / (D * p.omega2 x ^ 2)) * q := by
      rw [mul_sub]; exact le_trans (abs_sub _ _) (add_le_add hb1 hb2)
    have hcmp : ((2 * M) / p.omega2 x ^ 2) * q + ((8 * M ^ 3) / (D * p.omega2 x ^ 2)) * q ≤
        ((16 * M ^ 3 * (1 + D)) / (D * p.omega2 x ^ 2)) * q := by
      rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos)
      rw [div_add_div _ _ (ne_of_gt (sq_pos_of_pos hω2_pos)) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hM13 : M ≤ M ^ 3 := le_self_pow₀ hs.hM_ge1 (by norm_num)
      have h1 : 2 * M * D + 8 * M ^ 3 ≤ 16 * M ^ 3 * (1 + D) := by
        have h2 : 2 * M * D ≤ 2 * M ^ 3 * D := by gcongr
        linarith only [h2, show 0 ≤ M ^ 3 * D by positivity, show 0 ≤ M ^ 3 by positivity]
      calc (2 * M * (D * p.omega2 x ^ 2) + p.omega2 x ^ 2 * (8 * M ^ 3)) * (D * p.omega2 x ^ 2)
          = (2 * M * D + 8 * M ^ 3) * (p.omega2 x ^ 2 * (D * p.omega2 x ^ 2)) := by ring
        _ ≤ (16 * M ^ 3 * (1 + D)) * (p.omega2 x ^ 2 * (D * p.omega2 x ^ 2)) := by gcongr
        _ = 16 * M ^ 3 * (1 + D) * (p.omega2 x ^ 2 * (D * p.omega2 x ^ 2)) := by ring
    exact le_trans htri hcmp
  linarith only [htot_abs, neg_abs_le (s * (t1 - t2))]

private lemma specPDeriv_piece2_bound (p : PhysicalParams) {x s q : ℝ}
    (hs : LargeFreqBounds p x) (hspm : s = 1 ∨ s = -1) (hr : ModeBoundsAtRoot p x s q) :
    ((p.phi ^ 2 * p.lBar) / (32 * p.specDet)) * q ≤
      s * ((p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) * p.modeUDeriv x) := by
  set D := p.specDet; set M := p.specBoundM; set P_aux := p.specBoundP
  set ω₁' := x / (p.alphaBar * p.omega1 x)
  have hD_pos : 0 < D := hs.hD_pos
  have hphi_pos := hs.hphi_pos; have hω1_pos := hs.hω1_pos; have hω2_pos := hs.hω2_pos
  have hq_pos := hr.hq_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hs.hM_ge1
  have hP_pos : 0 < P_aux := lt_of_lt_of_le zero_lt_one hs.hP_ge1
  have hα := p.alphaBar_pos; have hl := p.lBar_pos
  have hs_abs : |s| = 1 := by rcases hspm with rfl | rfl <;> norm_num
  have hω1'_pos : 0 < ω₁' := div_pos (by linarith only [hs.hx1]) (mul_pos hα hω1_pos)
  have hA_lb : (p.phi / 2) * p.omega2 x ≤ p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x := by
    have h1 := abs_mul_le_sq (le_of_lt hM_pos) hs.hbi2_le hs.heta_le
    have h2 := two_M_sq_le_mul_omega2_sq hs hphi_pos hs.hphiInv_le
    have h3 : -(p.phi / 2) * p.omega2 x ≤ p.biBar2 * p.eta / p.omega2 x := by
      rw [le_div_iff₀ hω2_pos]; linarith only [neg_abs_le (p.biBar2 * p.eta), h1, h2]
    linarith only [h3]
  have hsU_lb : ω₁' * (((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q) ≤ s * p.modeUDeriv x := by
    have hrew2 : s * p.modeUDeriv x =
        ω₁' * ((p.lBar / p.omega1 x) * (s * p.modeV x) -
          s * ((p.biBar1 / p.omega1 x ^ 2) * Real.sin (p.omega1 x * p.lBar))) := by
      dsimp only [modeUDeriv, ω₁']; ring
    rw [hrew2]; refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hω1'_pos)
    have hterm1 : ((p.lBar * p.phi) / (4 * D * p.omega1 x)) * q ≤
        (p.lBar / p.omega1 x) * (s * p.modeV x) := by
      calc ((p.lBar * p.phi) / (4 * D * p.omega1 x)) * q
          = (p.lBar / p.omega1 x) * ((p.phi / (4 * D)) * q) := by ring
        _ ≤ (p.lBar / p.omega1 x) * (s * p.modeV x) :=
            mul_le_mul_of_nonneg_left hr.hV_lb (by positivity)
    have hterm2 : |s * ((p.biBar1 / p.omega1 x ^ 2) * Real.sin (p.omega1 x * p.lBar))| ≤
        ((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q := by
      rw [abs_mul, hs_abs, one_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hω1_pos)]
      have hb : |p.biBar1| / p.omega1 x ^ 2 * |Real.sin (p.omega1 x * p.lBar)| ≤
          ((6 * M ^ 3) / (D * p.omega1 x ^ 3)) * q := by
        calc |p.biBar1| / p.omega1 x ^ 2 * |Real.sin (p.omega1 x * p.lBar)|
            ≤ (M / p.omega1 x ^ 2) * (((6 * M ^ 2) / (D * p.omega1 x)) * q) := by
              gcongr; · exact hs.hbi1_le
              · exact hr.hsin_q
          _ = ((6 * M ^ 3) / (D * p.omega1 x ^ 3)) * q := by ring
      have hcmp : ((6 * M ^ 3) / (D * p.omega1 x ^ 3)) * q ≤
          ((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hω_need : 48 * M ^ 3 * (1 / p.lBar) * (1 / p.phi) ≤ p.omega1 x ^ 2 := by
          calc 48 * M ^ 3 * (1 / p.lBar) * (1 / p.phi)
              ≤ 48 * M ^ 3 * P_aux * P_aux := by
                gcongr; · exact hs.hlInv_le
                · exact hs.hphiInv_le
            _ = 48 * M ^ 3 * P_aux ^ 2 := by ring
            _ ≤ p.omega1 x ^ 2 := p.bound_le_omega1_sq hs (by norm_num) (by norm_num) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hω_need
          (mul_nonneg (le_of_lt hl) (le_of_lt hphi_pos))
        have hsimp : (p.lBar * p.phi) * (48 * M ^ 3 * (1 / p.lBar) * (1 / p.phi)) = 48 * M ^ 3 := by
          field_simp [ne_of_gt hl, ne_of_gt hphi_pos]
        rw [hsimp] at hmul
        calc 6 * M ^ 3 * (8 * D * p.omega1 x) = (48 * M ^ 3) * (D * p.omega1 x) := by ring
          _ ≤ (p.lBar * p.phi * p.omega1 x ^ 2) * (D * p.omega1 x) :=
              mul_le_mul_of_nonneg_right hmul (mul_nonneg (le_of_lt hD_pos) (le_of_lt hω1_pos))
          _ = p.lBar * p.phi * (D * p.omega1 x ^ 3) := by ring
      exact le_trans hb hcmp
    have hpos2 := le_abs_self (s * ((p.biBar1 / p.omega1 x ^ 2) * Real.sin (p.omega1 x * p.lBar)))
    linarith only [hterm1, hterm2, hpos2,
      show ((p.lBar * p.phi) / (4 * D * p.omega1 x)) * q -
          ((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q =
        ((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q by ring]
  have hprod := mul_le_mul hA_lb hsU_lb (by positivity) (le_trans (by positivity) hA_lb)
  have hmain : ((p.phi ^ 2 * p.lBar) / (32 * D)) * q ≤
      ((p.phi / 2) * p.omega2 x) * (ω₁' * (((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q)) := by
    have hid2 : ((p.phi / 2) * p.omega2 x) *
        (ω₁' * (((p.lBar * p.phi) / (8 * D * p.omega1 x)) * q)) =
        (((p.phi ^ 2 * p.lBar) / (16 * D)) * q) *
          ((p.omega2 x / p.omega1 x) * (x / (p.alphaBar * p.omega1 x))) := by dsimp only [ω₁']; ring
    rw [hid2]
    have hmul := mul_le_mul_of_nonneg_left hs.hratio_ge
      (show 0 ≤ ((p.phi ^ 2 * p.lBar) / (16 * D)) * q by positivity)
    linarith only [hmul, show (((p.phi ^ 2 * p.lBar) / (16 * D)) * q) * (1 / 2) =
      ((p.phi ^ 2 * p.lBar) / (32 * D)) * q by ring]
  have hrew3 : (p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) * (s * p.modeUDeriv x) =
      s * ((p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) * p.modeUDeriv x) := by ring
  rw [← hrew3]; exact le_trans hmain hprod

private lemma specPDeriv_piece3_bound (p : PhysicalParams) {x s q : ℝ}
    (hs : LargeFreqBounds p x) (hspm : s = 1 ∨ s = -1) (hr : ModeBoundsAtRoot p x s q) :
    -(((32 * p.specBoundM ^ 5 * (1 + 1 / p.alphaBar)) / (p.specDet * p.omega2 x ^ 2)) * q) ≤
      s * ((p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeVDeriv x) := by
  set D := p.specDet; set M := p.specBoundM; set P_aux := p.specBoundP
  set ω₁' := x / (p.alphaBar * p.omega1 x)
  have hD_pos : 0 < D := hs.hD_pos
  have hω1_pos := hs.hω1_pos; have hω2_pos := hs.hω2_pos; have hq_pos := hr.hq_pos
  have hW_pos := hr.hW_pos; have hx_pos : 0 < x := by linarith only [hs.hx1]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hs.hM_ge1
  have hP_pos : 0 < P_aux := lt_of_lt_of_le zero_lt_one hs.hP_ge1
  have hα := p.alphaBar_pos; have hl := p.lBar_pos
  have hs_abs : |s| = 1 := by rcases hspm with rfl | rfl <;> norm_num
  have hω1'_pos : 0 < ω₁' := div_pos hx_pos (mul_pos hα hω1_pos)
  by_cases hmu0 : p.mu = 0
  · have hU0 : |p.modeU x| ≤ (M ^ 2 / (D * p.omega2 x ^ 2)) * q := by
      have hsu : |s * p.modeU x| = |p.modeU x| := by rw [abs_mul, hs_abs, one_mul]
      rw [← hsu, hr.hU_eq, hmu0, zero_mul, zero_add, abs_mul, abs_neg, abs_of_pos hq_pos,
        abs_div, abs_of_pos (mul_pos hD_pos hW_pos)]
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hφb := abs_mul_le_sq (le_of_lt hM_pos) hs.hvarphi_le hs.hbi2_le
      calc |p.varphi * p.biBar2| * (D * p.omega2 x ^ 2) ≤ M ^ 2 * (D * p.omega2 x ^ 2) := by gcongr
        _ ≤ M ^ 2 * (D * (p.omega2 x ^ 2 + p.biBar2 ^ 2)) := by gcongr; exact hr.hW_ge
    have hVd0 : |p.modeVDeriv x| ≤
        ((32 * M ^ 3 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x)) * q := by
      dsimp only [modeVDeriv]; rw [abs_mul, abs_of_pos hω1'_pos]
      have h1 : |-p.omega1 x * p.lBar * p.modeU x - Real.sin (p.omega1 x * p.lBar)| ≤
          p.omega1 x * 1 * ((M ^ 2 / (D * p.omega2 x ^ 2)) * q) +
            ((6 * M ^ 2) / (D * p.omega1 x)) * q := by
        calc |-p.omega1 x * p.lBar * p.modeU x - Real.sin (p.omega1 x * p.lBar)|
            ≤ |-p.omega1 x * p.lBar * p.modeU x| + |Real.sin (p.omega1 x * p.lBar)| := abs_sub _ _
          _ = p.omega1 x * p.lBar * |p.modeU x| + |Real.sin (p.omega1 x * p.lBar)| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos hω1_pos, abs_of_pos hl]
          _ ≤ p.omega1 x * 1 * ((M ^ 2 / (D * p.omega2 x ^ 2)) * q) +
              ((6 * M ^ 2) / (D * p.omega1 x)) * q := by
              gcongr; · exact le_of_lt p.lBar_lt_one
              · exact hr.hsin_q
      have h2 : ω₁' * (p.omega1 x * 1 * ((M ^ 2 / (D * p.omega2 x ^ 2)) * q) +
            ((6 * M ^ 2) / (D * p.omega1 x)) * q) ≤
          ((32 * M ^ 3 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x)) * q := by
        have hsimp1 : ω₁' * (p.omega1 x * 1 * ((M ^ 2 / (D * p.omega2 x ^ 2)) * q)) =
            ((x / p.omega2 x) * (1 / p.alphaBar) * (M ^ 2 / (D * p.omega2 x))) * q := by
          dsimp only [ω₁']
          field_simp [ne_of_gt hω1_pos, ne_of_gt hω2_pos, ne_of_gt hα, ne_of_gt hD_pos]
        have hsimp2 : ω₁' * (((6 * M ^ 2) / (D * p.omega1 x)) * q) =
            ((6 * M ^ 2 * x) / (p.alphaBar * p.omega1 x ^ 2 * D)) * q := by
          dsimp only [ω₁']; field_simp [ne_of_gt hω1_pos, ne_of_gt hα, ne_of_gt hD_pos]
        rw [mul_add, hsimp1, hsimp2, ← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos)
        have ha : (x / p.omega2 x) * (1 / p.alphaBar) * (M ^ 2 / (D * p.omega2 x)) ≤
            (2 * M ^ 2 * (1 / p.alphaBar)) / (D * p.omega2 x) := by
          calc (x / p.omega2 x) * (1 / p.alphaBar) * (M ^ 2 / (D * p.omega2 x))
              ≤ 2 * (1 / p.alphaBar) * (M ^ 2 / (D * p.omega2 x)) := by gcongr; exact hs.hx_div_ω2
            _ = (2 * M ^ 2 * (1 / p.alphaBar)) / (D * p.omega2 x) := by ring
        have hb : (6 * M ^ 2 * x) / (p.alphaBar * p.omega1 x ^ 2 * D) ≤
            (24 * M ^ 2) / (D * p.omega2 x) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 6 * M ^ 2 * x * (D * p.omega2 x) = 6 * M ^ 2 * D * (x * p.omega2 x) := by ring
            _ ≤ 6 * M ^ 2 * D * (x * (2 * x)) := by gcongr; exact hs.hω2_le_2x
            _ = 12 * M ^ 2 * D * x ^ 2 := by ring
            _ ≤ 12 * M ^ 2 * D * (2 * (p.alphaBar * p.omega1 x ^ 2)) := by gcongr; exact hs.hx_sq_ω1
            _ = 24 * M ^ 2 * (p.alphaBar * p.omega1 x ^ 2 * D) := by ring
        have hsum : (2 * M ^ 2 * (1 / p.alphaBar)) / (D * p.omega2 x) +
            (24 * M ^ 2) / (D * p.omega2 x) ≤
            (32 * M ^ 3 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x) := by
          rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hs.hM_ge1 (by norm_num)
          have h1 : 2 * M ^ 2 * (1 / p.alphaBar) + 24 * M ^ 2 ≤
              24 * M ^ 2 * (1 + 1 / p.alphaBar) := by
            linarith only [show 0 ≤ M ^ 2 * (1 / p.alphaBar) by positivity]
          exact le_trans h1 (by gcongr; norm_num)
        linarith only [ha, hb, hsum]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hω1'_pos)) h2
    have hB0 : |p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x| ≤ M ^ 2 / p.omega2 x := by
      rw [hmu0, mul_zero, zero_add, abs_div, abs_of_pos hω2_pos]
      exact div_le_div_of_nonneg_right (abs_mul_le_sq (le_of_lt hM_pos) hs.hbi2_le hs.hvarphi_le)
        (le_of_lt hω2_pos)
    have htot3 : |s * ((p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) *
        p.modeVDeriv x)| ≤
        ((32 * M ^ 5 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x ^ 2)) * q := by
      rw [abs_mul, hs_abs, one_mul, abs_mul]
      calc |p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x| * |p.modeVDeriv x|
          ≤ (M ^ 2 / p.omega2 x) *
              (((32 * M ^ 3 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x)) * q) := by gcongr
        _ = ((32 * M ^ 5 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x ^ 2)) * q := by ring
    linarith only [htot3, neg_abs_le
      (s * ((p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeVDeriv x))]
  · have hmu_pos : 0 < p.mu := lt_of_le_of_ne hs.hmu_nn (Ne.symm hmu0)
    have hinvMu_eq : p.specInvMu = 1 / p.mu := by simp only [specInvMu, hmu0, ↓reduceIte]
    have hinvMu_nn := hs.hinvMu_nn
    have h2M2_le_muω2 : 2 * M ^ 2 ≤ p.mu * p.omega2 x ^ 2 :=
      two_M_sq_le_mul_omega2_sq hs hmu_pos (by rw [← hinvMu_eq]; exact hs.hinvMu_le)
    have hB_pos : 0 < p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x := by
      have h1 := abs_mul_le_sq (le_of_lt hM_pos) hs.hbi2_le hs.hvarphi_le
      have h3 : -(p.mu / 2) * p.omega2 x ≤ p.biBar2 * p.varphi / p.omega2 x := by
        rw [le_div_iff₀ hω2_pos]; linarith only [neg_abs_le (p.biBar2 * p.varphi), h1, h2M2_le_muω2]
      linarith only [h3, mul_pos hω2_pos hmu_pos]
    have hnegU_lb : (p.mu / (4 * D)) * q ≤ -(s * p.modeU x) := by
      rw [hr.hU_eq, ← neg_mul, neg_neg]
      have hnum : (p.mu / 2) * p.omega2 x ^ 2 ≤ p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2 := by
        have h1 := abs_mul_le_sq (le_of_lt hM_pos) hs.hvarphi_le hs.hbi2_le
        linarith only [neg_abs_le (p.varphi * p.biBar2), h1, h2M2_le_muω2]
      have hfrac : p.mu / (4 * D) ≤ (p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) /
          (D * (p.omega2 x ^ 2 + p.biBar2 ^ 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : p.mu * (D * (p.omega2 x ^ 2 + p.biBar2 ^ 2)) ≤
            p.mu * (D * (2 * p.omega2 x ^ 2)) := by gcongr; exact hr.hW_le
        have h2 : (p.mu / 2) * p.omega2 x ^ 2 * (4 * D) ≤
            (p.mu * p.omega2 x ^ 2 + p.varphi * p.biBar2) * (4 * D) := by gcongr
        linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_right hfrac (le_of_lt hq_pos)
    have hsVd_nn : 0 ≤ s * p.modeVDeriv x := by
      have hrew_v : s * p.modeVDeriv x =
          ω₁' * (p.omega1 x * p.lBar * (-(s * p.modeU x)) -
            s * Real.sin (p.omega1 x * p.lBar)) := by dsimp only [modeVDeriv, ω₁']; ring
      rw [hrew_v]; refine mul_nonneg (le_of_lt hω1'_pos) ?_
      have h1 := mul_le_mul_of_nonneg_left hnegU_lb (show 0 ≤ p.omega1 x * p.lBar by positivity)
      have h2 : |s * Real.sin (p.omega1 x * p.lBar)| ≤
          p.omega1 x * p.lBar * ((p.mu / (4 * D)) * q) := by
        rw [abs_mul, hs_abs, one_mul, ← mul_assoc]
        refine le_trans hr.hsin_q (mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos))
        rw [div_le_iff₀ (by positivity)]
        have hω_need : 24 * M ^ 2 * (1 / p.lBar) * p.specInvMu ≤ p.omega1 x ^ 2 := by
          calc 24 * M ^ 2 * (1 / p.lBar) * p.specInvMu
              ≤ 24 * M ^ 2 * P_aux * P_aux := by
                gcongr; · exact hs.hlInv_le
                · exact hs.hinvMu_le
            _ = 24 * M ^ 2 * P_aux ^ 2 := by ring
            _ ≤ p.omega1 x ^ 2 := p.bound_le_omega1_sq hs (by norm_num) (by norm_num) (by norm_num)
        rw [hinvMu_eq] at hω_need
        have hmul := mul_le_mul_of_nonneg_left hω_need (mul_nonneg (le_of_lt hl) (le_of_lt hmu_pos))
        have hsimp : (p.lBar * p.mu) * (24 * M ^ 2 * (1 / p.lBar) * (1 / p.mu)) = 24 * M ^ 2 := by
          field_simp [ne_of_gt hl, ne_of_gt hmu_pos]
        rw [hsimp] at hmul
        have hrew_r : p.omega1 x * p.lBar * (p.mu / (4 * D)) * (D * p.omega1 x) =
            ((p.lBar * p.mu) * p.omega1 x ^ 2) / 4 := by field_simp [ne_of_gt hD_pos]
        rw [hrew_r, le_div_iff₀ (by positivity)]; linarith only [hmul]
      linarith only [h1, (abs_le.mp h2).2]
    have hprod_nn : 0 ≤
        s * ((p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeVDeriv x) := by
      have heq : s * ((p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeVDeriv x) =
          (p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * (s * p.modeVDeriv x) := by ring
      rw [heq]; exact mul_nonneg (le_of_lt hB_pos) hsVd_nn
    linarith only [hprod_nn,
      show 0 ≤ ((32 * M ^ 5 * (1 + 1 / p.alphaBar)) / (D * p.omega2 x ^ 2)) * q by positivity]

private lemma specPDeriv_err_small (p : PhysicalParams) {x s q : ℝ}
    (hs : LargeFreqBounds p x) (hr : ModeBoundsAtRoot p x s q) :
    ((16 * p.specBoundM ^ 3 * (1 + p.specDet)) / (p.specDet * p.omega2 x ^ 2)) * q +
      ((32 * p.specBoundM ^ 5 * (1 + 1 / p.alphaBar)) / (p.specDet * p.omega2 x ^ 2)) * q ≤
      ((p.phi ^ 2 * p.lBar) / (64 * p.specDet)) * q := by
  set D := p.specDet; set M := p.specBoundM; set P_aux := p.specBoundP; set αF := p.specAlphaFac
  have hD_pos : 0 < D := hs.hD_pos
  have hphi_pos := hs.hphi_pos; have hω2_pos := hs.hω2_pos; have hq_pos := hr.hq_pos
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hs.hM_ge1
  have hP_pos : 0 < P_aux := lt_of_lt_of_le zero_lt_one hs.hP_ge1
  have hα_pos : 0 < αF := lt_of_lt_of_le zero_lt_one hs.hα_ge1
  have hα := p.alphaBar_pos; have hl := p.lBar_pos
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hq_pos)
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar) ≤
      64 * αF * M ^ 5 * P_aux := by
    have hM35 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hs.hM_ge1 (by norm_num)
    have hD_le : 1 + D ≤ 2 * P_aux := by linarith only [hs.hP_ge1, hs.hD_le]
    have ha_le : 1 + 1 / p.alphaBar ≤ αF := by
      dsimp only [αF, specAlphaFac]; linarith only [le_of_lt hα]
    have ht1 : 16 * M ^ 3 * (1 + D) ≤ 32 * αF * M ^ 5 * P_aux := by
      calc 16 * M ^ 3 * (1 + D) ≤ 16 * M ^ 5 * (2 * P_aux) := by gcongr
        _ = 32 * 1 * M ^ 5 * P_aux := by ring
        _ ≤ 32 * αF * M ^ 5 * P_aux := by gcongr; exact hs.hα_ge1
    have ht2 : 32 * M ^ 5 * (1 + 1 / p.alphaBar) ≤ 32 * αF * M ^ 5 * P_aux := by
      calc 32 * M ^ 5 * (1 + 1 / p.alphaBar) ≤ 32 * M ^ 5 * αF * 1 := by rw [mul_one]; gcongr
        _ ≤ 32 * M ^ 5 * αF * P_aux := by gcongr; exact hs.hP_ge1
        _ = 32 * αF * M ^ 5 * P_aux := by ring
    linarith only [ht1, ht2]
  have h2 : (1 / p.phi) ^ 2 * (1 / p.lBar) ≤ P_aux ^ 3 := by
    calc (1 / p.phi) ^ 2 * (1 / p.lBar) ≤ P_aux ^ 2 * P_aux := by
          gcongr; · exact hs.hphiInv_le
          · exact hs.hlInv_le
      _ = P_aux ^ 3 := by ring
  have hω_need : 64 * (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) *
      (1 / p.phi) ^ 2 * (1 / p.lBar) ≤ p.omega2 x ^ 2 := by
    calc 64 * (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) *
          (1 / p.phi) ^ 2 * (1 / p.lBar)
        = 64 * (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) *
            ((1 / p.phi) ^ 2 * (1 / p.lBar)) := by ring
      _ ≤ 64 * (64 * αF * M ^ 5 * P_aux) * P_aux ^ 3 := by gcongr
      _ = 4096 * αF ^ 1 * M ^ 5 * P_aux ^ 4 := by ring
      _ ≤ p.omega2 x ^ 2 := p.bound_le_omega2_sq hs (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hω_need (mul_nonneg (sq_nonneg p.phi) (le_of_lt hl))
  have hsimp : (p.phi ^ 2 * p.lBar) *
      (64 * (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) *
        (1 / p.phi) ^ 2 * (1 / p.lBar)) =
      64 * (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) := by
    field_simp [ne_of_gt hphi_pos, ne_of_gt hl]
  rw [hsimp] at hmul
  calc (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) * (64 * D)
      = 64 * (16 * M ^ 3 * (1 + D) + 32 * M ^ 5 * (1 + 1 / p.alphaBar)) * D := by ring
    _ ≤ (p.phi ^ 2 * p.lBar * p.omega2 x ^ 2) * D :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt hD_pos)
    _ = p.phi ^ 2 * p.lBar * (D * p.omega2 x ^ 2) := by ring

/-- Asymptotic root-derivative sign alternation for `specP`: whenever
`1 + \bar{R} Pe₁ / \bar{\alpha} > 0`, for sufficiently large `x ≥ L₀ > 0`, every root of `specP`
has `specPDeriv x > 0` when `specQ x < 0` and `specPDeriv x < 0` when `specQ x > 0`. -/
theorem specPDeriv_sign_of_root (p : PhysicalParams)
    (hdet : 0 < 1 + p.RBar * p.pe1 / p.alphaBar) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ x : ℝ, L₀ ≤ x →
      0 < x ^ 2 + p.psi1 ∧ 0 < x ^ 2 + p.psi2 ∧
      (p.specP x = 0 → p.specQ x < 0 → 0 < p.specPDeriv x) ∧
      (p.specP x = 0 → 0 < p.specQ x → p.specPDeriv x < 0) := by
  have hcore_nn : 0 ≤ 8192 * p.specAlphaFac ^ 2 * p.specBoundM ^ 8 * p.specBoundP ^ 6 := by
    dsimp only [specAlphaFac, specBoundM, specBoundP, specInvMu]
    have hD_pos : 0 < p.specDet :=
      (div_pos_iff_of_pos_right p.alphaBar_pos).mp (p.weight_det_pos hdet)
    have hphi_pos : 0 < p.phi := p.phi_pos_of_det hdet
    have hmu_nn : 0 ≤ p.mu := mul_nonneg (le_of_lt p.xi_pos) p.RBar_nonneg
    have hα := p.alphaBar_pos; have hl := p.lBar_pos
    split_ifs <;> positivity
  have hK_pos : 0 < p.specThreshold := by
    dsimp only [specThreshold]; linarith only [abs_nonneg p.psi1, abs_nonneg p.psi2, hcore_nn]
  refine ⟨p.specThreshold, hK_pos, fun x hx ↦ ?_⟩
  have hs := p.largeFreqBounds_of_ge hdet hx
  have hcore : ∀ s : ℝ, (s = 1 ∨ s = -1) → p.specP x = 0 → 0 < s * (-p.specQ x) →
      0 < s * p.specPDeriv x := by
    intro s hspm hP0 hq_pos
    have hr := p.modeBoundsAtRoot_of_bounds hs hspm hP0 hq_pos
    have hT1 := p.specPDeriv_piece1_bound hs hspm hr
    have hT2 := p.specPDeriv_piece2_bound hs hspm hr
    have hT3 := p.specPDeriv_piece3_bound hs hspm hr
    have herr := p.specPDeriv_err_small hs hr
    have hsplit : s * p.specPDeriv x =
        s * (((x / p.omega2 x) * p.phi - p.biBar2 * p.eta * (x / p.omega2 x) / p.omega2 x ^ 2) *
              p.modeU x +
            ((x / p.omega2 x) * p.mu - p.biBar2 * p.varphi * (x / p.omega2 x) / p.omega2 x ^ 2) *
              p.modeV x) +
        s * ((p.omega2 x * p.phi + p.biBar2 * p.eta / p.omega2 x) * p.modeUDeriv x) +
        s * ((p.omega2 x * p.mu + p.biBar2 * p.varphi / p.omega2 x) * p.modeVDeriv x) := by
      dsimp only [specPDeriv]; ring
    have hpos_quarter : 0 < ((p.phi ^ 2 * p.lBar) / (64 * p.specDet)) * (s * (-p.specQ x)) := by
      have hphi_pos := hs.hphi_pos; have hl_pos := p.lBar_pos; have hD_pos := hs.hD_pos
      positivity
    linarith only [hsplit, hT1, hT2, hT3, herr, hpos_quarter,
      show ((p.phi ^ 2 * p.lBar) / (32 * p.specDet)) * (s * (-p.specQ x)) -
          ((p.phi ^ 2 * p.lBar) / (64 * p.specDet)) * (s * (-p.specQ x)) =
        ((p.phi ^ 2 * p.lBar) / (64 * p.specDet)) * (s * (-p.specQ x)) by ring]
  refine ⟨hs.hp1, hs.hp2, fun hP0 hQneg ↦ ?_, fun hP0 hQpos ↦ ?_⟩
  · have h := hcore 1 (Or.inl rfl) hP0 (by linarith only [hQneg]); linarith only [h]
  · have h := hcore (-1) (Or.inr rfl) hP0 (by linarith only [hQpos]); linarith only [h]

end PhysicalParams

end

end Papers.arxiv_2410_19018
