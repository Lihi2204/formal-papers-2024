module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v1),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17080.AsymptoticsAndFirstOrder
public import Papers.arxiv_2401_17080.DistributionalKernels
public import Papers.arxiv_2401_17080.OdeAndErrata

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Assembling Algorithm for Directional Modal Green's Kernels

Formalizes unconditional smoothness of the regularized modal ODE coefficients $q_1, q_2, q_3$
across Lamb singularities, scale invariance of all directional modal Green's kernels, the
two-dimensional Wronskian-ratio homogeneous basis and absorbing-boundary uniqueness, exactness of
the Green's-tensor assembling algorithm, and its joint instantiation on `canonicalSolarBackground`
from Ha Pham, Florian Faucher, Damien Fournier, Hélène Barucq, and Laurent Gizon
(`arXiv:2401.17080v1`), under standard Lean axioms.

## Source correspondence

- `sections/3.forward.tex`: Section 3.4, Equations `eq:rbc-equivalent:origin-conj`,
  `eq:first-order-assemble_1`, `eq:first-order-assemble_2`, and Algorithm `algorithm:assemble`.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17080

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

private abbrev Diff2 (f : ℝ → ℂ) (r : ℝ) : Prop :=
  DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r
private theorem d2_of_c2 {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℂ} (hf : ContDiffOn ℝ 2 f U) :
    ∀ r ∈ U, Diff2 f r := fun r hr ↦
  ⟨(hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num),
    ((hf.deriv_of_isOpen hU (by norm_num)).contDiffAt (hU.mem_nhds hr)).differentiableAt
      one_ne_zero⟩
private theorem auxG_sc (c₁ c₂ : ℂ) (f g : ℝ → ℂ) (r s : ℝ) :
    auxG (fun t ↦ c₁ * f t) (fun t ↦ c₂ * g t) r s = (c₁ * c₂) * auxG f g r s := by
  rw [auxG_def, auxG_def]; ring
private theorem auxT_sc (c₁ c₂ : ℂ) (f g : ℝ → ℂ) (r s : ℝ) :
    auxT (fun t ↦ c₁ * f t) (fun t ↦ c₂ * g t) r s = (c₁ * c₂) * auxT f g r s := by
  rw [auxT_def, auxT_def]; simp only [deriv_const_mul_field]; ring
private theorem auxQ_sc (c₁ c₂ : ℂ) (f g : ℝ → ℂ) (r s : ℝ) :
    auxQ (fun t ↦ c₁ * f t) (fun t ↦ c₂ * g t) r s = (c₁ * c₂) * auxQ f g r s := by
  rw [auxQ_def, auxQ_def]; simp only [deriv_const_mul_field]; ring

namespace SolarBackground
variable (B : SolarBackground)

private theorem c2_inv : ContDiffOn ℝ 2 (fun r : ℝ ↦ ((r : ℂ))⁻¹) (Ioi 0) := fun r hr ↦
  (((contDiffAt_inv (𝕜 := ℂ) (ofReal_ne_zero.mpr (ne_of_gt hr))).restrict_scalars ℝ).comp r
    ofRealCLM.contDiff.contDiffAt).contDiffWithinAt
private theorem c1_sh_gp :
    ContDiffOn ℝ 1 (invScaleHeight (fun t ↦ B.gamma t * B.p0 t)) (Ioi 0) := by
  have h := (B.contDiff_gamma.mono Ioi_subset_Ici_self).mul
    ((B.contDiff_p0.of_le (by norm_num)).mono Ioi_subset_Ici_self)
  exact ((h.deriv_of_isOpen isOpen_Ioi (by norm_num)).neg.div (h.of_le (by norm_num)) fun r hr ↦
    mul_ne_zero (B.gamma_pos (le_of_lt hr)).ne' (B.p0_pos r (le_of_lt hr)).ne').congr
    fun t _ ↦ invScaleHeight_def _ t
private theorem c2_sh_p0 : ContDiffOn ℝ 2 (invScaleHeight B.p0) (Ioi 0) := by
  have h := B.contDiff_p0.mono Ioi_subset_Ici_self
  exact ((h.deriv_of_isOpen isOpen_Ioi (by norm_num)).neg.div (h.of_le (by norm_num))
    fun r hr ↦ (B.p0_pos r (le_of_lt hr)).ne').congr fun t _ ↦ invScaleHeight_def B.p0 t

/-- Unconditional $C^2$ smoothness of $q_1(r; \omega, \ell)$ on $(0, \infty)$ across Lamb
singularities. -/
theorem contDiffOn_qReg1 (ω : ℝ) (ℓ : ℕ) : ContDiffOn ℝ 2 (B.qReg1 ω ℓ) (Ioi 0) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; exact contDiffOn_const.congr fun r _ ↦ B.qReg1_zero ω r
  · have h0 : ContDiffOn ℝ 2 (B.F0 ω) (Ioi 0) := fun _ hr ↦ (B.contDiffAt_F0 ω hr).contDiffWithinAt
    have hl : ContDiffOn ℝ 2 (B.Fell ω ℓ) (Ioi 0) :=
      fun _ hr ↦ (B.contDiffAt_Fell ω ℓ hr).contDiffWithinAt
    exact ((h0.mul hl).neg.mul (c2_inv.pow 2)).congr fun r _ ↦ by
      rw [B.qReg1_of_pos_eq ω (Nat.pos_of_ne_zero hℓ) r, div_eq_mul_inv, inv_pow]

/-- Unconditional $C^1$ smoothness of $q_2(r; \omega, \ell)$ on $(0, \infty)$ across Lamb
singularities. -/
theorem contDiffOn_qReg2 (ω : ℝ) (ℓ : ℕ) : ContDiffOn ℝ 1 (B.qReg2 ω ℓ) (Ioi 0) := by
  let cc (z : ℂ) : ContDiffOn ℝ 1 (fun _ : ℝ ↦ z) (Ioi 0) := contDiffOn_const
  have hid : ContDiffOn ℝ 1 (fun r : ℝ ↦ (r : ℂ)) (Ioi 0) := ofRealCLM.contDiff.contDiffOn
  have hsh := ofRealCLM.contDiff.comp_contDiffOn B.c1_sh_gp
  by_cases hℓ : ℓ = 0
  · subst hℓ; exact ((hid.mul hsh).sub (cc 1)).congr fun r _ ↦ B.qReg2_zero ω r
  · have hp := Nat.pos_of_ne_zero hℓ
    have h0 : ContDiffOn ℝ 2 (B.F0 ω) (Ioi 0) := fun _ hr ↦ (B.contDiffAt_F0 ω hr).contDiffWithinAt
    exact ((((hid.mul hsh).sub (cc 1)).mul ((B.contDiffOn_qReg1 ω ℓ).of_le (by norm_num)).neg).add
      (((cc ((ℓ * (ℓ + 1) : ℕ) : ℂ)).mul (h0.deriv_of_isOpen isOpen_Ioi (by norm_num))).mul
        (c2_inv.of_le (by norm_num)))).congr fun r _ ↦ by
      rw [B.qReg2_of_pos_eq ω hp r, B.qReg1_of_pos_eq ω hp r]; simp [div_eq_mul_inv]

/-- Unconditional continuity of $q_3(r; \omega, \ell)$ on $(0, \infty)$ across Lamb
singularities. -/
theorem continuousOn_qReg3 (ω : ℝ) (ℓ : ℕ) : ContinuousOn (B.qReg3 ω ℓ) (Ioi 0) := by
  let ofR : (ℝ → ℝ) → (ℝ → ℂ) := fun g r ↦ (g r : ℂ)
  let cc (z : ℂ) : ContinuousOn (fun _ : ℝ ↦ z) (Ioi 0) := continuousOn_const
  let cr (x : ℝ) : ContinuousOn (fun _ : ℝ ↦ x) (Ioi 0) := continuousOn_const
  have hofR : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioi 0) → ContinuousOn (ofR g) (Ioi 0) :=
    fun hg ↦ ofRealCLM.continuous.comp_continuousOn hg
  have hidc := hofR continuousOn_id
  have hc0 := B.contDiffOn_c0_sq.continuousOn.mono Ioi_subset_Ici_self
  have hc0_ne : ∀ r ∈ Ioi (0 : ℝ), B.c0 r ^ 2 ≠ 0 :=
    fun r hr ↦ pow_ne_zero 2 (B.c0_pos r (le_of_lt hr)).ne'
  have hk0 : ContinuousOn (B.k0Sq ω) (Ioi 0) := ((cc ((B.Rsun ^ 2 : ℝ) : ℂ)).mul
    (((cc ((ω ^ 2 : ℝ) : ℂ)).add ((cc (2 * I * (ω : ℂ))).mul (hofR
      ((B.contDiff_Gamma ω).continuousOn.mono Ioi_subset_Ici_self)))).div (hofR hc0)
      fun r hr ↦ ofReal_ne_zero.mpr (hc0_ne r hr))).congr fun r _ ↦ by
    rw [B.k0Sq_def, B.sigmaSq_def]; dsimp [ofR]
  have hdphi : ContinuousOn (deriv B.phi0Deriv) (Ioi 0) := (((cr (4 * Real.pi * B.G * B.Rsun ^ 2)
    ).mul (B.contDiff_rho0.continuousOn.mono Ioi_subset_Ici_self)).sub (((cr 2).div continuousOn_id
      fun _ hr ↦ ne_of_gt hr).mul fun _ hr ↦ (B.differentiableAt_phi0Deriv hr
      ).continuousAt.continuousWithinAt)).congr fun _ hr ↦ B.deriv_phi0Deriv hr
  have hsh := B.c1_sh_gp.continuousOn
  have hrat := B.c2_sh_p0.div (B.contDiff_gamma.mono Ioi_subset_Ici_self)
    fun _ hr ↦ (B.gamma_pos (le_of_lt hr)).ne'
  have hr_ne : ∀ r ∈ Ioi (0 : ℝ), ofR id r ≠ 0 := fun _ hr ↦ ofReal_ne_zero.mpr (ne_of_gt hr)
  have hb : ContinuousOn (B.qHat3Base ω) (Ioi 0) := ((((hk0.neg.add (hofR (hdphi.div hc0 hc0_ne))
    ).add ((cc 2).div (hidc.pow 2) fun r hr ↦ pow_ne_zero 2 (hr_ne r hr))).add
    ((cc 2).mul (((hofR hsh).sub (hofR hrat.continuousOn)).div hidc hr_ne)))).congr fun r _ ↦ by
    rw [B.qHat3Base_def]; dsimp [ofR]; push_cast; ring
  by_cases hℓ : ℓ = 0
  · subst hℓ; exact ((hidc.pow 2).mul hb).congr fun _ hr ↦ B.qReg3_zero ω (ne_of_gt hr)
  · have h0 : ContDiffOn ℝ 2 (B.F0 ω) (Ioi 0) := fun _ hr ↦ (B.contDiffAt_F0 ω hr).contDiffWithinAt
    have hl : ContinuousOn (B.Fell ω ℓ) (Ioi 0) :=
      fun _ hr ↦ (B.contDiffAt_Fell ω ℓ hr).continuousAt.continuousWithinAt
    have hkB : ContinuousOn B.kBuoyancySq (Ioi 0) := (((hdphi.div hc0 hc0_ne).sub
      (hrat.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).continuousOn).add
      (hrat.continuousOn.mul (hsh.sub hrat.continuousOn))).congr fun _ hr ↦ B.kBuoyancySq_eq hr
    set L : ℂ := ((ℓ * (ℓ + 1) : ℕ) : ℂ)
    exact ((((hb.mul h0.continuousOn).mul hl).add ((((cc 2).div hidc hr_ne).sub
      (hofR hrat.continuousOn)).mul ((cc L).mul (h0.deriv_of_isOpen isOpen_Ioi (m := 1)
        (by norm_num)).continuousOn))).add (((cc L).mul (hk0.sub (hofR hkB))).mul hl)).congr
      fun r _ ↦ by
        rw [B.qReg3_of_pos_eq ω (Nat.pos_of_ne_zero hℓ) r]; dsimp [ofR, L]; push_cast; ring

/-- Scale invariance of $G_\ell^{\mathrm{PP}}$ under nonzero constant rescalings. -/
theorem greenPP_scale_invariant (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r s : ℝ) :
    B.greenPP ω ℓ (fun t ↦ c₁ * ϕ t) (fun t ↦ c₂ * ϕPlus t) r s = B.greenPP ω ℓ ϕ ϕPlus r s := by
  rw [greenPP_def, greenPP_def, B.modalGreenPlus_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂]

/-- Scale invariance of $G_\ell^{\mathrm{BP}}$ under nonzero constant rescalings. -/
theorem greenBP_scale_invariant (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r s : ℝ) :
    B.greenBP ω ℓ (fun t ↦ c₁ * ϕ t) (fun t ↦ c₂ * ϕPlus t) r s = B.greenBP ω ℓ ϕ ϕPlus r s := by
  rw [greenBP_def, greenBP_def, auxT_sc, auxG_sc, wronskian_smul_left, wronskian_smul_right]
  by_cases h0 : wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2 = 0
  · rw [show c₁ * (c₂ * wronskian ϕ ϕPlus r) * B.frakF ω r * (r : ℂ) ^ 2 =
      (c₁ * c₂) * (wronskian ϕ ϕPlus r * B.frakF ω r * (r : ℂ) ^ 2) by ring, h0, mul_zero,
      div_zero, div_zero]
  · field_simp [hc₁, hc₂, h0]

/-- Scale invariance of $G_\ell^{\mathrm{PB}}$ under nonzero constant rescalings. -/
theorem greenPB_scale_invariant (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r s : ℝ) :
    B.greenPB ω ℓ (fun t ↦ c₁ * ϕ t) (fun t ↦ c₂ * ϕPlus t) r s = B.greenPB ω ℓ ϕ ϕPlus r s := by
  rw [B.greenPB_eq_greenBP_swap, B.greenPB_eq_greenBP_swap,
    B.greenBP_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂]

/-- Scale invariance of $G_\ell^{\mathrm{BBreg}}$ under nonzero constant rescalings. -/
theorem greenBBreg_scale_invariant (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r s : ℝ) :
    B.greenBBreg ω ℓ (fun t ↦ c₁ * ϕ t) (fun t ↦ c₂ * ϕPlus t) r s =
      B.greenBBreg ω ℓ ϕ ϕPlus r s := by
  rw [greenBBreg_def, greenBBreg_def, auxQ_sc, auxT_sc, auxT_sc, auxG_sc,
    wronskian_smul_left, wronskian_smul_right]
  by_cases h0 : wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2 = 0
  · rw [show c₁ * (c₂ * wronskian ϕ ϕPlus s) * B.frakF ω s * (s : ℂ) ^ 2 =
      (c₁ * c₂) * (wronskian ϕ ϕPlus s * B.frakF ω s * (s : ℂ) ^ 2) by ring, h0, mul_zero,
      div_zero, div_zero]
  · field_simp [hc₁, hc₂, h0]

/-- Scale invariance of $G_\ell^{\mathrm{BB}}(r, \cdot)$ under nonzero constant rescalings. -/
theorem greenBBDist_scale_invariant (ω : ℝ) (ℓ : ℕ) (ϕ ϕPlus : ℝ → ℂ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (r : ℝ) :
    B.greenBBDist ω ℓ (fun t ↦ c₁ * ϕ t) (fun t ↦ c₂ * ϕPlus t) r =
      B.greenBBDist ω ℓ ϕ ϕPlus r := by
  rw [greenBBDist_def, greenBBDist_def, show (fun s ↦ B.greenBBreg ω ℓ (fun t ↦ c₁ * ϕ t)
    (fun t ↦ c₂ * ϕPlus t) r s) = fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s from
    funext (B.greenBBreg_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂ r)]

private theorem wronsk_ratio_deriv (ω : ℝ) (ℓ : ℕ) {f g u₁ u₂ : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Diff2 f r) (hg : Diff2 g r) (hu₁ : Diff2 u₁ r) (hu₂ : Diff2 u₂ r)
    (hLf : B.Lorigin ω ℓ f r = 0) (hLg : B.Lorigin ω ℓ g r = 0)
    (hLu₁ : B.Lorigin ω ℓ u₁ r = 0) (hLu₂ : B.Lorigin ω ℓ u₂ r = 0)
    (hq1 : B.qTilde1 ω ℓ r ≠ 0) (hW : wronskian u₁ u₂ r ≠ 0) :
    HasDerivAt (fun t ↦ wronskian f g t / wronskian u₁ u₂ t) 0 r := by
  have hW_d : ∀ {p q : ℝ → ℂ}, Diff2 p r → Diff2 q r → B.Lorigin ω ℓ p r = 0 →
      B.Lorigin ω ℓ q r = 0 →
      HasDerivAt (wronskian p q) (-(B.qTilde2 ω ℓ r / B.qTilde1 ω ℓ r) * wronskian p q r) r :=
    fun hp hq hLp hLq ↦ (B.deriv_wronskian_Lorigin ω ℓ hr hp.1 hp.2 hq.1 hq.2 hLp hLq hq1) ▸
      (by rw [show wronskian _ _ = _ from funext (wronskian_def _ _)]
          exact (hp.1.fun_mul hq.2).fun_sub (hp.2.fun_mul hq.1) : DifferentiableAt ℝ _ r).hasDerivAt
  exact ((hW_d hf hg hLf hLg).div (hW_d hu₁ hu₂ hLu₁ hLu₂) hW).congr_deriv (by field_simp; ring)

/-- Two-dimensional Wronskian-ratio basis theorem on any preconnected open set
$U \subseteq (0, \infty)$: the Wronskian ratios $\mathcal{W}\{w, u_2\} / \mathcal{W}\{u_1, u_2\}$
and $\mathcal{W}\{u_1, w\} / \mathcal{W}\{u_1, u_2\}$ have zero derivative on $U$, are constant
across $U$, and expand $w = c_1 u_1 + c_2 u_2$. -/
theorem eq_linear_comb_of_Lorigin_eq_zero (ω : ℝ) (ℓ : ℕ) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_pos : U ⊆ Ioi 0) {u₁ u₂ w : ℝ → ℂ}
    (hu₁ : ∀ r ∈ U, DifferentiableAt ℝ u₁ r ∧ DifferentiableAt ℝ (deriv u₁) r)
    (hu₂ : ∀ r ∈ U, DifferentiableAt ℝ u₂ r ∧ DifferentiableAt ℝ (deriv u₂) r)
    (hw : ∀ r ∈ U, DifferentiableAt ℝ w r ∧ DifferentiableAt ℝ (deriv w) r)
    (hLu₁ : ∀ r ∈ U, B.Lorigin ω ℓ u₁ r = 0) (hLu₂ : ∀ r ∈ U, B.Lorigin ω ℓ u₂ r = 0)
    (hLw : ∀ r ∈ U, B.Lorigin ω ℓ w r = 0) (hq1 : ∀ r ∈ U, B.qTilde1 ω ℓ r ≠ 0)
    (hW : ∀ r ∈ U, wronskian u₁ u₂ r ≠ 0) {r₀ : ℝ} (hr₀ : r₀ ∈ U) :
    let c₁ : ℂ := wronskian w u₂ r₀ / wronskian u₁ u₂ r₀
    let c₂ : ℂ := wronskian u₁ w r₀ / wronskian u₁ u₂ r₀
    (∀ r ∈ U, deriv (fun t ↦ wronskian w u₂ t / wronskian u₁ u₂ t) r = 0 ∧
      deriv (fun t ↦ wronskian u₁ w t / wronskian u₁ u₂ t) r = 0) ∧
    (∀ r ∈ U, wronskian w u₂ r / wronskian u₁ u₂ r = c₁ ∧
      wronskian u₁ w r / wronskian u₁ u₂ r = c₂ ∧ w r = c₁ * u₁ r + c₂ * u₂ r) := by
  intro c₁ c₂
  have hd₁ := fun r (hr : r ∈ U) ↦ B.wronsk_ratio_deriv ω ℓ (hU_pos hr) (hw r hr) (hu₂ r hr)
    (hu₁ r hr) (hu₂ r hr) (hLw r hr) (hLu₂ r hr) (hLu₁ r hr) (hLu₂ r hr) (hq1 r hr) (hW r hr)
  have hd₂ := fun r (hr : r ∈ U) ↦ B.wronsk_ratio_deriv ω ℓ (hU_pos hr) (hu₁ r hr) (hw r hr)
    (hu₁ r hr) (hu₂ r hr) (hLu₁ r hr) (hLw r hr) (hLu₁ r hr) (hLu₂ r hr) (hq1 r hr) (hW r hr)
  refine ⟨fun r hr ↦ ⟨(hd₁ r hr).deriv, (hd₂ r hr).deriv⟩, fun r hr ↦ ?_⟩
  have hc₁ : wronskian w u₂ r / wronskian u₁ u₂ r = c₁ := hU_open.is_const_of_deriv_eq_zero hU_conn
    (fun t ht ↦ (hd₁ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd₁ t ht).deriv) hr hr₀
  have hc₂ : wronskian u₁ w r / wronskian u₁ u₂ r = c₂ := hU_open.is_const_of_deriv_eq_zero hU_conn
    (fun t ht ↦ (hd₂ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd₂ t ht).deriv) hr hr₀
  have hcomb : wronskian w u₂ r * u₁ r + wronskian u₁ w r * u₂ r = w r * wronskian u₁ u₂ r := by
    simp only [wronskian_def]; ring
  exact ⟨hc₁, hc₂, by rw [← hc₁, ← hc₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hcomb,
    mul_div_cancel_right₀ _ (hW r hr)]⟩

private theorem fo_to_lorigin (ω : ℝ) (ℓ : ℕ) {U : Set ℝ} (hU : IsOpen U) (hUp : U ⊆ Ioi 0)
    (hreg : ℓ = 0 ∨ ∀ r ∈ U, B.Fell ω ℓ r ≠ 0) {w v : ℝ → ℂ}
    (hw : DifferentiableOn ℝ w U) (hv : DifferentiableOn ℝ v U)
    (hode : ∀ r ∈ U, B.FirstOrderHomogeneous ω ℓ w v r) :
    (∀ r ∈ U, Diff2 w r) ∧ (∀ r ∈ U, B.Lorigin ω ℓ w r = 0) ∧
      (∀ r ∈ U, v r = (r : ℂ) * deriv w r) := by
  have hv_eq : ∀ r ∈ U, v r = (r : ℂ) * deriv w r := fun r hr ↦
    (sub_eq_zero.mp ((B.firstOrderHomogeneous_iff ω ℓ w v r).mp (hode r hr)).2).symm
  refine ⟨fun r hr ↦ ⟨hw.differentiableAt (hU.mem_nhds hr), ?_⟩, fun r hr ↦ ?_, hv_eq⟩
  · refine ((hv.differentiableAt (hU.mem_nhds hr)).div ofRealCLM.differentiableAt
      (ofReal_ne_zero.mpr (ne_of_gt (hUp hr)))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hr] with t ht; simp only [Pi.div_apply, ofRealCLM_apply]
    rw [hv_eq t ht, mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (ne_of_gt (hUp ht)))]
  · exact ((B.firstOrderHomogeneous_iff_Lorigin ω ℓ (hUp hr) (hreg.imp id fun h ↦ h r hr)).mp
      (eventually_of_mem (hU.mem_nhds hr) hode)).2.self_of_nhds

/-- One-dimensional absorbing-boundary uniqueness up to scalar on any preconnected open
neighborhood $U \subseteq (0, \infty)$ containing $r_b$ and $r_{\max}$. -/
theorem abc_proportional_of_boundary (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_pos : U ⊆ Ioi 0)
    {r_b r_max : ℝ} (hr_b : r_b ∈ U) (hr_max : r_max ∈ U) {u₁ u₂ ϕPlus w₂ v₂ : ℝ → ℂ}
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U) (hϕP : ContDiffOn ℝ 2 ϕPlus U)
    (hLu₁ : ∀ r ∈ U, B.Lorigin ω ℓ u₁ r = 0) (hLu₂ : ∀ r ∈ U, B.Lorigin ω ℓ u₂ r = 0)
    (hLϕP : ∀ r ∈ U, B.Lorigin ω ℓ ϕPlus r = 0) (hq1 : ∀ r ∈ U, B.qTilde1 ω ℓ r ≠ 0)
    (hW : ∀ r ∈ U, wronskian u₁ u₂ r ≠ 0) (hreg : ℓ = 0 ∨ ∀ r ∈ U, B.Fell ω ℓ r ≠ 0)
    (hI_max : B.liouvilleFactor ω ℓ r_max ≠ 0) (hϕP_rb : ϕPlus r_b ≠ 0)
    (hbc_ϕP : B.liouvilleFactor ω ℓ r_max * ((r_max : ℂ) * deriv ϕPlus r_max) -
      (r_max : ℂ) * B.origABCCoeff ω ℓ zAbc r_max * ϕPlus r_max = 0)
    (hw₂ : DifferentiableOn ℝ w₂ U) (hv₂ : DifferentiableOn ℝ v₂ U)
    (hode₂ : ∀ r ∈ U, B.FirstOrderHomogeneous ω ℓ w₂ v₂ r) (hw₂_rb : w₂ r_b = 1)
    (hbc_w₂ : B.liouvilleFactor ω ℓ r_max * v₂ r_max -
      (r_max : ℂ) * B.origABCCoeff ω ℓ zAbc r_max * w₂ r_max = 0) :
    ∀ r ∈ U, w₂ r = ϕPlus r / ϕPlus r_b ∧ v₂ r = (r : ℂ) * deriv w₂ r := by
  obtain ⟨hdw₂, hLw₂, hv₂⟩ := B.fo_to_lorigin ω ℓ hU_open hU_pos hreg hw₂ hv₂ hode₂
  have hrm : (r_max : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (hU_pos hr_max))
  set α : ℂ := B.origABCCoeff ω ℓ zAbc r_max / B.liouvilleFactor ω ℓ r_max
  have hd_ϕP : deriv ϕPlus r_max = α * ϕPlus r_max := by
    dsimp only [α]; field_simp [hI_max]; exact mul_left_cancel₀ hrm (by linear_combination hbc_ϕP)
  have hd_w₂ : deriv w₂ r_max = α * w₂ r_max := by
    dsimp only [α]; field_simp [hI_max]; rw [hv₂ r_max hr_max] at hbc_w₂
    exact mul_left_cancel₀ hrm (by linear_combination hbc_w₂)
  have hexp_ϕP := (B.eq_linear_comb_of_Lorigin_eq_zero ω ℓ hU_open hU_conn hU_pos
    (d2_of_c2 hU_open hu₁) (d2_of_c2 hU_open hu₂) (d2_of_c2 hU_open hϕP)
    hLu₁ hLu₂ hLϕP hq1 hW hr_max).2
  have hexp_w₂ := (B.eq_linear_comb_of_Lorigin_eq_zero ω ℓ hU_open hU_conn hU_pos
    (d2_of_c2 hU_open hu₁) (d2_of_c2 hU_open hu₂) hdw₂ hLu₁ hLu₂ hLw₂ hq1 hW hr_max).2
  have hprop : ∀ r ∈ U, ϕPlus r_max * w₂ r = w₂ r_max * ϕPlus r := fun r hr ↦ by
    rw [(hexp_w₂ r hr).2.2, (hexp_ϕP r hr).2.2]; simp only [wronskian_def, hd_w₂, hd_ϕP]; ring
  have hrb : ϕPlus r_max = w₂ r_max * ϕPlus r_b := by simpa [hw₂_rb] using hprop r_b hr_b
  have hmax_ne : ϕPlus r_max ≠ 0 := fun h0 ↦ hϕP_rb (by
    have hall := (hexp_ϕP r_b hr_b).2.2
    rw [wronskian_def ϕPlus u₂, wronskian_def u₁ ϕPlus, hd_ϕP, h0] at hall
    simpa only [mul_zero, zero_mul, sub_zero, sub_self, zero_div, add_zero] using hall)
  refine fun r hr ↦ ⟨?_, hv₂ r hr⟩; field_simp [hϕP_rb]
  exact mul_left_cancel₀ hmax_ne (by linear_combination ϕPlus r_b * hprop r hr - ϕPlus r * hrb)

/-- Regular-at-zero first-order boundary-value problem on $(0, r_b)$ in the assembling
algorithm. -/
structure AlgorithmStep1a (ω : ℝ) (ℓ : ℕ) (r_b : ℝ) (w v : ℝ → ℂ) : Prop where
  diff_w : DifferentiableOn ℝ w (Ioo 0 r_b)
  diff_v : DifferentiableOn ℝ v (Ioo 0 r_b)
  cont_rb : ContinuousWithinAt w (Ioc 0 r_b) r_b
  ode : ∀ r ∈ Ioo 0 r_b, B.FirstOrderHomogeneous ω ℓ w v r
  tendsto_zero : Tendsto v (nhdsWithin 0 (Ioi 0)) (nhds 0)
  bc_rb : w r_b = 1

@[simp] theorem algorithmStep1a_iff (ω : ℝ) (ℓ : ℕ) (r_b : ℝ) (w v : ℝ → ℂ) :
    B.AlgorithmStep1a ω ℓ r_b w v ↔ DifferentiableOn ℝ w (Ioo 0 r_b) ∧
      DifferentiableOn ℝ v (Ioo 0 r_b) ∧ ContinuousWithinAt w (Ioc 0 r_b) r_b ∧
      (∀ r ∈ Ioo 0 r_b, B.FirstOrderHomogeneous ω ℓ w v r) ∧
      Tendsto v (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧ w r_b = 1 :=
  ⟨fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩⟩

/-- Absorbing-boundary first-order boundary-value problem on $U \supseteq (r_a, r_{\max}]$ in the
assembling algorithm. -/
structure AlgorithmStep1b (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) (U : Set ℝ) (r_b r_max : ℝ)
    (w v : ℝ → ℂ) : Prop where
  diff_w : DifferentiableOn ℝ w U
  diff_v : DifferentiableOn ℝ v U
  ode : ∀ r ∈ U, B.FirstOrderHomogeneous ω ℓ w v r
  bc_rb : w r_b = 1
  bc_rmax : B.liouvilleFactor ω ℓ r_max * v r_max -
    (r_max : ℂ) * B.origABCCoeff ω ℓ zAbc r_max * w r_max = 0

@[simp] theorem algorithmStep1b_iff (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) (U : Set ℝ) (r_b r_max : ℝ)
    (w v : ℝ → ℂ) :
    B.AlgorithmStep1b ω ℓ zAbc U r_b r_max w v ↔ DifferentiableOn ℝ w U ∧
      DifferentiableOn ℝ v U ∧ (∀ r ∈ U, B.FirstOrderHomogeneous ω ℓ w v r) ∧ w r_b = 1 ∧
      B.liouvilleFactor ω ℓ r_max * v r_max -
        (r_max : ℂ) * B.origABCCoeff ω ℓ zAbc r_max * w r_max = 0 :=
  ⟨fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ ↦ ⟨a, b, c, d, e⟩⟩

/-- Regular-at-zero selection: $\lim_{r \to 0^+} v_1(r) = 0$ annihilates any singular basis member
$\psi$ with $r \psi'(r) \not\to 0$ and forces $w_1 = \phi / \phi(r_b)$ on $(0, r_b]$. -/
theorem step1a_proportional_of_basis (ω : ℝ) (ℓ : ℕ) {r_b : ℝ} (hr_b : 0 < r_b) {ϕ ψ w₁ v₁ : ℝ → ℂ}
    (hϕ : ContDiffOn ℝ 2 ϕ (Ioo 0 r_b)) (hψ : ContDiffOn ℝ 2 ψ (Ioo 0 r_b))
    (hϕ_cont : ContinuousWithinAt ϕ (Ioc 0 r_b) r_b) (hϕ_rb : ϕ r_b ≠ 0)
    (hLϕ : ∀ r ∈ Ioo 0 r_b, B.Lorigin ω ℓ ϕ r = 0) (hLψ : ∀ r ∈ Ioo 0 r_b, B.Lorigin ω ℓ ψ r = 0)
    (hq1 : ∀ r ∈ Ioo 0 r_b, B.qTilde1 ω ℓ r ≠ 0) (hW : ∀ r ∈ Ioo 0 r_b, wronskian ϕ ψ r ≠ 0)
    (hreg : ℓ = 0 ∨ ∀ r ∈ Ioo 0 r_b, B.Fell ω ℓ r ≠ 0)
    (hϕ_zero : Tendsto (fun r : ℝ ↦ (r : ℂ) * deriv ϕ r) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hψ_sing : ¬ Tendsto (fun r : ℝ ↦ (r : ℂ) * deriv ψ r) (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (h1a : B.AlgorithmStep1a ω ℓ r_b w₁ v₁) :
    (∀ r ∈ Ioo 0 r_b, wronskian ϕ w₁ r / wronskian ϕ ψ r = 0) ∧
      (∀ r ∈ Ioc 0 r_b, w₁ r = ϕ r / ϕ r_b) ∧
      (∀ r ∈ Ioo 0 r_b, v₁ r = (r : ℂ) * deriv w₁ r) := by
  set U := Ioo 0 r_b
  obtain ⟨hdw₁, hLw₁, hv₁⟩ := B.fo_to_lorigin ω ℓ isOpen_Ioo Ioo_subset_Ioi_self hreg
    h1a.diff_w h1a.diff_v h1a.ode
  have hexp := (B.eq_linear_comb_of_Lorigin_eq_zero ω ℓ isOpen_Ioo (convex_Ioo 0 r_b).isPreconnected
    Ioo_subset_Ioi_self (d2_of_c2 isOpen_Ioo hϕ) (d2_of_c2 isOpen_Ioo hψ) hdw₁ hLϕ hLψ hLw₁ hq1 hW
    (r₀ := r_b / 2) ⟨by linarith, by linarith⟩).2
  set c₁ : ℂ := wronskian w₁ ψ (r_b / 2) / wronskian ϕ ψ (r_b / 2)
  set c₂ : ℂ := wronskian ϕ w₁ (r_b / 2) / wronskian ϕ ψ (r_b / 2)
  have hc₂ : c₂ = 0 := by
    by_contra hne; apply hψ_sing
    have hev : (fun r : ℝ ↦ (r : ℂ) * deriv ψ r) =ᶠ[nhdsWithin 0 (Ioi 0)]
        fun r : ℝ ↦ c₂⁻¹ * (v₁ r - c₁ * ((r : ℂ) * deriv ϕ r)) := by
      filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hr_b)] with r hr
      have hw_ev : w₁ =ᶠ[nhds r] fun t ↦ c₁ * ϕ t + c₂ * ψ t :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦ (hexp t ht).2.2
      rw [hv₁ r hr, hw_ev.deriv_eq, deriv_fun_add ((d2_of_c2 isOpen_Ioo hϕ r hr).1.const_mul c₁)
        ((d2_of_c2 isOpen_Ioo hψ r hr).1.const_mul c₂), deriv_const_mul_field,
        deriv_const_mul_field]; field_simp [hne]; ring
    rw [tendsto_congr' hev]
    simpa [hne] using (h1a.tendsto_zero.sub (hϕ_zero.const_mul c₁)).const_mul c₂⁻¹
  have hw₁ : ∀ r ∈ U, w₁ r = c₁ * ϕ r := fun r hr ↦ by simpa [hc₂] using (hexp r hr).2.2
  have hc₁ : c₁ = 1 / ϕ r_b := by
    have hnb : (nhdsWithin r_b U).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hr_b.ne]; exact ⟨hr_b.le, le_rfl⟩)
    have hle := nhdsWithin_mono r_b (Ioo_subset_Ioc_self : U ⊆ Ioc 0 r_b)
    have heq : (1 : ℂ) = c₁ * ϕ r_b := tendsto_nhds_unique
      (h1a.bc_rb ▸ h1a.cont_rb.tendsto.mono_left hle) (((hϕ_cont.tendsto.mono_left hle).const_mul
        c₁).congr' (eventuallyEq_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hw₁)).symm)
    rw [heq]; field_simp [hϕ_rb]
  refine ⟨fun r hr ↦ by rw [(hexp r hr).2.1, hc₂], fun r hr ↦ ?_, hv₁⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · rw [h1a.bc_rb, div_self hϕ_rb]
  · rw [hw₁ r ⟨hr.1, hlt⟩, hc₁, one_div_mul_eq_div]

private theorem locInt_greenBBreg (ω : ℝ) (ℓ : ℕ) {ϕ ϕP : ℝ → ℂ} (r : ℝ)
    (hϕ : ContDiffOn ℝ 1 ϕ (Ioi 0)) (hϕP : ContDiffOn ℝ 1 ϕP (Ioi 0))
    (hF0 : ∀ s > 0, B.F0 ω s ≠ 0) (hW : ∀ s > 0, wronskian ϕ ϕP s ≠ 0) :
    LocallyIntegrableOn (fun s ↦ B.greenBBreg ω ℓ ϕ ϕP r s) Ioi0 volume := by
  let A : ℝ → ℂ := fun x ↦ ((2 - x * invScaleHeight B.p0 x / B.gamma x : ℝ) : ℂ)
  let dϕ : ℝ → ℂ := fun x ↦ (x : ℂ) * deriv ϕ x + A x * ϕ x
  let dϕP : ℝ → ℂ := fun x ↦ (x : ℂ) * deriv ϕP x + A x * ϕP x
  let D : ℝ → ℂ := fun s ↦ wronskian ϕ ϕP s * B.frakF ω s * (s : ℂ) ^ 2
  set P : ℂ := -(((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.Fell ω ℓ r)
  have hA : ContinuousOn A (Ioi 0) := ofRealCLM.continuous.comp_continuousOn
    (continuousOn_const.sub ((continuousOn_id.mul B.c2_sh_p0.continuousOn).div
      (B.contDiff_gamma.continuousOn.mono Ioi_subset_Ici_self)
      fun _ hs ↦ (B.gamma_pos (le_of_lt hs)).ne'))
  have hid : ContinuousOn (fun s : ℝ ↦ (s : ℂ)) (Ioi 0) := ofRealCLM.continuous.continuousOn
  have hd1 := hϕ.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hd2 := hϕP.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hdϕ := (hid.mul hd1).add (hA.mul hϕ.continuousOn)
  have hdϕP := (hid.mul hd2).add (hA.mul hϕP.continuousOn)
  have hWc := ((hϕ.continuousOn.mul hd2).sub (hd1.mul hϕP.continuousOn)).congr
    fun s _ ↦ wronskian_def _ _ s
  have hFc : ContinuousOn (B.frakF ω) (Ioi 0) := ((ofRealCLM.continuous.comp_continuousOn
    ((B.contDiffOn_c0_sq.continuousOn.mono Ioi_subset_Ici_self).mul
      (B.contDiff_rho0.continuousOn.mono Ioi_subset_Ici_self))).mul
      fun _ hs ↦ (B.contDiffAt_F0 ω hs).continuousAt.continuousWithinAt).congr
      fun s _ ↦ B.frakF_def ω s
  have hDc : ContinuousOn D (Ioi 0) := (hWc.mul hFc).mul (hid.pow 2)
  have hDn : ∀ s ∈ Ioi (0 : ℝ), D s ≠ 0 := fun s hs ↦ mul_ne_zero (mul_ne_zero (hW s hs)
    (by rw [B.frakF_def]; exact mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2
          (B.c0_pos s (le_of_lt hs)).ne') (B.rho0_pos s (le_of_lt hs)).ne')) (hF0 s hs)))
    (pow_ne_zero 2 (ofReal_ne_zero.mpr (ne_of_gt hs)))
  rw [show (fun s ↦ B.greenBBreg ω ℓ ϕ ϕP r s) =
      gluedFun (fun s ↦ P * (dϕ s * dϕP r) / D s) (fun s ↦ P * (dϕ r * dϕP s) / D s) r by
    ext s; rw [B.greenBBreg_def, gluedFun_def, auxQ_def, auxT_def, auxT_def, auxG_def]
    dsimp only [P, D, dϕ, dϕP, A]; ring]
  exact locallyIntegrableOn_gluedFun r
    ((continuousOn_const.mul (hdϕ.mul continuousOn_const)).div hDc hDn)
    ((continuousOn_const.mul (continuousOn_const.mul hdϕP)).div hDc hDn)
private theorem eqOn_kernels {ω : ℝ} {ℓ : ℕ} {V : Set ℝ} (hV : IsOpen V) {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (h₁ : EqOn f₁ g₁ V) (h₂ : EqOn f₂ g₂ V) {r s : ℝ} (hr : r ∈ V) (hs : s ∈ V) :
    B.greenPP ω ℓ f₁ f₂ r s = B.greenPP ω ℓ g₁ g₂ r s ∧
      B.greenBP ω ℓ f₁ f₂ r s = B.greenBP ω ℓ g₁ g₂ r s ∧
      B.greenBBreg ω ℓ f₁ f₂ r s = B.greenBBreg ω ℓ g₁ g₂ r s := by
  have hd₁ := fun t (ht : t ∈ V) ↦ (eventuallyEq_of_mem (hV.mem_nhds ht) h₁).deriv_eq
  have hd₂ := fun t (ht : t ∈ V) ↦ (eventuallyEq_of_mem (hV.mem_nhds ht) h₂).deriv_eq
  simp only [B.greenPP_def, B.modalGreenPlus_def, B.greenBP_def, B.greenBBreg_def, auxQ_def,
    auxT_def, auxG_def, wronskian_def, h₁ hr, h₁ hs, h₂ hr, h₂ hs, hd₁ r hr, hd₁ s hs,
    hd₂ r hr, hd₂ s hs, and_self]

/-- Exactness of the Green's-kernel assembling algorithm on $(r_a, r_b)$ for all four directional
modal Green's kernels. -/
theorem assemble_algorithm_exact (ω : ℝ) (ℓ : ℕ) (zAbc : ℂ) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_pos : U ⊆ Ioi 0)
    {r_a r_b r_max : ℝ} (hra : 0 < r_a) (hrab : r_a < r_b) (hrbm : r_b ≤ r_max)
    (hIoc_sub : Ioc r_a r_max ⊆ U) (hI_ra : B.liouvilleFactor ω ℓ r_a ≠ 0)
    (hI_rb : B.liouvilleFactor ω ℓ r_b ≠ 0) (hI_max : B.liouvilleFactor ω ℓ r_max ≠ 0)
    {ϕ ϕPlus w₁ w₂ v₂ : ℝ → ℂ} (hϕ : ContDiffOn ℝ 2 ϕ (Ioi 0))
    (hϕPlus : ContDiffOn ℝ 2 ϕPlus (Ioi 0))
    (hLϕ : ∀ r ∈ U, B.Lorigin ω ℓ ϕ r = 0) (hLϕP : ∀ r ∈ U, B.Lorigin ω ℓ ϕPlus r = 0)
    (hq1 : ∀ r ∈ U, B.qTilde1 ω ℓ r ≠ 0) (hF0 : ∀ s > 0, B.F0 ω s ≠ 0)
    (hWref : ∀ s > 0, wronskian ϕ ϕPlus s ≠ 0) (hreg : ℓ = 0 ∨ ∀ r ∈ U, B.Fell ω ℓ r ≠ 0)
    (hϕ_rb : ϕ r_b ≠ 0) (hϕP_rb : ϕPlus r_b ≠ 0)
    (hbc_ϕP : B.liouvilleFactor ω ℓ r_max * ((r_max : ℂ) * deriv ϕPlus r_max) -
      (r_max : ℂ) * B.origABCCoeff ω ℓ zAbc r_max * ϕPlus r_max = 0)
    (hw₁_prop : ∃ c : ℂ, ∀ r ∈ Ioc 0 r_b, w₁ r = c * ϕ r)
    (hw₁_rb : w₁ r_b = 1) (hw₁_out : ∀ t > r_b, w₁ t = 0)
    (h1b : B.AlgorithmStep1b ω ℓ zAbc U r_b r_max w₂ v₂) (hw₂_out : ∀ t ∈ Ioo 0 r_a, w₂ t = 0) :
    let ϕ₁ : ℝ → ℂ := fun r ↦ B.liouvilleFactor ω ℓ r_b * w₁ r
    let ϕ₂ : ℝ → ℂ := fun r ↦ B.liouvilleFactor ω ℓ r_a * w₂ r
    (∀ r ∈ Ioo r_a r_b, ∀ s ∈ Ioo r_a r_b,
      B.greenPP ω ℓ ϕ₁ ϕ₂ r s = B.greenPP ω ℓ ϕ ϕPlus r s ∧
      B.greenBP ω ℓ ϕ₁ ϕ₂ r s = B.greenBP ω ℓ ϕ ϕPlus r s ∧
      B.greenBP ω ℓ ϕ₁ ϕ₂ s r = B.greenPB ω ℓ ϕ ϕPlus r s ∧
      B.greenBBreg ω ℓ ϕ₁ ϕ₂ r s = B.greenBBreg ω ℓ ϕ ϕPlus r s) ∧
    (∀ r ∈ Ioo r_a r_b, ∀ φ : 𝓓(Ioi0, ℂ), tsupport φ ⊆ Ioo r_a r_b →
      (B.greenBBDist ω ℓ ϕ₁ ϕ₂ r).complexPairing φ =
        (B.greenBBDist ω ℓ ϕ ϕPlus r).complexPairing φ) := by
  intro ϕ₁ ϕ₂; obtain ⟨c, hc⟩ := hw₁_prop
  have hc_val : c = 1 / ϕ r_b := by
    have h1 := hc r_b ⟨lt_trans hra hrab, le_rfl⟩; rw [hw₁_rb] at h1; rw [h1]; field_simp [hϕ_rb]
  have hw₂_eq := B.abc_proportional_of_boundary ω ℓ zAbc hU_open hU_conn hU_pos
    (hIoc_sub ⟨hrab, hrbm⟩) (hIoc_sub ⟨lt_of_lt_of_le hrab hrbm, le_rfl⟩)
    (hϕ.mono hU_pos) (hϕPlus.mono hU_pos) (hϕPlus.mono hU_pos) hLϕ hLϕP hLϕP hq1
    (fun r hr ↦ hWref r (hU_pos hr)) hreg hI_max hϕP_rb hbc_ϕP
    h1b.diff_w h1b.diff_v h1b.ode h1b.bc_rb h1b.bc_rmax
  set c₁ : ℂ := B.liouvilleFactor ω ℓ r_b / ϕ r_b
  set c₂ : ℂ := B.liouvilleFactor ω ℓ r_a / ϕPlus r_b
  have hc₁ : c₁ ≠ 0 := div_ne_zero hI_rb hϕ_rb; have hc₂ : c₂ ≠ 0 := div_ne_zero hI_ra hϕP_rb
  have heq₁ : EqOn ϕ₁ (fun t ↦ c₁ * ϕ t) (Ioo r_a r_b) := fun t ht ↦ by
    dsimp only [ϕ₁, c₁]; rw [hc t ⟨lt_trans hra ht.1, ht.2.le⟩, hc_val]; ring
  have heq₂ : EqOn ϕ₂ (fun t ↦ c₂ * ϕPlus t) (Ioo r_a r_b) := fun t ht ↦ by
    dsimp only [ϕ₂, c₂]; rw [(hw₂_eq t (hIoc_sub ⟨ht.1, le_trans ht.2.le hrbm⟩)).1]; ring
  have hpt : ∀ r ∈ Ioo r_a r_b, ∀ s ∈ Ioo r_a r_b,
      B.greenPP ω ℓ ϕ₁ ϕ₂ r s = B.greenPP ω ℓ ϕ ϕPlus r s ∧
      B.greenBP ω ℓ ϕ₁ ϕ₂ r s = B.greenBP ω ℓ ϕ ϕPlus r s ∧
      B.greenBP ω ℓ ϕ₁ ϕ₂ s r = B.greenPB ω ℓ ϕ ϕPlus r s ∧
      B.greenBBreg ω ℓ ϕ₁ ϕ₂ r s = B.greenBBreg ω ℓ ϕ ϕPlus r s := fun r hr s hs ↦ by
    obtain ⟨hPP, hBP, hBB⟩ := B.eqOn_kernels isOpen_Ioo heq₁ heq₂ hr hs
    obtain ⟨_, hBPsr, _⟩ := B.eqOn_kernels isOpen_Ioo heq₁ heq₂ hs hr
    exact ⟨hPP.trans (B.greenPP_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂ r s),
      hBP.trans (B.greenBP_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂ r s),
      hBPsr.trans ((B.greenBP_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂ s r).trans
        (B.greenPB_eq_greenBP_swap ω ℓ ϕ ϕPlus r s).symm),
      hBB.trans (B.greenBBreg_scale_invariant ω ℓ ϕ ϕPlus hc₁ hc₂ r s)⟩
  refine ⟨hpt, fun r hr φ hsupp ↦ ?_⟩
  have hli_ref := B.locInt_greenBBreg ω ℓ r (hϕ.of_le (by norm_num))
    (hϕPlus.of_le (by norm_num)) hF0 hWref
  have hae : (fun s ↦ B.greenBBreg ω ℓ ϕ₁ ϕ₂ r s) =ᵐ[volume.restrict (Ioi 0)]
      indicator (Ioo r_a r_b) (fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s) := by
    filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet, ae_restrict_of_ae
      (compl_mem_ae_iff.mpr ((finite_singleton r_b |>.insert r_a).measure_zero volume))] with
      s hs_pos hs_ne
    by_cases hs_in : s ∈ Ioo r_a r_b
    · rw [indicator_of_mem hs_in, (hpt r hr s hs_in).2.2.2]
    · rw [indicator_of_notMem hs_in]
      have hW0 : wronskian ϕ₁ ϕ₂ s = 0 := by
        rcases lt_or_gt_of_ne (fun h ↦ hs_ne (Or.inl h)) with hsa | has
        · have hev : ϕ₂ =ᶠ[nhds s] fun _ ↦ (0 : ℂ) := eventually_of_mem (Ioo_mem_nhds hs_pos hsa)
            fun t ht ↦ mul_eq_zero_of_right _ (hw₂_out t ht)
          rw [wronskian_def, hev.eq_of_nhds, hev.deriv_eq]; simp
        · have hev : ϕ₁ =ᶠ[nhds s] fun _ ↦ (0 : ℂ) := eventually_of_mem (Ioi_mem_nhds
            (lt_of_le_of_ne (not_lt.mp fun h ↦ hs_in ⟨has, h⟩) fun h ↦ hs_ne (Or.inr h.symm)))
            fun t ht ↦ mul_eq_zero_of_right _ (hw₁_out t ht)
          rw [wronskian_def, hev.eq_of_nhds, hev.deriv_eq]; simp
      rw [B.greenBBreg_def, hW0, zero_mul, zero_mul, div_zero]
  have hli_asm : LocallyIntegrableOn (fun s ↦ B.greenBBreg ω ℓ ϕ₁ ϕ₂ r s) Ioi0 volume := by
    rw [coe_Ioi0]
    have href : LocallyIntegrableOn (fun s ↦ B.greenBBreg ω ℓ ϕ ϕPlus r s) (Ioi 0) volume := by
      rwa [← coe_Ioi0]
    exact ((locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun K hKs hKc ↦
      ((locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mp href K hKs hKc).indicator
        measurableSet_Ioo).congr hae.symm
  rw [B.greenBBDist_def, B.greenBBDist_def, sub_eq_add_neg, sub_eq_add_neg,
    Distribution.complexPairing_add, Distribution.complexPairing_add,
    Distribution.complexPairing_ofFun hli_asm φ, Distribution.complexPairing_ofFun hli_ref φ]
  congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Ioo r_a r_b
  · dsimp only; rw [(hpt r hr s hs).2.2.2]
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp hm)]

private def gFlux (ω : ℝ) (ℓ : ℕ) (a : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((B.gamma r * B.p0 r * r ^ 2 : ℝ) : ℂ) * (B.F0 ω r / B.Fell ω ℓ r) *
    (deriv a r + ((2 / r - invScaleHeight B.p0 r / B.gamma r : ℝ) : ℂ) * a r)
private theorem anti_gFlux (ω : ℝ) (ℓ : ℕ) {a : ℝ → ℂ} (hω : 0 < ω)
    (hΓ : ∀ r > 0, 0 < B.Gamma ω r) (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hLa : ∀ r > 0, B.Lorigin ω ℓ a r = 0) :
    AntitoneOn (fun r ↦ (star (a r) * B.gFlux ω ℓ a r).im) (Ioi 0) := by
  have hstep : ∀ r ∈ Ioi (0 : ℝ), ∃ f' : ℝ,
      HasDerivAt (fun t ↦ (star (a t) * B.gFlux ω ℓ a t).im) f' r ∧ f' ≤ 0 := fun r hr ↦ by
    have hr0 : 0 ≤ r := le_of_lt hr; have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hr)
    have hF0 := B.F0_ne_zero_of_pos hω hr (hΓ r hr)
    have hFl := B.Fell_ne_zero_of_pos (ℓ := ℓ) hω hr (hΓ r hr)
    obtain ⟨ha_d, ha'_d⟩ := d2_of_c2 isOpen_Ioi ha r hr
    let gp : ℝ → ℝ := fun t ↦ B.gamma t * B.p0 t
    have hgp_pos : 0 < gp r := mul_pos (B.gamma_pos hr0) (B.p0_pos r hr0)
    have hgp_d : HasDerivAt gp (-invScaleHeight gp r * gp r) r :=
      ((B.differentiableAt_gamma hr).fun_mul (B.differentiableAt_p0 hr)).hasDerivAt.congr_deriv
        (by change deriv gp r = _; rw [invScaleHeight_def]; field_simp [hgp_pos.ne'])
    let w : ℝ → ℝ := fun t ↦ gp t * t ^ 2
    have hw_pos : 0 < w r := mul_pos hgp_pos (sq_pos_of_pos hr)
    have hw_d : HasDerivAt (fun t ↦ (w t : ℂ)) (((-invScaleHeight gp r + 2 / r) * w r : ℝ) : ℂ) r :=
      ((hgp_d.fun_mul (by simpa using hasDerivAt_pow 2 r : HasDerivAt _ (2 * r) r)).ofReal_comp
        ).congr_deriv (by dsimp only [w]; push_cast; field_simp [ne_of_gt hr])
    have hF0_d := ((B.contDiffAt_F0 ω hr).differentiableAt (by norm_num)).hasDerivAt
    have hFl_d : HasDerivAt (B.Fell ω ℓ) (deriv (B.F0 ω) r) r := by
      rw [show B.Fell ω ℓ = _ from funext (B.Fell_eq_F0_sub ω ℓ)]; exact hF0_d.sub_const _
    set L : ℂ := ((ℓ * (ℓ + 1) : ℕ) : ℂ)
    have hQ_d : HasDerivAt (fun t ↦ B.F0 ω t / B.Fell ω ℓ t)
        (-(L * deriv (B.F0 ω) r / B.Fell ω ℓ r ^ 2)) r :=
      (hF0_d.div hFl_d hFl).congr_deriv (by
        have hsub : B.F0 ω r - B.Fell ω ℓ r = L := by dsimp [L]; rw [B.Fell_eq_F0_sub]; ring
        field_simp [hFl]; linear_combination -deriv (B.F0 ω) r * hsub)
    have hwQ_d : HasDerivAt (fun t ↦ (w t : ℂ) * (B.F0 ω t / B.Fell ω ℓ t))
        (-(w r : ℂ) * B.qTilde2 ω ℓ r) r :=
      (hw_d.mul hQ_d).congr_deriv (by rw [B.qTilde2_eq ω ℓ hF0]; dsimp [L]; push_cast; ring)
    let β : ℝ → ℝ := fun t ↦ invScaleHeight B.p0 t / B.gamma t
    have hβ_d : DifferentiableAt ℝ β r := ((B.c2_sh_p0.contDiffAt (Ioi_mem_nhds hr)).div
      (B.contDiff_gamma.contDiffAt (Ici_mem_nhds hr))
      (B.gamma_pos hr0).ne').differentiableAt (by norm_num)
    let α : ℝ → ℝ := fun t ↦ 2 / t - β t; set α' : ℝ := -2 / r ^ 2 - deriv β r
    have hα_d : HasDerivAt (fun t ↦ (α t : ℂ)) (α' : ℂ) r :=
      (((by simpa [div_eq_mul_inv, sq] using (hasDerivAt_inv (ne_of_gt hr)).const_mul (2 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ 2 / t) _ r).sub hβ_d.hasDerivAt)).ofReal_comp
    let D : ℝ → ℂ := fun t ↦ deriv a t + (α t : ℂ) * a t
    have hD_d : HasDerivAt D (deriv (deriv a) r + (α' : ℂ) * a r + (α r : ℂ) * deriv a r) r :=
      (ha'_d.hasDerivAt.add (hα_d.mul ha_d.hasDerivAt)).congr_deriv (by ring)
    have hΨ_d := (hwQ_d.mul hD_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      change B.gFlux ω ℓ a t = ((w t : ℂ) * (B.F0 ω t / B.Fell ω ℓ t)) * D t
      simp only [gFlux, w, gp, D, α, β, mul_assoc])
    set Q : ℂ := B.F0 ω r / B.Fell ω ℓ r
    have hdd : (w r : ℂ) * Q * deriv (deriv a) r - (w r : ℂ) * B.qTilde2 ω ℓ r * deriv a r =
        (w r : ℂ) * B.qTilde3 ω ℓ r * a r := by
      have h0 := hLa r hr
      rw [B.Lorigin_eq_LoriginStd ω ℓ hr ha'_d, B.LoriginStd_def, B.qTilde1_eq ω ℓ hF0] at h0
      dsimp only [Q]; linear_combination -(w r : ℂ) * h0
    set rc : ℝ := deriv B.phi0Deriv r / B.c0 r ^ 2 + 2 / r ^ 2 +
      2 * (invScaleHeight gp r / r - β r / r) - (invScaleHeight gp r - 2 / r) * α r + α' - α r ^ 2
    have hC_eq : B.qTilde3 ω ℓ r - B.qTilde2 ω ℓ r * (α r : ℂ) + Q * (α' : ℂ) - Q * (α r : ℂ) ^ 2 =
        -B.k0Sq ω r + (rc : ℂ) := by
      dsimp only [Q]
      rw [B.qTilde3_eq ω ℓ hF0, B.qTilde2_eq ω ℓ hF0, B.qHat3Base_def, B.kBuoyancySq_eq hr]
      have hsub : B.F0 ω r - ((ℓ * (ℓ + 1) : ℕ) : ℂ) = B.Fell ω ℓ r := (B.Fell_eq_F0_sub ω ℓ r).symm
      dsimp only [rc, α, α', β, gp]; push_cast at hsub ⊢
      field_simp [hFl, hr_ne, ofReal_ne_zero.mpr (B.gamma_pos hr0).ne']; rw [← hsub]; ring
    have hprod_d : HasDerivAt (fun t ↦ star (a t) * B.gFlux ω ℓ a t)
        (((w r * ‖D r‖ ^ 2 : ℝ) : ℂ) * Q +
          ((w r * ‖a r‖ ^ 2 : ℝ) : ℂ) * (-B.k0Sq ω r + (rc : ℂ))) r :=
      ((ha_d.hasDerivAt.star).mul hΨ_d).congr_deriv (by
        have hcD : (‖D r‖ : ℂ) ^ 2 = (star (deriv a r) + (α r : ℂ) * star (a r)) * D r := by
          rw [← conj_mul' (D r), show (starRingEnd ℂ) (D r) = star (deriv a r) + (α r : ℂ) *
            star (a r) by dsimp only [D]; simp only [map_add, map_mul, conj_ofReal]; rfl]
        rw [ofReal_mul (w r), ofReal_pow ‖D r‖, hcD, ofReal_mul (w r), ofReal_pow ‖a r‖,
          ← conj_mul' (a r), show B.gFlux ω ℓ a r = (w r : ℂ) * Q * D r by
            simp only [gFlux, Q, w, gp, D, α, β, mul_assoc]]
        change _ = _ + (w r : ℂ) * (star (a r) * a r) * _; dsimp only [D, Q]
        linear_combination star (a r) * hdd + (w r : ℂ) * (star (a r) * a r) * hC_eq)
    refine ⟨_, imCLM.hasFDerivAt.comp_hasDerivAt r hprod_d, ?_⟩
    have hQ_im : Q.im ≤ 0 := by
      have hsub : B.F0 ω r = B.Fell ω ℓ r + L := by dsimp [L]; rw [B.Fell_eq_F0_sub]; ring
      rw [show Q = 1 + L / B.Fell ω ℓ r by dsimp [Q]; field_simp [hFl]; linear_combination hsub,
        add_im, one_im, zero_add, div_eq_mul_inv]
      dsimp only [L]; rw [← ofReal_natCast, im_ofReal_mul, inv_im]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (B.Fell_im_pos (ℓ := ℓ) hω hr (hΓ r hr)).le) (normSq_nonneg _))
    have hk0_im : 0 < (B.k0Sq ω r).im := by
      rw [B.k0Sq_im]; have := B.Rsun_pos; have := hΓ r hr; have := B.c0_pos r hr0; positivity
    simp only [imCLM_apply]
    rw [add_im, im_ofReal_mul, im_ofReal_mul, add_im, neg_im, ofReal_im, add_zero]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw_pos.le (sq_nonneg ‖D r‖)) hQ_im,
      mul_nonneg (mul_nonneg hw_pos.le (sq_nonneg ‖a r‖)) hk0_im.le]
  exact antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun r hr ↦ (hstep r hr).choose_spec.1.continuousAt.continuousWithinAt)
    (fun r hr ↦ by
      rw [interior_Ioi] at hr
      exact (hstep r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [interior_Ioi] at hr; rw [(hstep r hr).choose_spec.1.deriv]
      exact (hstep r hr).choose_spec.2)
private theorem lorigin_add (ω : ℝ) (ℓ : ℕ) {u₁ u₂ : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu₁ : ContDiffOn ℝ 2 u₁ (Ioi 0)) (hu₂ : ContDiffOn ℝ 2 u₂ (Ioi 0)) :
    B.Lorigin ω ℓ (fun t ↦ u₁ t + u₂ t) r = B.Lorigin ω ℓ u₁ r + B.Lorigin ω ℓ u₂ r := by
  have hd_ev : deriv (fun t ↦ u₁ t + u₂ t) =ᶠ[nhds r] fun t ↦ deriv u₁ t + deriv u₂ t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact deriv_fun_add (d2_of_c2 isOpen_Ioi hu₁ t ht).1 (d2_of_c2 isOpen_Ioi hu₂ t ht).1
  have hd1 := (d2_of_c2 isOpen_Ioi hu₁ r hr).2; have hd2 := (d2_of_c2 isOpen_Ioi hu₂ r hr).2
  rw [B.Lorigin_eq_LoriginStd ω ℓ hr ((hd1.add hd2).congr_of_eventuallyEq hd_ev),
    B.Lorigin_eq_LoriginStd ω ℓ hr hd1, B.Lorigin_eq_LoriginStd ω ℓ hr hd2, B.LoriginStd_def,
    B.LoriginStd_def, B.LoriginStd_def, hd_ev.deriv_eq, hd_ev.eq_of_nhds, deriv_fun_add hd1 hd2]
  ring

end SolarBackground

private theorem cSB_abc_u2_ne :
    let B := canonicalSolarBackground
    B.liouvilleFactor 100 2 6 * ((6 : ℂ) * deriv (B.origFundSol2 100 2) 6) -
      (6 : ℂ) * B.origABCCoeff 100 2 (B.zHFG2 100 2 6) 6 * B.origFundSol2 100 2 6 ≠ 0 := by
  intro B hL0; set z := B.zHFG2 100 2 6; set u := B.origFundSol2 100 2
  have ⟨h100, h6⟩ : (0 : ℝ) < 100 ∧ (0 : ℝ) < 6 := by norm_num
  have hΓ : ∀ r > 0, 0 < B.Gamma 100 r := fun _ _ ↦ by change (0 : ℝ) < 1; norm_num
  have h56 : B.ra < 6 := by change (5 : ℝ) < 6; norm_num
  have hI6 := B.liouvilleFactor_ne_zero 100 2 h6 (B.F0_ne_zero_of_pos h100 h6 (hΓ 6 h6))
    (B.Fell_ne_zero_of_pos (ℓ := 2) h100 h6 (hΓ 6 h6))
  have hdu : deriv u 6 = (B.origABCCoeff 100 2 z 6 / B.liouvilleFactor 100 2 6) * u 6 := by
    field_simp [hI6]; exact mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0) (by
      linear_combination (hL0 : B.liouvilleFactor 100 2 6 * ((6 : ℂ) * deriv u 6) -
        (6 : ℂ) * B.origABCCoeff 100 2 z 6 * u 6 = 0))
  have hu6_ne : u 6 ≠ 0 := fun hu0 ↦ by
    have hW := B.wronskian_origFundSol_ne_zero 100 2 h6 h100 hΓ
    rw [wronskian_def, show B.origFundSol2 100 2 = u from rfl, hdu, hu0] at hW; simp at hW
  have hanti : (star (u 6) * B.gFlux 100 2 u 6).im ≤ (star (u 1) * B.gFlux 100 2 u 1).im :=
    B.anti_gFlux 100 2 (a := u) h100 hΓ (B.contDiffOn_origFundSol2 100 2 h100 hΓ)
      (fun r hr ↦ B.Lorigin_origFundSol2_eq_zero 100 2 hr h100 hΓ) zero_lt_one h6 (by norm_num)
  have hu1 : u 1 = 0 := by dsimp only [u]; rw [B.origFundSol2_def, B.conjFundSol2_one, mul_zero]
  rw [hu1, star_zero, zero_mul, zero_im] at hanti
  have hca : B.c_a ^ 2 = 3 / 20 := Real.sq_sqrt (by norm_num)
  have hkA : B.kAtmoSq 100 = ((200000 / 3 : ℝ) : ℂ) + ((4000 / 3 : ℝ) : ℂ) * I := by
    rw [B.kAtmoSq_def, hca]
    change ((1 ^ 2 : ℝ) : ℂ) * ((((100 ^ 2 : ℝ) : ℂ) + 2 * I * 100 * 1) / ((3 / 20 : ℝ) : ℂ)) = _
    push_cast; ring
  have hksfA : B.ksfAtmoSq 100 = ((799997 / 12 : ℝ) : ℂ) + ((4000 / 3 : ℝ) : ℂ) * I := by
    rw [B.ksfAtmoSq_def, hkA]; change _ - (((1 : ℝ) ^ 2 / 4 : ℝ) : ℂ) = _; push_cast; ring
  have hkA_n : ‖B.kAtmoSq 100‖ ≤ 68000 := by
    rw [hkA]
    exact (norm_add_le _ _).trans (by rw [norm_real, norm_mul, norm_real, norm_I]; norm_num)
  set k : ℂ := B.ksfAtmo 100; have hksq : k ^ 2 = B.ksfAtmoSq 100 := sqrtUpper_sq _
  have hki : 0 < k.im := im_sqrtUpper_pos fun h ↦ by rw [hksfA] at h; norm_num at h
  have hk_im : k.re * k.im + k.im * k.re = 4000 / 3 := by
    have h := congrArg im hksq; rw [sq, mul_im, hksfA] at h
    simpa [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] using h
  have hk_re : k.re * k.re - k.im * k.im = 799997 / 12 := by
    have h := congrArg re hksq; rw [sq, mul_re, hksfA] at h
    simpa [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] using h
  have hkr : 250 < k.re := by nlinarith [sq_nonneg k.im]
  have hkn : ‖k‖ < 300 := (norm_le_abs_re_add_abs_im k).trans_lt (by
    rw [abs_of_pos (by linarith), abs_of_pos hki]
    have : k.im < 3 := by nlinarith
    have : k.re < 260 := by nlinarith [sq_nonneg k.im]
    linarith)
  have hε : ‖B.epsHFG 100 2 6‖ < 1 := canonicalSolarBackground_abc_joint_nonvacuous.2.2.2.2.2.2.1
  have hz_eq : z = I * k * (1 + B.epsHFG 100 2 6 / 2) := by
    dsimp only [z]; rw [B.zHFG2_def, B.epsHFG_def]; ring
  have hz_im : 90 < z.im := by
    rw [hz_eq, mul_add, mul_one, add_im, I_mul_im]
    have hrem : ‖I * k * (B.epsHFG 100 2 6 / 2)‖ < 150 := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_div, Complex.norm_ofNat]
      nlinarith [norm_nonneg k, norm_nonneg (B.epsHFG 100 2 6)]
    linarith [neg_le_of_abs_le ((abs_im_le_norm _).trans hrem.le)]
  have hz_n : ‖z‖ < 450 := by
    rw [hz_eq, norm_mul, norm_mul, norm_I, one_mul]
    have h1 : ‖(1 : ℂ) + B.epsHFG 100 2 6 / 2‖ ≤ 3 / 2 :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_div, Complex.norm_ofNat]; linarith)
    nlinarith [norm_nonneg k, norm_nonneg ((1 : ℂ) + B.epsHFG 100 2 6 / 2)]
  have hp6_nn : 0 ≤ B.phi0Deriv 6 := B.phi0Deriv_def 6 ▸
    gravPotentialDeriv_nonneg B.G_nonneg h6.le fun s hs ↦ (B.rho0_pos s hs.1).le
  have hE6 := canonicalSolarBackground_Ehe_atmo_neg 6 (by norm_num)
  have hp6_lt : B.phi0Deriv 6 < 1 / 10 := by
    have hE := hE6
    rw [B.Ehe_def, hydrostaticDeviation_def, ← B.phi0Deriv_def, B.c0_atmo 6 h56.le, hca,
      B.invScaleHeight_p0_atmo h56] at hE
    change B.phi0Deriv 6 / (3 / 20) - (1 : ℝ) / (3 / 2) < 0 at hE; linarith
  have hF0_re : (2400000 : ℝ) ≤ (B.F0 100 6).re := by
    rw [B.F0_def, B.k0Sq_atmo 100 h56.le, hkA]; simp; norm_num; linarith
  have hF0_n : (2400000 : ℝ) ≤ ‖B.F0 100 6‖ :=
    hF0_re.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have hF2_n : (2000000 : ℝ) ≤ ‖B.Fell 100 2 6‖ :=
    (by rw [B.Fell_eq_F0_sub]; simp; linarith : (2000000 : ℝ) ≤ _).trans
      ((le_abs_self _).trans (abs_re_le_norm _))
  have hdF0_n : ‖deriv (B.F0 100) 6‖ < 1000000 := by
    let fr : ℝ → ℝ := fun t ↦ (2 / 3) * t - (20 / 3) * (t * B.phi0Deriv t)
    have hev : B.F0 100 =ᶠ[nhds (6 : ℝ)] fun t : ℝ ↦ B.kAtmoSq 100 * (t : ℂ) ^ 2 + (fr t : ℂ) := by
      filter_upwards [Ioi_mem_nhds h56] with t ht
      rw [B.F0_def, B.k0Sq_atmo 100 ht.le, B.Ehe_def, hydrostaticDeviation_def,
        ← B.phi0Deriv_def, B.c0_atmo t ht.le, hca, B.invScaleHeight_p0_atmo ht]
      change _ - (t : ℂ) * ((B.phi0Deriv t / (3 / 20) - 1 / (3 / 2) : ℝ) : ℂ) = _
      dsimp only [fr]; push_cast; ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ B.kAtmoSq 100 * (t : ℂ) ^ 2) (12 * B.kAtmoSq 100) 6 :=
      (((hasDerivAt_id (6 : ℝ)).ofReal_comp.pow 2).const_mul (B.kAtmoSq 100)).congr_deriv
        (by simp only [id_eq]; push_cast; ring)
    have hp := (hasDerivAt_id (6 : ℝ)).mul (B.differentiableAt_phi0Deriv h6).hasDerivAt
    rw [B.deriv_phi0Deriv h6] at hp
    set d2 : ℝ := 2 / 3 - (20 / 3 : ℝ) * (6 * Real.exp (-6) - B.phi0Deriv 6)
    have hd2 : HasDerivAt fr d2 6 :=
      (((hasDerivAt_id (6 : ℝ)).const_mul (2 / 3 : ℝ)).sub (hp.const_mul (20 / 3 : ℝ))).congr_deriv
        (by change 2 / 3 * 1 - 20 / 3 * (1 * _ + 6 * (4 * Real.pi * (1 / (4 * Real.pi)) * 1 ^ 2 *
          Real.exp (-6) - 2 / 6 * _)) = d2; dsimp only [d2]; field_simp [Real.pi_ne_zero]; ring)
    rw [((hd1.add hd2.ofReal_comp).congr_of_eventuallyEq hev).deriv]
    have h1 : ‖12 * B.kAtmoSq 100‖ ≤ 816000 := by
      rw [norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num]; linarith
    have h2 : ‖(d2 : ℂ)‖ < 42 := by
      rw [norm_real, Real.norm_eq_abs, abs_lt]; dsimp only [d2]
      have := Real.exp_pos (-6); have : Real.exp (-6) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      constructor <;> linarith
    linarith [norm_add_le (12 * B.kAtmoSq 100) (d2 : ℂ)]
  set ε₁ : ℂ := (6 : ℂ) / B.Fell 100 2 6; set ε₂ : ℂ := 3 * B.frakT 100 2 6
  have hε₁ : ‖ε₁‖ < 1 / 1000 := by
    dsimp only [ε₁]; rw [norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num,
      div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hε₂ : ‖ε₂‖ < 1 := by
    dsimp only [ε₂]; rw [B.frakT_def, norm_mul, norm_div, norm_mul,
      show ‖(3 : ℂ)‖ = 3 by norm_num, ← mul_div_assoc, div_lt_one (by positivity)]; nlinarith
  set g6 : ℝ := B.gamma 6 * B.p0 6 * 6 ^ 2
  have hflux : star (u 6) * B.gFlux 100 2 u 6 =
      (((g6 * ‖u 6‖ ^ 2 : ℝ)) : ℂ) * ((1 + ε₁) * (z + ε₂)) := by
    have hlog := B.deriv_liouvilleFactor_div 100 2 h6 (B.F0_mem_slitPlane_of_pos h100 h6 (hΓ 6 h6))
      (B.Fell_mem_slitPlane_of_pos 2 h100 h6 (hΓ 6 h6))
    have hsh_gp : invScaleHeight (fun t ↦ B.gamma t * B.p0 t) 6 = 1 := by
      rw [B.invScaleHeight_gamma_p0_atmo h56]; rfl
    have hsh_p : invScaleHeight B.p0 6 / B.gamma 6 = 2 / 3 := by
      rw [B.invScaleHeight_p0_atmo h56]; change (1 : ℝ) / (3 / 2) = _; norm_num
    have hQ : B.F0 100 6 / B.Fell 100 2 6 = 1 + ε₁ := by
      have hne := B.Fell_ne_zero_of_pos (ℓ := 2) h100 h6 (hΓ 6 h6)
      dsimp only [ε₁]; field_simp [hne]; rw [B.Fell_eq_F0_sub]; push_cast; ring
    have hD6 : deriv u 6 + ((2 / (6 : ℝ) - invScaleHeight B.p0 6 / B.gamma 6 : ℝ) : ℂ) * u 6 =
        (z + ε₂) * u 6 := by
      rw [hdu, B.origABCCoeff_def, add_div, mul_div_cancel_right₀ _ hI6, hlog, hsh_gp, hsh_p]
      dsimp only [ε₂]; push_cast; ring
    dsimp only [SolarBackground.gFlux]; rw [hQ, hD6]
    have hconj : star (u 6) * u 6 = ((‖u 6‖ ^ 2 : ℝ) : ℂ) := ofReal_pow _ _ ▸ conj_mul' (u 6)
    rw [show star (u 6) * (((B.gamma 6 * B.p0 6 * 6 ^ 2 : ℝ) : ℂ) * (1 + ε₁) * ((z + ε₂) * u 6)) =
      (g6 : ℂ) * (star (u 6) * u 6) * ((1 + ε₁) * (z + ε₂)) by dsimp [g6]; ring, hconj]
    push_cast; ring
  have hw6_pos : 0 < g6 * ‖u 6‖ ^ 2 := mul_pos (mul_pos (mul_pos (B.gamma_pos h6.le)
    (B.p0_pos 6 h6.le)) (by norm_num)) (sq_pos_of_pos (norm_pos_iff.mpr hu6_ne))
  have him_pos : 0 < ((1 + ε₁) * (z + ε₂)).im := by
    have h12 : ‖ε₁ * z‖ < 1 / 2 := by rw [norm_mul]; nlinarith [norm_nonneg ε₁, norm_nonneg z]
    have h13 : ‖ε₁ * ε₂‖ < 1 / 2 := by rw [norm_mul]; nlinarith [norm_nonneg ε₁, norm_nonneg ε₂]
    have hrem : ‖ε₂ + ε₁ * z + ε₁ * ε₂‖ < 2 := by
      linarith [norm_add_le (ε₂ + ε₁ * z) (ε₁ * ε₂), norm_add_le ε₂ (ε₁ * z)]
    rw [show (1 + ε₁) * (z + ε₂) = z + (ε₂ + ε₁ * z + ε₁ * ε₂) by ring, add_im]
    linarith [neg_le_of_abs_le ((abs_im_le_norm _).trans hrem.le)]
  rw [hflux, im_ofReal_mul] at hanti; linarith [mul_pos hw6_pos him_pos]

/-- Non-vacuous joint instantiation of `assemble_algorithm_exact` on `canonicalSolarBackground` at
$(\omega, \ell) = (100, 2)$ on $(r_a, r_b, r_{\max}) = (1/2, 1, 6)$ with
$\mathcal{Z}_{\mathrm{abc}} = \mathcal{Z}_{\mathrm{HFG2},2}(6)$. -/
theorem canonicalSolarBackground_assemble_algorithm_instantiated :
    let cSB := canonicalSolarBackground; let zAbc := cSB.zHFG2 100 2 6
    let u₁ := cSB.origFundSol1 100 2; let u₂ := cSB.origFundSol2 100 2
    let Lbc : (ℝ → ℂ) → ℂ := fun f ↦ cSB.liouvilleFactor 100 2 6 * ((6 : ℂ) * deriv f 6) -
      (6 : ℂ) * cSB.origABCCoeff 100 2 zAbc 6 * f 6
    let ϕPlus : ℝ → ℂ := fun r ↦ Lbc u₂ * u₁ r - Lbc u₁ * u₂ r
    let ϕ : ℝ → ℂ := fun r ↦ u₁ r + ((1 - Lbc u₁) / Lbc u₂) * u₂ r
    let w₁ : ℝ → ℂ := indicator (Ioc 0 1) (fun r ↦ ϕ r / ϕ 1)
    let v₁ : ℝ → ℂ := indicator (Ioo 0 1) (fun r ↦ (r : ℂ) * deriv (fun t ↦ ϕ t / ϕ 1) r)
    let w₂ : ℝ → ℂ := indicator (Ioo (1 / 2) 7) (fun r ↦ ϕPlus r / ϕPlus 1)
    let v₂ : ℝ → ℂ := indicator (Ioo (1 / 2) 7)
      (fun r ↦ (r : ℂ) * deriv (fun t ↦ ϕPlus t / ϕPlus 1) r)
    let ϕ₁ : ℝ → ℂ := fun r ↦ cSB.liouvilleFactor 100 2 1 * w₁ r
    let ϕ₂ : ℝ → ℂ := fun r ↦ cSB.liouvilleFactor 100 2 (1 / 2) * w₂ r
    (∀ s > 0, wronskian ϕ ϕPlus s ≠ 0) ∧ ϕ 1 ≠ 0 ∧ ϕPlus 1 ≠ 0 ∧ Lbc ϕPlus = 0 ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, cSB.FirstOrderHomogeneous 100 2 w₁ v₁ r) ∧ w₁ 1 = 1 ∧
    cSB.AlgorithmStep1b 100 2 zAbc (Ioo (1 / 2) 7) 1 6 w₂ v₂ ∧
    (∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      cSB.greenPP 100 2 ϕ₁ ϕ₂ r s = cSB.greenPP 100 2 ϕ ϕPlus r s ∧
      cSB.greenBP 100 2 ϕ₁ ϕ₂ r s = cSB.greenBP 100 2 ϕ ϕPlus r s ∧
      cSB.greenBP 100 2 ϕ₁ ϕ₂ s r = cSB.greenPB 100 2 ϕ ϕPlus r s ∧
      cSB.greenBBreg 100 2 ϕ₁ ϕ₂ r s = cSB.greenBBreg 100 2 ϕ ϕPlus r s) ∧
    (∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ φ : 𝓓(Ioi0, ℂ), tsupport φ ⊆ Ioo (1 / 2 : ℝ) 1 →
      (cSB.greenBBDist 100 2 ϕ₁ ϕ₂ r).complexPairing φ =
        (cSB.greenBBDist 100 2 ϕ ϕPlus r).complexPairing φ) := by
  intro B z u₁ u₂ Lbc ϕP ϕ w₁ v₁ w₂ v₂ ϕ₁ ϕ₂
  have h100 : (0 : ℝ) < 100 := by norm_num
  have hΓ : ∀ r > 0, 0 < B.Gamma 100 r := fun _ _ ↦ by change (0 : ℝ) < 1; norm_num
  have hF0 : ∀ r > 0, B.F0 100 r ≠ 0 := fun r hr ↦ B.F0_ne_zero_of_pos h100 hr (hΓ r hr)
  have hF2 : ∀ r > 0, B.Fell 100 2 r ≠ 0 :=
    fun r hr ↦ B.Fell_ne_zero_of_pos (ℓ := 2) h100 hr (hΓ r hr)
  have hLu₂ : Lbc u₂ ≠ 0 := cSB_abc_u2_ne
  have hu₁_c2 := B.contDiffOn_origFundSol1 100 2 h100 hΓ
  have hu₂_c2 := B.contDiffOn_origFundSol2 100 2 h100 hΓ
  have hI_ne : ∀ r > 0, B.liouvilleFactor 100 2 r ≠ 0 :=
    fun r hr ↦ B.liouvilleFactor_ne_zero 100 2 hr (hF0 r hr) (hF2 r hr)
  have hϕP_c2 : ContDiffOn ℝ 2 ϕP (Ioi 0) :=
    (contDiffOn_const.mul hu₁_c2).sub (contDiffOn_const.mul hu₂_c2)
  have hϕ_c2 : ContDiffOn ℝ 2 ϕ (Ioi 0) := hu₁_c2.add (contDiffOn_const.mul hu₂_c2)
  have hu₁_d := fun s (hs : s > 0) ↦ (d2_of_c2 isOpen_Ioi hu₁_c2 s hs).1
  have hu₂_d := fun s (hs : s > 0) ↦ (d2_of_c2 isOpen_Ioi hu₂_c2 s hs).1
  have hϕP_eq : ϕP = fun t ↦ Lbc u₂ * u₁ t + (-Lbc u₁) * u₂ t := by ext t; dsimp [ϕP]; ring
  have hd_ϕP : ∀ s > 0, deriv ϕP s = Lbc u₂ * deriv u₁ s - Lbc u₁ * deriv u₂ s := fun s hs ↦ by
    rw [hϕP_eq, deriv_fun_add ((hu₁_d s hs).const_mul _) ((hu₂_d s hs).const_mul _),
      deriv_const_mul_field, deriv_const_mul_field]; ring
  have hL_lin : ∀ (c₁ c₂ : ℂ) {r : ℝ}, 0 < r →
      B.Lorigin 100 2 (fun t ↦ c₁ * u₁ t + c₂ * u₂ t) r = 0 := fun c₁ c₂ {r} hr ↦ by
    rw [B.lorigin_add 100 2 hr (contDiffOn_const.mul hu₁_c2) (contDiffOn_const.mul hu₂_c2),
      B.Lorigin_const_mul, B.Lorigin_const_mul, B.Lorigin_origFundSol1_eq_zero 100 2 hr h100 hΓ,
      B.Lorigin_origFundSol2_eq_zero 100 2 hr h100 hΓ]; ring
  have hLϕP : ∀ r > 0, B.Lorigin 100 2 ϕP r = 0 := fun r hr ↦ hϕP_eq ▸ hL_lin _ _ hr
  have hLϕ : ∀ r > 0, B.Lorigin 100 2 ϕ r = 0 := fun r hr ↦
    (show ϕ = fun t ↦ 1 * u₁ t + ((1 - Lbc u₁) / Lbc u₂) * u₂ t by ext t; dsimp [ϕ]; ring) ▸
      hL_lin _ _ hr
  have hu₁_1 : u₁ 1 = B.liouvilleFactor 100 2 1 := by
    dsimp only [u₁]; rw [B.origFundSol1_def, B.conjFundSol1_one, mul_one]
  have hu₂_1 : u₂ 1 = 0 := by dsimp only [u₂]; rw [B.origFundSol2_def, B.conjFundSol2_one, mul_zero]
  have hϕ_1 : ϕ 1 ≠ 0 := by
    dsimp only [ϕ]; rw [hu₁_1, hu₂_1, mul_zero, add_zero]; exact hI_ne 1 zero_lt_one
  have hϕP_1 : ϕP 1 ≠ 0 := by
    dsimp only [ϕP]; rw [hu₁_1, hu₂_1, mul_zero, sub_zero]
    exact mul_ne_zero hLu₂ (hI_ne 1 zero_lt_one)
  have hbc_ϕP : Lbc ϕP = 0 := by dsimp only [Lbc]; rw [hd_ϕP 6 (by norm_num)]; dsimp [ϕP]; ring
  have hW_ne : ∀ s > 0, wronskian ϕ ϕP s ≠ 0 := fun s hs ↦ by
    have hdϕ : deriv ϕ s = deriv u₁ s + ((1 - Lbc u₁) / Lbc u₂) * deriv u₂ s := by
      dsimp only [ϕ]
      rw [deriv_fun_add (hu₁_d s hs) ((hu₂_d s hs).const_mul _), deriv_const_mul_field]
    rw [show wronskian ϕ ϕP s = -wronskian u₁ u₂ s by
      rw [wronskian_def, wronskian_def, hdϕ, hd_ϕP s hs]; dsimp only [ϕ, ϕP]
      field_simp [hLu₂]; ring, neg_ne_zero]
    exact B.wronskian_origFundSol_ne_zero 100 2 hs h100 hΓ
  have hFo_div : ∀ {S : Set ℝ} {g w v : ℝ → ℂ}, IsOpen S → S ⊆ Ioi 0 →
      (∀ r > 0, B.Lorigin 100 2 g r = 0) → EqOn w (fun r ↦ g r / g 1) S →
      EqOn v (fun r ↦ (r : ℂ) * deriv (fun t ↦ g t / g 1) r) S →
      ∀ r ∈ S, B.FirstOrderHomogeneous 100 2 w v r :=
    fun {S g w v} hS hSp hLg hwg hvg r hr ↦ by
    have hw_ev := eventuallyEq_of_mem (hS.mem_nhds hr) hwg
    have hv_ev := eventuallyEq_of_mem (hS.mem_nhds hr) hvg
    have hFo := (B.firstOrderHomogeneous_mul_deriv_iff_Lorigin 100 2 (fun t ↦ g t / g 1)
      (hSp hr) (Or.inr (hF2 r (hSp hr)))).mpr (by
        rw [show (fun t ↦ g t / g 1) = fun t ↦ (g 1)⁻¹ * g t by ext; rw [div_eq_inv_mul],
          B.Lorigin_const_mul, hLg r (hSp hr), mul_zero])
    rw [B.firstOrderHomogeneous_iff] at hFo ⊢
    rwa [hw_ev.eq_of_nhds, hw_ev.deriv_eq, hv_ev.eq_of_nhds, hv_ev.deriv_eq]
  have hw₁_Ioc : EqOn w₁ (fun r ↦ ϕ r / ϕ 1) (Ioc 0 1) := fun _ hr ↦ indicator_of_mem hr _
  have hw₁_1 : w₁ 1 = 1 := by rw [hw₁_Ioc ⟨zero_lt_one, le_rfl⟩]; exact div_self hϕ_1
  have hode₁ := hFo_div (g := ϕ) (w := w₁) (v := v₁) isOpen_Ioo Ioo_subset_Ioi_self hLϕ
    (fun _ hr ↦ hw₁_Ioc ⟨hr.1, hr.2.le⟩) (fun _ hr ↦ indicator_of_mem hr _)
  set U : Set ℝ := Ioo (1 / 2) 7
  have hUp : U ⊆ Ioi 0 := fun _ hr ↦ lt_trans (by norm_num) hr.1
  have hw₂_U : EqOn w₂ (fun r ↦ ϕP r / ϕP 1) U := fun _ hr ↦ indicator_of_mem hr _
  have hv₂_U : EqOn v₂ (fun r ↦ (r : ℂ) * deriv (fun t ↦ ϕP t / ϕP 1) r) U :=
    fun _ hr ↦ indicator_of_mem hr _
  have h1b : B.AlgorithmStep1b 100 2 z U 1 6 w₂ v₂ := by
    have hw_g : ContDiffOn ℝ 2 (fun t ↦ ϕP t / ϕP 1) U := (hϕP_c2.mono hUp).div_const _
    have hv_g : ContDiffOn ℝ 1 (fun r : ℝ ↦ (r : ℂ) * deriv (fun t ↦ ϕP t / ϕP 1) r) U :=
      ofRealCLM.contDiff.contDiffOn.mul (hw_g.deriv_of_isOpen isOpen_Ioo (by norm_num))
    refine ⟨(hw_g.differentiableOn (by norm_num)).congr hw₂_U,
      (hv_g.differentiableOn one_ne_zero).congr hv₂_U, hFo_div isOpen_Ioo hUp hLϕP hw₂_U hv₂_U,
      by rw [hw₂_U ⟨by norm_num, by norm_num⟩]; exact div_self hϕP_1, ?_⟩
    rw [hw₂_U ⟨by norm_num, by norm_num⟩, hv₂_U ⟨by norm_num, by norm_num⟩]; dsimp only
    rw [show (fun t ↦ ϕP t / ϕP 1) = fun t ↦ (ϕP 1)⁻¹ * ϕP t by
      ext; rw [div_eq_inv_mul], deriv_const_mul_field]
    have hbc0 : Lbc ϕP = 0 := hbc_ϕP; dsimp only [Lbc] at hbc0
    push_cast; linear_combination (ϕP 1)⁻¹ * hbc0
  have hexact := B.assemble_algorithm_exact 100 2 z isOpen_Ioo (convex_Ioo _ _).isPreconnected
    hUp (r_a := 1 / 2) (r_b := 1) (r_max := 6) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 (by norm_num)⟩) (hI_ne (1 / 2) (by norm_num))
    (hI_ne 1 zero_lt_one) (hI_ne 6 (by norm_num)) hϕ_c2 hϕP_c2 (fun r hr ↦ hLϕ r (hUp hr))
    (fun r hr ↦ hLϕP r (hUp hr))
    (fun r hr ↦ by rw [B.qTilde1_of_pos 100 (by norm_num)]
                   exact neg_ne_zero.mpr (div_ne_zero (hF0 r (hUp hr)) (hF2 r (hUp hr))))
    hF0 hW_ne (Or.inr fun r hr ↦ hF2 r (hUp hr)) hϕ_1 hϕP_1 hbc_ϕP
    ⟨(ϕ 1)⁻¹, fun r hr ↦ by rw [hw₁_Ioc hr]; dsimp only; rw [div_eq_inv_mul]⟩ hw₁_1
    (fun t ht ↦ indicator_of_notMem (fun (h : t ∈ Ioc 0 1) ↦ not_le_of_gt ht h.2) _)
    h1b (fun t ht ↦ indicator_of_notMem (fun (h : t ∈ U) ↦ not_lt_of_ge h.1.le ht.2) _)
  exact ⟨hW_ne, hϕ_1, hϕP_1, hbc_ϕP, hode₁, hw₁_1, h1b, hexact.1, hexact.2⟩

end Papers.arxiv_2401_17080
