module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v3), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.AutonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Proliferative Nonlinear Self-Diffusion Homogeneous System: Invariance, Equilibria, and Table 1

Formalization of the two-population homogeneous proliferative nonlinear self-diffusion system
(`Homo_2pop_Nonlin`) from Conte–Travaglini (`arXiv:2410.17420v3`): dimensional rescaling, positive
invariance via `ODE.IsPositivelyInvariant`, equilibria `E₁`..`E₄`, coexistence denominator erratum,
repaired four-scenario admissibility (`Exsi_E3E4`), and swap counterexamples under standard axioms.
-/

public section

namespace Papers.arxiv_2410_17420

open Filter Real Set
open scoped Topology

/-! ### 1. Dimensional and Dimensionless Systems & Exact Rescaling -/

/-- Dimensionless positive parameters `(A, B, D, G, H, P)` for `Homo_2pop_Nonlin`. -/
structure ProlNonlinParams where
  /-- Dimensionless tumor-active immune interaction rate `A = d̄₁₂ / δ₁₄`. -/
  A : ℝ
  /-- Dimensionless tumor-passive immune proliferation ratio `B = δ₁₃ / δ₁₄`. -/
  B : ℝ
  /-- Dimensionless interleukin-mediated active immune creation `D = γ₂ Y₅ / δ₁₄`. -/
  D : ℝ
  /-- Dimensionless immune self-regulation rate `G = κ₂ / (δ₁₄ n₄)`. -/
  G : ℝ
  /-- Dimensionless immune carrying-capacity parameter `H = G Y₂^*`. -/
  H : ℝ
  /-- Dimensionless passive-immune quasi-steady ratio `P = E / C = δ₃₂ n₄ / (d̄₃₅ n₅)`. -/
  P : ℝ
  (A_pos : 0 < A) (B_pos : 0 < B) (D_pos : 0 < D) (G_pos : 0 < G) (H_pos : 0 < H) (P_pos : 0 < P)

/-- Dimensional positive parameters with `d₁₂ = d₂₁` for the proliferative nonlinear model. -/
structure ProlNonlinDimParams where
  /-- Tumor-active immune destruction rate `d̄₁₂`. -/
  d12 : ℝ
  /-- Active immune inactivation rate `d̄₂₁`. -/
  d21 : ℝ
  /-- Passive immune depletion rate `d̄₃₅` by interleukins. -/
  d35 : ℝ
  /-- Tumor proliferation rate `δ₁₃` from passive immune interactions. -/
  delta13 : ℝ
  /-- Tumor proliferation rate `δ₁₄` from host interactions. -/
  delta14 : ℝ
  /-- Passive immune destruction rate `δ₃₂` by active immune cells. -/
  delta32 : ℝ
  /-- Active immune proliferation rate `γ₂` stimulated by interleukins. -/
  gamma2 : ℝ
  /-- Active immune logistic self-regulation coefficient `κ₂`. -/
  kappa2 : ℝ
  /-- Baseline active immune equilibrium density `n₂^*`. -/
  n2Star : ℝ
  /-- Constant host cell density `n₄`. -/
  n4 : ℝ
  /-- Constant interleukin density `n₅`. -/
  n5 : ℝ
  d12_eq_d21 : d12 = d21
  (d12_pos : 0 < d12) (d21_pos : 0 < d21) (d35_pos : 0 < d35) (delta13_pos : 0 < delta13)
  (delta14_pos : 0 < delta14) (delta32_pos : 0 < delta32) (gamma2_pos : 0 < gamma2)
  (kappa2_pos : 0 < kappa2) (n2Star_pos : 0 < n2Star) (n4_pos : 0 < n4) (n5_pos : 0 < n5)

/-- Nondimensionalization map with `P = δ₃₂ n₄ / (d₃₅ n₅)` and `H = G (n₂* / n₄)`. -/
noncomputable def toProlNonlinParams (p : ProlNonlinDimParams) : ProlNonlinParams :=
  ⟨p.d12 / p.delta14, p.delta13 / p.delta14, p.gamma2 * p.n5 / (p.delta14 * p.n4),
    p.kappa2 / (p.delta14 * p.n4), p.kappa2 * p.n2Star / (p.delta14 * p.n4 ^ 2),
    p.delta32 * p.n4 / (p.d35 * p.n5), div_pos p.d12_pos p.delta14_pos,
    div_pos p.delta13_pos p.delta14_pos, div_pos (mul_pos p.gamma2_pos p.n5_pos)
      (mul_pos p.delta14_pos p.n4_pos), div_pos p.kappa2_pos (mul_pos p.delta14_pos p.n4_pos),
    div_pos (mul_pos p.kappa2_pos p.n2Star_pos) (mul_pos p.delta14_pos (sq_pos_of_pos p.n4_pos)),
    div_pos (mul_pos p.delta32_pos p.n4_pos) (mul_pos p.d35_pos p.n5_pos)⟩
theorem toProlNonlinParams_def (p : ProlNonlinDimParams) : toProlNonlinParams p =
    ⟨p.d12 / p.delta14, p.delta13 / p.delta14, p.gamma2 * p.n5 / (p.delta14 * p.n4),
      p.kappa2 / (p.delta14 * p.n4), p.kappa2 * p.n2Star / (p.delta14 * p.n4 ^ 2),
      p.delta32 * p.n4 / (p.d35 * p.n5), div_pos p.d12_pos p.delta14_pos,
      div_pos p.delta13_pos p.delta14_pos, div_pos (mul_pos p.gamma2_pos p.n5_pos)
        (mul_pos p.delta14_pos p.n4_pos), div_pos p.kappa2_pos (mul_pos p.delta14_pos p.n4_pos),
      div_pos (mul_pos p.kappa2_pos p.n2Star_pos) (mul_pos p.delta14_pos (sq_pos_of_pos p.n4_pos)),
      div_pos (mul_pos p.delta32_pos p.n4_pos) (mul_pos p.d35_pos p.n5_pos)⟩ := by rfl

@[simp] theorem toProlNonlinParams_A (p : ProlNonlinDimParams) :
    (toProlNonlinParams p).A = p.d12 / p.delta14 := by rfl
@[simp] theorem toProlNonlinParams_B (p : ProlNonlinDimParams) :
    (toProlNonlinParams p).B = p.delta13 / p.delta14 := by rfl
@[simp] theorem toProlNonlinParams_D (p : ProlNonlinDimParams) :
    (toProlNonlinParams p).D = p.gamma2 * p.n5 / (p.delta14 * p.n4) := by rfl
@[simp] theorem toProlNonlinParams_G (p : ProlNonlinDimParams) :
    (toProlNonlinParams p).G = p.kappa2 / (p.delta14 * p.n4) := by rfl
@[simp] theorem toProlNonlinParams_H (p : ProlNonlinDimParams) :
    (toProlNonlinParams p).H = p.kappa2 * p.n2Star / (p.delta14 * p.n4 ^ 2) := by rfl
@[simp] theorem toProlNonlinParams_P (p : ProlNonlinDimParams) :
    (toProlNonlinParams p).P = p.delta32 * p.n4 / (p.d35 * p.n5) := by rfl

/-- Dimensional homogeneous vector field for `(n₁, N)`. -/
noncomputable def homoProlNonlinDimField (p : ProlNonlinDimParams) (n : ℝ × ℝ) : ℝ × ℝ :=
  (n.1 * n.2 / (p.d35 * p.n5 + p.delta32 * n.2) * (p.delta13 * p.delta32 * n.2 - p.d12 *
    p.d35 * p.n5) + p.delta14 * n.1 * p.n4, n.2 / (p.d35 * p.n5 + p.delta32 * n.2) * (-p.d12 *
    p.d35 * p.n5 * n.1 + p.delta32 * p.gamma2 * p.n5 * n.2 - p.kappa2 * p.d35 * p.n5) +
    p.kappa2 * p.n2Star)
theorem homoProlNonlinDimField_def (p : ProlNonlinDimParams) : homoProlNonlinDimField p = fun n ↦
    (n.1 * n.2 / (p.d35 * p.n5 + p.delta32 * n.2) * (p.delta13 * p.delta32 * n.2 - p.d12 *
      p.d35 * p.n5) + p.delta14 * n.1 * p.n4, n.2 / (p.d35 * p.n5 + p.delta32 * n.2) * (-p.d12 *
      p.d35 * p.n5 * n.1 + p.delta32 * p.gamma2 * p.n5 * n.2 - p.kappa2 * p.d35 * p.n5) +
      p.kappa2 * p.n2Star) := by rfl
@[simp] theorem homoProlNonlinDimField_apply (p : ProlNonlinDimParams) (n : ℝ × ℝ) :
    homoProlNonlinDimField p n = (n.1 * n.2 / (p.d35 * p.n5 + p.delta32 * n.2) * (p.delta13 *
      p.delta32 * n.2 - p.d12 * p.d35 * p.n5) + p.delta14 * n.1 * p.n4, n.2 / (p.d35 * p.n5 +
      p.delta32 * n.2) * (-p.d12 * p.d35 * p.n5 * n.1 + p.delta32 * p.gamma2 * p.n5 * n.2 -
      p.kappa2 * p.d35 * p.n5) + p.kappa2 * p.n2Star) := by rfl

/-- Dimensionless homogeneous vector field (`Homo_2pop_Nonlin`) for `(Y₁, Y_N)`. -/
noncomputable def homoProlNonlinField (p : ProlNonlinParams) (Y : ℝ × ℝ) : ℝ × ℝ :=
  (Y.1 * Y.2 / (1 + p.P * Y.2) * (p.B * p.P * Y.2 - p.A) + Y.1,
    Y.2 / (1 + p.P * Y.2) * (-p.A * Y.1 + p.D * p.P * Y.2 - p.G) + p.H)
theorem homoProlNonlinField_def (p : ProlNonlinParams) : homoProlNonlinField p = fun Y ↦
    (Y.1 * Y.2 / (1 + p.P * Y.2) * (p.B * p.P * Y.2 - p.A) + Y.1,
      Y.2 / (1 + p.P * Y.2) * (-p.A * Y.1 + p.D * p.P * Y.2 - p.G) + p.H) := by rfl
@[simp] theorem homoProlNonlinField_apply (p : ProlNonlinParams) (Y : ℝ × ℝ) :
    homoProlNonlinField p Y = (Y.1 * Y.2 / (1 + p.P * Y.2) * (p.B * p.P * Y.2 - p.A) + Y.1,
      Y.2 / (1 + p.P * Y.2) * (-p.A * Y.1 + p.D * p.P * Y.2 - p.G) + p.H) := by rfl

private lemma homoProlNonlinDimField_scale (p : ProlNonlinDimParams) (Y : ℝ × ℝ) :
    homoProlNonlinDimField p (p.n4 * Y.1, p.n4 * Y.2) =
      (p.delta14 * p.n4 ^ 2) • homoProlNonlinField (toProlNonlinParams p) Y := by
  have h0 := p.d35_pos.ne'; have h1 := p.n5_pos.ne'
  simp only [homoProlNonlinDimField_apply, homoProlNonlinField_apply, toProlNonlinParams_P,
    toProlNonlinParams_B, toProlNonlinParams_A, toProlNonlinParams_D, toProlNonlinParams_G,
    toProlNonlinParams_H, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  rw [show p.d35 * p.n5 + p.delta32 * (p.n4 * Y.2) =
      (p.d35 * p.n5) * (1 + p.delta32 * p.n4 / (p.d35 * p.n5) * Y.2) by field_simp [h0, h1]]
  constructor <;> field_simp [h0, h1, p.delta14_pos.ne', p.n4_pos.ne']

private lemma isGlobalForwardODESol_rescale {f g : ℝ × ℝ → ℝ × ℝ} {x y : ℝ → ℝ × ℝ} {c α : ℝ}
    (hx : ODE.IsGlobalForwardODESol f univ (x 0) x) (hα : 0 ≤ α) (hy : ∀ u, y u = c • x (α * u))
    (hf : ∀ t ≥ 0, (c * α) • f (x (α * t)) = g (y t)) :
    ODE.IsGlobalForwardODESol g univ (y 0) y :=
  ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦
    ((((hx.hasDerivWithinAt (mul_nonneg hα ht)).scomp t
      (((hasDerivAt_id' t).const_mul α).hasDerivWithinAt.congr_deriv (by ring))
      fun _ hu ↦ mul_nonneg hα hu).const_smul c).congr (fun u _ ↦ hy u) (hy t)).congr_deriv
      (by rw [smul_comm c α, ← smul_assoc, smul_eq_mul, mul_comm α c, hf t ht])⟩

/-- Exact nondimensionalization equivalence between `homoProlNonlinDimField` and
`homoProlNonlinField`. -/
theorem isGlobalForwardODESol_homoProlNonlinDimField_iff (p : ProlNonlinDimParams)
    (n : ℝ → ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (homoProlNonlinDimField p) univ (n 0) n ↔
      let Y : ℝ → ℝ × ℝ := fun τ ↦
        ((n (τ / (p.delta14 * p.n4))).1 / p.n4, (n (τ / (p.delta14 * p.n4))).2 / p.n4)
      ODE.IsGlobalForwardODESol (homoProlNonlinField (toProlNonlinParams p)) univ (Y 0) Y := by
  dsimp only; set α := p.delta14 * p.n4; have hα : 0 < α := mul_pos p.delta14_pos p.n4_pos
  have hn4 := p.n4_pos.ne'
  set Y : ℝ → ℝ × ℝ := fun τ ↦ ((n (τ / α)).1 / p.n4, (n (τ / α)).2 / p.n4)
  have hY : ∀ τ, (p.n4 * (Y τ).1, p.n4 * (Y τ).2) = n (α⁻¹ * τ) := fun τ ↦ by
    rw [show α⁻¹ * τ = τ / α by ring]; ext <;> simp [Y, mul_div_cancel₀ _ hn4]
  refine ⟨fun hn ↦ isGlobalForwardODESol_rescale (c := p.n4⁻¹) (α := α⁻¹) hn
      (inv_nonneg.mpr hα.le) (fun u ↦ by ext <;> simp [Y, smul_eq_mul, div_eq_inv_mul])
      fun τ _ ↦ by rw [← hY τ, homoProlNonlinDimField_scale, smul_smul, show p.n4⁻¹ * α⁻¹ *
        (p.delta14 * p.n4 ^ 2) = 1 by dsimp [α]; field_simp [p.delta14_pos.ne', hn4], one_smul],
    fun hY0 ↦ isGlobalForwardODESol_rescale (c := p.n4) (α := α) hY0 hα.le
      (fun t ↦ by rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, hY, inv_mul_cancel_left₀ hα.ne'])
      fun t _ ↦ by rw [show n t = (p.n4 * (Y (α * t)).1, p.n4 * (Y (α * t)).2) by
        rw [hY, inv_mul_cancel_left₀ hα.ne'], homoProlNonlinDimField_scale,
        show p.n4 * α = p.delta14 * p.n4 ^ 2 by dsimp [α]; ring]⟩

/-! ### 2. Positive Invariance of the Nonnegative Quadrant and Disease-Free Boundary -/

private lemma snd_nonneg_of_isGlobalForwardODESol {p : ProlNonlinParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (homoProlNonlinField p) univ (x 0) x)
    (hx0 : 0 ≤ (x 0).2) : ∀ t ≥ 0, 0 ≤ (x t).2 := by
  intro t ht; by_contra hlt; push Not at hlt
  have hc : ContinuousOn (fun s ↦ (x s).2) (Icc 0 t) :=
    continuous_snd.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
  let tstar := sSup {s ∈ Icc 0 t | 0 ≤ (x s).2}
  have hm : tstar ∈ {s ∈ Icc 0 t | 0 ≤ (x s).2} := (hc.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Ici).csSup_mem ⟨0, ⟨le_rfl, ht⟩, hx0⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hlt_t : tstar < t := lt_of_le_of_ne hm.1.2 fun h ↦ by linarith [h ▸ hm.2]
  have hneg : ∀ s ∈ Ioo tstar t, (x s).2 < 0 := fun s hs ↦ by_contra fun hge ↦ not_le_of_gt hs.1
    (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨hm.1.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hge⟩)
  have hz : (x tstar).2 = 0 := le_antisymm (le_of_tendsto ((hc tstar hm.1).mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hlt_t) fun _ hs ↦ ⟨hm.1.1.trans
      hs.1.le, hs.2.le⟩))) (mem_of_superset (Ioo_mem_nhdsGT hlt_t) fun s hs ↦ (hneg s hs).le))
    hm.2
  have hd2 : HasDerivWithinAt (fun s ↦ (x s).2) p.H (Ici tstar) tstar := by
    convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt tstar
      (hx.hasDerivWithinAt_Ici hm.1.1) using 1 <;> [rfl; simp [homoProlNonlinField_apply, hz]]
  obtain ⟨s, hs1, hs2⟩ := (((hasDerivWithinAt_iff_tendsto_slope.mp hd2).mono_left
    (nhdsWithin_mono tstar (show Ioi tstar ⊆ Ici tstar \ {tstar} from fun _ hr ↦
      ⟨hr.le, hr.ne'⟩))).eventually (Ioi_mem_nhds p.H_pos) |>.and (Ioo_mem_nhdsGT hlt_t)).exists
  rw [slope_def_field, hz, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs2.1)] at hs1
  linarith [hneg s hs2]

private lemma fst_eq_exp_integral_of_denom_ne {p : ProlNonlinParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (homoProlNonlinField p) univ (x 0) x)
    (hden : ∀ t ≥ 0, 1 + p.P * (x t).2 ≠ 0) :
    let g : ℝ → ℝ := fun t ↦ (x t).2 / (1 + p.P * (x t).2) * (p.B * p.P * (x t).2 - p.A) + 1
    ∀ t ≥ 0, (x t).1 = Real.exp (∫ u in (0 : ℝ)..t, g u) * (x 0).1 := by
  intro g t ht; have hc := continuous_snd.comp_continuousOn hx.continuousOn
  have hg : ContinuousOn g (Ici 0) := ((hc.div (continuousOn_const.add
    (continuousOn_const.mul hc)) hden).mul ((continuousOn_const.mul hc).sub
    continuousOn_const)).add continuousOn_const
  simpa [smul_eq_mul, Function.comp_apply] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
      (convex_Ici (0 : ℝ)).ordConnected hg (fun u hu ↦
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
          (hx.hasDerivWithinAt hu)).congr_deriv (by
            simp only [ContinuousLinearMap.coe_fst', homoProlNonlinField_apply, g, smul_eq_mul]
            dsimp; ring)) (le_rfl : (0 : ℝ) ∈ Ici 0) ht

/-- Whenever `1 + P * Y_N` does not vanish along a trajectory starting on `Y₁ = 0`, it stays
on `Y₁ = 0` for all `t ≥ 0`. -/
theorem fst_eq_zero_of_isGlobalForwardODESol_of_denom_ne {p : ProlNonlinParams} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (homoProlNonlinField p) univ (x 0) x)
    (hx0 : (x 0).1 = 0) (hden : ∀ t ≥ 0, 1 + p.P * (x t).2 ≠ 0) : ∀ t ≥ 0, (x t).1 = 0 :=
  fun t ht ↦ by rw [fst_eq_exp_integral_of_denom_ne hx hden t ht, hx0, mul_zero]

/-- The nonnegative quadrant `{Y : ℝ × ℝ | 0 ≤ Y.1 ∧ 0 ≤ Y.2}` is positively invariant. -/
theorem isPositivelyInvariant_nonnegQuadrant (p : ProlNonlinParams) :
    ODE.IsPositivelyInvariant (homoProlNonlinField p) {Y : ℝ × ℝ | 0 ≤ Y.1 ∧ 0 ≤ Y.2} := by
  intro x hx hx0 t ht; have h2 := snd_nonneg_of_isGlobalForwardODESol hx hx0.2
  refine ⟨?_, h2 t ht⟩
  rw [fst_eq_exp_integral_of_denom_ne hx (fun s hs ↦ by nlinarith [p.P_pos, h2 s hs]) t ht]
  exact mul_nonneg (Real.exp_pos _).le hx0.1

/-- The disease-free boundary `{Y : ℝ × ℝ | Y.1 = 0 ∧ 0 ≤ Y.2}` is positively invariant. -/
theorem isPositivelyInvariant_diseaseFreeAxis (p : ProlNonlinParams) :
    ODE.IsPositivelyInvariant (homoProlNonlinField p) {Y : ℝ × ℝ | Y.1 = 0 ∧ 0 ≤ Y.2} := by
  intro x hx hx0 t ht; have h2 := snd_nonneg_of_isGlobalForwardODESol hx hx0.2
  exact ⟨fst_eq_zero_of_isGlobalForwardODESol_of_denom_ne hx hx0.1
    (fun s hs ↦ by nlinarith [p.P_pos, h2 s hs]) t ht, h2 t ht⟩

/-! ### 3. Thresholds, Equilibria, Classification, and Denominator Erratum -/

/-- Disease-free admissibility threshold `D̃ := (G - H * P)^2 / (4 * H * P)`. -/
noncomputable def nonlinDTilde (p : ProlNonlinParams) : ℝ :=
  (p.G - p.H * p.P) ^ 2 / (4 * p.H * p.P)
theorem nonlinDTilde_def (p : ProlNonlinParams) :
    nonlinDTilde p = (p.G - p.H * p.P) ^ 2 / (4 * p.H * p.P) := by rfl

/-- Coexistence discriminant threshold `B̃ := (A - P)^2 / (4 * P)`. -/
noncomputable def nonlinBTilde (p : ProlNonlinParams) : ℝ := (p.A - p.P) ^ 2 / (4 * p.P)
theorem nonlinBTilde_def (p : ProlNonlinParams) :
    nonlinBTilde p = (p.A - p.P) ^ 2 / (4 * p.P) := by rfl

/-- Critical `B` threshold `B^* := (A * H - G) * (G - H * P) / (H^2 * P)`. -/
noncomputable def nonlinBStar (p : ProlNonlinParams) : ℝ :=
  (p.A * p.H - p.G) * (p.G - p.H * p.P) / (p.H ^ 2 * p.P)
theorem nonlinBStar_def (p : ProlNonlinParams) :
    nonlinBStar p = (p.A * p.H - p.G) * (p.G - p.H * p.P) / (p.H ^ 2 * p.P) := by rfl

/-- Upper `D` threshold `D^*_+`. -/
noncomputable def nonlinDStarPlus (p : ProlNonlinParams) : ℝ := (p.G - p.A * p.H) / (2 * p.P) *
  (p.A - p.P + Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) + p.B * p.H
theorem nonlinDStarPlus_def (p : ProlNonlinParams) : nonlinDStarPlus p = (p.G - p.A * p.H) /
  (2 * p.P) * (p.A - p.P + Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) + p.B * p.H := by rfl

/-- Lower `D` threshold `D^*_-`. -/
noncomputable def nonlinDStarMinus (p : ProlNonlinParams) : ℝ := (p.G - p.A * p.H) / (2 * p.P) *
  (p.A - p.P - Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) + p.B * p.H
theorem nonlinDStarMinus_def (p : ProlNonlinParams) : nonlinDStarMinus p = (p.G - p.A * p.H) /
  (2 * p.P) * (p.A - p.P - Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) + p.B * p.H := by rfl

/-- Upper coexistence immune density `Y_N^+`. -/
noncomputable def prolNonlinYNPlus (p : ProlNonlinParams) : ℝ :=
  (p.A - p.P + Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) / (2 * p.B * p.P)
theorem prolNonlinYNPlus_def (p : ProlNonlinParams) : prolNonlinYNPlus p =
  (p.A - p.P + Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) / (2 * p.B * p.P) := by rfl

/-- Lower coexistence immune density `Y_N^-`. -/
noncomputable def prolNonlinYNMinus (p : ProlNonlinParams) : ℝ :=
  (p.A - p.P - Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) / (2 * p.B * p.P)
theorem prolNonlinYNMinus_def (p : ProlNonlinParams) : prolNonlinYNMinus p =
  (p.A - p.P - Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)) / (2 * p.B * p.P) := by rfl

/-- First disease-free equilibrium `E₁`. -/
noncomputable def prolNonlinE1 (p : ProlNonlinParams) : ℝ × ℝ := (0, (p.G - p.H * p.P +
  Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)) / (2 * p.D * p.P))
theorem prolNonlinE1_def (p : ProlNonlinParams) : prolNonlinE1 p = (0, (p.G - p.H * p.P +
  Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)) / (2 * p.D * p.P)) := by rfl
@[simp] theorem prolNonlinE1_fst (p : ProlNonlinParams) : (prolNonlinE1 p).1 = 0 := by rfl
@[simp] theorem prolNonlinE1_snd (p : ProlNonlinParams) : (prolNonlinE1 p).2 = (p.G - p.H * p.P +
  Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)) / (2 * p.D * p.P) := by rfl

/-- Second disease-free equilibrium `E₂`. -/
noncomputable def prolNonlinE2 (p : ProlNonlinParams) : ℝ × ℝ := (0, (p.G - p.H * p.P -
  Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)) / (2 * p.D * p.P))
theorem prolNonlinE2_def (p : ProlNonlinParams) : prolNonlinE2 p = (0, (p.G - p.H * p.P -
  Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)) / (2 * p.D * p.P)) := by rfl
@[simp] theorem prolNonlinE2_fst (p : ProlNonlinParams) : (prolNonlinE2 p).1 = 0 := by rfl
@[simp] theorem prolNonlinE2_snd (p : ProlNonlinParams) : (prolNonlinE2 p).2 = (p.G - p.H * p.P -
  Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P)) / (2 * p.D * p.P) := by rfl

/-- Repaired coexistence equilibrium `E₃` with linear denominator `A * Y_N^+`. -/
noncomputable def prolNonlinE3 (p : ProlNonlinParams) : ℝ × ℝ :=
  ((p.D * p.P * prolNonlinYNPlus p ^ 2 + (p.H * p.P - p.G) * prolNonlinYNPlus p + p.H) /
    (p.A * prolNonlinYNPlus p), prolNonlinYNPlus p)
theorem prolNonlinE3_def (p : ProlNonlinParams) : prolNonlinE3 p = ((p.D * p.P *
    prolNonlinYNPlus p ^ 2 + (p.H * p.P - p.G) * prolNonlinYNPlus p + p.H) /
      (p.A * prolNonlinYNPlus p), prolNonlinYNPlus p) := by rfl
@[simp] theorem prolNonlinE3_fst (p : ProlNonlinParams) : (prolNonlinE3 p).1 = (p.D * p.P *
    prolNonlinYNPlus p ^ 2 + (p.H * p.P - p.G) * prolNonlinYNPlus p + p.H) /
      (p.A * prolNonlinYNPlus p) := by rfl
@[simp] theorem prolNonlinE3_snd (p : ProlNonlinParams) :
    (prolNonlinE3 p).2 = prolNonlinYNPlus p := by rfl

/-- Repaired coexistence equilibrium `E₄` with linear denominator `A * Y_N^-`. -/
noncomputable def prolNonlinE4 (p : ProlNonlinParams) : ℝ × ℝ :=
  ((p.D * p.P * prolNonlinYNMinus p ^ 2 + (p.H * p.P - p.G) * prolNonlinYNMinus p + p.H) /
    (p.A * prolNonlinYNMinus p), prolNonlinYNMinus p)
theorem prolNonlinE4_def (p : ProlNonlinParams) : prolNonlinE4 p = ((p.D * p.P *
    prolNonlinYNMinus p ^ 2 + (p.H * p.P - p.G) * prolNonlinYNMinus p + p.H) /
      (p.A * prolNonlinYNMinus p), prolNonlinYNMinus p) := by rfl
@[simp] theorem prolNonlinE4_fst (p : ProlNonlinParams) : (prolNonlinE4 p).1 = (p.D * p.P *
    prolNonlinYNMinus p ^ 2 + (p.H * p.P - p.G) * prolNonlinYNMinus p + p.H) /
      (p.A * prolNonlinYNMinus p) := by rfl
@[simp] theorem prolNonlinE4_snd (p : ProlNonlinParams) :
    (prolNonlinE4 p).2 = prolNonlinYNMinus p := by rfl

private lemma div_mul_add_mul_cancel {a b c d : ℝ} (hd : d ≠ 0) :
    (a / d * b + c) * d = a * b + c * d := by
  rw [add_mul, mul_right_comm (a / d) b d, div_mul_cancel₀ _ hd]

private lemma quad_roots_iff (a b c x : ℝ) (ha : 0 < a) :
    a * x ^ 2 - b * x + c = 0 ↔ 0 ≤ b ^ 2 - 4 * a * c ∧
      (x = (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a) ∨
       x = (b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := by
  rw [show a * x ^ 2 - b * x + c = (4 * a)⁻¹ * ((2 * a * x - b) ^ 2 - (b ^ 2 - 4 * a * c)) by
    field_simp [ha.ne']; ring, mul_eq_zero, inv_eq_zero, or_iff_right (by linarith), sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hnn, hr⟩ ↦ ?_⟩
  · have hnn : 0 ≤ b ^ 2 - 4 * a * c := h ▸ sq_nonneg _
    rw [← Real.sq_sqrt hnn, sq_eq_sq_iff_eq_or_eq_neg] at h
    exact ⟨hnn, by rcases h with h | h <;> [left; right] <;>
      exact eq_div_of_mul_eq (by linarith) (by linarith)⟩
  · rcases hr with rfl | rfl <;> rw [mul_div_cancel₀ _ (by linarith)] <;>
      [rw [add_sub_cancel_left, Real.sq_sqrt hnn];
       rw [show b - Real.sqrt _ - b = -Real.sqrt _ by ring, neg_sq, Real.sq_sqrt hnn]]

/-- Disease-free equilibrium classification for `0 ≤ Y_N`. -/
theorem homoProlNonlinField_diseaseFree_iff (p : ProlNonlinParams) {YN : ℝ} (hYN : 0 ≤ YN) :
    homoProlNonlinField p (0, YN) = 0 ↔
      p.D ≤ nonlinDTilde p ∧ (YN = (prolNonlinE1 p).2 ∨ YN = (prolNonlinE2 p).2) := by
  have hden : 0 < 1 + p.P * YN := by nlinarith [p.P_pos, hYN]
  rw [homoProlNonlinField_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  simp only [zero_mul, zero_div, add_zero, true_and]
  rw [← mul_eq_zero_iff_right hden.ne', div_mul_add_mul_cancel hden.ne',
    show YN * (-p.A * 0 + p.D * p.P * YN - p.G) + p.H * (1 + p.P * YN) =
      (p.D * p.P) * YN ^ 2 - (p.G - p.H * p.P) * YN + p.H by ring,
    quad_roots_iff (p.D * p.P) (p.G - p.H * p.P) p.H YN (mul_pos p.D_pos p.P_pos),
    nonlinDTilde_def, le_div_iff₀ (by nlinarith [p.H_pos, p.P_pos] : 0 < 4 * p.H * p.P),
    prolNonlinE1_snd, prolNonlinE2_snd]
  simp only [show 4 * (p.D * p.P) * p.H = 4 * p.H * p.D * p.P by ring,
    show 2 * (p.D * p.P) = 2 * p.D * p.P by ring]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

/-- Non-negative admissibility of disease-free equilibria `E₁, E₂`. -/
theorem prolNonlinE1_E2_nonneg_iff (p : ProlNonlinParams) :
    ((homoProlNonlinField p (prolNonlinE1 p) = 0 ∧
        0 ≤ (prolNonlinE1 p).1 ∧ 0 ≤ (prolNonlinE1 p).2) ∧
     (homoProlNonlinField p (prolNonlinE2 p) = 0 ∧
        0 ≤ (prolNonlinE2 p).1 ∧ 0 ≤ (prolNonlinE2 p).2)) ↔
      p.D ≤ nonlinDTilde p ∧ p.H * p.P < p.G := by
  have hden2 : 0 < 2 * p.D * p.P := mul_pos (mul_pos two_pos p.D_pos) p.P_pos
  refine ⟨fun ⟨⟨hE1, _, h1nn⟩, ⟨_, _, h2nn⟩⟩ ↦ ?_, fun ⟨hD, hG⟩ ↦ ?_⟩
  · have hD := ((homoProlNonlinField_diseaseFree_iff p h1nn).mp
      (by simpa [prolNonlinE1_fst] using hE1)).1
    rw [prolNonlinE2_snd, div_nonneg_iff] at h2nn
    have hnum := h2nn.elim And.left fun ⟨_, h⟩ ↦ by linarith
    refine ⟨hD, lt_of_le_of_ne (by linarith [Real.sqrt_nonneg ((p.G - p.H * p.P) ^ 2 -
      4 * p.H * p.D * p.P)]) fun hEq ↦ ?_⟩
    rw [nonlinDTilde_def, ← hEq, sub_self, zero_pow two_ne_zero, zero_div] at hD; linarith [p.D_pos]
  · have hlt : Real.sqrt ((p.G - p.H * p.P) ^ 2 - 4 * p.H * p.D * p.P) < p.G - p.H * p.P :=
      (Real.sqrt_lt' (sub_pos.mpr hG)).mpr (by nlinarith [p.H_pos, p.P_pos, p.D_pos])
    have h1nn : 0 ≤ (prolNonlinE1 p).2 := by
      rw [prolNonlinE1_snd]; exact div_nonneg (add_nonneg (sub_nonneg.mpr hG.le)
        (Real.sqrt_nonneg _)) hden2.le
    have h2nn : 0 ≤ (prolNonlinE2 p).2 := by
      rw [prolNonlinE2_snd]; exact div_nonneg (by linarith) hden2.le
    exact ⟨⟨(Prod.ext (prolNonlinE1_fst p) rfl : prolNonlinE1 p = (0, (prolNonlinE1 p).2)) ▸
        (homoProlNonlinField_diseaseFree_iff p h1nn).mpr ⟨hD, .inl rfl⟩, le_rfl, h1nn⟩,
      ⟨(Prod.ext (prolNonlinE2_fst p) rfl : prolNonlinE2 p = (0, (prolNonlinE2 p).2)) ▸
        (homoProlNonlinField_diseaseFree_iff p h2nn).mpr ⟨hD, .inr rfl⟩, le_rfl, h2nn⟩⟩

private lemma prolNonlin_disc_nonneg_iff (p : ProlNonlinParams) :
    0 ≤ (p.A - p.P) ^ 2 - 4 * p.B * p.P ↔ p.B ≤ nonlinBTilde p := by
  rw [nonlinBTilde_def, le_div_iff₀ (mul_pos (by norm_num) p.P_pos)]; constructor <;> intro h <;>
    linarith

private lemma prolNonlin_sqrt_lt (p : ProlNonlinParams) (hpA : p.P < p.A) :
    Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) < p.A - p.P :=
  (Real.sqrt_lt' (sub_pos.mpr hpA)).mpr (by nlinarith [p.B_pos, p.P_pos])

private lemma prolNonlinYN_pos (p : ProlNonlinParams) (hpA : p.P < p.A) :
    0 < prolNonlinYNMinus p ∧ prolNonlinYNMinus p ≤ prolNonlinYNPlus p := by
  have hden : 0 < 2 * p.B * p.P := mul_pos (mul_pos two_pos p.B_pos) p.P_pos
  rw [prolNonlinYNMinus_def, prolNonlinYNPlus_def]
  exact ⟨div_pos (sub_pos.mpr (prolNonlin_sqrt_lt p hpA)) hden, div_le_div_of_nonneg_right
    (by linarith [Real.sqrt_nonneg ((p.A - p.P) ^ 2 - 4 * p.B * p.P)]) hden.le⟩

private lemma prolNonlinYN_roots_iff (p : ProlNonlinParams) (YN : ℝ) :
    p.B * p.P * YN ^ 2 - (p.A - p.P) * YN + 1 = 0 ↔ 0 ≤ (p.A - p.P) ^ 2 - 4 * p.B * p.P ∧
      (YN = prolNonlinYNPlus p ∨ YN = prolNonlinYNMinus p) := by
  rw [quad_roots_iff (p.B * p.P) (p.A - p.P) 1 YN (mul_pos p.B_pos p.P_pos)]
  simp only [mul_one, show 4 * (p.B * p.P) = 4 * p.B * p.P by ring,
    show 2 * (p.B * p.P) = 2 * p.B * p.P by ring]
  rw [← prolNonlinYNPlus_def, ← prolNonlinYNMinus_def]

/-- Coexistence equilibrium classification for `Y₁ ≠ 0` and `0 ≤ Y_N`. -/
theorem homoProlNonlinField_coexistence_iff (p : ProlNonlinParams) {Y1 YN : ℝ}
    (hY1 : Y1 ≠ 0) (hYN : 0 ≤ YN) :
    homoProlNonlinField p (Y1, YN) = 0 ↔ p.B ≤ nonlinBTilde p ∧ p.P < p.A ∧
      ((Y1, YN) = prolNonlinE3 p ∨ (Y1, YN) = prolNonlinE4 p) := by
  have hden : 1 + p.P * YN ≠ 0 := (by nlinarith [p.P_pos, hYN] : 0 < 1 + p.P * YN).ne'
  rw [homoProlNonlinField_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
    ← mul_eq_zero_iff_right hden, div_mul_add_mul_cancel hden,
    show Y1 * YN * (p.B * p.P * YN - p.A) + Y1 * (1 + p.P * YN) =
      Y1 * (p.B * p.P * YN ^ 2 - (p.A - p.P) * YN + 1) by ring,
    mul_eq_zero, or_iff_right hY1, prolNonlinYN_roots_iff, prolNonlin_disc_nonneg_iff]
  conv_lhs => rhs; rw [← mul_eq_zero_iff_right hden, div_mul_add_mul_cancel hden,
    show YN * (-p.A * Y1 + p.D * p.P * YN - p.G) + p.H * (1 + p.P * YN) =
      (p.D * p.P * YN ^ 2 + (p.H * p.P - p.G) * YN + p.H) - p.A * YN * Y1 by ring,
    sub_eq_zero, eq_comm]
  refine ⟨fun ⟨⟨hB, hYN_eq⟩, hY1_eq⟩ ↦ ?_, fun ⟨hB, hpA, hE⟩ ↦ ?_⟩
  · have hpA : p.P < p.A := by_contra fun hle ↦ by
      have hq := (prolNonlinYN_roots_iff p YN).mpr
        ⟨(prolNonlin_disc_nonneg_iff p).mpr hB, hYN_eq⟩
      nlinarith [mul_pos p.B_pos p.P_pos, sq_nonneg YN,
        mul_nonneg (sub_nonneg.mpr (not_lt.mp hle)) hYN]
    have hp := prolNonlinYN_pos p hpA
    have hYN_pos : 0 < YN := by rcases hYN_eq with rfl | rfl <;> linarith [hp.1, hp.2]
    refine ⟨hB, hpA, ?_⟩
    rcases hYN_eq with rfl | rfl <;> [left; right] <;>
      exact Prod.ext ((eq_div_iff (mul_pos p.A_pos hYN_pos).ne').mpr (by linarith)) rfl
  · have hp := prolNonlinYN_pos p hpA
    rcases hE with hE | hE <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hE
    · exact ⟨⟨hB, .inl rfl⟩,
        by simp [mul_div_cancel₀ _ (mul_pos p.A_pos (hp.1.trans_le hp.2)).ne']⟩
    · exact ⟨⟨hB, .inr rfl⟩, by simp [mul_div_cancel₀ _ (mul_pos p.A_pos hp.1).ne']⟩

/-- At `(A=G=3/2, P=1/2, B=D=1/4, H=9/2)`, literal eq. (753) fails while `prolNonlinE3`,
`prolNonlinE4` give `0`. -/
theorem erratum_eq753_counterexample :
    let p : ProlNonlinParams := ⟨3 / 2, 1 / 4, 1 / 4, 3 / 2, 9 / 2, 1 / 2, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let num := fun YN : ℝ ↦ p.D * p.P * YN ^ 2 + (p.H * p.P - p.G) * YN + p.H
    (homoProlNonlinField p (num (prolNonlinYNPlus p) / (p.A * prolNonlinYNPlus p ^ 2),
      prolNonlinYNPlus p)).2 ≠ 0 ∧
    (homoProlNonlinField p (num (prolNonlinYNMinus p) / (p.A * prolNonlinYNMinus p ^ 2),
      prolNonlinYNMinus p)).2 ≠ 0 ∧
    homoProlNonlinField p (prolNonlinE3 p) = 0 ∧ homoProlNonlinField p (prolNonlinE4 p) = 0 := by
  intro p num; have hpA : p.P < p.A := by dsimp [p]; norm_num
  have hpB : p.B ≤ nonlinBTilde p := by rw [nonlinBTilde_def]; dsimp [p]; norm_num
  have hsqrt : Real.sqrt ((3 / 2 - 1 / 2 : ℝ) ^ 2 - 4 * (1 / 4) * (1 / 2)) < 3 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hYNm : 1 < prolNonlinYNMinus p := by
    rw [prolNonlinYNMinus_def]; dsimp [p]; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hstep : ∀ YN : ℝ, 1 < YN → (YN = prolNonlinYNPlus p ∨ YN = prolNonlinYNMinus p) →
      homoProlNonlinField p (num YN / (p.A * YN), YN) = 0 ∧
        (homoProlNonlinField p (num YN / (p.A * YN ^ 2), YN)).2 ≠ 0 := fun YN hYN hm ↦ by
    have hnum : 0 < num YN := by dsimp [num, p]; nlinarith
    have hden : 0 < 1 + p.P * YN := by dsimp [p]; linarith
    refine ⟨(homoProlNonlinField_coexistence_iff p (div_pos hnum
        (mul_pos p.A_pos (by linarith))).ne' (by linarith)).mpr ⟨hpB, hpA, by
          rcases hm with rfl | rfl <;>
            [exact .inl (prolNonlinE3_def p).symm; exact .inr (prolNonlinE4_def p).symm]⟩, ?_⟩
    rw [show (homoProlNonlinField p (num YN / (p.A * YN ^ 2), YN)).2 =
        num YN * (YN - 1) / ((1 + p.P * YN) * YN) by
      simp only [homoProlNonlinField_apply, num]; dsimp [p]
      field_simp [(by linarith : 1 + 1 / 2 * YN ≠ 0), (by linarith : YN ≠ 0)]; ring]
    exact (div_pos (mul_pos hnum (sub_pos.mpr hYN)) (mul_pos hden (by linarith))).ne'
  have h3 := hstep _ (hYNm.trans_le (prolNonlinYN_pos p hpA).2) (.inl rfl)
  have h4 := hstep _ hYNm (.inr rfl)
  exact ⟨h3.2, h4.2, by rw [prolNonlinE3_def]; exact h3.1, by rw [prolNonlinE4_def]; exact h4.1⟩

/-! ### 4. Complete Exact 4-Scenario Table 1 (`Exsi_E3E4`) & Swap Counterexamples -/

private lemma dStar_and_yn_relations (p : ProlNonlinParams) (hpB : p.B ≤ nonlinBTilde p) :
    prolNonlinYNPlus p * prolNonlinYNMinus p = 1 / (p.B * p.P) ∧
    p.B * p.P * prolNonlinYNPlus p ^ 2 = (p.A - p.P) * prolNonlinYNPlus p - 1 ∧
    p.B * p.P * prolNonlinYNMinus p ^ 2 = (p.A - p.P) * prolNonlinYNMinus p - 1 ∧
    nonlinDStarPlus p - nonlinDStarMinus p =
      (p.G - p.A * p.H) / p.P * Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) ∧
    nonlinDStarPlus p * nonlinDStarMinus p = p.B * p.H ^ 2 * (p.B - nonlinBStar p) ∧
    nonlinDStarPlus p + nonlinDStarMinus p = (p.A * p.H - p.G) *
      (2 * p.G - p.H * (p.A + p.P)) / (p.H * p.P) + 2 * (p.B - nonlinBStar p) * p.H := by
  have hdisc := (prolNonlin_disc_nonneg_iff p).mpr hpB
  have hB := p.B_pos.ne'; have hP := p.P_pos.ne'; have hH := p.H_pos.ne'
  set s := Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P)
  have hs : s ^ 2 = (p.A - p.P) ^ 2 - 4 * p.B * p.P := Real.sq_sqrt hdisc
  refine ⟨?_, by linarith [(prolNonlinYN_roots_iff p (prolNonlinYNPlus p)).mpr ⟨hdisc, .inl rfl⟩],
    by linarith [(prolNonlinYN_roots_iff p (prolNonlinYNMinus p)).mpr ⟨hdisc, .inr rfl⟩],
    by rw [nonlinDStarPlus_def, nonlinDStarMinus_def]; dsimp [s]; field_simp [hP]; ring, ?_,
    by rw [nonlinDStarPlus_def, nonlinDStarMinus_def, nonlinBStar_def]; field_simp [hP, hH]; ring⟩
  · rw [prolNonlinYNPlus_def, prolNonlinYNMinus_def, div_mul_div_comm,
      show (p.A - p.P + s) * (p.A - p.P - s) = (p.A - p.P) ^ 2 - s ^ 2 by ring, hs]
    field_simp [hB, hP]; ring
  · rw [nonlinDStarPlus_def, nonlinDStarMinus_def, nonlinBStar_def]
    set c := (p.G - p.A * p.H) / (2 * p.P)
    rw [show (c * (p.A - p.P + s) + p.B * p.H) * (c * (p.A - p.P - s) + p.B * p.H) =
        c ^ 2 * ((p.A - p.P) ^ 2 - s ^ 2) + 2 * c * p.B * p.H * (p.A - p.P) + (p.B * p.H) ^ 2
      by ring, hs]; dsimp [c]; field_simp [hP, hH]; ring

private lemma prolNonlinE_fst_nonneg_aux (p : ProlNonlinParams) {YN YN' Dstar : ℝ}
    (hYN : 0 < YN) (hmul : YN * YN' = 1 / (p.B * p.P))
    (hsq : p.B * p.P * YN ^ 2 = (p.A - p.P) * YN - 1)
    (hD : Dstar = p.B * ((p.G - p.A * p.H) * YN' + p.H)) :
    0 ≤ (p.D * p.P * YN ^ 2 + (p.H * p.P - p.G) * YN + p.H) / (p.A * YN) ↔ Dstar ≤ p.D := by
  have h1 : p.B * p.P * YN * YN' = 1 := by
    rw [mul_assoc, hmul, mul_one_div_cancel (mul_pos p.B_pos p.P_pos).ne']
  have hnum : p.D * p.P * YN ^ 2 + (p.H * p.P - p.G) * YN + p.H =
      p.P * YN ^ 2 * (p.D - Dstar) := by
    rw [hD]; linear_combination p.H * hsq + (p.G - p.A * p.H) * YN * h1
  rw [hnum, mul_div_right_comm, mul_nonneg_iff_of_pos_left
    (div_pos (mul_pos p.P_pos (sq_pos_of_pos hYN)) (mul_pos p.A_pos hYN)), sub_nonneg]

/-- Core admissibility characterization for `E₃` (`P < A`, `B ≤ B̃`): `0 ≤ E₃.1 ↔ D^*_- ≤ D`. -/
theorem prolNonlinE3_fst_nonneg_iff (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) : 0 ≤ (prolNonlinE3 p).1 ↔ nonlinDStarMinus p ≤ p.D := by
  have hp := prolNonlinYN_pos p hpA
  obtain ⟨hmul, hsq, -, -, -, -⟩ := dStar_and_yn_relations p hpB
  exact prolNonlinE_fst_nonneg_aux p (hp.1.trans_le hp.2) hmul hsq
    (by rw [nonlinDStarMinus_def, prolNonlinYNMinus_def]; field_simp [p.B_pos.ne', p.P_pos.ne'])

/-- Core admissibility characterization for `E₄` (`P < A`, `B ≤ B̃`): `0 ≤ E₄.1 ↔ D^*_+ ≤ D`. -/
theorem prolNonlinE4_fst_nonneg_iff (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) : 0 ≤ (prolNonlinE4 p).1 ↔ nonlinDStarPlus p ≤ p.D := by
  obtain ⟨hmul, -, hsq, -, -, -⟩ := dStar_and_yn_relations p hpB
  exact prolNonlinE_fst_nonneg_aux p (prolNonlinYN_pos p hpA).1 (by rw [mul_comm, hmul]) hsq
    (by rw [nonlinDStarPlus_def, prolNonlinYNPlus_def]; field_simp [p.B_pos.ne', p.P_pos.ne'])

private lemma ordered_thresholds_cases {p : ProlNonlinParams} {a b t1 t2 : ℝ}
    (ha : 0 ≤ a ↔ t1 ≤ p.D) (hb : 0 ≤ b ↔ t2 ≤ p.D) (hle : t1 ≤ t2) :
    (p.D < t1 → a < 0 ∧ b < 0) ∧ (t1 ≤ p.D ∧ p.D < t2 → 0 ≤ a ∧ b < 0) ∧
      (t2 ≤ p.D → 0 ≤ a ∧ 0 ≤ b) :=
  ⟨fun hD ↦ ⟨not_le.mp (mt ha.mp (not_le_of_gt hD)),
      not_le.mp (mt hb.mp (not_le_of_gt (hD.trans_le hle)))⟩,
   fun ⟨h1, h2⟩ ↦ ⟨ha.mpr h1, not_le.mp (mt hb.mp (not_le_of_gt h2))⟩,
   fun hD ↦ ⟨ha.mpr (hle.trans hD), hb.mpr hD⟩⟩

private lemma pos_both_of_mul_pos_sum_pos {a b : ℝ} (hp : 0 < a * b) (hs : 0 < a + b) :
    0 < a ∧ 0 < b :=
  ⟨by by_contra h; push Not at h; nlinarith, by by_contra h; push Not at h; nlinarith⟩

private lemma dStar_le_and_signs_of_le_bStar (p : ProlNonlinParams) (hpB : p.B ≤ nonlinBTilde p)
    (hGAH : p.G - p.A * p.H ≤ 0) (hB : p.B ≤ nonlinBStar p) :
    nonlinDStarPlus p ≤ 0 ∧ 0 ≤ nonlinDStarMinus p := by
  obtain ⟨-, -, -, hsub, hmul, -⟩ := dStar_and_yn_relations p hpB
  have hle : nonlinDStarPlus p ≤ nonlinDStarMinus p := by
    linarith [hsub, mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hGAH p.P_pos.le)
      (Real.sqrt_nonneg ((p.A - p.P) ^ 2 - 4 * p.B * p.P))]
  have hprod : nonlinDStarPlus p * nonlinDStarMinus p ≤ 0 := hmul ▸ mul_nonpos_of_nonneg_of_nonpos
    (mul_pos p.B_pos (sq_pos_of_pos p.H_pos)).le (sub_nonpos.mpr hB)
  exact ⟨by by_contra h; push Not at h; nlinarith, by by_contra h; push Not at h; nlinarith⟩

/-- **Table 1, Scenario 1 (`H < G / A`)**: `0 < D^*_- ≤ D^*_+`. -/
theorem table1_scenario1 (p : ProlNonlinParams) (hpA : p.P < p.A) (hpB : p.B ≤ nonlinBTilde p)
    (hH : p.H < p.G / p.A) :
    0 < nonlinDStarMinus p ∧ nonlinDStarMinus p ≤ nonlinDStarPlus p ∧
      (p.D < nonlinDStarMinus p → (prolNonlinE3 p).1 < 0 ∧ (prolNonlinE4 p).1 < 0) ∧
      (nonlinDStarMinus p ≤ p.D ∧ p.D < nonlinDStarPlus p →
        0 ≤ (prolNonlinE3 p).1 ∧ (prolNonlinE4 p).1 < 0) ∧
      (nonlinDStarPlus p ≤ p.D → 0 ≤ (prolNonlinE3 p).1 ∧ 0 ≤ (prolNonlinE4 p).1) := by
  have hGAH : 0 < p.G - p.A * p.H := by linarith [(lt_div_iff₀ p.A_pos).mp hH]
  have hle : nonlinDStarMinus p ≤ nonlinDStarPlus p := by
    linarith [(dStar_and_yn_relations p hpB).2.2.2.1, mul_nonneg (div_nonneg hGAH.le p.P_pos.le)
      (Real.sqrt_nonneg ((p.A - p.P) ^ 2 - 4 * p.B * p.P))]
  exact ⟨by rw [nonlinDStarMinus_def]; exact add_pos (mul_pos (div_pos hGAH (mul_pos two_pos
      p.P_pos)) (sub_pos.mpr (prolNonlin_sqrt_lt p hpA))) (mul_pos p.B_pos p.H_pos),
    hle, ordered_thresholds_cases (prolNonlinE3_fst_nonneg_iff p hpA hpB)
      (prolNonlinE4_fst_nonneg_iff p hpA hpB) hle⟩

/-- **Table 1, Scenario 1/2 boundary (`H = G / A`)**: `D^*_- = D^*_+ = B * H`. -/
theorem table1_scenario1_boundary (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (hH : p.H = p.G / p.A) :
    nonlinDStarMinus p = p.B * p.H ∧ nonlinDStarPlus p = p.B * p.H ∧
      (0 ≤ (prolNonlinE3 p).1 ↔ p.B * p.H ≤ p.D) ∧
      (0 ≤ (prolNonlinE4 p).1 ↔ p.B * p.H ≤ p.D) := by
  have hGAH : p.G - p.A * p.H = 0 := by linarith [(eq_div_iff p.A_pos.ne').mp hH]
  have hm : nonlinDStarMinus p = p.B * p.H := by rw [nonlinDStarMinus_def, hGAH]; ring
  have hp : nonlinDStarPlus p = p.B * p.H := by rw [nonlinDStarPlus_def, hGAH]; ring
  exact ⟨hm, hp, hm ▸ prolNonlinE3_fst_nonneg_iff p hpA hpB,
    hp ▸ prolNonlinE4_fst_nonneg_iff p hpA hpB⟩

/-- **Table 1, Scenario 2a (`G / A ≤ H < 2 * G / (A + P)`, `B ≤ B^*`)**: `D^*_+ ≤ 0 < D^*_-`. -/
theorem table1_scenario2_le_bStar (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (hH_lo : p.G / p.A ≤ p.H)
    (hH_hi : p.H < 2 * p.G / (p.A + p.P)) (hB : p.B ≤ nonlinBStar p) :
    nonlinDStarPlus p ≤ 0 ∧ 0 < nonlinDStarMinus p ∧
      0 ≤ (prolNonlinE4 p).1 ∧ (0 ≤ (prolNonlinE3 p).1 ↔ nonlinDStarMinus p ≤ p.D) := by
  have hGAH : 0 < p.A * p.H - p.G :=
    lt_of_le_of_ne (by linarith [(div_le_iff₀ p.A_pos).mp hH_lo]) fun h ↦ by
      rw [nonlinBStar_def, ← h, zero_mul, zero_div] at hB; linarith [p.B_pos]
  obtain ⟨hDp_le, hDm_nn⟩ := dStar_le_and_signs_of_le_bStar p hpB (by linarith) hB
  obtain ⟨-, -, -, -, hmul, hadd⟩ := dStar_and_yn_relations p hpB
  have hDm_pos : 0 < nonlinDStarMinus p := lt_of_le_of_ne hDm_nn fun h0 ↦ by
    rw [← h0, mul_zero] at hmul
    have : p.B - nonlinBStar p = 0 := (mul_eq_zero.mp hmul.symm).resolve_left
      (mul_pos p.B_pos (sq_pos_of_pos p.H_pos)).ne'
    have h2G := sub_pos.mpr ((lt_div_iff₀ (add_pos p.A_pos p.P_pos)).mp hH_hi)
    have : 0 < (p.A * p.H - p.G) * (2 * p.G - p.H * (p.A + p.P)) / (p.H * p.P) := by
      have := p.H_pos; have := p.P_pos; positivity
    nlinarith [p.H_pos]
  exact ⟨hDp_le, hDm_pos, (prolNonlinE4_fst_nonneg_iff p hpA hpB).mpr (hDp_le.trans p.D_pos.le),
    prolNonlinE3_fst_nonneg_iff p hpA hpB⟩

/-- **Table 1, Scenario 2b/2c (`G / A ≤ H < 2 * G / (A + P)`, `B^* < B ≤ B̃`)**:
`0 < D^*_+ ≤ D^*_-`. -/
theorem table1_scenario2_gt_bStar (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (hH_lo : p.G / p.A ≤ p.H)
    (hH_hi : p.H < 2 * p.G / (p.A + p.P)) (hB : nonlinBStar p < p.B) :
    0 < nonlinDStarPlus p ∧ nonlinDStarPlus p ≤ nonlinDStarMinus p ∧
      (p.D < nonlinDStarPlus p → (prolNonlinE3 p).1 < 0 ∧ (prolNonlinE4 p).1 < 0) ∧
      (nonlinDStarPlus p ≤ p.D ∧ p.D < nonlinDStarMinus p →
        (prolNonlinE3 p).1 < 0 ∧ 0 ≤ (prolNonlinE4 p).1) ∧
      (nonlinDStarMinus p ≤ p.D → 0 ≤ (prolNonlinE3 p).1 ∧ 0 ≤ (prolNonlinE4 p).1) := by
  have hGAH : 0 ≤ p.A * p.H - p.G := by linarith [(div_le_iff₀ p.A_pos).mp hH_lo]
  have h2G : 0 ≤ 2 * p.G - p.H * (p.A + p.P) :=
    sub_nonneg.mpr ((lt_div_iff₀ (add_pos p.A_pos p.P_pos)).mp hH_hi).le
  obtain ⟨-, -, -, hsub, hmul, hadd⟩ := dStar_and_yn_relations p hpB
  have hle : nonlinDStarPlus p ≤ nonlinDStarMinus p := by
    linarith [hsub, mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (by linarith : p.G - p.A * p.H ≤ 0) p.P_pos.le)
      (Real.sqrt_nonneg ((p.A - p.P) ^ 2 - 4 * p.B * p.P))]
  have hord := ordered_thresholds_cases (prolNonlinE4_fst_nonneg_iff p hpA hpB)
    (prolNonlinE3_fst_nonneg_iff p hpA hpB) hle
  have hB' := sub_pos.mpr hB; have := p.B_pos; have := p.H_pos; have := p.P_pos
  exact ⟨(pos_both_of_mul_pos_sum_pos (by rw [hmul]; positivity) (by rw [hadd]; positivity)).1,
    hle, fun hD ↦ (hord.1 hD).symm, fun hD ↦ (hord.2.1 hD).symm, fun hD ↦ (hord.2.2 hD).symm⟩

/-- **Table 1, Scenario 3a (`2 * G / (A + P) ≤ H < G / P`, `B ≤ B^*`)**: `D^*_+ ≤ 0 ≤ D^*_-`. -/
theorem table1_scenario3_le_bStar (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (hH_lo : 2 * p.G / (p.A + p.P) ≤ p.H)
    (hH_hi : p.H < p.G / p.P) (hB : p.B ≤ nonlinBStar p) :
    nonlinDStarPlus p ≤ 0 ∧ 0 ≤ nonlinDStarMinus p ∧
      ((p.B < nonlinBStar p ∨ 2 * p.G / (p.A + p.P) < p.H) → nonlinDStarPlus p < 0) ∧
      0 ≤ (prolNonlinE4 p).1 ∧ (0 ≤ (prolNonlinE3 p).1 ↔ nonlinDStarMinus p ≤ p.D) := by
  have _ := hH_hi; have hAP := add_pos p.A_pos p.P_pos
  have hGAH : 0 < p.A * p.H - p.G := by nlinarith [p.H_pos, hpA, (div_le_iff₀ hAP).mp hH_lo]
  obtain ⟨hDp_le, hDm_nn⟩ := dStar_le_and_signs_of_le_bStar p hpB (by linarith) hB
  obtain ⟨-, -, -, -, hmul, hadd⟩ := dStar_and_yn_relations p hpB
  refine ⟨hDp_le, hDm_nn, fun h ↦ ?_, (prolNonlinE4_fst_nonneg_iff p hpA hpB).mpr
    (hDp_le.trans p.D_pos.le), prolNonlinE3_fst_nonneg_iff p hpA hpB⟩
  rcases h with hBlt | hHlt
  · have hp : nonlinDStarPlus p * nonlinDStarMinus p < 0 := by
      rw [hmul]; exact mul_neg_of_pos_of_neg (mul_pos p.B_pos (sq_pos_of_pos p.H_pos))
        (sub_neg.mpr hBlt)
    exact lt_of_le_of_ne hDp_le fun h0 ↦ by rw [h0, zero_mul] at hp; exact lt_irrefl 0 hp
  · have h2G := sub_neg.mpr ((div_lt_iff₀ hAP).mp hHlt)
    have : (p.A * p.H - p.G) * (2 * p.G - p.H * (p.A + p.P)) / (p.H * p.P) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hGAH h2G) (mul_pos p.H_pos p.P_pos)
    nlinarith [p.H_pos]

private lemma both_dStar_neg_of_sum_neg_prod_pos (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (h2G : 0 < p.H * (p.A + p.P) - 2 * p.G)
    (hB : nonlinBStar p < p.B) :
    nonlinDStarPlus p < 0 ∧ nonlinDStarMinus p < 0 ∧
      0 ≤ (prolNonlinE3 p).1 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  obtain ⟨-, -, -, -, hmul, hadd⟩ := dStar_and_yn_relations p hpB
  have h0 : nonlinDStarPlus p + nonlinDStarMinus p =
      -((p.A - p.P) * (p.H * (p.A + p.P) - 2 * p.G) / (2 * p.P)) -
        2 * (nonlinBTilde p - p.B) * p.H := by
    rw [hadd, nonlinBTilde_def, nonlinBStar_def]; field_simp [p.H_pos.ne', p.P_pos.ne']; ring
  have := sub_pos.mpr hpA; have := sub_nonneg.mpr hpB; have := p.P_pos; have := p.H_pos
  have := p.B_pos; have := sub_pos.mpr hB
  have ha : 0 < (p.A - p.P) * (p.H * (p.A + p.P) - 2 * p.G) / (2 * p.P) := by positivity
  have hb : 0 ≤ 2 * (nonlinBTilde p - p.B) * p.H := by positivity
  obtain ⟨h1, h2⟩ := pos_both_of_mul_pos_sum_pos (by rw [neg_mul_neg, hmul]; positivity)
    (by linarith)
  exact ⟨neg_pos.mp h1, neg_pos.mp h2,
    (prolNonlinE3_fst_nonneg_iff p hpA hpB).mpr (by linarith [p.D_pos]),
    (prolNonlinE4_fst_nonneg_iff p hpA hpB).mpr (by linarith [p.D_pos])⟩

/-- **Table 1, Scenario 3b (`2 * G / (A + P) ≤ H < G / P`, `B^* < B ≤ B̃`)**: both `D^*_+ < 0`
and `D^*_- < 0`, so both `E₃` and `E₄` are nonnegative for all `D > 0`. -/
theorem table1_scenario3_gt_bStar (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (hH_lo : 2 * p.G / (p.A + p.P) ≤ p.H)
    (hB : nonlinBStar p < p.B) :
    nonlinDStarPlus p < 0 ∧ nonlinDStarMinus p < 0 ∧
      0 ≤ (prolNonlinE3 p).1 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  have hne : (p.A + p.P) * p.H - 2 * p.G ≠ 0 := fun h0 ↦ by
    have hsub : nonlinBTilde p - nonlinBStar p =
        ((p.A + p.P) * p.H - 2 * p.G) ^ 2 / (4 * p.H ^ 2 * p.P) := by
      rw [nonlinBTilde_def, nonlinBStar_def]; field_simp [p.H_pos.ne', p.P_pos.ne']; ring
    rw [h0, zero_pow two_ne_zero, zero_div] at hsub; linarith [hB.trans_le hpB]
  exact both_dStar_neg_of_sum_neg_prod_pos p hpA hpB (lt_of_le_of_ne (sub_nonneg.mpr
    ((div_le_iff₀ (add_pos p.A_pos p.P_pos)).mp hH_lo)) fun h ↦ hne (by linarith)) hB

/-- **Table 1, Scenario 4 (`G / P ≤ H`)**: both `D^*_+ < 0` and `D^*_- < 0` for all `B ≤ B̃`. -/
theorem table1_scenario4 (p : ProlNonlinParams) (hpA : p.P < p.A)
    (hpB : p.B ≤ nonlinBTilde p) (hH : p.G / p.P ≤ p.H) :
    nonlinDStarPlus p < 0 ∧ nonlinDStarMinus p < 0 ∧
      0 ≤ (prolNonlinE3 p).1 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  have hGP : p.G ≤ p.H * p.P := (div_le_iff₀ p.P_pos).mp hH
  have hBs : nonlinBStar p ≤ 0 := nonlinBStar_def p ▸ div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by nlinarith [p.H_pos]) (by linarith))
    (mul_pos (sq_pos_of_pos p.H_pos) p.P_pos).le
  exact both_dStar_neg_of_sum_neg_prod_pos p hpA hpB (by nlinarith [p.H_pos])
    (hBs.trans_lt p.B_pos)

private lemma erratum_table1_witness (p : ProlNonlinParams) (s Dp Dm : ℝ)
    (h : p.P < p.A ∧ p.B ≤ (p.A - p.P) ^ 2 / (4 * p.P) ∧ 0 ≤ s ∧
      (p.A - p.P) ^ 2 - 4 * p.B * p.P = s ^ 2 ∧
      (p.G - p.A * p.H) / (2 * p.P) * (p.A - p.P + s) + p.B * p.H = Dp ∧
      (p.G - p.A * p.H) / (2 * p.P) * (p.A - p.P - s) + p.B * p.H = Dm ∧
      Dp ≤ p.D ∧ p.D < Dm) :
    p.P < p.A ∧ p.B ≤ nonlinBTilde p ∧ nonlinDStarPlus p ≤ p.D ∧
      nonlinDStarPlus p < nonlinDStarMinus p ∧ (prolNonlinE3 p).1 < 0 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  rcases h with ⟨hpA, hBT, hs0, hs, hDp, hDm, hD_lo, hD_hi⟩
  have hpB : p.B ≤ nonlinBTilde p := by rwa [nonlinBTilde_def]
  have hsqrt : Real.sqrt ((p.A - p.P) ^ 2 - 4 * p.B * p.P) = s := by rw [hs, Real.sqrt_sq hs0]
  have hDp' : nonlinDStarPlus p = Dp := by rw [nonlinDStarPlus_def, hsqrt, hDp]
  have hDm' : nonlinDStarMinus p = Dm := by rw [nonlinDStarMinus_def, hsqrt, hDm]
  exact ⟨hpA, hpB, by linarith, by linarith,
    not_le.mp fun h ↦ by linarith [(prolNonlinE3_fst_nonneg_iff p hpA hpB).mp h],
    (prolNonlinE4_fst_nonneg_iff p hpA hpB).mpr (by linarith)⟩

/-- **Table 1 erratum (`Exsi_E3E4`), Scenario 2 (`B ≤ B^*`)**: at `(5, 3, 1, 15, 4, 1)`. -/
theorem erratum_table1_scenario2_le_bStar_counterexample :
    let p : ProlNonlinParams := ⟨5, 3, 1, 15, 4, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    p.P < p.A ∧ p.B ≤ nonlinBTilde p ∧ p.G / p.A ≤ p.H ∧ p.H < 2 * p.G / (p.A + p.P) ∧
      p.B ≤ nonlinBStar p ∧ nonlinDStarPlus p ≤ p.D ∧
      (prolNonlinE3 p).1 < 0 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  intro p
  obtain ⟨hpA, hpB, hD, -, h3, h4⟩ := erratum_table1_witness p 2 (-3) 7 (by dsimp [p]; norm_num)
  refine ⟨hpA, hpB, ?_, ?_, ?_, hD, h3, h4⟩ <;> [skip; skip; rw [nonlinBStar_def]] <;>
    dsimp [p] <;> norm_num

/-- **Table 1 erratum (`Exsi_E3E4`), Scenario 2 (`B^* < B ≤ B̃`)**: at `(5, 15/4, 4, 15, 4, 1)`. -/
theorem erratum_table1_scenario2_gt_bStar_counterexample :
    let p : ProlNonlinParams := ⟨5, 15 / 4, 4, 15, 4, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    p.P < p.A ∧ p.B ≤ nonlinBTilde p ∧ p.G / p.A ≤ p.H ∧ p.H < 2 * p.G / (p.A + p.P) ∧
      nonlinBStar p < p.B ∧ nonlinDStarPlus p ≤ p.D ∧ nonlinDStarPlus p < nonlinDStarMinus p ∧
      (prolNonlinE3 p).1 < 0 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  intro p
  obtain ⟨hpA, hpB, hD, hlt, h3, h4⟩ :=
    erratum_table1_witness p 1 (5 / 2) (15 / 2) (by dsimp [p]; norm_num)
  refine ⟨hpA, hpB, ?_, ?_, ?_, hD, hlt, h3, h4⟩ <;> [skip; skip; rw [nonlinBStar_def]] <;>
    dsimp [p] <;> norm_num

/-- **Table 1 erratum (`Exsi_E3E4`), Scenario 3 (`B ≤ B^*`)**: at `(5, 3, 1, 15, 6, 1)`. -/
theorem erratum_table1_scenario3_le_bStar_counterexample :
    let p : ProlNonlinParams := ⟨5, 3, 1, 15, 6, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
    p.P < p.A ∧ p.B ≤ nonlinBTilde p ∧ 2 * p.G / (p.A + p.P) ≤ p.H ∧ p.H < p.G / p.P ∧
      p.B ≤ nonlinBStar p ∧ nonlinDStarPlus p ≤ p.D ∧
      (prolNonlinE3 p).1 < 0 ∧ 0 ≤ (prolNonlinE4 p).1 := by
  intro p
  obtain ⟨hpA, hpB, hD, -, h3, h4⟩ := erratum_table1_witness p 2 (-27) 3 (by dsimp [p]; norm_num)
  refine ⟨hpA, hpB, ?_, ?_, ?_, hD, h3, h4⟩ <;> [skip; skip; rw [nonlinBStar_def]] <;>
    dsimp [p] <;> norm_num

end Papers.arxiv_2410_17420
