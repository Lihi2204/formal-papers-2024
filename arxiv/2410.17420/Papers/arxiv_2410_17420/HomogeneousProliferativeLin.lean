module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v1), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.IndirectLyapunov
public import Papers.arxiv_2410_17420.ProliferativeNonlinEquilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Spatially Homogeneous Proliferative Linear-Diffusion System

Formalization of Section 4.2 part 1 (`Homo_3pop_Lin2`) from Conte–Travaglini
(`arXiv:2410.17420v1`): dimensional rescaling, sign erratum at eq. (686), positive invariance of
the nonnegative octant via `ODE.mem_nonnegOrthant_of_inward_locallyLipschitz`, disease-free
equilibria `E₁, E₂` (`E1E2Pos`), coexistence equilibria `E₃, E₄` (`E3E4Pos`) with repaired
`A`-factor in `Ȳ₃^±`, correspondence with `Homo_2pop_Nonlin`, and Figure 3 parameter witnesses.
-/

public section

namespace Papers.arxiv_2410_17420

open Filter Real Set
open scoped ContDiff Topology

/-! ### 1. Dimensional & Dimensionless Systems, Rescaling, and Eq. (686) Sign Erratum -/

/-- Dimensionless positive parameters `(A, B, C, D, E, F, G, H)` for `Homo_3pop_Lin2`. -/
@[ext] structure ProlLin3Params where
  /-- Dimensionless tumor-active immune interaction rate `A = d̄₁₂ / δ₁₄`. -/
  A : ℝ
  /-- Dimensionless tumor-passive immune proliferation ratio `B = δ₁₃ / δ₁₄`. -/
  B : ℝ
  /-- Dimensionless interleukin-mediated passive immune depletion `C = d̄₃₅ Y₅ / δ₁₄`. -/
  C : ℝ
  /-- Dimensionless interleukin-mediated active immune creation `D = γ₂ Y₅ / δ₁₄`. -/
  D : ℝ
  /-- Dimensionless passive immune proliferation rate `E = δ₃₂ / δ₁₄`. -/
  E : ℝ
  /-- Dimensionless active-to-passive immune transition rate `F = γ₃ / δ₁₄`. -/
  F : ℝ
  /-- Dimensionless immune self-regulation rate `G = κ₂ / (δ₁₄ n₄)`. -/
  G : ℝ
  /-- Dimensionless immune carrying-capacity parameter `H = G Y₂^*`. -/
  H : ℝ
  (A_pos : 0 < A) (B_pos : 0 < B) (C_pos : 0 < C) (D_pos : 0 < D)
  (E_pos : 0 < E) (F_pos : 0 < F) (G_pos : 0 < G) (H_pos : 0 < H)

/-- Dimensional positive parameters with `d₁₂ = d₂₁` for the proliferative linear model. -/
@[ext] structure ProlLin3DimParams where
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
  /-- Passive immune proliferation rate `δ₃₂` from active immune interactions. -/
  delta32 : ℝ
  /-- Active immune proliferation rate `γ₂` stimulated by interleukins. -/
  gamma2 : ℝ
  /-- Passive immune creation rate `γ₃` from active immune interactions. -/
  gamma3 : ℝ
  /-- Active immune linear self-regulation (relaxation) coefficient `κ₂`. -/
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
  (gamma3_pos : 0 < gamma3) (kappa2_pos : 0 < kappa2) (n2Star_pos : 0 < n2Star)
  (n4_pos : 0 < n4) (n5_pos : 0 < n5)

/-- Nondimensionalization map `toProlLin3Params` from `ProlLin3DimParams` to `ProlLin3Params`.
In `Manuscript.tex:703`, `H` omits `n₄²` despite `H = G Y₂^*`; `\eqref{Homo_3pop_Lin2}` requires
`H = κ₂ n₂^* / (δ₁₄ n₄²)`. -/
noncomputable def toProlLin3Params (p : ProlLin3DimParams) : ProlLin3Params :=
  ⟨p.d12 / p.delta14, p.delta13 / p.delta14, p.d35 * (p.n5 / p.n4) / p.delta14,
    p.gamma2 * (p.n5 / p.n4) / p.delta14, p.delta32 / p.delta14, p.gamma3 / p.delta14,
    p.kappa2 / (p.delta14 * p.n4), p.kappa2 * p.n2Star / (p.delta14 * p.n4 ^ 2),
    div_pos p.d12_pos p.delta14_pos, div_pos p.delta13_pos p.delta14_pos,
    div_pos (mul_pos p.d35_pos (div_pos p.n5_pos p.n4_pos)) p.delta14_pos,
    div_pos (mul_pos p.gamma2_pos (div_pos p.n5_pos p.n4_pos)) p.delta14_pos,
    div_pos p.delta32_pos p.delta14_pos, div_pos p.gamma3_pos p.delta14_pos,
    div_pos p.kappa2_pos (mul_pos p.delta14_pos p.n4_pos),
    div_pos (mul_pos p.kappa2_pos p.n2Star_pos) (mul_pos p.delta14_pos (sq_pos_of_pos p.n4_pos))⟩
theorem toProlLin3Params_def (p : ProlLin3DimParams) : toProlLin3Params p =
    ⟨p.d12 / p.delta14, p.delta13 / p.delta14, p.d35 * (p.n5 / p.n4) / p.delta14,
      p.gamma2 * (p.n5 / p.n4) / p.delta14, p.delta32 / p.delta14, p.gamma3 / p.delta14,
      p.kappa2 / (p.delta14 * p.n4), p.kappa2 * p.n2Star / (p.delta14 * p.n4 ^ 2),
      div_pos p.d12_pos p.delta14_pos, div_pos p.delta13_pos p.delta14_pos,
      div_pos (mul_pos p.d35_pos (div_pos p.n5_pos p.n4_pos)) p.delta14_pos,
      div_pos (mul_pos p.gamma2_pos (div_pos p.n5_pos p.n4_pos)) p.delta14_pos,
      div_pos p.delta32_pos p.delta14_pos, div_pos p.gamma3_pos p.delta14_pos,
      div_pos p.kappa2_pos (mul_pos p.delta14_pos p.n4_pos), div_pos (mul_pos p.kappa2_pos
      p.n2Star_pos) (mul_pos p.delta14_pos (sq_pos_of_pos p.n4_pos))⟩ := by rfl
@[simp] theorem toProlLin3Params_A (p) : (toProlLin3Params p).A = p.d12 / p.delta14 := by rfl
@[simp] theorem toProlLin3Params_B (p) : (toProlLin3Params p).B = p.delta13 / p.delta14 := by rfl
@[simp] theorem toProlLin3Params_C (p) :
    (toProlLin3Params p).C = p.d35 * (p.n5 / p.n4) / p.delta14 := by rfl
@[simp] theorem toProlLin3Params_D (p) :
    (toProlLin3Params p).D = p.gamma2 * (p.n5 / p.n4) / p.delta14 := by rfl
@[simp] theorem toProlLin3Params_E (p) : (toProlLin3Params p).E = p.delta32 / p.delta14 := by rfl
@[simp] theorem toProlLin3Params_F (p) : (toProlLin3Params p).F = p.gamma3 / p.delta14 := by rfl
@[simp] theorem toProlLin3Params_G (p) :
    (toProlLin3Params p).G = p.kappa2 / (p.delta14 * p.n4) := by rfl
@[simp] theorem toProlLin3Params_H (p) :
    (toProlLin3Params p).H = p.kappa2 * p.n2Star / (p.delta14 * p.n4 ^ 2) := by rfl

/-- Counterexample to the printed `H = n₂^* κ₂ / (δ₁₄ n₄)` formula at `Manuscript.tex:703`:
for `n₄ = 2` (and unit remaining dimensional parameters), the printed formula yields `1/2 ≠ 1/4 =
G * (n₂^* / n₄) = (toProlLin3Params p).H`, violating both `H = G Y₂^*` and the rescaled second
equation of `\eqref{Homo_3pop_Lin2}` (`Manuscript.tex:693`). -/
theorem erratum_eq703_H_counterexample :
    ∃ p : ProlLin3DimParams,
      let H_printed : ℝ := p.n2Star * p.kappa2 / (p.delta14 * p.n4)
      let Y2Star : ℝ := p.n2Star / p.n4
      H_printed ≠ (toProlLin3Params p).G * Y2Star ∧
      (toProlLin3Params p).H = (toProlLin3Params p).G * Y2Star ∧
      (p.delta14 * p.n4 ^ 2)⁻¹ * (p.kappa2 * p.n2Star) ≠ H_printed := by
  refine ⟨⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, ?_⟩
  simp only [toProlLin3Params_G, toProlLin3Params_H]
  norm_num

/-- Associated two-population nonlinear parameters `toProlNonlinParamsOfLin3 p` with `P = E / C`. -/
noncomputable def toProlNonlinParamsOfLin3 (p : ProlLin3Params) : ProlNonlinParams :=
  ⟨p.A, p.B, p.D, p.G, p.H, p.E / p.C, p.A_pos, p.B_pos, p.D_pos, p.G_pos, p.H_pos,
    div_pos p.E_pos p.C_pos⟩
theorem toProlNonlinParamsOfLin3_def (p : ProlLin3Params) : toProlNonlinParamsOfLin3 p =
    ⟨p.A, p.B, p.D, p.G, p.H, p.E / p.C, p.A_pos, p.B_pos, p.D_pos, p.G_pos, p.H_pos,
      div_pos p.E_pos p.C_pos⟩ := by rfl
@[simp] theorem toProlNonlinParamsOfLin3_A (p) : (toProlNonlinParamsOfLin3 p).A = p.A := by rfl
@[simp] theorem toProlNonlinParamsOfLin3_B (p) : (toProlNonlinParamsOfLin3 p).B = p.B := by rfl
@[simp] theorem toProlNonlinParamsOfLin3_D (p) : (toProlNonlinParamsOfLin3 p).D = p.D := by rfl
@[simp] theorem toProlNonlinParamsOfLin3_G (p) : (toProlNonlinParamsOfLin3 p).G = p.G := by rfl
@[simp] theorem toProlNonlinParamsOfLin3_H (p) : (toProlNonlinParamsOfLin3 p).H = p.H := by rfl
@[simp] theorem toProlNonlinParamsOfLin3_P (p) :
    (toProlNonlinParamsOfLin3 p).P = p.E / p.C := by rfl

/-- Construct a three-component state vector in `EuclideanSpace ℝ (Fin 3)`. -/
def mkVec3 (y1 y2 y3 : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y1, y2, y3]
theorem mkVec3_def : mkVec3 = fun y1 y2 y3 : ℝ ↦ WithLp.toLp 2 ![y1, y2, y3] := by rfl
@[simp] theorem mkVec3_apply_zero (y1 y2 y3 : ℝ) : mkVec3 y1 y2 y3 0 = y1 := by rfl
@[simp] theorem mkVec3_apply_one (y1 y2 y3 : ℝ) : mkVec3 y1 y2 y3 1 = y2 := by rfl
@[simp] theorem mkVec3_apply_two (y1 y2 y3 : ℝ) : mkVec3 y1 y2 y3 2 = y3 := by rfl
@[simp] theorem mkVec3_zero : mkVec3 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem mkVec3_inj {x1 x2 x3 y1 y2 y3 : ℝ} :
    mkVec3 x1 x2 x3 = mkVec3 y1 y2 y3 ↔ x1 = y1 ∧ x2 = y2 ∧ x3 = y3 :=
  ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h, congrArg (· 2) h⟩, fun ⟨a, b, c⟩ ↦ by rw [a, b, c]⟩
@[simp] theorem mem_nonnegOrthant_mkVec3_iff {y1 y2 y3 : ℝ} :
    mkVec3 y1 y2 y3 ∈ ODE.nonnegOrthant (Fin 3) ↔ 0 ≤ y1 ∧ 0 ≤ y2 ∧ 0 ≤ y3 := by
  rw [ODE.mem_nonnegOrthant_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]; simp

/-- Dimensional homogeneous vector field matching `\eqref{S2_Lin}` and `\eqref{Homo_3pop_Lin2}`. -/
def homoProlLin3DimField (p : ProlLin3DimParams) (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (-p.d12 * n 0 * n 1 + p.delta13 * n 0 * n 2 + p.delta14 * p.n4 * n 0)
    (-p.d21 * n 0 * n 1 + p.gamma2 * p.n5 * n 2 - p.kappa2 * (n 1 - p.n2Star))
    (-p.d35 * p.n5 * n 2 + n 1 * (p.delta32 * n 2 + p.gamma3 * n 1))
theorem homoProlLin3DimField_def : homoProlLin3DimField = fun p n ↦
    mkVec3 (-p.d12 * n 0 * n 1 + p.delta13 * n 0 * n 2 + p.delta14 * p.n4 * n 0)
      (-p.d21 * n 0 * n 1 + p.gamma2 * p.n5 * n 2 - p.kappa2 * (n 1 - p.n2Star))
      (-p.d35 * p.n5 * n 2 + n 1 * (p.delta32 * n 2 + p.gamma3 * n 1)) := by rfl
@[simp] theorem homoProlLin3DimField_apply (p n) : homoProlLin3DimField p n =
    mkVec3 (-p.d12 * n 0 * n 1 + p.delta13 * n 0 * n 2 + p.delta14 * p.n4 * n 0)
      (-p.d21 * n 0 * n 1 + p.gamma2 * p.n5 * n 2 - p.kappa2 * (n 1 - p.n2Star))
      (-p.d35 * p.n5 * n 2 + n 1 * (p.delta32 * n 2 + p.gamma3 * n 1)) := by rfl

/-- Dimensionless homogeneous vector field (`\eqref{Homo_3pop_Lin2}`) for `(Y₁, Y₂, Y₃)`. -/
def homoProlLin3Field (p : ProlLin3Params) (Y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mkVec3 (-p.A * Y 0 * Y 1 + p.B * Y 0 * Y 2 + Y 0)
    (-p.A * Y 0 * Y 1 + p.D * Y 2 - p.G * Y 1 + p.H) (-p.C * Y 2 + p.E * Y 1 * Y 2 + p.F * Y 1 ^ 2)
theorem homoProlLin3Field_def : homoProlLin3Field = fun p Y ↦
    mkVec3 (-p.A * Y 0 * Y 1 + p.B * Y 0 * Y 2 + Y 0)
      (-p.A * Y 0 * Y 1 + p.D * Y 2 - p.G * Y 1 + p.H)
      (-p.C * Y 2 + p.E * Y 1 * Y 2 + p.F * Y 1 ^ 2) := by rfl
@[simp] theorem homoProlLin3Field_apply (p Y) : homoProlLin3Field p Y =
    mkVec3 (-p.A * Y 0 * Y 1 + p.B * Y 0 * Y 2 + Y 0)
      (-p.A * Y 0 * Y 1 + p.D * Y 2 - p.G * Y 1 + p.H)
      (-p.C * Y 2 + p.E * Y 1 * Y 2 + p.F * Y 1 ^ 2) := by rfl

private lemma homoProlLin3DimField_scale (p : ProlLin3DimParams) (Y : EuclideanSpace ℝ (Fin 3)) :
    homoProlLin3DimField p (p.n4 • Y) =
      (p.delta14 * p.n4 ^ 2) • homoProlLin3Field (toProlLin3Params p) Y := by
  ext i; fin_cases i <;> simp [p.d12_eq_d21] <;>
    field_simp [p.delta14_pos.ne', p.n4_pos.ne'] <;> ring

private lemma isGlobalForwardODESol_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → E} {x y : ℝ → E} {c α : ℝ} (hx : ODE.IsGlobalForwardODESol f univ (x 0) x)
    (hα : 0 ≤ α) (hy : ∀ u, y u = c • x (α * u))
    (hf : ∀ t ≥ 0, (c * α) • f (x (α * t)) = g (y t)) : ODE.IsGlobalForwardODESol g univ (y 0) y :=
  ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ ((((hx.hasDerivWithinAt (mul_nonneg hα ht)).scomp t
    (((hasDerivAt_id' t).const_mul α).hasDerivWithinAt.congr_deriv (by ring))
    fun _ hu ↦ mul_nonneg hα hu).const_smul c).congr (fun u _ ↦ hy u) (hy t)).congr_deriv
    (by rw [smul_comm c α, ← smul_assoc, smul_eq_mul, mul_comm α c, hf t ht])⟩

/-- Exact equivalence between global forward ODE solutions of `homoProlLin3DimField p` and
rescaled solutions `Y(s) = n₄⁻¹ • n(s / (δ₁₄ * n₄))` of `homoProlLin3Field (toProlLin3Params p)`. -/
theorem isGlobalForwardODESol_homoProlLin3DimField_iff (p : ProlLin3DimParams)
    (n : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ODE.IsGlobalForwardODESol (homoProlLin3DimField p) univ (n 0) n ↔
      let Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ p.n4⁻¹ • n (s / (p.delta14 * p.n4))
      ODE.IsGlobalForwardODESol (homoProlLin3Field (toProlLin3Params p)) univ (Y 0) Y := by
  dsimp only; set α := p.delta14 * p.n4; have hα : 0 < α := mul_pos p.delta14_pos p.n4_pos
  have hn4 := p.n4_pos.ne'; set Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ p.n4⁻¹ • n (s / α)
  have hY : ∀ s, p.n4 • Y s = n (α⁻¹ * s) := fun s ↦ by
    rw [show α⁻¹ * s = s / α by ring, smul_smul, mul_inv_cancel₀ hn4, one_smul]
  refine ⟨fun hn ↦ isGlobalForwardODESol_rescale (c := p.n4⁻¹) (α := α⁻¹) hn
      (inv_nonneg.mpr hα.le) (fun u ↦ by simp [Y, div_eq_inv_mul]) fun s _ ↦ by
        rw [← hY s, homoProlLin3DimField_scale, smul_smul, show p.n4⁻¹ * α⁻¹ *
          (p.delta14 * p.n4 ^ 2) = 1 by dsimp [α]; field_simp [p.delta14_pos.ne', hn4], one_smul],
    fun hY0 ↦ isGlobalForwardODESol_rescale (c := p.n4) (α := α) hY0 hα.le
      (fun t ↦ by rw [hY, inv_mul_cancel_left₀ hα.ne']) fun t _ ↦ by
        rw [show n t = p.n4 • Y (α * t) by rw [hY, inv_mul_cancel_left₀ hα.ne'],
          homoProlLin3DimField_scale, show p.n4 * α = p.delta14 * p.n4 ^ 2 by dsimp [α]; ring]⟩

/-- **Erratum (`Manuscript.tex:686`)**: with the unsigned `+d̄₃₅ n₃ n₅` term from the unnumbered
dimensional equation, rescaling `n = n₄ • Y` yields `+C Y₃` instead of `-C Y₃` in coordinate 2,
contradicting `\eqref{Homo_3pop_Lin2}` at `(0, 0, 1)`. -/
theorem erratum_eq686_sign_witness (p : ProlLin3DimParams) :
    let q := toProlLin3Params p
    let fUnsigned : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun n ↦
      mkVec3 (-p.d12 * n 0 * n 1 + p.delta13 * n 0 * n 2 + p.delta14 * p.n4 * n 0)
        (-p.d21 * n 0 * n 1 + p.gamma2 * p.n5 * n 2 - p.kappa2 * (n 1 - p.n2Star))
        (p.d35 * p.n5 * n 2 + n 1 * (p.delta32 * n 2 + p.gamma3 * n 1))
    (∀ Y : EuclideanSpace ℝ (Fin 3), ((p.delta14 * p.n4 ^ 2)⁻¹ • fUnsigned (p.n4 • Y)) 2 =
        q.C * Y 2 + q.E * Y 1 * Y 2 + q.F * Y 1 ^ 2) ∧
    ((p.delta14 * p.n4 ^ 2)⁻¹ • fUnsigned (p.n4 • mkVec3 0 0 1)) 2 = q.C ∧
    homoProlLin3Field q (mkVec3 0 0 1) 2 = -q.C ∧
    (p.delta14 * p.n4 ^ 2)⁻¹ • fUnsigned (p.n4 • mkVec3 0 0 1) ≠
      homoProlLin3Field q (mkVec3 0 0 1) := by
  intro q fUnsigned
  have hc : ∀ Y : EuclideanSpace ℝ (Fin 3), ((p.delta14 * p.n4 ^ 2)⁻¹ • fUnsigned (p.n4 • Y)) 2 =
      q.C * Y 2 + q.E * Y 1 * Y 2 + q.F * Y 1 ^ 2 := fun Y ↦ by
    simp [fUnsigned, q, smul_eq_mul]; field_simp [p.delta14_pos.ne', p.n4_pos.ne']; ring
  have h1 := hc (mkVec3 0 0 1)
  simp only [mkVec3_apply_one, mkVec3_apply_two, mul_one, mul_zero,
    zero_pow two_ne_zero, add_zero] at h1
  refine ⟨hc, h1, by simp, fun heq ↦ ?_⟩
  have h := congrArg (· 2) heq; rw [h1, show homoProlLin3Field q (mkVec3 0 0 1) 2 = -q.C by simp]
    at h; linarith [q.C_pos]

/-! ### 2. Smoothness, Positive Invariance of the First Octant, and Tumor Positivity -/

private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

/-- `homoProlLin3Field p` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_homoProlLin3Field (p : ProlLin3Params) :
    ContDiff ℝ (⊤ : ℕ∞ω) (homoProlLin3Field p) := by
  let e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun Y i ↦
    if i = 0 then -p.A * coordCLM 0 Y * coordCLM 1 Y + p.B * coordCLM 0 Y * coordCLM 2 Y +
      coordCLM 0 Y
    else if i = 1 then -p.A * coordCLM 0 Y * coordCLM 1 Y + p.D * coordCLM 2 Y -
      p.G * coordCLM 1 Y + p.H
    else -p.C * coordCLM 2 Y + p.E * coordCLM 1 Y * coordCLM 2 Y + p.F * coordCLM 1 Y ^ 2
  have hc : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞ω) (coordCLM i) := fun i ↦ (coordCLM i).contDiff
  rw [show homoProlLin3Field p = fun Y ↦ e (g Y) by ext Y i; fin_cases i <;> rfl]
  exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ by fin_cases i <;> dsimp [g] <;> fun_prop)

/-- `homoProlLin3Field p` is locally Lipschitz on `univ`. -/
theorem locallyLipschitzOn_homoProlLin3Field (p : ProlLin3Params) :
    LocallyLipschitzOn univ (homoProlLin3Field p) := fun _ _ ↦
  let ⟨K, U, hU, hK⟩ :=
    ((contDiff_homoProlLin3Field p).of_le le_top).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Inward-pointing boundary condition on `ODE.nonnegOrthant (Fin 3)`. -/
theorem homoProlLin3Field_inward (p : ProlLin3Params) {Y : EuclideanSpace ℝ (Fin 3)}
    (hY : Y ∈ ODE.nonnegOrthant (Fin 3)) (i : Fin 3) (hi : Y i = 0) :
    0 ≤ homoProlLin3Field p Y i := by
  rw [ODE.mem_nonnegOrthant_iff] at hY; fin_cases i
  · change Y 0 = 0 at hi; change 0 ≤ homoProlLin3Field p Y 0; simp [hi]
  · change Y 1 = 0 at hi; change 0 ≤ homoProlLin3Field p Y 1
    simp only [homoProlLin3Field_apply, mkVec3_apply_one, hi, mul_zero, sub_zero]
    nlinarith [p.D_pos, hY 2, p.H_pos]
  · change Y 2 = 0 at hi; change 0 ≤ homoProlLin3Field p Y 2
    simp only [homoProlLin3Field_apply, mkVec3_apply_two, hi, mul_zero, zero_add]
    exact mul_nonneg p.F_pos.le (sq_nonneg (Y 1))

/-- Strict inward positivity `0 < H ≤ homoProlLin3Field p Y 1` on `Y₁ = 0`. -/
theorem homoProlLin3Field_inward_one_pos (p : ProlLin3Params) {Y : EuclideanSpace ℝ (Fin 3)}
    (hY : Y ∈ ODE.nonnegOrthant (Fin 3)) (h1 : Y 1 = 0) : 0 < homoProlLin3Field p Y 1 := by
  rw [ODE.mem_nonnegOrthant_iff] at hY
  simp only [homoProlLin3Field_apply, mkVec3_apply_one, h1]; nlinarith [p.D_pos, hY 2, p.H_pos]

/-- Positive invariance of the first octant `ODE.nonnegOrthant (Fin 3)` via
`ODE.mem_nonnegOrthant_of_inward_locallyLipschitz`. -/
theorem isPositivelyInvariant_nonnegOctant (p : ProlLin3Params) :
    ODE.IsPositivelyInvariant (homoProlLin3Field p) (ODE.nonnegOrthant (Fin 3)) :=
  fun _ hx hx0 t ht ↦ ODE.mem_nonnegOrthant_of_inward_locallyLipschitz
    (locallyLipschitzOn_homoProlLin3Field p) (fun _ hy i hi ↦ homoProlLin3Field_inward p hy i hi)
    hx0 (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Integrating-factor representation for the tumor population `Y₁(t)`. -/
theorem homoProlLin3_tumor_eq_mul_exp (p : ProlLin3Params) {x₀ : EuclideanSpace ℝ (Fin 3)}
    {Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hY : ODE.IsGlobalForwardODESol (homoProlLin3Field p) univ x₀ Y) : ∀ t ≥ 0,
    (Y t) 0 = x₀ 0 * Real.exp (∫ s in (0 : ℝ)..t, (1 - p.A * (Y s) 1 + p.B * (Y s) 2)) :=
  fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ 1 - p.A * (Y s) 1 + p.B * (Y s) 2
    have hproj : ∀ i : Fin 3, ContinuousOn (fun s ↦ (Y s) i) (Ici 0) :=
      fun i ↦ (coordCLM i).continuous.comp_continuousOn hY.continuousOn
    have hg : ContinuousOn g (Ici 0) := (continuousOn_const.sub
      (continuousOn_const.mul (hproj 1))).add (continuousOn_const.mul (hproj 2))
    have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici hg
      (fun u hu ↦ ((coordCLM 0).hasFDerivAt.comp_hasDerivWithinAt u
        (hY.hasDerivWithinAt hu)).congr_deriv (by
          change homoProlLin3Field p (Y u) 0 = g u • (Y u) 0; simp [g, smul_eq_mul]; ring))
      self_mem_Ici ht
    change (Y t) 0 = Real.exp (∫ s in (0 : ℝ)..t, g s) * (Y 0) 0 at h
    rw [h, hY.apply_zero, mul_comm]

/-- Any forward solution starting with `0 < (Y 0) 0` maintains `0 < (Y t) 0` for `t ≥ 0`. -/
theorem homoProlLin3_tumor_pos (p : ProlLin3Params) {Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hY : ODE.IsGlobalForwardODESol (homoProlLin3Field p) univ (Y 0) Y)
    (h0 : 0 < (Y 0) 0) : ∀ t ≥ 0, 0 < (Y t) 0 := fun t ht ↦
  (homoProlLin3_tumor_eq_mul_exp p hY t ht).symm ▸ mul_pos h0 (Real.exp_pos _)

/-- The tumor-free face `Y₁ = 0` is positively invariant: `(Y 0) 0 = 0 → ∀ t ≥ 0, (Y t) 0 = 0`. -/
theorem homoProlLin3_tumorZero_invariant (p : ProlLin3Params) {Y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hY : ODE.IsGlobalForwardODESol (homoProlLin3Field p) univ (Y 0) Y)
    (h0 : (Y 0) 0 = 0) : ∀ t ≥ 0, (Y t) 0 = 0 := fun t ht ↦ by
  rw [homoProlLin3_tumor_eq_mul_exp p hY t ht, h0, zero_mul]

/-! ### 3. Disease-Free Equilibria `E₁, E₂` under `E = F` (`\eqref{E1E2Pos}`) -/

/-- Disease-free discriminant threshold `D̃ := (C * G - E * H)^2 / (4 * C * E * H)`. -/
noncomputable def lin3DTilde (p : ProlLin3Params) : ℝ :=
  (p.C * p.G - p.E * p.H) ^ 2 / (4 * p.C * p.E * p.H)
theorem lin3DTilde_def (p : ProlLin3Params) :
    lin3DTilde p = (p.C * p.G - p.E * p.H) ^ 2 / (4 * p.C * p.E * p.H) := by rfl

/-- Exact equality `lin3DTilde p = nonlinDTilde (toProlNonlinParamsOfLin3 p)`. -/
theorem lin3DTilde_eq_nonlinDTilde (p : ProlLin3Params) :
    lin3DTilde p = nonlinDTilde (toProlNonlinParamsOfLin3 p) := by
  rw [lin3DTilde_def, nonlinDTilde_def]; simp; field_simp [p.C_pos.ne']

/-- Upper disease-free active-immune coordinate `Ȳ₂^+`. -/
noncomputable def lin3Y2Plus (p : ProlLin3Params) : ℝ := (p.C * p.G + p.E * p.H +
  Real.sqrt ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H)) / (2 * p.E * (p.D + p.G))
theorem lin3Y2Plus_def (p : ProlLin3Params) : lin3Y2Plus p = (p.C * p.G + p.E * p.H +
    Real.sqrt ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H)) /
    (2 * p.E * (p.D + p.G)) := by rfl

/-- Lower disease-free active-immune coordinate `Ȳ₂^-`. -/
noncomputable def lin3Y2Minus (p : ProlLin3Params) : ℝ := (p.C * p.G + p.E * p.H -
  Real.sqrt ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H)) / (2 * p.E * (p.D + p.G))
theorem lin3Y2Minus_def (p : ProlLin3Params) : lin3Y2Minus p = (p.C * p.G + p.E * p.H -
    Real.sqrt ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H)) /
    (2 * p.E * (p.D + p.G)) := by rfl

/-- First disease-free equilibrium `E₁ = (0, Ȳ₂^+, (G Ȳ₂^+ - H) / D)`. -/
noncomputable def prolLin3E1 (p : ProlLin3Params) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 0 (lin3Y2Plus p) ((p.G * lin3Y2Plus p - p.H) / p.D)
theorem prolLin3E1_def : prolLin3E1 = fun p : ProlLin3Params ↦
    mkVec3 0 (lin3Y2Plus p) ((p.G * lin3Y2Plus p - p.H) / p.D) := by rfl
@[simp] theorem prolLin3E1_apply (p : ProlLin3Params) :
    prolLin3E1 p = mkVec3 0 (lin3Y2Plus p) ((p.G * lin3Y2Plus p - p.H) / p.D) := by rfl

/-- Second disease-free equilibrium `E₂ = (0, Ȳ₂^-, (G Ȳ₂^- - H) / D)`. -/
noncomputable def prolLin3E2 (p : ProlLin3Params) : EuclideanSpace ℝ (Fin 3) :=
  mkVec3 0 (lin3Y2Minus p) ((p.G * lin3Y2Minus p - p.H) / p.D)
theorem prolLin3E2_def : prolLin3E2 = fun p : ProlLin3Params ↦
    mkVec3 0 (lin3Y2Minus p) ((p.G * lin3Y2Minus p - p.H) / p.D) := by rfl
@[simp] theorem prolLin3E2_apply (p : ProlLin3Params) :
    prolLin3E2 p = mkVec3 0 (lin3Y2Minus p) ((p.G * lin3Y2Minus p - p.H) / p.D) := by rfl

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

private lemma homoProlLin3Field_diseaseFree_eq_zero_iff (p : ProlLin3Params) (hEF : p.E = p.F)
    (Y2 Y3 : ℝ) : homoProlLin3Field p (mkVec3 0 Y2 Y3) = 0 ↔
    p.D ≤ lin3DTilde p ∧ (mkVec3 0 Y2 Y3 = prolLin3E1 p ∨ mkVec3 0 Y2 Y3 = prolLin3E2 p) := by
  have hD := p.D_pos; have hE := p.E_pos; have hC := p.C_pos; have hH := p.H_pos
  have ha : 0 < p.E * (p.D + p.G) := mul_pos hE (add_pos hD p.G_pos)
  have hdid : (p.C * p.G + p.E * p.H) ^ 2 - 4 * (p.E * (p.D + p.G)) * (p.C * p.H) =
      (p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H := by ring
  rw [← mkVec3_zero, homoProlLin3Field_apply, mkVec3_inj]
  simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, zero_mul, mul_zero,
    zero_add, add_zero, true_and]
  have hY3_iff : p.D * Y3 - p.G * Y2 + p.H = 0 ↔ Y3 = (p.G * Y2 - p.H) / p.D :=
    ⟨fun h ↦ (eq_div_iff hD.ne').mpr (by linarith),
      fun h ↦ by rw [h, mul_div_cancel₀ _ hD.ne']; ring⟩
  rw [hY3_iff]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hDle, hOr⟩ ↦ ?_⟩
  · rw [h1, ← hEF, show -p.C * ((p.G * Y2 - p.H) / p.D) + p.E * Y2 * ((p.G * Y2 - p.H) / p.D) +
        p.E * Y2 ^ 2 = p.D⁻¹ * (p.E * (p.D + p.G) * Y2 ^ 2 - (p.C * p.G + p.E * p.H) * Y2 +
        p.C * p.H) by field_simp [hD.ne']; ring,
      mul_eq_zero, inv_eq_zero, or_iff_right hD.ne', quad_roots_iff _ _ _ _ ha, hdid,
      show 2 * (p.E * (p.D + p.G)) = 2 * p.E * (p.D + p.G) by ring,
      ← lin3Y2Plus_def, ← lin3Y2Minus_def] at h2
    refine ⟨(le_div_iff₀ (by positivity : 0 < 4 * p.C * p.E * p.H)).mpr (by linarith [h2.1]), ?_⟩
    rcases h2.2 with rfl | rfl <;> [exact .inl (by simp [h1]); exact .inr (by simp [h1])]
  · have hdisc : 0 ≤ (p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H := by
      rw [lin3DTilde_def, le_div_iff₀ (by positivity : 0 < 4 * p.C * p.E * p.H)] at hDle; linarith
    have hOr' : Y2 = lin3Y2Plus p ∨ Y2 = lin3Y2Minus p := by
      rcases hOr with hE | hE <;>
        simp only [prolLin3E1_apply, prolLin3E2_apply, mkVec3_inj] at hE <;> tauto
    have hq := (quad_roots_iff (p.E * (p.D + p.G)) (p.C * p.G + p.E * p.H) (p.C * p.H) Y2 ha).mpr
      ⟨by linarith, by rw [hdid, show 2 * (p.E * (p.D + p.G)) = 2 * p.E * (p.D + p.G) by ring,
        ← lin3Y2Plus_def, ← lin3Y2Minus_def]; exact hOr'⟩
    have hY3 : Y3 = (p.G * Y2 - p.H) / p.D := by
      rcases hOr with hE | hE <;>
        simp only [prolLin3E1_apply, prolLin3E2_apply, mkVec3_inj] at hE <;> rw [hE.2.2, hE.2.1]
    refine ⟨hY3, ?_⟩; rw [hY3, ← hEF]; field_simp [hD.ne']; linear_combination hq

private lemma sub_mul_sqrt_pos {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hac : u < a * c) (hd : b * (4 * c * u) ≤ (a * c - u) ^ 2) :
    0 < a * (a * c - u) - 2 * b * u - a * Real.sqrt ((a * c - u) ^ 2 - 4 * b * c * u) := by
  set X := a * c - u; have hX : 0 < X := sub_pos.mpr hac
  have hAX : 0 < a * X - 2 * b * u := by
    have h1 : 2 * b * u ≤ X ^ 2 / (2 * c) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : X ^ 2 / (2 * c) < a * X := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos ha hu]
    linarith
  refine sub_pos.mpr ?_
  rw [← abs_of_nonneg (mul_nonneg ha.le (Real.sqrt_nonneg _)), ← abs_of_pos hAX, ← sq_lt_sq,
    mul_pow, Real.sq_sqrt (by linarith)]
  have hpos : 0 < 4 * b * u ^ 2 * (a + b) := by positivity
  have hid : (a * X - 2 * b * u) ^ 2 =
      a ^ 2 * (X ^ 2 - 4 * b * c * u) + 4 * b * u ^ 2 * (a + b) := by dsimp [X]; ring
  linarith

/-- Under `D ≤ D̃` and `E / C * H < G`, both `E₁` and `E₂` have strictly positive `Y₂, Y₃`. -/
theorem prolLin3E1_E2_pos_of_admissible (p : ProlLin3Params)
    (hD : p.D ≤ lin3DTilde p) (hG : p.E / p.C * p.H < p.G) :
    0 < prolLin3E1 p 1 ∧ 0 < prolLin3E1 p 2 ∧ 0 < prolLin3E2 p 1 ∧ 0 < prolLin3E2 p 2 := by
  have hC := p.C_pos; have hD' := p.D_pos; have hE := p.E_pos; have hG' := p.G_pos; have hH :=
    p.H_pos
  have hCG : p.E * p.H < p.G * p.C := by rw [div_mul_eq_mul_div, div_lt_iff₀ hC] at hG; linarith
  rw [lin3DTilde_def, le_div_iff₀ (by positivity : 0 < 4 * p.C * p.E * p.H)] at hD
  have hsub := sub_mul_sqrt_pos hG' hD' hC (mul_pos hE hH) hCG (by linarith)
  have hden : 0 < 2 * p.E * (p.D + p.G) := by positivity
  have hE2_2 : 0 < prolLin3E2 p 2 := by
    simp only [prolLin3E2_apply, mkVec3_apply_two, lin3Y2Minus_def]
    rw [div_pos_iff_of_pos_right hD', show p.G * ((p.C * p.G + p.E * p.H -
      Real.sqrt ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H)) /
      (2 * p.E * (p.D + p.G))) - p.H = (p.G * (p.G * p.C - p.E * p.H) - 2 * p.D * (p.E * p.H) -
      p.G * Real.sqrt ((p.G * p.C - p.E * p.H) ^ 2 - 4 * p.D * p.C * (p.E * p.H))) /
      (2 * p.E * (p.D + p.G)) by field_simp [hden.ne']; ring]
    exact div_pos hsub hden
  have hY2_le : lin3Y2Minus p ≤ lin3Y2Plus p := by
    have hs := Real.sqrt_nonneg ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H)
    rw [lin3Y2Minus_def, lin3Y2Plus_def]; exact div_le_div_of_nonneg_right (by linarith) hden.le
  simp only [prolLin3E1_apply, prolLin3E2_apply, mkVec3_apply_one, mkVec3_apply_two] at hE2_2 ⊢
  rw [div_pos_iff_of_pos_right hD'] at hE2_2
  exact ⟨by nlinarith, div_pos (by nlinarith) hD', by nlinarith, div_pos hE2_2 hD'⟩

/-- Disease-free equilibrium classification under `E = F` on `0 ≤ Y₃`. -/
theorem homoProlLin3Field_diseaseFree_iff (p : ProlLin3Params) (hEF : p.E = p.F)
    {Y2 Y3 : ℝ} (hY3 : 0 ≤ Y3) :
    homoProlLin3Field p (mkVec3 0 Y2 Y3) = 0 ↔ p.D ≤ lin3DTilde p ∧ p.E / p.C * p.H < p.G ∧
      (mkVec3 0 Y2 Y3 = prolLin3E1 p ∨ mkVec3 0 Y2 Y3 = prolLin3E2 p) := by
  refine ⟨fun h ↦ ?_, fun ⟨hD, _, hOr⟩ ↦
    (homoProlLin3Field_diseaseFree_eq_zero_iff p hEF Y2 Y3).mpr ⟨hD, hOr⟩⟩
  obtain ⟨hD, hOr⟩ := (homoProlLin3Field_diseaseFree_eq_zero_iff p hEF Y2 Y3).mp h
  rw [← mkVec3_zero, homoProlLin3Field_apply, mkVec3_inj] at h
  simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two, zero_mul, mul_zero,
    zero_add, add_zero, true_and] at h
  have hGY2 : 0 ≤ p.G * Y2 - p.H := by linarith [h.1, mul_nonneg p.D_pos.le hY3]
  have hY2_pos : 0 < Y2 := by nlinarith [p.G_pos, p.H_pos]
  have hid : (p.E * Y2 - p.C) * (p.G * Y2 - p.H) + p.D * p.E * Y2 ^ 2 = 0 := by
    have h2 : -p.C * Y3 + p.E * Y2 * Y3 + p.E * Y2 ^ 2 = 0 := hEF ▸ h.2
    linear_combination p.D * h2 - (p.E * Y2 - p.C) * h.1
  have hDEY2 : 0 < p.D * p.E * Y2 ^ 2 := mul_pos (mul_pos p.D_pos p.E_pos) (sq_pos_of_pos hY2_pos)
  have hlt1 : p.E * Y2 < p.C := by nlinarith
  have hlt2 : p.H < p.G * Y2 := by nlinarith
  have hEH : p.E * p.H < p.G * p.C := calc
    p.E * p.H < p.E * (p.G * Y2) := mul_lt_mul_of_pos_left hlt2 p.E_pos
    _ = p.G * (p.E * Y2) := by ring
    _ < p.G * p.C := mul_lt_mul_of_pos_left hlt1 p.G_pos
  exact ⟨hD, by rw [div_mul_eq_mul_div, div_lt_iff₀ p.C_pos]; linarith, hOr⟩

/-- Nonnegative octant admissibility (`\eqref{E1E2Pos}`) for disease-free equilibria `E₁, E₂`. -/
theorem prolLin3E1_E2_mem_nonnegOctant_iff (p : ProlLin3Params) (hEF : p.E = p.F) :
    ((homoProlLin3Field p (prolLin3E1 p) = 0 ∧ prolLin3E1 p ∈ ODE.nonnegOrthant (Fin 3)) ∧
     (homoProlLin3Field p (prolLin3E2 p) = 0 ∧ prolLin3E2 p ∈ ODE.nonnegOrthant (Fin 3))) ↔
      p.D ≤ lin3DTilde p ∧ p.E / p.C * p.H < p.G := by
  refine ⟨fun ⟨⟨h1, hm1⟩, _⟩ ↦ ?_, fun ⟨hD, hG⟩ ↦ ?_⟩
  · simp only [prolLin3E1_apply, mem_nonnegOrthant_mkVec3_iff, le_rfl, true_and] at hm1
    exact ⟨((homoProlLin3Field_diseaseFree_iff p hEF hm1.2).mp h1).1,
      ((homoProlLin3Field_diseaseFree_iff p hEF hm1.2).mp h1).2.1⟩
  · obtain ⟨h11, h12, h21, h22⟩ := prolLin3E1_E2_pos_of_admissible p hD hG
    simp only [prolLin3E1_apply, prolLin3E2_apply, mkVec3_apply_one, mkVec3_apply_two]
      at h11 h12 h21 h22
    exact ⟨⟨(homoProlLin3Field_diseaseFree_eq_zero_iff p hEF _ _).mpr ⟨hD, .inl rfl⟩,
        by simp [h11.le, h12.le]⟩,
      ⟨(homoProlLin3Field_diseaseFree_eq_zero_iff p hEF _ _).mpr ⟨hD, .inr rfl⟩,
        by simp [h21.le, h22.le]⟩⟩

/-! ### 4. Coexistence Equilibria `E₃, E₄`, Eq. (726) Erratum, and Correspondence -/

/-- Coexistence discriminant threshold `B̃ := (A * C - E)^2 / (4 * C * E)`. -/
noncomputable def lin3BTilde (p : ProlLin3Params) : ℝ := (p.A * p.C - p.E) ^ 2 / (4 * p.C * p.E)
theorem lin3BTilde_def (p : ProlLin3Params) :
    lin3BTilde p = (p.A * p.C - p.E) ^ 2 / (4 * p.C * p.E) := by rfl

/-- Exact equality `lin3BTilde p = nonlinBTilde (toProlNonlinParamsOfLin3 p)`. -/
theorem lin3BTilde_eq_nonlinBTilde (p : ProlLin3Params) :
    lin3BTilde p = nonlinBTilde (toProlNonlinParamsOfLin3 p) := by
  rw [lin3BTilde_def, nonlinBTilde_def]; simp; field_simp [p.C_pos.ne']

/-- Upper `D` threshold `D^*_+` in three-population parameters. -/
noncomputable def lin3DStarPlus (p : ProlLin3Params) : ℝ := (p.G - p.A * p.H) / (2 * p.E) *
  (p.A * p.C - p.E + Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) + p.B * p.H
theorem lin3DStarPlus_def (p : ProlLin3Params) : lin3DStarPlus p = (p.G - p.A * p.H) / (2 * p.E) *
    (p.A * p.C - p.E + Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) +
    p.B * p.H := by rfl

/-- Lower `D` threshold `D^*_-` in three-population parameters. -/
noncomputable def lin3DStarMinus (p : ProlLin3Params) : ℝ := (p.G - p.A * p.H) / (2 * p.E) *
  (p.A * p.C - p.E - Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) + p.B * p.H
theorem lin3DStarMinus_def (p : ProlLin3Params) : lin3DStarMinus p = (p.G - p.A * p.H) /
    (2 * p.E) * (p.A * p.C - p.E - Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) +
    p.B * p.H := by rfl

/-- Repaired upper passive-immune coexistence coordinate `Ȳ₃^+` (restoring `A`). -/
noncomputable def lin3Y3Plus (p : ProlLin3Params) : ℝ := (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B) +
  p.A * Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) / (2 * p.B * p.E * (p.A + p.B))
theorem lin3Y3Plus_def (p : ProlLin3Params) : lin3Y3Plus p = (p.A ^ 2 * p.C - p.E * (p.A +
    2 * p.B) + p.A * Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) /
    (2 * p.B * p.E * (p.A + p.B)) := by rfl

/-- Repaired lower passive-immune coexistence coordinate `Ȳ₃^-` (restoring `A`). -/
noncomputable def lin3Y3Minus (p : ProlLin3Params) : ℝ := (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B) -
  p.A * Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) / (2 * p.B * p.E * (p.A + p.B))
theorem lin3Y3Minus_def (p : ProlLin3Params) : lin3Y3Minus p = (p.A ^ 2 * p.C - p.E * (p.A +
    2 * p.B) - p.A * Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) /
    (2 * p.B * p.E * (p.A + p.B)) := by rfl

/-- Repaired coexistence equilibrium `E₃`. -/
noncomputable def prolLin3E3 (p : ProlLin3Params) : EuclideanSpace ℝ (Fin 3) := mkVec3
  ((p.A * p.D - p.B * p.G) / (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3Plus p + 1)))
  ((1 + p.B * lin3Y3Plus p) / p.A) (lin3Y3Plus p)
theorem prolLin3E3_def : prolLin3E3 = fun p : ProlLin3Params ↦ mkVec3 ((p.A * p.D - p.B * p.G) /
    (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3Plus p + 1)))
    ((1 + p.B * lin3Y3Plus p) / p.A) (lin3Y3Plus p) := by rfl
@[simp] theorem prolLin3E3_apply (p) : prolLin3E3 p = mkVec3 ((p.A * p.D - p.B * p.G) /
    (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3Plus p + 1)))
    ((1 + p.B * lin3Y3Plus p) / p.A) (lin3Y3Plus p) := by rfl

/-- Repaired coexistence equilibrium `E₄`. -/
noncomputable def prolLin3E4 (p : ProlLin3Params) : EuclideanSpace ℝ (Fin 3) := mkVec3
  ((p.A * p.D - p.B * p.G) / (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3Minus p + 1)))
  ((1 + p.B * lin3Y3Minus p) / p.A) (lin3Y3Minus p)
theorem prolLin3E4_def : prolLin3E4 = fun p : ProlLin3Params ↦ mkVec3 ((p.A * p.D - p.B * p.G) /
    (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3Minus p + 1)))
    ((1 + p.B * lin3Y3Minus p) / p.A) (lin3Y3Minus p) := by rfl
@[simp] theorem prolLin3E4_apply (p) : prolLin3E4 p = mkVec3 ((p.A * p.D - p.B * p.G) /
    (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3Minus p + 1)))
    ((1 + p.B * lin3Y3Minus p) / p.A) (lin3Y3Minus p) := by rfl

/-- Printed (buggy) formula `Ȳ₃^+` (`Manuscript.tex:726`) omitting `A` before `Real.sqrt`. -/
noncomputable def lin3Y3PlusPrinted (p : ProlLin3Params) : ℝ :=
  (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B) +
    Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) / (2 * p.B * p.E * (p.A + p.B))
theorem lin3Y3PlusPrinted_def (p : ProlLin3Params) : lin3Y3PlusPrinted p = (p.A ^ 2 * p.C - p.E *
    (p.A + 2 * p.B) + Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)) /
    (2 * p.B * p.E * (p.A + p.B)) := by rfl

/-- Printed (buggy) equilibrium `E₃` (`Manuscript.tex:726`) omitting `A` before `Real.sqrt`. -/
noncomputable def prolLin3E3Printed (p : ProlLin3Params) : EuclideanSpace ℝ (Fin 3) := mkVec3
  ((p.A * p.D - p.B * p.G) / (p.A * p.B) +
    (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3PlusPrinted p + 1)))
  ((1 + p.B * lin3Y3PlusPrinted p) / p.A) (lin3Y3PlusPrinted p)
theorem prolLin3E3Printed_def : prolLin3E3Printed = fun p : ProlLin3Params ↦ mkVec3
    ((p.A * p.D - p.B * p.G) / (p.A * p.B) +
      (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3PlusPrinted p + 1)))
    ((1 + p.B * lin3Y3PlusPrinted p) / p.A) (lin3Y3PlusPrinted p) := by rfl
@[simp] theorem prolLin3E3Printed_apply (p) : prolLin3E3Printed p = mkVec3
    ((p.A * p.D - p.B * p.G) / (p.A * p.B) +
      (p.B * p.H - p.D) / (p.B * (p.B * lin3Y3PlusPrinted p + 1)))
    ((1 + p.B * lin3Y3PlusPrinted p) / p.A) (lin3Y3PlusPrinted p) := by rfl

private lemma lin3Y3_roots_iff (p : ProlLin3Params) (Y3 : ℝ) :
    p.B * p.E * (p.A + p.B) * Y3 ^ 2 - (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B)) * Y3 + p.E = 0 ↔
      p.B ≤ lin3BTilde p ∧ (Y3 = lin3Y3Plus p ∨ Y3 = lin3Y3Minus p) := by
  have hA := p.A_pos; have hB := p.B_pos; have hC := p.C_pos; have hE := p.E_pos
  rw [quad_roots_iff _ _ _ _ (mul_pos (mul_pos hB hE) (add_pos hA hB)),
    show (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B)) ^ 2 - 4 * (p.B * p.E * (p.A + p.B)) * p.E =
      p.A ^ 2 * ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E) by ring,
    Real.sqrt_mul (sq_nonneg p.A), Real.sqrt_sq hA.le,
    show 2 * (p.B * p.E * (p.A + p.B)) = 2 * p.B * p.E * (p.A + p.B) by ring,
    ← lin3Y3Plus_def, ← lin3Y3Minus_def, lin3BTilde_def,
    le_div_iff₀ (by positivity : 0 < 4 * p.C * p.E)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [sq_pos_of_pos hA], h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_nonneg (sq_nonneg p.A) (by linarith), h2⟩⟩

private lemma lin3Y3_pos_of_admissible (p : ProlLin3Params)
    (hB : p.B ≤ lin3BTilde p) (hA : p.E / p.C < p.A) :
    0 < lin3Y3Minus p ∧ lin3Y3Minus p ≤ lin3Y3Plus p := by
  have hA' := p.A_pos; have hB' := p.B_pos; have hC := p.C_pos; have hE := p.E_pos
  have hAC : p.E < p.A * p.C := (div_lt_iff₀ hC).mp hA
  rw [lin3BTilde_def, le_div_iff₀ (by positivity : 0 < 4 * p.C * p.E)] at hB
  have hsub := sub_mul_sqrt_pos hA' hB' hC hE hAC (by linarith)
  have hden : 0 < 2 * p.B * p.E * (p.A + p.B) := by positivity
  have hle : lin3Y3Minus p ≤ lin3Y3Plus p := by
    have hs := mul_nonneg hA'.le (Real.sqrt_nonneg ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E))
    rw [lin3Y3Minus_def, lin3Y3Plus_def]; exact div_le_div_of_nonneg_right (by linarith) hden.le
  refine ⟨?_, hle⟩
  rw [lin3Y3Minus_def, show p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B) -
    p.A * Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E) = p.A * (p.A * p.C - p.E) -
    2 * p.B * p.E - p.A * Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E) by ring]
  exact div_pos hsub hden

private lemma lin3A_gt_of_coex_eq (p : ProlLin3Params) {Y2 Y3 : ℝ} (hY3 : 0 ≤ Y3)
    (hY2 : Y2 = (1 + p.B * Y3) / p.A) (hc2 : -p.C * Y3 + p.E * Y2 * Y3 + p.E * Y2 ^ 2 = 0) :
    p.E / p.C < p.A := by
  have hAY2 : p.A * Y2 = 1 + p.B * Y3 := by rw [hY2, mul_div_cancel₀ _ p.A_pos.ne']
  have hY2_pos : 0 < Y2 := by nlinarith [p.A_pos, p.B_pos]
  have hEY2 : 0 < p.E * Y2 ^ 2 := mul_pos p.E_pos (sq_pos_of_pos hY2_pos)
  have hprod : (p.E * Y2 - p.C) * Y3 + p.E * Y2 ^ 2 = 0 := by linear_combination hc2
  have hY3_pos : 0 < Y3 := by
    by_contra hle; push Not at hle
    have h0 : Y3 = 0 := le_antisymm hle hY3
    rw [h0, mul_zero, zero_add] at hprod; linarith
  have hlt1 : p.E * Y2 < p.C := by nlinarith
  have hlt2 : 1 < p.A * Y2 := by nlinarith [p.B_pos]
  have hEC : p.E < p.A * p.C := calc
    p.E < p.E * (p.A * Y2) := lt_mul_of_one_lt_right p.E_pos hlt2
    _ = p.A * (p.E * Y2) := by ring
    _ < p.A * p.C := mul_lt_mul_of_pos_left hlt1 p.A_pos
  exact (div_lt_iff₀ p.C_pos).mpr hEC

private lemma lin3_coex_quad_of_eq (p : ProlLin3Params) {Y3 : ℝ} (h : -p.C * Y3 +
    p.E * ((1 + p.B * Y3) / p.A) * Y3 + p.E * ((1 + p.B * Y3) / p.A) ^ 2 = 0) :
    p.B * p.E * (p.A + p.B) * Y3 ^ 2 - (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B)) * Y3 + p.E = 0 := by
  have hmul := congrArg (· * p.A ^ 2) h; simp only [zero_mul] at hmul
  have hid : (-p.C * Y3 + p.E * ((1 + p.B * Y3) / p.A) * Y3 +
      p.E * ((1 + p.B * Y3) / p.A) ^ 2) * p.A ^ 2 = p.B * p.E * (p.A + p.B) * Y3 ^ 2 -
      (p.A ^ 2 * p.C - p.E * (p.A + 2 * p.B)) * Y3 + p.E := by field_simp [p.A_pos.ne']; ring
  linarith

private lemma homoProlLin3Field_coexistence_eq_zero_of_root (p : ProlLin3Params) (hEF : p.E = p.F)
    (hB : p.B ≤ lin3BTilde p) (hA : p.E / p.C < p.A) {Y3 : ℝ}
    (hroot : Y3 = lin3Y3Plus p ∨ Y3 = lin3Y3Minus p) :
    homoProlLin3Field p (mkVec3 ((p.A * p.D - p.B * p.G) / (p.A * p.B) +
      (p.B * p.H - p.D) / (p.B * (p.B * Y3 + 1))) ((1 + p.B * Y3) / p.A) Y3) = 0 := by
  have hA' := p.A_pos; have hB' := p.B_pos; have hy := lin3Y3_pos_of_admissible p hB hA
  have hY3_pos : 0 < Y3 := by rcases hroot with rfl | rfl <;> linarith [hy.1, hy.2]
  have h1BY3 : p.B * Y3 + 1 ≠ 0 := by positivity
  have hq := (lin3Y3_roots_iff p Y3).mpr ⟨hB, hroot⟩
  rw [← mkVec3_zero, homoProlLin3Field_apply, mkVec3_inj]
  simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hA'.ne', hB'.ne', h1BY3]; ring
  · field_simp [hA'.ne', hB'.ne', h1BY3]; ring
  · rw [← hEF]; field_simp [hA'.ne']; linear_combination hq

/-- **Erratum (`Manuscript.tex:726`)**: concrete positive `ProlLin3Params` with `E = F`,
`B < B̃`, and `E / C < A` where `prolLin3E3Printed p` fails to vanish (coordinate 2 is strictly
nonzero), while repaired `prolLin3E3 p` and `prolLin3E4 p` vanish. -/
theorem erratum_eq726_counterexample :
    let p : ProlLin3Params := ⟨2, 3 / 16, 1, 1, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    p.E = p.F ∧ p.B < lin3BTilde p ∧ p.E / p.C < p.A ∧
      homoProlLin3Field p (prolLin3E3Printed p) 2 ≠ 0 ∧
      homoProlLin3Field p (prolLin3E3Printed p) ≠ 0 ∧
      homoProlLin3Field p (prolLin3E3 p) = 0 ∧ homoProlLin3Field p (prolLin3E4 p) = 0 := by
  intro p
  have hB : p.B < lin3BTilde p := by rw [lin3BTilde_def]; norm_num [p]
  have hA : p.E / p.C < p.A := by norm_num [p]
  have hsqrt : Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E) = 1 / 2 := by
    rw [show (p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E = (1 / 2 : ℝ) ^ 2 by
      dsimp [p]; norm_num, Real.sqrt_sq (by norm_num)]
  have hprinted : lin3Y3PlusPrinted p = 272 / 105 := by
    rw [lin3Y3PlusPrinted_def, hsqrt]; dsimp [p]; norm_num
  have hc2 : homoProlLin3Field p (prolLin3E3Printed p) 2 ≠ 0 := by
    simp only [prolLin3E3Printed_apply, homoProlLin3Field_apply, mkVec3_apply_one,
      mkVec3_apply_two, hprinted]; dsimp [p]; norm_num
  exact ⟨rfl, hB, hA, hc2, fun h ↦ hc2 (by rw [h]; rfl),
    homoProlLin3Field_coexistence_eq_zero_of_root p rfl hB.le hA (.inl rfl),
    homoProlLin3Field_coexistence_eq_zero_of_root p rfl hB.le hA (.inr rfl)⟩

/-- Coexistence equilibrium classification under `E = F` for `Y₁ ≠ 0`, `0 ≤ Y₃`. -/
theorem homoProlLin3Field_coexistence_iff (p : ProlLin3Params) (hEF : p.E = p.F)
    {Y1 Y2 Y3 : ℝ} (hY1 : Y1 ≠ 0) (hY3 : 0 ≤ Y3) :
    homoProlLin3Field p (mkVec3 Y1 Y2 Y3) = 0 ↔ p.B ≤ lin3BTilde p ∧ p.E / p.C < p.A ∧
      (mkVec3 Y1 Y2 Y3 = prolLin3E3 p ∨ mkVec3 Y1 Y2 Y3 = prolLin3E4 p) := by
  have hA := p.A_pos; have hB := p.B_pos
  refine ⟨fun h ↦ ?_, fun ⟨hB_le, hA_gt, hOr⟩ ↦ ?_⟩
  · rw [← mkVec3_zero, homoProlLin3Field_apply, mkVec3_inj] at h
    simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two] at h
    rcases h with ⟨h0, h1, h2⟩
    have hY2_eq : Y2 = (1 + p.B * Y3) / p.A := by
      have hfac : Y1 * (1 + p.B * Y3 - p.A * Y2) = 0 := by linear_combination h0
      exact (eq_div_iff hA.ne').mpr (by linarith [(mul_eq_zero.mp hfac).resolve_left hY1])
    have hA_gt := lin3A_gt_of_coex_eq p hY3 hY2_eq (hEF ▸ h2)
    obtain ⟨hB_le, hY3_or⟩ := (lin3Y3_roots_iff p Y3).mp
      (lin3_coex_quad_of_eq p (by rwa [hY2_eq, ← hEF] at h2))
    have hy := lin3Y3_pos_of_admissible p hB_le hA_gt
    have hY3_pos : 0 < Y3 := by rcases hY3_or with rfl | rfl <;> linarith [hy.1, hy.2]
    have h1' : p.A * Y1 * (1 + p.B * Y3) = p.A * p.D * Y3 - p.G * (1 + p.B * Y3) + p.A * p.H := by
      rw [hY2_eq] at h1; field_simp [hA.ne'] at h1; linarith
    have hY1_eq : Y1 = (p.A * p.D - p.B * p.G) / (p.A * p.B) +
        (p.B * p.H - p.D) / (p.B * (p.B * Y3 + 1)) := by
      rw [div_add_div _ _ (mul_pos hA hB).ne' (mul_pos hB (by positivity)).ne',
        eq_div_iff (mul_pos (mul_pos hA hB) (mul_pos hB (by positivity))).ne']
      linear_combination p.B ^ 2 * h1'
    refine ⟨hB_le, hA_gt, ?_⟩
    rcases hY3_or with rfl | rfl <;> [exact .inl (by simp [hY1_eq, hY2_eq]);
      exact .inr (by simp [hY1_eq, hY2_eq])]
  · rcases hOr with hE' | hE' <;> rw [hE'] <;>
      exact homoProlLin3Field_coexistence_eq_zero_of_root p hEF hB_le hA_gt (by tauto)

/-- Positivity of `(Y₂, Y₃)` at both coexistence equilibria `E₃` and `E₄` (`\eqref{E3E4Pos}`). -/
theorem prolLin3E3_E4_Y2_Y3_pos_iff (p : ProlLin3Params) (hEF : p.E = p.F) :
    ((homoProlLin3Field p (prolLin3E3 p) = 0 ∧ 0 < prolLin3E3 p 1 ∧ 0 < prolLin3E3 p 2) ∧
     (homoProlLin3Field p (prolLin3E4 p) = 0 ∧ 0 < prolLin3E4 p 1 ∧ 0 < prolLin3E4 p 2)) ↔
      p.B ≤ lin3BTilde p ∧ p.E / p.C < p.A := by
  have hA := p.A_pos; have hB := p.B_pos
  refine ⟨fun ⟨⟨h3, _, h3_2⟩, _⟩ ↦ ?_, fun ⟨hB_le, hA_gt⟩ ↦ ?_⟩
  · have hc2 : -p.C * lin3Y3Plus p + p.E * ((1 + p.B * lin3Y3Plus p) / p.A) * lin3Y3Plus p +
        p.E * ((1 + p.B * lin3Y3Plus p) / p.A) ^ 2 = 0 := by
      have := congrArg (· 2) h3; simpa [hEF] using this
    obtain ⟨hB_le, _⟩ := (lin3Y3_roots_iff p (lin3Y3Plus p)).mp (lin3_coex_quad_of_eq p hc2)
    simp only [prolLin3E3_apply, mkVec3_apply_two] at h3_2
    exact ⟨hB_le, lin3A_gt_of_coex_eq p h3_2.le rfl hc2⟩
  · obtain ⟨hYm, hle⟩ := lin3Y3_pos_of_admissible p hB_le hA_gt
    have hYp : 0 < lin3Y3Plus p := hYm.trans_le hle
    exact ⟨⟨homoProlLin3Field_coexistence_eq_zero_of_root p hEF hB_le hA_gt (.inl rfl),
        by simp only [prolLin3E3_apply, mkVec3_apply_one]; positivity, by simp [hYp]⟩,
      ⟨homoProlLin3Field_coexistence_eq_zero_of_root p hEF hB_le hA_gt (.inr rfl),
        by simp only [prolLin3E4_apply, mkVec3_apply_one]; positivity, by simp [hYm]⟩⟩

private lemma sqrt_scale_disc (a b c u : ℝ) (hc : 0 < c) :
    Real.sqrt ((a * c - u) ^ 2 - 4 * b * c * u) =
      c * Real.sqrt ((a - u / c) ^ 2 - 4 * b * (u / c)) := by
  rw [show (a * c - u) ^ 2 - 4 * b * c * u = c ^ 2 * ((a - u / c) ^ 2 - 4 * b * (u / c)) by
    field_simp [hc.ne'], Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- Exact equality `lin3DStarPlus p = nonlinDStarPlus (toProlNonlinParamsOfLin3 p)`. -/
theorem lin3DStarPlus_eq_nonlinDStarPlus (p : ProlLin3Params) :
    lin3DStarPlus p = nonlinDStarPlus (toProlNonlinParamsOfLin3 p) := by
  rw [lin3DStarPlus_def, nonlinDStarPlus_def, sqrt_scale_disc p.A p.B p.C p.E p.C_pos]
  simp only [toProlNonlinParamsOfLin3_A, toProlNonlinParamsOfLin3_B, toProlNonlinParamsOfLin3_G,
    toProlNonlinParamsOfLin3_H, toProlNonlinParamsOfLin3_P]; field_simp [p.C_pos.ne', p.E_pos.ne']

/-- Exact equality `lin3DStarMinus p = nonlinDStarMinus (toProlNonlinParamsOfLin3 p)`. -/
theorem lin3DStarMinus_eq_nonlinDStarMinus (p : ProlLin3Params) :
    lin3DStarMinus p = nonlinDStarMinus (toProlNonlinParamsOfLin3 p) := by
  rw [lin3DStarMinus_def, nonlinDStarMinus_def, sqrt_scale_disc p.A p.B p.C p.E p.C_pos]
  simp only [toProlNonlinParamsOfLin3_A, toProlNonlinParamsOfLin3_B, toProlNonlinParamsOfLin3_G,
    toProlNonlinParamsOfLin3_H, toProlNonlinParamsOfLin3_P]; field_simp [p.C_pos.ne', p.E_pos.ne']

/-- Exact correspondence of `(Y₁, Y₂ + Y₃)` between `prolLin3E1, prolLin3E2` and
`prolNonlinE1, prolNonlinE2`. -/
theorem prolLin3E1_E2_correspondence (p : ProlLin3Params) :
    let q := toProlNonlinParamsOfLin3 p
    prolLin3E1 p 0 = (prolNonlinE1 q).1 ∧ prolLin3E1 p 1 + prolLin3E1 p 2 = (prolNonlinE1 q).2 ∧
    prolLin3E2 p 0 = (prolNonlinE2 q).1 ∧ prolLin3E2 p 1 + prolLin3E2 p 2 = (prolNonlinE2 q).2 := by
  intro q; have hC := p.C_pos.ne'; have hD := p.D_pos.ne'; have hE := p.E_pos.ne'
  have hDG := (add_pos p.D_pos p.G_pos).ne'
  have hsqrt : Real.sqrt ((p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H) =
      p.C * Real.sqrt ((p.G - p.H * (p.E / p.C)) ^ 2 - 4 * p.H * p.D * (p.E / p.C)) := by
    rw [show (p.C * p.G - p.E * p.H) ^ 2 - 4 * p.C * p.D * p.E * p.H =
        (p.G * p.C - p.E * p.H) ^ 2 - 4 * p.D * p.C * (p.E * p.H) by ring,
      sqrt_scale_disc p.G p.D p.C (p.E * p.H) p.C_pos]; ring_nf
  refine ⟨by simp [q], ?_, by simp [q], ?_⟩ <;>
    · simp only [prolLin3E1_apply, prolLin3E2_apply, mkVec3_apply_one, mkVec3_apply_two,
        lin3Y2Plus_def, lin3Y2Minus_def, prolNonlinE1_snd, prolNonlinE2_snd, q,
        toProlNonlinParamsOfLin3_D, toProlNonlinParamsOfLin3_G, toProlNonlinParamsOfLin3_H,
        toProlNonlinParamsOfLin3_P, hsqrt]
      field_simp [hC, hD, hE, hDG]; ring

private lemma prolLin3E_zero_eq_nonlin_fst (p : ProlLin3Params) {Y3 YN : ℝ}
    (hYN_sum : (1 + p.B * Y3) / p.A + Y3 = YN)
    (hquad : p.B * p.E * YN ^ 2 - (p.A * p.C - p.E) * YN + p.C = 0) :
    let q := toProlNonlinParamsOfLin3 p
    (p.A * p.D - p.B * p.G) / (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * Y3 + 1)) =
      (q.D * q.P * YN ^ 2 + (q.H * q.P - q.G) * YN + q.H) / (q.A * YN) := by
  intro q; have hA := p.A_pos; have hB := p.B_pos; have hC := p.C_pos; have hE := p.E_pos
  have hAB : p.A + p.B ≠ 0 := (add_pos hA hB).ne'
  have hYN_ne : YN ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, mul_zero, mul_zero, sub_zero, zero_add] at hquad
    exact hC.ne' hquad
  have h1BYN : 1 + p.B * YN ≠ 0 := fun h0 ↦ by
    have hBYN : p.B * YN = -1 := by linarith
    have hmul := congrArg (p.B * ·) hquad
    rw [mul_zero, show p.B * (p.B * p.E * YN ^ 2 - (p.A * p.C - p.E) * YN + p.C) =
        p.E * (p.B * YN) ^ 2 - (p.A * p.C - p.E) * (p.B * YN) + p.B * p.C by ring, hBYN] at hmul
    exact (mul_pos hC (add_pos hA hB)).ne' (by linarith)
  have hY3 : Y3 = (p.A * YN - 1) / (p.A + p.B) := by
    field_simp [hA.ne', hAB] at hYN_sum ⊢; linarith
  have hBY3 : p.B * Y3 + 1 = p.A * (1 + p.B * YN) / (p.A + p.B) := by
    rw [hY3]; field_simp [hAB]; ring
  have hlhs : (p.A * p.D - p.B * p.G) / (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * Y3 + 1)) =
      ((p.A * p.D - p.B * p.G) * YN + (p.A + p.B) * p.H - p.D - p.G) / (p.A * (1 + p.B * YN)) := by
    rw [hBY3]; field_simp [hA.ne', hB.ne', hAB, h1BYN]; ring
  rw [hlhs, div_eq_div_iff (mul_ne_zero hA.ne' h1BYN) (mul_ne_zero q.A_pos.ne' hYN_ne)]
  simp only [q, toProlNonlinParamsOfLin3_A, toProlNonlinParamsOfLin3_D, toProlNonlinParamsOfLin3_G,
    toProlNonlinParamsOfLin3_H, toProlNonlinParamsOfLin3_P]
  have h1 : (p.D * (p.E / p.C) * YN ^ 2 + (p.H * (p.E / p.C) - p.G) * YN + p.H) *
      (p.A * (1 + p.B * YN)) = ((p.A * p.D - p.B * p.G) * YN + (p.A + p.B) * p.H - p.D - p.G) *
      (p.A * YN) + p.A * (p.D * YN + p.H) * (p.B * p.E * YN ^ 2 - (p.A * p.C - p.E) * YN +
      p.C) / p.C := by field_simp [hC.ne']; ring
  rw [hquad, mul_zero, zero_div, add_zero] at h1; exact h1.symm

/-- Exact correspondence of `(Y₁, Y₂ + Y₃)` between `prolLin3E3, prolLin3E4` and
`prolNonlinE3, prolNonlinE4` whenever `B ≤ B̃`. -/
theorem prolLin3E3_E4_correspondence (p : ProlLin3Params) (hpB : p.B ≤ lin3BTilde p) :
    let q := toProlNonlinParamsOfLin3 p
    prolLin3E3 p 0 = (prolNonlinE3 q).1 ∧ prolLin3E3 p 1 + prolLin3E3 p 2 = (prolNonlinE3 q).2 ∧
    prolLin3E4 p 0 = (prolNonlinE4 q).1 ∧ prolLin3E4 p 1 + prolLin3E4 p 2 = (prolNonlinE4 q).2 := by
  intro q; have hC' := p.C_pos; have hE' := p.E_pos
  have hA := p.A_pos.ne'; have hB := p.B_pos.ne'; have hC := hC'.ne'; have hE := hE'.ne'
  have hAB := (add_pos p.A_pos p.B_pos).ne'
  have hsumP : (1 + p.B * lin3Y3Plus p) / p.A + lin3Y3Plus p = prolNonlinYNPlus q := by
    simp only [lin3Y3Plus_def, prolNonlinYNPlus_def, q, toProlNonlinParamsOfLin3_A,
      toProlNonlinParamsOfLin3_B, toProlNonlinParamsOfLin3_P, sqrt_scale_disc p.A p.B p.C p.E hC']
    field_simp [hA, hB, hC, hE, hAB]; ring
  have hsumM : (1 + p.B * lin3Y3Minus p) / p.A + lin3Y3Minus p = prolNonlinYNMinus q := by
    simp only [lin3Y3Minus_def, prolNonlinYNMinus_def, q, toProlNonlinParamsOfLin3_A,
      toProlNonlinParamsOfLin3_B, toProlNonlinParamsOfLin3_P, sqrt_scale_disc p.A p.B p.C p.E hC']
    field_simp [hA, hB, hC, hE, hAB]; ring
  have hdisc : 0 ≤ (p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E := by
    rw [lin3BTilde_def, le_div_iff₀ (by positivity)] at hpB; linarith
  have hquad_iff : ∀ YN : ℝ, p.B * p.E * YN ^ 2 - (p.A * p.C - p.E) * YN + p.C = 0 ↔
      YN = prolNonlinYNPlus q ∨ YN = prolNonlinYNMinus q := fun YN ↦ by
    rw [quad_roots_iff (p.B * p.E) (p.A * p.C - p.E) p.C YN (mul_pos p.B_pos p.E_pos),
      show 4 * (p.B * p.E) * p.C = 4 * p.B * p.C * p.E by ring,
      show 2 * (p.B * p.E) = 2 * p.B * p.E by ring, and_iff_right hdisc]
    simp only [prolNonlinYNPlus_def, prolNonlinYNMinus_def, q, toProlNonlinParamsOfLin3_A,
      toProlNonlinParamsOfLin3_B, toProlNonlinParamsOfLin3_P, sqrt_scale_disc p.A p.B p.C p.E hC']
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;>
      · rw [h]; field_simp [hB, hC, hE]
  refine ⟨?_, by simp [hsumP], ?_, by simp [hsumM]⟩
  · simp only [prolLin3E3_apply, mkVec3_apply_zero, prolNonlinE3_fst]
    exact prolLin3E_zero_eq_nonlin_fst p hsumP ((hquad_iff _).mpr (.inl rfl))
  · simp only [prolLin3E4_apply, mkVec3_apply_zero, prolNonlinE4_fst]
    exact prolLin3E_zero_eq_nonlin_fst p hsumM ((hquad_iff _).mpr (.inr rfl))

/-- Exact `Y₁ ≥ 0` characterization for `E₃`: `0 ≤ prolLin3E3 p 0 ↔ lin3DStarMinus p ≤ D`. -/
theorem prolLin3E3_zero_nonneg_iff (p : ProlLin3Params)
    (hpA : p.E / p.C < p.A) (hpB : p.B ≤ lin3BTilde p) :
    0 ≤ prolLin3E3 p 0 ↔ lin3DStarMinus p ≤ p.D := by
  have hqB : (toProlNonlinParamsOfLin3 p).B ≤ nonlinBTilde _ := lin3BTilde_eq_nonlinBTilde p ▸ hpB
  rw [(prolLin3E3_E4_correspondence p hpB).1, prolNonlinE3_fst_nonneg_iff _ hpA hqB,
    ← lin3DStarMinus_eq_nonlinDStarMinus]; rfl

/-- Exact `Y₁ ≥ 0` characterization for `E₄`: `0 ≤ prolLin3E4 p 0 ↔ lin3DStarPlus p ≤ D`. -/
theorem prolLin3E4_zero_nonneg_iff (p : ProlLin3Params)
    (hpA : p.E / p.C < p.A) (hpB : p.B ≤ lin3BTilde p) :
    0 ≤ prolLin3E4 p 0 ↔ lin3DStarPlus p ≤ p.D := by
  have hqB : (toProlNonlinParamsOfLin3 p).B ≤ nonlinBTilde _ := lin3BTilde_eq_nonlinBTilde p ▸ hpB
  rw [(prolLin3E3_E4_correspondence p hpB).2.2.1, prolNonlinE4_fst_nonneg_iff _ hpA hqB,
    ← lin3DStarPlus_eq_nonlinDStarPlus]; rfl

private lemma mem_nonnegOctant_coex_iff (p : ProlLin3Params) {y1 y3 : ℝ} (hy3 : 0 < y3) :
    mkVec3 y1 ((1 + p.B * y3) / p.A) y3 ∈ ODE.nonnegOrthant (Fin 3) ↔ 0 ≤ y1 := by
  have hA := p.A_pos; have hB := p.B_pos
  rw [mem_nonnegOrthant_mkVec3_iff, and_iff_left ⟨by positivity, hy3.le⟩]

/-- Nonnegative octant membership for `E₃` under `E / C < A` and `B ≤ B̃`. -/
theorem prolLin3E3_mem_nonnegOctant_iff (p : ProlLin3Params)
    (hpA : p.E / p.C < p.A) (hpB : p.B ≤ lin3BTilde p) :
    prolLin3E3 p ∈ ODE.nonnegOrthant (Fin 3) ↔ lin3DStarMinus p ≤ p.D := by
  obtain ⟨hYm, hle⟩ := lin3Y3_pos_of_admissible p hpB hpA
  rw [prolLin3E3_apply, mem_nonnegOctant_coex_iff p (hYm.trans_le hle)]
  exact prolLin3E3_zero_nonneg_iff p hpA hpB

/-- Nonnegative octant membership for `E₄` under `E / C < A` and `B ≤ B̃`. -/
theorem prolLin3E4_mem_nonnegOctant_iff (p : ProlLin3Params)
    (hpA : p.E / p.C < p.A) (hpB : p.B ≤ lin3BTilde p) :
    prolLin3E4 p ∈ ODE.nonnegOrthant (Fin 3) ↔ lin3DStarPlus p ≤ p.D := by
  rw [prolLin3E4_apply, mem_nonnegOctant_coex_iff p (lin3Y3_pos_of_admissible p hpB hpA).1]
  exact prolLin3E4_zero_nonneg_iff p hpA hpB

private lemma prolLin3E_zero_pos (p : ProlLin3Params) {Y3 : ℝ} (hY3 : 0 < Y3)
    (hnum : 0 < (p.A * p.D - p.B * p.G) * (1 + p.B * Y3) + p.A * (p.B * p.H - p.D)) :
    0 < (p.A * p.D - p.B * p.G) / (p.A * p.B) + (p.B * p.H - p.D) / (p.B * (p.B * Y3 + 1)) := by
  have hA := p.A_pos; have hB := p.B_pos; have h1 : 0 < p.B * Y3 + 1 := by positivity
  rw [div_add_div _ _ (mul_pos hA hB).ne' (mul_pos hB h1).ne']
  refine div_pos ?_ (mul_pos (mul_pos hA hB) (mul_pos hB h1))
  have hid : (p.A * p.D - p.B * p.G) * (p.B * (p.B * Y3 + 1)) + p.A * p.B * (p.B * p.H - p.D) =
      p.B * ((p.A * p.D - p.B * p.G) * (1 + p.B * Y3) + p.A * (p.B * p.H - p.D)) := by ring
  rw [hid]; exact mul_pos hB hnum

private lemma prolLin3E_pos_all (p : ProlLin3Params) {y1 y3 : ℝ} (h1 : 0 < y1) (h3 : 0 < y3) :
    ∀ i : Fin 3, 0 < mkVec3 y1 ((1 + p.B * y3) / p.A) y3 i := by
  have hA := p.A_pos; have hB := p.B_pos
  intro i; fin_cases i <;> [exact h1; exact div_pos (by positivity) hA; exact h3]

/-- **Figure 3(A-B) parameter witness** (`A = G = 3/2, B = D = 1/20, C = 7, E = F = 7/2, H = 3/2`):
all four equilibria `E₁..E₄` solve `homoProlLin3Field p = 0`, lie in the strictly positive regime,
and match `(Y₁, Y₂ + Y₃)` of `prolNonlinE1..E4`. -/
theorem fig3_AB_prolLin3_witness :
    let p : ProlLin3Params := ⟨3 / 2, 1 / 20, 7, 1 / 20, 7 / 2, 7 / 2, 3 / 2, 3 / 2, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let q := toProlNonlinParamsOfLin3 p
    p.E = p.F ∧ p.D < lin3DTilde p ∧ p.E / p.C * p.H < p.G ∧ p.B < lin3BTilde p ∧
      p.E / p.C < p.A ∧ homoProlLin3Field p (prolLin3E1 p) = 0 ∧
      homoProlLin3Field p (prolLin3E2 p) = 0 ∧ homoProlLin3Field p (prolLin3E3 p) = 0 ∧
      homoProlLin3Field p (prolLin3E4 p) = 0 ∧ (0 < prolLin3E1 p 1 ∧ 0 < prolLin3E1 p 2) ∧
      (0 < prolLin3E2 p 1 ∧ 0 < prolLin3E2 p 2) ∧
      (∀ i : Fin 3, 0 < prolLin3E3 p i) ∧ (∀ i : Fin 3, 0 < prolLin3E4 p i) ∧
      (prolLin3E1 p 0 = (prolNonlinE1 q).1 ∧
        prolLin3E1 p 1 + prolLin3E1 p 2 = (prolNonlinE1 q).2) ∧
      (prolLin3E2 p 0 = (prolNonlinE2 q).1 ∧
        prolLin3E2 p 1 + prolLin3E2 p 2 = (prolNonlinE2 q).2) ∧
      (prolLin3E3 p 0 = (prolNonlinE3 q).1 ∧
        prolLin3E3 p 1 + prolLin3E3 p 2 = (prolNonlinE3 q).2) ∧
      (prolLin3E4 p 0 = (prolNonlinE4 q).1 ∧
        prolLin3E4 p 1 + prolLin3E4 p 2 = (prolNonlinE4 q).2) := by
  intro p q
  have hD : p.D < lin3DTilde p := by rw [lin3DTilde_def]; norm_num [p]
  have hG : p.E / p.C * p.H < p.G := by norm_num [p]
  have hB : p.B < lin3BTilde p := by rw [lin3BTilde_def]; norm_num [p]
  have hA : p.E / p.C < p.A := by norm_num [p]
  obtain ⟨h11, h12, h21, h22⟩ := prolLin3E1_E2_pos_of_admissible p hD.le hG
  obtain ⟨hYm, hle⟩ := lin3Y3_pos_of_admissible p hB.le hA
  have hYp : 0 < lin3Y3Plus p := hYm.trans_le hle
  set S := Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E)
  have hS_eq : Real.sqrt ((p.A * p.C - p.E) ^ 2 - 4 * p.B * p.C * p.E) = S := rfl
  have hS_lt : S < 29 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [p])
  have hS_gt : 63 / 10 < S := Real.lt_sqrt_of_sq_lt (by norm_num [p])
  have hE3_0 := prolLin3E_zero_pos p hYp (by rw [lin3Y3Plus_def, hS_eq]; dsimp [p]; linarith)
  have hE4_0 := prolLin3E_zero_pos p hYm (by rw [lin3Y3Minus_def, hS_eq]; dsimp [p]; linarith)
  have hc12 := prolLin3E1_E2_correspondence p; have hc34 := prolLin3E3_E4_correspondence p hB.le
  exact ⟨rfl, hD, hG, hB, hA,
    (homoProlLin3Field_diseaseFree_eq_zero_iff p rfl _ _).mpr ⟨hD.le, .inl rfl⟩,
    (homoProlLin3Field_diseaseFree_eq_zero_iff p rfl _ _).mpr ⟨hD.le, .inr rfl⟩,
    homoProlLin3Field_coexistence_eq_zero_of_root p rfl hB.le hA (.inl rfl),
    homoProlLin3Field_coexistence_eq_zero_of_root p rfl hB.le hA (.inr rfl),
    ⟨h11, h12⟩, ⟨h21, h22⟩, prolLin3E_pos_all p hE3_0 hYp, prolLin3E_pos_all p hE4_0 hYm,
    ⟨hc12.1, hc12.2.1⟩, ⟨hc12.2.2.1, hc12.2.2.2⟩, ⟨hc34.1, hc34.2.1⟩, ⟨hc34.2.2.1, hc34.2.2.2⟩⟩

/-- **Figure 3(C-D) parameter witness**
(`A = G = 3/2, B = D = 47/100, C = 7, E = F = 7/2, H = 9/2`):
both coexistence equilibria `E₃` and `E₄` solve `homoProlLin3Field p = 0`, lie in the strictly
positive octant, and match `(Y₁, Y₂ + Y₃)` of `prolNonlinE3, prolNonlinE4`. -/
theorem fig3_CD_prolLin3_witness :
    let p : ProlLin3Params := ⟨3 / 2, 47 / 100, 7, 47 / 100, 7 / 2, 7 / 2, 3 / 2, 9 / 2,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
    let q := toProlNonlinParamsOfLin3 p
    p.E = p.F ∧ p.B < lin3BTilde p ∧ p.E / p.C < p.A ∧
      homoProlLin3Field p (prolLin3E3 p) = 0 ∧ homoProlLin3Field p (prolLin3E4 p) = 0 ∧
      (∀ i : Fin 3, 0 < prolLin3E3 p i) ∧ (∀ i : Fin 3, 0 < prolLin3E4 p i) ∧
      (prolLin3E3 p 0 = (prolNonlinE3 q).1 ∧
        prolLin3E3 p 1 + prolLin3E3 p 2 = (prolNonlinE3 q).2) ∧
      (prolLin3E4 p 0 = (prolNonlinE4 q).1 ∧
        prolLin3E4 p 1 + prolLin3E4 p 2 = (prolNonlinE4 q).2) := by
  intro p q
  have hB : p.B < lin3BTilde p := by rw [lin3BTilde_def]; norm_num [p]
  have hA : p.E / p.C < p.A := by norm_num [p]
  obtain ⟨hYm, hle⟩ := lin3Y3_pos_of_admissible p hB.le hA
  have hYp : 0 < lin3Y3Plus p := hYm.trans_le hle
  have hE3_0 := prolLin3E_zero_pos p hYp (by dsimp [p]; norm_num)
  have hE4_0 := prolLin3E_zero_pos p hYm (by dsimp [p]; norm_num)
  have hc34 := prolLin3E3_E4_correspondence p hB.le
  exact ⟨rfl, hB, hA, homoProlLin3Field_coexistence_eq_zero_of_root p rfl hB.le hA (.inl rfl),
    homoProlLin3Field_coexistence_eq_zero_of_root p rfl hB.le hA (.inr rfl),
    prolLin3E_pos_all p hE3_0 hYp, prolLin3E_pos_all p hE4_0 hYm,
    ⟨hc34.1, hc34.2.1⟩, ⟨hc34.2.2.1, hc34.2.2.2⟩⟩

end Papers.arxiv_2410_17420
