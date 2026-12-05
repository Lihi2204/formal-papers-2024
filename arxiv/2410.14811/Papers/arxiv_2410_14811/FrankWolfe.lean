module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Papers.arxiv_2410_14811.FunctionInterp
public import Papers.arxiv_2410_14811.SetInterpolationSuff

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Frank–Wolfe Performance Estimation as an SDP with Nonconvex Constraints

Formalization of `FrankWolfe.tex` and Appendix C
of `Appendix.tex` from `arXiv:2410.14811`:

1. **Open-loop Frank–Wolfe trajectories & LMO characterization** (`Eqn:ConstrainedOpt`,
   `Eqn:FrankWolfe`): generalized step sizes `frankWolfeStepSizeEll` (specializing at `ℓ = 2` to
   `TauCeti.frankWolfeStepSize`), `fwIterates`, normal-cone LMO equivalence, and
   `TauCeti.frankWolfeGap`.
2. **Exterior & interior Frank–Wolfe interpolation equivalences** (`Appendix.tex` §C):
   `fw_interpol_ext_iff` (`Thm:FW-Interpol-Ext`), `fw_interpol_int_iff` (`Prop:FW-Interpol-Int`),
   `fw_ext_grad_ne_zero`, and no-slack / `λ`-slack algebraic characterizations.
3. **Infinite-dimensional PEP (`Eqn:OptFWInfinite`), Jaggi `O(1/N)` bound, & finite QCQP
   (`Eqn:OptFWFinite`)**: `pFWInfinite_le_jaggi` (`2 L D^2 / (N + 2)`) and exact equivalence
   `pFWInfiniteExt_eq_pFWQCQP` (`μ = 0, α = 0`).
4. **Gram lifting (`4N + 6` columns) & SDP relaxations / subproblems**: `FWGramIdx`
   (`card_fwGramIdx = 4 * N + 6`), exactness `pFWQCQP_eq_pFWGramExact_of_le_dim` for `d ≥ 4N + 6`
   via `Matrix.PosSemidef.sqrt_mul_transpose_sqrt`, Drori–Teboulle SDP relaxation `pFWRelaxed`,
   `ψ`-subproblem `pFWSubproblem` (`iSup_pFWSubproblem_eq_pFWGramExact`), and McCormick /
   piecewise McCormick envelopes (`IsMcCormickEnvelope`, `pFWMcCormickCell`).

## Formalization Notes

None (`Prop:FW-Interpol-Int` uses the paper's standing strict-interior hypothesis `0 < δ` from
`FrankWolfe.tex` lines 84 and 95 so `x_★ ∈ int_δ C` lies in the topological interior of `C`).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Gradient Matrix BigOperators Topology

namespace Papers.arxiv_2410_14811

section SmoothOptHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma toDual_eq_innerSL [CompleteSpace E] (v : E) :
    InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by ext x; simp

private lemma subdiff_coe_iff_eq_of_hasFDerivAt {f : E → ℝ} {v x y : E}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ v) x) :
    y ∈ Optimization.erealSubdifferential (fun z ↦ (f z : EReal)) x ↔ y = v := by
  rw [Optimization.erealSubdifferential_def]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun _ ↦ v) hf hd

/-- Every function `φ ∈ F_{μ, L}` with `L < ⊤` on a Hilbert space is finite everywhere, convex on
`univ`, Fréchet differentiable with `L.toReal`-Lipschitz gradient `∇ (fun z ↦ (φ z).toReal)`, and
has singleton subdifferential `{∇ (fun z ↦ (φ z).toReal) x}` at every `x`. -/
theorem inFuncClass_real_regularity [CompleteSpace E] {μ L : ℝ≥0∞} (hLt : L ≠ ⊤)
    {φ : E → EReal} (hφ : InFuncClass μ L φ) :
    (∀ x : E, φ x = ((φ x).toReal : EReal)) ∧
    ConvexOn ℝ univ (fun z ↦ (φ z).toReal) ∧
    TauCeti.HasLipschitzGrad L.toReal (fun z ↦ (φ z).toReal) (∇ (fun z ↦ (φ z).toReal)) ∧
    (∀ x : E, HasGradientAt (fun z ↦ (φ z).toReal) (∇ (fun z ↦ (φ z).toReal) x) x) ∧
    (∀ (x g : E), g ∈ Optimization.erealSubdifferential φ x ↔
      ∇ (fun z ↦ (φ z).toReal) x = g) := by
  rw [inFuncClass_iff] at hφ; rcases hφ with ⟨hprop, hlsc, _, hsm⟩
  by_cases hL0 : L = 0
  · subst hL0; rw [ENNReal.inv_zero, VariationalAnalysis.isEpsSmooth_top_iff] at hsm
    obtain ⟨c, d, haff⟩ :=
      (VariationalAnalysis.isStronglySmoothWith_zero_iff_affine hprop hsm.1 hlsc).1 hsm.2
    have hcoe : ∀ x, φ x = ((φ x).toReal : EReal) := fun x ↦ by rw [haff x, EReal.toReal_coe]
    have hreal : (fun z : E ↦ (φ z).toReal) = fun z ↦ ⟪c, z⟫_ℝ + d :=
      funext fun z ↦ by rw [haff z, EReal.toReal_coe]
    have hcv : ConvexOn ℝ univ (fun z ↦ (φ z).toReal) := hreal ▸
      ((innerSL ℝ c).toLinearMap.convexOn convex_univ).add (convexOn_const d convex_univ)
    have hfd : ∀ x, HasFDerivAt (fun z ↦ (φ z).toReal) (innerSL ℝ c) x :=
      fun x ↦ by rw [hreal]; simpa using (innerSL ℝ c).hasFDerivAt.add_const d
    have hgd : ∀ x, HasGradientAt (fun z ↦ (φ z).toReal) c x :=
      fun x ↦ hasGradientAt_iff_hasFDerivAt.2 ((toDual_eq_innerSL c).symm ▸ hfd x)
    have hgrad_eq : ∇ (fun z ↦ (φ z).toReal) = fun _ ↦ c := funext fun x ↦ (hgd x).gradient
    refine ⟨hcoe, hcv, ?_, fun x ↦ hgrad_eq ▸ hgd x, fun x g ↦ ?_⟩
    · rw [ENNReal.toReal_zero, hgrad_eq]; exact ⟨le_rfl, hfd, fun u v ↦ by simp⟩
    · have hsub := subdiff_coe_iff_eq_of_hasFDerivAt hcv (hfd x) (y := g)
      rw [show (fun z ↦ ((φ z).toReal : EReal)) = φ from funext fun z ↦ (hcoe z).symm] at hsub
      rw [hsub, hgrad_eq, eq_comm]
  · have hsmL : VariationalAnalysis.IsStronglySmoothWith L.toReal φ := by
      have h2 := hsm.2.resolve_left (ENNReal.inv_ne_zero.2 hLt); rwa [inv_inv] at h2
    have hcoe : ∀ x, φ x = ((φ x).toReal : EReal) :=
      fun x ↦ (EReal.coe_toReal (hsmL.1 x).2 (hsmL.1 x).1).symm
    have hcv : ConvexOn ℝ univ (fun z ↦ (φ z).toReal) := by
      rw [← strongConvexOn_zero, ← VariationalAnalysis.isStronglyConvexWith_coe_iff,
        VariationalAnalysis.isStronglyConvexWith_zero_iff]
      convert hsm.1 using 1; ext p
      change ((φ p.1).toReal : EReal) ≤ (p.2 : EReal) ↔ φ p.1 ≤ (p.2 : EReal); rw [← hcoe p.1]
    rcases ((VariationalAnalysis.tfae_isStronglySmoothWith_nonneg hprop hsm.1 hlsc
      ENNReal.toReal_nonneg).out 1 2).1 hsmL with ⟨_, gφ, hLip⟩
    have hgd : ∀ x, HasGradientAt (fun z ↦ (φ z).toReal) (gφ x) x := fun x ↦
      hasGradientAt_iff_hasFDerivAt.2 ((toDual_eq_innerSL (gφ x)).symm ▸ hLip.hasFDerivAt x)
    have hgrad_eq : ∇ (fun z ↦ (φ z).toReal) = gφ := funext fun x ↦ (hgd x).gradient
    refine ⟨hcoe, hcv, hgrad_eq ▸ hLip, fun x ↦ hgrad_eq ▸ hgd x, fun x g ↦ ?_⟩
    have hsub := subdiff_coe_iff_eq_of_hasFDerivAt hcv (hLip.hasFDerivAt x) (y := g)
    rw [show (fun z ↦ ((φ z).toReal : EReal)) = φ from funext fun z ↦ (hcoe z).symm] at hsub
    rw [hsub, hgrad_eq, eq_comm]

/-- Normal-cone reformulation of the Frank–Wolfe LMO (`FrankWolfe.tex`, line 31):
`-g ∈ N_C(z)` iff `z ∈ C` minimizes `y ↦ ⟪g, y⟫_ℝ` over `C`. -/
theorem neg_mem_normalCone_iff_isMinOn_inner {C : Set E} {g z : E} :
    -g ∈ Optimization.normalCone C z ↔ z ∈ C ∧ IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C z := by
  rw [Optimization.normalCone_def, Set.mem_ofPred_eq, isMinOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_neg_left, inner_sub_right]; constructor <;> intro h <;> linarith

/-- Equivalence between the Frank–Wolfe LMO on a bounded set `C` and `TauCeti.frankWolfeGap`. -/
theorem isMinOn_inner_iff_frankWolfeGap_eq {C : Set E} (hbdd : Bornology.IsBounded C)
    {g x z : E} (hz : z ∈ C) :
    IsMinOn (fun y ↦ ⟪g, y⟫_ℝ) C z ↔
      ⟪g, x - z⟫_ℝ = TauCeti.frankWolfeGap C (fun _ ↦ (innerSL ℝ g).toLinearMap) x := by
  have hBdd := TauCeti.bddAbove_frankWolfe_image_of_isBounded_clm hbdd (innerSL ℝ g) x
  rw [isMinOn_iff]; constructor
  · intro hmin; refine le_antisymm
      (TauCeti.le_frankWolfeGap (df := fun _ ↦ (innerSL ℝ g).toLinearMap) hBdd hz)
      ((TauCeti.frankWolfeGap_le_iff (df := fun _ ↦ (innerSL ℝ g).toLinearMap) ⟨z, hz⟩ hBdd).2
        fun s hs ↦ by simp [inner_sub_right]; linarith [hmin s hs])
  · intro hgap s hs
    have hle := TauCeti.le_frankWolfeGap (df := fun _ ↦ (innerSL ℝ g).toLinearMap) hBdd hs
    rw [← hgap] at hle; simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_sub_right] at hle; linarith

/-- First-order constrained optimality for `φ ∈ F_{μ, L}` (`L < ⊤`) on a convex set `C`:
`xStar ∈ C` minimizes `φ` on `C` iff `-∇φ(xStar) ∈ N_C(xStar)`. -/
theorem neg_grad_mem_normalCone_iff_isMinOn [CompleteSpace E] {μ L : ℝ≥0∞} (hLt : L ≠ ⊤)
    {φ : E → EReal} (hφ : InFuncClass μ L φ) {C : Set E} (hC : Convex ℝ C)
    {xStar : E} (hxStar : xStar ∈ C) :
    -∇ (fun w ↦ (φ w).toReal) xStar ∈ Optimization.normalCone C xStar ↔ IsMinOn φ C xStar := by
  obtain ⟨hcoe, hcv, hLip, _, _⟩ := inFuncClass_real_regularity hLt hφ
  set fR : E → ℝ := fun w ↦ (φ w).toReal; set gStar := ∇ fR xStar
  rw [Optimization.normalCone_def, Set.mem_ofPred_eq, isMinOn_iff]; constructor
  · rintro ⟨-, hcone⟩ y hy
    have := hcv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt xStar) y
    have h1 := hcone y hy; rw [inner_neg_left] at h1
    exact (hcoe xStar).trans_le ((EReal.coe_le_coe_iff.2 (by linarith)).trans_eq (hcoe y).symm)
  · intro hmin; refine ⟨hxStar, fun y hy ↦ ?_⟩
    have hminR : IsMinOn fR C xStar := isMinOn_iff.2 fun z hz ↦
      EReal.coe_le_coe_iff.1 ((hcoe xStar).symm.trans_le ((hmin z hz).trans_eq (hcoe z)))
    have hge := (IsMinOn.isLocalMinOn hminR).hasFDerivWithinAt_nonneg
      (hLip.hasFDerivAt xStar).hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hC.segment_subset hxStar hy))
    simp only [innerSL_apply_apply] at hge; rw [inner_neg_left]; linarith

/-- Interior first-order optimality for `φ ∈ F_{μ, L}` (`L < ⊤`): when `xStar ∈ deltaInterior δ C`
with `0 < δ`, `xStar` minimizes `φ` on `C` iff `∇φ(xStar) = 0`. -/
theorem isMinOn_iff_grad_eq_zero_of_mem_deltaInterior [CompleteSpace E] {μ L : ℝ≥0∞}
    (hLt : L ≠ ⊤) {φ : E → EReal} (hφ : InFuncClass μ L φ) {C : Set E} {δ : ℝ} (hδ : 0 < δ)
    {xStar : E} (hxStar : xStar ∈ deltaInterior δ C) :
    IsMinOn φ C xStar ↔ ∇ (fun w ↦ (φ w).toReal) xStar = 0 := by
  obtain ⟨hcoe, hcv, hLip, _, _⟩ := inFuncClass_real_regularity hLt hφ
  set fR : E → ℝ := fun w ↦ (φ w).toReal; set gStar := ∇ fR xStar; constructor
  · intro hmin
    have hminR : IsMinOn fR C xStar := isMinOn_iff.2 fun y hy ↦ EReal.coe_le_coe_iff.1
      ((hcoe xStar).symm.trans_le ((isMinOn_iff.1 hmin y hy).trans_eq (hcoe y)))
    have h0 := congrArg (fun ψ : StrongDual ℝ E ↦ ψ gStar) ((hminR.isLocalMin
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds xStar hδ)
        (mem_deltaInterior_iff.1 hxStar))).hasFDerivAt_eq_zero (hLip.hasFDerivAt xStar))
    rwa [zero_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
      at h0
  · intro hg0; refine isMinOn_iff.2 fun y _ ↦ ?_
    have hsupp := hcv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt xStar) y
    rw [show ∇ fR xStar = 0 from hg0, inner_zero_left, add_zero] at hsupp
    exact (hcoe xStar).trans_le ((EReal.coe_le_coe_iff.2 hsupp).trans_eq (hcoe y).symm)

end SmoothOptHelpers

section FWDefs

/-- Generalized open-loop Frank–Wolfe step-size schedule `h_k = ℓ / (k + ℓ)` (`FrankWolfe.tex`). -/
@[expose] noncomputable def frankWolfeStepSizeEll (ℓ : ℝ) (k : ℕ) : ℝ := ℓ / ((k : ℝ) + ℓ)

@[simp] theorem frankWolfeStepSizeEll_two (k : ℕ) :
    frankWolfeStepSizeEll 2 k = TauCeti.frankWolfeStepSize k :=
  TauCeti.frankWolfeStepSize_def k ▸ rfl

@[simp] theorem frankWolfeStepSizeEll_zero {ℓ : ℝ} (hℓ : 0 < ℓ) :
    frankWolfeStepSizeEll ℓ 0 = 1 := by
  rw [frankWolfeStepSizeEll, Nat.cast_zero, zero_add, div_self hℓ.ne']

theorem frankWolfeStepSizeEll_mem_Icc {ℓ : ℝ} (hℓ : 0 < ℓ) (k : ℕ) :
    frankWolfeStepSizeEll ℓ k ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < (k : ℝ) + ℓ := by positivity
  exact ⟨div_nonneg hℓ.le hden.le, (div_le_one hden).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩

/-- Embedding of `I_★ = Option (Fin N)` into `K_★ = Option (Fin (N + 1))`. -/
@[expose] def fwIStarToKStar {N : ℕ} : Option (Fin N) → Option (Fin (N + 1))
  | none => none | some i => some i.castSucc

@[simp, grind =] theorem fwIStarToKStar_none {N : ℕ} : fwIStarToKStar (N := N) none = none := rfl
@[simp, grind =] theorem fwIStarToKStar_some {N : ℕ} (i : Fin N) :
    fwIStarToKStar (some i) = some i.castSucc := rfl

/-- Boundary point family `{(z_i)}_{i ∈ I} ∪ {x_★}` indexed by `I_★` for `S_{g_★ ≠ 0}`. -/
@[expose] def fwExtBoundaryPt {E : Type*} {N : ℕ} (xStar : E) (z : Fin N → E) : Option (Fin N) → E
  | none => xStar | some i => z i

@[simp, grind =] theorem fwExtBoundaryPt_none {E : Type*} {N : ℕ} (xStar : E) (z : Fin N → E) :
    fwExtBoundaryPt xStar z none = xStar := rfl
@[simp, grind =] theorem fwExtBoundaryPt_some {E : Type*} {N : ℕ} (xStar : E) (z : Fin N → E)
    (i : Fin N) : fwExtBoundaryPt xStar z (some i) = z i := rfl

/-- Outward normal vector family `{-g_i}_{i ∈ I_★}` for `S_{g_★ ≠ 0}`. -/
@[expose] def fwExtNormalVec {E : Type*} [Neg E] {N : ℕ} (g : Option (Fin (N + 1)) → E) :
    Option (Fin N) → E := fun i ↦ -g (fwIStarToKStar i)

@[simp, grind =] theorem fwExtNormalVec_apply {E : Type*} [Neg E] {N : ℕ}
    (g : Option (Fin (N + 1)) → E) (i : Option (Fin N)) :
    fwExtNormalVec g i = -g (fwIStarToKStar i) := rfl

/-- Two-element interior point family `(x₀, x_★)` for `S^δ_{g_★ = 0}`. -/
@[expose] def fwIntPoint {E : Type*} (x₀ xStar : E) : Bool → E | false => x₀ | true => xStar
@[simp, grind =] theorem fwIntPoint_false {E : Type*} (x₀ xStar : E) :
    fwIntPoint x₀ xStar false = x₀ := rfl
@[simp, grind =] theorem fwIntPoint_true {E : Type*} (x₀ xStar : E) :
    fwIntPoint x₀ xStar true = xStar := rfl

/-- Two-element interior radius family `(0, δ)` for `S^δ_{g_★ = 0}`. -/
@[expose] def fwIntRadius (δ : ℝ) : Bool → ℝ | false => 0 | true => δ
@[simp, grind =] theorem fwIntRadius_false (δ : ℝ) : fwIntRadius δ false = 0 := rfl
@[simp, grind =] theorem fwIntRadius_true (δ : ℝ) : fwIntRadius δ true = δ := rfl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Open-loop Frank–Wolfe iterate trajectory `x_0, ..., x_N` (`Eqn:FrankWolfe`). -/
@[expose] def fwIterates {N : ℕ} (x₀ : E) (h : Fin N → ℝ) (z : Fin N → E) : Fin (N + 1) → E :=
  Fin.induction x₀ (fun i xi ↦ (1 - h i) • xi + h i • z i)

@[simp, grind =] theorem fwIterates_zero {N : ℕ} (x₀ : E) (h : Fin N → ℝ) (z : Fin N → E) :
    fwIterates x₀ h z 0 = x₀ := Fin.induction_zero _ _
@[simp, grind =] theorem fwIterates_succ {N : ℕ} (x₀ : E) (h : Fin N → ℝ) (z : Fin N → E)
    (i : Fin N) : fwIterates x₀ h z i.succ = (1 - h i) • fwIterates x₀ h z i.castSucc + h i • z i :=
  Fin.induction_succ _ _ i

/-- Best-iterate objective suboptimality `min_{k = 0, ..., N} (φ(x_k) - φ(x_★))`. -/
@[expose] noncomputable def fwMinGap {N : ℕ} (φ : E → EReal) (x₀ xStar : E) (h : Fin N → ℝ)
    (z : Fin N → E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin (N + 1) ↦ (φ (fwIterates x₀ h z k)).toReal - (φ xStar).toReal)

/-- Definitional unfolding of `fwMinGap`. -/
theorem fwMinGap_def {N : ℕ} (φ : E → EReal) (x₀ xStar : E) (h : Fin N → ℝ)
    (z : Fin N → E) :
    fwMinGap φ x₀ xStar h z = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin (N + 1) ↦ (φ (fwIterates x₀ h z k)).toReal - (φ xStar).toReal) := by
  rfl

/-- When `h_i ∈ [0, 1]`, `x₀ ∈ C`, and `z_i ∈ C` on convex `C`, every `fwIterates` stays in `C`. -/
theorem fwIterates_mem_of_convex {N : ℕ} {C : Set E} (hC : Convex ℝ C) {x₀ : E} (hx₀ : x₀ ∈ C)
    {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1) {z : Fin N → E} (hz : ∀ i, z i ∈ C)
    (k : Fin (N + 1)) : fwIterates x₀ h z k ∈ C := by
  induction k using Fin.induction with
  | zero => simpa using hx₀
  | succ i ih =>
    rw [fwIterates_succ]; exact hC ih (hz i) (sub_nonneg.2 (hh i).2) (hh i).1 (sub_add_cancel 1 _)

/-- Extended point family `{x_k}_{k ∈ K_★}` combining `x_★` (`none`) and `fwIterates` (`some k`). -/
@[expose] def fwPointsExt {N : ℕ} (x₀ xStar : E) (h : Fin N → ℝ) (z : Fin N → E) :
    Option (Fin (N + 1)) → E
  | none => xStar | some k => fwIterates x₀ h z k

@[simp, grind =] theorem fwPointsExt_none {N : ℕ} (x₀ xStar : E) (h : Fin N → ℝ) (z : Fin N → E) :
    fwPointsExt x₀ xStar h z none = xStar := rfl
@[simp, grind =] theorem fwPointsExt_some {N : ℕ} (x₀ xStar : E) (h : Fin N → ℝ) (z : Fin N → E)
    (k : Fin (N + 1)) : fwPointsExt x₀ xStar h z (some k) = fwIterates x₀ h z k := rfl

end FWDefs

section FWInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Feasibility predicate for an infinite-dimensional Frank–Wolfe PEP instance
(`Eqn:OptFWInfinite`). -/
@[expose] def IsFWInfiniteInstance {N : ℕ} (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞) (φ : E → EReal)
    (C : Set E) (x₀ xStar : E) (z : Fin N → E) : Prop :=
  InFuncClass μ L φ ∧ InSetClass α β D C ∧ x₀ ∈ C ∧ xStar ∈ C ∧ IsMinOn φ C xStar ∧
    ∀ i : Fin N, z i ∈ C ∧
      IsMinOn (fun y ↦ ⟪∇ (fun w ↦ (φ w).toReal) (fwIterates x₀ h z i.castSucc), y⟫_ℝ) C (z i)

/-- Predicate that `(φ, C)` is a valid `(F_{μ, L}, C_{α, β, D})` Frank–Wolfe instance matching
first-order observation data `(g_k, f_k)_{k ∈ K_★}`. -/
@[expose] def IsFWInterpolatedBy {N : ℕ} (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞)
    (x₀ xStar : E) (z : Fin N → E) (g : Option (Fin (N + 1)) → E)
    (fVal : Option (Fin (N + 1)) → ℝ) (φ : E → EReal) (C : Set E) : Prop :=
  IsFWInfiniteInstance h μ L α β D φ C x₀ xStar z ∧ ∀ k : Option (Fin (N + 1)),
    φ (fwPointsExt x₀ xStar h z k) = (fVal k : EReal) ∧
    ∇ (fun w ↦ (φ w).toReal) (fwPointsExt x₀ xStar h z k) = g k

omit [CompleteSpace E] in
private lemma inSetClass_convex {α β D : ℝ≥0∞} {C : Set E} (hC : InSetClass α β D C) :
    Convex ℝ C := by rw [inSetClass_iff, isStronglyConvexSet_def] at hC; exact hC.1.2.2.1

/-- **Proposition C.1 (`\label{Thm:FW-Interpol-Ext}`, Exterior Frank–Wolfe Interpolation)**:
for `L < ⊤` on a Hilbert space `E`, there exist `φ ∈ F_{μ, L}` and `C ∈ C_{α, β, D}` interpolating
`(x_k, g_k, f_k)_{k ∈ K_★}` with `x₀ ∈ C`, `x_★ ∈ argmin_{y ∈ C} φ(y)`, and
`z_i ∈ argmin_{y ∈ C} ⟪∇φ(x_i), y⟫` for all `i ∈ I` iff `S_{g_★ ≠ 0}` is `C_{α, β, D}`-interpolable
and `{(x_k, g_k, f_k)}_{k ∈ K_★}` is `F_{μ, L}`-interpolable. -/
theorem fw_interpol_ext_iff {N : ℕ} {μ L α β D : ℝ≥0∞} (hLt : L ≠ ⊤)
    (x₀ xStar : E) (h : Fin N → ℝ) (z : Fin N → E)
    (g : Option (Fin (N + 1)) → E) (fVal : Option (Fin (N + 1)) → ℝ) :
    (∃ (φ : E → EReal) (C : Set E), IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C) ↔
    IsSetInterpolable α β D (fwExtBoundaryPt xStar z) (fwExtNormalVec g)
      (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ 0) ∧
    IsFuncInterpolable μ L (fwPointsExt x₀ xStar h z) g fVal := by
  constructor
  · rintro ⟨φ, C, ⟨hφ, hC, hx₀, hxStar, hminStar, horacle⟩, hmatch⟩
    obtain ⟨_, _, _, _, hsub⟩ := inFuncClass_real_regularity hLt hφ
    refine ⟨isSetInterpolable_iff.2 ⟨C, hC, fun idx ↦ ?_,
      fun _ ↦ by simpa [deltaInterior_zero] using hx₀⟩,
      isFuncInterpolable_iff.2 ⟨φ, hφ, fun k ↦ ⟨(hmatch k).1, (hsub _ _).2 (hmatch k).2⟩⟩⟩
    cases idx with
    | none =>
      rw [fwExtBoundaryPt_none, fwExtNormalVec_apply, fwIStarToKStar_none, ← (hmatch none).2]
      exact ⟨hxStar, (neg_grad_mem_normalCone_iff_isMinOn hLt hφ (inSetClass_convex hC)
        hxStar).2 hminStar⟩
    | some i =>
      rw [fwExtBoundaryPt_some, fwExtNormalVec_apply, fwIStarToKStar_some,
        ← (hmatch (some i.castSucc)).2]
      exact ⟨(horacle i).1, neg_mem_normalCone_iff_isMinOn_inner.2 (horacle i)⟩
  · rintro ⟨hSet, hFunc⟩; rw [isSetInterpolable_iff] at hSet; rw [isFuncInterpolable_iff] at hFunc
    rcases hSet with ⟨C, hC, hzv, hx₀_int⟩; rcases hFunc with ⟨φ, hφ, hmatch⟩
    obtain ⟨_, _, _, _, hsub⟩ := inFuncClass_real_regularity hLt hφ
    have hgrad : ∀ k, ∇ (fun w ↦ (φ w).toReal) (fwPointsExt x₀ xStar h z k) = g k :=
      fun k ↦ (hsub _ _).1 (hmatch k).2
    have hstar := hzv none
    simp only [fwExtBoundaryPt_none, fwExtNormalVec_apply, fwIStarToKStar_none,
      ← hgrad none, fwPointsExt_none] at hstar
    refine ⟨φ, C, ⟨hφ, hC, by simpa [deltaInterior_zero] using hx₀_int (), hstar.1,
      (neg_grad_mem_normalCone_iff_isMinOn hLt hφ (inSetClass_convex hC) hstar.1).1 hstar.2,
      fun i ↦ ?_⟩, fun k ↦ ⟨(hmatch k).1, hgrad k⟩⟩
    have hi := hzv (some i)
    simp only [fwExtBoundaryPt_some, fwExtNormalVec_apply, fwIStarToKStar_some,
      ← hgrad (some i.castSucc), fwPointsExt_some] at hi
    exact neg_mem_normalCone_iff_isMinOn_inner.1 hi.2

/-- Along any exterior Frank–Wolfe trajectory (`∇φ(x_★) ≠ 0`, `h_i ∈ [0, 1]`), every iterate
gradient `g_k = ∇φ(x_k)` is nonzero (hence every normal in `S_{g_★ ≠ 0}` is nonzero). -/
theorem fw_ext_grad_ne_zero {N : ℕ} {μ L α β D : ℝ≥0∞} (hLt : L ≠ ⊤) {φ : E → EReal}
    (hφ : InFuncClass μ L φ) {C : Set E} (hC : InSetClass α β D C) {x₀ xStar : E} (hx₀ : x₀ ∈ C)
    (hminStar : IsMinOn φ C xStar) {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    {z : Fin N → E} (hz : ∀ i, z i ∈ C) (hgStar : ∇ (fun w ↦ (φ w).toReal) xStar ≠ 0)
    (k : Option (Fin (N + 1))) : ∇ (fun w ↦ (φ w).toReal) (fwPointsExt x₀ xStar h z k) ≠ 0 := by
  cases k with | none => simpa using hgStar | some m =>
    simp only [fwPointsExt_some]; intro hgm0
    obtain ⟨hcoe, hcv, hLip, _, _⟩ := inFuncClass_real_regularity hLt hφ
    have hxm_C := fwIterates_mem_of_convex (inSetClass_convex hC) hx₀ hh hz m
    have hstar_le : (φ xStar).toReal ≤ (φ (fwIterates x₀ h z m)).toReal := EReal.coe_le_coe_iff.1
      ((hcoe xStar).symm.trans_le ((isMinOn_iff.1 hminStar _ hxm_C).trans_eq (hcoe _)))
    have hxm_global : ∀ y : E, (φ (fwIterates x₀ h z m)).toReal ≤ (φ y).toReal := fun y ↦ by
      have hsupp := hcv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt (fwIterates x₀ h z m)) y
      rwa [hgm0, inner_zero_left, add_zero] at hsupp
    exact hgStar (hLip.grad_eq_zero_of_isMin
      (isMinOn_iff.2 fun y _ ↦ hstar_le.trans (hxm_global y)))

private lemma fw_ext_normals_ne_zero {N : ℕ} {μ L α β D : ℝ≥0∞} (hLt : L ≠ ⊤)
    {x₀ xStar : E} {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1) {z : Fin N → E}
    {g : Option (Fin (N + 1)) → E} (hgStar : g none ≠ 0) {fVal : Option (Fin (N + 1)) → ℝ}
    {φ : E → EReal} {C : Set E} (hInt : IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C) :
    ∀ i : Option (Fin N), fwExtNormalVec g i ≠ 0 := by
  rcases hInt with ⟨⟨hφ, hC, hx₀, _, hminStar, horacle⟩, hmatch⟩
  have hgStar' : ∇ (fun w ↦ (φ w).toReal) xStar ≠ 0 := by
    have h0 := (hmatch none).2; rw [fwPointsExt_none] at h0; rwa [h0]
  intro i; rw [fwExtNormalVec_apply, neg_ne_zero, ← (hmatch (fwIStarToKStar i)).2]
  exact fw_ext_grad_ne_zero hLt hφ hC hx₀ hminStar hh (fun j ↦ (horacle j).1) hgStar' _

/-- **Proposition C.2 (`\label{Prop:FW-Interpol-Int}`, Interior Frank–Wolfe Interpolation)**:
for `L < ⊤` and `0 < δ` on a Hilbert space `E`, there exist `φ ∈ F_{μ, L}` and
`C ∈ C_{α, β, D}` interpolating `(x_k, g_k, f_k)_{k ∈ K_★}` with `x₀ ∈ C`,
`x_★ ∈ deltaInterior δ C`, `x_★ ∈ argmin_{y ∈ C} φ(y)`, and
`z_i ∈ argmin_{y ∈ C} ⟪∇φ(x_i), y⟫` for all `i ∈ I` iff `g_★ = 0`, `S^δ_{g_★ = 0}` is
`C_{α, β, D}`-interpolable, and `{(x_k, g_k, f_k)}_{k ∈ K_★}` is `F_{μ, L}`-interpolable. -/
theorem fw_interpol_int_iff {N : ℕ} {μ L α β D : ℝ≥0∞} (hLt : L ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) (x₀ xStar : E) (h : Fin N → ℝ) (z : Fin N → E)
    (g : Option (Fin (N + 1)) → E) (fVal : Option (Fin (N + 1)) → ℝ) :
    (∃ (φ : E → EReal) (C : Set E),
      IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C ∧ xStar ∈ deltaInterior δ C) ↔
    g none = 0 ∧ IsSetInterpolable α β D z (fun i ↦ -g (some i.castSucc))
      (fwIntPoint x₀ xStar) (fwIntRadius δ) ∧
    IsFuncInterpolable μ L (fwPointsExt x₀ xStar h z) g fVal := by
  constructor
  · rintro ⟨φ, C, ⟨⟨hφ, hC, hx₀, _, hminStar, horacle⟩, hmatch⟩, hxStar_int⟩
    obtain ⟨_, _, _, _, hsub⟩ := inFuncClass_real_regularity hLt hφ
    have hg0 : ∇ (fun w ↦ (φ w).toReal) xStar = 0 :=
      (isMinOn_iff_grad_eq_zero_of_mem_deltaInterior hLt hφ hδ hxStar_int).1 hminStar
    have hgNone : g none = 0 := by
      have h0 := (hmatch none).2; rw [fwPointsExt_none, hg0] at h0; exact h0.symm
    refine ⟨hgNone, isSetInterpolable_iff.2 ⟨C, hC, fun i ↦ ?_, fun b ↦ ?_⟩,
      isFuncInterpolable_iff.2 ⟨φ, hφ, fun k ↦ ⟨(hmatch k).1, (hsub _ _).2 (hmatch k).2⟩⟩⟩
    · rw [← (hmatch (some i.castSucc)).2]
      exact ⟨(horacle i).1, neg_mem_normalCone_iff_isMinOn_inner.2 (horacle i)⟩
    · cases b with | false => simpa [deltaInterior_zero] using hx₀ | true => exact hxStar_int
  · rintro ⟨hgNone, hSet, hFunc⟩
    rw [isSetInterpolable_iff] at hSet; rw [isFuncInterpolable_iff] at hFunc
    rcases hSet with ⟨C, hC, hzv, hx_int⟩; rcases hFunc with ⟨φ, hφ, hmatch⟩
    obtain ⟨_, _, _, _, hsub⟩ := inFuncClass_real_regularity hLt hφ
    have hgrad : ∀ k, ∇ (fun w ↦ (φ w).toReal) (fwPointsExt x₀ xStar h z k) = g k :=
      fun k ↦ (hsub _ _).1 (hmatch k).2
    have hg0 : ∇ (fun w ↦ (φ w).toReal) xStar = 0 := by
      simpa [fwPointsExt_none, hgNone] using hgrad none
    refine ⟨φ, C, ⟨⟨hφ, hC, by simpa [deltaInterior_zero] using hx_int false,
      deltaInterior_subset hδ.le C (hx_int true),
      (isMinOn_iff_grad_eq_zero_of_mem_deltaInterior hLt hφ hδ (hx_int true)).2 hg0,
      fun i ↦ ?_⟩, fun k ↦ ⟨(hmatch k).1, hgrad k⟩⟩, hx_int true⟩
    have hi := hzv i; rw [← hgrad (some i.castSucc), fwPointsExt_some] at hi
    exact neg_mem_normalCone_iff_isMinOn_inner.1 hi.2

end FWInterpolation

section FWInterpolationAlgebraic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- **Algebraic exterior Frank–Wolfe interpolation equivalence (no-slack regime)**:
when `α = 0` or `2 / α ≤ D` (with `g_★ ≠ 0` and `h_i ∈ [0, 1]`), existence of an
interpolating `(φ, C) ∈ F_{μ, L} × C_{α, β, D}` is equivalent to `Interp(α, β, D; 1)` plus
`funcInterpCond μ L` (and `g_i ≠ 0` for all `i ∈ I_★`). -/
theorem fw_interpol_ext_algebraic_noSlack_iff
    {N : ℕ} {μ L α β D : ℝ≥0∞} (hμL : μ ≤ L) (hLt : L ≠ ⊤) (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal)
    (hNoSlack : α = 0 ∨ 2 * α⁻¹ ≤ D)
    (x₀ xStar : E) {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → E)
    {g : Option (Fin (N + 1)) → E} (hgStar : g none ≠ 0) (fVal : Option (Fin (N + 1)) → ℝ) :
    (∃ (φ : E → EReal) (C : Set E), IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C) ↔
    (∀ i : Option (Fin N), fwExtNormalVec g i ≠ 0) ∧
    InterpConditions α β D (fwExtBoundaryPt xStar z) (fwExtNormalVec g)
      (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ 0) 1 ∧
    (∀ k l : Option (Fin (N + 1)), funcInterpCond μ L (fwPointsExt x₀ xStar h z k) (g k) (fVal k)
      (fwPointsExt x₀ xStar h z l) (g l) (fVal l)) := by
  constructor
  · rintro ⟨φ, C, hInt⟩; have hg_ne := fw_ext_normals_ne_zero hLt hh hgStar hInt
    obtain ⟨hSet, hFunc⟩ := (fw_interpol_ext_iff hLt x₀ xStar h z g fVal).1 ⟨φ, C, hInt⟩
    exact ⟨hg_ne, (isSetInterpolable_iff_interpConditions_of_noSlack hβ₀ hαβ hg_ne
      (fun _ ↦ le_rfl) hD_ge (Or.inr (Or.inl ⟨none⟩)) hNoSlack).1 hSet,
      (funcInterp_iff hμL).1 hFunc⟩
  · rintro ⟨hg_ne, hInterp, hFuncCond⟩
    exact (fw_interpol_ext_iff hLt x₀ xStar h z g fVal).2
      ⟨(isSetInterpolable_iff_interpConditions_of_noSlack hβ₀ hαβ hg_ne (fun _ ↦ le_rfl)
        hD_ge (Or.inr (Or.inl ⟨none⟩)) hNoSlack).2 hInterp, (funcInterp_iff hμL).2 hFuncCond⟩

/-- **General `λ`-slack algebraic bounds for exterior Frank–Wolfe interpolation** (`FrankWolfe.tex`
Remark 2): for arbitrary `0 ≤ α ≤ β ≤ ∞` (`β > 0`), `Interp(α, β, D; 1)` is necessary and
`Interp(α, β, D; √((d + 1) / (2 d)))` is sufficient. -/
theorem fw_interpol_ext_algebraic_bounds
    {N : ℕ} {μ L α β D : ℝ≥0∞} (hμL : μ ≤ L) (hLt : L ≠ ⊤) (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal) (x₀ xStar : E) {h : Fin N → ℝ}
    (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → E) {g : Option (Fin (N + 1)) → E}
    (hgStar : g none ≠ 0) (fVal : Option (Fin (N + 1)) → ℝ) :
    ((∃ (φ : E → EReal) (C : Set E), IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C) →
      InterpConditions α β D (fwExtBoundaryPt xStar z) (fwExtNormalVec g)
        (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ 0) 1 ∧
      (∀ k l : Option (Fin (N + 1)), funcInterpCond μ L (fwPointsExt x₀ xStar h z k) (g k) (fVal k)
        (fwPointsExt x₀ xStar h z l) (g l) (fVal l))) ∧
    ((∀ i : Option (Fin N), fwExtNormalVec g i ≠ 0) →
      InterpConditions α β D (fwExtBoundaryPt xStar z) (fwExtNormalVec g)
        (fun _ : Unit ↦ x₀) (fun _ : Unit ↦ 0)
        (Real.sqrt (((Module.finrank ℝ E : ℝ) + 1) / (2 * (Module.finrank ℝ E : ℝ)))) →
      (∀ k l : Option (Fin (N + 1)), funcInterpCond μ L (fwPointsExt x₀ xStar h z k) (g k) (fVal k)
        (fwPointsExt x₀ xStar h z l) (g l) (fVal l)) →
      ∃ (φ : E → EReal) (C : Set E), IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C) := by
  constructor
  · rintro ⟨φ, C, hInt⟩; have hg_ne := fw_ext_normals_ne_zero hLt hh hgStar hInt
    obtain ⟨hSet, hFunc⟩ := (fw_interpol_ext_iff hLt x₀ xStar h z g fVal).1 ⟨φ, C, hInt⟩
    exact ⟨interpConditions_of_isSetInterpolable hβ₀ hαβ hg_ne (fun _ ↦ le_rfl) hSet,
      (funcInterp_iff hμL).1 hFunc⟩
  · intro hg_ne hInterp hFuncCond
    exact (fw_interpol_ext_iff hLt x₀ xStar h z g fVal).2
      ⟨isSetInterpolable_of_interpConditions_jung hβ₀ hαβ hg_ne (fun _ ↦ le_rfl) hD_ge
        (Or.inr (Or.inl ⟨none⟩)) hInterp, (funcInterp_iff hμL).2 hFuncCond⟩

/-- **Algebraic interior Frank–Wolfe interpolation equivalence (no-slack regime)**:
when `α = 0` or `2 / α ≤ D` (with `α = 0 ∨ 0 < N`, `0 < δ`, and `g_i ≠ 0` for
`i ∈ I`), interior Frank–Wolfe interpolability is equivalent to `g_★ = 0`, `Interp(α, β, D; 1)`,
and `funcInterpCond μ L`. -/
theorem fw_interpol_int_algebraic_noSlack_iff
    {N : ℕ} {μ L α β D : ℝ≥0∞} (hμL : μ ≤ L) (hLt : L ≠ ⊤) (hβ₀ : β ≠ 0) (hαβ : α ≤ β)
    (hD_ge : D = ⊤ ∨ 2 * β⁻¹.toReal ≤ D.toReal) (hN : α = 0 ∨ 0 < N)
    (hNoSlack : α = 0 ∨ 2 * α⁻¹ ≤ D)
    {δ : ℝ} (hδ : 0 < δ) (x₀ xStar : E) (h : Fin N → ℝ) (z : Fin N → E)
    {g : Option (Fin (N + 1)) → E} (hg : ∀ i : Fin N, g (some i.castSucc) ≠ 0)
    (fVal : Option (Fin (N + 1)) → ℝ) :
    (∃ (φ : E → EReal) (C : Set E),
      IsFWInterpolatedBy h μ L α β D x₀ xStar z g fVal φ C ∧ xStar ∈ deltaInterior δ C) ↔
    g none = 0 ∧ InterpConditions α β D z (fun i ↦ -g (some i.castSucc))
      (fwIntPoint x₀ xStar) (fwIntRadius δ) 1 ∧
    (∀ k l : Option (Fin (N + 1)), funcInterpCond μ L (fwPointsExt x₀ xStar h z k) (g k) (fVal k)
      (fwPointsExt x₀ xStar h z l) (g l) (fVal l)) := by
  rw [fw_interpol_int_iff hLt hδ x₀ xStar h z g fVal,
    isSetInterpolable_iff_interpConditions_of_noSlack hβ₀ hαβ (fun i ↦ neg_ne_zero.2 (hg i))
      (fun b ↦ by cases b <;> simp [hδ.le]) hD_ge
      (hN.elim Or.inl fun hpos ↦ Or.inr (Or.inl ⟨⟨0, hpos⟩⟩)) hNoSlack,
    funcInterp_iff hμL]

end FWInterpolationAlgebraic

section PEPFormulation

/-- Infinite-dimensional Frank–Wolfe worst-case performance value `p_FW` (`Eqn:OptFWInfinite`). -/
@[expose] noncomputable def pFWInfinite (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞) : EReal :=
  sSup {v : EReal | ∃ (φ : E → EReal) (C : Set E) (x₀ xStar : E) (z : Fin N → E),
    IsFWInfiniteInstance h μ L α β D φ C x₀ xStar z ∧ v = ((fwMinGap φ x₀ xStar h z : ℝ) : EReal)}

/-- Exterior-optimum branch (`∇φ(x_★) ≠ 0`) of `Eqn:OptFWInfinite` (`FrankWolfe.tex` §5.1). -/
@[expose] noncomputable def pFWInfiniteExt (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (N : ℕ) (h : Fin N → ℝ) (μ L α β D : ℝ≥0∞) :
    EReal :=
  sSup {v : EReal | ∃ (φ : E → EReal) (C : Set E) (x₀ xStar : E) (z : Fin N → E),
    IsFWInfiniteInstance h μ L α β D φ C x₀ xStar z ∧
    ∇ (fun w ↦ (φ w).toReal) xStar ≠ 0 ∧ v = ((fwMinGap φ x₀ xStar h z : ℝ) : EReal)}

/-- **Jaggi's `O(1/N)` worst-case convergence upper bound** (`FrankWolfe.tex`, Section 5.2 and
Footnote 1): for standard step sizes `h_i = 2 / (i + 2)` (`TauCeti.frankWolfeStepSize`), `N ≥ 1`,
`L < ⊤`, and `D < ⊤`, every feasible instance has terminal and best-iterate gap at most
`2 L D^2 / (N + 2)`, hence `pFWInfinite ≤ 2 L D^2 / (N + 2)`. -/
theorem pFWInfinite_le_jaggi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {N : ℕ} (hN : 1 ≤ N) {μ L α β D : ℝ≥0∞} (hLt : L ≠ ⊤) (hDt : D ≠ ⊤) :
    let hStd : Fin N → ℝ := fun i ↦ TauCeti.frankWolfeStepSize i.val
    (∀ (φ : E → EReal) (C : Set E) (x₀ xStar : E) (z : Fin N → E),
      IsFWInfiniteInstance hStd μ L α β D φ C x₀ xStar z →
      (φ (fwIterates x₀ hStd z (Fin.last N))).toReal - (φ xStar).toReal ≤
        2 * L.toReal * D.toReal ^ 2 / ((N : ℝ) + 2) ∧
      fwMinGap φ x₀ xStar hStd z ≤ 2 * L.toReal * D.toReal ^ 2 / ((N : ℝ) + 2)) ∧
    pFWInfinite E N hStd μ L α β D ≤
      ((2 * L.toReal * D.toReal ^ 2 / ((N : ℝ) + 2) : ℝ) : EReal) := by
  intro hStd
  have hinst : ∀ (φ : E → EReal) (C : Set E) (x₀ xStar : E) (z : Fin N → E),
      IsFWInfiniteInstance hStd μ L α β D φ C x₀ xStar z →
      (φ (fwIterates x₀ hStd z (Fin.last N))).toReal - (φ xStar).toReal ≤
        2 * L.toReal * D.toReal ^ 2 / ((N : ℝ) + 2) ∧
      fwMinGap φ x₀ xStar hStd z ≤ 2 * L.toReal * D.toReal ^ 2 / ((N : ℝ) + 2) := by
    rintro φ C x₀ xStar z ⟨hφ, hC, hx₀, hxStar, _, horacle⟩
    obtain ⟨_, hcv, hLip, _, _⟩ := inFuncClass_real_regularity hLt hφ
    rw [inSetClass_iff] at hC; rcases hC with ⟨hC_sc, _, hC_diam_or⟩
    have hC_cv : Convex ℝ C := by rw [isStronglyConvexSet_def] at hC_sc; exact hC_sc.2.2.1
    rcases hC_diam_or with hD_eq | ⟨hC_bdd, hC_diam⟩; · exact absurd hD_eq hDt
    set fR : E → ℝ := fun w ↦ (φ w).toReal
    let df : E → E →ₗ[ℝ] ℝ := fun y ↦ (innerSL ℝ (∇ fR y)).toLinearMap
    have hcurv := (TauCeti.hasJaggiCurvatureOn_iff.1
      (TauCeti.hasJaggiCurvatureOn_of_quad_upper_bound (f := fR) (df := df) hC_cv
        ENNReal.toReal_nonneg (fun u hu s hs ↦ by
          rw [← dist_eq_norm]; exact (Metric.dist_le_diam_of_mem hC_bdd hs hu).trans hC_diam)
        (fun u _ y _ ↦ by
          simpa only [df, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using
            hLip.apply_le_add_inner_add_div_norm_sq u y))).2
    have hh_mem : ∀ i : Fin N, hStd i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i ↦ TauCeti.frankWolfeStepSize_mem_Icc i.val
    have hx_mem := fwIterates_mem_of_convex hC_cv hx₀ hh_mem (fun i ↦ (horacle i).1)
    have hone_step : ∀ i : Fin N, fR (fwIterates x₀ hStd z i.succ) - fR xStar ≤
        (1 - hStd i) * (fR (fwIterates x₀ hStd z i.castSucc) - fR xStar) +
          (L.toReal * D.toReal ^ 2) / 2 * (hStd i) ^ 2 := fun i ↦ by
      set xi := fwIterates x₀ hStd z i.castSucc
      have hjaggi := hcurv xi (hx_mem i.castSucc) (z i) (horacle i).1 (hStd i) (hh_mem i)
      rw [← show (1 - hStd i) • xi + hStd i • z i = xi + hStd i • (z i - xi) by module] at hjaggi
      rw [fwIterates_succ]; have hor := isMinOn_iff.1 (horacle i).2 xStar hxStar
      have hsupp := hcv.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt xi) xStar
      have hdf_le : df xi (z i - xi) ≤ fR xStar - fR xi := by
        simp only [df, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right] at hsupp ⊢
        linarith
      have := mul_le_mul_of_nonneg_left hdf_le (hh_mem i).1; linarith
    have hrate : ∀ k : Fin (N + 1), 1 ≤ k.val → fR (fwIterates x₀ hStd z k) - fR xStar ≤
        2 * (L.toReal * D.toReal ^ 2) / ((k.val : ℝ) + 2) := fun k ↦ by
      induction k using Fin.induction with
      | zero => intro hk; simp at hk
      | succ i ih =>
        intro _; set Ccurv := L.toReal * D.toReal ^ 2; have hstep := hone_step i
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · have h1 : hStd i = 1 := by dsimp only [hStd]; rw [hi0, TauCeti.frankWolfeStepSize_zero]
          rw [h1] at hstep; rw [show (i.succ.val : ℝ) + 2 = 3 by rw [Fin.val_succ, hi0]; norm_num]
          linarith [mul_nonneg (ENNReal.toReal_nonneg (a := L)) (sq_nonneg D.toReal)]
        · have hprev := by simpa only [Fin.val_castSucc] using ih hipos
          set d := (i.val : ℝ) + 2; have hd_pos : 0 < d := by positivity
          have hm_step := mul_le_mul_of_nonneg_left hprev (sub_nonneg.2 (hh_mem i).2)
          have hη_eq : hStd i = 2 / d := TauCeti.frankWolfeStepSize_def i.val
          have halg : (1 - 2 / d) * (2 * Ccurv / d) + Ccurv / 2 * (2 / d) ^ 2 =
              2 * Ccurv * (d - 1) / d ^ 2 := by field_simp [hd_pos.ne']; ring
          have hcomb : fR (fwIterates x₀ hStd z i.succ) - fR xStar ≤
              2 * Ccurv * (d - 1) / d ^ 2 := by rw [hη_eq] at hstep hm_step; linarith
          refine hcomb.trans ?_
          rw [show (i.succ.val : ℝ) + 2 = d + 1 by
              rw [Fin.val_succ]; dsimp only [d]; push_cast; ring,
            div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
          nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := L)) (sq_nonneg D.toReal)]
    have hlast : fR (fwIterates x₀ hStd z (Fin.last N)) - fR xStar ≤
        2 * L.toReal * D.toReal ^ 2 / ((N : ℝ) + 2) := by
      simpa [mul_assoc] using hrate (Fin.last N) (by simpa using hN)
    exact ⟨hlast, (Finset.inf'_le _ (Finset.mem_univ (Fin.last N))).trans hlast⟩
  exact ⟨hinst, sSup_le fun _ ⟨φ, C, x₀, xStar, z, hI, hv⟩ ↦
    hv ▸ EReal.coe_le_coe_iff.2 (hinst φ C x₀ xStar z hI).2⟩

end PEPFormulation

section FiniteQCQP

/-- Unconditional vector identity from the three unit-normal constraints of `Eqn:OptFWFinite`
(`FrankWolfe.tex`, lines 46–48 and 62): `-g = ‖g‖ • n`, `‖n‖ = 1`, `⟪-g, n⟫_ℝ = ‖g‖`, and
`⟪-g, m⟫_ℝ ≤ ⟪-g, n⟫_ℝ` for any unit vector `m`. -/
theorem neg_eq_norm_smul_of_unitNormal_constraints {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g n : E}
    (hgn : ⟪g, n⟫_ℝ ≤ 0) (hn1 : ‖n‖ ^ 2 = 1) (hsq : ⟪g, n⟫_ℝ ^ 2 = ‖g‖ ^ 2) :
    -g = ‖g‖ • n ∧ ‖n‖ = 1 ∧ ⟪-g, n⟫_ℝ = ‖g‖ ∧
      ∀ m : E, ‖m‖ ^ 2 = 1 → ⟪-g, m⟫_ℝ ≤ ⟪-g, n⟫_ℝ := by
  have hn_norm : ‖n‖ = 1 := by nlinarith [norm_nonneg n]
  have hgn_eq : ⟪g, n⟫_ℝ = -‖g‖ := by nlinarith [norm_nonneg g]
  have hzero : ‖g + ‖g‖ • n‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (norm_nonneg g), hn_norm, mul_one, hgn_eq]; ring
  have hneg : -g = ‖g‖ • n :=
    (eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))).symm
  have hinner : ⟪-g, n⟫_ℝ = ‖g‖ := by rw [inner_neg_left, hgn_eq, neg_neg]
  refine ⟨hneg, hn_norm, hinner, fun m hm1 ↦ ?_⟩
  have hm_norm : ‖m‖ = 1 := by nlinarith [norm_nonneg m]
  rw [hinner]; exact (real_inner_le_norm (-g) m).trans_eq (by rw [norm_neg, hm_norm, mul_one])

/-- **Unit-normal constraint equivalence (`FrankWolfe.tex`, line 52)**:
for `g ≠ 0`, `⟪g, n⟫ ≤ 0 ∧ ‖n‖^2 = 1 ∧ ⟪g, n⟫^2 = ‖g‖^2` iff `n = unitVec (-g)`. -/
theorem unitNormal_constraints_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g n : E} (hg : g ≠ 0) :
    (⟪g, n⟫_ℝ ≤ 0 ∧ ‖n‖ ^ 2 = 1 ∧ ⟪g, n⟫_ℝ ^ 2 = ‖g‖ ^ 2) ↔ n = unitVec (-g) := by
  have hpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  constructor
  · rintro ⟨hgn, hn1, hsq⟩; rw [unitVec_def, norm_neg,
      (neg_eq_norm_smul_of_unitNormal_constraints hgn hn1 hsq).1, inv_smul_smul₀ hpos.ne']
  · rintro rfl
    have hgn : ⟪g, unitVec (-g)⟫_ℝ = -‖g‖ := by
      rw [unitVec_def, norm_neg, smul_neg, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; field_simp [hpos.ne']
    exact ⟨by linarith, by rw [norm_unitVec (neg_ne_zero.2 hg), one_pow], by rw [hgn]; ring⟩

/-- Decision variables `(x_k, g_k, f_k, f_min, w_k, z_i, n_i)` of the finite-dimensional
Frank–Wolfe QCQP (`Eqn:OptFWFinite` in `FrankWolfe.tex`). -/
structure FWQCQPVars (E : Type*) (N : ℕ) where
  /-- Extended iterate points `x_★` (`none`) and `x_0, ..., x_N` (`some k`). -/
  x : Option (Fin (N + 1)) → E
  /-- Extended gradient vectors `g_★` (`none`) and `g_0, ..., g_N` (`some k`). -/
  g : Option (Fin (N + 1)) → E
  /-- Extended function values `f_★` (`none`) and `f_0, ..., f_N` (`some k`). -/
  f : Option (Fin (N + 1)) → ℝ
  /-- Lower-bound objective variable `f_min`. -/
  fMin : ℝ
  /-- Auxiliary center points `w_★` (`none`) and `w_0, ..., w_N` (`some k`). -/
  w : Option (Fin (N + 1)) → E
  /-- Linear minimization oracle points `z_0, ..., z_{N-1}`. -/
  z : Fin N → E
  /-- Outward unit normal vectors `n_★` (`none`) and `n_0, ..., n_{N-1}` (`some i`). -/
  n : Option (Fin N) → E

/-- Feasibility predicate of the finite-dimensional Frank–Wolfe QCQP `Eqn:OptFWFinite`
(`FrankWolfe.tex`, lines 36–49) for `μ = 0, α = 0`. -/
@[expose] def IsFWQCQPFeasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ) (V : FWQCQPVars E N) : Prop :=
  let zStar := fwExtBoundaryPt (V.x none) V.z
  (∀ k : Fin (N + 1), V.fMin - V.f (some k) ≤ 0) ∧
  (∀ k l : Option (Fin (N + 1)),
    V.f k - V.f l + ⟪V.g k, V.x l - V.x k⟫_ℝ + (1 / (2 * L)) * ‖V.g k - V.g l‖ ^ 2 ≤ 0) ∧
  (∀ i : Fin N, V.x (some i.succ) = (1 - h i) • V.x (some i.castSucc) + h i • V.z i) ∧
  (∀ i j : Option (Fin N),
    ⟪-V.g (fwIStarToKStar i), (zStar j - (1 / β) • V.n j) - (zStar i - (1 / β) • V.n i)⟫_ℝ ≤ 0) ∧
  (∀ (i : Option (Fin N)) (k : Option (Fin (N + 1))),
    ⟪-V.g (fwIStarToKStar i), V.w k - (zStar i - (1 / β) • V.n i)⟫_ℝ ≤ 0) ∧
  (∀ k : Option (Fin (N + 1)), ‖V.x k - V.w k‖ ^ 2 ≤ (1 / β) ^ 2) ∧
  (∀ i j : Option (Fin N),
    ‖(zStar i - (1 / β) • V.n i) - (zStar j - (1 / β) • V.n j)‖ ^ 2 ≤ (D - 2 / β) ^ 2) ∧
  (∀ (i : Option (Fin N)) (k : Option (Fin (N + 1))),
    ‖(zStar i - (1 / β) • V.n i) - V.w k‖ ^ 2 ≤ (D - 2 / β) ^ 2) ∧
  (∀ k l : Option (Fin (N + 1)), ‖V.w k - V.w l‖ ^ 2 ≤ (D - 2 / β) ^ 2) ∧
  (∀ i : Option (Fin N), ⟪V.g (fwIStarToKStar i), V.n i⟫_ℝ ≤ 0) ∧
  (∀ i : Option (Fin N), ‖V.n i‖ ^ 2 = 1) ∧
  (∀ i : Option (Fin N), ⟪V.g (fwIStarToKStar i), V.n i⟫_ℝ ^ 2 = ‖V.g (fwIStarToKStar i)‖ ^ 2)

/-- Optimal value `p_FW(N; θ) ∈ EReal` of the exterior (`g_★ ≠ 0`) finite-dimensional QCQP
`Eqn:OptFWFinite` (`FrankWolfe.tex`, lines 35–53). -/
@[expose] noncomputable def pFWQCQP (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) : EReal :=
  sSup {v : EReal | ∃ V : FWQCQPVars E N,
    IsFWQCQPFeasible h L β D V ∧ V.g none ≠ 0 ∧ v = ((V.fMin - V.f none : ℝ) : EReal)}

/-- Every feasible solution of `Eqn:OptFWFinite` with `g_★ ≠ 0` and `h_i ∈ [0, 1]` (`L > 0,
β > 0`) automatically has `g_i ≠ 0` for all `i ∈ I_★`. -/
theorem qcqp_grad_ne_zero_of_grad_star_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    {L β D : ℝ} (hL : 0 < L) (hβ : 0 < β) {V : FWQCQPVars E N}
    (hFeas : IsFWQCQPFeasible h L β D V) (hgStar : V.g none ≠ 0) (i : Option (Fin N)) :
    V.g (fwIStarToKStar i) ≠ 0 := by
  rcases hFeas with ⟨_, hFunc, hStep, hN1, hN2, hDistXW, _, _, _, hGN, hNUnit, hGNSq⟩
  cases i with | none => exact hgStar | some idx =>
    simp only [fwIStarToKStar_some]; set gS := V.g none; set xS := V.x none; set nS := V.n none
    obtain ⟨_, _, hgnS, hredS⟩ :=
      neg_eq_norm_smul_of_unitNormal_constraints (hGN none) (hNUnit none) (hGNSq none)
    have hgnS' : ⟪-gS, nS⟫_ℝ = ‖gS‖ := by simpa only [fwIStarToKStar_none] using hgnS
    have h1 : ∀ j : Fin N, ⟪-gS, V.z j - xS⟫_ℝ ≤ 0 := fun j ↦ by
      have hj := hN1 none (some j)
      simp only [fwIStarToKStar_none, fwExtBoundaryPt_some, fwExtBoundaryPt_none] at hj
      have hle : ⟪-gS, V.n (some j)⟫_ℝ ≤ ⟪-gS, nS⟫_ℝ := by
        simpa only [fwIStarToKStar_none] using hredS (V.n (some j)) (hNUnit (some j))
      rw [show (V.z j - (1 / β) • V.n (some j)) - (xS - (1 / β) • nS) =
        (V.z j - xS) + (1 / β) • (nS - V.n (some j)) by module,
        inner_add_right, real_inner_smul_right, inner_sub_right] at hj
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / β) (sub_nonneg.2 hle)
      rw [inner_sub_right] at hj ⊢; linarith
    have hx0_le : ⟪-gS, V.x (some 0) - xS⟫_ℝ ≤ 0 := by
      have h0 := hN2 none (some 0); simp only [fwIStarToKStar_none, fwExtBoundaryPt_none] at h0
      rw [show V.w (some 0) - (xS - (1 / β) • nS) = (V.w (some 0) - xS) + (1 / β) • nS by module,
        inner_add_right, real_inner_smul_right] at h0
      change ⟪-gS, V.w (some 0) - xS⟫_ℝ + 1 / β * ⟪-gS, nS⟫_ℝ ≤ 0 at h0; rw [hgnS'] at h0
      have hxw : ‖V.x (some 0) - V.w (some 0)‖ ≤ 1 / β := by
        nlinarith [hDistXW (some 0), norm_nonneg (V.x (some 0) - V.w (some 0)),
          show (0 : ℝ) ≤ 1 / β by positivity]
      have hcs : ⟪-gS, V.x (some 0) - V.w (some 0)⟫_ℝ ≤ ‖gS‖ * (1 / β) :=
        (real_inner_le_norm _ _).trans
          (by rw [norm_neg]; exact mul_le_mul_of_nonneg_left hxw (norm_nonneg gS))
      rw [show V.x (some 0) - xS = (V.x (some 0) - V.w (some 0)) + (V.w (some 0) - xS) by abel,
        inner_add_right]; linarith
    have hxk_le : ∀ k : Fin (N + 1), ⟪-gS, V.x (some k) - xS⟫_ℝ ≤ 0 := fun k ↦ by
      induction k using Fin.induction with
      | zero => exact hx0_le
      | succ m ihm =>
        rw [hStep m, show (1 - h m) • V.x (some m.castSucc) + h m • V.z m - xS =
          (1 - h m) • (V.x (some m.castSucc) - xS) + h m • (V.z m - xS) by
            rw [← one_smul ℝ xS, ← sub_add_cancel 1 (h m)]; module,
          inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hh m).2) ihm)
          (mul_nonpos_of_nonneg_of_nonpos (hh m).1 (h1 m))
    intro hg0
    have hf1 := hFunc none (some idx.castSucc); have hf2 := hFunc (some idx.castSucc) none
    rw [hg0] at hf1 hf2
    simp only [sub_zero, zero_sub, norm_neg, inner_zero_left, add_zero] at hf1 hf2
    have := hxk_le idx.castSucc; rw [inner_neg_left] at this
    have hsq_le : (1 / L) * ‖gS‖ ^ 2 ≤ 0 := by
      have : 1 / (2 * L) * ‖gS‖ ^ 2 + 1 / (2 * L) * ‖gS‖ ^ 2 = (1 / L) * ‖gS‖ ^ 2 := by
        field_simp [hL.ne']; ring
      linarith
    exact hgStar (norm_eq_zero.1
      (by nlinarith [nonpos_of_mul_nonpos_right hsq_le (by positivity), norm_nonneg gS]))

/-- **Exact PEP equivalence (`Eqn:OptFWInfinite` vs `Eqn:OptFWFinite`)**:
for smooth convex functions (`μ = 0, 0 < L < ∞`) over `β`-smooth convex sets (`α = 0, 0 < β < ∞`,
`2 / β ≤ D`) with `h_i ∈ [0, 1]`, the exterior infinite-dimensional PEP value equals `pFWQCQP`. -/
theorem pFWInfiniteExt_eq_pFWQCQP {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {N : ℕ} {h : Fin N → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0 : ℝ) 1)
    {L β D : ℝ} (hL : 0 < L) (hβ : 0 < β) (hD : 2 / β ≤ D) :
    pFWInfiniteExt E N h 0 (ENNReal.ofReal L) 0 (ENNReal.ofReal β) (ENNReal.ofReal D) =
      pFWQCQP E N h L β D := by
  set L' := ENNReal.ofReal L; set β' := ENNReal.ofReal β; set D' := ENNReal.ofReal D
  have hLt : L' ≠ ⊤ := ENNReal.ofReal_ne_top; have hβ0 : β' ≠ 0 := (ENNReal.ofReal_pos.2 hβ).ne'
  have hDt : D' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD_toReal : D'.toReal = D := ENNReal.toReal_ofReal (le_trans (by positivity) hD)
  have hrSm : β'⁻¹.toReal = 1 / β := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hβ.le, one_div]
  have h2div : 2 * (1 / β) = 2 / β := by ring
  have hD_ge : D' = ⊤ ∨ 2 * β'⁻¹.toReal ≤ D'.toReal :=
    Or.inr (by rw [hrSm, hD_toReal, h2div]; exact hD)
  have hslack0 : interpSlack β' 0 = 0 := by
    rw [interpSlack_def, hrSm]; exact max_eq_left (by linarith [show 0 ≤ 1 / β by positivity])
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨φ, C, x₀, xStar, z, hI, hgStar, rfl⟩
    have hI' := hI; rcases hI' with ⟨hφ, hC, hx₀, hxStar, hminStar, horacle⟩
    obtain ⟨hcoe, _, _, _, _⟩ := inFuncClass_real_regularity hLt hφ
    set x := fwPointsExt x₀ xStar h z; set g := fun k ↦ ∇ (fun w ↦ (φ w).toReal) (x k)
    set fVal := fun k ↦ (φ (x k)).toReal
    have hg_ne : ∀ i : Option (Fin N), fwExtNormalVec g i ≠ 0 := fun i ↦ by
      rw [fwExtNormalVec_apply, neg_ne_zero]
      exact fw_ext_grad_ne_zero hLt hφ hC hx₀ hminStar hh (fun j ↦ (horacle j).1) hgStar _
    obtain ⟨_, hFunc⟩ :=
      (fw_interpol_ext_iff hLt x₀ xStar h z g fVal).1 ⟨φ, C, ⟨hI, fun k ↦ ⟨hcoe (x k), rfl⟩⟩⟩
    have hFuncIneq := (funcInterp_zero_lt_iff hL).1 hFunc
    have hSetFull : IsSetInterpolable 0 β' D' (fwExtBoundaryPt xStar z) (fwExtNormalVec g)
        x (fun _ ↦ 0) := by
      rw [isSetInterpolable_iff]; refine ⟨C, hC, fun idx ↦ ?_, fun k ↦ by
        simpa [deltaInterior_zero] using match k with
          | none => hxStar
          | some m => fwIterates_mem_of_convex (inSetClass_convex hC) hx₀ hh
            (fun j ↦ (horacle j).1) m⟩
      cases idx with
      | none => exact ⟨hxStar, (neg_grad_mem_normalCone_iff_isMinOn hLt hφ (inSetClass_convex hC)
          hxStar).2 hminStar⟩
      | some i => exact ⟨(horacle i).1, neg_mem_normalCone_iff_isMinOn_inner.2 (horacle i)⟩
    obtain ⟨w, hS1, hS2, hS3, hS456⟩ :=
      (cor_interp_smooth hβ0 hg_ne (fun _ ↦ le_rfl) hD_ge).1 hSetFull
    rcases hS456 with hD_top | ⟨hS4, hS5, hS6⟩; · exact absurd hD_top hDt
    let n : Option (Fin N) → E := fun i ↦ unitVec (-g (fwIStarToKStar i))
    have hng : ∀ i : Option (Fin N), -g (fwIStarToKStar i) = ‖g (fwIStarToKStar i)‖ • n i :=
      fun i ↦ by dsimp only [n]; rw [unitVec_def, norm_neg,
        smul_inv_smul₀ (norm_pos_iff.2 (neg_ne_zero.1 (hg_ne i))).ne']
    let V : FWQCQPVars E N := ⟨x, g, fVal, fwMinGap φ x₀ xStar h z + fVal none, w, z, n⟩
    refine le_sSup ⟨V, ?_, hgStar, by dsimp only [V]; ring_nf⟩
    refine ⟨fun k ↦ ?_, fun k l ↦ by linarith [hFuncIneq k l], fun _ ↦ rfl,
      fun i j ↦ ?_, fun i k ↦ ?_, fun k ↦ ?_, fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_,
      fun i ↦ ((unitNormal_constraints_iff (neg_ne_zero.1 (hg_ne i))).2 rfl).1,
      fun i ↦ ((unitNormal_constraints_iff (neg_ne_zero.1 (hg_ne i))).2 rfl).2.1,
      fun i ↦ ((unitNormal_constraints_iff (neg_ne_zero.1 (hg_ne i))).2 rfl).2.2⟩
    · have hle := Finset.inf'_le (fun m : Fin (N + 1) ↦
        (φ (fwIterates x₀ h z m)).toReal - (φ xStar).toReal) (Finset.mem_univ k)
      change fwMinGap φ x₀ xStar h z ≤ fVal (some k) - fVal none at hle; linarith
    · rw [hng i, real_inner_smul_left]; have h1 := hS1 i j; rw [hrSm] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h1
    · rw [hng i, real_inner_smul_left]; have h2 := hS2 i k
      rw [hrSm, hslack0, zero_smul, add_zero] at h2
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h2
    · exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hrSm, hslack0] using hS3 k) 2
    · have h4 := hS4 i j; rw [hrSm, hD_toReal, h2div] at h4
      exact pow_le_pow_left₀ (norm_nonneg _) h4 2
    · have h5 := hS5 i k; rw [hrSm, hD_toReal, hslack0, sub_zero, h2div] at h5
      exact pow_le_pow_left₀ (norm_nonneg _) h5 2
    · have h6 := hS6 k l; rw [hrSm, hD_toReal, hslack0, sub_zero, sub_zero, h2div] at h6
      exact pow_le_pow_left₀ (norm_nonneg _) h6 2
  · rintro _ ⟨V, hFeas, hgStar, rfl⟩
    have hg_ne : ∀ i : Option (Fin N), fwExtNormalVec V.g i ≠ 0 := fun i ↦ by
      rw [fwExtNormalVec_apply, neg_ne_zero]
      exact qcqp_grad_ne_zero_of_grad_star_ne_zero hh hL hβ hFeas hgStar i
    rcases hFeas with ⟨hfMin, hFunc, hStep, hN1, hN2, hDistXW, hD4, hD5, hD6, hGN, hNUnit, hGNSq⟩
    have hx_eq : V.x = fwPointsExt (V.x (some 0)) (V.x none) h V.z := by
      ext k; cases k with | none => rfl | some m =>
        simp only [fwPointsExt_some]; induction m using Fin.induction with
        | zero => simp | succ i ih => rw [hStep i, ih, fwIterates_succ]
    have hn_eq : ∀ i : Option (Fin N), V.n i = unitVec (fwExtNormalVec V.g i) := fun i ↦
      (unitNormal_constraints_iff (neg_ne_zero.1 (hg_ne i))).1 ⟨hGN i, hNUnit i, hGNSq i⟩
    have hSetFull : IsSetInterpolable 0 β' D' (fwExtBoundaryPt (V.x none) V.z)
        (fwExtNormalVec V.g) V.x (fun _ ↦ 0) := by
      refine (cor_interp_smooth hβ0 hg_ne (fun _ ↦ le_rfl) hD_ge).2 ⟨V.w, ?_, ?_, ?_, Or.inr ?_⟩
      · intro i j; have h1 := hN1 i j
        rw [(neg_eq_norm_smul_of_unitNormal_constraints (hGN i) (hNUnit i) (hGNSq i)).1,
          real_inner_smul_left] at h1
        simpa only [hrSm, ← hn_eq] using
          nonpos_of_mul_nonpos_right h1 (norm_pos_iff.2 (neg_ne_zero.1 (hg_ne i)))
      · intro i k; have h2 := hN2 i k
        rw [(neg_eq_norm_smul_of_unitNormal_constraints (hGN i) (hNUnit i) (hGNSq i)).1,
          real_inner_smul_left] at h2
        simpa only [hrSm, hslack0, zero_smul, add_zero, ← hn_eq] using
          nonpos_of_mul_nonpos_right h2 (norm_pos_iff.2 (neg_ne_zero.1 (hg_ne i)))
      · intro k; rw [hrSm, hslack0, sub_zero, add_zero]
        nlinarith [hDistXW k, norm_nonneg (V.x k - V.w k), show (0 : ℝ) ≤ 1 / β by positivity]
      · have hD0 : 0 ≤ D - 2 / β := by linarith
        refine ⟨fun i j ↦ ?_, fun i k ↦ ?_, fun k l ↦ ?_⟩
        · rw [hrSm, hD_toReal, ← hn_eq i, ← hn_eq j, h2div]
          nlinarith [hD4 i j, norm_nonneg ((fwExtBoundaryPt (V.x none) V.z i - (1 / β) • V.n i) -
            (fwExtBoundaryPt (V.x none) V.z j - (1 / β) • V.n j))]
        · rw [hrSm, hD_toReal, hslack0, sub_zero, ← hn_eq i, h2div]
          nlinarith [hD5 i k,
            norm_nonneg ((fwExtBoundaryPt (V.x none) V.z i - (1 / β) • V.n i) - V.w k)]
        · rw [hrSm, hD_toReal, hslack0, sub_zero, sub_zero, h2div]
          nlinarith [hD6 k l, norm_nonneg (V.w k - V.w l)]
    have hSetUnit : IsSetInterpolable 0 β' D' (fwExtBoundaryPt (V.x none) V.z)
        (fwExtNormalVec V.g) (fun _ : Unit ↦ V.x (some 0)) (fun _ : Unit ↦ 0) := by
      rw [isSetInterpolable_iff] at hSetFull ⊢
      rcases hSetFull with ⟨C, hC, hzv, hx_int⟩; exact ⟨C, hC, hzv, fun _ ↦ hx_int (some 0)⟩
    have hFuncInt : IsFuncInterpolable 0 L'
        (fwPointsExt (V.x (some 0)) (V.x none) h V.z) V.g V.f := by
      rw [← hx_eq, funcInterp_zero_lt_iff hL]; intro k l; linarith [hFunc k l]
    obtain ⟨φ, C, hInst, hmatch⟩ :=
      (fw_interpol_ext_iff hLt (V.x (some 0)) (V.x none) h V.z V.g V.f).2 ⟨hSetUnit, hFuncInt⟩
    have hgStar_φ : ∇ (fun w ↦ (φ w).toReal) (V.x none) ≠ 0 := by
      have h0 := (hmatch none).2; rw [fwPointsExt_none] at h0; rwa [h0]
    have hgap_ge : V.fMin - V.f none ≤ fwMinGap φ (V.x (some 0)) (V.x none) h V.z := by
      dsimp only [fwMinGap]; rw [Finset.le_inf'_iff]; intro k _
      have hfk := congrArg EReal.toReal (hmatch (some k)).1
      have hf0 := congrArg EReal.toReal (hmatch none).1
      simp only [fwPointsExt_some, fwPointsExt_none, EReal.toReal_coe] at hfk hf0
      rw [hfk, hf0]; linarith [hfMin k]
    exact (EReal.coe_le_coe_iff.2 hgap_ge).trans
      (le_sSup ⟨φ, C, V.x (some 0), V.x none, V.z, hInst, hgStar_φ, rfl⟩)

end FiniteQCQP

section GramAndRelaxations

/-- Column index of the `(4N + 6)`-column Gram matrix `Λ` in `FrankWolfe.tex` (Section 5.1,
lines 58–60, with `x_★ = 0`): `x₀`, `g_k`, `z_i`, `n_i`, and `w_k`. -/
inductive FWGramIdx (N : ℕ) : Type
  | x0 : FWGramIdx N | g : Option (Fin (N + 1)) → FWGramIdx N | z : Fin N → FWGramIdx N
  | n : Option (Fin N) → FWGramIdx N | w : Option (Fin (N + 1)) → FWGramIdx N
  deriving DecidableEq

/-- Canonical equivalence decomposing `FWGramIdx N` into a disjoint sum of its five blocks. -/
def fwGramIdxSumEquiv (N : ℕ) :
    FWGramIdx N ≃ Unit ⊕ Option (Fin (N + 1)) ⊕ Fin N ⊕ Option (Fin N) ⊕ Option (Fin (N + 1)) where
  toFun | .x0 => Sum.inl () | .g k => Sum.inr (Sum.inl k) | .z i => Sum.inr (Sum.inr (Sum.inl i))
        | .n i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .w k => Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))
  invFun | Sum.inl () => .x0 | Sum.inr (Sum.inl k) => .g k | Sum.inr (Sum.inr (Sum.inl i)) => .z i
         | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .n i
         | Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) => .w k
  left_inv idx := by cases idx <;> rfl
  right_inv s := by rcases s with ⟨⟩ | k | i | i | k <;> rfl

/-- `Fintype` instance on `FWGramIdx N`. -/
instance instFintypeFWGramIdx (N : ℕ) : Fintype (FWGramIdx N) :=
  Fintype.ofEquiv _ (fwGramIdxSumEquiv N).symm

/-- `FWGramIdx N` has cardinality `4N + 6` (`FrankWolfe.tex`, lines 58–60). -/
@[simp] theorem card_fwGramIdx (N : ℕ) : Fintype.card (FWGramIdx N) = 4 * N + 6 := by
  rw [Fintype.card_congr (fwGramIdxSumEquiv N)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_option, Fintype.card_fin]; omega

/-- Bilinear Gram trace evaluation `Tr(G (u ⊙ v))` for selection vectors `u, v : m → ℝ`. -/
@[expose] noncomputable def gramEval {m : Type*} [Fintype m] (G : Matrix m m ℝ) (u v : m → ℝ) : ℝ :=
  (G * symOuterProduct u v).trace

/-- Definitional unfolding of `gramEval`. -/
theorem gramEval_def {m : Type*} [Fintype m] (G : Matrix m m ℝ) (u v : m → ℝ) :
    gramEval G u v = (G * symOuterProduct u v).trace := by rfl

/-- Evaluating `gramEval` on the zero matrix yields `0`. -/
@[simp] theorem gramEval_zero {m : Type*} [Fintype m] (u v : m → ℝ) :
    gramEval (0 : Matrix m m ℝ) u v = 0 := by
  rw [gramEval_def, Matrix.zero_mul, Matrix.trace_zero]

/-- Left negation identity for `gramEval`: `Tr(G ((-u) ⊙ v)) = -Tr(G (u ⊙ v))`. -/
theorem gramEval_neg_left {m : Type*} [Fintype m] (G : Matrix m m ℝ) (u v : m → ℝ) :
    gramEval G (-u) v = -gramEval G u v := by
  rw [gramEval_def, gramEval_def, show symOuterProduct (-u) v = -symOuterProduct u v by
    ext i j; simp [symOuterProduct_apply]; ring, Matrix.mul_neg, Matrix.trace_neg]

/-- Fundamental Gram-trace identity `Tr(gram(vec) (u ⊙ v)) = ⟪∑ a, u_a vec_a, ∑ b, v_b vec_b⟫_ℝ`
(`Appendix.tex`). -/
theorem gramEval_gram {E m : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype m]
    (vec : m → E) (u v : m → ℝ) :
    gramEval (Matrix.gram ℝ vec) u v = ⟪∑ a : m, u a • vec a, ∑ b : m, v b • vec b⟫_ℝ := by
  rw [gramEval_def, Matrix.trace, sum_inner]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.gram_apply, symOuterProduct_apply,
    inner_sum, real_inner_smul_left, real_inner_smul_right]
  have h1 : ∑ a : m, ∑ b : m, ⟪vec a, vec b⟫_ℝ * ((1 / 2) * (u b * v a + v b * u a)) =
      (1 / 2) * (∑ a : m, ∑ b : m, u b * (v a * ⟪vec a, vec b⟫_ℝ)) +
        (1 / 2) * (∑ a : m, ∑ b : m, u a * (v b * ⟪vec a, vec b⟫_ℝ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hswap : (∑ a : m, ∑ b : m, u b * (v a * ⟪vec a, vec b⟫_ℝ)) =
      ∑ a : m, ∑ b : m, u a * (v b * ⟪vec a, vec b⟫_ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [real_inner_comm (vec a) (vec b)]
  rw [h1, hswap, ← two_mul, ← mul_assoc]; norm_num
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

section MatrixSqrtFactor
open scoped MatrixOrder

/-- Every real positive semidefinite `m × m` matrix `G` factors via `CFC.sqrt` into the Gram
matrix of `m` vectors in `EuclideanSpace ℝ (Fin d)` whenever `Fintype.card m ≤ d`. -/
theorem exists_gram_eq_of_posSemidef {m : Type*} [Fintype m] {d : ℕ}
    (hd : Fintype.card m ≤ d) {G : Matrix m m ℝ} (hG : G.PosSemidef) :
    ∃ vec : m → EuclideanSpace ℝ (Fin d), Matrix.gram ℝ vec = G := by
  classical
  let emb : m ↪ Fin d := (Fintype.equivFin m).toEmbedding.trans (Fin.castLEEmb hd)
  let basisVec : m → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ WithLp.toLp 2 (fun j : Fin d ↦ if j = emb c then (1 : ℝ) else 0)
  have hortho : ∀ c₁ c₂ : m, ⟪basisVec c₁, basisVec c₂⟫_ℝ = if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂; rw [PiLp.inner_apply]; simp only [basisVec]; split_ifs with hc
    · subst hc; simp [emb]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = emb c₁ <;> simp [hj, emb.injective.ne hc]
  let S : Matrix m m ℝ := CFC.sqrt G
  have hfact : S * Sᵀ = G := Matrix.PosSemidef.sqrt_mul_transpose_sqrt hG
  refine ⟨fun a ↦ ∑ c : m, S a c • basisVec c, ?_⟩
  ext a b; rw [Matrix.gram_apply, ← hfact, Matrix.mul_apply, sum_inner]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hortho, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]; ring

end MatrixSqrtFactor

/-- For any PSD matrix `G`, `gramEval G u u ≥ 0` and `(gramEval G u v)^2 ≤ gramEval G u u *
gramEval G v v` (PSD Cauchy–Schwarz). -/
theorem gramEval_psd_bounds {m : Type*} [Fintype m] {G : Matrix m m ℝ} (hG : G.PosSemidef)
    (u v : m → ℝ) :
    0 ≤ gramEval G u u ∧ (gramEval G u v) ^ 2 ≤ gramEval G u u * gramEval G v v := by
  obtain ⟨vec, rfl⟩ := exists_gram_eq_of_posSemidef (le_rfl : Fintype.card m ≤ Fintype.card m) hG
  rw [gramEval_gram, gramEval_gram, gramEval_gram, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  refine ⟨sq_nonneg _, ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (∑ a : m, u a • vec a) (∑ b : m, v b • vec b)) 2
  rwa [sq_abs, mul_pow] at hsq

/-- Selection vector for `g_k` (`k ∈ K_★`) in `FWGramIdx N → ℝ`. -/
@[expose] def fwSelG {N : ℕ} (k : Option (Fin (N + 1))) : FWGramIdx N → ℝ := Pi.single (.g k) 1
/-- Selection vector for `n_i` (`i ∈ I_★`) in `FWGramIdx N → ℝ`. -/
@[expose] def fwSelN {N : ℕ} (i : Option (Fin N)) : FWGramIdx N → ℝ := Pi.single (.n i) 1
/-- Selection vector for `w_k` (`k ∈ K_★`) in `FWGramIdx N → ℝ`. -/
@[expose] def fwSelW {N : ℕ} (k : Option (Fin (N + 1))) : FWGramIdx N → ℝ := Pi.single (.w k) 1
/-- Selection vector for `z_i` (`i ∈ I_★`, with `z_★ = x_★ = 0`) in `FWGramIdx N → ℝ`. -/
@[expose] def fwSelZExt {N : ℕ} : Option (Fin N) → FWGramIdx N → ℝ
  | none => 0 | some i => Pi.single (.z i) 1
/-- Selection vector for `x_k` (`k ∈ K_★`, with `x_★ = 0`) generated recursively along `h`. -/
@[expose] def fwSelX {N : ℕ} (h : Fin N → ℝ) : Option (Fin (N + 1)) → FWGramIdx N → ℝ :=
  fwPointsExt (Pi.single .x0 1) 0 h (fun i ↦ Pi.single (.z i) 1)
/-- Selection vector for the smooth ball center `z_i - (1 / β) n_i` (`i ∈ I_★`). -/
@[expose] noncomputable def fwSelCenter {N : ℕ} (β : ℝ) (i : Option (Fin N)) : FWGramIdx N → ℝ :=
  fwSelZExt i - (1 / β) • fwSelN i

/-- Gram-lifted decision variables `(G, f, fMin)` with `G ∈ S_+^{4N+6}` and
`F = [f_0 | ... | f_N | f_min]` (normalized at `x_★ = 0, f_★ = 0`, `FrankWolfe.tex` §5.1). -/
structure FWGramVars (N : ℕ) where
  /-- Positive semidefinite `(4N + 6) × (4N + 6)` Gram matrix `G`. -/
  G : Matrix (FWGramIdx N) (FWGramIdx N) ℝ
  /-- Iterate function values `f_0, ..., f_N` (with `f_★ = 0`). -/
  f : Fin (N + 1) → ℝ
  /-- Lower-bound objective variable `f_min`. -/
  fMin : ℝ

/-- Extended function-value lookup `k ∈ K_★ ↦ f_k` with `f_★ = 0` for `W : FWGramVars N`. -/
@[expose] def fwGramVal {N : ℕ} (W : FWGramVars N) : Option (Fin (N + 1)) → ℝ
  | none => 0 | some k => W.f k

/-- Linear-SDP base constraints of the Gram-lifted Frank–Wolfe PEP (`FrankWolfe.tex`, lines 55–62),
comprising `G ⪰ 0`, all linear constraints in `(G, F)`, and the explicit relaxation constraints
`⟪-g_i, n_j⟫ ≤ ⟪-g_i, n_i⟫` for all `i, j ∈ I_★` (`FrankWolfe.tex:62`). -/
@[expose] def IsFWGramBaseFeasible {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ) (W : FWGramVars N) : Prop :=
  W.G.PosSemidef ∧ (∀ k : Fin (N + 1), W.fMin - W.f k ≤ 0) ∧
  (∀ k l : Option (Fin (N + 1)), fwGramVal W k - fwGramVal W l +
    gramEval W.G (fwSelG k) (fwSelX h l - fwSelX h k) +
    (1 / (2 * L)) * gramEval W.G (fwSelG k - fwSelG l) (fwSelG k - fwSelG l) ≤ 0) ∧
  (∀ i j : Option (Fin N),
    gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelCenter β j - fwSelCenter β i) ≤ 0) ∧
  (∀ (i : Option (Fin N)) (k : Option (Fin (N + 1))),
    gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelW k - fwSelCenter β i) ≤ 0) ∧
  (∀ k : Option (Fin (N + 1)),
    gramEval W.G (fwSelX h k - fwSelW k) (fwSelX h k - fwSelW k) ≤ (1 / β) ^ 2) ∧
  (∀ i j : Option (Fin N), gramEval W.G (fwSelCenter β i - fwSelCenter β j)
    (fwSelCenter β i - fwSelCenter β j) ≤ (D - 2 / β) ^ 2) ∧
  (∀ (i : Option (Fin N)) (k : Option (Fin (N + 1))),
    gramEval W.G (fwSelCenter β i - fwSelW k) (fwSelCenter β i - fwSelW k) ≤ (D - 2 / β) ^ 2) ∧
  (∀ k l : Option (Fin (N + 1)),
    gramEval W.G (fwSelW k - fwSelW l) (fwSelW k - fwSelW l) ≤ (D - 2 / β) ^ 2) ∧
  (∀ i : Option (Fin N), gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelN i) ≤ 0) ∧
  (∀ i : Option (Fin N), gramEval W.G (fwSelN i) (fwSelN i) = 1) ∧
  (∀ i j : Option (Fin N),
    gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelN j) ≤
      gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelN i))

/-- Exact Gram-lifted nonconvex PEP feasibility (`FrankWolfe.tex`, lines 55–62): base linear-SDP
constraints together with `‖g_★‖^2 > 0` and the quadratic equality `⟪g_i, n_i⟫^2 = ‖g_i‖^2`. -/
@[expose] def IsFWGramExactFeasible {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ) (W : FWGramVars N) : Prop :=
  IsFWGramBaseFeasible h L β D W ∧ 0 < gramEval W.G (fwSelG none) (fwSelG none) ∧
  ∀ i : Option (Fin N),
    (gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelN i)) ^ 2 =
      gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i))

/-- Exact Gram-lifted PEP optimal value `p_FW^Gram(N; θ) ∈ EReal`. -/
@[expose] noncomputable def pFWGramExact (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) : EReal :=
  sSup {v : EReal | ∃ W : FWGramVars N, IsFWGramExactFeasible h L β D W ∧ v = (W.fMin : EReal)}

private lemma evalVec_single {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (vec : FWGramIdx N → E) (a : FWGramIdx N) :
    (∑ c : FWGramIdx N, (Pi.single a (1 : ℝ) : FWGramIdx N → ℝ) c • vec c) = vec a := by
  rw [Fintype.sum_eq_single a]; · simp
  · intro x hne; rw [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hne, zero_smul]

private lemma evalVec_fwSelX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
    (vec : FWGramIdx N → E) (h : Fin N → ℝ) (k : Option (Fin (N + 1))) :
    (∑ c : FWGramIdx N, fwSelX h k c • vec c) =
      fwPointsExt (vec .x0) 0 h (fun i ↦ vec (.z i)) k := by
  cases k with | none => simp [fwSelX] | some m =>
    simp only [fwSelX, fwPointsExt_some]; induction m using Fin.induction with
    | zero => simp [evalVec_single vec .x0]
    | succ i ih =>
      rw [fwIterates_succ, fwIterates_succ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ih, evalVec_single]

private lemma evalVec_fwSelCenter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (vec : FWGramIdx N → E) (β : ℝ) (i : Option (Fin N)) :
    (∑ c : FWGramIdx N, fwSelCenter β i c • vec c) =
      fwExtBoundaryPt 0 (fun j ↦ vec (.z j)) i - (1 / β) • vec (.n i) := by
  rw [fwSelCenter]; simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; congr 1
  · cases i with | none => simp [fwSelZExt] | some j => simp [fwSelZExt, evalVec_single vec (.z j)]
  · simp only [fwSelN, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, evalVec_single]

private lemma gramEval_gram_fwCore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (vec : FWGramIdx N → E) (h : Fin N → ℝ) (β : ℝ) :
    let x := fwPointsExt (vec .x0) 0 h (fun i ↦ vec (.z i))
    let zS := fwExtBoundaryPt (0 : E) (fun j ↦ vec (.z j))
    (∀ k l, gramEval (Matrix.gram ℝ vec) (fwSelG k) (fwSelX h l - fwSelX h k) =
      ⟪vec (.g k), x l - x k⟫_ℝ) ∧
    (∀ k l, gramEval (Matrix.gram ℝ vec) (fwSelG k - fwSelG l) (fwSelG k - fwSelG l) =
      ‖vec (.g k) - vec (.g l)‖ ^ 2) ∧
    (∀ i j, gramEval (Matrix.gram ℝ vec) (-fwSelG (fwIStarToKStar i))
        (fwSelCenter β j - fwSelCenter β i) =
      ⟪-vec (.g (fwIStarToKStar i)),
        (zS j - (1 / β) • vec (.n j)) - (zS i - (1 / β) • vec (.n i))⟫_ℝ) ∧
    (∀ i k, gramEval (Matrix.gram ℝ vec) (-fwSelG (fwIStarToKStar i)) (fwSelW k - fwSelCenter β i) =
      ⟪-vec (.g (fwIStarToKStar i)), vec (.w k) - (zS i - (1 / β) • vec (.n i))⟫_ℝ) ∧
    (∀ k, gramEval (Matrix.gram ℝ vec) (fwSelX h k - fwSelW k) (fwSelX h k - fwSelW k) =
      ‖x k - vec (.w k)‖ ^ 2) ∧
    (∀ i j, gramEval (Matrix.gram ℝ vec) (fwSelCenter β i - fwSelCenter β j)
        (fwSelCenter β i - fwSelCenter β j) =
      ‖(zS i - (1 / β) • vec (.n i)) - (zS j - (1 / β) • vec (.n j))‖ ^ 2) ∧
    (∀ i k, gramEval (Matrix.gram ℝ vec) (fwSelCenter β i - fwSelW k) (fwSelCenter β i - fwSelW k) =
      ‖(zS i - (1 / β) • vec (.n i)) - vec (.w k)‖ ^ 2) ∧
    (∀ k l, gramEval (Matrix.gram ℝ vec) (fwSelW k - fwSelW l) (fwSelW k - fwSelW l) =
      ‖vec (.w k) - vec (.w l)‖ ^ 2) ∧
    (∀ i, gramEval (Matrix.gram ℝ vec) (fwSelG (fwIStarToKStar i)) (fwSelN i) =
      ⟪vec (.g (fwIStarToKStar i)), vec (.n i)⟫_ℝ) ∧
    (∀ i, gramEval (Matrix.gram ℝ vec) (fwSelN i) (fwSelN i) = ‖vec (.n i)‖ ^ 2) ∧
    (∀ k, gramEval (Matrix.gram ℝ vec) (fwSelG k) (fwSelG k) = ‖vec (.g k)‖ ^ 2) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
  simp only [gramEval_gram, Pi.sub_apply, Pi.neg_apply, sub_smul, neg_smul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, fwSelG, fwSelN, fwSelW, evalVec_single, evalVec_fwSelX,
    evalVec_fwSelCenter, real_inner_self_eq_norm_sq]

/-- **Dimension-independent Gram lifting bound (`Rem:DimensionBound`)**:
in any real inner product space `E`, `pFWQCQP E N h L β D ≤ pFWGramExact N h L β D`. -/
theorem pFWQCQP_le_pFWGramExact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) :
    pFWQCQP E N h L β D ≤ pFWGramExact N h L β D := by
  refine sSup_le ?_; rintro _ ⟨V, hFeas, hgStar, rfl⟩
  rcases hFeas with ⟨hfMin, hFunc, hStep, hN1, hN2, hDistXW, hD4, hD5, hD6, hGN, hNUnit, hGNSq⟩
  set xS := V.x none; set fS := V.f none
  let vec : FWGramIdx N → E := fun idx ↦ match idx with
    | .x0 => V.x (some 0) - xS | .g k => V.g k | .z i => V.z i - xS
    | .n i => V.n i | .w k => V.w k - xS
  have hx_shift : ∀ k : Option (Fin (N + 1)),
      fwPointsExt (vec .x0) 0 h (fun i ↦ vec (.z i)) k = V.x k - xS := fun k ↦ by
    cases k with | none => simp [xS] | some m =>
      simp only [fwPointsExt_some]; induction m using Fin.induction with
      | zero => simp [vec] | succ i ih =>
        rw [fwIterates_succ, ih, hStep i]; dsimp only [vec]
        rw [← one_smul ℝ xS, ← sub_add_cancel 1 (h i)]; module
  have hz_shift : ∀ i : Option (Fin N),
      fwExtBoundaryPt (0 : E) (fun j ↦ vec (.z j)) i = fwExtBoundaryPt xS V.z i - xS :=
    fun i ↦ by cases i <;> simp [vec, xS]
  let W : FWGramVars N := ⟨Matrix.gram ℝ vec, fun k ↦ V.f (some k) - fS, V.fMin - fS⟩
  have hf_shift : ∀ k : Option (Fin (N + 1)), fwGramVal W k = V.f k - fS :=
    fun k ↦ by cases k <;> simp [fwGramVal, W, fS]
  refine le_sSup ⟨W, ?_, rfl⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := gramEval_gram_fwCore vec h β
  dsimp only [IsFWGramExactFeasible, IsFWGramBaseFeasible, W]
  have hgn_gram : ∀ (i j : Option (Fin N)),
      gramEval (Matrix.gram ℝ vec) (-fwSelG (fwIStarToKStar i)) (fwSelN j) =
        ⟪-V.g (fwIStarToKStar i), V.n j⟫_ℝ := fun i j ↦ by
    rw [gramEval_neg_left, inner_neg_left]
    simp only [gramEval_gram, fwSelG, fwSelN, evalVec_single]; rfl
  refine ⟨⟨Matrix.posSemidef_gram ℝ vec, fun k ↦ by linarith [hfMin k],
    fun k l ↦ by rw [hf_shift k, hf_shift l, c1 k l, c2 k l, hx_shift k, hx_shift l]
                 dsimp only [vec]; simpa only [sub_sub_sub_cancel_right] using hFunc k l,
    fun i j ↦ by rw [c3 i j, hz_shift i, hz_shift j]; dsimp only [vec]
                 convert hN1 i j using 2; abel_nf,
    fun i k ↦ by rw [c4 i k, hz_shift i]; dsimp only [vec]
                 convert hN2 i k using 2; abel_nf,
    fun k ↦ by rw [c5 k, hx_shift k]; simpa only [vec, sub_sub_sub_cancel_right] using hDistXW k,
    fun i j ↦ by rw [c6 i j, hz_shift i, hz_shift j]; dsimp only [vec]
                 convert hD4 i j using 2; abel_nf,
    fun i k ↦ by rw [c7 i k, hz_shift i]; dsimp only [vec]; convert hD5 i k using 2; abel_nf,
    fun k l ↦ by rw [c8 k l]; simpa only [vec, sub_sub_sub_cancel_right] using hD6 k l,
    fun i ↦ by rw [c9 i]; exact hGN i, fun i ↦ by rw [c10 i]; exact hNUnit i,
    fun i j ↦ by
      rw [hgn_gram i j, hgn_gram i i]
      exact (neg_eq_norm_smul_of_unitNormal_constraints
        (hGN i) (hNUnit i) (hGNSq i)).2.2.2 (V.n j) (hNUnit j)⟩,
    by rw [c11 none]; exact sq_pos_of_pos (norm_pos_iff.2 hgStar),
    fun i ↦ by rw [c9 i, c11 (fwIStarToKStar i)]; exact hGNSq i⟩

/-- **High-dimensional Gram exactness (`FrankWolfe.tex`, lines 55–61)**:
when `4 * N + 6 ≤ d`, the Gram-lifted PEP optimal value `pFWGramExact` equals `pFWQCQP` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem pFWQCQP_eq_pFWGramExact_of_le_dim {N d : ℕ} (hd : 4 * N + 6 ≤ d)
    (h : Fin N → ℝ) (L β D : ℝ) :
    pFWQCQP (EuclideanSpace ℝ (Fin d)) N h L β D = pFWGramExact N h L β D := by
  refine le_antisymm (pFWQCQP_le_pFWGramExact N h L β D) (sSup_le ?_)
  rintro _ ⟨W, ⟨⟨hPSD, hfMin, hFunc, hN1, hN2, hDistXW, hD4, hD5, hD6, hGN, hNUnit, _⟩,
    hgStarPos, hGNSq⟩, rfl⟩
  obtain ⟨vec, hgram⟩ := exists_gram_eq_of_posSemidef ((card_fwGramIdx N).le.trans hd) hPSD
  rw [← hgram] at hFunc hN1 hN2 hDistXW hD4 hD5 hD6 hGN hNUnit hgStarPos hGNSq
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := gramEval_gram_fwCore vec h β
  let V : FWQCQPVars (EuclideanSpace ℝ (Fin d)) N :=
    ⟨fwPointsExt (vec .x0) 0 h (fun i ↦ vec (.z i)), fun k ↦ vec (.g k), fwGramVal W, W.fMin,
      fun k ↦ vec (.w k), fun i ↦ vec (.z i), fun i ↦ vec (.n i)⟩
  have hgStar : V.g none ≠ 0 := by
    rw [c11 none] at hgStarPos
    exact norm_ne_zero_iff.1 (by intro h0; rw [h0] at hgStarPos; simp at hgStarPos)
  refine le_sSup ⟨V, ?_, hgStar, by simp [V, fwGramVal]⟩; dsimp only [IsFWQCQPFeasible, V]
  refine ⟨hfMin, fun k l ↦ by simpa only [c1 k l, c2 k l] using hFunc k l, fun i ↦ by simp,
    fun i j ↦ by simpa only [fwPointsExt_none, c3 i j] using hN1 i j,
    fun i k ↦ by simpa only [fwPointsExt_none, c4 i k] using hN2 i k,
    fun k ↦ by simpa only [c5 k] using hDistXW k,
    fun i j ↦ by simpa only [fwPointsExt_none, c6 i j] using hD4 i j,
    fun i k ↦ by simpa only [fwPointsExt_none, c7 i k] using hD5 i k,
    fun k l ↦ by simpa only [c8 k l] using hD6 k l,
    fun i ↦ by simpa only [c9 i] using hGN i, fun i ↦ by simpa only [c10 i] using hNUnit i,
    fun i ↦ by simpa only [c9 i, c11 (fwIStarToKStar i)] using hGNSq i⟩

/-- **Drori–Teboulle Convex SDP Relaxation (`FrankWolfe.tex`, line 64)**:
relaxes `⟪g_i, n_i⟫^2 = ‖g_i‖^2` to `⟪g_i, n_i⟫^2 ≤ ‖g_i‖^2`. -/
@[expose] def IsFWGramDroriTeboulleFeasible {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ)
    (W : FWGramVars N) : Prop :=
  IsFWGramBaseFeasible h L β D W ∧ ∀ i : Option (Fin N),
    (gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelN i)) ^ 2 ≤
      gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i))

/-- Because `G ⪰ 0` and `Tr(G (n_i ⊙ n_i)) = 1`, `⟪g_i, n_i⟫^2 ≤ ‖g_i‖^2` is automatically
enforced by `IsFWGramBaseFeasible` (so the Drori–Teboulle relaxation is a pure linear SDP). -/
theorem isFWGramDroriTeboulleFeasible_iff_base {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ)
    (W : FWGramVars N) :
    IsFWGramDroriTeboulleFeasible h L β D W ↔ IsFWGramBaseFeasible h L β D W :=
  ⟨fun H ↦ H.1, fun hBase ↦ ⟨hBase, fun i ↦ by
    have hcs := (gramEval_psd_bounds hBase.1 (fwSelG (fwIStarToKStar i)) (fwSelN i)).2
    rwa [hBase.2.2.2.2.2.2.2.2.2.2.1 i, mul_one] at hcs⟩⟩

/-- Optimal value `p_{FW, relaxed} ∈ EReal` of the Drori–Teboulle convex SDP relaxation. -/
@[expose] noncomputable def pFWRelaxed (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) : EReal :=
  sSup {v : EReal | ∃ W : FWGramVars N,
    IsFWGramDroriTeboulleFeasible h L β D W ∧ v = (W.fMin : EReal)}

/-- **Soundness of the Drori–Teboulle SDP relaxation (`FrankWolfe.tex`, line 64)**:
`pFWRelaxed` upper-bounds both `pFWGramExact` and `pFWQCQP` (hence also `pFWInfiniteExt`). -/
theorem pFWGramExact_le_pFWRelaxed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) :
    pFWQCQP E N h L β D ≤ pFWGramExact N h L β D ∧
    pFWGramExact N h L β D ≤ pFWRelaxed N h L β D :=
  ⟨pFWQCQP_le_pFWGramExact N h L β D, sSup_le fun _ ⟨W, hEx, hv⟩ ↦
    hv ▸ le_sSup ⟨W, (isFWGramDroriTeboulleFeasible_iff_base h L β D W).2 hEx.1, rfl⟩⟩

/-- **`ψ`-Parameterized Linear SDP Subproblem `p̂_FW(ψ; θ)` (`FrankWolfe.tex`, lines 66–68)**:
fixes `‖g_i‖^2 = ψ_i` and `⟪-g_i, n_i⟫ = √ψ_i`, which are linear in `G`. -/
@[expose] noncomputable def IsFWGramPsiSubproblemFeasible {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ)
    (ψ : Option (Fin N) → ℝ) (W : FWGramVars N) : Prop :=
  IsFWGramBaseFeasible h L β D W ∧ ∀ i : Option (Fin N),
    gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i)) = ψ i ∧
    gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelN i) = Real.sqrt (ψ i)

/-- Optimal value `p̂_FW(ψ; θ) ∈ EReal` of the `ψ`-parameterized linear SDP subproblem. -/
@[expose] noncomputable def pFWSubproblem (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ)
    (ψ : Option (Fin N) → ℝ) : EReal :=
  sSup {v : EReal | ∃ W : FWGramVars N,
    IsFWGramPsiSubproblemFeasible h L β D ψ W ∧ v = (W.fMin : EReal)}

/-- **Soundness and exactness of `p̂_FW(ψ; θ)` (`FrankWolfe.tex`, lines 66–68)**:
every `ψ ≥ 0` with `ψ_★ > 0` yields a valid lower bound `pFWSubproblem ≤ pFWGramExact`, and
maximizing `pFWSubproblem` over all such `ψ` recovers `pFWGramExact` exactly. -/
theorem iSup_pFWSubproblem_eq_pFWGramExact (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ) :
    (∀ ψ : Option (Fin N) → ℝ, (∀ i, 0 ≤ ψ i) → 0 < ψ none →
      pFWSubproblem N h L β D ψ ≤ pFWGramExact N h L β D) ∧
    (⨆ (ψ : Option (Fin N) → ℝ) (_ : (∀ i, 0 ≤ ψ i) ∧ 0 < ψ none),
      pFWSubproblem N h L β D ψ) = pFWGramExact N h L β D := by
  have hle : ∀ ψ : Option (Fin N) → ℝ, (∀ i, 0 ≤ ψ i) → 0 < ψ none →
      pFWSubproblem N h L β D ψ ≤ pFWGramExact N h L β D := fun ψ hψ_nn hψ_star ↦ sSup_le <| by
    rintro _ ⟨W, ⟨hBase, hEq⟩, rfl⟩
    refine le_sSup ⟨W, ⟨hBase, ?_, fun i ↦ ?_⟩, rfl⟩
    · have h0 := (hEq none).1; rw [fwIStarToKStar_none] at h0; exact h0.symm ▸ hψ_star
    · obtain ⟨h1, h2⟩ := hEq i; rw [gramEval_neg_left] at h2
      rw [show gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelN i) = -Real.sqrt (ψ i) by linarith,
        h1, neg_sq, Real.sq_sqrt (hψ_nn i)]
  refine ⟨hle, le_antisymm (iSup₂_le fun ψ hψ ↦ hle ψ hψ.1 hψ.2) (sSup_le ?_)⟩
  rintro _ ⟨W, ⟨hBase, hgStarPos, hSq⟩, rfl⟩
  let ψ : Option (Fin N) → ℝ := fun i ↦
    gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i))
  have hψ_nn : ∀ i, 0 ≤ ψ i := fun i ↦
    (gramEval_psd_bounds hBase.1 (fwSelG (fwIStarToKStar i)) (fwSelN i)).1
  have hFeasPsi : IsFWGramPsiSubproblemFeasible h L β D ψ W := ⟨hBase, fun i ↦ ⟨rfl, by
    rw [gramEval_neg_left, ← Real.sqrt_sq (neg_nonneg.2 (hBase.2.2.2.2.2.2.2.2.2.1 i)), neg_sq,
      hSq i]⟩⟩
  exact (le_sSup ⟨W, hFeasPsi, rfl⟩ : (W.fMin : EReal) ≤ pFWSubproblem N h L β D ψ).trans
    (le_iSup₂ (f := fun ψ _ ↦ pFWSubproblem N h L β D ψ) ψ ⟨hψ_nn, hgStarPos⟩)

/-- **McCormick Bilinear Envelope (`McCormick 1976`, `FrankWolfe.tex` line 70)**:
convex polyhedral relaxation of `w = x * y` over the box `[lx, ux] × [ly, uy]`. -/
@[expose] def IsMcCormickEnvelope (lx ux ly uy x y w : ℝ) : Prop :=
  lx ≤ x ∧ x ≤ ux ∧ ly ≤ y ∧ y ≤ uy ∧
  lx * y + ly * x - lx * ly ≤ w ∧ ux * y + uy * x - ux * uy ≤ w ∧
  w ≤ ux * y + ly * x - ux * ly ∧ w ≤ lx * y + uy * x - lx * uy

/-- **Exact McCormick envelope inequalities**: whenever `x ∈ [lx, ux]` and `y ∈ [ly, uy]`, the
exact product `w = x * y` satisfies all four McCormick underestimator and overestimator
inequalities. -/
theorem isMcCormickEnvelope_mul {lx ux ly uy x y : ℝ}
    (hlx : lx ≤ x) (hux : x ≤ ux) (hly : ly ≤ y) (huy : y ≤ uy) :
    IsMcCormickEnvelope lx ux ly uy x y (x * y) := by
  refine ⟨hlx, hux, hly, huy, ?_, ?_, ?_, ?_⟩ <;> nlinarith [
    mul_nonneg (sub_nonneg.2 hlx) (sub_nonneg.2 hly),
    mul_nonneg (sub_nonneg.2 hux) (sub_nonneg.2 huy),
    mul_nonneg (sub_nonneg.2 hux) (sub_nonneg.2 hly),
    mul_nonneg (sub_nonneg.2 hlx) (sub_nonneg.2 huy)]

/-- **Tightness of the McCormick envelope**: any `(x, y, w)` in the McCormick relaxation over
`[lx, ux] × [ly, uy]` satisfies `|w - x * y| ≤ (ux - lx) * (uy - ly) / 4`. -/
theorem IsMcCormickEnvelope.abs_sub_mul_le {lx ux ly uy x y w : ℝ}
    (h : IsMcCormickEnvelope lx ux ly uy x y w) :
    |w - x * y| ≤ (ux - lx) * (uy - ly) / 4 := by
  rcases h with ⟨hlx, hux, hly, huy, hlo1, hlo2, hhi1, hhi2⟩
  have hprod_sq : ((x - lx) * (ux - x)) * ((y - ly) * (uy - y)) ≤
      ((ux - lx) * (uy - ly) / 4) ^ 2 := by
    have := mul_le_mul (show 4 * ((x - lx) * (ux - x)) ≤ (ux - lx) ^ 2 by
        nlinarith [sq_nonneg ((x - lx) - (ux - x))])
      (show 4 * ((y - ly) * (uy - y)) ≤ (uy - ly) ^ 2 by
        nlinarith [sq_nonneg ((y - ly) - (uy - y))]) (by positivity) (sq_nonneg _)
    nlinarith
  have hdx : 0 ≤ ux - lx := by linarith
  have hdy : 0 ≤ uy - ly := by linarith
  have hprod_nn : 0 ≤ (ux - lx) * (uy - ly) / 4 := by positivity
  refine abs_le.2 ⟨?_, ?_⟩
  · by_cases hneg : x * y - w ≤ 0; · linarith
    · have := mul_le_mul (show x * y - w ≤ (x - lx) * (y - ly) by nlinarith)
        (show x * y - w ≤ (ux - x) * (uy - y) by nlinarith) (not_le.1 hneg).le (by positivity)
      nlinarith
  · by_cases hpos : w - x * y ≤ 0; · linarith
    · have := mul_le_mul (show w - x * y ≤ (ux - x) * (y - ly) by nlinarith)
        (show w - x * y ≤ (x - lx) * (uy - y) by nlinarith) (not_le.1 hpos).le (by positivity)
      nlinarith

/-- **Piecewise McCormick envelope soundness**: if `[lx, ux]` and `[ly, uy]` are covered by
sub-intervals `{[lxP p, uxP p]}_{p ∈ P}` and `{[lyQ q, uyQ q]}_{q ∈ Q}`, every `(x, y) ∈
[lx, ux] × [ly, uy]` satisfies `IsMcCormickEnvelope` on at least one cell `(p, q) ∈ P × Q`. -/
theorem exists_isMcCormickEnvelope_of_piecewise {ι κ : Type*} {P : Finset ι} {Q : Finset κ}
    {lx ux ly uy : ℝ} {lxP uxP : ι → ℝ} {lyQ uyQ : κ → ℝ}
    (hcovX : ∀ x ∈ Set.Icc lx ux, ∃ p ∈ P, x ∈ Set.Icc (lxP p) (uxP p))
    (hcovY : ∀ y ∈ Set.Icc ly uy, ∃ q ∈ Q, y ∈ Set.Icc (lyQ q) (uyQ q))
    {x y : ℝ} (hx : x ∈ Set.Icc lx ux) (hy : y ∈ Set.Icc ly uy) :
    ∃ p ∈ P, ∃ q ∈ Q, IsMcCormickEnvelope (lxP p) (uxP p) (lyQ q) (uyQ q) x y (x * y) :=
  let ⟨p, hp, hxp⟩ := hcovX x hx; let ⟨q, hq, hyq⟩ := hcovY y hy
  ⟨p, hp, q, hq, isMcCormickEnvelope_mul hxp.1 hxp.2 hyq.1 hyq.2⟩

/-- Linear-SDP McCormick cell relaxation on box `[l_i, u_i]_{i ∈ I_★}` for the nonconvex Gram
constraint `⟪-g_i, n_i⟫^2 = ‖g_i‖^2` (`FrankWolfe.tex`, lines 70–71). -/
@[expose] def IsFWGramMcCormickCellFeasible {N : ℕ} (h : Fin N → ℝ) (L β D : ℝ)
    (l u : Option (Fin N) → ℝ) (W : FWGramVars N) : Prop :=
  IsFWGramBaseFeasible h L β D W ∧ ∀ i : Option (Fin N),
    IsMcCormickEnvelope (l i) (u i) (l i) (u i)
      (gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelN i))
      (gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelN i))
      (gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i)))

/-- Optimal value `p_FW^McC(l, u) ∈ EReal` of a single McCormick cell linear SDP. -/
@[expose] noncomputable def pFWMcCormickCell (N : ℕ) (h : Fin N → ℝ) (L β D : ℝ)
    (l u : Option (Fin N) → ℝ) : EReal :=
  sSup {v : EReal | ∃ W : FWGramVars N,
    IsFWGramMcCormickCellFeasible h L β D l u W ∧ v = (W.fMin : EReal)}

/-- **Global upper-bound soundness of Piecewise McCormick Branch-and-Bound (`FrankWolfe.tex`,
lines 70–71)**: if a finite family of cells `{(l c, u c)}_{c ∈ cells}` covers the gradient-norm
box `∏_{i ∈ I_★} [lo_i, hi_i]`, then the maximum over `c ∈ cells` of the linear-SDP values
`pFWMcCormickCell` upper-bounds the exact Gram PEP optimal value over that gradient-norm box. -/
theorem pFWGramExact_slice_le_sup_pFWMcCormickCell {ι : Type*} {N : ℕ} (cells : Finset ι)
    (h : Fin N → ℝ) (L β D : ℝ) (lo hi : Option (Fin N) → ℝ) (l u : ι → Option (Fin N) → ℝ)
    (hcov : ∀ t : Option (Fin N) → ℝ, (∀ i, t i ∈ Set.Icc (lo i) (hi i)) →
      ∃ c ∈ cells, ∀ i, t i ∈ Set.Icc (l c i) (u c i)) :
    sSup {v : EReal | ∃ W : FWGramVars N, IsFWGramExactFeasible h L β D W ∧
      (∀ i : Option (Fin N),
        Real.sqrt (gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i))) ∈
          Set.Icc (lo i) (hi i)) ∧ v = (W.fMin : EReal)} ≤
    ⨆ c ∈ cells, pFWMcCormickCell N h L β D (l c) (u c) := by
  refine sSup_le ?_; rintro _ ⟨W, ⟨hBase, _, hSq⟩, hBox, rfl⟩
  let t : Option (Fin N) → ℝ := fun i ↦ gramEval W.G (-fwSelG (fwIStarToKStar i)) (fwSelN i)
  obtain ⟨c, hc, htc⟩ := hcov t fun i ↦ by
    have ht_eq : t i = Real.sqrt (gramEval W.G (fwSelG (fwIStarToKStar i))
        (fwSelG (fwIStarToKStar i))) := by
      dsimp only [t]; rw [gramEval_neg_left, ← hSq i, Real.sqrt_sq_eq_abs,
        abs_of_nonpos (hBase.2.2.2.2.2.2.2.2.2.1 i)]
    exact ht_eq ▸ hBox i
  have hCell : IsFWGramMcCormickCellFeasible h L β D (l c) (u c) W := ⟨hBase, fun i ↦ by
    rw [show gramEval W.G (fwSelG (fwIStarToKStar i)) (fwSelG (fwIStarToKStar i)) = t i * t i by
      dsimp only [t]; rw [gramEval_neg_left, ← sq, neg_sq, hSq i]]
    exact isMcCormickEnvelope_mul (htc i).1 (htc i).2 (htc i).1 (htc i).2⟩
  exact (le_sSup ⟨W, hCell, rfl⟩ : (W.fMin : EReal) ≤ pFWMcCormickCell N h L β D (l c) (u c)).trans
    (le_biSup (fun c ↦ pFWMcCormickCell N h L β D (l c) (u c)) hc)
end GramAndRelaxations
end Papers.arxiv_2410_14811
