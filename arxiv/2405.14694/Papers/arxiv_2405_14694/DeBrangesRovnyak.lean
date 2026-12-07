module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.PositiveOperator.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Fourier.Hardy.Multiplier
public import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol

/-!
# de Branges–Rovnyak Spaces $\mathcal{H}(b)$ and Pythagorean Mates

Formalizes the de Branges–Rovnyak Hilbert space $\mathcal{H}(b)$ associated to a contractive
analytic symbol $b \in H^\infty(\mathbb{T})$, its reproducing kernel $k_w^b$, non-extreme
symbols, and unique Pythagorean mates $(b, a)$, following Section 1 of Joshi and Sholapurkar
(`arXiv:2405.14694`).

## Main declarations

* `Papers.«arxiv-2405.14694».defectContractionOp`,
  `Papers.«arxiv-2405.14694».defectSqrtOp`,
  `Papers.«arxiv-2405.14694».DeBrangesRovnyakSpace`: the defect contraction
  $I - T_b T_{\overline{b}}$, its positive square root $(I - T_b T_{\overline{b}})^{1/2}$, and
  the Hilbert space $\mathcal{H}(b)$.
* `Papers.«arxiv-2405.14694».deBrangesRovnyakIsometry`,
  `Papers.«arxiv-2405.14694».coeHardy`: isometric identification with
  $(\ker (I - T_b T_{\overline{b}})^{1/2})^\perp$ and contractive inclusion
  $\mathcal{H}(b) \hookrightarrow H^2$.
* `Papers.«arxiv-2405.14694».deBrangesRovnyakKernel`,
  `Papers.«arxiv-2405.14694».inner_deBrangesRovnyakKernel`,
  `Papers.«arxiv-2405.14694».norm_deBrangesRovnyakKernel_sq`: the reproducing kernel $k_w^b$ of
  $\mathcal{H}(b)$.
* `Papers.«arxiv-2405.14694».IsPythagoreanMate`,
  `Papers.«arxiv-2405.14694».IsNonExtremeSymbol`,
  `Papers.«arxiv-2405.14694».pythagoreanMate`: Pythagorean mates $(b, a)$ for non-extreme
  symbols.

## Source correspondence

* `CH_operators_and_deBR_spaces.tex` (Section 1, lines 228–238):
  - Definition of $\mathcal{H}(b)$: `defectContractionOp`, `defectSqrtOp`,
    `DeBrangesRovnyakSpace`, `deBrangesRovnyakIsometry`.
  - Non-extreme symbols and Pythagorean mates $(b, a)$: `IsPythagoreanMate`,
    `IsNonExtremeSymbol`, `pythagoreanMate`, `pythagoreanMate_unique`,
    `existsUnique_pythagoreanMate`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Submodule Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2405_14694

/-- Normalized Haar measure on the unit circle `UnitAddCircle`. -/
abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
/-- Lebesgue space `L^2(𝕋)`. -/
abbrev L2T := Lp ℂ 2 μT
/-- Essentially bounded functions `L^∞(𝕋)`. -/
abbrev LinfT := Lp ℂ ∞ μT
/-- Classical Hardy space `H^2(𝕋)`. -/
abbrev H2 := TauCeti.HardySpace
/-- Hardy multiplier algebra `H^∞(𝕋)`. -/
abbrev HInfty := TauCeti.hardyMultiplierAlgebra

section DeBrangesRovnyakDefinition

/-- The defect contraction `I - T_b T_{\overline{b}}` on `TauCeti.HardySpace` associated to an
analytic symbol `b ∈ H^∞(𝕋)`. -/
@[expose] def defectContractionOp (b : TauCeti.hardyMultiplierAlgebra) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  ContinuousLinearMap.id ℂ TauCeti.HardySpace -
    TauCeti.toeplitz (b : _) ∘L ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))

/-- Definitional unfolding of `defectContractionOp`. -/
theorem defectContractionOp_def (b : TauCeti.hardyMultiplierAlgebra) :
    defectContractionOp b = ContinuousLinearMap.id ℂ TauCeti.HardySpace -
      TauCeti.toeplitz (b : _) ∘L ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) := rfl

/-- `defectContractionOp b` is self-adjoint. -/
theorem isSelfAdjoint_defectContractionOp (b : TauCeti.hardyMultiplierAlgebra) :
    IsSelfAdjoint (defectContractionOp b) := by
  rw [IsSelfAdjoint, defectContractionOp_def, star_sub]
  change ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H2) -
      ContinuousLinearMap.adjoint
        (TauCeti.toeplitz (b : _) ∘L ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))) =
    ContinuousLinearMap.id ℂ H2 -
      TauCeti.toeplitz (b : _) ∘L ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))
  rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- For a contractive symbol `‖b‖_∞ ≤ 1`, the defect operator `I - T_b T_{\overline{b}}` is
positive (`0 ≤ I - T_b T_{\overline{b}}`). -/
theorem nonneg_defectContractionOp (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    0 ≤ defectContractionOp b := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨(isSelfAdjoint_defectContractionOp b).isSymmetric, fun x ↦ ?_⟩
  have hinner : ⟪defectContractionOp b x, x⟫_ℂ =
      ((‖x‖ ^ 2 - ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [defectContractionOp_def, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hnorm : ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) x‖ ≤ ‖x‖ := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _))‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
      _ = ‖(b : LinfT)‖ * ‖x‖ := by rw [LinearIsometryEquiv.norm_map, TauCeti.norm_toeplitz]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg x)
      _ = ‖x‖ := one_mul ‖x‖
  have hnonneg : 0 ≤ ‖x‖ ^ 2 - ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) x‖ ^ 2 := by
    nlinarith [norm_nonneg (ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) x)]
  rw [hinner]
  exact_mod_cast hnonneg

/-- The positive square root `(I - T_b T_{\overline{b}})^{1/2}` on `TauCeti.HardySpace`. -/
@[expose] def defectSqrtOp (b : TauCeti.hardyMultiplierAlgebra) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := CFC.sqrt (defectContractionOp b)

/-- Definitional unfolding of `defectSqrtOp`. -/
theorem defectSqrtOp_def (b : TauCeti.hardyMultiplierAlgebra) :
    defectSqrtOp b = CFC.sqrt (defectContractionOp b) := rfl

/-- `defectSqrtOp b` is nonnegative in the Loewner order. -/
theorem nonneg_defectSqrtOp (b : TauCeti.hardyMultiplierAlgebra) : 0 ≤ defectSqrtOp b :=
  CFC.sqrt_nonneg _

/-- `defectSqrtOp b` is self-adjoint. -/
theorem isSelfAdjoint_defectSqrtOp (b : TauCeti.hardyMultiplierAlgebra) :
    IsSelfAdjoint (defectSqrtOp b) := (nonneg_defectSqrtOp b).isSelfAdjoint

/-- Squaring `defectSqrtOp b` recovers `defectContractionOp b`. -/
theorem defectSqrtOp_comp_self (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    defectSqrtOp b ∘L defectSqrtOp b = defectContractionOp b :=
  CFC.sqrt_mul_sqrt_self _ (nonneg_defectContractionOp b hb)

/-- Pointwise square identity `defectSqrtOp b (defectSqrtOp b u) = defectContractionOp b u`. -/
theorem defectSqrtOp_defectSqrtOp_apply (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (u : TauCeti.HardySpace) :
    defectSqrtOp b (defectSqrtOp b u) = defectContractionOp b u :=
  congrArg (fun A : H2 →L[ℂ] H2 ↦ A u) (defectSqrtOp_comp_self b hb)

/-- The de Branges–Rovnyak space `ℋ(b)`, consisting of elements of `TauCeti.HardySpace` in the
range of `(I - T_b T_{\overline{b}})^{1/2}`. -/
structure DeBrangesRovnyakSpace (b : TauCeti.hardyMultiplierAlgebra)
    (_hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) : Type _ where
  /-- The underlying Hardy space vector. -/
  val : TauCeti.HardySpace
  /-- Membership in the range of `(I - T_b T_{\overline{b}})^{1/2}`. -/
  property : val ∈ LinearMap.range (defectSqrtOp b).toLinearMap

instance (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    CoeOut (DeBrangesRovnyakSpace b hb) TauCeti.HardySpace := ⟨DeBrangesRovnyakSpace.val⟩

/-- Extensionality for elements of `DeBrangesRovnyakSpace b hb`. -/
@[ext]
theorem DeBrangesRovnyakSpace.ext {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    {f g : DeBrangesRovnyakSpace b hb} (h : (f : TauCeti.HardySpace) = (g : TauCeti.HardySpace)) :
    f = g := by cases f; cases g; cases h; rfl

/-- Additive commutative group structure on `DeBrangesRovnyakSpace b hb`. -/
@[expose, instance_reducible]
def deBrangesRovnyakAddCommGroup (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    AddCommGroup (DeBrangesRovnyakSpace b hb) :=
  let _ : Zero (DeBrangesRovnyakSpace b hb) :=
    ⟨⟨0, (LinearMap.range (defectSqrtOp b).toLinearMap).zero_mem⟩⟩
  let _ : Add (DeBrangesRovnyakSpace b hb) :=
    ⟨fun f g ↦ ⟨(f : H2) + (g : H2),
      (LinearMap.range (defectSqrtOp b).toLinearMap).add_mem f.2 g.2⟩⟩
  let _ : Neg (DeBrangesRovnyakSpace b hb) :=
    ⟨fun f ↦ ⟨-(f : H2), (LinearMap.range (defectSqrtOp b).toLinearMap).neg_mem f.2⟩⟩
  let _ : Sub (DeBrangesRovnyakSpace b hb) :=
    ⟨fun f g ↦ ⟨(f : H2) - (g : H2),
      (LinearMap.range (defectSqrtOp b).toLinearMap).sub_mem f.2 g.2⟩⟩
  let _ : SMul ℕ (DeBrangesRovnyakSpace b hb) :=
    ⟨fun n f ↦ ⟨n • (f : H2), (LinearMap.range (defectSqrtOp b).toLinearMap).nsmul_mem f.2 n⟩⟩
  let _ : SMul ℤ (DeBrangesRovnyakSpace b hb) :=
    ⟨fun n f ↦ ⟨n • (f : H2),
      (LinearMap.range (defectSqrtOp b).toLinearMap).toAddSubgroup.zsmul_mem f.2 n⟩⟩
  Function.Injective.addCommGroup DeBrangesRovnyakSpace.val
    (fun _ _ h ↦ DeBrangesRovnyakSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `ℂ`-module structure on `DeBrangesRovnyakSpace b hb`. -/
@[expose, instance_reducible]
def deBrangesRovnyakModule (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    let _ := deBrangesRovnyakAddCommGroup b hb
    Module ℂ (DeBrangesRovnyakSpace b hb) :=
  let _ := deBrangesRovnyakAddCommGroup b hb
  let _ : SMul ℂ (DeBrangesRovnyakSpace b hb) :=
    ⟨fun c f ↦ ⟨c • (f : H2), (LinearMap.range (defectSqrtOp b).toLinearMap).smul_mem c f.2⟩⟩
  { one_smul := fun f ↦ DeBrangesRovnyakSpace.ext (one_smul ℂ f.1)
    mul_smul := fun a c f ↦ DeBrangesRovnyakSpace.ext (mul_smul a c f.1)
    smul_zero := fun a ↦ DeBrangesRovnyakSpace.ext (smul_zero a)
    smul_add := fun a f g ↦ DeBrangesRovnyakSpace.ext (smul_add a f.1 g.1)
    add_smul := fun a c f ↦ DeBrangesRovnyakSpace.ext (add_smul a c f.1)
    zero_smul := fun f ↦ DeBrangesRovnyakSpace.ext (zero_smul ℂ f.1) }

attribute [local instance] deBrangesRovnyakAddCommGroup deBrangesRovnyakModule

/-- Linear isomorphism identifying `DeBrangesRovnyakSpace b hb` with
`(ker (I - T_b T_{\overline{b}})^{1/2})^\perp`. -/
@[expose] def deBrangesRovnyakPreimageEquiv (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    DeBrangesRovnyakSpace b hb ≃ₗ[ℂ]
      (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ := by
  let f : (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ →ₗ[ℂ]
      DeBrangesRovnyakSpace b hb :=
    { toFun := fun u ↦ ⟨defectSqrtOp b (u : H2), ⟨(u : H2), rfl⟩⟩
      map_add' := fun u v ↦ DeBrangesRovnyakSpace.ext (map_add (defectSqrtOp b) (u : H2) (v : H2))
      map_smul' := fun c u ↦ DeBrangesRovnyakSpace.ext (map_smul (defectSqrtOp b) c (u : H2)) }
  refine (LinearEquiv.ofBijective f ⟨fun u v huv ↦ ?_, ?_⟩).symm
  · let K := LinearMap.ker (defectSqrtOp b).toLinearMap
    have hdiff : (u : H2) - (v : H2) ∈ K := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact congrArg (fun x : DeBrangesRovnyakSpace b hb ↦ (x : H2)) huv
    have hbot : (u : H2) - (v : H2) ∈ (⊥ : Submodule ℂ H2) :=
      Submodule.inf_orthogonal_eq_bot K ▸ Submodule.mem_inf.mpr ⟨hdiff, Kᗮ.sub_mem u.2 v.2⟩
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hbot))
  · rintro ⟨_, x, rfl⟩
    let K := LinearMap.ker (defectSqrtOp b).toLinearMap
    have : CompleteSpace K := (defectSqrtOp b).isClosed_ker.completeSpace_coe
    refine ⟨Kᗮ.orthogonalProjectionOnto x, DeBrangesRovnyakSpace.ext ?_⟩
    have hsub : x - (Kᗮ.orthogonalProjectionOnto x : H2) ∈ K := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
        sub_sub_cancel]
      exact Submodule.starProjection_apply_mem K x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hsub
    exact hsub.symm

/-- Inner product space core on `DeBrangesRovnyakSpace b hb`. -/
@[expose, instance_reducible]
def deBrangesRovnyakCore (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    InnerProductSpace.Core ℂ (DeBrangesRovnyakSpace b hb) where
  inner f g :=
    ⟪deBrangesRovnyakPreimageEquiv b hb f, deBrangesRovnyakPreimageEquiv b hb g⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  definite _ h := (deBrangesRovnyakPreimageEquiv b hb).injective
    ((inner_self_eq_zero.mp h).trans (map_zero _).symm)
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]

instance (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    NormedAddCommGroup (DeBrangesRovnyakSpace b hb) :=
  { (deBrangesRovnyakCore b hb).toNormedAddCommGroup with
    toAddCommGroup := deBrangesRovnyakAddCommGroup b hb }

instance (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    InnerProductSpace ℂ (DeBrangesRovnyakSpace b hb) :=
  { InnerProductSpace.ofCore (deBrangesRovnyakCore b hb).toCore with
    toModule := deBrangesRovnyakModule b hb }

/-- Coercion to `TauCeti.HardySpace` sends `0` to `0`. -/
@[simp]
theorem coe_deBrangesRovnyakSpace_zero (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    ((0 : DeBrangesRovnyakSpace b hb) : TauCeti.HardySpace) = 0 := rfl

/-- Coercion to `TauCeti.HardySpace` preserves addition. -/
@[simp]
theorem coe_deBrangesRovnyakSpace_add (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (f g : DeBrangesRovnyakSpace b hb) :
    ((f + g : DeBrangesRovnyakSpace b hb) : TauCeti.HardySpace) =
      (f : TauCeti.HardySpace) + (g : TauCeti.HardySpace) := rfl

/-- Coercion to `TauCeti.HardySpace` preserves scalar multiplication. -/
@[simp]
theorem coe_deBrangesRovnyakSpace_smul (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (c : ℂ) (f : DeBrangesRovnyakSpace b hb) :
    ((c • f : DeBrangesRovnyakSpace b hb) : TauCeti.HardySpace) =
      c • (f : TauCeti.HardySpace) := rfl

/-- The canonical isometric isomorphism identifying `DeBrangesRovnyakSpace b hb` with
`(ker (I - T_b T_{\overline{b}})^{1/2})^\perp`. -/
@[expose] def deBrangesRovnyakIsometry (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    DeBrangesRovnyakSpace b hb ≃ₗᵢ[ℂ]
      (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ where
  toLinearEquiv := deBrangesRovnyakPreimageEquiv b hb
  norm_map' f :=
    (norm_eq_sqrt_re_inner (𝕜 := ℂ) (deBrangesRovnyakPreimageEquiv b hb f)).trans
      (norm_eq_sqrt_re_inner (𝕜 := ℂ) f).symm

instance (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    CompleteSpace (DeBrangesRovnyakSpace b hb) := by
  have : CompleteSpace (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ :=
    (LinearMap.ker (defectSqrtOp b).toLinearMap).isClosed_orthogonal.completeSpace_coe
  have hisom : Isometry (deBrangesRovnyakIsometry b hb) :=
    AddMonoidHomClass.isometry_of_norm _ (deBrangesRovnyakIsometry b hb).norm_map'
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨y, hy⟩ : ∃ y, Tendsto (fun n ↦ deBrangesRovnyakIsometry b hb (u n)) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hu.map hisom.uniformContinuous)
  refine ⟨(deBrangesRovnyakIsometry b hb).symm y, ?_⟩
  have hlim : Tendsto
      (fun n ↦ (deBrangesRovnyakIsometry b hb).symm (deBrangesRovnyakIsometry b hb (u n)))
      atTop (𝓝 ((deBrangesRovnyakIsometry b hb).symm y)) :=
    ((deBrangesRovnyakIsometry b hb).symm.continuous.tendsto y).comp hy
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hlim

/-- Applying the inverse of `deBrangesRovnyakIsometry` applies
`(I - T_b T_{\overline{b}})^{1/2}`. -/
@[simp]
theorem coe_deBrangesRovnyakIsometry_symm (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (u : (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ) :
    (((deBrangesRovnyakIsometry b hb).symm u : DeBrangesRovnyakSpace b hb) :
      TauCeti.HardySpace) = defectSqrtOp b (u : TauCeti.HardySpace) := by
  have h : (deBrangesRovnyakIsometry b hb)
      ⟨defectSqrtOp b (u : TauCeti.HardySpace),
        LinearMap.mem_range.mpr ⟨(u : TauCeti.HardySpace), rfl⟩⟩ = u := by
    apply (deBrangesRovnyakPreimageEquiv b hb).symm.injective
    change (deBrangesRovnyakPreimageEquiv b hb).symm
      ((deBrangesRovnyakPreimageEquiv b hb) _) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact congrArg (fun g : DeBrangesRovnyakSpace b hb ↦ (g : H2))
    ((deBrangesRovnyakIsometry b hb).symm_apply_eq.mpr h.symm)

/-- Applying `defectSqrtOp b` to the isometric preimage in `(ker D)^\perp` recovers the
underlying `TauCeti.HardySpace` vector. -/
@[simp]
theorem defectSqrtOp_deBrangesRovnyakIsometry (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (f : DeBrangesRovnyakSpace b hb) :
    defectSqrtOp b ((deBrangesRovnyakIsometry b hb f :
      (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ) : TauCeti.HardySpace) =
      (f : TauCeti.HardySpace) := by
  rw [← coe_deBrangesRovnyakIsometry_symm b hb, LinearIsometryEquiv.symm_apply_apply]

/-- Defining inner product identity on `ℋ(b)`:
`⟪D u, D v⟫_b = ⟪u, v⟫_{H^2}` for `u, v ∈ (ker D)^\perp`. -/
theorem inner_defectSqrtOp_eq (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    {u v : TauCeti.HardySpace}
    (hu : u ∈ (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ)
    (hv : v ∈ (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ) :
    ⟪(⟨defectSqrtOp b u, ⟨u, rfl⟩⟩ : DeBrangesRovnyakSpace b hb),
      (⟨defectSqrtOp b v, ⟨v, rfl⟩⟩ : DeBrangesRovnyakSpace b hb)⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hu' : deBrangesRovnyakIsometry b hb ⟨defectSqrtOp b u, ⟨u, rfl⟩⟩ = ⟨u, hu⟩ :=
    ((deBrangesRovnyakIsometry b hb).symm_apply_eq.mp
      (DeBrangesRovnyakSpace.ext (coe_deBrangesRovnyakIsometry_symm b hb ⟨u, hu⟩))).symm
  have hv' : deBrangesRovnyakIsometry b hb ⟨defectSqrtOp b v, ⟨v, rfl⟩⟩ = ⟨v, hv⟩ :=
    ((deBrangesRovnyakIsometry b hb).symm_apply_eq.mp
      (DeBrangesRovnyakSpace.ext (coe_deBrangesRovnyakIsometry_symm b hb ⟨v, hv⟩))).symm
  change ⟪deBrangesRovnyakIsometry b hb ⟨defectSqrtOp b u, ⟨u, rfl⟩⟩,
    deBrangesRovnyakIsometry b hb ⟨defectSqrtOp b v, ⟨v, rfl⟩⟩⟫_ℂ = ⟪u, v⟫_ℂ
  rw [hu', hv']; rfl

private lemma norm_defectSqrtOp_apply_le (b : HInfty) (hb : ‖(b : LinfT)‖ ≤ 1) (u : H2) :
    ‖defectSqrtOp b u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ((‖defectSqrtOp b u‖ ^ 2 : ℝ) : ℂ) = ⟪defectSqrtOp b u, defectSqrtOp b u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
  have hinner : ⟪defectSqrtOp b u, defectSqrtOp b u⟫_ℂ =
      ((‖u‖ ^ 2 - ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← (nonneg_defectSqrtOp b).isSelfAdjoint.isSymmetric.apply_clm (defectSqrtOp b u) u,
      defectSqrtOp_defectSqrtOp_apply b hb u, defectContractionOp_def, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
      ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
    rfl
  have hreal : ‖defectSqrtOp b u‖ ^ 2 =
      ‖u‖ ^ 2 - ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u‖ ^ 2 := by
    exact_mod_cast hsq.trans hinner
  linarith [sq_nonneg ‖ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) u‖]

/-- The contractive inclusion `ℋ(b) →L[ℂ] H^2`. -/
@[expose] def coeHardy (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    DeBrangesRovnyakSpace b hb →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ (f : TauCeti.HardySpace)
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : DeBrangesRovnyakSpace b hb →ₗ[ℂ] TauCeti.HardySpace)
    1 fun f ↦ by
      change ‖(f : H2)‖ ≤ 1 * ‖f‖
      rw [one_mul, ← defectSqrtOp_deBrangesRovnyakIsometry b hb f]
      exact (norm_defectSqrtOp_apply_le b hb _).trans_eq
        ((Submodule.norm_coe _).trans ((deBrangesRovnyakIsometry b hb).norm_map f))

/-- `coeHardy b hb` acts by coercion to `TauCeti.HardySpace`. -/
@[simp]
theorem coeHardy_apply (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (f : DeBrangesRovnyakSpace b hb) : coeHardy b hb f = (f : TauCeti.HardySpace) := rfl

/-- `coeHardy b hb` is injective. -/
theorem coeHardy_injective (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    Function.Injective (coeHardy b hb) := fun _ _ h ↦ DeBrangesRovnyakSpace.ext h

/-- `coeHardy b hb` is a contraction (`‖coeHardy b hb‖ ≤ 1`). -/
theorem norm_coeHardy_le (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    ‖coeHardy b hb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every vector `(I - T_b T_{\overline{b}}) u` lies in `ℋ(b)`. -/
theorem defectContractionOp_mem (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (u : TauCeti.HardySpace) :
    defectContractionOp b u ∈ LinearMap.range (defectSqrtOp b).toLinearMap :=
  ⟨defectSqrtOp b u, defectSqrtOp_defectSqrtOp_apply b hb u⟩

private lemma defectSqrtOp_mem_orthogonal_ker (b : HInfty) (u : H2) :
    defectSqrtOp b u ∈ (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro k hk
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hk
  rw [← (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm k u, hk, inner_zero_left]

/-- Inner product of two elements of the form `(I - T_b T_{\overline{b}}) u` in `ℋ(b)`:
`⟪(I - T_b T_{\overline{b}}) u, (I - T_b T_{\overline{b}}) v⟫_b =
⟪u, (I - T_b T_{\overline{b}}) v⟫_{H^2}`. -/
theorem inner_defectContractionOp_eq (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (u v : TauCeti.HardySpace) :
    ⟪(⟨defectContractionOp b u, defectContractionOp_mem b hb u⟩ : DeBrangesRovnyakSpace b hb),
      (⟨defectContractionOp b v, defectContractionOp_mem b hb v⟩ : DeBrangesRovnyakSpace b hb)⟫_ℂ =
      ⟪u, defectContractionOp b v⟫_ℂ := by
  have hu : (⟨defectContractionOp b u, defectContractionOp_mem b hb u⟩ :
      DeBrangesRovnyakSpace b hb) =
      ⟨defectSqrtOp b (defectSqrtOp b u), ⟨defectSqrtOp b u, rfl⟩⟩ :=
    DeBrangesRovnyakSpace.ext (defectSqrtOp_defectSqrtOp_apply b hb u).symm
  have hv : (⟨defectContractionOp b v, defectContractionOp_mem b hb v⟩ :
      DeBrangesRovnyakSpace b hb) =
      ⟨defectSqrtOp b (defectSqrtOp b v), ⟨defectSqrtOp b v, rfl⟩⟩ :=
    DeBrangesRovnyakSpace.ext (defectSqrtOp_defectSqrtOp_apply b hb v).symm
  rw [hu, hv, inner_defectSqrtOp_eq b hb (defectSqrtOp_mem_orthogonal_ker b u)
    (defectSqrtOp_mem_orthogonal_ker b v),
    (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm u (defectSqrtOp b v),
    defectSqrtOp_defectSqrtOp_apply b hb v]

/-- The reproducing kernel `k_w^b = (I - T_b T_{\overline{b}}) k_w` of `ℋ(b)` at `w ∈ 𝔻`. -/
@[expose] def deBrangesRovnyakKernel (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (w : Metric.ball (0 : ℂ) 1) : DeBrangesRovnyakSpace b hb :=
  ⟨defectContractionOp b (TauCeti.HardySpace.reproducingKernel w),
    defectContractionOp_mem b hb (TauCeti.HardySpace.reproducingKernel w)⟩

/-- Coercing `deBrangesRovnyakKernel b hb w` to `TauCeti.HardySpace` gives
`(I - T_b T_{\overline{b}}) k_w`. -/
@[simp]
theorem coe_deBrangesRovnyakKernel (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (w : Metric.ball (0 : ℂ) 1) :
    (deBrangesRovnyakKernel b hb w : TauCeti.HardySpace) =
      defectContractionOp b (TauCeti.HardySpace.reproducingKernel w) := rfl

/-- Reproducing property of `deBrangesRovnyakKernel`:
`⟪k_w^b, f⟫_b = f(w)` for every `f ∈ ℋ(b)` and `w ∈ 𝔻`. -/
@[simp]
theorem inner_deBrangesRovnyakKernel (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (w : Metric.ball (0 : ℂ) 1) (f : DeBrangesRovnyakSpace b hb) :
    ⟪deBrangesRovnyakKernel b hb w, f⟫_ℂ = (f : TauCeti.HardySpace).diskFunction w := by
  set v : H2 := ((deBrangesRovnyakIsometry b hb f :
    (LinearMap.ker (defectSqrtOp b).toLinearMap)ᗮ) : H2)
  have hf : f = ⟨defectSqrtOp b v, ⟨v, rfl⟩⟩ :=
    DeBrangesRovnyakSpace.ext (defectSqrtOp_deBrangesRovnyakIsometry b hb f).symm
  have hk : deBrangesRovnyakKernel b hb w =
      ⟨defectSqrtOp b (defectSqrtOp b (TauCeti.HardySpace.reproducingKernel w)),
        ⟨defectSqrtOp b (TauCeti.HardySpace.reproducingKernel w), rfl⟩⟩ :=
    DeBrangesRovnyakSpace.ext
      (defectSqrtOp_defectSqrtOp_apply b hb (TauCeti.HardySpace.reproducingKernel w)).symm
  rw [hk, hf, inner_defectSqrtOp_eq b hb
      (defectSqrtOp_mem_orthogonal_ker b (TauCeti.HardySpace.reproducingKernel w))
      (deBrangesRovnyakIsometry b hb f).2,
    (isSelfAdjoint_defectSqrtOp b).isSymmetric.apply_clm
      (TauCeti.HardySpace.reproducingKernel w) v]
  change ⟪TauCeti.HardySpace.reproducingKernel w, defectSqrtOp b v⟫_ℂ =
    (defectSqrtOp b v).diskFunction w
  rw [TauCeti.HardySpace.inner_reproducingKernel]

end DeBrangesRovnyakDefinition

section NonExtremeAndMate

/-- The holomorphic disk function `w ↦ (T_b e_0)(w)` of an analytic multiplier `b ∈ H^∞(𝕋)`. -/
@[expose] def symbolDiskFun (b : TauCeti.hardyMultiplierAlgebra) (z : ℂ) : ℂ :=
  (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)).diskFunction z

/-- Definitional unfolding of `symbolDiskFun`. -/
theorem symbolDiskFun_def (b : TauCeti.hardyMultiplierAlgebra) (z : ℂ) :
    symbolDiskFun b z = (TauCeti.toeplitz (b : _) (TauCeti.hardyBasis 0)).diskFunction z := rfl

/-- Squared norm of the reproducing kernel `k_w^b` in `ℋ(b)`:
`‖k_w^b‖_b^2 = (1 - ‖b(w)‖^2) / (1 - ‖w‖^2)`. -/
theorem norm_deBrangesRovnyakKernel_sq (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (w : Metric.ball (0 : ℂ) 1) :
    ‖deBrangesRovnyakKernel b hb w‖ ^ 2 =
      (1 - ‖symbolDiskFun b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) := by
  have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
  have hinner : ⟪deBrangesRovnyakKernel b hb w, deBrangesRovnyakKernel b hb w⟫_ℂ =
      (((1 - ‖symbolDiskFun b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_deBrangesRovnyakKernel, coe_deBrangesRovnyakKernel, defectContractionOp_def,
      sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      TauCeti.adjoint_toeplitz_reproducingKernel b.property w, map_smul,
      TauCeti.HardySpace.diskFunction_sub _ _ hw, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.diskFunction_toeplitz_apply b.property (TauCeti.HardySpace.reproducingKernel w) hw,
      TauCeti.HardySpace.diskFunction_reproducingKernel w hw, ← symbolDiskFun_def]
    have hconj : starRingEnd ℂ (symbolDiskFun b w) * symbolDiskFun b w =
        ((‖symbolDiskFun b w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul', Complex.ofReal_pow]
    have hden : (1 - starRingEnd ℂ (w : ℂ) * (w : ℂ))⁻¹ = (((1 - ‖(w : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
    rw [hden]
    calc (((1 - ‖(w : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) -
          starRingEnd ℂ (symbolDiskFun b w) *
            (symbolDiskFun b w * (((1 - ‖(w : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ))
        = (((1 - ‖(w : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) -
            (starRingEnd ℂ (symbolDiskFun b w) * symbolDiskFun b w) *
              (((1 - ‖(w : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by ring
      _ = (((1 - ‖symbolDiskFun b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
            rw [hconj]; push_cast; ring
  have hre : RCLike.re ⟪deBrangesRovnyakKernel b hb w, deBrangesRovnyakKernel b hb w⟫_ℂ =
      (1 - ‖symbolDiskFun b w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) := by
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
  rwa [inner_self_eq_norm_sq] at hre

/-- `(b, a)` is a *Pythagorean pair* (and `a` is a *Pythagorean mate* of `b`) if `a ∈ H^∞(𝕋)` is
outer (`a e_0` outer), `a(0) > 0`, and `|a(t)|^2 + |b(t)|^2 = 1` a.e. on `𝕋`. -/
@[expose] def IsPythagoreanMate (b a : TauCeti.hardyMultiplierAlgebra) : Prop :=
  TauCeti.IsOuterHardy (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) ∧
    0 < (symbolDiskFun a 0).re ∧ (symbolDiskFun a 0).im = 0 ∧
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ‖(a : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 +
        ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 = 1

/-- Definitional unfolding of `IsPythagoreanMate`. -/
theorem isPythagoreanMate_def (b a : TauCeti.hardyMultiplierAlgebra) :
    IsPythagoreanMate b a =
      (TauCeti.IsOuterHardy (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) ∧
        0 < (symbolDiskFun a 0).re ∧ (symbolDiskFun a 0).im = 0 ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          ‖(a : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 +
            ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2 = 1) := rfl

/-- A symbol `b ∈ H^∞(𝕋)` is *non-extreme* in the closed unit ball of `H^∞(𝕋)` if `‖b‖ ≤ 1` and
`b` is not an extreme point of `Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1`. -/
@[expose] def IsNonExtremeSymbol (b : TauCeti.hardyMultiplierAlgebra) : Prop :=
  b ∈ Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1 ∧
    b ∉ Set.extremePoints ℝ (Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1)

/-- Definitional unfolding of `IsNonExtremeSymbol`. -/
theorem isNonExtremeSymbol_def (b : TauCeti.hardyMultiplierAlgebra) :
    IsNonExtremeSymbol b =
      (b ∈ Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1 ∧
        b ∉ Set.extremePoints ℝ (Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1)) := rfl

private lemma star_mul_add_star_mul_eq_one {b a : HInfty} (ha : IsPythagoreanMate b a) :
    star (a : LinfT) * (a : LinfT) + star (b : LinfT) * (b : LinfT) = 1 := by
  rcases ha with ⟨_, _, _, hae⟩; apply Lp.ext
  filter_upwards [Lp.coeFn_add (star (a : LinfT) * (a : LinfT)) (star (b : LinfT) * (b : LinfT)),
    Lp.coeFn_mul (star (a : LinfT)) (a : LinfT), Lp.coeFn_mul (star (b : LinfT)) (b : LinfT),
    Lp.coeFn_star (a : LinfT), Lp.coeFn_star (b : LinfT),
    (Lp.coeFn_one : (1 : LinfT) =ᵐ[μT] 1), hae]
    with t hadd hma hmb hsa hsb h1t ht
  rw [hadd, Pi.add_apply, hma, hmb, Pi.mul_apply, Pi.mul_apply, hsa, hsb,
    Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Pi.star_apply, Complex.star_def, Complex.conj_mul',
    h1t, Pi.one_apply]
  exact_mod_cast ht

private lemma mul_op_comp_mul_op (φ ψ : LinfT) (x : L2T) :
    Lp.multiplicationOperator φ (Lp.multiplicationOperator ψ x) =
      Lp.multiplicationOperator (φ * ψ) x := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator]

private lemma mul_op_one (x : L2T) : Lp.multiplicationOperator (1 : LinfT) x = x := by
  rw [← map_one (algebraMap ℂ LinfT), Lp.multiplicationOperator_algebraMap, one_smul]; rfl

private lemma norm_toeplitz_apply_eq_of_ae_norm_eq {a₁ a₂ : HInfty}
    (hae : ∀ᵐ t ∂μT, ‖(a₁ : LinfT) t‖ = ‖(a₂ : LinfT) t‖) (x : H2) :
    ‖TauCeti.toeplitz (a₁ : _) x‖ = ‖TauCeti.toeplitz (a₂ : _) x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Submodule.norm_coe, ← Submodule.norm_coe (TauCeti.toeplitz (a₂ : _) x),
    ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a₁.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a₂.property]
  filter_upwards [Lp.multiplicationOperator_ae (a₁ : LinfT) (x : L2T),
    Lp.multiplicationOperator_ae (a₂ : LinfT) (x : L2T), hae] with t h1 h2 ht
  rw [h1, h2, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, ht]

private lemma hardyShift_pow_toeplitz_hardyBasis_zero (a : HInfty) (n : ℕ) :
    (TauCeti.hardyShift ^ n) (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0)) =
      TauCeti.toeplitz (a : _) (TauCeti.hardyBasis n) := by
  have h1 : Commute (TauCeti.toeplitz (a : _)) TauCeti.hardyShift := by
    rw [TauCeti.hardyShift_def]; exact (TauCeti.commute_toeplitz_fourierLp_one_iff _).mpr a.property
  have h := congrArg (fun T : H2 →L[ℂ] H2 ↦ T (TauCeti.hardyBasis 0)) (h1.pow_right n).eq
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    TauCeti.hardyShift_pow_hardyBasis, add_zero] at h
  exact h.symm

/-- Uniqueness of the Pythagorean mate of `b`. -/
theorem pythagoreanMate_unique {b a₁ a₂ : TauCeti.hardyMultiplierAlgebra}
    (ha₁ : IsPythagoreanMate b a₁) (ha₂ : IsPythagoreanMate b a₂) : a₁ = a₂ := by
  rcases ha₁ with ⟨hout₁, hre₁, him₁, hae₁⟩; rcases ha₂ with ⟨hout₂, hre₂, him₂, hae₂⟩
  rw [TauCeti.isOuterHardy_iff] at hout₁ hout₂
  have hae_norm : ∀ᵐ t ∂μT, ‖(a₁ : LinfT) t‖ = ‖(a₂ : LinfT) t‖ := by
    filter_upwards [hae₁, hae₂] with t h1 h2
    nlinarith [norm_nonneg ((a₁ : LinfT) t), norm_nonneg ((a₂ : LinfT) t)]
  let f₁ : H2 := TauCeti.toeplitz (a₁ : _) (TauCeti.hardyBasis 0)
  let f₂ : H2 := TauCeti.toeplitz (a₂ : _) (TauCeti.hardyBasis 0)
  let M₁ : Submodule ℂ H2 := Submodule.span ℂ (Set.range fun n : ℕ ↦ (TauCeti.hardyShift ^ n) f₁)
  have hdense₁ : DenseRange (M₁.subtype : M₁ → H2) :=
    denseRange_subtype_val.mpr (Submodule.dense_iff_topologicalClosure_eq_top.mpr hout₁.2)
  have hM₁_le : M₁ ≤ LinearMap.range (TauCeti.toeplitz (a₁ : _)).toLinearMap := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨n, rfl⟩
    exact LinearMap.mem_range.mpr
      ⟨TauCeti.hardyBasis n, (hardyShift_pow_toeplitz_hardyBasis_zero a₁ n).symm⟩
  have hmem (z : M₁) : ∃ p : H2, TauCeti.toeplitz (a₁ : _) p = (z : H2) :=
    LinearMap.mem_range.mp (hM₁_le z.2)
  have hT₂_eq_of_T₁_eq {p₁ p₂ : H2}
      (hp : TauCeti.toeplitz (a₁ : _) p₁ = TauCeti.toeplitz (a₁ : _) p₂) :
      TauCeti.toeplitz (a₂ : _) p₁ = TauCeti.toeplitz (a₂ : _) p₂ := by
    rw [← sub_eq_zero, ← map_sub]
    rw [← sub_eq_zero, ← map_sub] at hp
    have hnorm0 : ‖TauCeti.toeplitz (a₂ : _) (p₁ - p₂)‖ = 0 := by
      rw [← norm_toeplitz_apply_eq_of_ae_norm_eq hae_norm (p₁ - p₂), hp, norm_zero]
    exact norm_eq_zero.mp hnorm0
  let φ₀ : M₁ →ₗ[ℂ] H2 :=
    { toFun := fun x ↦ TauCeti.toeplitz (a₂ : _) (Classical.choose (hmem x))
      map_add' := fun x y ↦ by
        rw [← map_add]
        refine hT₂_eq_of_T₁_eq ?_
        rw [map_add, Classical.choose_spec (hmem x), Classical.choose_spec (hmem y),
          Classical.choose_spec (hmem (x + y))]
        rfl
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]
        refine hT₂_eq_of_T₁_eq ?_
        rw [map_smul, Classical.choose_spec (hmem x), Classical.choose_spec (hmem (c • x))]
        rfl }
  have hφ₀_apply (p : H2) (hp : TauCeti.toeplitz (a₁ : _) p ∈ M₁) :
      φ₀ ⟨TauCeti.toeplitz (a₁ : _) p, hp⟩ = TauCeti.toeplitz (a₂ : _) p :=
    hT₂_eq_of_T₁_eq (Classical.choose_spec (hmem ⟨TauCeti.toeplitz (a₁ : _) p, hp⟩))
  have hφ₀_iso : ∀ x : M₁, ‖φ₀ x‖ = ‖x‖ := fun x ↦ by
    obtain ⟨p, hp⟩ := hmem x
    have hx : x = ⟨TauCeti.toeplitz (a₁ : _) p, hp ▸ x.2⟩ := Subtype.ext hp.symm
    rw [hx, hφ₀_apply]
    exact (norm_toeplitz_apply_eq_of_ae_norm_eq hae_norm p).symm
  let Uli : H2 →ₗᵢ[ℂ] H2 := φ₀.extendOfIsometry hdense₁ hφ₀_iso
  let U : H2 →L[ℂ] H2 := Uli.toContinuousLinearMap
  have hU_norm : ∀ x : H2, ‖U x‖ = ‖x‖ := Uli.norm_map
  have hU_iso : Isometry U := Uli.isometry
  have hU_shift (n : ℕ) : U ((TauCeti.hardyShift ^ n) f₁) = (TauCeti.hardyShift ^ n) f₂ := by
    rw [hardyShift_pow_toeplitz_hardyBasis_zero, hardyShift_pow_toeplitz_hardyBasis_zero]
    have hp : TauCeti.toeplitz (a₁ : _) (TauCeti.hardyBasis n) ∈ M₁ :=
      (hardyShift_pow_toeplitz_hardyBasis_zero a₁ n).symm ▸ Submodule.subset_span ⟨n, rfl⟩
    exact (LinearMap.extendOfIsometry_eq φ₀ hdense₁ hφ₀_iso
      ⟨TauCeti.toeplitz (a₁ : _) (TauCeti.hardyBasis n), hp⟩).trans (hφ₀_apply _ hp)
  have hU_comm_shift : Commute U TauCeti.hardyShift := by
    rw [commute_iff_eq]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [← sub_eq_zero]
    have hker : (⊤ : Submodule ℂ H2) ≤
        LinearMap.ker (U.comp TauCeti.hardyShift - TauCeti.hardyShift.comp U).toLinearMap :=
      hout₁.2 ▸ Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr <| by
          rintro _ ⟨n, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          have h1 : TauCeti.hardyShift ((TauCeti.hardyShift ^ n) f₁) =
              (TauCeti.hardyShift ^ (n + 1)) f₁ := by rw [pow_succ']; rfl
          have h2 : TauCeti.hardyShift ((TauCeti.hardyShift ^ n) f₂) =
              (TauCeti.hardyShift ^ (n + 1)) f₂ := by rw [pow_succ']; rfl
          change U (TauCeti.hardyShift ((TauCeti.hardyShift ^ n) f₁)) -
            TauCeti.hardyShift (U ((TauCeti.hardyShift ^ n) f₁)) = 0
          rw [h1, hU_shift, hU_shift, h2, sub_self])
        (U.comp TauCeti.hardyShift - TauCeti.hardyShift.comp U).isClosed_ker
    exact LinearMap.mem_ker.mp (hker Submodule.mem_top)
  have hU_comm : Commute U (TauCeti.toeplitz (fourierLp (T := 1) ∞ (1 : ℤ))) := by
    rwa [← TauCeti.hardyShift_def]
  have hU_range : (LinearMap.range U.toLinearMap) = ⊤ := by
    rw [eq_top_iff, ← hout₂.2]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      hU_iso.isClosedEmbedding.isClosed_range
    rintro _ ⟨n, rfl⟩; exact ⟨(TauCeti.hardyShift ^ n) f₁, hU_shift n⟩
  obtain ⟨θ, hθ_eq, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute U).mpr hU_comm
  have hθ_norm : ‖(θ : LinfT)‖ = 1 := by
    rw [← TauCeti.norm_toeplitz, hθ_eq]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hU_norm]) ?_
    have h := ContinuousLinearMap.le_opNorm U (TauCeti.hardyBasis 0)
    rwa [hU_norm, TauCeti.hardyBasis.orthonormal.1 0, mul_one] at h
  let e : H2 ≃ₗᵢ[ℂ] H2 := { LinearEquiv.ofBijective U.toLinearMap
    ⟨hU_iso.injective, LinearMap.range_eq_top.mp hU_range⟩ with norm_map' := hU_norm }
  have he_symm_comm_shift : Commute (e.symm : H2 →L[ℂ] H2) TauCeti.hardyShift := by
    rw [commute_iff_eq]; refine ContinuousLinearMap.ext fun x ↦ ?_; apply e.injective
    have hc := congrArg (fun T : H2 →L[ℂ] H2 ↦ T (e.symm x)) hU_comm_shift.eq
    change e (TauCeti.hardyShift (e.symm x)) = TauCeti.hardyShift (e (e.symm x)) at hc
    simpa [LinearIsometryEquiv.apply_symm_apply] using hc.symm
  have he_symm_comm :
      Commute (e.symm : H2 →L[ℂ] H2) (TauCeti.toeplitz (fourierLp (T := 1) ∞ (1 : ℤ))) := by
    rwa [← TauCeti.hardyShift_def]
  obtain ⟨ψ, hψ_eq, _⟩ :=
    (TauCeti.existsUnique_toeplitz_eq_iff_commute (e.symm : H2 →L[ℂ] H2)).mpr he_symm_comm
  have hψ_norm : ‖(ψ : LinfT)‖ = 1 := by
    rw [← TauCeti.norm_toeplitz, hψ_eq]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp) ?_
    have h := ContinuousLinearMap.le_opNorm (e.symm : H2 →L[ℂ] H2) (TauCeti.hardyBasis 0)
    rwa [show ‖(e.symm : H2 →L[ℂ] H2) (TauCeti.hardyBasis 0)‖ = 1 from
      (e.symm.norm_map _).trans (TauCeti.hardyBasis.orthonormal.1 0),
      TauCeti.hardyBasis.orthonormal.1 0, mul_one] at h
  have hUf₁ : U f₁ = f₂ := by
    have h0 := hU_shift 0
    simpa only [pow_zero, one_apply_eq_self] using h0
  have hθf₁ : TauCeti.toeplitz (θ : _) f₁ = f₂ := by rw [hθ_eq]; exact hUf₁
  have hψf₂ : TauCeti.toeplitz (ψ : _) f₂ = f₁ := by
    rw [hψ_eq]
    exact e.symm_apply_eq.mpr hUf₁.symm
  have h0_1 : symbolDiskFun θ 0 * symbolDiskFun a₁ 0 = symbolDiskFun a₂ 0 := by
    have h := congrArg (fun g : H2 ↦ g.diskFunction 0) hθf₁
    rwa [TauCeti.diskFunction_toeplitz_apply θ.property f₁ (by norm_num)] at h
  have h0_2 : symbolDiskFun ψ 0 * symbolDiskFun a₂ 0 = symbolDiskFun a₁ 0 := by
    have h := congrArg (fun g : H2 ↦ g.diskFunction 0) hψf₂
    rwa [TauCeti.diskFunction_toeplitz_apply ψ.property f₂ (by norm_num)] at h
  have hθ0_le : ‖symbolDiskFun θ 0‖ ≤ 1 :=
    (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le θ.property
      (Metric.mem_ball_self zero_lt_one)).trans_eq hθ_norm
  have hψ0_le : ‖symbolDiskFun ψ 0‖ ≤ 1 :=
    (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le ψ.property
      (Metric.mem_ball_self zero_lt_one)).trans_eq hψ_norm
  have ha₁_pos : 0 < ‖symbolDiskFun a₁ 0‖ :=
    lt_of_lt_of_le (abs_pos.mpr hre₁.ne') (Complex.abs_re_le_norm _)
  have ha₂_pos : 0 < ‖symbolDiskFun a₂ 0‖ :=
    lt_of_lt_of_le (abs_pos.mpr hre₂.ne') (Complex.abs_re_le_norm _)
  have hnorm_a_eq : ‖symbolDiskFun a₁ 0‖ = ‖symbolDiskFun a₂ 0‖ := le_antisymm
    (by rw [← h0_2, norm_mul]; exact mul_le_of_le_one_left ha₂_pos.le hψ0_le)
    (by rw [← h0_1, norm_mul]; exact mul_le_of_le_one_left ha₁_pos.le hθ0_le)
  have ha_eq0 : symbolDiskFun a₁ 0 = symbolDiskFun a₂ 0 := by
    have h1 : symbolDiskFun a₁ 0 = ((symbolDiskFun a₁ 0).re : ℂ) := Complex.ext rfl him₁
    have h2 : symbolDiskFun a₂ 0 = ((symbolDiskFun a₂ 0).re : ℂ) := Complex.ext rfl him₂
    have hn1 : ‖symbolDiskFun a₁ 0‖ = (symbolDiskFun a₁ 0).re := by
      rw [h1, Complex.norm_real, Real.norm_of_nonneg hre₁.le, Complex.ofReal_re]
    have hn2 : ‖symbolDiskFun a₂ 0‖ = (symbolDiskFun a₂ 0).re := by
      rw [h2, Complex.norm_real, Real.norm_of_nonneg hre₂.le, Complex.ofReal_re]
    rw [h1, h2]; congr 1; linarith
  have hθ0_eq_one : symbolDiskFun θ 0 = 1 := by
    have ha0_ne : symbolDiskFun a₁ 0 ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre₁; linarith
    rw [ha_eq0] at h0_1; exact mul_right_cancel₀ (ha_eq0 ▸ ha0_ne) (h0_1.trans (one_mul _).symm)
  have hθe0_norm : ‖TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)‖ = 1 := by
    rw [hθ_eq, hU_norm, TauCeti.hardyBasis.orthonormal.1 0]
  have htsum : ∑' n : ℕ, ‖TauCeti.hardyBasis.repr
      (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) n‖ ^ 2 = 1 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (TauCeti.hardyBasis.repr (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      hθe0_norm, one_pow] at h; exact h.symm
  have hsum_summable : Summable fun n : ℕ ↦
      ‖TauCeti.hardyBasis.repr (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) n‖ ^ 2 := by
    have h := (lp.memℓp (TauCeti.hardyBasis.repr
      (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)))).summable
      (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have h0_coeff : ‖TauCeti.hardyBasis.repr
      (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) 0‖ ^ 2 = 1 := by
    rw [TauCeti.hardyBasis_repr, Nat.cast_zero, ← TauCeti.HardySpace.diskFunction_apply_zero,
      ← symbolDiskFun_def, hθ0_eq_one, norm_one, one_pow]
  have htail_zero : ∀ n : ℕ, n ≠ 0 →
      TauCeti.hardyBasis.repr (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) n = 0 := by
    have hsplit := hsum_summable.tsum_eq_zero_add; rw [htsum, h0_coeff] at hsplit
    have htail_sum : ∑' n : ℕ, ‖TauCeti.hardyBasis.repr
        (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) (n + 1)‖ ^ 2 = 0 := by linarith
    have hterm_zero : ∀ k : ℕ, ‖TauCeti.hardyBasis.repr
        (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) (k + 1)‖ ^ 2 = 0 := by
      intro k
      have hle := ((summable_nat_add_iff 1).mpr hsum_summable).le_tsum k (fun _ _ ↦ sq_nonneg _)
      linarith [sq_nonneg ‖TauCeti.hardyBasis.repr
        (TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0)) (k + 1)‖]
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simpa [sq_eq_zero_iff] using hterm_zero k
  have hθe0 : TauCeti.toeplitz (θ : _) (TauCeti.hardyBasis 0) = TauCeti.hardyBasis 0 := by
    apply TauCeti.hardyBasis.repr.injective; ext n; rw [HilbertBasis.repr_self, lp.single_apply]
    by_cases hn : n = 0
    · subst hn; rw [Pi.single_eq_same, TauCeti.hardyBasis_repr, Nat.cast_zero,
        ← TauCeti.HardySpace.diskFunction_apply_zero, ← symbolDiskFun_def, hθ0_eq_one]
    · rw [Pi.single_eq_of_ne hn, htail_zero n hn]
  have hf12 : f₁ = f₂ := by
    rw [← hθf₁]
    dsimp only [f₁]
    change TauCeti.toeplitz (a₁ : _) (TauCeti.hardyBasis 0) =
      (TauCeti.toeplitz (θ : _) ∘SL TauCeti.toeplitz (a₁ : _)) (TauCeti.hardyBasis 0)
    rw [TauCeti.toeplitz_comp_of_analytic (θ : _) (a₁ : _)
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp a₁.property),
      mul_comm (θ : LinfT) (a₁ : LinfT),
      ← TauCeti.toeplitz_comp_of_analytic (a₁ : _) (θ : _)
        ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp θ.property),
      ContinuousLinearMap.comp_apply, hθe0]
  apply Subtype.ext; apply TauCeti.eq_of_eqOn_diskFunction_toeplitz a₁.property a₂.property
  intro w _; exact congrArg (fun g : H2 ↦ g.diskFunction w) hf12

/-- For a Pythagorean pair `(b, a)`, `T_{\overline{b}} T_b + T_{\overline{a}} T_a = I`. -/
theorem adjoint_toeplitz_comp_self_add {b a : TauCeti.hardyMultiplierAlgebra}
    (ha : IsPythagoreanMate b a) :
    ContinuousLinearMap.adjoint (TauCeti.toeplitz (b : _)) ∘L TauCeti.toeplitz (b : _) +
      ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _)) ∘L TauCeti.toeplitz (a : _) =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  change ⟪(TauCeti.toeplitz (b : _) y : L2T), (TauCeti.toeplitz (b : _) x : L2T)⟫_ℂ +
    ⟪(TauCeti.toeplitz (a : _) y : L2T), (TauCeti.toeplitz (a : _) x : L2T)⟫_ℂ =
    ⟪(y : L2T), (x : L2T)⟫_ℂ
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra b.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra a.property,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
    Lp.adjoint_multiplicationOperator, Lp.adjoint_multiplicationOperator,
    mul_op_comp_mul_op, mul_op_comp_mul_op, ← inner_add_right, ← add_apply,
    ← Lp.multiplicationOperator_add, add_comm (star (b : LinfT) * (b : LinfT)),
    star_mul_add_star_mul_eq_one ha, mul_op_one]

private lemma hInftyBoundaryEquiv_image_closedBall :
    (Complex.hInftyBoundaryEquiv.toLinearEquiv.restrictScalars ℝ) ''
        Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 =
      Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1 := by
  ext b
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hB ⊢
    change ‖(Complex.hInftyBoundaryEquiv B : LinfT)‖ ≤ 1
    rwa [Complex.norm_hInftyBoundaryEquiv]
  · intro hb
    refine ⟨Complex.hInftyBoundaryEquiv.symm b, ?_, Complex.hInftyBoundaryEquiv.apply_symm_apply b⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
    rw [← Complex.norm_hInftyBoundaryEquiv (Complex.hInftyBoundaryEquiv.symm b),
      Complex.hInftyBoundaryEquiv.apply_symm_apply]
    exact hb

private lemma mem_extremePoints_hInftyBoundaryEquiv_iff
    (B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    Complex.hInftyBoundaryEquiv B ∈
        Set.extremePoints ℝ (Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1) ↔
      B ∈ Set.extremePoints ℝ
        (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) := by
  let L := Complex.hInftyBoundaryEquiv.toLinearEquiv.restrictScalars ℝ
  rw [← hInftyBoundaryEquiv_image_closedBall, ← image_extremePoints L]
  exact L.injective.mem_set_image

/-- **de Leeuw–Rudin / Szegő characterization of non-extremality**: a symbol `b ∈ H^∞(𝕋)` is
non-extreme in the closed unit ball of `H^∞(𝕋)` if and only if it admits an outer Pythagorean
mate `a ∈ H^∞(𝕋)`. -/
theorem isNonExtremeSymbol_iff_exists_isPythagoreanMate
    (b : TauCeti.hardyMultiplierAlgebra) :
    IsNonExtremeSymbol b ↔ ∃ a : TauCeti.hardyMultiplierAlgebra, IsPythagoreanMate b a := by
  let B := Complex.hInftyBoundaryEquiv.symm b
  have hb_eq : b = Complex.hInftyBoundaryEquiv B :=
    (Complex.hInftyBoundaryEquiv.apply_symm_apply b).symm
  have hvol : (volume : Measure UnitAddCircle) = μT := by
    simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
  have hB_mem_iff :
      B ∈ Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 ↔
        b ∈ Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖b‖ = ‖B‖ := by
      rw [hb_eq]
      exact Complex.norm_hInftyBoundaryEquiv B
    rw [hnorm]
  have hB_ext_iff :
      B ∈ Set.extremePoints ℝ
          (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) ↔
        b ∈ Set.extremePoints ℝ (Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1) := by
    rw [hb_eq]
    exact (mem_extremePoints_hInftyBoundaryEquiv_iff B).symm
  constructor
  · rintro ⟨hb_mem, hb_non⟩
    have hB_mem : B ∈ Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 :=
      hB_mem_iff.mpr hb_mem
    have hB_non : B ∉ Set.extremePoints ℝ
        (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) :=
      fun h ↦ hb_non (hB_ext_iff.mp h)
    obtain ⟨A, hAB, -⟩ := Complex.existsUnique_isPythagoreanPair hB_mem hB_non
    rw [Complex.isPythagoreanPair_iff] at hAB
    refine ⟨Complex.hInftyBoundaryEquiv A, ?_, ?_, ?_, ?_⟩
    · exact Complex.isOuterHardy_toeplitz_hInftyBoundaryEquiv_zero_of_isOuterElement hAB.2.2.1
    · rw [symbolDiskFun_def, Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero A
        (Metric.mem_ball_self zero_lt_one)]
      exact hAB.2.2.2.1
    · rw [symbolDiskFun_def, Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero A
        (Metric.mem_ball_self zero_lt_one)]
      exact hAB.2.2.2.2.1
    · rw [hb_eq]
      have haeA := Complex.ae_hInftyBoundaryEquiv A
      have haeB := Complex.ae_hInftyBoundaryEquiv B
      have hae_pair := hAB.2.2.2.2.2
      rw [hvol] at hae_pair
      filter_upwards [haeA, haeB, hae_pair] with t htA htB ht
      rw [htA, htB]
      exact ht
  · rintro ⟨a, ha⟩
    have hae_le : ∀ᵐ t ∂μT, ‖(b : LinfT) t‖ ≤ 1 := by
      filter_upwards [ha.2.2.2] with t ht
      have hsq : ‖(b : LinfT) t‖ ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg ‖(a : LinfT) t‖]
      nlinarith [norm_nonneg ((b : LinfT) t)]
    have hb_norm : ‖(b : LinfT)‖ ≤ 1 := by
      have hle := Lp.norm_le_of_ae_bound zero_le_one hae_le
      rwa [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] at hle
    have hb_mem : b ∈ Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1 := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hB_mem : B ∈ Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 :=
      hB_mem_iff.mpr hb_mem
    have ha0_ne : symbolDiskFun a 0 ≠ 0 := fun h0 ↦ by
      have hre := ha.2.1
      rw [h0, Complex.zero_re] at hre
      linarith
    have ha0_sq_pos : 0 < ‖symbolDiskFun a 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0_ne)
    let K : ℝ := (‖symbolDiskFun a 0‖ ^ 2)⁻¹
    have hK : 0 ≤ K := inv_nonneg.mpr ha0_sq_pos.le
    have hbd : ∀ u : TauCeti.HardySpace,
        ‖u.diskFunction 0‖ ^ 2 ≤
          K * (‖u‖ ^ 2 - ‖DeBrangesRovnyak.analyticToeplitz B u‖ ^ 2) := by
      intro u
      have hnorm_sum : ‖u‖ ^ 2 =
          ‖TauCeti.toeplitz (b : _) u‖ ^ 2 + ‖TauCeti.toeplitz (a : _) u‖ ^ 2 := by
        have hid := congrArg (fun T : H2 →L[ℂ] H2 ↦ RCLike.re ⟪u, T u⟫_ℂ)
          (adjoint_toeplitz_comp_self_add ha)
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, inner_add_right,
          ContinuousLinearMap.adjoint_inner_right, map_add] at hid
        rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hid
        exact hid.symm
      have hB_eq_b : DeBrangesRovnyak.analyticToeplitz B u = TauCeti.toeplitz (b : _) u := by
        rw [DeBrangesRovnyak.analyticToeplitz_def, ← hb_eq]
      have hdiff : ‖u‖ ^ 2 - ‖DeBrangesRovnyak.analyticToeplitz B u‖ ^ 2 =
          ‖TauCeti.toeplitz (a : _) u‖ ^ 2 := by
        rw [hB_eq_b]
        linarith
      have hval0 : (TauCeti.toeplitz (a : _) u).diskFunction 0 =
          symbolDiskFun a 0 * u.diskFunction 0 := by
        rw [TauCeti.diskFunction_toeplitz_apply a.property u (by norm_num), symbolDiskFun_def]
      have hle_tau : ‖(TauCeti.toeplitz (a : _) u).diskFunction 0‖ ≤
          ‖TauCeti.toeplitz (a : _) u‖ := by
        simpa using (TauCeti.toeplitz (a : _) u).norm_diskFunction_le (by norm_num : ‖(0 : ℂ)‖ < 1)
      have hsq_tau : ‖symbolDiskFun a 0‖ ^ 2 * ‖u.diskFunction 0‖ ^ 2 ≤
          ‖TauCeti.toeplitz (a : _) u‖ ^ 2 := by
        calc ‖symbolDiskFun a 0‖ ^ 2 * ‖u.diskFunction 0‖ ^ 2
            = ‖(TauCeti.toeplitz (a : _) u).diskFunction 0‖ ^ 2 := by
              rw [hval0, norm_mul, mul_pow]
          _ ≤ ‖TauCeti.toeplitz (a : _) u‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle_tau 2
      rw [hdiff]
      dsimp only [K]
      rw [inv_mul_eq_div, le_div_iff₀' ha0_sq_pos]
      exact hsq_tau
    have hB_non : B ∉ Set.extremePoints ℝ
        (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) :=
      Complex.not_mem_extremePoints_of_eval_le_defect hB_mem (Metric.mem_ball_self zero_lt_one)
        hK hbd
    exact ⟨hb_mem, fun h ↦ hB_non (hB_ext_iff.mpr h)⟩

/-- The zero symbol `0 ∈ H^∞(𝕋)` is non-extreme (with Pythagorean mate `1`). -/
theorem isNonExtremeSymbol_zero : IsNonExtremeSymbol (0 : TauCeti.hardyMultiplierAlgebra) := by
  have h1 : TauCeti.toeplitz ((1 : TauCeti.hardyMultiplierAlgebra) : _) (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 0 := by
    rw [Subalgebra.coe_one, ← map_one (algebraMap ℂ LinfT), TauCeti.toeplitz_algebraMap 1,
      smul_apply, one_smul, ContinuousLinearMap.id_apply]
  have hval : symbolDiskFun (1 : TauCeti.hardyMultiplierAlgebra) 0 = 1 := by
    rw [symbolDiskFun_def, h1, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
  refine (isNonExtremeSymbol_iff_exists_isPythagoreanMate 0).mpr ⟨1, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact TauCeti.isOuterHardy_hardyBasis_zero
  · rw [hval]; simp
  · rw [hval]; simp
  · have hone : ((1 : HInfty) : LinfT) =ᵐ[μT] 1 := Lp.coeFn_one
    have hzero : ((0 : HInfty) : LinfT) =ᵐ[μT] 0 := Lp.coeFn_zero ℂ ∞ μT
    filter_upwards [hone, hzero] with t h1t h0t
    rw [h1t, h0t]
    simp

/-- Existence and uniqueness of the Pythagorean mate of a non-extreme symbol `b`. -/
theorem existsUnique_pythagoreanMate {b : TauCeti.hardyMultiplierAlgebra}
    (hne : IsNonExtremeSymbol b) :
    ∃! a : TauCeti.hardyMultiplierAlgebra, IsPythagoreanMate b a := by
  obtain ⟨a, ha⟩ := (isNonExtremeSymbol_iff_exists_isPythagoreanMate b).mp hne
  exact ⟨a, ha, fun a' ha' ↦ pythagoreanMate_unique ha' ha⟩

/-- The unique Pythagorean mate `a` of a non-extreme symbol `b`. -/
def pythagoreanMate (b : TauCeti.hardyMultiplierAlgebra)
    (hne : IsNonExtremeSymbol b) : TauCeti.hardyMultiplierAlgebra :=
  Classical.choose ((isNonExtremeSymbol_iff_exists_isPythagoreanMate b).mp hne)

/-- The Pythagorean mate `pythagoreanMate b hne` satisfies `IsPythagoreanMate b`. -/
theorem pythagoreanMate_spec (b : TauCeti.hardyMultiplierAlgebra)
    (hne : IsNonExtremeSymbol b) : IsPythagoreanMate b (pythagoreanMate b hne) :=
  Classical.choose_spec ((isNonExtremeSymbol_iff_exists_isPythagoreanMate b).mp hne)

/-- Any Pythagorean mate of `b` equals `pythagoreanMate b hne`. -/
theorem eq_pythagoreanMate {b a : TauCeti.hardyMultiplierAlgebra}
    {hne : IsNonExtremeSymbol b} (ha : IsPythagoreanMate b a) :
    a = pythagoreanMate b hne :=
  pythagoreanMate_unique ha (pythagoreanMate_spec b hne)

/-- If `a e_0` is outer, then `T_{\overline{a}} = (T_a)^\dagger` is injective on `H^2`. -/
theorem adjoint_toeplitz_injective_of_isOuterHardy {a : TauCeti.hardyMultiplierAlgebra}
    (ha : TauCeti.IsOuterHardy (TauCeti.toeplitz (a : _) (TauCeti.hardyBasis 0))) :
    Function.Injective (ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))) := by
  change Function.Injective (ContinuousLinearMap.adjoint (TauCeti.toeplitz (a : _))).toLinearMap
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have htop : (⊤ : Submodule ℂ H2) ≤ (innerSL ℂ x).ker :=
    (TauCeti.isOuterHardy_iff.mp ha).2 ▸ Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr <| by
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          hardyShift_pow_toeplitz_hardyBasis_zero, ← ContinuousLinearMap.adjoint_inner_left, hx,
          inner_zero_left])
      (innerSL ℂ x).isClosed_ker
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (htop Submodule.mem_top)

end NonExtremeAndMate

end Papers.arxiv_2405_14694
