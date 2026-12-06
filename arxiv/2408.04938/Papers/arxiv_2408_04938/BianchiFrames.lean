module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert W. Scholtens, Marcello Seri, Holger
   Waalkens, Rien van de Weygaert, "Fundamental Cosmic Anisotropy and its Ramifications I:
   Killing vector fields and constructing their metric", arXiv:2408.04938 (v4),
   https://arxiv.org/abs/2408.04938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Bianchi.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_2408_04938.BianchiFramesBase
public import Papers.arxiv_2408_04938.BianchiFramesPart1
public import Papers.arxiv_2408_04938.BianchiFramesPart2

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Table 1 Disproofs and 3D Realizations (Section 2)

Universal disproofs and concrete smooth 3D realizations (including the open submanifold `uIX` for
Bianchi IX) for the Table 1 (`\label{tab:forms}`, `results.tex:49, 52, 54`) discrepancies in
Scholtens, Seri, Waalkens, and van de Weygaert, *Fundamental Cosmic Anisotropy and its
Ramifications I: Killing vector fields and constructing their metric* (`arXiv:2408.04938v4`).

## Main declarations

* **Bianchi IV (`results.tex:49`)**: `bianchiIV_printed_r_pde_bracket_ne_zero`,
  `bianchiIV_printed_r_pde_disproof`, `bianchiIV3DXiFun`, `bianchiIV3DXi`, `bianchiIV3DPreKLA`,
  `bianchiIV3DP`, `bianchiIV3DQ`, `bianchiIV3DR`, `bianchiIV3DInvariantFrame`,
  `bianchiIV3D_printed_r_pde_false`, `bianchiIV3D_printed_r_pde_bracket_ne_zero`.
* **Bianchi `VII_h` (`results.tex:52`, `h^2 < 4`)**: `bianchiVII_printed_pde_inconsistent`,
  `bianchiVII_printed_r_pde_disproof`, `bianchiVIIPrintedX3`, `bianchiVII_printed_X3_bracket`,
  `bianchiVII_printed_X3_disproof`, `bianchiVII_printed_X3_with_printed_pdes_disproof`,
  `bianchiVII3DXiFun`, `bianchiVII3DXi`, `bianchiVII3DPreKLA`, `bianchiVII3DP`, `bianchiVII3DQ`,
  `bianchiVII3DR`, `bianchiVII3DInvariantFrame`, `bianchiVII3D_printed_p_pde_false`,
  `bianchiVII3D_printed_q_pde_false`, `bianchiVII3D_printed_r_pde_false`,
  `bianchiVII3D_printed_X3_disproof`, `bianchiVII0_printed_X3_disproof`.
* **Bianchi IX (`results.tex:54`)**: `bianchiIX_printed_r_pde_inconsistent`,
  `bianchiIX_printed_table2_disproof`, `uIX`, `uIX_cos_ne_zero`, `bianchiIXXiFun`,
  `bianchiIX3DXi`, `bianchiIX3DPreKLA`, `bianchiIX3DP`, `bianchiIX3DQ`, `bianchiIX3DR`,
  `bianchiIX3DInvariantFrame`, `bianchiIX3D_printed_r_pde_false`.

## Source correspondence

* `results.tex`:
  * Section 2 Table 1 (`\label{tab:forms}`, lines 49, 52, 54).

## Formalization Notes

* `results.tex:49` (Bianchi IV): printed `ξ_3(r) = e^r` fails whenever `r ≠ 0` and on the 3D
  realization `bianchiIV3DPreKLA`; adjusted to `ξ_3(r) = 1` in `BianchiFramesPart1.lean`.
* `results.tex:52` (Bianchi `VII_h`): printed `ξ_3(p) = q`, `ξ_2(q) = -1`, `ξ_3(r) = -Δ^2 /
  (h^2/4 + Δ^2)`, and `X_3 = q ξ_1 - (p + q) ξ_2 + ξ_3` fail universally and on
  `bianchiVII3DPreKLA`; adjusted to `ξ_3(p) = -q`, `ξ_2(q) = 1`, `ξ_3(r) = 1`, and
  `X_3 = q ξ_1 - (p + h q) ξ_2 + ξ_3` in `BianchiFramesPart2.lean`.
* `results.tex:54` (Bianchi IX): printed `ξ_3(r) = -cos(p) / cos(q)` fails Frobenius
  integrability on any nonempty manifold with `cos(q) ≠ 0` and on `uIX`; adjusted to
  `cos(p) / cos(q)` in `BianchiFramesPart2.lean`.
-/

public section

noncomputable section

open LieAlgebra Manifold Module Set TopologicalSpace TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2408_04938

/-! ### 1. Coordinate-Space and Open-Submanifold Helpers -/

section PrivateCoordHelpers

private def coordProj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj i)

@[simp] private lemma coordProj3_apply (i : Fin 3) (v : Fin 3 → ℝ) :
    coordProj3 i v = v i := rfl

private lemma fin3_mlieBracket_eq (x : Fin 3 → ℝ) (U V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    {U' V' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hU : HasFDerivAt U U' x) (hV : HasFDerivAt V V' x) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y : Fin 3 → ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (U y))
      (fun y : Fin 3 → ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (V y)) x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (V' (U x) - U' (V x)) := by
  have h1 := congrFun (mlieBracket_eq_lieBracket (𝕜 := ℝ) (F := Fin 3 → ℝ)
    (V := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (U y))
    (W := fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (V y))) x
  have h2 : VectorField.lieBracket ℝ U V x = V' (U x) - U' (V x) := by
    rw [VectorField.lieBracket, hU.fderiv, hV.fderiv]
  exact h1.trans h2

private lemma mvfderiv_coordProj3 (k : Fin 3) (x : Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y k) x
      ((tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm v) = v k := by
  have hmf : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (coordProj3 k) x =
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) (coordProj3 k x)).symm.toContinuousLinearMap.comp
        ((coordProj3 k).comp
          (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).toContinuousLinearMap)) :=
    ((coordProj3 k).hasFDerivAt.hasMFDerivAt (x := x)).mfderiv
  rw [mvfderiv_apply_eq_mfderiv_apply]
  change (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (coordProj3 k) x)
      ((tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm v) = _
  rw [hmf]
  rfl

private def openCast {U : Opens (Fin 3 → ℝ)} (x : U) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x ≃L[ℝ] (Fin 3 → ℝ) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) x).trans
    (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) (x : Fin 3 → ℝ))

private lemma mpullback_subtype_val_apply {U : Opens (Fin 3 → ℝ)}
    (V : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) (x : U) :
    mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val : U → Fin 3 → ℝ) V x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) x).symm (V x.1) := by
  rw [VectorField.mpullback_apply, mfderiv_subtype_val, ContinuousLinearMap.inverse_equiv]
  rfl

private lemma mvfderiv_openCoordProj3 {U : Opens (Fin 3 → ℝ)} (k : Fin 3) (x : U)
    (v : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : U ↦ y.1 k) x ((openCast x).symm v) = v k := by
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (⇑(coordProj3 k) ∘ (Subtype.val : U → Fin 3 → ℝ))
    x ((openCast x).symm v) = v k
  rw [mvfderiv_comp_apply x
    ((coordProj3 k).differentiableAt.mdifferentiableAt)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
    mfderiv_subtype_val]
  have heq : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) x) ((openCast x).symm v) =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x.1).symm v := by
    dsimp [openCast]
    exact (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) x).apply_symm_apply _
  rw [ContinuousLinearEquiv.coe_coe, heq]
  exact mvfderiv_coordProj3 k x.1 v

private lemma eq_zero_of_two_sum_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) {c₀ c₁ : ℝ} (h : c₀ • b 0 + c₁ • b 1 = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hr0 := congrArg (fun v ↦ b.repr v 0) h
  have hr1 := congrArg (fun v ↦ b.repr v 1) h
  simp only [map_add, map_smul, map_zero, Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.isValue, Finsupp.coe_zero,
    Pi.zero_apply] at hr0 hr1
  norm_num at hr0 hr1
  exact ⟨hr0, hr1⟩

private lemma bianchiVBasis_val (i : Fin 3) : bianchiVBasis i = Pi.single i 1 := rfl

end PrivateCoordHelpers

/-! ### 2. Bianchi IV: Universal Disproof of `ξ_3(r) = e^r` and Concrete 3D Realization -/

section BianchiIVNotes

private lemma bianchiIV_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.IV.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![1, 1, 0]],
        ![![-1, 0, 0], ![-1, -1, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Universal disproof of the literal Table 1 Bianchi IV PDE `ξ_3(r) = e^r` (`results.tex:49`):
at any point `x` where `r x ≠ 0`, `mvfderiv I r x (P.ξ 2 x) = Real.exp (r x)` forces
`[ξ_3, X_1] x ≠ 0`. -/
theorem bianchiIV_printed_r_pde_bracket_ne_zero [CompleteSpace E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (x : M) (hrx : r x ≠ 0)
    (hr_printed : mvfderiv I r x (P.ξ 2 x) = Real.exp (r x)) :
    mlieBracket I (P.ξ 2)
      (table2Section P p q r hp hq hr bianchiIVMatrix contDiff_bianchiIVMatrix 0) x ≠ 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hX0 : (table2Section P p q r hp hq hr bianchiIVMatrix contDiff_bianchiIVMatrix 0 :
      (y : M) → TangentSpace I y) = (fun y ↦ Real.exp (r y)) • ⇑(P.ξ 0) := by
    funext y; simp [table2Section_apply, Fin.sum_univ_three]
  have hexp_md : MDiffAt (fun y ↦ Real.exp (r y)) x :=
    (Real.contDiff_exp.comp_contMDiff hr).mdifferentiableAt (by simp)
  have hexp_deriv : mvfderiv I (fun y ↦ Real.exp (r y)) x (P.ξ 2 x) =
      Real.exp (r x) * mvfderiv I r x (P.ξ 2 x) := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.exp t.1)
        (tripleLinear (Real.exp (r x)) 0 0) (r x, 0, 0) :=
      ((Real.hasDerivAt_exp (r x)).comp_hasFDerivAt (r x, 0, 0)
        (hasFDerivAt_triple_p (r x) 0 0)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ Real.exp u)
      (hr.mdifferentiableAt (by simp)) mdifferentiableAt_const mdifferentiableAt_const
      hF (P.ξ 2 x)
    rw [hcomp]; ring
  have hbr20 : mlieBracket I (P.ξ 2) (P.ξ 0) x = -P.ξ 0 x := by
    rw [mlieBracket_swap_apply, P.bracket_eq 0 2 x, hC]
    simp [bianchiIV_structConst_val, Fin.sum_univ_three]
  rw [hX0, mlieBracket_smul_right hexp_md ((P.ξ 0).contMDiff.mdifferentiableAt (by simp)),
    hexp_deriv, hr_printed, hbr20, smul_neg, ← neg_smul, ← add_smul]
  have hcoeff : Real.exp (r x) * Real.exp (r x) + -Real.exp (r x) ≠ 0 := by
    have hne1 : Real.exp (r x) ≠ 1 := fun h ↦ hrx ((Real.exp_eq_one_iff (r x)).mp h)
    have hne0 : Real.exp (r x) ≠ 0 := Real.exp_ne_zero _
    intro h0
    apply hne1
    have hfac : Real.exp (r x) * (Real.exp (r x) - 1) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne0)
  have hxi0 : P.ξ 0 x ≠ 0 := by
    rw [← P.frameAt_apply x 0]; exact (P.frameAt x).ne_zero 0
  exact smul_ne_zero hcoeff hxi0

/-- Universal disproof of the literal Table 1 Bianchi IV PDE system (`results.tex:49`) whenever
`∃ x, r x ≠ 0`: `[ξ_a, X_i]` cannot vanish everywhere. -/
theorem bianchiIV_printed_r_pde_disproof [CompleteSpace E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IV.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hr_ne : ∃ x, r x ≠ 0)
    (hr_printed : ∀ a x, mvfderiv I r x (P.ξ a x) = ![0, 0, Real.exp (r x)] a) :
    ¬ ∀ a i x, mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr bianchiIVMatrix contDiff_bianchiIVMatrix i) x = 0 := by
  intro hcomm
  obtain ⟨x, hrx⟩ := hr_ne
  exact bianchiIV_printed_r_pde_bracket_ne_zero P hC p q r hp hq hr x hrx (hr_printed 2 x)
    (hcomm 2 0 x)

/-- Coordinate functions of the canonical smooth Bianchi IV pre-KLA on `Fin 3 → ℝ`
(`ξ₀ = ∂₁, ξ₁ = ∂₂, ξ₂ = ∂₀ + (x₁ + x₂) ∂₁ + x₂ ∂₂`). -/
def bianchiIV3DXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![bianchiVBasis 1, bianchiVBasis 2, ![1, x 1 + x 2, x 2]] a

theorem bianchiIV3DXiFun_def :
    bianchiIV3DXiFun = fun a x ↦ ![bianchiVBasis 1, bianchiVBasis 2, ![1, x 1 + x 2, x 2]] a := by
  rfl

@[simp, grind =] theorem bianchiIV3DXiFun_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIV3DXiFun a x = ![bianchiVBasis 1, bianchiVBasis 2, ![1, x 1 + x 2, x 2]] a := by rfl

private lemma bianchiIV3DXiFun_hasFDerivAt (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (bianchiIV3DXiFun a)
      (![0, 0, ContinuousLinearMap.pi
        ![0, coordProj3 1 + coordProj3 2, coordProj3 2]] a) x := by
  fin_cases a
  · exact hasFDerivAt_const _ x
  · exact hasFDerivAt_const _ x
  · refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hasFDerivAt_const _ x
    · exact (coordProj3 1).hasFDerivAt.add (coordProj3 2).hasFDerivAt
    · exact (coordProj3 2).hasFDerivAt

/-- Smooth sections of the canonical Bianchi IV pre-KLA on `Fin 3 → ℝ`. -/
def bianchiIV3DXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (bianchiIV3DXiFun a x), by
    refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun x : Fin 3 → ℝ ↦ bianchiIV3DXiFun a x)).2 ?_
    fin_cases a
    · exact contDiff_const
    · exact contDiff_const
    · refine contDiff_pi.mpr fun k ↦ ?_
      fin_cases k
      · exact contDiff_const
      · exact (coordProj3 1).contDiff.add (coordProj3 2).contDiff
      · exact (coordProj3 2).contDiff⟩

@[simp, grind =] theorem bianchiIV3DXi_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIV3DXi a x = (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (bianchiIV3DXiFun a x) := by
  rfl

private def bianchiIV3DFrameEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 2, v 0 + v 2 * (x 1 + x 2), v 1 + v 2 * x 2]
  invFun w := ![w 1 - w 0 * (x 1 + x 2), w 2 - w 0 * x 2, w 0]
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv w := by ext k; fin_cases k <;> simp
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp <;> ring

/-- Concrete smooth **Bianchi IV pre-KLA** on `Fin 3 → ℝ`. -/
def bianchiIV3DPreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := bianchiIV3DXi
  frameAt x :=
    ((Pi.basisFun ℝ (Fin 3)).map (bianchiIV3DFrameEquiv x)).map
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply, Basis.map_apply, Pi.basisFun_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [bianchiIV3DFrameEquiv, bianchiIV3DXiFun, bianchiVBasis_val]
  structConst := BianchiTable2Type.IV.structConst
  bracket_eq a b x := by
    have hbr := fin3_mlieBracket_eq x (bianchiIV3DXiFun a) (bianchiIV3DXiFun b)
      (bianchiIV3DXiFun_hasFDerivAt x a) (bianchiIV3DXiFun_hasFDerivAt x b)
    have hsum :
        (∑ c : Fin 3, BianchiTable2Type.IV.structConst a b c • bianchiIV3DXi c x) =
          (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm
            (∑ c : Fin 3, BianchiTable2Type.IV.structConst a b c • bianchiIV3DXiFun c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIV3DXiFun a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIV3DXiFun b y)) x = _
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [bianchiIV_structConst_val, Fin.sum_univ_three, bianchiIV3DXiFun, bianchiVBasis_val]

@[simp, grind =] theorem bianchiIV3DPreKLA_xi (a : Fin 3) :
    bianchiIV3DPreKLA.ξ a = bianchiIV3DXi a := by rfl

@[simp, grind =] theorem bianchiIV3DPreKLA_structConst :
    bianchiIV3DPreKLA.structConst = BianchiTable2Type.IV.structConst := by rfl

/-- Coordinate function `p(x) = x₁` for `bianchiIV3DPreKLA`. -/
def bianchiIV3DP (x : Fin 3 → ℝ) : ℝ := x 1

/-- Coordinate function `q(x) = x₂` for `bianchiIV3DPreKLA`. -/
def bianchiIV3DQ (x : Fin 3 → ℝ) : ℝ := x 2

/-- Coordinate function `r(x) = x₀` for `bianchiIV3DPreKLA`. -/
def bianchiIV3DR (x : Fin 3 → ℝ) : ℝ := x 0

@[simp, grind =] theorem bianchiIV3DP_apply (x : Fin 3 → ℝ) : bianchiIV3DP x = x 1 := by rfl
@[simp, grind =] theorem bianchiIV3DQ_apply (x : Fin 3 → ℝ) : bianchiIV3DQ x = x 2 := by rfl
@[simp, grind =] theorem bianchiIV3DR_apply (x : Fin 3 → ℝ) : bianchiIV3DR x = x 0 := by rfl

theorem contMDiff_bianchiIV3DP : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIV3DP :=
  (coordProj3 1).contDiff.contMDiff

theorem contMDiff_bianchiIV3DQ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIV3DQ :=
  (coordProj3 2).contDiff.contMDiff

theorem contMDiff_bianchiIV3DR : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIV3DR :=
  (coordProj3 0).contDiff.contMDiff

theorem bianchiIV3D_p_pde (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIV3DP x (bianchiIV3DPreKLA.ξ a x) =
      ![1, 0, bianchiIV3DP x + bianchiIV3DQ x] a := by
  rw [bianchiIV3DPreKLA_xi, bianchiIV3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y 1) x _ = _
  rw [mvfderiv_coordProj3 1 x (bianchiIV3DXiFun a x)]
  fin_cases a <;> simp [bianchiIV3DXiFun, bianchiVBasis_val]

theorem bianchiIV3D_q_pde (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIV3DQ x (bianchiIV3DPreKLA.ξ a x) =
      ![0, 1, bianchiIV3DQ x] a := by
  rw [bianchiIV3DPreKLA_xi, bianchiIV3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y 2) x _ = _
  rw [mvfderiv_coordProj3 2 x (bianchiIV3DXiFun a x)]
  fin_cases a <;> simp [bianchiIV3DXiFun, bianchiVBasis_val]

theorem bianchiIV3D_r_pde (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIV3DR x (bianchiIV3DPreKLA.ξ a x) = ![0, 0, 1] a := by
  rw [bianchiIV3DPreKLA_xi, bianchiIV3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y 0) x _ = _
  rw [mvfderiv_coordProj3 0 x (bianchiIV3DXiFun a x)]
  fin_cases a <;> simp [bianchiIV3DXiFun, bianchiVBasis_val]

/-- Non-vacuity witness: the repaired Table 1 Bianchi IV invariant frame on `Fin 3 → ℝ`,
normalized at `0`. -/
def bianchiIV3DInvariantFrame : InvariantFrame bianchiIV3DPreKLA :=
  table2BianchiIVInvariantFrame bianchiIV3DPreKLA rfl
    bianchiIV3DP bianchiIV3DQ bianchiIV3DR
    contMDiff_bianchiIV3DP contMDiff_bianchiIV3DQ contMDiff_bianchiIV3DR
    bianchiIV3D_p_pde bianchiIV3D_q_pde bianchiIV3D_r_pde

theorem bianchiIV3DInvariantFrame_normalized (i : Fin 3) :
    bianchiIV3DInvariantFrame.X i 0 = bianchiIV3DPreKLA.ξ i 0 :=
  table2BianchiIVInvariantFrame_normalized bianchiIV3DPreKLA rfl
    bianchiIV3DP bianchiIV3DQ bianchiIV3DR
    contMDiff_bianchiIV3DP contMDiff_bianchiIV3DQ contMDiff_bianchiIV3DR
    bianchiIV3D_p_pde bianchiIV3D_q_pde bianchiIV3D_r_pde (by rfl) (by rfl) (by rfl) i

theorem bianchiIV3DInvariantFrame_structConst (i j : Fin 3) (x : Fin 3 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (bianchiIV3DInvariantFrame.X i) (bianchiIV3DInvariantFrame.X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.IV.structConst i j k) •
        bianchiIV3DInvariantFrame.X k x :=
  table2BianchiIVInvariantFrame_structConst bianchiIV3DPreKLA rfl
    bianchiIV3DP bianchiIV3DQ bianchiIV3DR
    contMDiff_bianchiIV3DP contMDiff_bianchiIV3DQ contMDiff_bianchiIV3DR
    bianchiIV3D_p_pde bianchiIV3D_q_pde bianchiIV3D_r_pde (x₀ := 0) (by rfl) (by rfl)
      (by rfl) i j x

/-- Concrete 3D disproof of the printed Bianchi IV PDE `ξ_3(r) = e^r` (`results.tex:49`) on
`bianchiIV3DPreKLA` at `x = ![1, 0, 0]`: `ξ_3(r) = 1 ≠ e^1`. -/
theorem bianchiIV3D_printed_r_pde_false :
    ¬ ∀ a (x : Fin 3 → ℝ),
      mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIV3DR x (bianchiIV3DPreKLA.ξ a x) =
        ![0, 0, Real.exp (bianchiIV3DR x)] a := by
  intro h
  have h1 := h 2 ![1, 0, 0]
  rw [bianchiIV3D_r_pde] at h1
  simp only [Matrix.cons_val_two, bianchiIV3DR_apply] at h1
  exact one_ne_zero ((Real.exp_eq_one_iff (1 : ℝ)).mp h1.symm)

/-- On `bianchiIV3DPreKLA`, any smooth `r'` satisfying `ξ_3(r') = e^{r'}` with `r' ![1, 0, 0] ≠ 0`
yields `[ξ_3, X_1] ![1, 0, 0] ≠ 0`. -/
theorem bianchiIV3D_printed_r_pde_bracket_ne_zero (r' : (Fin 3 → ℝ) → ℝ)
    (hr' : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ r')
    (hr'ne : r' ![1, 0, 0] ≠ 0)
    (hr'_pde : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) r' ![1, 0, 0] (bianchiIV3DPreKLA.ξ 2 ![1, 0, 0]) =
      Real.exp (r' ![1, 0, 0])) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIV3DPreKLA.ξ 2)
      (table2Section bianchiIV3DPreKLA bianchiIV3DP bianchiIV3DQ r'
        contMDiff_bianchiIV3DP contMDiff_bianchiIV3DQ hr'
        bianchiIVMatrix contDiff_bianchiIVMatrix 0) ![1, 0, 0] ≠ 0 :=
  bianchiIV_printed_r_pde_bracket_ne_zero bianchiIV3DPreKLA rfl
    bianchiIV3DP bianchiIV3DQ r' contMDiff_bianchiIV3DP contMDiff_bianchiIV3DQ hr'
    ![1, 0, 0] hr'ne hr'_pde

end BianchiIVNotes

/-! ### 3. Bianchi `VII_h`: Universal Disproofs and Concrete 3D Realizations -/

section BianchiVIINotes

private lemma bianchiVII_structConst_val (h : ℝ) (hh : h ^ 2 < 4) (a b c : Fin 3) :
    (BianchiTable2Type.VII h hh).structConst a b c =
      ![![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]],
        ![![0, 0, 0], ![0, 0, 0], ![-1, h, 0]],
        ![![0, -1, 0], ![1, -h, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Universal Frobenius integrability disproof of the printed Table 1 Bianchi `VII_h` PDEs
(`results.tex:52`, `ξ_2(q) = -1` and `ξ_3(p) = q, ξ_3(q) = p + h q`): `[ξ_1, ξ_3](q) = ξ_2(q) = -1`
contradicts `ξ_1(ξ_3(q)) - ξ_3(ξ_1(q)) = 1` on any nonempty manifold `M`. -/
theorem bianchiVII_printed_pde_inconsistent [Nonempty M] [CompleteSpace E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) = ![1, 0, q x] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, -1, p x + h * q x] a) : False := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hcomm := mvfderiv_mlieBracket_preKLA P hq 0 2 x
  have h_lhs : ∑ c : Fin 3, P.structConst 0 2 c * mvfderiv I q x (P.ξ c x) = -1 := by
    simp [hC, bianchiVII_structConst_val, Fin.sum_univ_three, hq_pde]
  have hpq : mvfderiv I (fun y ↦ p y + h * q y) x (P.ξ 0 x) = 1 := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.1 + h * t.2.1) (tripleLinear 1 h 0)
        (p x, q x, 0) :=
      ((hasFDerivAt_triple_p (p x) (q x) 0).add
        ((hasFDerivAt_const h (p x, q x, 0)).mul
          (hasFDerivAt_triple_q (p x) (q x) 0))).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ u + h * v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      mdifferentiableAt_const hF (P.ξ 0 x)
    rw [hcomp, hp_pde 0 x, hq_pde 0 x]; simp only [Matrix.cons_val_zero]; ring
  have h_rhs :
      mvfderiv I (fun y ↦ mvfderiv I q y (P.ξ 2 y)) x (P.ξ 0 x) -
        mvfderiv I (fun y ↦ mvfderiv I q y (P.ξ 0 y)) x (P.ξ 2 x) = 1 := by
    simp_rw [fun y ↦ hq_pde 2 y, fun y ↦ hq_pde 0 y]
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero]
    rw [mvfderiv_const, zero_apply, sub_zero]
    exact hpq
  linarith [hcomm.symm.trans h_lhs, hcomm.trans h_rhs]

/-- Universal disproof of the printed Table 1 Bianchi `VII_h` `r`-PDE
`ξ_3(r) = -Δ^2 (h^2/4 + Δ^2)^{-1}` (`results.tex:52`) on any nonempty manifold `M`:
`[ξ_3, X_1] = 0` forces `ξ_3(r) = 1`, whereas `-Δ^2 (h^2/4 + Δ^2)^{-1} = -Δ^2 < 0`. -/
theorem bianchiVII_printed_r_pde_disproof [Nonempty M] [CompleteSpace E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r)
    (hr_printed : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, 0, -(bianchiVIIDelta h) ^ 2 *
        ((1 / 4 : ℝ) * h ^ 2 + (bianchiVIIDelta h) ^ 2)⁻¹] a) :
    ¬ ∀ a i x, mlieBracket I (P.ξ a)
      (table2Section P p q r hp hq hr (bianchiVIIMatrix h)
        (contDiff_bianchiVIIMatrix h) i) x = 0 := by
  intro hcomm
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let Δ := bianchiVIIDelta h
  let f₀ : ℝ → ℝ := fun t ↦ Real.exp (h * t / 2) *
    (Real.cos (Δ * t) - h / (2 * Δ) * Real.sin (Δ * t))
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (h * t / 2) / Δ * Real.sin (Δ * t)
  have hΔ : Δ ≠ 0 := bianchiVIIDelta_ne_zero hh
  have hΔ2 : Δ ^ 2 = 1 - h ^ 2 / 4 := bianchiVIIDelta_sq hh
  have hf₀_deriv : HasDerivAt f₀ (-f₁ (r x)) (r x) := by
    have he := (Real.hasDerivAt_exp (h * r x / 2)).comp (r x)
      ((hasDerivAt_id (r x)).const_mul h |>.div_const 2)
    have hc := (Real.hasDerivAt_cos (Δ * r x)).comp (r x)
      ((hasDerivAt_id (r x)).const_mul Δ)
    have hs := (Real.hasDerivAt_sin (Δ * r x)).comp (r x)
      ((hasDerivAt_id (r x)).const_mul Δ)
    refine (he.mul (hc.sub ((hs.const_mul (h / (2 * Δ)))))).congr_deriv ?_
    simp only [id_eq, mul_one, Function.comp_apply, Pi.sub_apply, f₁]
    field_simp [hΔ]
    ring_nf; rw [hΔ2]; ring
  have hf₁_deriv : HasDerivAt f₁ (f₀ (r x) + h * f₁ (r x)) (r x) := by
    have he := ((Real.hasDerivAt_exp (h * r x / 2)).comp (r x)
      ((hasDerivAt_id (r x)).const_mul h |>.div_const 2)).div_const Δ
    have hs := (Real.hasDerivAt_sin (Δ * r x)).comp (r x)
      ((hasDerivAt_id (r x)).const_mul Δ)
    refine (he.mul hs).congr_deriv ?_
    simp only [id_eq, mul_one, Function.comp_apply, f₀, f₁]
    field_simp [hΔ]
    ring
  have hf₀_cd : ContDiff ℝ ∞ f₀ :=
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const 2)).mul
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  have hf₁_cd : ContDiff ℝ ∞ f₁ :=
    ((Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const 2)).div_const Δ).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hX0 : (table2Section P p q r hp hq hr (bianchiVIIMatrix h)
      (contDiff_bianchiVIIMatrix h) 0 : (y : M) → TangentSpace I y) =
      ((fun y ↦ f₀ (r y)) • ⇑(P.ξ 0)) + ((fun y ↦ f₁ (r y)) • ⇑(P.ξ 1)) := by
    funext y; simp [table2Section_apply, Fin.sum_univ_three, f₀, f₁, Δ]
  have hmd0 : MDiffAt (T% ((fun y ↦ f₀ (r y)) • ⇑(P.ξ 0))) x :=
    ((hf₀_cd.comp_contMDiff hr).smul_section (P.ξ 0).contMDiff).mdifferentiableAt (by simp)
  have hmd1 : MDiffAt (T% ((fun y ↦ f₁ (r y)) • ⇑(P.ξ 1))) x :=
    ((hf₁_cd.comp_contMDiff hr).smul_section (P.ξ 1).contMDiff).mdifferentiableAt (by simp)
  have hr_md : MDiffAt r x := hr.mdifferentiableAt (by simp)
  have hf₀_r : mvfderiv I (fun y ↦ f₀ (r y)) x (P.ξ 2 x) =
      (-f₁ (r x)) * mvfderiv I r x (P.ξ 2 x) := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ f₀ t.1)
        (tripleLinear (-f₁ (r x)) 0 0) (r x, 0, 0) :=
      (hf₀_deriv.comp_hasFDerivAt (r x, 0, 0)
        (hasFDerivAt_triple_p (r x) 0 0)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ f₀ u)
      hr_md mdifferentiableAt_const mdifferentiableAt_const hF (P.ξ 2 x)
    rw [hcomp]; ring
  have hf₁_r : mvfderiv I (fun y ↦ f₁ (r y)) x (P.ξ 2 x) =
      (f₀ (r x) + h * f₁ (r x)) * mvfderiv I r x (P.ξ 2 x) := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ f₁ t.1)
        (tripleLinear (f₀ (r x) + h * f₁ (r x)) 0 0) (r x, 0, 0) :=
      (hf₁_deriv.comp_hasFDerivAt (r x, 0, 0)
        (hasFDerivAt_triple_p (r x) 0 0)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
    have hcomp := mvfderiv_triple_comp (F := fun u _ _ ↦ f₁ u)
      hr_md mdifferentiableAt_const mdifferentiableAt_const hF (P.ξ 2 x)
    rw [hcomp]; ring
  have hbr20 : mlieBracket I (P.ξ 2) (P.ξ 0) x = -P.ξ 1 x := by
    rw [mlieBracket_swap_apply, P.bracket_eq 0 2 x, hC]
    simp [bianchiVII_structConst_val, Fin.sum_univ_three]
  have hbr21 : mlieBracket I (P.ξ 2) (P.ξ 1) x = P.ξ 0 x - h • P.ξ 1 x := by
    rw [mlieBracket_swap_apply, P.bracket_eq 1 2 x, hC]
    simp [bianchiVII_structConst_val, Fin.sum_univ_three, sub_eq_add_neg]; abel
  have hcalc := hcomm 2 0 x
  rw [hX0, mlieBracket_add_right hmd0 hmd1,
    mlieBracket_smul_right (f := fun y ↦ f₀ (r y))
      ((hf₀_cd.comp_contMDiff hr).mdifferentiableAt (by simp))
      ((P.ξ 0).contMDiff.mdifferentiableAt (by simp)),
    mlieBracket_smul_right (f := fun y ↦ f₁ (r y))
      ((hf₁_cd.comp_contMDiff hr).mdifferentiableAt (by simp))
      ((P.ξ 1).contMDiff.mdifferentiableAt (by simp)),
    hf₀_r, hf₁_r, hbr20, hbr21] at hcalc
  have hcol :
      (f₁ (r x) * (1 - mvfderiv I r x (P.ξ 2 x))) • P.frameAt x 0 +
        ((f₀ (r x) + h * f₁ (r x)) * (mvfderiv I r x (P.ξ 2 x) - 1)) • P.frameAt x 1 = 0 := by
    rw [P.frameAt_apply x 0, P.frameAt_apply x 1]
    rw [← hcalc]
    simp only [smul_neg, smul_sub, smul_smul]
    module
  obtain ⟨hc0, hc1⟩ := eq_zero_of_two_sum_eq_zero (P.frameAt x) hcol
  have hr2 : mvfderiv I r x (P.ξ 2 x) < 0 := by
    rw [hr_printed 2 x]
    have hden : (1 / 4 : ℝ) * h ^ 2 + Δ ^ 2 = 1 := by linarith [bianchiVIIDelta_norm_sq hh]
    rw [show bianchiVIIDelta h = Δ from rfl, hden, inv_one, mul_one]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_pos_of_pos (bianchiVIIDelta_pos hh)]
  have hne1 : mvfderiv I r x (P.ξ 2 x) - 1 ≠ 0 := by linarith
  have hf₁0 : f₁ (r x) = 0 := by
    rcases mul_eq_zero.mp hc0 with h1 | h2
    · exact h1
    · exfalso; linarith
  have hf₀0 : f₀ (r x) = 0 := by
    rcases mul_eq_zero.mp hc1 with h1 | h2
    · rw [hf₁0, mul_zero, add_zero] at h1; exact h1
    · exact (hne1 h2).elim
  have hdet : (bianchiVIIMatrix h (p x) (q x) (r x)).det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [bianchiVIIMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [f₀, f₁, Δ] at hf₀0 hf₁0
    simp [hf₀0, hf₁0]
  exact (isUnit_bianchiVIIMatrix_det hh (p x) (q x) (r x)).ne_zero hdet

/-- Literal printed third invariant frame vector `X_3 = q ξ_1 - (p + q) ξ_2 + ξ_3` in Table 1
for Bianchi `VII_h` (`results.tex:52`, 0-indexed index `2`). -/
def bianchiVIIPrintedX3 (P : PreKLA I M) (p q : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ q x • P.ξ 0 x - (p x + q x) • P.ξ 1 x + P.ξ 2 x, by
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    exact ((hq.smul_section (P.ξ 0).contMDiff).sub_section
      ((hp.add hq).smul_section (P.ξ 1).contMDiff)).add_section (P.ξ 2).contMDiff⟩

theorem bianchiVIIPrintedX3_def (P : PreKLA I M) (p q : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) :
    (bianchiVIIPrintedX3 P p q hp hq : (x : M) → TangentSpace I x) =
      fun x ↦ q x • P.ξ 0 x - (p x + q x) • P.ξ 1 x + P.ξ 2 x := by rfl

@[simp, grind =] theorem bianchiVIIPrintedX3_apply (P : PreKLA I M) (p q : M → ℝ)
    (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q) (x : M) :
    bianchiVIIPrintedX3 P p q hp hq x = q x • P.ξ 0 x - (p x + q x) • P.ξ 1 x + P.ξ 2 x := by
  rfl

/-- Exact commutator `[ξ_2, X_3^printed] = (h - 1) ξ_2` under the repaired PDEs
`ξ_2(p) = 0, ξ_2(q) = 1`. -/
theorem bianchiVII_printed_X3_bracket [CompleteSpace E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hp_1 : ∀ x, mvfderiv I p x (P.ξ 1 x) = 0)
    (hq_1 : ∀ x, mvfderiv I q x (P.ξ 1 x) = 1) (x : M) :
    mlieBracket I (P.ξ 1) (bianchiVIIPrintedX3 P p q hp hq) x = (h - 1) • P.ξ 1 x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hmd0 : MDiffAt (T% (q • ⇑(P.ξ 0))) x :=
    (hq.smul_section (P.ξ 0).contMDiff).mdifferentiableAt (by simp)
  have hmd1_neg : MDiffAt (T% (-((p + q) • ⇑(P.ξ 1)))) x := by
    rw [show (-((p + q) • ⇑(P.ξ 1)) : (y : M) → TangentSpace I y) =
        (fun y ↦ -(p y + q y)) • ⇑(P.ξ 1) from funext fun y ↦ (neg_smul _ _).symm]
    exact ((contDiff_neg.comp_contMDiff (hp.add hq)).smul_section
      (P.ξ 1).contMDiff).mdifferentiableAt (by simp)
  have hmd01 : MDiffAt (T% (q • ⇑(P.ξ 0) - (p + q) • ⇑(P.ξ 1))) x :=
    ((hq.smul_section (P.ξ 0).contMDiff).sub_section
      ((hp.add hq).smul_section (P.ξ 1).contMDiff)).mdifferentiableAt (by simp)
  have hmd2 : MDiffAt (T% ⇑(P.ξ 2)) x := (P.ξ 2).contMDiff.mdifferentiableAt (by simp)
  have hpq_1 : mvfderiv I (p + q) x (P.ξ 1 x) = 1 := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.1 + t.2.1) (tripleLinear 1 1 0)
        (p x, q x, 0) :=
      ((hasFDerivAt_triple_p (p x) (q x) 0).add
        (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ u + v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      mdifferentiableAt_const hF (P.ξ 1 x)
    change mvfderiv I (fun y ↦ p y + q y) x (P.ξ 1 x) = 1
    rw [hcomp, hp_1 x, hq_1 x]; ring
  have hbr10 : mlieBracket I (P.ξ 1) (P.ξ 0) x = 0 := by
    rw [mlieBracket_swap_apply, P.bracket_eq 0 1 x, hC]
    simp [bianchiVII_structConst_val, Fin.sum_univ_three]
  have hbr11 : mlieBracket I (P.ξ 1) (P.ξ 1) x = 0 :=
    congrFun (mlieBracket_self (I := I) (V := ⇑(P.ξ 1))) x
  have hbr12 : mlieBracket I (P.ξ 1) (P.ξ 2) x = -P.ξ 0 x + h • P.ξ 1 x := by
    rw [P.bracket_eq 1 2 x, hC]
    simp [bianchiVII_structConst_val, Fin.sum_univ_three]
  have hsub : mlieBracket I (P.ξ 1) (q • ⇑(P.ξ 0) - (p + q) • ⇑(P.ξ 1)) x =
      mlieBracket I (P.ξ 1) (q • ⇑(P.ξ 0)) x -
        mlieBracket I (P.ξ 1) ((p + q) • ⇑(P.ξ 1)) x := by
    rw [sub_eq_add_neg, mlieBracket_add_right hmd0 hmd1_neg, mlieBracket_neg_right,
      ← sub_eq_add_neg]
  have hX3 : (bianchiVIIPrintedX3 P p q hp hq : (y : M) → TangentSpace I y) =
      (q • ⇑(P.ξ 0) - (p + q) • ⇑(P.ξ 1)) + ⇑(P.ξ 2) := rfl
  rw [hX3, mlieBracket_add_right hmd01 hmd2, hsub,
    mlieBracket_smul_right (hq.mdifferentiableAt (by simp))
      ((P.ξ 0).contMDiff.mdifferentiableAt (by simp)),
    mlieBracket_smul_right ((hp.add hq).mdifferentiableAt (by simp))
      ((P.ξ 1).contMDiff.mdifferentiableAt (by simp)),
    hq_1 x, hpq_1, hbr10, hbr11, hbr12, smul_zero, add_zero, smul_zero, add_zero, one_smul,
    one_smul]
  module

/-- Universal disproof of the printed Table 1 vector field `X_3 = q ξ_1 - (p + q) ξ_2 + ξ_3`
(`results.tex:52`) for every `h ≠ 1` (`h^2 < 4`). -/
theorem bianchiVII_printed_X3_disproof [CompleteSpace E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hh1 : h ≠ 1)
    (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hp_1 : ∀ x, mvfderiv I p x (P.ξ 1 x) = 0)
    (hq_1 : ∀ x, mvfderiv I q x (P.ξ 1 x) = 1) (x : M) :
    mlieBracket I (P.ξ 1) (bianchiVIIPrintedX3 P p q hp hq) x ≠ 0 := by
  rw [bianchiVII_printed_X3_bracket P hh hC p q hp hq hp_1 hq_1 x]
  have hxi1 : P.ξ 1 x ≠ 0 := by rw [← P.frameAt_apply x 1]; exact (P.frameAt x).ne_zero 1
  exact smul_ne_zero (sub_ne_zero.mpr hh1) hxi1

/-- Under the literal printed PDE `ξ_2(q) = -1` (`ξ_2(p) = 0`), the printed `X_3` fails for ALL
`h` with `h^2 < 4` (including `h = 1`): `[ξ_2, X_3^printed] = -2 ξ_1 + (h + 1) ξ_2 ≠ 0`. -/
theorem bianchiVII_printed_X3_with_printed_pdes_disproof [CompleteSpace E] (P : PreKLA I M)
    {h : ℝ} (hh : h ^ 2 < 4) (hC : P.structConst = (BianchiTable2Type.VII h hh).structConst)
    (p q : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hp_1 : ∀ x, mvfderiv I p x (P.ξ 1 x) = 0)
    (hq_1 : ∀ x, mvfderiv I q x (P.ξ 1 x) = -1) (x : M) :
    mlieBracket I (P.ξ 1) (bianchiVIIPrintedX3 P p q hp hq) x ≠ 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (m := ∞ + 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hmd0 : MDiffAt (T% (q • ⇑(P.ξ 0))) x :=
    (hq.smul_section (P.ξ 0).contMDiff).mdifferentiableAt (by simp)
  have hmd1_neg : MDiffAt (T% (-((p + q) • ⇑(P.ξ 1)))) x := by
    rw [show (-((p + q) • ⇑(P.ξ 1)) : (y : M) → TangentSpace I y) =
        (fun y ↦ -(p y + q y)) • ⇑(P.ξ 1) from funext fun y ↦ (neg_smul _ _).symm]
    exact ((contDiff_neg.comp_contMDiff (hp.add hq)).smul_section
      (P.ξ 1).contMDiff).mdifferentiableAt (by simp)
  have hmd01 : MDiffAt (T% (q • ⇑(P.ξ 0) - (p + q) • ⇑(P.ξ 1))) x :=
    ((hq.smul_section (P.ξ 0).contMDiff).sub_section
      ((hp.add hq).smul_section (P.ξ 1).contMDiff)).mdifferentiableAt (by simp)
  have hmd2 : MDiffAt (T% ⇑(P.ξ 2)) x := (P.ξ 2).contMDiff.mdifferentiableAt (by simp)
  have hpq_1 : mvfderiv I (p + q) x (P.ξ 1 x) = -1 := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ t.1 + t.2.1) (tripleLinear 1 1 0)
        (p x, q x, 0) :=
      ((hasFDerivAt_triple_p (p x) (q x) 0).add
        (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ u + v)
      (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      mdifferentiableAt_const hF (P.ξ 1 x)
    change mvfderiv I (fun y ↦ p y + q y) x (P.ξ 1 x) = -1
    rw [hcomp, hp_1 x, hq_1 x]; ring
  have hbr10 : mlieBracket I (P.ξ 1) (P.ξ 0) x = 0 := by
    rw [mlieBracket_swap_apply, P.bracket_eq 0 1 x, hC]
    simp [bianchiVII_structConst_val, Fin.sum_univ_three]
  have hbr11 : mlieBracket I (P.ξ 1) (P.ξ 1) x = 0 :=
    congrFun (mlieBracket_self (I := I) (V := ⇑(P.ξ 1))) x
  have hbr12 : mlieBracket I (P.ξ 1) (P.ξ 2) x = -P.ξ 0 x + h • P.ξ 1 x := by
    rw [P.bracket_eq 1 2 x, hC]
    simp [bianchiVII_structConst_val, Fin.sum_univ_three]
  have hsub : mlieBracket I (P.ξ 1) (q • ⇑(P.ξ 0) - (p + q) • ⇑(P.ξ 1)) x =
      mlieBracket I (P.ξ 1) (q • ⇑(P.ξ 0)) x -
        mlieBracket I (P.ξ 1) ((p + q) • ⇑(P.ξ 1)) x := by
    rw [sub_eq_add_neg, mlieBracket_add_right hmd0 hmd1_neg, mlieBracket_neg_right,
      ← sub_eq_add_neg]
  intro hzero
  have hX3 : (bianchiVIIPrintedX3 P p q hp hq : (y : M) → TangentSpace I y) =
      (q • ⇑(P.ξ 0) - (p + q) • ⇑(P.ξ 1)) + ⇑(P.ξ 2) := rfl
  rw [hX3, mlieBracket_add_right hmd01 hmd2, hsub,
    mlieBracket_smul_right (hq.mdifferentiableAt (by simp))
      ((P.ξ 0).contMDiff.mdifferentiableAt (by simp)),
    mlieBracket_smul_right ((hp.add hq).mdifferentiableAt (by simp))
      ((P.ξ 1).contMDiff.mdifferentiableAt (by simp)),
    hq_1 x, hpq_1, hbr10, hbr11, hbr12, smul_zero, add_zero, smul_zero, add_zero] at hzero
  have hcol : (-2 : ℝ) • P.frameAt x 0 + (h + 1) • P.frameAt x 1 = 0 := by
    rw [P.frameAt_apply x 0, P.frameAt_apply x 1, ← hzero]
    module
  obtain ⟨hc0, _⟩ := eq_zero_of_two_sum_eq_zero (P.frameAt x) hcol
  norm_num at hc0

/-- Coordinate functions of the canonical smooth Bianchi `VII_h` pre-KLA on `Fin 3 → ℝ`:
`ξ₀ = ∂₁, ξ₁ = ∂₂, ξ₂ = ∂₀ - x₂ ∂₁ + (x₁ + h x₂) ∂₂`. -/
def bianchiVII3DXiFun (h : ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![bianchiVBasis 1, bianchiVBasis 2, ![1, -x 2, x 1 + h * x 2]] a

theorem bianchiVII3DXiFun_def (h : ℝ) :
    bianchiVII3DXiFun h =
      fun a x ↦ ![bianchiVBasis 1, bianchiVBasis 2, ![1, -x 2, x 1 + h * x 2]] a := by rfl

@[simp, grind =] theorem bianchiVII3DXiFun_apply (h : ℝ) (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiVII3DXiFun h a x =
      ![bianchiVBasis 1, bianchiVBasis 2, ![1, -x 2, x 1 + h * x 2]] a := by rfl

private lemma bianchiVII3DXiFun_hasFDerivAt (h : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    HasFDerivAt (bianchiVII3DXiFun h a)
      (![0, 0, ContinuousLinearMap.pi
        ![0, -(coordProj3 2), coordProj3 1 + h • coordProj3 2]] a) x := by
  fin_cases a
  · exact hasFDerivAt_const _ x
  · exact hasFDerivAt_const _ x
  · refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact hasFDerivAt_const _ x
    · exact (coordProj3 2).hasFDerivAt.neg
    · exact (coordProj3 1).hasFDerivAt.add ((coordProj3 2).hasFDerivAt.const_smul h)

/-- Smooth sections of the canonical Bianchi `VII_h` pre-KLA on `Fin 3 → ℝ`. -/
def bianchiVII3DXi (h : ℝ) (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
  ⟨fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (bianchiVII3DXiFun h a x), by
    refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun x : Fin 3 → ℝ ↦ bianchiVII3DXiFun h a x)).2 ?_
    fin_cases a
    · exact contDiff_const
    · exact contDiff_const
    · refine contDiff_pi.mpr fun k ↦ ?_
      fin_cases k
      · exact contDiff_const
      · exact (coordProj3 2).contDiff.neg
      · exact (coordProj3 1).contDiff.add (contDiff_const.mul (coordProj3 2).contDiff)⟩

@[simp, grind =] theorem bianchiVII3DXi_apply (h : ℝ) (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiVII3DXi h a x =
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (bianchiVII3DXiFun h a x) := by rfl

private def bianchiVII3DFrameEquiv (h : ℝ) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v 2, v 0 - v 2 * x 2, v 1 + v 2 * (x 1 + h * x 2)]
  invFun w := ![w 1 + w 0 * x 2, w 2 - w 0 * (x 1 + h * x 2), w 0]
  left_inv v := by ext k; fin_cases k <;> simp
  right_inv w := by ext k; fin_cases k <;> simp
  map_add' u v := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by ext k; fin_cases k <;> simp <;> ring

/-- Concrete smooth **Bianchi `VII_h` pre-KLA** on `Fin 3 → ℝ` for any `h^2 < 4`. -/
def bianchiVII3DPreKLA (h : ℝ) (hh : h ^ 2 < 4) : PreKLA 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) where
  ξ := bianchiVII3DXi h
  frameAt x :=
    ((Pi.basisFun ℝ (Fin 3)).map (bianchiVII3DFrameEquiv h x)).map
      (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply, Basis.map_apply, Pi.basisFun_apply]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm ?_
    fin_cases i <;> ext k <;> fin_cases k <;>
      simp [bianchiVII3DFrameEquiv, bianchiVII3DXiFun, bianchiVBasis_val]
  structConst := (BianchiTable2Type.VII h hh).structConst
  bracket_eq a b x := by
    have hbr := fin3_mlieBracket_eq x (bianchiVII3DXiFun h a) (bianchiVII3DXiFun h b)
      (bianchiVII3DXiFun_hasFDerivAt h x a) (bianchiVII3DXiFun_hasFDerivAt h x b)
    have hsum :
        (∑ c : Fin 3, (BianchiTable2Type.VII h hh).structConst a b c •
            bianchiVII3DXi h c x) =
          (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm
            (∑ c : Fin 3, (BianchiTable2Type.VII h hh).structConst a b c •
              bianchiVII3DXiFun h c x) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [map_smul]; rfl
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiVII3DXiFun h a y))
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiVII3DXiFun h b y)) x = _
    rw [hbr, hsum]
    refine congrArg (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x).symm (funext fun m ↦ ?_)
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp [bianchiVII_structConst_val, Fin.sum_univ_three, bianchiVII3DXiFun,
        bianchiVBasis_val]

@[simp, grind =] theorem bianchiVII3DPreKLA_xi (h : ℝ) (hh : h ^ 2 < 4) (a : Fin 3) :
    (bianchiVII3DPreKLA h hh).ξ a = bianchiVII3DXi h a := by rfl

@[simp, grind =] theorem bianchiVII3DPreKLA_structConst (h : ℝ) (hh : h ^ 2 < 4) :
    (bianchiVII3DPreKLA h hh).structConst = (BianchiTable2Type.VII h hh).structConst := by rfl

/-- Coordinate function `p(x) = x₁` for `bianchiVII3DPreKLA`. -/
def bianchiVII3DP (x : Fin 3 → ℝ) : ℝ := x 1

/-- Coordinate function `q(x) = x₂` for `bianchiVII3DPreKLA`. -/
def bianchiVII3DQ (x : Fin 3 → ℝ) : ℝ := x 2

/-- Coordinate function `r(x) = x₀` for `bianchiVII3DPreKLA`. -/
def bianchiVII3DR (x : Fin 3 → ℝ) : ℝ := x 0

@[simp, grind =] theorem bianchiVII3DP_apply (x : Fin 3 → ℝ) : bianchiVII3DP x = x 1 := by rfl
@[simp, grind =] theorem bianchiVII3DQ_apply (x : Fin 3 → ℝ) : bianchiVII3DQ x = x 2 := by rfl
@[simp, grind =] theorem bianchiVII3DR_apply (x : Fin 3 → ℝ) : bianchiVII3DR x = x 0 := by rfl

theorem contMDiff_bianchiVII3DP : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiVII3DP :=
  (coordProj3 1).contDiff.contMDiff

theorem contMDiff_bianchiVII3DQ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiVII3DQ :=
  (coordProj3 2).contDiff.contMDiff

theorem contMDiff_bianchiVII3DR : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiVII3DR :=
  (coordProj3 0).contDiff.contMDiff

theorem bianchiVII3D_p_pde {h : ℝ} (hh : h ^ 2 < 4) (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiVII3DP x ((bianchiVII3DPreKLA h hh).ξ a x) =
      ![1, 0, -bianchiVII3DQ x] a := by
  rw [bianchiVII3DPreKLA_xi, bianchiVII3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y 1) x _ = _
  rw [mvfderiv_coordProj3 1 x (bianchiVII3DXiFun h a x)]
  fin_cases a <;> simp [bianchiVII3DXiFun, bianchiVBasis_val]

theorem bianchiVII3D_q_pde {h : ℝ} (hh : h ^ 2 < 4) (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiVII3DQ x ((bianchiVII3DPreKLA h hh).ξ a x) =
      ![0, 1, bianchiVII3DP x + h * bianchiVII3DQ x] a := by
  rw [bianchiVII3DPreKLA_xi, bianchiVII3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y 2) x _ = _
  rw [mvfderiv_coordProj3 2 x (bianchiVII3DXiFun h a x)]
  fin_cases a <;> simp [bianchiVII3DXiFun, bianchiVBasis_val]

theorem bianchiVII3D_r_pde {h : ℝ} (hh : h ^ 2 < 4) (a : Fin 3) (x : Fin 3 → ℝ) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiVII3DR x ((bianchiVII3DPreKLA h hh).ξ a x) =
      ![0, 0, 1] a := by
  rw [bianchiVII3DPreKLA_xi, bianchiVII3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : Fin 3 → ℝ ↦ y 0) x _ = _
  rw [mvfderiv_coordProj3 0 x (bianchiVII3DXiFun h a x)]
  fin_cases a <;> simp [bianchiVII3DXiFun, bianchiVBasis_val]

/-- Non-vacuity witness: the repaired Table 1 Bianchi `VII_h` invariant frame on `Fin 3 → ℝ`
for every `h^2 < 4`, normalized at `0`. -/
def bianchiVII3DInvariantFrame (h : ℝ) (hh : h ^ 2 < 4) :
    InvariantFrame (bianchiVII3DPreKLA h hh) :=
  table2BianchiVIIInvariantFrame (bianchiVII3DPreKLA h hh) hh rfl
    bianchiVII3DP bianchiVII3DQ bianchiVII3DR
    contMDiff_bianchiVII3DP contMDiff_bianchiVII3DQ contMDiff_bianchiVII3DR
    (bianchiVII3D_p_pde hh) (bianchiVII3D_q_pde hh) (bianchiVII3D_r_pde hh)

theorem bianchiVII3DInvariantFrame_normalized (h : ℝ) (hh : h ^ 2 < 4) (i : Fin 3) :
    (bianchiVII3DInvariantFrame h hh).X i 0 = (bianchiVII3DPreKLA h hh).ξ i 0 :=
  table2BianchiVIIInvariantFrame_normalized (bianchiVII3DPreKLA h hh) hh rfl
    bianchiVII3DP bianchiVII3DQ bianchiVII3DR
    contMDiff_bianchiVII3DP contMDiff_bianchiVII3DQ contMDiff_bianchiVII3DR
    (bianchiVII3D_p_pde hh) (bianchiVII3D_q_pde hh) (bianchiVII3D_r_pde hh)
    (by rfl) (by rfl) (by rfl) i

theorem bianchiVII3DInvariantFrame_structConst (h : ℝ) (hh : h ^ 2 < 4) (i j : Fin 3)
    (x : Fin 3 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      ((bianchiVII3DInvariantFrame h hh).X i) ((bianchiVII3DInvariantFrame h hh).X j) x =
      ∑ k : Fin 3, (-(BianchiTable2Type.VII h hh).structConst i j k) •
        (bianchiVII3DInvariantFrame h hh).X k x :=
  table2BianchiVIIInvariantFrame_structConst (bianchiVII3DPreKLA h hh) hh rfl
    bianchiVII3DP bianchiVII3DQ bianchiVII3DR
    contMDiff_bianchiVII3DP contMDiff_bianchiVII3DQ contMDiff_bianchiVII3DR
    (bianchiVII3D_p_pde hh) (bianchiVII3D_q_pde hh) (bianchiVII3D_r_pde hh)
    (x₀ := 0) (by rfl) (by rfl) (by rfl) i j x

theorem bianchiVII3D_printed_p_pde_false {h : ℝ} (hh : h ^ 2 < 4) :
    ¬ ∀ a (x : Fin 3 → ℝ),
      mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiVII3DP x ((bianchiVII3DPreKLA h hh).ξ a x) =
        ![1, 0, bianchiVII3DQ x] a := by
  intro hp
  have h1 := hp 2 ![0, 0, 1]
  rw [bianchiVII3D_p_pde hh] at h1
  simp only [Matrix.cons_val_two, bianchiVII3DQ_apply] at h1
  norm_num at h1

theorem bianchiVII3D_printed_q_pde_false {h : ℝ} (hh : h ^ 2 < 4) :
    ¬ ∀ a (x : Fin 3 → ℝ),
      mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiVII3DQ x ((bianchiVII3DPreKLA h hh).ξ a x) =
        ![0, -1, bianchiVII3DP x + h * bianchiVII3DQ x] a := by
  intro hq
  have h1 := hq 1 0
  rw [bianchiVII3D_q_pde hh] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  norm_num at h1

theorem bianchiVII3D_printed_r_pde_false {h : ℝ} (hh : h ^ 2 < 4) :
    ¬ ∀ a (x : Fin 3 → ℝ),
      mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiVII3DR x ((bianchiVII3DPreKLA h hh).ξ a x) =
        ![0, 0, -(bianchiVIIDelta h) ^ 2 *
          ((1 / 4 : ℝ) * h ^ 2 + (bianchiVIIDelta h) ^ 2)⁻¹] a := by
  intro hr
  have h1 := hr 2 0
  rw [bianchiVII3D_r_pde hh] at h1
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
  have hden : (1 / 4 : ℝ) * h ^ 2 + (bianchiVIIDelta h) ^ 2 = 1 := by
    linarith [bianchiVIIDelta_norm_sq hh]
  rw [hden, inv_one, mul_one] at h1
  nlinarith [sq_pos_of_pos (bianchiVIIDelta_pos hh)]

theorem bianchiVII3D_printed_X3_disproof {h : ℝ} (hh : h ^ 2 < 4) (hh1 : h ≠ 1) (x : Fin 3 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ) ((bianchiVII3DPreKLA h hh).ξ 1)
      (bianchiVIIPrintedX3 (bianchiVII3DPreKLA h hh) bianchiVII3DP bianchiVII3DQ
        contMDiff_bianchiVII3DP contMDiff_bianchiVII3DQ) x ≠ 0 :=
  bianchiVII_printed_X3_disproof (bianchiVII3DPreKLA h hh) hh hh1 rfl
    bianchiVII3DP bianchiVII3DQ contMDiff_bianchiVII3DP contMDiff_bianchiVII3DQ
    (fun y ↦ bianchiVII3D_p_pde hh 1 y) (fun y ↦ bianchiVII3D_q_pde hh 1 y) x

/-- Concrete `h = 0` specialization disproving the printed `X_3 = q ξ_1 - (p + q) ξ_2 + ξ_3` on
`Fin 3 → ℝ`. -/
theorem bianchiVII0_printed_X3_disproof :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      ((bianchiVII3DPreKLA 0 (by norm_num : (0 : ℝ) ^ 2 < 4)).ξ 1)
      (bianchiVIIPrintedX3 (bianchiVII3DPreKLA 0 (by norm_num : (0 : ℝ) ^ 2 < 4))
        bianchiVII3DP bianchiVII3DQ contMDiff_bianchiVII3DP contMDiff_bianchiVII3DQ) 0 ≠ 0 :=
  bianchiVII3D_printed_X3_disproof (by norm_num) zero_ne_one 0

end BianchiVIINotes

/-! ### 4. Bianchi IX: Universal Disproof of `ξ_3(r) = -cos(p)/cos(q)` and `uIX` Realization -/

section BianchiIXNotes

private lemma bianchiIX_structConst_val (a b c : Fin 3) :
    BianchiTable2Type.IX.structConst a b c =
      ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
        ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
        ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]] a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Universal Frobenius integrability disproof of the printed Table 1 Bianchi IX PDE
`ξ_3(r) = -cos(p) / cos(q)` (`results.tex:54`) on any nonempty manifold `M`
with `∀ x, cos(q x) ≠ 0`: testing `[ξ_1, ξ_2](r)` and `[ξ_1, ξ_3](r)` forces `cos(p x) = 0` and
`sin(p x) = 0`. -/
theorem bianchiIX_printed_r_pde_inconsistent [Nonempty M] [CompleteSpace E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_0 : ∀ x, mvfderiv I p x (P.ξ 0 x) = 1)
    (hq_0 : ∀ x, mvfderiv I q x (P.ξ 0 x) = 0)
    (hr_printed : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), -Real.cos (p x) / Real.cos (q x)] a) : False := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hp_md : MDiffAt p x := hp.mdifferentiableAt (by simp)
  have hq_md : MDiffAt q x := hq.mdifferentiableAt (by simp)
  have h0_md : MDiffAt (fun _ : M ↦ (0 : ℝ)) x := mdifferentiableAt_const
  have hs_p : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.1)
      (tripleLinear (Real.cos (p x)) 0 0) (p x, q x, 0) :=
    ((Real.hasDerivAt_sin (p x)).comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_p (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
  have hc_p : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.cos t.1)
      (tripleLinear (-Real.sin (p x)) 0 0) (p x, q x, 0) :=
    ((Real.hasDerivAt_cos (p x)).comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_p (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
  have hinv_q : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ (Real.cos t.2.1)⁻¹)
      (tripleLinear 0 (Real.sin (q x) / Real.cos (q x) ^ 2) 0) (p x, q x, 0) :=
    (((Real.hasDerivAt_cos (q x)).inv (hq_cos x)).comp_hasFDerivAt (p x, q x, 0)
      (hasFDerivAt_triple_q (p x) (q x) 0)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp)
  have h_d_sin_div : mvfderiv I (fun y ↦ Real.sin (p y) / Real.cos (q y)) x (P.ξ 0 x) =
      Real.cos (p x) / Real.cos (q x) := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ Real.sin t.1 * (Real.cos t.2.1)⁻¹)
        (tripleLinear (Real.cos (p x) / Real.cos (q x))
          (Real.sin (p x) * Real.sin (q x) / Real.cos (q x) ^ 2) 0) (p x, q x, 0) :=
      (hs_p.mul hinv_q).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp; ring)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ Real.sin u * (Real.cos v)⁻¹)
      hp_md hq_md h0_md hF (P.ξ 0 x)
    simp_rw [div_eq_mul_inv] at hcomp ⊢
    rw [hcomp, hp_0 x, hq_0 x]; ring
  have h_d_ncos_div : mvfderiv I (fun y ↦ -Real.cos (p y) / Real.cos (q y)) x (P.ξ 0 x) =
      Real.sin (p x) / Real.cos (q x) := by
    have hF : HasFDerivAt (fun t : ℝ × ℝ × ℝ ↦ (-Real.cos t.1) * (Real.cos t.2.1)⁻¹)
        (tripleLinear (Real.sin (p x) / Real.cos (q x))
          (-Real.cos (p x) * Real.sin (q x) / Real.cos (q x) ^ 2) 0) (p x, q x, 0) :=
      (hc_p.neg.mul hinv_q).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _, _⟩ ↦ by simp; ring)
    have hcomp := mvfderiv_triple_comp (F := fun u v _ ↦ (-Real.cos u) * (Real.cos v)⁻¹)
      hp_md hq_md h0_md hF (P.ξ 0 x)
    simp_rw [show ∀ y, -Real.cos (p y) / Real.cos (q y) =
      (-Real.cos (p y)) * (Real.cos (q y))⁻¹ from fun y ↦ by ring]
    rw [hcomp, hp_0 x, hq_0 x]; ring
  have h01 := mvfderiv_mlieBracket_preKLA P hr 0 1 x
  have h01_lhs : ∑ c : Fin 3, P.structConst 0 1 c * mvfderiv I r x (P.ξ c x) =
      -Real.cos (p x) / Real.cos (q x) := by
    simp [hC, bianchiIX_structConst_val, Fin.sum_univ_three, hr_printed]
  have h01_rhs :
      mvfderiv I (fun y ↦ mvfderiv I r y (P.ξ 1 y)) x (P.ξ 0 x) -
        mvfderiv I (fun y ↦ mvfderiv I r y (P.ξ 0 y)) x (P.ξ 1 x) =
      Real.cos (p x) / Real.cos (q x) := by
    simp_rw [fun y ↦ hr_printed 1 y, fun y ↦ hr_printed 0 y]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mvfderiv_const, zero_apply, sub_zero]
    exact h_d_sin_div
  have h02 := mvfderiv_mlieBracket_preKLA P hr 0 2 x
  have h02_lhs : ∑ c : Fin 3, P.structConst 0 2 c * mvfderiv I r x (P.ξ c x) =
      -Real.sin (p x) / Real.cos (q x) := by
    simp [hC, bianchiIX_structConst_val, Fin.sum_univ_three, hr_printed]
    ring
  have h02_rhs :
      mvfderiv I (fun y ↦ mvfderiv I r y (P.ξ 2 y)) x (P.ξ 0 x) -
        mvfderiv I (fun y ↦ mvfderiv I r y (P.ξ 0 y)) x (P.ξ 2 x) =
      Real.sin (p x) / Real.cos (q x) := by
    simp_rw [fun y ↦ hr_printed 2 y, fun y ↦ hr_printed 0 y]
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
    rw [mvfderiv_const, zero_apply, sub_zero]
    exact h_d_ncos_div
  have hcos_p0 : Real.cos (p x) = 0 := by
    have heq := (h01_lhs.symm.trans h01).trans h01_rhs
    have h2 : (-Real.cos (p x) - Real.cos (p x)) / Real.cos (q x) = 0 := by
      have : -Real.cos (p x) / Real.cos (q x) - Real.cos (p x) / Real.cos (q x) = 0 :=
        sub_eq_zero.mpr heq
      linarith [show (-Real.cos (p x) - Real.cos (p x)) / Real.cos (q x) =
        -Real.cos (p x) / Real.cos (q x) - Real.cos (p x) / Real.cos (q x) by ring]
    have hnum := (div_eq_zero_iff.mp h2).resolve_right (hq_cos x)
    linarith
  have hsin_p0 : Real.sin (p x) = 0 := by
    have heq := (h02_lhs.symm.trans h02).trans h02_rhs
    have h2 : (-Real.sin (p x) - Real.sin (p x)) / Real.cos (q x) = 0 := by
      have : -Real.sin (p x) / Real.cos (q x) - Real.sin (p x) / Real.cos (q x) = 0 :=
        sub_eq_zero.mpr heq
      linarith [show (-Real.sin (p x) - Real.sin (p x)) / Real.cos (q x) =
        -Real.sin (p x) / Real.cos (q x) - Real.sin (p x) / Real.cos (q x) by ring]
    have hnum := (div_eq_zero_iff.mp h2).resolve_right (hq_cos x)
    linarith
  have h1 : Real.sin (p x) ^ 2 + Real.cos (p x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (p x)
  rw [hsin_p0, hcos_p0] at h1
  norm_num at h1

/-- Full Table 1 literal Bianchi IX PDE system disproof (`results.tex:54`) on any nonempty
manifold `M` with `∀ x, cos(q x) ≠ 0`. -/
theorem bianchiIX_printed_table2_disproof [Nonempty M] [CompleteSpace E] (P : PreKLA I M)
    (hC : P.structConst = BianchiTable2Type.IX.structConst)
    (p q r : M → ℝ) (hp : ContMDiff I 𝓘(ℝ, ℝ) ∞ p) (hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ q)
    (hr : ContMDiff I 𝓘(ℝ, ℝ) ∞ r) (hq_cos : ∀ x, Real.cos (q x) ≠ 0)
    (hp_pde : ∀ a x, mvfderiv I p x (P.ξ a x) =
      ![1, Real.tan (q x) * Real.sin (p x), Real.tan (q x) * Real.cos (p x)] a)
    (hq_pde : ∀ a x, mvfderiv I q x (P.ξ a x) = ![0, Real.cos (p x), -Real.sin (p x)] a)
    (hr_printed : ∀ a x, mvfderiv I r x (P.ξ a x) =
      ![0, Real.sin (p x) / Real.cos (q x), -Real.cos (p x) / Real.cos (q x)] a) : False :=
  bianchiIX_printed_r_pde_inconsistent P hC p q r hp hq hr hq_cos
    (fun x ↦ hp_pde 0 x) (fun x ↦ hq_pde 0 x) hr_printed

/-- Open domain `U_IX = {x ∈ ℝ³ | -π/2 < x₁ < π/2}` on which `cos(x₁) > 0` for the concrete
3D Bianchi IX realization. -/
def uIX : Opens (Fin 3 → ℝ) :=
  ⟨{x : Fin 3 → ℝ | -(Real.pi / 2) < x 1 ∧ x 1 < Real.pi / 2},
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)⟩

@[simp, grind =] theorem mem_uIX_iff (x : Fin 3 → ℝ) :
    x ∈ uIX ↔ -(Real.pi / 2) < x 1 ∧ x 1 < Real.pi / 2 := by rfl

/-- Origin `(0, 0, 0) ∈ U_IX`. -/
def uIXZero : uIX := ⟨0, by simp [Real.pi_pos]⟩

@[simp, grind =] theorem uIXZero_coe : (uIXZero : Fin 3 → ℝ) = 0 := by rfl

theorem uIX_nonempty : Nonempty uIX := ⟨uIXZero⟩

theorem uIX_preconnected : PreconnectedSpace uIX := by
  have hconv : Convex ℝ (uIX : Set (Fin 3 → ℝ)) := by
    intro x hx y hy a b ha hb hab
    rw [SetLike.mem_coe, mem_uIX_iff] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2, ha_pos, hb, hab]
  exact isPreconnected_iff_preconnectedSpace.mp hconv.isPreconnected

theorem uIX_cos_ne_zero (x : uIX) : Real.cos (x.1 1) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo x.2).ne'

/-- Ambient coordinate functions of the canonical Bianchi IX pre-KLA on `U_IX`
(`p = x₀, q = x₁, r = x₂`). -/
def bianchiIXXiFun (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![1, 0, 0],
    ![Real.tan (x 1) * Real.sin (x 0), Real.cos (x 0), Real.sin (x 0) / Real.cos (x 1)],
    ![Real.tan (x 1) * Real.cos (x 0), -Real.sin (x 0), Real.cos (x 0) / Real.cos (x 1)]] a

theorem bianchiIXXiFun_def :
    bianchiIXXiFun = fun a x ↦
      ![![1, 0, 0],
        ![Real.tan (x 1) * Real.sin (x 0), Real.cos (x 0), Real.sin (x 0) / Real.cos (x 1)],
        ![Real.tan (x 1) * Real.cos (x 0), -Real.sin (x 0),
          Real.cos (x 0) / Real.cos (x 1)]] a := by rfl

@[simp, grind =] theorem bianchiIXXiFun_apply (a : Fin 3) (x : Fin 3 → ℝ) :
    bianchiIXXiFun a x =
      ![![1, 0, 0],
        ![Real.tan (x 1) * Real.sin (x 0), Real.cos (x 0), Real.sin (x 0) / Real.cos (x 1)],
        ![Real.tan (x 1) * Real.cos (x 0), -Real.sin (x 0),
          Real.cos (x 0) / Real.cos (x 1)]] a := by rfl

private lemma bianchiIXXiFun_contDiffAt {x : Fin 3 → ℝ} (hc : Real.cos (x 1) ≠ 0) (a : Fin 3) :
    ContDiffAt ℝ ∞ (bianchiIXXiFun a) x := by
  have hsin0 : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ Real.sin (y 0)) x :=
    Real.contDiff_sin.contDiffAt.comp x (coordProj3 0).contDiff.contDiffAt
  have hcos0 : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ Real.cos (y 0)) x :=
    Real.contDiff_cos.contDiffAt.comp x (coordProj3 0).contDiff.contDiffAt
  have hsin1 : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ Real.sin (y 1)) x :=
    Real.contDiff_sin.contDiffAt.comp x (coordProj3 1).contDiff.contDiffAt
  have hcos1 : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ Real.cos (y 1)) x :=
    Real.contDiff_cos.contDiffAt.comp x (coordProj3 1).contDiff.contDiffAt
  have htan1 : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ ↦ Real.tan (y 1)) x := by
    rw [show (fun y : Fin 3 → ℝ ↦ Real.tan (y 1)) =
      fun y ↦ Real.sin (y 1) / Real.cos (y 1) from funext fun y ↦ Real.tan_eq_sin_div_cos (y 1)]
    exact hsin1.div hcos1 hc
  refine contDiffAt_pi.mpr fun k ↦ ?_
  fin_cases a <;> fin_cases k <;> dsimp [bianchiIXXiFun]
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact htan1.mul hsin0
  · exact hcos0
  · exact hsin0.div hcos1 hc
  · exact htan1.mul hcos0
  · exact hsin0.neg
  · exact hcos0.div hcos1 hc

private noncomputable def bianchiIXXiDeriv (x : Fin 3 → ℝ) :
    Fin 3 → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ![0,
    ContinuousLinearMap.pi
      ![(Real.tan (x 1) * Real.cos (x 0)) • coordProj3 0 +
          (Real.sin (x 0) / Real.cos (x 1) ^ 2) • coordProj3 1,
        (-Real.sin (x 0)) • coordProj3 0,
        (Real.cos (x 0) / Real.cos (x 1)) • coordProj3 0 +
          (Real.sin (x 0) * Real.sin (x 1) / Real.cos (x 1) ^ 2) • coordProj3 1],
    ContinuousLinearMap.pi
      ![(-Real.tan (x 1) * Real.sin (x 0)) • coordProj3 0 +
          (Real.cos (x 0) / Real.cos (x 1) ^ 2) • coordProj3 1,
        (-Real.cos (x 0)) • coordProj3 0,
        (-Real.sin (x 0) / Real.cos (x 1)) • coordProj3 0 +
          (Real.cos (x 0) * Real.sin (x 1) / Real.cos (x 1) ^ 2) • coordProj3 1]]

private lemma bianchiIXXiFun_hasFDerivAt {x : Fin 3 → ℝ} (hc : Real.cos (x 1) ≠ 0) (a : Fin 3) :
    HasFDerivAt (bianchiIXXiFun a) (bianchiIXXiDeriv x a) x := by
  have hsin0 := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x (coordProj3 0).hasFDerivAt
  have hcos0 := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (coordProj3 0).hasFDerivAt
  have htan1 := (Real.hasDerivAt_tan hc).comp_hasFDerivAt x (coordProj3 1).hasFDerivAt
  have hinv1 := ((Real.hasDerivAt_cos (x 1)).inv hc).comp_hasFDerivAt x
    (coordProj3 1).hasFDerivAt
  fin_cases a
  · exact hasFDerivAt_const _ x
  · dsimp [bianchiIXXiFun, bianchiIXXiDeriv]
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k <;> dsimp
    · refine (htan1.mul hsin0).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    · refine hcos0.congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    · simp_rw [div_eq_mul_inv]
      refine (hsin0.mul hinv1).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
  · dsimp [bianchiIXXiFun, bianchiIXXiDeriv]
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k <;> dsimp
    · refine (htan1.mul hcos0).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    · refine hsin0.neg.congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    · simp_rw [div_eq_mul_inv]
      refine (hcos0.mul hinv1).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring

private def bianchiIXAmb (a : Fin 3) (y : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) y).symm (bianchiIXXiFun a y)

/-- Smooth sections of the canonical Bianchi IX pre-KLA on `uIX`. -/
def bianchiIX3DXi (a : Fin 3) :
    Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : uIX → Type _)⟯ :=
  ⟨mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val : uIX → Fin 3 → ℝ)
      (bianchiIXAmb a), by
    intro x
    let _ : IsManifold 𝓘(ℝ, Fin 3 → ℝ) 1 uIX := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    have hV : ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent ∞
        (T% (bianchiIXAmb a)) x.1 :=
      (contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)
        (V := fun y ↦ bianchiIXXiFun a y)).2
        (bianchiIXXiFun_contDiffAt (uIX_cos_ne_zero x) a)
    exact hV.mpullback_vectorField_preimage (contMDiff_subtype_val (n := ∞) x)
      (by rw [mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv) (by simp)⟩

@[simp, grind =] theorem bianchiIX3DXi_apply (a : Fin 3) (x : uIX) :
    bianchiIX3DXi a x =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) x).symm
        ((tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x.1).symm (bianchiIXXiFun a x.1)) := by
  change mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val : uIX → Fin 3 → ℝ)
    (bianchiIXAmb a) x = _
  rw [mpullback_subtype_val_apply]
  rfl

private def bianchiIXFrameMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a k ↦ bianchiIXXiFun a x k

private lemma bianchiIXFrameMat_det (x : uIX) : (bianchiIXFrameMat x.1).det ≠ 0 := by
  have hhc : Real.cos (x.1 1) ≠ 0 := uIX_cos_ne_zero x
  have hdet : (bianchiIXFrameMat x.1).det = 1 / Real.cos (x.1 1) := by
    rw [bianchiIXFrameMat, Matrix.det_fin_three]
    simp only [Matrix.of_apply, bianchiIXXiFun_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Real.tan_eq_sin_div_cos]
    have hsc : Real.sin (x.1 0) ^ 2 + Real.cos (x.1 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    field_simp [hhc]
    linear_combination Real.cos (x.1 1) * hsc
  rw [hdet]
  exact div_ne_zero one_ne_zero hhc

/-- Concrete smooth **Bianchi IX pre-KLA** on the open submanifold `uIX`. -/
def bianchiIX3DPreKLA : PreKLA 𝓘(ℝ, Fin 3 → ℝ) uIX where
  ξ := bianchiIX3DXi
  frameAt x :=
    ((Pi.basisFun ℝ (Fin 3)).map
      ((Matrix.toLin' (bianchiIXFrameMat x.1)ᵀ).equivOfDetNeZero (by
        rw [LinearMap.det_toLin', Matrix.det_transpose]
        exact bianchiIXFrameMat_det x))).map
      (openCast x).symm.toLinearEquiv
  frameAt_apply x i := by
    rw [Basis.map_apply, Basis.map_apply, Pi.basisFun_apply]
    change (openCast x).symm ((bianchiIXFrameMat x.1)ᵀ *ᵥ (Pi.single i (1 : ℝ))) =
      bianchiIX3DXi i x
    rw [bianchiIX3DXi_apply]
    change (openCast x).symm _ = (openCast x).symm (bianchiIXXiFun i x.1)
    refine congrArg (openCast x).symm (funext fun k ↦ ?_)
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, bianchiIXFrameMat, Matrix.transpose_apply,
        bianchiIXXiFun, Fin.sum_univ_three]
  structConst := BianchiTable2Type.IX.structConst
  bracket_eq a b x := by
    have hcos : Real.cos (x.1 1) ≠ 0 := uIX_cos_ne_zero x
    let _ : IsManifold 𝓘(ℝ, Fin 3 → ℝ) (minSmoothness ℝ 2) uIX :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    let _ : IsManifold 𝓘(ℝ, Fin 3 → ℝ) (minSmoothness ℝ 2) (Fin 3 → ℝ) :=
      IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
    have hVa : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent
        (T% (bianchiIXAmb a)) x.1 :=
      ((contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)
        (V := fun y ↦ bianchiIXXiFun a y)).2
        (bianchiIXXiFun_contDiffAt hcos a)).mdifferentiableAt (by simp)
    have hVb : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ).tangent
        (T% (bianchiIXAmb b)) x.1 :=
      ((contMDiffAt_vectorSpace_iff_contDiffAt (n := ∞)
        (V := fun y ↦ bianchiIXXiFun b y)).2
        (bianchiIXXiFun_contDiffAt hcos b)).mdifferentiableAt (by simp)
    have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, Fin 3 → ℝ))
      (I' := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞) (f := (Subtype.val : uIX → Fin 3 → ℝ))
      hVa hVb (contMDiff_subtype_val (n := ∞) x) (by simp)
    have hbr :
        mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (bianchiIXAmb a) (bianchiIXAmb b) x.1 =
          (tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x.1).symm
            (bianchiIXXiDeriv x.1 b (bianchiIXXiFun a x.1) -
              bianchiIXXiDeriv x.1 a (bianchiIXXiFun b x.1)) :=
      fin3_mlieBracket_eq x.1 (bianchiIXXiFun a) (bianchiIXXiFun b)
        (bianchiIXXiFun_hasFDerivAt hcos a) (bianchiIXXiFun_hasFDerivAt hcos b)
    have hsum :
        (∑ c : Fin 3, BianchiTable2Type.IX.structConst a b c • bianchiIX3DXi c x) =
          (openCast x).symm
            (∑ c : Fin 3, BianchiTable2Type.IX.structConst a b c • bianchiIXXiFun c x.1) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [bianchiIX3DXi_apply]; exact (map_smul (openCast x).symm _ _).symm
    change mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val : uIX → Fin 3 → ℝ)
        (bianchiIXAmb a))
      (mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Subtype.val : uIX → Fin 3 → ℝ)
        (bianchiIXAmb b)) x = _
    have hlhs :
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 3 → ℝ)) x).symm
          ((tangentSpaceCastModel 𝓘(ℝ, Fin 3 → ℝ) x.1).symm
            (bianchiIXXiDeriv x.1 b (bianchiIXXiFun a x.1) -
              bianchiIXXiDeriv x.1 a (bianchiIXXiFun b x.1))) =
          (openCast x).symm
            (bianchiIXXiDeriv x.1 b (bianchiIXXiFun a x.1) -
              bianchiIXXiDeriv x.1 a (bianchiIXXiFun b x.1)) := rfl
    rw [← hpull, mpullback_subtype_val_apply, hbr, hsum, hlhs]
    refine congrArg (openCast x).symm (funext fun m ↦ ?_)
    have hsc : Real.sin (x.1 0) ^ 2 = 1 - Real.cos (x.1 0) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x.1 0)]
    have hqc : Real.cos (x.1 1) ^ 2 = 1 - Real.sin (x.1 1) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x.1 1)]
    fin_cases a <;> fin_cases b <;> fin_cases m <;>
      simp only [bianchiIX_structConst_val, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, bianchiIXXiFun_apply, bianchiIXXiDeriv,
        Real.tan_eq_sin_div_cos, coordProj3_apply, ContinuousLinearMap.pi_apply,
        add_apply, smul_apply, zero_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val',
        Matrix.cons_val_fin_one, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, add_zero, zero_add, sub_zero, sub_self, mul_zero, neg_mul] <;>
      field_simp [hcos] <;> ring_nf <;> simp only [hsc, hqc] <;> ring

@[simp, grind =] theorem bianchiIX3DPreKLA_xi (a : Fin 3) :
    bianchiIX3DPreKLA.ξ a = bianchiIX3DXi a := by rfl

@[simp, grind =] theorem bianchiIX3DPreKLA_structConst :
    bianchiIX3DPreKLA.structConst = BianchiTable2Type.IX.structConst := by rfl

/-- Coordinate function `p(x) = x₀` on `uIX` for `bianchiIX3DPreKLA`. -/
def bianchiIX3DP (x : uIX) : ℝ := x.1 0

/-- Coordinate function `q(x) = x₁` on `uIX` for `bianchiIX3DPreKLA`. -/
def bianchiIX3DQ (x : uIX) : ℝ := x.1 1

/-- Coordinate function `r(x) = x₂` on `uIX` for `bianchiIX3DPreKLA`. -/
def bianchiIX3DR (x : uIX) : ℝ := x.1 2

@[simp, grind =] theorem bianchiIX3DP_apply (x : uIX) : bianchiIX3DP x = x.1 0 := by rfl
@[simp, grind =] theorem bianchiIX3DQ_apply (x : uIX) : bianchiIX3DQ x = x.1 1 := by rfl
@[simp, grind =] theorem bianchiIX3DR_apply (x : uIX) : bianchiIX3DR x = x.1 2 := by rfl

theorem contMDiff_bianchiIX3DP : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIX3DP :=
  ((coordProj3 0).contDiff.contMDiff).comp contMDiff_subtype_val

theorem contMDiff_bianchiIX3DQ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIX3DQ :=
  ((coordProj3 1).contDiff.contMDiff).comp contMDiff_subtype_val

theorem contMDiff_bianchiIX3DR : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ bianchiIX3DR :=
  ((coordProj3 2).contDiff.contMDiff).comp contMDiff_subtype_val

theorem bianchiIX3D_p_pde (a : Fin 3) (x : uIX) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIX3DP x (bianchiIX3DPreKLA.ξ a x) =
      ![1, Real.tan (bianchiIX3DQ x) * Real.sin (bianchiIX3DP x),
        Real.tan (bianchiIX3DQ x) * Real.cos (bianchiIX3DP x)] a := by
  rw [bianchiIX3DPreKLA_xi, bianchiIX3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : uIX ↦ y.1 0) x
    ((openCast x).symm (bianchiIXXiFun a x.1)) = _
  rw [mvfderiv_openCoordProj3 0 x (bianchiIXXiFun a x.1)]
  fin_cases a <;> simp [bianchiIXXiFun]

theorem bianchiIX3D_q_pde (a : Fin 3) (x : uIX) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIX3DQ x (bianchiIX3DPreKLA.ξ a x) =
      ![0, Real.cos (bianchiIX3DP x), -Real.sin (bianchiIX3DP x)] a := by
  rw [bianchiIX3DPreKLA_xi, bianchiIX3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : uIX ↦ y.1 1) x
    ((openCast x).symm (bianchiIXXiFun a x.1)) = _
  rw [mvfderiv_openCoordProj3 1 x (bianchiIXXiFun a x.1)]
  fin_cases a <;> simp [bianchiIXXiFun]

theorem bianchiIX3D_r_pde (a : Fin 3) (x : uIX) :
    mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIX3DR x (bianchiIX3DPreKLA.ξ a x) =
      ![0, Real.sin (bianchiIX3DP x) / Real.cos (bianchiIX3DQ x),
        Real.cos (bianchiIX3DP x) / Real.cos (bianchiIX3DQ x)] a := by
  rw [bianchiIX3DPreKLA_xi, bianchiIX3DXi_apply]
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (fun y : uIX ↦ y.1 2) x
    ((openCast x).symm (bianchiIXXiFun a x.1)) = _
  rw [mvfderiv_openCoordProj3 2 x (bianchiIXXiFun a x.1)]
  fin_cases a <;> simp [bianchiIXXiFun]

/-- Non-vacuity witness: the repaired Table 1 Bianchi IX invariant frame on `uIX`,
normalized at `uIXZero`. -/
def bianchiIX3DInvariantFrame : InvariantFrame bianchiIX3DPreKLA :=
  table2BianchiIXInvariantFrame bianchiIX3DPreKLA rfl
    bianchiIX3DP bianchiIX3DQ bianchiIX3DR
    contMDiff_bianchiIX3DP contMDiff_bianchiIX3DQ contMDiff_bianchiIX3DR
    uIX_cos_ne_zero bianchiIX3D_p_pde bianchiIX3D_q_pde bianchiIX3D_r_pde

theorem bianchiIX3DInvariantFrame_normalized (i : Fin 3) :
    bianchiIX3DInvariantFrame.X i uIXZero = bianchiIX3DPreKLA.ξ i uIXZero :=
  table2BianchiIXInvariantFrame_normalized bianchiIX3DPreKLA rfl
    bianchiIX3DP bianchiIX3DQ bianchiIX3DR
    contMDiff_bianchiIX3DP contMDiff_bianchiIX3DQ contMDiff_bianchiIX3DR
    uIX_cos_ne_zero bianchiIX3D_p_pde bianchiIX3D_q_pde bianchiIX3D_r_pde
    (by rfl) (by rfl) (by rfl) i

theorem bianchiIX3DInvariantFrame_structConst (i j : Fin 3) (x : uIX) :
    mlieBracket 𝓘(ℝ, Fin 3 → ℝ)
      (bianchiIX3DInvariantFrame.X i) (bianchiIX3DInvariantFrame.X j) x =
      ∑ k : Fin 3, (-BianchiTable2Type.IX.structConst i j k) •
        bianchiIX3DInvariantFrame.X k x := by
  let _ : PreconnectedSpace uIX := uIX_preconnected
  exact table2BianchiIXInvariantFrame_structConst bianchiIX3DPreKLA rfl
    bianchiIX3DP bianchiIX3DQ bianchiIX3DR
    contMDiff_bianchiIX3DP contMDiff_bianchiIX3DQ contMDiff_bianchiIX3DR
    uIX_cos_ne_zero bianchiIX3D_p_pde bianchiIX3D_q_pde bianchiIX3D_r_pde
    (x₀ := uIXZero) (by rfl) (by rfl) (by rfl) i j x

/-- Concrete 3D disproof of the printed Bianchi IX PDE `ξ_3(r) = -cos(p) / cos(q)`
(`results.tex:54`) on `uIX` at `uIXZero`: `1 ≠ -1`. -/
theorem bianchiIX3D_printed_r_pde_false :
    ¬ ∀ a (x : uIX),
      mvfderiv 𝓘(ℝ, Fin 3 → ℝ) bianchiIX3DR x (bianchiIX3DPreKLA.ξ a x) =
        ![0, Real.sin (bianchiIX3DP x) / Real.cos (bianchiIX3DQ x),
          -Real.cos (bianchiIX3DP x) / Real.cos (bianchiIX3DQ x)] a := by
  intro h
  have h1 := h 2 uIXZero
  rw [bianchiIX3D_r_pde] at h1
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, bianchiIX3DP_apply,
    bianchiIX3DQ_apply, uIXZero_coe, Pi.zero_apply, Real.cos_zero, div_one] at h1
  norm_num at h1

end BianchiIXNotes

end Papers.arxiv_2408_04938

end
