module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. C. Rodríguez-Vallarte, G. Salgado, O. A.
   Sánchez-Valenzuela, "On extensions of Frobenius-K\"ahler and Sasakian Lie algebras",
   arXiv:2408.11236, https://arxiv.org/abs/2408.11236, DOI:
   https://doi.org/10.1142/s0219498827500939. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Quotient
public import Papers.arxiv_2408_11236.Defs
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.Algebra.Lie.Abelian
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central Extensions, Sasakian Centers, and Integrability (§2.1–2.2)

Formalization of §2.1–2.2 of `arXiv:2408.11236` (`main.tex:520-666`): Theorems 2.2–2.3,
Corollary 2.4, and Propositions 2.5–2.6 with counterexamples (`ℝ`, `heisenberg ℝ`, abelian
double extensions). All declarations live in `Papers.arxiv_2408_11236` under standard Lean
axioms.
-/

public section
namespace Papers.arxiv_2408_11236

open LieAlgebra LieModule.Cohomology TauCeti
open LinearMap (BilinForm nijenhuisTorsion nijenhuisTorsion_apply)
open Module (Dual finrank)
private theorem nondegenerate_of_isAlt {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : BilinForm ℝ V} (hAlt : B.IsAlt) (hsep : ∀ x : V, (∀ y : V, B x y = 0) → x = 0) :
    B.Nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun x y hxy ↦ by
  rw [← hAlt.neg_eq x y]; exact neg_eq_zero.mpr hxy).mpr hsep
private theorem posDef_centralExt_add {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (c : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) {g₀ : BilinForm ℝ L}
    (hg₀ : g₀.toQuadraticMap.PosDef) {g : BilinForm ℝ (CentralExt c)}
    (hg : ∀ U V, g U V = g₀ (ofTwoCocycle.proj c U) (ofTwoCocycle.proj c V) +
      centralDual c U * centralDual c V) : g.toQuadraticMap.PosDef := fun X hX ↦ by
  change 0 < g X X; rw [hg]; by_cases hp : ofTwoCocycle.proj c X = 0
  · have hd : centralDual c X ≠ 0 := fun h ↦ hX (by simpa [hp, h] using centralExt_decomp c X)
    simp [hp, mul_self_pos.mpr hd]
  · exact add_pos_of_pos_of_nonneg (hg₀ _ hp) (mul_self_nonneg _)

/-! ### 1. Sasakian Centers and Theorem 2.2 (`main.tex:525-537`) -/
section SasakianCenterAndQuotient
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
open AlmostContactStructure (kerProj coe_kerProj_apply)
/-- Any central element of a Sasakian Lie algebra lies in `ℝ ∙ S.ξ`. -/
theorem SasakianStructure.mem_span_ξ_of_mem_center (S : SasakianStructure L) {z : L}
    (hz : z ∈ center ℝ L) : z ∈ ℝ ∙ S.ξ :=
  have hzw (w : L) : ⁅z, w⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz w, neg_zero]
  Submodule.mem_span_singleton.mpr ⟨S.η z, (sub_eq_zero.mp (((isContactLieForm_iff S.η).mp
    S.isContact).2 (z - S.η z • S.ξ) (by simp [S.η_ξ])
      fun w _ ↦ by simp [sub_lie, smul_lie, hzw, S.lie_ξ_left])).symm⟩
/-- On any Sasakian Lie algebra, `(center ℝ L).toSubmodule ≤ ℝ ∙ S.ξ`. -/
theorem SasakianStructure.center_toSubmodule_le_span_ξ (S : SasakianStructure L) :
    (center ℝ L).toSubmodule ≤ ℝ ∙ S.ξ := fun _ hz ↦ S.mem_span_ξ_of_mem_center hz
/-- If the center of a Sasakian Lie algebra is nontrivial, then `S.ξ ∈ center ℝ L`. -/
theorem SasakianStructure.ξ_mem_center_of_center_ne_bot (S : SasakianStructure L)
    (hZ : center ℝ L ≠ ⊥) : S.ξ ∈ center ℝ L := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun hb ↦
    hZ (SetLike.ext fun x ↦ SetLike.ext_iff.mp hb x)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (S.mem_span_ξ_of_mem_center hz)
  have hc0 : c ≠ 0 := fun h0 ↦ hz0 (by rw [← hc, h0, zero_smul])
  exact (show S.ξ = c⁻¹ • z by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]) ▸
    (center ℝ L).smul_mem c⁻¹ hz
/-- If the center is nontrivial, `(center ℝ L).toSubmodule = ℝ ∙ S.ξ`. -/
theorem SasakianStructure.center_toSubmodule_eq_span_ξ (S : SasakianStructure L)
    (hZ : center ℝ L ≠ ⊥) : (center ℝ L).toSubmodule = ℝ ∙ S.ξ :=
  le_antisymm S.center_toSubmodule_le_span_ξ
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (S.ξ_mem_center_of_center_ne_bot hZ))
/-- The center of a Sasakian Lie algebra is nontrivial iff `S.ξ ∈ center ℝ L`. -/
theorem SasakianStructure.center_ne_bot_iff_ξ_mem_center (S : SasakianStructure L) :
    center ℝ L ≠ ⊥ ↔ S.ξ ∈ center ℝ L :=
  ⟨S.ξ_mem_center_of_center_ne_bot, fun hξ hbot ↦ S.toAlmostContactStructure.ξ_ne_zero <|
    by rw [hbot] at hξ; exact (LieSubmodule.mem_bot _).mp hξ⟩
/-- Horizontal hyperplane `LinearMap.ker A.η` with projected bracket `kerProj A.η_ξ ⁅x, y⁆`
when `A.ξ ∈ center ℝ L` (`main.tex:527-531`). -/
@[ext] structure HorizontalLie (A : AlmostContactStructure L) (hξ : A.ξ ∈ center ℝ L) where
  /-- Underlying vector in `LinearMap.ker A.η`. -/
  toKer : LinearMap.ker A.η
namespace HorizontalLie
variable {A : AlmostContactStructure L} {hξ : A.ξ ∈ center ℝ L}
instance : Zero (HorizontalLie A hξ) := ⟨⟨0⟩⟩
instance : Add (HorizontalLie A hξ) := ⟨fun x y ↦ ⟨x.toKer + y.toKer⟩⟩
instance : Neg (HorizontalLie A hξ) := ⟨fun x ↦ ⟨-x.toKer⟩⟩
instance : Sub (HorizontalLie A hξ) := ⟨fun x y ↦ ⟨x.toKer - y.toKer⟩⟩
instance : SMul ℕ (HorizontalLie A hξ) := ⟨fun n x ↦ ⟨n • x.toKer⟩⟩
instance : SMul ℤ (HorizontalLie A hξ) := ⟨fun n x ↦ ⟨n • x.toKer⟩⟩
instance : SMul ℝ (HorizontalLie A hξ) := ⟨fun r x ↦ ⟨r • x.toKer⟩⟩
instance instAddCommGroup : AddCommGroup (HorizontalLie A hξ) := Function.Injective.addCommGroup
  toKer (fun _ _ h ↦ HorizontalLie.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module ℝ (HorizontalLie A hξ) := Function.Injective.module ℝ
  ⟨⟨toKer, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ h ↦ HorizontalLie.ext h) (fun _ _ ↦ rfl)
@[simp] theorem add_toKer (x y : HorizontalLie A hξ) : (x + y).toKer = x.toKer + y.toKer := rfl
@[simp] theorem zero_toKer : (0 : HorizontalLie A hξ).toKer = 0 := rfl
@[simp] theorem neg_toKer (x : HorizontalLie A hξ) : (-x).toKer = -x.toKer := rfl
@[simp] theorem sub_toKer (x y : HorizontalLie A hξ) : (x - y).toKer = x.toKer - y.toKer := rfl
@[simp] theorem smul_toKer (r : ℝ) (x : HorizontalLie A hξ) : (r • x).toKer = r • x.toKer := rfl
private theorem lie_kerProj_eq {A : AlmostContactStructure L} (hξ : A.ξ ∈ center ℝ L) (u v : L) :
    ⁅(kerProj A.η_ξ u : L), v⁆ = ⁅u, v⁆ := by
  have hξv : ⁅A.ξ, v⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule ℝ L L A.ξ).mp hξ v, neg_zero]
  simp [coe_kerProj_apply, sub_lie, smul_lie, hξv]
instance instLieRing : LieRing (HorizontalLie A hξ) := { instAddCommGroup with
  bracket x y := ⟨kerProj A.η_ξ ⁅(x.toKer : L), (y.toKer : L)⁆⟩, lie_self _ := by ext; simp
  add_lie _ _ _ := by ext; simp [add_lie], lie_add _ _ _ := by ext; simp [lie_add]
  leibniz_lie x y z := HorizontalLie.ext <| Subtype.ext <| by
    have hR (u v : L) : ⁅u, (kerProj A.η_ξ v : L)⁆ = ⁅u, v⁆ := by
      rw [← lie_skew u, lie_kerProj_eq hξ, lie_skew]
    simp_rw [hR, lie_kerProj_eq hξ]; rw [leibniz_lie, map_add, add_toKer, Submodule.coe_add] }
@[simp] theorem lie_toKer (x y : HorizontalLie A hξ) :
    ⁅x, y⁆.toKer = kerProj A.η_ξ ⁅(x.toKer : L), (y.toKer : L)⁆ := rfl
instance instLieAlgebra : LieAlgebra ℝ (HorizontalLie A hξ) := { instModule with
  lie_smul r x y := HorizontalLie.ext <| Subtype.ext <| by
    simp only [smul_toKer, lie_toKer, Submodule.coe_smul, lie_smul, map_smul] }
/-- Canonical linear equivalence `HorizontalLie A hξ ≃ₗ[ℝ] LinearMap.ker A.η`. -/
def linearEquivKer : HorizontalLie A hξ ≃ₗ[ℝ] LinearMap.ker A.η :=
  ⟨⟨⟨toKer, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem linearEquivKer_apply (x : HorizontalLie A hξ) :
    linearEquivKer x = x.toKer := by simp [linearEquivKer]
@[simp] theorem linearEquivKer_symm_apply (u : LinearMap.ker A.η) :
    (linearEquivKer (A := A) (hξ := hξ)).symm u = ⟨u⟩ := by simp [linearEquivKer]
private def coeLin (A : AlmostContactStructure L) (hξ : A.ξ ∈ center ℝ L) :
    HorizontalLie A hξ →ₗ[ℝ] L := (LinearMap.ker A.η).subtype.comp linearEquivKer.toLinearMap
@[simp] private theorem coeLin_apply (x) : coeLin A hξ x = (x.toKer : L) := rfl
end HorizontalLie
/-- Horizontal almost complex structure on `HorizontalLie A hξ`. -/
def horizontalAlmostComplex (A : AlmostContactStructure L) (hξ : A.ξ ∈ center ℝ L) :
    AlmostComplexStructure (HorizontalLie A hξ) :=
  ⟨(HorizontalLie.linearEquivKer (A := A) (hξ := hξ)).symm.toLinearMap.comp
    (A.kerAlmostComplex.toLinearMap.comp HorizontalLie.linearEquivKer.toLinearMap), by ext; simp⟩
@[simp] theorem horizontalAlmostComplex_apply_toKer (A : AlmostContactStructure L)
    (hξ : A.ξ ∈ center ℝ L) (x : HorizontalLie A hξ) :
    ((horizontalAlmostComplex A hξ x).toKer : L) = A.φ (x.toKer : L) := by
  simp [horizontalAlmostComplex]
/-- Symplectic $2$-form on `HorizontalLie A hξ` induced by `-dOneForm A.η`. -/
def horizontalSymplecticForm (A : AlmostContactStructure L) (hC : IsContactLieForm A.η)
    (hξ : A.ξ ∈ center ℝ L) : SymplecticForm (HorizontalLie A hξ) :=
  let B := A.η.kirillovForm.compl₁₂ (HorizontalLie.coeLin A hξ) (HorizontalLie.coeLin A hξ)
  have hA x : B x x = 0 := by simp [B, A.η.isAlt_kirillovForm (x.toKer : L)]
  ⟨B, hA, nondegenerate_of_isAlt hA fun x hx ↦ HorizontalLie.ext <| Subtype.ext <|
    ((isContactLieForm_iff A.η).mp hC).2 _ (LinearMap.mem_ker.mp x.toKer.2) fun w hw ↦
      by simpa [B, Dual.kirillovForm_apply] using hx ⟨⟨w, LinearMap.mem_ker.mpr hw⟩⟩⟩
@[simp] theorem horizontalSymplecticForm_apply (A : AlmostContactStructure L)
    (hC : IsContactLieForm A.η) (hξ : A.ξ ∈ center ℝ L) (x y : HorizontalLie A hξ) :
    horizontalSymplecticForm A hC hξ x y = A.η ⁅(x.toKer : L), (y.toKer : L)⁆ := by
  simp [horizontalSymplecticForm, Dual.kirillovForm_apply]
private theorem nijenhuis_horizontal_eq_zero (A : AlmostContactStructure L) (hξ : A.ξ ∈ center ℝ L)
    (hinv : ∀ x y : L, A.η ⁅A.φ x, A.φ y⁆ = A.η ⁅x, y⁆)
    (hnorm : ∀ x y : L, nijenhuisTorsion (lieBracket ℝ L) A.φ x y = (-dOneForm A.η x y) • A.ξ) :
    nijenhuis (horizontalAlmostComplex A hξ) = 0 := by
  ext x y; have hN := hnorm (x.toKer : L) (y.toKer : L)
  rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg, lieBracket_apply, lieBracket_apply,
    lieBracket_apply, lieBracket_apply, A.φ_apply_φ, ← sub_eq_zero] at hN
  simp only [nijenhuis_apply, LinearMap.zero_apply, HorizontalLie.zero_toKer,
    ZeroMemClass.coe_zero, HorizontalLie.sub_toKer, Submodule.coe_sub, A.φ_ξ, smul_zero,
    horizontalAlmostComplex_apply_toKer, HorizontalLie.lie_toKer, coe_kerProj_apply, map_sub,
    map_smul, sub_zero]; rw [hinv, ← hN]; module
/-- **Theorem 2.2 (horizontal Lie algebra, `main.tex:525-532`, citing [A-F-V])**. -/
def kahlerStructureHorizontal (S : SasakianStructure L) (hξ : S.ξ ∈ center ℝ L) :
    KahlerStructure (HorizontalLie S.toAlmostContactStructure hξ) := {
  J := horizontalAlmostComplex _ hξ, ω := horizontalSymplecticForm _ S.isContact hξ,
  closed := BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by
    simpa [HorizontalLie.lie_kerProj_eq hξ, Dual.kirillovForm_apply] using
      BilinForm.isLieTwoCocycle_iff.mp (isLieTwoCocycle_kirillovForm S.η) _ _ _,
  invariant := (horizontalSymplecticForm _ _ hξ).invariant_iff _ |>.mpr
    fun _ _ ↦ by simp [S.kirillov_φ],
  integrable := nijenhuis_horizontal_eq_zero _ hξ S.kirillov_φ S.normal }
/-- **Theorem 2.2 (metric upgrade on `HorizontalLie`)**. -/
def kahlerMetricStructureHorizontal (S : SasakianMetricStructure L) (hξ : S.ξ ∈ center ℝ L) :
    KahlerMetricStructure (HorizontalLie S.toAlmostContactStructure hξ) := {
  g := S.g.compl₁₂ (HorizontalLie.coeLin _ hξ) (HorizontalLie.coeLin _ hξ),
  symm := ⟨fun _ _ ↦ S.symm.eq _ _⟩, J := horizontalAlmostComplex _ hξ,
  posDef _ hx := S.posDef _ fun h0 ↦ hx (by ext; simpa using h0),
  skew_J x y := by
    simp only [LinearMap.compl₁₂_apply, HorizontalLie.coeLin_apply,
      horizontalAlmostComplex_apply_toKer]
    rw [S.symm.eq (S.φ _) _, S.fundamental_eq, S.fundamental_eq, dOneForm_apply, dOneForm_apply,
      ← lie_skew (y.toKer : L), map_neg]; ring,
  closed_ω := BilinForm.isLieTwoCocycle_iff.mpr fun x y z ↦ by
    have h0 := BilinForm.isLieTwoCocycle_iff.mp (isLieTwoCocycle_kirillovForm S.η)
      (x.toKer : L) (y.toKer : L) (z.toKer : L)
    simp only [Dual.kirillovForm_apply] at h0
    simp only [BilinForm.compRight_apply, LinearMap.compl₁₂_apply, HorizontalLie.coeLin_apply,
      horizontalAlmostComplex_apply_toKer, S.fundamental_eq, dOneForm_apply,
      HorizontalLie.lie_toKer, HorizontalLie.lie_kerProj_eq hξ]; linarith,
  integrable := nijenhuis_horizontal_eq_zero _ hξ (fun x y ↦ by
    simpa [Dual.kirillovForm_apply] using S.compatible_kirillovForm.2.1 x y) S.normal }
/-- Lie isomorphism `HorizontalLie S.toAlmostContactStructure hξ ≃ₗ⁅ℝ⁆ L ⧸ center ℝ L`. -/
noncomputable def horizontalLieEquivQuotient (S : SasakianStructure L) (hξ : S.ξ ∈ center ℝ L) :
    HorizontalLie S.toAlmostContactStructure hξ ≃ₗ⁅ℝ⁆ (L ⧸ center ℝ L) :=
  let fromQ := (center ℝ L).toSubmodule.liftQ
    ((HorizontalLie.linearEquivKer (hξ := hξ)).symm.toLinearMap.comp (kerProj S.η_ξ))
    fun _ hv ↦ LinearMap.mem_ker.mpr <| HorizontalLie.ext <| Subtype.ext <| by
      obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp
        (S.center_toSubmodule_eq_span_ξ (S.center_ne_bot_iff_ξ_mem_center.mpr hξ) ▸ hv); simp
  { toFun x := (center ℝ L).mkQ (x.toKer : L), invFun := fromQ, map_add' _ _ := by simp,
    map_smul' _ _ := by simp, map_lie' {x y} := by
      simp only [HorizontalLie.lie_toKer, coe_kerProj_apply, map_sub, map_smul,
        (LieIdeal.mkQ_eq_zero _).mpr hξ, smul_zero, sub_zero]
      exact ((center ℝ L).mkQ).map_lie (x.toKer : L) (y.toKer : L),
    left_inv x := HorizontalLie.ext <| Subtype.ext <| by
      dsimp only [fromQ]; rw [LieIdeal.mkQ_apply, Submodule.liftQ_apply]; simp,
    right_inv q := by
      obtain ⟨v, rfl⟩ := (center ℝ L).surjective_mkQ q; dsimp only [fromQ]
      simp [coe_kerProj_apply, (Submodule.Quotient.mk_eq_zero _).mpr hξ] }
@[simp] theorem horizontalLieEquivQuotient_apply (S : SasakianStructure L)
    (hξ : S.ξ ∈ center ℝ L) (x : HorizontalLie S.toAlmostContactStructure hξ) :
    horizontalLieEquivQuotient S hξ x = (center ℝ L).mkQ (x.toKer : L) := by
  simp only [horizontalLieEquivQuotient]; rfl
theorem horizontalLieEquivQuotient_symm_mkQ (S : SasakianStructure L)
    (hξ : S.ξ ∈ center ℝ L) (v : L) :
    (horizontalLieEquivQuotient S hξ).symm ((center ℝ L).mkQ v) = ⟨kerProj S.η_ξ v⟩ := by
  rw [← (horizontalLieEquivQuotient S hξ).symm_apply_apply ⟨kerProj S.η_ξ v⟩]
  congr 1; simp [coe_kerProj_apply, (Submodule.Quotient.mk_eq_zero _).mpr hξ]
private noncomputable def transportKahler {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (K : KahlerStructure L₁) :
    KahlerStructure L₂ :=
  let ωB := K.ω.toBilinForm.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  have hA x : ωB x x = 0 := K.ω.isAlt _
  { J := ⟨e.toLinearMap.comp (K.J.toLinearMap.comp e.symm.toLinearMap), by ext; simp⟩,
    ω := ⟨ωB, hA, nondegenerate_of_isAlt hA fun x hx ↦ e.symm.injective
      (by rw [map_zero]; exact K.ω.separatingLeft _ fun y ↦ by simpa [ωB] using hx (e y))⟩,
    closed := BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by
      simpa [ωB, LieEquiv.map_lie] using BilinForm.isLieTwoCocycle_iff.mp K.closed _ _ _,
    invariant := (SymplecticForm.invariant_iff _ _).mpr fun _ _ ↦ by simp [ωB, K.invariant.apply],
    integrable := by
      ext x y; simpa [nijenhuis_apply, LieEquiv.map_lie] using congrArg e
        (LinearMap.congr_fun (LinearMap.congr_fun K.integrable (e.symm x)) (e.symm y)) }
/-- **Theorem 2.2 (quotient Lie algebra `L ⧸ center ℝ L`, `main.tex:525-532`)**. -/
noncomputable def kahlerStructureQuotient (S : SasakianStructure L) (hξ : S.ξ ∈ center ℝ L) :
    KahlerStructure (L ⧸ center ℝ L) :=
  transportKahler (horizontalLieEquivQuotient S hξ) (kahlerStructureHorizontal S hξ)
/-- **Theorem 2.2 (metric upgrade on `L ⧸ center ℝ L`)**. -/
noncomputable def kahlerMetricStructureQuotient (S : SasakianMetricStructure L)
    (hξ : S.ξ ∈ center ℝ L) : KahlerMetricStructure (L ⧸ center ℝ L) :=
  let S' : SasakianStructure L := ⟨S.toAlmostContactStructure,
    (isContactLieForm_def S.η).mpr (S.compatible_kirillovForm.isContact S.η.isAlt_kirillovForm),
    fun x ↦ by simpa [Dual.kirillovForm_apply] using S.compatible_kirillovForm.1 x,
    fun x y ↦ by simpa [Dual.kirillovForm_apply] using S.compatible_kirillovForm.2.1 x y,
    S.normal⟩
  let e := horizontalLieEquivQuotient S' hξ; let K := kahlerMetricStructureHorizontal S hξ
  let J' := (kahlerStructureQuotient S' hξ).J
  have hJ w : e.symm (J' w) = K.J (e.symm w) := by
    dsimp only [J', kahlerStructureQuotient, transportKahler, kahlerStructureHorizontal]
    exact e.symm_apply_apply _
  { g := K.g.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap, J := J',
    symm := ⟨fun _ _ ↦ K.symm.eq _ _⟩,
    posDef _ hx := K.posDef _ fun h0 ↦ hx (e.symm.injective (h0.trans (map_zero _).symm)),
    skew_J x y := by
      change K.g (e.symm (J' x)) (e.symm y) + K.g (e.symm x) (e.symm (J' y)) = 0
      rw [hJ x, hJ y]; exact K.skew_J _ _,
    closed_ω := BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by
      simpa [BilinForm.compRight_apply, LinearMap.compl₁₂_apply, hJ, LieEquiv.map_lie] using
        BilinForm.isLieTwoCocycle_iff.mp K.closed_ω (e.symm _) (e.symm _) (e.symm _),
    integrable := (kahlerStructureQuotient S' hξ).integrable }
theorem kahlerStructureQuotient_J_mkQ (S : SasakianStructure L) (hξ : S.ξ ∈ center ℝ L)
    (v : L) : (kahlerStructureQuotient S hξ).J ((center ℝ L).mkQ v) =
      (center ℝ L).mkQ (S.φ v) := by
  change (horizontalLieEquivQuotient S hξ) ((kahlerStructureHorizontal S hξ).J
    ((horizontalLieEquivQuotient S hξ).symm ((center ℝ L).mkQ v))) = _
  rw [horizontalLieEquivQuotient_symm_mkQ, horizontalLieEquivQuotient_apply]
  dsimp only [kahlerStructureHorizontal]; rw [horizontalAlmostComplex_apply_toKer]
  simp [coe_kerProj_apply, S.φ_ξ]
theorem kahlerStructureQuotient_ω_mkQ (S : SasakianStructure L) (hξ : S.ξ ∈ center ℝ L)
    (u v : L) : (kahlerStructureQuotient S hξ).ω ((center ℝ L).mkQ u) ((center ℝ L).mkQ v) =
      S.η ⁅u, v⁆ := by
  change (kahlerStructureHorizontal S hξ).ω ((horizontalLieEquivQuotient S hξ).symm
    ((center ℝ L).mkQ u)) ((horizontalLieEquivQuotient S hξ).symm ((center ℝ L).mkQ v)) = _
  rw [horizontalLieEquivQuotient_symm_mkQ, horizontalLieEquivQuotient_symm_mkQ]
  simp [kahlerStructureHorizontal, coe_kerProj_apply, sub_lie, lie_sub, smul_lie, lie_smul,
    S.lie_ξ_left, S.lie_ξ_right]
end SasakianCenterAndQuotient

/-! ### 2. Theorem 2.3 and Corollary 2.4 (`main.tex:540-571`) -/
section AlmostKahlerCentralExtension
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
/-- Almost contact structure `(Φ, centralGen c, centralDual c)` on `CentralExt c`
(`main.tex:541-546`). -/
def almostContactCentralExt (A : AlmostKahlerStructure L) : AlmostContactStructure
    (CentralExt (scalarTwoCocycle A.ω.toBilinForm A.ω.isAlt A.closed)) := {
  φ := (centralInl _).comp (A.J.toLinearMap.comp (ofTwoCocycle.proj _).toLinearMap),
  ξ := centralGen _, η := centralDual _, η_ξ := centralDual_centralGen _,
  φ_apply_φ v := by
    have hv := centralExt_decomp (scalarTwoCocycle A.ω.toBilinForm A.ω.isAlt A.closed) v
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, proj_centralInl,
      AlmostComplexStructure.apply_apply, map_neg]; (conv_rhs => enter [1, 1]; rw [hv]); simp }
@[simp] theorem almostContactCentralExt_φ_centralInl (A : AlmostKahlerStructure L) (x : L) :
    (almostContactCentralExt A).φ
        (centralInl (scalarTwoCocycle A.ω.toBilinForm A.ω.isAlt A.closed) x) =
      centralInl (scalarTwoCocycle A.ω.toBilinForm A.ω.isAlt A.closed) (A.J x) := by
  simp [almostContactCentralExt]
@[simp] theorem almostContactCentralExt_φ_centralGen (A : AlmostKahlerStructure L) :
    (almostContactCentralExt A).φ (centralGen (scalarTwoCocycle A.ω.toBilinForm
      A.ω.isAlt A.closed)) = 0 := by simp [almostContactCentralExt]
@[simp] theorem almostContactCentralExt_ξ (A : AlmostKahlerStructure L) :
    (almostContactCentralExt A).ξ = centralGen (scalarTwoCocycle A.ω.toBilinForm
      A.ω.isAlt A.closed) := by simp [almostContactCentralExt]
@[simp] theorem almostContactCentralExt_η (A : AlmostKahlerStructure L) :
    (almostContactCentralExt A).η = centralDual (scalarTwoCocycle A.ω.toBilinForm
      A.ω.isAlt A.closed) := by simp [almostContactCentralExt]
/-- Contact, Reeb, and `Φ`-invariance properties on `CentralExt c` (`main.tex:543-546`). -/
theorem isContactLieForm_centralDual_almostKahler (A : AlmostKahlerStructure L) :
    let c := scalarTwoCocycle A.ω.toBilinForm A.ω.isAlt A.closed
    IsContactLieForm (centralDual c) ∧ (∀ v : CentralExt c, centralDual c ⁅centralGen c, v⁆ = 0)
      ∧ ∀ X Y : CentralExt c,
        centralDual c ⁅(almostContactCentralExt A).φ X, (almostContactCentralExt A).φ Y⁆ =
          centralDual c ⁅X, Y⁆ := by
  intro c; refine ⟨(isContactLieForm_iff (centralDual c)).mpr ⟨fun h0 ↦ one_ne_zero
    ((centralDual_centralGen c).symm.trans (by rw [h0]; rfl)), fun v hv hvw ↦ ?_⟩,
    fun _ ↦ by simp, fun X Y ↦ by
      rw [centralExt_decomp c X, centralExt_decomp c Y]; simp [c, A.invariant.apply]⟩
  have hv_eq : v = centralInl c (ofTwoCocycle.proj c v) := by
    simpa [hv] using centralExt_decomp c v
  have hp0 : ofTwoCocycle.proj c v = 0 := A.ω.separatingLeft _ fun w ↦ by
    have hw := hvw (centralInl c w) (centralDual_centralInl c w)
    rw [hv_eq, lie_centralInl] at hw; simpa [c] using hw
  rw [hv_eq, hp0, map_zero]
/-- **Theorem 2.3 (`main.tex:540-556`, `Thm:Kahler-Nijenhuis-Torsion`, citing [Smo])**:
`N_Φ(X, Y) = N_J(x, y) - dα(X, Y) ξ` on `CentralExt c`. -/
theorem nijenhuisTorsion_centralExt_almostKahler (A : AlmostKahlerStructure L) (x y : L)
    (lam mu : ℝ) :
    let c := scalarTwoCocycle A.ω.toBilinForm A.ω.isAlt A.closed
    let Φ := (almostContactCentralExt A).φ
    let X := centralInl c x + lam • centralGen c; let Y := centralInl c y + mu • centralGen c
    nijenhuisTorsion (lieBracket ℝ (CentralExt c)) Φ X Y =
      centralInl c (nijenhuis A.J x y) - dOneForm (centralDual c) X Y • centralGen c := by
  intro c Φ X Y; rw [nijenhuisTorsion_apply, dOneForm_apply, lieBracket_apply, lieBracket_apply,
    lieBracket_apply, lieBracket_apply]; dsimp only [X, Y, Φ, c]
  simp only [map_add, map_neg, map_smul, almostContactCentralExt_φ_centralInl,
    almostContactCentralExt_φ_centralGen, smul_zero, add_zero, zero_add, add_lie, lie_add,
    smul_lie, lie_smul, lie_centralGen_left, lie_centralGen_right, lie_centralInl_scalar,
    centralDual_centralInl, centralDual_centralGen, smul_eq_mul, mul_one, nijenhuis_apply,
    AlmostComplexStructure.apply_apply, A.invariant.apply, map_sub]; module
/-- **Corollary 2.4 (forward, `main.tex:565-567`)**: central extension of `(L, J, ω)` by `ω`. -/
def sasakianStructure_centralExt_of_kahler (K : KahlerStructure L) :
    SasakianStructure (CentralExt (scalarTwoCocycle K.ω.toBilinForm K.ω.isAlt K.closed)) :=
  let ic := isContactLieForm_centralDual_almostKahler K.toAlmostKahlerStructure
  ⟨almostContactCentralExt _, ic.1, ic.2.1, ic.2.2, fun U V ↦ by
    let c := scalarTwoCocycle K.ω.toBilinForm K.ω.isAlt K.closed
    have hT := nijenhuisTorsion_centralExt_almostKahler K.toAlmostKahlerStructure
      (ofTwoCocycle.proj c U) (ofTwoCocycle.proj c V) (centralDual c U) (centralDual c V)
    dsimp only at hT; rw [← centralExt_decomp c U, ← centralExt_decomp c V, K.integrable,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, zero_sub, ← neg_smul] at hT
    rw [almostContactCentralExt_η, almostContactCentralExt_ξ]; exact hT⟩
/-- The central extension in Corollary 2.4 has nontrivial center generated by `centralGen c`. -/
theorem center_ne_bot_centralExt_of_kahler (K : KahlerStructure L) :
    let c := scalarTwoCocycle K.ω.toBilinForm K.ω.isAlt K.closed
    centralGen c ∈ center ℝ (CentralExt c) ∧ centralGen c ≠ 0 ∧ center ℝ (CentralExt c) ≠ ⊥ := by
  intro c; have hmem := centralGen_mem_center c
  have hne : centralGen c ≠ 0 := centralGen_def c ▸ ofTwoCocycle.centralElement_ne_zero c
  exact ⟨hmem, hne, fun hb ↦ hne (by rw [hb] at hmem; exact (LieSubmodule.mem_bot _).mp hmem)⟩
/-- Closedness of `K.symplecticForm` for any `KahlerMetricStructure`. -/
theorem kahlerMetric_symplectic_closed (K : KahlerMetricStructure L) :
    K.symplecticForm.toBilinForm.IsLieTwoCocycle := BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦
  by simpa [K.symplecticForm_apply] using BilinForm.isLieTwoCocycle_iff.mp K.closed_ω _ _ _
private theorem kahlerMetric_symplectic_invariant (K : KahlerMetricStructure L) :
    K.symplecticForm.Invariant (-K.J) := (K.symplecticForm.invariant_iff (-K.J)).mpr fun x y ↦ by
  simp only [AlmostComplexStructure.neg_apply, K.symplecticForm_apply, map_neg,
    LinearMap.neg_apply, neg_neg]; exact K.toAlmostKahlerMetricStructure.g_J_J x (K.J y)
/-- **Corollary 2.4 (metric forward)**: `SasakianMetricStructure` on `CentralExt` by
`K.symplecticForm`. -/
def sasakianMetricStructure_centralExt_of_kahlerMetric (K : KahlerMetricStructure L) :
    SasakianMetricStructure (CentralExt (scalarTwoCocycle K.symplecticForm.toBilinForm
      K.symplecticForm.isAlt (kahlerMetric_symplectic_closed K))) :=
  let c := scalarTwoCocycle K.symplecticForm.toBilinForm
    K.symplecticForm.isAlt (kahlerMetric_symplectic_closed K)
  let Kneg : KahlerStructure L := {
    J := -K.J, ω := K.symplecticForm,
    closed := kahlerMetric_symplectic_closed K, invariant := kahlerMetric_symplectic_invariant K,
    integrable := by
      ext x y; have h0 := LinearMap.congr_fun (LinearMap.congr_fun K.integrable x) y
      rw [nijenhuis_apply, LinearMap.zero_apply, LinearMap.zero_apply] at h0 ⊢
      simp only [AlmostComplexStructure.neg_toLinearMap, LinearMap.neg_apply, lie_neg, neg_lie,
        lie_skew, sub_neg_eq_add]
      rw [← lie_skew y (K.J x), ← lie_skew (K.J y) x, map_neg, map_neg, ← h0]; module }
  let gExt : BilinForm ℝ (CentralExt c) :=
    K.g.compl₁₂ (ofTwoCocycle.proj c).toLinearMap (ofTwoCocycle.proj c).toLinearMap +
      (centralDual c).smulRight (centralDual c)
  have hg_ev (U V) : gExt U V = K.g (ofTwoCocycle.proj c U) (ofTwoCocycle.proj c V) +
      centralDual c U * centralDual c V := rfl
  { toAlmostContactStructure := almostContactCentralExt Kneg.toAlmostKahlerStructure, g := gExt,
    symm := ⟨fun _ _ ↦ by rw [hg_ev, hg_ev, K.symm.eq, mul_comm]⟩,
    posDef := posDef_centralExt_add c K.posDef hg_ev, metric_φ := fun X Y ↦ by
      change gExt (centralInl c (Kneg.J _)) (centralInl c (Kneg.J _)) = _
      rw [hg_ev, hg_ev X Y, proj_centralInl, proj_centralInl, centralDual_centralInl,
        centralDual_centralInl, almostContactCentralExt_η]; dsimp only [Kneg, c]
      simp only [AlmostComplexStructure.neg_apply, map_neg, LinearMap.neg_apply, neg_neg,
        K.toAlmostKahlerMetricStructure.g_J_J, LieHom.coe_toLinearMap]; ring,
    fundamental_eq := fun X Y ↦ by
      have hg : gExt X ((almostContactCentralExt Kneg.toAlmostKahlerStructure).φ Y) =
          -K.symplecticForm (ofTwoCocycle.proj c X) (ofTwoCocycle.proj c Y) := by
        change gExt X (centralInl c (Kneg.J _)) = _
        rw [hg_ev, proj_centralInl, centralDual_centralInl, mul_zero, add_zero]
        dsimp only [Kneg, c]
        rw [AlmostComplexStructure.neg_apply, map_neg]
        change -(K.g _ (K.J _)) = -K.symplecticForm _ _; rw [K.symplecticForm_apply]; rfl
      rw [hg, almostContactCentralExt_η, dOneForm_apply, centralExt_decomp c X,
        centralExt_decomp c Y]; dsimp only [Kneg]; simp [add_lie, lie_add, c],
    normal := (sasakianStructure_centralExt_of_kahler Kneg).normal }
/-- **Corollary 2.4 (converse, `main.tex:568-571`)**: any Sasakian Lie algebra `(L, S)` with
nontrivial center has `(center ℝ L).toSubmodule = ℝ ∙ S.ξ` and is Lie-isomorphic to the central
extension of `kahlerStructureQuotient S hξ`. -/
theorem exists_kahler_quotient_of_sasakian_center_ne_bot (S : SasakianStructure L)
    (hZ : center ℝ L ≠ ⊥) :
    (center ℝ L).toSubmodule = ℝ ∙ S.ξ ∧ ∃ (hξ : S.ξ ∈ center ℝ L),
      let K := kahlerStructureQuotient S hξ
      let c := scalarTwoCocycle K.ω.toBilinForm K.ω.isAlt K.closed
      ∃ Ψ : CentralExt c ≃ₗ⁅ℝ⁆ L, Ψ (centralGen c) = S.ξ ∧
        (∀ v : CentralExt c, S.η (Ψ v) = centralDual c v) ∧
        ∀ v : CentralExt c, Ψ ((almostContactCentralExt K.toAlmostKahlerStructure).φ v) =
          S.φ (Ψ v) := by
  have hξ : S.ξ ∈ center ℝ L := S.ξ_mem_center_of_center_ne_bot hZ
  refine ⟨S.center_toSubmodule_eq_span_ξ hZ, hξ, ?_⟩
  let K := kahlerStructureQuotient S hξ
  let c := scalarTwoCocycle K.ω.toBilinForm K.ω.isAlt K.closed
  let s : (L ⧸ center ℝ L) →ₗ[ℝ] L := (HorizontalLie.coeLin S.toAlmostContactStructure hξ).comp
    (horizontalLieEquivQuotient S hξ).symm.toLinearEquiv.toLinearMap
  have hs_mkQ (v : L) : s ((center ℝ L).mkQ v) = v - S.η v • S.ξ := by
    change HorizontalLie.coeLin _ hξ ((horizontalLieEquivQuotient S hξ).symm _) = _
    rw [horizontalLieEquivQuotient_symm_mkQ, HorizontalLie.coeLin_apply]; simp
  let toL : CentralExt c →ₗ[ℝ] L :=
    (s.comp (ofTwoCocycle.proj c).toLinearMap) + (centralDual c).smulRight S.ξ
  let fromL : L →ₗ[ℝ] CentralExt c :=
    ((centralInl c).comp (center ℝ L).mkQ.toLinearMap) + S.η.smulRight (centralGen c)
  have hto_inl (q : L ⧸ center ℝ L) : toL (centralInl c q) = s q := by simp [toL]
  have hto_gen : toL (centralGen c) = S.ξ := by simp [toL]
  have decomp w : ∃ (x : L) (t : ℝ),
      w = centralInl c ((center ℝ L).mkQ x) + t • centralGen c := by
    obtain ⟨x, hx⟩ := (center ℝ L).surjective_mkQ (ofTwoCocycle.proj c w)
    exact ⟨x, centralDual c w, by (conv_lhs => rw [centralExt_decomp c w, ← hx])⟩
  have hto (x : L) (t : ℝ) :
      toL (centralInl c ((center ℝ L).mkQ x) + t • centralGen c) = x - (S.η x - t) • S.ξ := by
    rw [map_add, map_smul, hto_inl, hto_gen, hs_mkQ]; module
  have hlie_ξ (x : L) : ⁅x, S.ξ⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℝ L L S.ξ).mp hξ x
  have hξ_lie (x : L) : ⁅S.ξ, x⁆ = 0 := by rw [← lie_skew, hlie_ξ x, neg_zero]
  let Ψ : CentralExt c ≃ₗ⁅ℝ⁆ L := {
    toFun := toL, map_add' := toL.map_add, map_smul' := toL.map_smul, invFun := fromL,
    left_inv v := by
      obtain ⟨x, t, rfl⟩ := decomp v; rw [hto]; dsimp only [fromL]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
        LinearMap.smulRight_apply, map_sub, map_smul, (LieIdeal.mkQ_eq_zero _).mpr hξ,
        map_zero, S.η_ξ]; module,
    right_inv v := by
      change toL (centralInl c ((center ℝ L).mkQ v) + S.η v • centralGen c) = v
      rw [hto, sub_self, zero_smul, sub_zero],
    map_lie' {u v} := by
      obtain ⟨x, s₁, rfl⟩ := decomp u; obtain ⟨y, s₂, rfl⟩ := decomp v
      have hc_ap := equiv_scalarTwoCocycle_apply K.ω.toBilinForm K.ω.isAlt K.closed
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_centralGen_left, lie_centralGen_right,
        smul_zero, add_zero, lie_centralInl]; dsimp only [c]; simp only [hc_ap]
      rw [← ((center ℝ L).mkQ).map_lie x y, hto, hto, hto]
      change ⁅x, y⁆ - (S.η ⁅x, y⁆ - K.ω ((center ℝ L).mkQ x) ((center ℝ L).mkQ y)) • S.ξ = _
      rw [kahlerStructureQuotient_ω_mkQ S hξ x y, sub_self, zero_smul, sub_zero]
      simp [sub_lie, lie_sub, smul_lie, lie_smul, hξ_lie, hlie_ξ] }
  refine ⟨Ψ, hto_gen, fun v ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨x, t, rfl⟩ := decomp v; change S.η (toL _) = _; rw [hto]; simp [S.η_ξ, c, K]
  · obtain ⟨x, t, rfl⟩ := decomp v; change toL _ = S.φ (toL _)
    rw [map_add, map_smul, almostContactCentralExt_φ_centralInl,
      almostContactCentralExt_φ_centralGen, smul_zero, add_zero, hto_inl, hto,
      kahlerStructureQuotient_J_mkQ S hξ x, hs_mkQ]; simp [S.φ_ξ, S.η_φ]
end AlmostKahlerCentralExtension

/-! ### 3. Proposition 2.5 and Counterexamples (`main.tex:584-630`) -/

section PropTwoFive
open AlmostContactStructure (kerProj coe_kerProj_apply)
/-- Exterior wedge product `(α ∧ β)(x, y) = α x * β y - β x * α y` of two dual covectors. -/
def wedgeDual {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (α β : Dual R V) : BilinForm R V := α.smulRight β - β.smulRight α
/-- Unfolding lemma for `wedgeDual`. -/
theorem wedgeDual_def {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (α β : Dual R V) : wedgeDual α β = α.smulRight β - β.smulRight α := by simp [wedgeDual]
@[simp] theorem wedgeDual_apply {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (α β : Dual R V) (x y : V) : wedgeDual α β x y = α x * β y - β x * α y := by
  simp [wedgeDual_def]
private theorem not_exists_closed_twoForm_centralExt {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : SasakianStructure L) (hker : LinearMap.ker S.η ≠ ⊥)
    (θ : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) (ω : SymplecticForm (CentralExt θ))
    (hclosed : ω.toBilinForm.IsLieTwoCocycle)
    (hω_ker : ∀ x ∈ LinearMap.ker S.η, ω (centralInl θ x) (centralGen θ) = 0)
    (hω_ξ : ω (centralInl θ S.ξ) (centralGen θ) ≠ 0) : False := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  obtain ⟨y, _, hbr⟩ : ∃ y ∈ LinearMap.ker S.η, S.η ⁅x, y⁆ ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (((isContactLieForm_iff S.η).mp S.isContact).2 x
      (LinearMap.mem_ker.mp hx) fun w hw ↦ h w (LinearMap.mem_ker.mpr hw))
  have hc :=
    BilinForm.isLieTwoCocycle_iff.mp hclosed (centralInl θ x) (centralInl θ y) (centralGen θ)
  simp only [lie_centralGen_right, lie_centralGen_left, map_zero, LinearMap.zero_apply, add_zero,
    lie_centralInl, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    ω.isAlt (centralGen θ), smul_zero] at hc
  have hd : ⁅x, y⁆ = (kerProj S.η_ξ ⁅x, y⁆ : L) + S.η ⁅x, y⁆ • S.ξ := by simp [coe_kerProj_apply]
  have hωk : ω.toBilinForm (centralInl θ (kerProj S.η_ξ ⁅x, y⁆ : L)) (centralGen θ) = 0 :=
    hω_ker _ (kerProj S.η_ξ ⁅x, y⁆).2
  change ω.toBilinForm (centralInl θ ⁅x, y⁆) (centralGen θ) = 0 at hc
  rw [hd, map_add, map_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hωk,
    zero_add, smul_eq_mul, mul_eq_zero] at hc; exact hc.elim hbr hω_ξ
/-- **Proposition 2.5 (repaired general no-go theorem, `main.tex:584-630`)**. -/
theorem not_exists_kahler_centralExt_of_ker_ne_bot {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : SasakianStructure L) (hker : LinearMap.ker S.η ≠ ⊥)
    (θ : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) (K : KahlerStructure (CentralExt θ))
    (hω_ker : ∀ x ∈ LinearMap.ker S.η, K.ω (centralInl θ x) (centralGen θ) = 0)
    (hω_ξ : K.ω (centralInl θ S.ξ) (centralGen θ) ≠ 0) : False :=
  not_exists_closed_twoForm_centralExt S hker θ K.ω K.closed hω_ker hω_ξ
private theorem ker_ne_bot_of_three_le_finrank {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : SasakianStructure L) (hdim : 3 ≤ finrank ℝ L) : LinearMap.ker S.η ≠ ⊥ := fun hbot ↦ by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by omega)
  have htop := S.toAlmostContactStructure.isCompl_ker_η_span_ξ.sup_eq_top
  rw [hbot, bot_sup_eq] at htop; have hfin := congrArg (fun V : Submodule ℝ L ↦ finrank ℝ V) htop
  rw [finrank_top, finrank_span_singleton S.toAlmostContactStructure.ξ_ne_zero] at hfin; omega
/-- **Proposition 2.5 (repaired with `3 ≤ finrank ℝ L` and `main.tex:625` ansatz)**. -/
theorem not_exists_kahler_centralExt_of_sasakian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : SasakianStructure L) (hdim : 3 ≤ finrank ℝ L)
    (θ : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) (K : KahlerStructure (CentralExt θ))
    {c₁ c₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (hω : K.ω.toBilinForm = c₁ • dOneForm (liftDualCentral θ S.η) +
      c₂ • wedgeDual (liftDualCentral θ S.η) (centralDual θ)) : False :=
  not_exists_kahler_centralExt_of_ker_ne_bot S (ker_ne_bot_of_three_le_finrank S hdim) θ K
    (fun x hx ↦ by
      change K.ω.toBilinForm (centralInl θ x) (centralGen θ) = 0
      rw [hω]; simp [LinearMap.mem_ker.mp hx])
    (by change K.ω.toBilinForm (centralInl θ S.ξ) (centralGen θ) ≠ 0; rw [hω]; simp [S.η_ξ, hc₂])
/-- **Proposition 2.5 (metric no-go theorem)**. -/
theorem not_exists_kahlerMetric_centralExt_of_sasakian {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (S : SasakianStructure L) (hdim : 3 ≤ finrank ℝ L)
    (θ : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) (K : KahlerMetricStructure (CentralExt θ))
    (hJ_ξ : K.J (centralInl θ S.ξ) = centralGen θ)
    (hω_ker : ∀ x ∈ LinearMap.ker S.η, K.symplecticForm (centralInl θ x) (centralGen θ) = 0) :
    False := by
  refine not_exists_closed_twoForm_centralExt S (ker_ne_bot_of_three_le_finrank S hdim) θ
    K.symplecticForm (kahlerMetric_symplectic_closed K) hω_ker ?_
  change K.symplecticForm (centralInl θ S.ξ) (centralGen θ) ≠ 0
  rw [← hJ_ξ, K.symplecticForm_apply, AlmostComplexStructure.apply_apply, map_neg, neg_ne_zero]
  exact (K.posDef _ fun h0 ↦ S.toAlmostContactStructure.ξ_ne_zero
    (centralInl_injective θ (by rwa [map_zero]))).ne'
section DimOneCounterexample
attribute [local instance 100] LieRing.ofAssociativeRing
/-- **Counterexample 1 to unqualified Proposition 2.5 (dimension 1)**. -/
theorem exists_kahlerMetric_centralExt_dim_one :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℝ L),
      finrank ℝ L = 1 ∧ ∃ (S : SasakianStructure L)
        (θ : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) (K : KahlerMetricStructure (CentralExt θ)),
        (∀ x ∈ LinearMap.ker S.η, K.J (centralInl θ x) = centralInl θ (S.φ x)) ∧
        K.J (centralInl θ S.ξ) = centralGen θ ∧ K.J (centralGen θ) = -centralInl θ S.ξ ∧
        K.symplecticForm.toBilinForm = dOneForm (liftDualCentral θ S.η) -
          wedgeDual (liftDualCentral θ S.η) (centralDual θ) := by
  let S : SasakianStructure ℝ := {
    φ := 0, ξ := 1, η := (LinearMap.id : Dual ℝ ℝ), η_ξ := rfl,
    φ_apply_φ := fun _ ↦ by simp, lie_ξ := fun _ ↦ by simp [LieRing.of_associative_ring_bracket],
    isContact := (isContactLieForm_iff (LinearMap.id : Dual ℝ ℝ)).mpr ⟨fun h0 ↦ one_ne_zero
      (DFunLike.congr_fun h0 1), fun _ hv _ ↦ hv⟩,
    kirillov_φ := fun _ _ ↦ by simp [LieRing.of_associative_ring_bracket, mul_comm],
    normal := fun _ _ ↦ by simp [LieRing.of_associative_ring_bracket, mul_comm, dOneForm_apply] }
  let θ : twoCocycle ℝ ℝ (TrivialLieModule ℝ ℝ ℝ) := 0
  have hθ_ab (u v : CentralExt θ) : ⁅u, v⁆ = 0 := by
    rw [centralExt_decomp θ u, centralExt_decomp θ v]; simp [add_lie, lie_add, smul_lie,
      lie_smul, LieRing.of_associative_ring_bracket, mul_comm, show ∀ a b : ℝ,
        TrivialLieModule.equiv ℝ ℝ ℝ ((θ : twoCochain ℝ ℝ _) a b) = 0 from fun _ _ ↦ map_zero _]
  let p : Dual ℝ (CentralExt θ) := liftDualCentral θ (LinearMap.id : Dual ℝ ℝ)
  have hp_ev (v) : p v = ofTwoCocycle.proj θ v := by
    (conv_lhs => rw [centralExt_decomp θ v]); simp [p]
  let g : BilinForm ℝ (CentralExt θ) := p.smulRight p + (centralDual θ).smulRight (centralDual θ)
  have hg_ev (u v) : g u v = p u * p v + centralDual θ u * centralDual θ v := rfl
  let Jm : CentralExt θ →ₗ[ℝ] CentralExt θ :=
    (centralDual θ).smulRight (-centralInl θ (1 : ℝ)) + p.smulRight (centralGen θ)
  have hJm_inl (r : ℝ) : Jm (centralInl θ r) = r • centralGen θ := by simp [Jm, p]
  have hJm_gen : Jm (centralGen θ) = -centralInl θ 1 := by simp [Jm, p]
  let J : AlmostComplexStructure (CentralExt θ) := ⟨Jm, centralExt_hom_ext (fun r ↦ by
    simp [hJm_inl, hJm_gen, ← (centralInl θ).map_smul]) (by simp [hJm_gen, hJm_inl])⟩
  let K : KahlerMetricStructure (CentralExt θ) := {
    g := g, symm := ⟨fun _ _ ↦ by rw [hg_ev, hg_ev]; ring⟩, J := J,
    posDef := posDef_centralExt_add θ (g₀ := (LinearMap.id : Dual ℝ ℝ).smulRight LinearMap.id)
      (fun x hx ↦ by change 0 < LinearMap.id x * LinearMap.id x; exact mul_self_pos.mpr hx)
      (fun u v ↦ by rw [hg_ev, hp_ev, hp_ev]; rfl),
    skew_J := fun u v ↦ by change g (J u) v + g u (J v) = 0; rw [hg_ev, hg_ev,
      centralExt_decomp θ u, centralExt_decomp θ v]; simp [p, J, hJm_inl, hJm_gen],
    closed_ω := BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by simp [hθ_ab],
    integrable := by ext _ _; simp [nijenhuis_apply, hθ_ab] }
  refine ⟨ℝ, inferInstance, inferInstance, Module.finrank_self ℝ, S, θ, K, fun x hx ↦ by
    rw [show x = 0 from LinearMap.mem_ker.mp hx]; simp, by simpa [J] using hJm_inl 1, hJm_gen, ?_⟩
  ext u v; have hsym := K.symplecticForm_apply u v
  change (K.symplecticForm.toBilinForm u) v = _ at hsym; rw [hsym]; change g u (J v) = _
  rw [hg_ev, LinearMap.sub_apply, LinearMap.sub_apply, wedgeDual_apply, dOneForm_apply, hθ_ab,
    map_zero, neg_zero, centralExt_decomp θ u, centralExt_decomp θ v]
  simp [p, J, S, hJm_inl, hJm_gen]; ring
end DimOneCounterexample
private def hCoord (i : Fin 3) : Dual ℝ (heisenberg ℝ) :=
  (LinearMap.proj i).comp (heisenbergEquivFun ℝ).toLinearMap
@[simp] private theorem hCoord_X (i : Fin 3) :
    hCoord i (heisenbergX ℝ) = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [hCoord, coe_heisenbergX]
@[simp] private theorem hCoord_Y (i : Fin 3) :
    hCoord i (heisenbergY ℝ) = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [hCoord, coe_heisenbergY]
@[simp] private theorem hCoord_Z (i : Fin 3) :
    hCoord i (heisenbergZ ℝ) = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [hCoord, coe_heisenbergZ]
private theorem hDecomp (A : heisenberg ℝ) : A = hCoord 0 A • heisenbergX ℝ +
    hCoord 1 A • heisenbergY ℝ + hCoord 2 A • heisenbergZ ℝ := by
  simpa [hCoord] using eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A
private def hPhi : heisenberg ℝ →ₗ[ℝ] heisenberg ℝ :=
  (hCoord 0).smulRight (heisenbergY ℝ) - (hCoord 1).smulRight (heisenbergX ℝ)
@[simp] private theorem hPhi_Z : hPhi (heisenbergZ ℝ) = 0 := by simp [hPhi]
private theorem hCoord_phi (A : heisenberg ℝ) : hCoord 0 (hPhi A) = -hCoord 1 A ∧
    hCoord 1 (hPhi A) = hCoord 0 A ∧ hCoord 2 (hPhi A) = 0 := by simp [hPhi]
private theorem hLieCoords (A B : heisenberg ℝ) : ⁅A, B⁆ =
    (hCoord 0 A * hCoord 1 B - hCoord 1 A * hCoord 0 B) • heisenbergZ ℝ := by
  rw [lie_eq_smul_heisenbergZ]; simp [hCoord]; ring_nf
private def hAC : AlmostContactStructure (heisenberg ℝ) where
  φ := hPhi; ξ := heisenbergZ ℝ; η := hCoord 2; η_ξ := by simp
  φ_apply_φ A := by
    conv_rhs => enter [1, 1]; rw [hDecomp A]
    change hCoord 0 (hPhi A) • heisenbergY ℝ - hCoord 1 (hPhi A) • heisenbergX ℝ = _
    rw [(hCoord_phi A).1, (hCoord_phi A).2.1]; module
/-- Canonical `SasakianMetricStructure` on `TauCeti.heisenberg ℝ` (`main.tex:1376-1385`). -/
noncomputable def heisenbergSasakian : SasakianMetricStructure (heisenberg ℝ) := {
  toAlmostContactStructure := hAC, symm := ⟨fun _ _ ↦ by simp [mul_comm]⟩,
  g := (hCoord 0).smulRight (hCoord 0) + (hCoord 1).smulRight (hCoord 1) +
    (hCoord 2).smulRight (hCoord 2),
  posDef A hA := by
    change 0 < hCoord 0 A * hCoord 0 A + hCoord 1 A * hCoord 1 A + hCoord 2 A * hCoord 2 A
    by_contra hle; push Not at hle
    have h0 := mul_self_nonneg (hCoord 0 A); have h1 := mul_self_nonneg (hCoord 1 A)
    have h2 := mul_self_nonneg (hCoord 2 A)
    have z (r : ℝ) (h : r * r ≤ 0) : r = 0 :=
      mul_self_eq_zero.mp (le_antisymm h (mul_self_nonneg r))
    exact hA (by rw [hDecomp A, z (hCoord 0 A) (by linarith), z (hCoord 1 A) (by linarith),
      z (hCoord 2 A) (by linarith)]; simp),
  metric_φ A B := by simp [hAC, (hCoord_phi _).1, (hCoord_phi _).2.1, (hCoord_phi _).2.2]; ring,
  fundamental_eq A B := by
    simp [hAC, dOneForm_apply, hLieCoords, (hCoord_phi _).1, (hCoord_phi _).2.1,
      (hCoord_phi _).2.2]; ring,
  normal A B := by
    simp [hAC, nijenhuisTorsion_apply, lieBracket_apply, hLieCoords, dOneForm_apply,
      (hCoord_phi _).1, (hCoord_phi _).2.1]; congr 1; ring }
/-- Canonical `SasakianStructure` on `TauCeti.heisenberg ℝ` (`main.tex:1376-1385`). -/
noncomputable def heisenbergSasakianStructure : SasakianStructure (heisenberg ℝ) := {
  toAlmostContactStructure := hAC, lie_ξ x := by simp [hAC], normal := heisenbergSasakian.normal,
  isContact := (isContactLieForm_def (hCoord 2)).mpr
    (heisenbergSasakian.compatible_kirillovForm.isContact (hCoord 2).isAlt_kirillovForm),
  kirillov_φ x y := by simp [hAC, hLieCoords, (hCoord_phi _).1, (hCoord_phi _).2.1]; ring }
@[simp] theorem heisenbergSasakianStructure_ξ :
    heisenbergSasakianStructure.ξ = heisenbergZ ℝ := by simp [heisenbergSasakianStructure, hAC]
@[simp] theorem heisenbergSasakianStructure_η_apply (A : heisenberg ℝ) :
    heisenbergSasakianStructure.η A = heisenbergEquivFun ℝ A 2 := by
  simp [heisenbergSasakianStructure, hAC, hCoord]
section HeisenbergExt
variable (θ : twoCocycle ℝ (heisenberg ℝ) (TrivialLieModule ℝ (heisenberg ℝ) ℝ))
private def hExtC (i : Fin 3) : Dual ℝ (CentralExt θ) :=
  (hCoord i).comp (ofTwoCocycle.proj θ).toLinearMap
@[simp] private theorem hExtC_inl (i : Fin 3) (A : heisenberg ℝ) :
    hExtC θ i (centralInl θ A) = hCoord i A := by
  change hCoord i (ofTwoCocycle.proj θ (centralInl θ A)) = _; rw [proj_centralInl]
@[simp] private theorem hExtC_gen (i : Fin 3) : hExtC θ i (centralGen θ) = 0 := by
  change hCoord i (ofTwoCocycle.proj θ (centralGen θ)) = 0; rw [proj_centralGen, map_zero]
private def hCenJ : AlmostComplexStructure (CentralExt θ) :=
  let m : CentralExt θ →ₗ[ℝ] CentralExt θ :=
    (centralInl θ).comp (hPhi.comp (ofTwoCocycle.proj θ).toLinearMap) -
      (centralDual θ).smulRight (centralInl θ (heisenbergZ ℝ)) +
      (hExtC θ 2).smulRight (centralGen θ)
  have hm_inl (u) : m (centralInl θ u) = centralInl θ (hPhi u) + hCoord 2 u • centralGen θ := by
    simp [m, hExtC]
  have hm_gen : m (centralGen θ) = -centralInl θ (heisenbergZ ℝ) := by simp [m, hExtC]
  ⟨m, centralExt_hom_ext (fun u ↦ by
    have hSφ : hPhi (hPhi u) = -u + hCoord 2 u • heisenbergZ ℝ := by
      simpa [hAC] using hAC.φ_apply_φ u
    simp [hm_inl, hm_gen, hSφ, (hCoord_phi u).2.2]) (by simp [hm_gen, hm_inl])⟩
@[simp] private theorem hCenJ_inl (u : heisenberg ℝ) :
    hCenJ θ (centralInl θ u) = centralInl θ (hPhi u) + hCoord 2 u • centralGen θ := by
  simp [hCenJ, hExtC]
@[simp] private theorem hCenJ_gen :
    hCenJ θ (centralGen θ) = -centralInl θ (heisenbergZ ℝ) := by simp [hCenJ, hExtC]
private theorem hCenJ_coords (X : CentralExt θ) :
    hExtC θ 0 (hCenJ θ X) = -hExtC θ 1 X ∧ hExtC θ 1 (hCenJ θ X) = hExtC θ 0 X ∧
      hExtC θ 2 (hCenJ θ X) = -centralDual θ X ∧ centralDual θ (hCenJ θ X) = hExtC θ 2 X := by
  rw [show hCenJ θ X = centralInl θ (hPhi (ofTwoCocycle.proj θ X)) -
      centralDual θ X • centralInl θ (heisenbergZ ℝ) + hExtC θ 2 X • centralGen θ from rfl]
  simp only [map_add, map_sub, map_smul, hExtC_inl, hExtC_gen, centralDual_centralInl,
    centralDual_centralGen, (hCoord_phi _).1, (hCoord_phi _).2.1, (hCoord_phi _).2.2, hCoord_Z,
    smul_eq_mul, mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add]
  exact ⟨by simp [hExtC], by simp [hExtC], by simp, by simp⟩
private theorem hCenJ_props :
    (∀ x ∈ LinearMap.ker heisenbergSasakianStructure.η, hCenJ θ (centralInl θ x) =
      centralInl θ (heisenbergSasakianStructure.φ x)) ∧
      hCenJ θ (centralInl θ heisenbergSasakianStructure.ξ) = centralGen θ ∧
      hCenJ θ (centralGen θ) = -centralInl θ heisenbergSasakianStructure.ξ :=
  ⟨fun x hx ↦ by simp [heisenbergSasakianStructure, hAC, show hCoord 2 x = 0 from hx],
    by simp [heisenbergSasakianStructure, hAC], by simp [heisenbergSasakianStructure, hAC]⟩
private theorem hExt_lie (r : ℝ)
    (hθ : ∀ u v : heisenberg ℝ, TrivialLieModule.equiv ℝ (heisenberg ℝ) ℝ
      ((θ : twoCochain ℝ (heisenberg ℝ) (TrivialLieModule ℝ (heisenberg ℝ) ℝ)) u v) =
      r * hCoord 2 ⁅u, v⁆) (X Y : CentralExt θ) :
    ⁅X, Y⁆ = (hExtC θ 0 X * hExtC θ 1 Y - hExtC θ 1 X * hExtC θ 0 Y) •
      (centralInl θ (heisenbergZ ℝ) + r • centralGen θ) := by
  conv_lhs => rw [centralExt_decomp θ X, centralExt_decomp θ Y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_centralGen_left, lie_centralGen_right,
    smul_zero, add_zero, lie_centralInl, hθ, hLieCoords, map_smul, hCoord_Z, ↓reduceIte,
    smul_eq_mul, mul_one, smul_add, smul_smul, hExtC, LinearMap.comp_apply,
    LieHom.coe_toLinearMap]; congr 1; rw [mul_comm r]
private theorem hCenJ_nij (v : CentralExt θ)
    (hbr : ∀ X Y : CentralExt θ,
      ⁅X, Y⁆ = (hExtC θ 0 X * hExtC θ 1 Y - hExtC θ 1 X * hExtC θ 0 Y) • v) :
    nijenhuis (hCenJ θ) = 0 := by
  ext X Y; rw [nijenhuis_apply, hbr (hCenJ θ X) (hCenJ θ Y), hbr X Y, hbr (hCenJ θ X) Y,
    hbr X (hCenJ θ Y), map_smul, map_smul]
  rcases hCenJ_coords θ X with ⟨hx0, hx1, _, _⟩; rcases hCenJ_coords θ Y with ⟨hy0, hy1, _, _⟩
  rw [hx0, hx1, hy0, hy1]; set c0 := hExtC θ 0; set c1 := hExtC θ 1
  simp only [LinearMap.zero_apply]
  rw [show (-c1 X * c0 Y - c0 X * -c1 Y) = c0 X * c1 Y - c1 X * c0 Y by ring,
    show c0 X * c0 Y - c1 X * -c1 Y = -(-c1 X * c1 Y - c0 X * c0 Y) by ring]; module
end HeisenbergExt
/-- **Counterexample 2 to unqualified Proposition 2.5 (dimension 3)**:
on `TauCeti.heisenberg ℝ`, `CentralExt 0` admits a symplectic-complex `KahlerStructure (J, ω)`
satisfying `J|_{ker α} = Φ`, `J ξ = z`, `J z = -ξ`, and `ω|_{ker α} = -dα`. -/
theorem exists_kahler_centralExt_heisenberg :
    let S := heisenbergSasakianStructure
    let θ : twoCocycle ℝ (heisenberg ℝ) (TrivialLieModule ℝ (heisenberg ℝ) ℝ) := 0
    ∃ K : KahlerStructure (CentralExt θ),
      (∀ x ∈ LinearMap.ker S.η, K.J (centralInl θ x) = centralInl θ (S.φ x)) ∧
      K.J (centralInl θ S.ξ) = centralGen θ ∧ K.J (centralGen θ) = -centralInl θ S.ξ ∧
      ∀ x ∈ LinearMap.ker S.η, ∀ y ∈ LinearMap.ker S.η,
        K.ω (centralInl θ x) (centralInl θ y) = (-dOneForm S.η) x y := by
  intro S θ; let c := hExtC θ
  have hc_br (X Y : CentralExt θ) :
      ⁅X, Y⁆ = (c 0 X * c 1 Y - c 1 X * c 0 Y) • centralInl θ (heisenbergZ ℝ) := by
    simpa [c] using hExt_lie θ 0 (fun _ _ ↦ by rw [zero_mul]; exact map_zero _) X Y
  let ωB : BilinForm ℝ (CentralExt θ) :=
    wedgeDual (c 0) (c 1) + wedgeDual (c 0) (centralDual θ) - wedgeDual (c 1) (c 2)
  have hω_nd : ωB.Nondegenerate :=
    nondegenerate_of_isAlt (fun X ↦ by simp [ωB]; ring) fun X hX ↦ by
      have h0 : c 0 X = 0 := by simpa [ωB, c] using hX (centralGen θ)
      have h1 : c 1 X = 0 := by simpa [ωB, c] using hX (centralInl θ (heisenbergZ ℝ))
      have h2 : c 2 X = 0 := by
        have h := hX (centralInl θ (heisenbergY ℝ)); simp [ωB, c] at h; linarith
      have h3 : centralDual θ X = 0 := by
        have h := hX (centralInl θ (heisenbergX ℝ)); simp [ωB, c] at h; linarith
      refine centralExt_ext ?_ (h3.trans (map_zero (centralDual θ)).symm)
      rw [hDecomp (ofTwoCocycle.proj θ X), show hCoord 0 (ofTwoCocycle.proj θ X) = 0 from h0,
        show hCoord 1 (ofTwoCocycle.proj θ X) = 0 from h1,
        show hCoord 2 (ofTwoCocycle.proj θ X) = 0 from h2]; simp
  let K : KahlerStructure (CentralExt θ) := {
    J := hCenJ θ, ω := ⟨ωB, fun X ↦ by simp [ωB]; ring, hω_nd⟩,
    closed := BilinForm.isLieTwoCocycle_iff.mpr fun X Y Z ↦ by
      have ht (U V W : CentralExt θ) :
          ωB ⁅U, V⁆ W = (c 0 U * c 1 V - c 1 U * c 0 V) * c 1 W := by
        rw [hc_br U V, map_smul, LinearMap.smul_apply, smul_eq_mul]; congr 1; simp [ωB, c]
      change ωB ⁅X, Y⁆ Z + ωB ⁅Y, Z⁆ X + ωB ⁅Z, X⁆ Y = 0
      rw [ht X Y Z, ht Y Z X, ht Z X Y]; ring,
    invariant := (SymplecticForm.invariant_iff _ _).mpr fun X Y ↦ by
      have hx := hCenJ_coords θ X; have hy := hCenJ_coords θ Y
      change ωB (hCenJ θ X) (hCenJ θ Y) = ωB X Y
      simp only [ωB, LinearMap.sub_apply, LinearMap.add_apply, wedgeDual_apply]; dsimp only [c]
      rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]; ring,
    integrable := hCenJ_nij θ (centralInl θ (heisenbergZ ℝ))
      (by dsimp only [c] at hc_br; exact hc_br) }
  refine ⟨K, (hCenJ_props θ).1, (hCenJ_props θ).2.1, (hCenJ_props θ).2.2, fun x hx y hy ↦ ?_⟩
  have hk (u) (hu : u ∈ LinearMap.ker S.η) : c 2 (centralInl θ u) = 0 := by
    simpa [c, hExtC, hCoord, ← heisenbergSasakianStructure_η_apply] using LinearMap.mem_ker.mp hu
  change ωB (centralInl θ x) (centralInl θ y) = (-dOneForm S.η) x y
  simp [ωB, c, hk x hx, hk y hy, dOneForm_apply, hLieCoords, S]
/-- Refutation of `N_J = 0 → θ = 0` from the proof of Prop 2.5 (`main.tex:606-618`):
on `TauCeti.heisenberg ℝ`, the nonzero cocycle `θ = -dα` admits `J` extending `Φ`,
`J ξ = z`, `J z = -ξ` with `nijenhuis J = 0`. -/
theorem exists_nonzero_cocycle_integrable_centralExt :
    let S := heisenbergSasakianStructure
    let θ := scalarTwoCocycle S.η.kirillovForm S.η.isAlt_kirillovForm
      (isLieTwoCocycle_kirillovForm S.η)
    θ ≠ 0 ∧ ∃ J : AlmostComplexStructure (CentralExt θ),
      (∀ x ∈ LinearMap.ker S.η, J (centralInl θ x) = centralInl θ (S.φ x)) ∧
      J (centralInl θ S.ξ) = centralGen θ ∧
      J (centralGen θ) = -centralInl θ S.ξ ∧ nijenhuis J = 0 := by
  intro S θ
  have hθ_ap (u v : heisenberg ℝ) : TrivialLieModule.equiv ℝ (heisenberg ℝ) ℝ
      ((θ : twoCochain ℝ (heisenberg ℝ) (TrivialLieModule ℝ (heisenberg ℝ) ℝ)) u v) =
      hCoord 2 ⁅u, v⁆ := by simp [θ, S, heisenbergSasakianStructure, hAC]
  have hθ0 : θ ≠ 0 := fun h0 ↦ by
    have h1 : TrivialLieModule.equiv ℝ (heisenberg ℝ) ℝ ((θ : twoCochain ℝ (heisenberg ℝ)
        (TrivialLieModule ℝ (heisenberg ℝ) ℝ)) (heisenbergX ℝ) (heisenbergY ℝ)) = 0 := by
      rw [h0]; rfl
    simp [hθ_ap, lie_heisenbergX_heisenbergY] at h1
  exact ⟨hθ0, hCenJ θ, (hCenJ_props θ).1, (hCenJ_props θ).2.1, (hCenJ_props θ).2.2,
    hCenJ_nij θ (centralInl θ (heisenbergZ ℝ) + centralGen θ)
      fun X Y ↦ by simpa using hExt_lie θ 1 (fun u v ↦ by simpa using hθ_ap u v) X Y⟩
end PropTwoFive

/-! ### 4. Proposition 2.6 and Counterexamples (`main.tex:633-666`) -/

section PropTwoSix
variable {h : Type*} [LieRing h] [LieAlgebra ℝ h]
section DoubleExtAC
variable (ω : SymplecticForm h) (hω : ω.toBilinForm.IsLieTwoCocycle)
  (J : AlmostComplexStructure h)
  (D : LieDerivation ℝ (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))
    (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω)))
include ω hω J D
/-- Almost complex structure `J̄` on `DoubleExt c D` extending `J` on `h` with
`J̄ ξ = D` and `J̄ D = -ξ` (`main.tex:643-648`). -/
def doubleExtAlmostComplex :
    AlmostComplexStructure (DoubleExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω) D) :=
  let c := scalarTwoCocycle ω.toBilinForm ω.isAlt hω
  let m : DoubleExt c D →ₗ[ℝ] DoubleExt c D :=
    ((derivInl D).toLinearMap.comp ((centralInl c).comp
      (J.toLinearMap.comp (ofTwoCocycle.proj c).toLinearMap))).comp (derivProj D) +
    ((centralDual c).comp (derivProj D)).smulRight (derivGen D) -
    (derivDual D).smulRight (derivInl D (centralGen c))
  have hm_x (x : h) : m (derivInl D (centralInl c x)) = derivInl D (centralInl c (J x)) := by
    simp [m]
  have hm_z : m (derivInl D (centralGen c)) = derivGen D := by simp [m]
  have hm_d : m (derivGen D) = -derivInl D (centralGen c) := by simp [m]
  ⟨m, derivExt_hom_ext (fun v ↦ by
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, centralExt_decomp c v]
    simp only [map_add, map_smul, map_neg, hm_x, hm_z, hm_d, AlmostComplexStructure.apply_apply]
    module) (by simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
      hm_d, map_neg, hm_z])⟩
@[simp] theorem doubleExtAlmostComplex_derivInl_centralInl (x : h) :
    doubleExtAlmostComplex ω hω J D
      (derivInl D (centralInl (scalarTwoCocycle ω.toBilinForm ω.isAlt hω) x)) =
      derivInl D (centralInl (scalarTwoCocycle ω.toBilinForm ω.isAlt hω) (J x)) := by
  simp [doubleExtAlmostComplex]
@[simp] theorem doubleExtAlmostComplex_derivInl_centralGen :
    doubleExtAlmostComplex ω hω J D
      (derivInl D (centralGen (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))) = derivGen D := by
  simp [doubleExtAlmostComplex]
@[simp] theorem doubleExtAlmostComplex_derivGen :
    doubleExtAlmostComplex ω hω J D (derivGen D) =
      -derivInl D (centralGen (scalarTwoCocycle ω.toBilinForm ω.isAlt hω)) := by
  simp [doubleExtAlmostComplex]
/-- **Proposition 2.6 (exact repaired characterization, `main.tex:652-656`)**:
when `nijenhuis J = 0`, `nijenhuis (doubleExtAlmostComplex ω hω J D) = 0` iff BOTH
`ω.Invariant J` AND `∀ x : h, Jbar (derivInl D (D (centralInl c x))) =
derivInl D (D (centralInl c (J x)))` (`D (centralGen c) = 0` is not needed). -/
theorem nijenhuis_doubleExt_eq_zero_iff_invariant_and_comm (hJ : nijenhuis J = 0) :
    let c := scalarTwoCocycle ω.toBilinForm ω.isAlt hω
    let Jbar := doubleExtAlmostComplex ω hω J D
    nijenhuis Jbar = 0 ↔ ω.Invariant J ∧ ∀ x : h,
      Jbar (derivInl D (D (centralInl c x))) = derivInl D (D (centralInl c (J x))) := by
  intro c Jbar; let ι : h → DoubleExt c D := fun x ↦ derivInl D (centralInl c x)
  let ξbar : DoubleExt c D := derivInl D (centralGen c); let Dbar : DoubleExt c D := derivGen D
  have hN_xy x y : nijenhuis Jbar (ι x) (ι y) =
      (ω (J x) (J y) - ω x y) • ξbar - (ω (J x) y + ω x (J y)) • Dbar := by
    have hNJ := congrArg (fun z ↦ derivInl D (centralInl c z))
      (LinearMap.congr_fun (LinearMap.congr_fun hJ x) y)
    simp only [nijenhuis_apply, LinearMap.zero_apply, map_sub, map_zero] at hNJ
    simp only [nijenhuis_apply, ι, ξbar, Dbar, Jbar, c,
      doubleExtAlmostComplex_derivInl_centralInl, doubleExtAlmostComplex_derivInl_centralGen,
      lie_derivInl_derivInl, lie_centralInl, equiv_scalarTwoCocycle_apply, map_add, map_smul]
    rw [← sub_eq_zero, ← hNJ]; module
  have hN_xξ x : nijenhuis Jbar (ι x) ξbar =
      Jbar (derivInl D (D (centralInl c x))) - derivInl D (D (centralInl c (J x))) := by
    simp only [nijenhuis_apply, ι, ξbar, Jbar, c, doubleExtAlmostComplex_derivInl_centralInl,
      doubleExtAlmostComplex_derivInl_centralGen, lie_derivInl_derivGen, lie_derivInl_derivInl,
      lie_centralGen_right, map_zero, map_neg, sub_zero, sub_neg_eq_add]; abel
  refine ⟨fun hN0 ↦ ⟨(ω.invariant_iff J).mpr fun x y ↦ ?_, fun x ↦ ?_⟩, fun ⟨hinv, hcomm⟩ ↦ ?_⟩
  · have h0 : nijenhuis Jbar (ι x) (ι y) = 0 := LinearMap.congr_fun (LinearMap.congr_fun hN0 _) _
    rw [hN_xy] at h0; have hd := congrArg (fun v ↦ centralDual c (derivProj D v)) h0
    simp only [map_sub, map_smul, ξbar, Dbar, derivProj_derivInl, derivProj_derivGen,
      centralDual_centralGen, map_zero, smul_eq_mul, mul_one, mul_zero, sub_zero] at hd
    exact sub_eq_zero.mp hd
  · exact sub_eq_zero.mp (hN_xξ x ▸ LinearMap.congr_fun (LinearMap.congr_fun hN0 (ι x)) ξbar)
  · have hxy x y : nijenhuis Jbar (ι x) (ι y) = 0 := by
      rw [hN_xy, hinv.apply x y, hinv.apply_add_apply_eq_zero x y]; simp
    have hxξ x : nijenhuis Jbar (ι x) ξbar = 0 := by rw [hN_xξ, hcomm x, sub_self]
    have hxD x : nijenhuis Jbar (ι x) Dbar = 0 := by
      have h1 := congrArg Jbar (hcomm x); rw [AlmostComplexStructure.apply_apply] at h1
      simp only [nijenhuis_apply, ι, Dbar, Jbar, c, doubleExtAlmostComplex_derivInl_centralInl,
        doubleExtAlmostComplex_derivGen, lie_neg, lie_derivInl_derivInl, lie_centralGen_right,
        map_zero, neg_zero, lie_derivInl_derivGen, map_neg, sub_neg_eq_add]; rw [← h1]; abel
    have hN_ξD : nijenhuis Jbar ξbar Dbar = 0 := by
      simp only [nijenhuis_apply, ξbar, Dbar, Jbar, c, doubleExtAlmostComplex_derivInl_centralGen,
        doubleExtAlmostComplex_derivGen, lie_neg, lie_self, map_zero, sub_zero, neg_zero]
      rw [← lie_skew (derivInl D (centralGen c)) (derivGen D)]; abel
    have hsw {u v} (h0 : nijenhuis Jbar u v = 0) : nijenhuis Jbar v u = 0 := by
      rw [nijenhuis_swap, h0, neg_zero]
    dsimp only [ι, ξbar, Dbar] at hxy hxξ hxD hN_ξD
    refine LinearMap.ext fun U ↦ LinearMap.ext fun V ↦ ?_
    rw [derivExt_decomp D U, centralExt_decomp c (derivProj D U), derivExt_decomp D V,
      centralExt_decomp c (derivProj D V)]
    simp only [LinearMap.zero_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hxy, hxξ, hxD, hN_ξD, hsw (hxξ _), hsw (hxD _), hsw hN_ξD, nijenhuis_self, smul_zero,
      add_zero]
end DoubleExtAC
/-- **Proposition 2.6 (`main.tex:652-656`, `Prop:NJ=0`, assuming `ω.Invariant J`)**. -/
theorem nijenhuis_doubleExt_eq_zero_iff (ω : SymplecticForm h)
    (hω : ω.toBilinForm.IsLieTwoCocycle) (J : AlmostComplexStructure h)
    (hinv : ω.Invariant J) (hJ : nijenhuis J = 0)
    (D : LieDerivation ℝ (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))
      (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))) :
    let c := scalarTwoCocycle ω.toBilinForm ω.isAlt hω
    let Jbar := doubleExtAlmostComplex ω hω J D
    nijenhuis Jbar = 0 ↔
      ∀ x : h, Jbar (derivInl D (D (centralInl c x))) = derivInl D (D (centralInl c (J x))) := by
  simpa [hinv] using nijenhuis_doubleExt_eq_zero_iff_invariant_and_comm ω hω J D hJ
section DimTwoAndFourWitnesses
attribute [local instance 100] LieRing.ofAssociativeRing
private def stdBasis (n : ℕ) (j : Fin n) : Fin n → ℝ := fun i ↦ if i = j then 1 else 0
private theorem bracket_fin_fun_eq_zero {n : ℕ} (a b : Fin n → ℝ) : ⁅a, b⁆ = 0 := by
  ext _; simp [LieRing.of_associative_ring_bracket, mul_comm]
private theorem nijenhuis_fin_fun_eq_zero {n : ℕ} (J : AlmostComplexStructure (Fin n → ℝ)) :
    nijenhuis J = 0 :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [nijenhuis_apply, bracket_fin_fun_eq_zero]
private theorem isLieTwoCocycle_fin_fun {n : ℕ} (B : BilinForm ℝ (Fin n → ℝ)) :
    B.IsLieTwoCocycle :=
  BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by simp [bracket_fin_fun_eq_zero]
/-- **Counterexample 1 to unqualified Proposition 2.6**: on 4D abelian `Fin 4 → ℝ`,
with `ω = e¹ ∧ e³ - e² ∧ e⁴` and standard `J`, `nijenhuis J = 0` and `D = 0` satisfies
`J̄ (D x) = D (J x)` trivially, yet `¬ ω.Invariant J` and `nijenhuis J̄ ≠ 0`. -/
theorem exists_doubleExt_not_invariant_nijenhuis_ne_zero :
    ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℝ h),
      finrank ℝ h = 4 ∧ IsLieAbelian h ∧
      ∃ (ω : SymplecticForm h) (hω : ω.toBilinForm.IsLieTwoCocycle)
        (J : AlmostComplexStructure h)
        (D : LieDerivation ℝ (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))
          (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))),
        nijenhuis J = 0 ∧ ¬ ω.Invariant J ∧
        (∀ x : h, doubleExtAlmostComplex ω hω J D
            (derivInl D (D (centralInl (scalarTwoCocycle ω.toBilinForm ω.isAlt hω) x))) =
          derivInl D (D (centralInl (scalarTwoCocycle ω.toBilinForm ω.isAlt hω) (J x)))) ∧
        nijenhuis (doubleExtAlmostComplex ω hω J D) ≠ 0 := by
  let ω : SymplecticForm (Fin 4 → ℝ) := ⟨wedgeDual (LinearMap.proj 0) (LinearMap.proj 2) -
    wedgeDual (LinearMap.proj 1) (LinearMap.proj 3), fun _ ↦ by simp; ring,
    nondegenerate_of_isAlt (fun _ ↦ by simp; ring) fun _ ha ↦ by
      funext i; fin_cases i <;> [have h := ha (stdBasis 4 2); have h := ha (stdBasis 4 3);
        have h := ha (stdBasis 4 0); have h := ha (stdBasis 4 1)] <;> simpa [stdBasis] using h⟩
  let J : AlmostComplexStructure (Fin 4 → ℝ) :=
    ⟨(LinearMap.proj 0).smulRight (stdBasis 4 1) - (LinearMap.proj 1).smulRight (stdBasis 4 0) +
      (LinearMap.proj 2).smulRight (stdBasis 4 3) - (LinearMap.proj 3).smulRight (stdBasis 4 2),
      LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [stdBasis]⟩
  have hninv : ¬ ω.Invariant J := fun hinv ↦ by
    have h0 := hinv.apply (stdBasis 4 0) (stdBasis 4 2); simp [ω, J, stdBasis] at h0; linarith
  let hω := isLieTwoCocycle_fin_fun ω.toBilinForm
  let D : LieDerivation ℝ (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))
    (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω)) := 0
  refine ⟨Fin 4 → ℝ, inferInstance, inferInstance, Module.finrank_fin_fun ℝ,
    ⟨bracket_fin_fun_eq_zero⟩, ω, hω, J, D, nijenhuis_fin_fun_eq_zero J, hninv,
    fun _ ↦ by dsimp only [D]; simp only [LieDerivation.zero_apply, map_zero],
    fun hN0 ↦ hninv ((nijenhuis_doubleExt_eq_zero_iff_invariant_and_comm
      ω hω J D (nijenhuis_fin_fun_eq_zero J)).mp hN0).1⟩
/-- **Sharpness witness for Proposition 2.6**: `D (centralGen c) = 0` is NOT needed for
`nijenhuis J̄ = 0`. On 2D abelian `Fin 2 → ℝ`, `D(x, t) = (x, 2t)` satisfies
`D (centralGen c) ≠ 0` and `nijenhuis J̄ = 0`. -/
theorem exists_doubleExt_deriv_centralGen_ne_zero_nijenhuis_eq_zero :
    ∃ (h : Type) (_ : LieRing h) (_ : LieAlgebra ℝ h),
      finrank ℝ h = 2 ∧ IsLieAbelian h ∧
      ∃ (ω : SymplecticForm h) (hω : ω.toBilinForm.IsLieTwoCocycle)
        (J : AlmostComplexStructure h)
        (D : LieDerivation ℝ (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))
          (CentralExt (scalarTwoCocycle ω.toBilinForm ω.isAlt hω))),
        D (centralGen (scalarTwoCocycle ω.toBilinForm ω.isAlt hω)) ≠ 0 ∧
        ω.Invariant J ∧ nijenhuis J = 0 ∧
        nijenhuis (doubleExtAlmostComplex ω hω J D) = 0 := by
  let ω : SymplecticForm (Fin 2 → ℝ) := ⟨wedgeDual (LinearMap.proj 0) (LinearMap.proj 1),
    fun _ ↦ by simp; ring, nondegenerate_of_isAlt (fun _ ↦ by simp; ring) fun _ ha ↦ by
      funext i; fin_cases i <;> [have h := ha (stdBasis 2 1); have h := ha (stdBasis 2 0)] <;>
        simpa [stdBasis] using h⟩
  let J : AlmostComplexStructure (Fin 2 → ℝ) :=
    ⟨(LinearMap.proj 0).smulRight (stdBasis 2 1) - (LinearMap.proj 1).smulRight (stdBasis 2 0),
      LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [stdBasis]⟩
  have hinv : ω.Invariant J := (ω.invariant_iff J).mpr fun a b ↦ by simp [ω, J, stdBasis]
  let hω := isLieTwoCocycle_fin_fun ω.toBilinForm
  let c := scalarTwoCocycle ω.toBilinForm ω.isAlt hω
  have hc_apply (x y : Fin 2 → ℝ) : TrivialLieModule.equiv ℝ (Fin 2 → ℝ) ℝ
      ((c : twoCochain ℝ (Fin 2 → ℝ) (TrivialLieModule ℝ (Fin 2 → ℝ) ℝ)) x y) = ω x y :=
    equiv_scalarTwoCocycle_apply _ _ _ x y
  let Dm : CentralExt c →ₗ[ℝ] CentralExt c :=
    (centralInl c).comp (ofTwoCocycle.proj c).toLinearMap +
      ((2 : ℝ) • centralDual c).smulRight (centralGen c)
  have hDm_inl (y) : Dm (centralInl c y) = centralInl c y := by simp [Dm]
  have hDm_gen : Dm (centralGen c) = (2 : ℝ) • centralGen c := by simp [Dm, smul_eq_mul]
  let D : LieDerivation ℝ (CentralExt c) (CentralExt c) := ⟨Dm, fun u v ↦ by
    rw [centralExt_decomp c u, centralExt_decomp c v]
    simp only [map_add, map_smul, hDm_inl, hDm_gen, add_lie, lie_add, smul_lie, lie_smul,
      lie_centralGen_left, lie_centralGen_right, lie_centralInl, hc_apply,
      bracket_fin_fun_eq_zero, map_zero, smul_zero, add_zero, zero_add]
    rw [← ω.isAlt.neg_eq (ofTwoCocycle.proj c u) (ofTwoCocycle.proj c v)]; module⟩
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, Module.finrank_fin_fun ℝ,
    ⟨bracket_fin_fun_eq_zero⟩, ω, hω, J, D, ?_, hinv, nijenhuis_fin_fun_eq_zero J,
    (nijenhuis_doubleExt_eq_zero_iff ω hω J hinv (nijenhuis_fin_fun_eq_zero J) D).mpr fun x ↦ ?_⟩
  · rw [show D (centralGen c) = (2 : ℝ) • centralGen c from hDm_gen, centralGen_def]
    exact smul_ne_zero two_ne_zero (ofTwoCocycle.centralElement_ne_zero c)
  · rw [show D (centralInl c (J x)) = centralInl c (J x) from hDm_inl _,
      show D (centralInl c x) = centralInl c x from hDm_inl _,
      doubleExtAlmostComplex_derivInl_centralInl]
end DimTwoAndFourWitnesses
end PropTwoSix
end Papers.arxiv_2408_11236
