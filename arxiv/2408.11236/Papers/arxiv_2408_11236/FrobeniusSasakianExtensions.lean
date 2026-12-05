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

public import PaperLib.Geometry.Lie.BiInvariant
public import Mathlib.Algebra.Lie.Prod
public import Papers.arxiv_2408_11236.Defs
public import TauCeti.Algebra.Lie.AffineLine

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extensions of Frobenius-Kähler and Sasakian Lie Algebras

Formalization of §4 (`main.tex:1150-1367`) & `ker traceAd` (`main.tex:326-331`) of
`arXiv:2408.11236` (standard Lean axioms): §4.1 Thm 4.1 (`DerivExt D`) & `main.tex:1203`
counterexamples; §4.2 Thm 4.2, Cor 4.3 (`DoubleExt`), Thm 4.4–Cor 4.6 (`ker traceAd`).
-/

public section

namespace Papers.arxiv_2408_11236

open LieAlgebra LinearMap TauCeti
open Module (Dual finrank)

/-! ### 1. From Frobenius-Kähler to Sasakian Lie Algebras (§4.1, Theorem 4.1) -/

section FKtoSasaki

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Contact $1$-form $\bar{\alpha} = \alpha + \xi^*$ on `DerivExt D` (`main.tex:1198`). -/
def frobeniusKahlerDerivForm (D : LieDerivation ℝ L L) (α : Dual ℝ L) : Dual ℝ (DerivExt D) :=
  liftDualDeriv D α + derivDual D
theorem frobeniusKahlerDerivForm_def (D : LieDerivation ℝ L L) (α : Dual ℝ L) :
    frobeniusKahlerDerivForm D α = liftDualDeriv D α + derivDual D := by rfl
@[simp] theorem frobeniusKahlerDerivForm_derivInl (D : LieDerivation ℝ L L) (α : Dual ℝ L)
    (x : L) : frobeniusKahlerDerivForm D α (derivInl D x) = α x := by
  simp [frobeniusKahlerDerivForm_def]
@[simp] theorem frobeniusKahlerDerivForm_derivGen (D : LieDerivation ℝ L L) (α : Dual ℝ L) :
    frobeniusKahlerDerivForm D α (derivGen D) = 1 := by simp [frobeniusKahlerDerivForm_def]

/-- Repaired endomorphism `Φ(x) = J(x) - α(J(x)) ξ`, `Φ(ξ) = 0` (`main.tex:1203` sign repair). -/
def frobeniusKahlerDerivPhi (F : FrobeniusKahlerStructure L) (D : LieDerivation ℝ L L) :
    DerivExt D →ₗ[ℝ] DerivExt D := ((derivInl D).toLinearMap.comp F.J.toLinearMap -
  (F.α.comp F.J.toLinearMap).smulRight (derivGen D)).comp (derivProj D)
theorem frobeniusKahlerDerivPhi_def (F : FrobeniusKahlerStructure L) (D : LieDerivation ℝ L L) :
    frobeniusKahlerDerivPhi F D = ((derivInl D).toLinearMap.comp F.J.toLinearMap -
      (F.α.comp F.J.toLinearMap).smulRight (derivGen D)).comp (derivProj D) := by rfl
@[simp] theorem frobeniusKahlerDerivPhi_derivInl (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) (x : L) : frobeniusKahlerDerivPhi F D (derivInl D x) =
      derivInl D (F.J x) - F.α (F.J x) • derivGen D := by simp [frobeniusKahlerDerivPhi_def]
@[simp] theorem frobeniusKahlerDerivPhi_derivGen (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) : frobeniusKahlerDerivPhi F D (derivGen D) = 0 := by
  simp [frobeniusKahlerDerivPhi_def]

private theorem fkDerivForm_bracket (D : LieDerivation ℝ L L) {α : Dual ℝ L}
    (hαD : α.comp D.toLinearMap = 0) (x y : L) (s t : ℝ) : frobeniusKahlerDerivForm D α
      ⁅derivInl D x + s • derivGen D, derivInl D y + t • derivGen D⁆ = α ⁅x, y⁆ := by
  have h0 (z : L) : α (D z) = 0 := LinearMap.congr_fun hαD z
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl, lie_derivGen_derivInl,
    lie_derivInl_derivGen, lie_derivGen_self, smul_zero, add_zero, map_add, map_neg, map_smul,
    frobeniusKahlerDerivForm_derivInl, h0, neg_zero, smul_eq_mul, mul_zero]

/-- **Theorem 4.1** (`FKtoSasaki`, `main.tex:1186-1194`). -/
def sasakianOfFrobeniusKahlerDeriv (F : FrobeniusKahlerStructure L) (D : LieDerivation ℝ L L)
    (hαD : F.α.comp D.toLinearMap = 0)
    (hDJ : D.toLinearMap.comp F.J.toLinearMap = F.J.toLinearMap.comp D.toLinearMap) :
    SasakianStructure (DerivExt D) where
  φ := frobeniusKahlerDerivPhi F D
  ξ := derivGen D
  η := frobeniusKahlerDerivForm D F.α
  η_ξ := frobeniusKahlerDerivForm_derivGen D F.α
  φ_apply_φ v := by
    rw [derivExt_decomp D v]; simp only [map_add, map_smul, frobeniusKahlerDerivPhi_derivInl,
      frobeniusKahlerDerivPhi_derivGen, smul_zero, add_zero, map_sub, map_neg, neg_smul,
      sub_neg_eq_add, AlmostComplexStructure.apply_apply, frobeniusKahlerDerivForm_derivInl,
      frobeniusKahlerDerivForm_derivGen, smul_eq_mul, mul_one, add_smul]; abel
  isContact := (isContactLieForm_iff _).mpr ⟨fun h0 ↦ one_ne_zero
    ((frobeniusKahlerDerivForm_derivGen D F.α).symm.trans (by rw [h0]; rfl)), fun v hv hvw ↦ by
      have hv_eq := derivExt_decomp D v
      have hs : derivDual D v = -F.α (derivProj D v) := by
        rw [hv_eq] at hv; simp only [map_add, map_smul, frobeniusKahlerDerivForm_derivInl,
          frobeniusKahlerDerivForm_derivGen, smul_eq_mul, mul_one] at hv; linarith
      have hker : derivProj D v = 0 := by
        rw [← Submodule.mem_bot (R := ℝ), ← F.frobenius.ker_eq_bot, LinearMap.mem_ker]; ext y
        have hbr := hvw (derivInl D y + (-F.α y) • derivGen D) (by
          simp only [map_add, map_smul, frobeniusKahlerDerivForm_derivInl,
            frobeniusKahlerDerivForm_derivGen, smul_eq_mul, mul_one, add_neg_cancel])
        rw [hv_eq, fkDerivForm_bracket D hαD _ y _ (-F.α y)] at hbr
        simpa [Dual.kirillovForm_apply] using hbr
      rw [hv_eq, hs, hker, map_zero, map_zero, neg_zero, zero_smul, add_zero]⟩
  lie_ξ v := by rw [derivExt_decomp D v]; simpa using fkDerivForm_bracket D hαD 0 _ 1 _
  kirillov_φ u v := by
    rw [derivExt_decomp D u, derivExt_decomp D v]; simp only [map_add, map_smul,
      frobeniusKahlerDerivPhi_derivInl, frobeniusKahlerDerivPhi_derivGen, smul_zero, add_zero,
      sub_eq_add_neg, ← neg_smul, fkDerivForm_bracket D hαD]; exact F.invariant _ _
  normal u v := by
    let Φ := frobeniusKahlerDerivPhi F D; let αb := frobeniusKahlerDerivForm D F.α
    let x := derivProj D u; let y := derivProj D v
    have hD (z : L) : F.α (D z) = 0 := LinearMap.congr_fun hαD z
    have hDJ' (z : L) : D (F.J z) = F.J (D z) := LinearMap.congr_fun hDJ z
    have hαJD (z : L) : F.α (F.J (D z)) = 0 := by rw [← hDJ', hD]
    have hN0 := LinearMap.congr_fun (LinearMap.congr_fun F.integrable x) y
    rw [LinearMap.zero_apply, LinearMap.zero_apply, nijenhuis_apply] at hN0
    have hN : F.α (F.J ⁅F.J x, y⁆) + F.α (F.J ⁅x, F.J y⁆) = 0 := by
      have h := congrArg F.α hN0; simp only [map_sub, map_zero, F.invariant x y] at h; linarith
    change nijenhuisTorsion (lieBracket ℝ (DerivExt D)) Φ u v = (-dOneForm αb u v) • derivGen D
    rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg]; simp only [lieBracket_apply]
    conv_lhs => rw [derivExt_decomp D u, derivExt_decomp D v]
    conv_rhs => rw [derivExt_decomp D u, derivExt_decomp D v]
    simp only [Φ, αb, frobeniusKahlerDerivPhi_derivInl, frobeniusKahlerDerivPhi_derivGen,
      frobeniusKahlerDerivForm_derivInl, add_lie, lie_add, sub_lie, lie_sub, smul_lie, lie_smul,
      lie_derivInl_derivInl, lie_derivGen_derivInl, lie_derivInl_derivGen, lie_derivGen_self,
      map_add, map_sub, map_neg, map_smul, hDJ', hαJD, hD, AlmostComplexStructure.apply_apply,
      smul_zero, zero_smul, sub_zero, add_zero, neg_zero, neg_neg, neg_smul, smul_neg,
      sub_neg_eq_add]
    rw [← sub_eq_zero]
    calc _ = derivInl D (⁅F.J x, F.J y⁆ - ⁅x, y⁆ - F.J ⁅F.J x, y⁆ - F.J ⁅x, F.J y⁆) +
          (F.α (F.J ⁅F.J x, y⁆) + F.α (F.J ⁅x, F.J y⁆)) • derivGen D := by
            simp only [map_sub]; module
      _ = 0 := by rw [hN0, hN, map_zero, zero_smul, add_zero]
@[simp] theorem sasakianOfFrobeniusKahlerDeriv_φ (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) (hαD : F.α.comp D.toLinearMap = 0) (hDJ : D.toLinearMap.comp
      F.J.toLinearMap = F.J.toLinearMap.comp D.toLinearMap) :
    (sasakianOfFrobeniusKahlerDeriv F D hαD hDJ).φ = frobeniusKahlerDerivPhi F D := by rfl
@[simp] theorem sasakianOfFrobeniusKahlerDeriv_ξ (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) (hαD : F.α.comp D.toLinearMap = 0) (hDJ : D.toLinearMap.comp
      F.J.toLinearMap = F.J.toLinearMap.comp D.toLinearMap) :
    (sasakianOfFrobeniusKahlerDeriv F D hαD hDJ).ξ = derivGen D := by rfl
@[simp] theorem sasakianOfFrobeniusKahlerDeriv_η (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) (hαD : F.α.comp D.toLinearMap = 0) (hDJ : D.toLinearMap.comp
      F.J.toLinearMap = F.J.toLinearMap.comp D.toLinearMap) :
    (sasakianOfFrobeniusKahlerDeriv F D hαD hDJ).η = frobeniusKahlerDerivForm D F.α := by rfl

/-- **Theorem 4.1** (`FKtoSasaki`, `main.tex:1186-1194`) as an existence witness. -/
theorem fkToSasaki (F : FrobeniusKahlerStructure L) (D : LieDerivation ℝ L L)
    (hαD : F.α.comp D.toLinearMap = 0) (hDJ : D.toLinearMap.comp F.J.toLinearMap =
      F.J.toLinearMap.comp D.toLinearMap) : ∃ S : SasakianStructure (DerivExt D), S.ξ = derivGen D
      ∧ S.η = frobeniusKahlerDerivForm D F.α ∧ S.φ = frobeniusKahlerDerivPhi F D :=
  ⟨sasakianOfFrobeniusKahlerDeriv F D hαD hDJ, rfl, rfl, rfl⟩

/-- Uncorrected proof formula $\Phi_{\mathrm{paper}}$ (`main.tex:1203`). -/
def frobeniusKahlerDerivPhiPaper (F : FrobeniusKahlerStructure L) (D : LieDerivation ℝ L L) :
    DerivExt D →ₗ[ℝ] DerivExt D := ((derivInl D).toLinearMap.comp F.J.toLinearMap +
  F.α.smulRight (derivGen D)).comp (derivProj D)
theorem frobeniusKahlerDerivPhiPaper_def (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) : frobeniusKahlerDerivPhiPaper F D = ((derivInl D).toLinearMap.comp
      F.J.toLinearMap + F.α.smulRight (derivGen D)).comp (derivProj D) := by rfl
@[simp] theorem frobeniusKahlerDerivPhiPaper_derivInl (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) (x : L) : frobeniusKahlerDerivPhiPaper F D (derivInl D x) =
      derivInl D (F.J x) + F.α x • derivGen D := by simp [frobeniusKahlerDerivPhiPaper_def]
@[simp] theorem frobeniusKahlerDerivPhiPaper_derivGen (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) : frobeniusKahlerDerivPhiPaper F D (derivGen D) = 0 := by
  simp [frobeniusKahlerDerivPhiPaper_def]

private theorem fk_false_of_alpha_J [Nontrivial L] (F : FrobeniusKahlerStructure L) {c : ℝ}
    (hc : c = 1 ∨ c = -1) (h : ∀ x : L, F.α (F.J x) = c * F.α x) : False :=
  F.frobenius.ne_zero (LinearMap.ext fun x ↦ by
    have h2 := h (F.J x); rw [AlmostComplexStructure.apply_apply, map_neg, h x] at h2
    rcases hc with rfl | rfl <;> (rw [LinearMap.zero_apply]; linarith))

/-- **Counterexample (1)** (`main.tex:1203`): `Φ_paper` fails `Φ^2 = -Id + ᾱ ⊗ ξ`. -/
theorem frobeniusKahlerDerivPhiPaper_not_sq [Nontrivial L] (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) : ¬ ∀ v : DerivExt D, frobeniusKahlerDerivPhiPaper F D
      (frobeniusKahlerDerivPhiPaper F D v) = -v + frobeniusKahlerDerivForm D F.α v • derivGen D :=
  fun hsq ↦ fk_false_of_alpha_J F (Or.inl rfl) fun x ↦ by
    have h1 := congrArg (derivDual D) (hsq (derivInl D x))
    simp only [map_add, map_smul, frobeniusKahlerDerivPhiPaper_derivInl,
      frobeniusKahlerDerivPhiPaper_derivGen, smul_zero, add_zero, derivDual_derivInl,
      derivDual_derivGen, smul_eq_mul, mul_one, zero_add, map_neg,
      frobeniusKahlerDerivForm_derivInl, neg_zero] at h1; linarith

/-- **Proof-formula counterexample (2)** (`main.tex:1203`): `Φ_paper` fails `ᾱ ∘ Φ = 0`. -/
theorem frobeniusKahlerDerivPhiPaper_not_comp_eta [Nontrivial L] (F : FrobeniusKahlerStructure L)
    (D : LieDerivation ℝ L L) : (frobeniusKahlerDerivForm D F.α).comp
      (frobeniusKahlerDerivPhiPaper F D) ≠ 0 := fun hcomp ↦
  fk_false_of_alpha_J F (Or.inr rfl) fun x ↦ by
    have h1 := LinearMap.congr_fun hcomp (derivInl D x)
    simp only [LinearMap.comp_apply, frobeniusKahlerDerivPhiPaper_derivInl, map_add, map_smul,
      frobeniusKahlerDerivForm_derivInl, frobeniusKahlerDerivForm_derivGen, smul_eq_mul, mul_one,
      LinearMap.zero_apply] at h1; linarith

end FKtoSasaki

/-! ### 2. From Sasakian to Frobenius-Kähler Lie Algebras (§4.2, Theorem 4.2 & Corollary 4.3) -/

section SasakiToFK

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- A derivation `D` with `S.η ∘ D = S.η` fixes `S.ξ` (`main.tex:1312`). -/
theorem deriv_reeb_eq_reeb (S : SasakianStructure L) {D : LieDerivation ℝ L L}
    (hηD : S.η.comp D.toLinearMap = S.η) : D S.ξ = S.ξ := by
  have hηD' (x : L) : S.η (D x) = S.η x := LinearMap.congr_fun hηD x
  refine sub_eq_zero.mp (((isContactLieForm_iff S.η).mp S.isContact).2 (D S.ξ - S.ξ)
    (by rw [map_sub, hηD', S.η_ξ, sub_self]) fun w _ ↦ ?_)
  have hder : ⁅D S.ξ, w⁆ = D ⁅S.ξ, w⁆ - ⁅S.ξ, D w⁆ := by rw [D.apply_lie_eq_add S.ξ w]; abel
  rw [sub_lie, map_sub, hder, map_sub, hηD', S.lie_ξ_left, S.lie_ξ_left, sub_zero, sub_self]

/-- Complex structure $J$ on `DerivExt D` from Theorem 4.2 (`main.tex:1261-1262`). -/
def sasakianDerivJ (S : SasakianStructure L) (D : LieDerivation ℝ L L) :
    AlmostComplexStructure (DerivExt D) where
  toLinearMap := ((derivInl D).toLinearMap.comp S.φ + S.η.smulRight (derivGen D)).comp
    (derivProj D) - (derivDual D).smulRight (derivInl D S.ξ)
  square_neg := derivExt_hom_ext (fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.neg_apply, LinearMap.id_apply, LieHom.coe_toLinearMap,
      derivProj_derivInl, derivDual_derivInl, zero_smul, sub_zero, map_add, map_smul,
      derivProj_derivGen, derivDual_derivGen, one_smul, S.η_φ, S.φ_apply_φ, map_neg, map_zero]
    module) (by simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.neg_apply, LinearMap.id_apply, derivProj_derivGen,
      derivDual_derivGen, one_smul, zero_sub, map_neg, derivProj_derivInl, derivDual_derivInl,
      zero_smul, sub_zero, S.φ_ξ, map_zero, S.η_ξ, zero_add])
theorem sasakianDerivJ_def (S : SasakianStructure L) (D : LieDerivation ℝ L L) :
    (sasakianDerivJ S D).toLinearMap = ((derivInl D).toLinearMap.comp S.φ + S.η.smulRight
      (derivGen D)).comp (derivProj D) - (derivDual D).smulRight (derivInl D S.ξ) := by rfl
@[simp] theorem sasakianDerivJ_derivInl (S : SasakianStructure L) (D : LieDerivation ℝ L L)
    (x : L) : sasakianDerivJ S D (derivInl D x) = derivInl D (S.φ x) + S.η x • derivGen D := by
  simpa using LinearMap.congr_fun (sasakianDerivJ_def S D) (derivInl D x)
@[simp] theorem sasakianDerivJ_derivGen (S : SasakianStructure L) (D : LieDerivation ℝ L L) :
    sasakianDerivJ S D (derivGen D) = -derivInl D S.ξ := by
  simpa using LinearMap.congr_fun (sasakianDerivJ_def S D) (derivGen D)

private theorem sasakiDerivForm_bracket (S : SasakianStructure L) (D : LieDerivation ℝ L L)
    (hηD : S.η.comp D.toLinearMap = S.η) (x y : L) (s t : ℝ) : contactDerivForm D S.η 1
      ⁅derivInl D x + s • derivGen D, derivInl D y + t • derivGen D⁆ =
      S.η ⁅x, y⁆ + s * S.η y - t * S.η x := by
  have hηD' (z : L) : S.η (D z) = S.η z := LinearMap.congr_fun hηD z
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl, lie_derivGen_derivInl,
    lie_derivInl_derivGen, lie_derivGen_self, smul_zero, add_zero, map_add, map_neg, map_smul,
    contactDerivForm_derivInl, smul_eq_mul, hηD']; ring

private theorem sasakiDeriv_integrable (S : SasakianStructure L) (D : LieDerivation ℝ L L)
    (hηD : S.η.comp D.toLinearMap = S.η) (hφD : ∀ x ∈ LinearMap.ker S.η, S.φ (D x) = D (S.φ x)) :
    nijenhuis (sasakianDerivJ S D) = 0 := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  let x := derivProj D u; let y := derivProj D v
  have hηD' (z : L) : S.η (D z) = S.η z := LinearMap.congr_fun hηD z
  have hDξ : D S.ξ = S.ξ := deriv_reeb_eq_reeb S hηD
  have hDφ (z : L) : D (S.φ z) = S.φ (D z) := by
    have h := (hφD (z - S.η z • S.ξ) (by simp [LinearMap.mem_ker, S.η_ξ])).symm
    simpa [map_sub, map_smul, S.φ_ξ, hDξ] using h
  have hφξ (z : L) : ⁅S.φ z, S.ξ⁆ = -S.φ ⁅S.ξ, z⁆ := by rw [← lie_skew, S.lie_ξ_φ]
  have hφ_ξ (z : L) : S.φ ⁅z, S.ξ⁆ = -S.φ ⁅S.ξ, z⁆ := by rw [← lie_skew z S.ξ, map_neg]
  have hN := S.nijenhuis_eq x y
  simp only [nijenhuisTorsion_apply, lieBracket_apply, S.φ_apply_φ ⁅x, y⁆] at hN
  have h0 : ⁅S.φ x, S.φ y⁆ - S.φ ⁅S.φ x, y⁆ - S.φ ⁅x, S.φ y⁆ - ⁅x, y⁆ = 0 := by
    have h1 := congrArg (· - S.η ⁅x, y⁆ • S.ξ) hN; rw [sub_self] at h1; rw [← h1]; abel
  change nijenhuis (sasakianDerivJ S D) u v = 0; rw [nijenhuis_apply]
  conv_lhs => rw [derivExt_decomp D u, derivExt_decomp D v]
  simp only [sasakianDerivJ_derivInl, sasakianDerivJ_derivGen, add_lie, lie_add, smul_lie,
    lie_smul, lie_neg, neg_lie, lie_self, lie_derivInl_derivInl, lie_derivGen_derivInl,
    lie_derivInl_derivGen, map_add, map_neg, map_zero, map_smul, hDφ, S.φ_apply_φ, S.φ_ξ, S.η_φ,
    S.η_ξ, hηD', hDξ, S.lie_ξ_φ, hφξ, hφ_ξ, S.lie_ξ_left, S.lie_ξ_right, smul_zero, zero_smul,
    add_zero, zero_add, neg_zero, neg_neg, smul_neg, smul_smul]
  calc _ = derivInl D (⁅S.φ x, S.φ y⁆ - S.φ ⁅S.φ x, y⁆ - S.φ ⁅x, S.φ y⁆ - ⁅x, y⁆) -
        (S.η ⁅S.φ x, y⁆ + S.η ⁅x, S.φ y⁆) • derivGen D := by simp only [map_sub]; module
    _ = 0 := by rw [h0, map_zero, S.kirillov_φ_add x y, zero_smul, sub_zero]

/-- **Theorem 4.2** (`main.tex:1253-1266`): Frobenius-Kähler structure on `DerivExt D`. -/
noncomputable def frobeniusKahlerOfSasakianDeriv [FiniteDimensional ℝ L] (S : SasakianStructure L)
    (D : LieDerivation ℝ L L) (hηD : S.η.comp D.toLinearMap = S.η)
    (hφD : ∀ x ∈ LinearMap.ker S.η, S.φ (D x) = D (S.φ x)) :
    FrobeniusKahlerStructure (DerivExt D) where
  α := contactDerivForm D S.η 1
  frobenius := by
    have : FiniteDimensional ℝ (DerivExt D) :=
      Module.Finite.equiv (SemiDirectSum.toProdl D.lineHom).symm
    rw [isFrobeniusFunctional_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, LinearMap.ext_iff] at hv; have hv_eq := derivExt_decomp D v
    have hbr (y : L) : contactDerivForm D S.η 1 ⁅v, derivInl D y⁆ =
        S.η ⁅derivProj D v, y⁆ + derivDual D v * S.η y := by
      conv_lhs => rw [hv_eq]
      simpa using sasakiDerivForm_bracket S D hηD (derivProj D v) y (derivDual D v) 0
    have hx0 : S.η (derivProj D v) = 0 := by
      have h1 := hv (derivGen D); rw [Dual.kirillovForm_apply, LinearMap.zero_apply, hv_eq] at h1
      have h2 : contactDerivForm D S.η 1 ⁅derivInl D (derivProj D v) + derivDual D v •
          derivGen D, derivGen D⁆ = -S.η (derivProj D v) := by
        simpa using sasakiDerivForm_bracket S D hηD _ 0 _ 1
      linarith
    have hs0 : derivDual D v = 0 := by
      have h1 := hv (derivInl D S.ξ); rw [Dual.kirillovForm_apply, hbr, S.lie_ξ_right, S.η_ξ,
        mul_one, zero_add] at h1; exact h1
    have hx_zero : derivProj D v = 0 := ((isContactLieForm_iff S.η).mp S.isContact).2 _ hx0
      fun y _ ↦ by have h1 := hv (derivInl D y); rw [Dual.kirillovForm_apply, hbr, hs0,
        zero_mul, add_zero] at h1; exact h1
    rw [hv_eq, hx_zero, hs0, map_zero, zero_smul, add_zero]
  J := sasakianDerivJ S D
  invariant u v := by
    have hJ (w : DerivExt D) : sasakianDerivJ S D w = derivInl D
        (S.φ (derivProj D w) - derivDual D w • S.ξ) + S.η (derivProj D w) • derivGen D := by
      conv_lhs => rw [derivExt_decomp D w]
      simp only [AlmostComplexStructure.apply_add, sasakianDerivJ_derivInl,
        sasakianDerivJ_derivGen, map_sub, map_smul, smul_neg]; abel
    rw [hJ u, hJ v, sasakiDerivForm_bracket S D hηD]
    conv_rhs => rw [derivExt_decomp D u, derivExt_decomp D v]
    rw [sasakiDerivForm_bracket S D hηD]; simp only [sub_lie, lie_sub, smul_lie, lie_smul,
      S.lie_ξ_left, S.lie_ξ_right, S.kirillov_φ, map_sub, map_smul, S.η_φ, S.η_ξ, smul_eq_mul,
      mul_one, zero_sub]; ring
  integrable := sasakiDeriv_integrable S D hηD hφD
@[simp] theorem frobeniusKahlerOfSasakianDeriv_α [FiniteDimensional ℝ L] (S : SasakianStructure L)
    (D : LieDerivation ℝ L L) (hηD : S.η.comp D.toLinearMap = S.η) (hφD : ∀ x ∈ LinearMap.ker
      S.η, S.φ (D x) = D (S.φ x)) :
    (frobeniusKahlerOfSasakianDeriv S D hηD hφD).α = contactDerivForm D S.η 1 := by rfl
@[simp] theorem frobeniusKahlerOfSasakianDeriv_J [FiniteDimensional ℝ L] (S : SasakianStructure L)
    (D : LieDerivation ℝ L L) (hηD : S.η.comp D.toLinearMap = S.η) (hφD : ∀ x ∈ LinearMap.ker
      S.η, S.φ (D x) = D (S.φ x)) :
    (frobeniusKahlerOfSasakianDeriv S D hηD hφD).J = sasakianDerivJ S D := by rfl

/-- Principal element of `contactDerivForm D S.η 1` is `derivGen D - derivInl D S.ξ`. -/
theorem frobeniusKahlerOfSasakianDeriv_principalElement [FiniteDimensional ℝ L]
    (S : SasakianStructure L) (D : LieDerivation ℝ L L) (hηD : S.η.comp D.toLinearMap = S.η)
    (hφD : ∀ x ∈ LinearMap.ker S.η, S.φ (D x) = D (S.φ x)) : principalElement
      (frobeniusKahlerOfSasakianDeriv S D hηD hφD).frobenius = derivGen D - derivInl D S.ξ := by
  symm; rw [eq_principalElement_iff]; intro w; rw [frobeniusKahlerOfSasakianDeriv_α]
  have hxP : derivGen D - derivInl D S.ξ = derivInl D (-S.ξ) + (1 : ℝ) • derivGen D := by
    simp only [one_smul, map_neg, sub_eq_add_neg, add_comm]
  conv_lhs => rw [derivExt_decomp D w, hxP]
  rw [sasakiDerivForm_bracket S D hηD]; conv_rhs => rw [derivExt_decomp D w]
  simp only [map_add, map_smul, contactDerivForm_derivInl, contactDerivForm_derivGen, neg_lie,
    map_neg, S.lie_ξ_left, S.η_ξ, smul_eq_mul, mul_one, one_mul, neg_zero, zero_add]; ring

/-- Bracket `[x_P, ξ] = ξ` inside `DerivExt D` (`main.tex:1312`). -/
theorem lie_derivGen_derivInl_xi (S : SasakianStructure L) {D : LieDerivation ℝ L L}
    (hηD : S.η.comp D.toLinearMap = S.η) : ⁅derivGen D, derivInl D S.ξ⁆ = derivInl D S.ξ := by
  rw [lie_derivGen_derivInl, deriv_reeb_eq_reeb S hηD]

/-- The central $2$-cocycle attached to `F.α.kirillovForm` for Corollary 4.3 (`main.tex:1320`). -/
def frobeniusKahlerCocycle (F : FrobeniusKahlerStructure L) :
    LieModule.Cohomology.twoCocycle ℝ L (TrivialLieModule ℝ L ℝ) :=
  scalarTwoCocycle F.α.kirillovForm F.α.isAlt_kirillovForm (isLieTwoCocycle_kirillovForm F.α)
theorem frobeniusKahlerCocycle_def (F : FrobeniusKahlerStructure L) :
    frobeniusKahlerCocycle F = scalarTwoCocycle F.α.kirillovForm F.α.isAlt_kirillovForm
      (isLieTwoCocycle_kirillovForm F.α) := by rfl

/-- Almost contact endomorphism $\Phi$ on `CentralExt (frobeniusKahlerCocycle F)`. -/
def frobeniusKahlerCentralPhi (F : FrobeniusKahlerStructure L) :
    CentralExt (frobeniusKahlerCocycle F) →ₗ[ℝ] CentralExt (frobeniusKahlerCocycle F) :=
  ((centralInl (frobeniusKahlerCocycle F)).comp F.J.toLinearMap).comp
    (ofTwoCocycle.proj (frobeniusKahlerCocycle F)).toLinearMap
theorem frobeniusKahlerCentralPhi_def (F : FrobeniusKahlerStructure L) :
    frobeniusKahlerCentralPhi F = ((centralInl (frobeniusKahlerCocycle F)).comp
      F.J.toLinearMap).comp (ofTwoCocycle.proj (frobeniusKahlerCocycle F)).toLinearMap := by rfl
@[simp] theorem frobeniusKahlerCentralPhi_centralInl (F : FrobeniusKahlerStructure L) (x : L) :
    frobeniusKahlerCentralPhi F (centralInl (frobeniusKahlerCocycle F) x) =
      centralInl (frobeniusKahlerCocycle F) (F.J x) := by rw [frobeniusKahlerCentralPhi_def]; simp
@[simp] theorem frobeniusKahlerCentralPhi_centralGen (F : FrobeniusKahlerStructure L) :
    frobeniusKahlerCentralPhi F (centralGen (frobeniusKahlerCocycle F)) = 0 := by
  rw [frobeniusKahlerCentralPhi_def]; simp

private theorem lie_centralInl_fk (F : FrobeniusKahlerStructure L) (a b : L) :
    ⁅centralInl (frobeniusKahlerCocycle F) a, centralInl (frobeniusKahlerCocycle F) b⁆ =
      centralInl (frobeniusKahlerCocycle F) ⁅a, b⁆ +
        F.α ⁅a, b⁆ • centralGen (frobeniusKahlerCocycle F) := by
  rw [lie_centralInl]; refine congrArg (fun r : ℝ ↦ centralInl (frobeniusKahlerCocycle F) ⁅a, b⁆ +
    r • centralGen (frobeniusKahlerCocycle F)) ?_
  rw [frobeniusKahlerCocycle_def]; erw [equiv_scalarTwoCocycle_apply, Dual.kirillovForm_apply]

/-- Sasakian structure on `CentralExt (frobeniusKahlerCocycle F)` (`main.tex:1320-1324`). -/
def sasakianOfFrobeniusKahlerCentral (F : FrobeniusKahlerStructure L) :
    SasakianStructure (CentralExt (frobeniusKahlerCocycle F)) :=
  { φ := frobeniusKahlerCentralPhi F, ξ := centralGen (frobeniusKahlerCocycle F)
    η := centralDual (frobeniusKahlerCocycle F), η_ξ := centralDual_centralGen _
    isContact := (isContactLieForm_centralExt_of_isFrobeniusFunctional F.frobenius).1
    lie_ξ := (isContactLieForm_centralExt_of_isFrobeniusFunctional F.frobenius).2
    φ_apply_φ := fun v ↦ by
      conv_lhs => rw [centralExt_decomp _ v]
      conv_rhs => rw [centralExt_decomp _ v]
      simp only [map_add, map_smul, frobeniusKahlerCentralPhi_centralInl,
        frobeniusKahlerCentralPhi_centralGen, smul_zero, add_zero,
        AlmostComplexStructure.apply_apply, map_neg, centralDual_centralInl,
        centralDual_centralGen, smul_eq_mul, mul_one, zero_add]; abel
    kirillov_φ := fun u v ↦ by
      rw [centralExt_decomp _ u, centralExt_decomp _ v]; simp only [add_lie, lie_add, smul_lie,
        lie_smul, lie_centralGen_left, lie_centralGen_right, smul_zero, add_zero, zero_add,
        map_add, map_smul, frobeniusKahlerCentralPhi_centralInl,
        frobeniusKahlerCentralPhi_centralGen, lie_centralInl_fk, centralDual_centralInl,
        centralDual_centralGen, F.invariant, smul_eq_mul, mul_one]
    normal := fun u v ↦ by
      let c := frobeniusKahlerCocycle F; let x := ofTwoCocycle.proj c u
      let y := ofTwoCocycle.proj c v
      have hN := LinearMap.congr_fun (LinearMap.congr_fun F.integrable x) y
      rw [LinearMap.zero_apply, LinearMap.zero_apply, nijenhuis_apply] at hN
      change nijenhuisTorsion (lieBracket ℝ (CentralExt c)) (frobeniusKahlerCentralPhi F) u v =
        (-dOneForm (centralDual c) u v) • centralGen c
      rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg]; simp only [lieBracket_apply]
      conv_lhs => rw [centralExt_decomp c u, centralExt_decomp c v]
      conv_rhs => rw [centralExt_decomp c u, centralExt_decomp c v]
      simp only [c, add_lie, lie_add, smul_lie, lie_smul, lie_centralGen_left,
        lie_centralGen_right, smul_zero, add_zero, zero_add, map_add, map_smul,
        frobeniusKahlerCentralPhi_centralInl, frobeniusKahlerCentralPhi_centralGen,
        lie_centralInl_fk, centralDual_centralInl, centralDual_centralGen,
        AlmostComplexStructure.apply_apply, map_neg, smul_eq_mul, mul_one, F.invariant]
      rw [← sub_eq_zero]
      calc _ = centralInl c (⁅F.J x, F.J y⁆ - ⁅x, y⁆ - F.J ⁅F.J x, y⁆ - F.J ⁅x, F.J y⁆) := by
            simp only [map_sub]; module
        _ = 0 := by rw [hN, map_zero] }
@[simp] theorem sasakianOfFrobeniusKahlerCentral_φ (F : FrobeniusKahlerStructure L) :
    (sasakianOfFrobeniusKahlerCentral F).φ = frobeniusKahlerCentralPhi F := by rfl
@[simp] theorem sasakianOfFrobeniusKahlerCentral_ξ (F : FrobeniusKahlerStructure L) :
    (sasakianOfFrobeniusKahlerCentral F).ξ = centralGen (frobeniusKahlerCocycle F) := by rfl
@[simp] theorem sasakianOfFrobeniusKahlerCentral_η (F : FrobeniusKahlerStructure L) :
    (sasakianOfFrobeniusKahlerCentral F).η = centralDual (frobeniusKahlerCocycle F) := by rfl

/-- **Corollary 4.3** (`main.tex:1317-1327`): Frobenius-Kähler structure on `DoubleExt c D`. -/
noncomputable def frobeniusKahlerOfDoubleExt [FiniteDimensional ℝ L]
    (F : FrobeniusKahlerStructure L) (D : LieDerivation ℝ (CentralExt (frobeniusKahlerCocycle F))
      (CentralExt (frobeniusKahlerCocycle F))) (hξD : (centralDual
      (frobeniusKahlerCocycle F)).comp D.toLinearMap = centralDual (frobeniusKahlerCocycle F))
    (hDJ : ∀ x : L, D (centralInl (frobeniusKahlerCocycle F) (F.J x)) = centralInl
      (frobeniusKahlerCocycle F) (F.J (ofTwoCocycle.proj (frobeniusKahlerCocycle F)
        (D (centralInl (frobeniusKahlerCocycle F) x))))) :
    FrobeniusKahlerStructure (DoubleExt (frobeniusKahlerCocycle F) D) :=
  let _ : FiniteDimensional ℝ (CentralExt (frobeniusKahlerCocycle F)) :=
    Module.Finite.equiv (centralExtLinearEquiv (frobeniusKahlerCocycle F))
  frobeniusKahlerOfSasakianDeriv (sasakianOfFrobeniusKahlerCentral F) D hξD fun v hv ↦ by
    let c := frobeniusKahlerCocycle F; let x := ofTwoCocycle.proj c v
    have h0 : centralDual c (D (centralInl c x)) = 0 := by
      have h := LinearMap.congr_fun hξD (centralInl c x); simpa [c] using h
    have hv_eq : v = centralInl c x := by
      have h := centralExt_decomp c v; rw [sasakianOfFrobeniusKahlerCentral_η] at hv
      rwa [LinearMap.mem_ker.mp hv, zero_smul, add_zero] at h
    have hDx : D (centralInl c x) = centralInl c (ofTwoCocycle.proj c (D (centralInl c x))) := by
      have h := centralExt_decomp c (D (centralInl c x)); rwa [h0, zero_smul, add_zero] at h
    rw [hv_eq, sasakianOfFrobeniusKahlerCentral_φ, frobeniusKahlerCentralPhi_centralInl, hDJ x]
    conv_lhs => rw [hDx, frobeniusKahlerCentralPhi_centralInl]

end SasakiToFK

/-! ### 3. Codimension-1 Unimodular Contact Ideal ([B-R-S]) and Theorem 4.4–Corollary 4.6 -/

section UnimodularIdeal

/-- The canonical ideal $\mathfrak{h} = \ker(\mathrm{tr}\circ \mathrm{ad})$ of `L` over `R`. -/
noncomputable def unimodularKernelIdeal (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieIdeal R L :=
  { LinearMap.ker (LieAlgebra.traceAd R L) with
    lie_mem := fun {_ _} _ ↦ LinearMap.mem_ker.mpr (LieAlgebra.traceAd_lie R L _ _) }
@[simp] theorem mem_unimodularKernelIdeal {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {x : L} : x ∈ unimodularKernelIdeal R L ↔ LieAlgebra.traceAd R L x = 0 := by rfl
theorem unimodularKernelIdeal_toSubmodule (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    : (unimodularKernelIdeal R L).toSubmodule = LinearMap.ker (LieAlgebra.traceAd R L) := by rfl

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

private theorem coe_unimodularIdeal_bracket (x y : unimodularKernelIdeal ℝ L) :
    ((⁅x, y⁆ : unimodularKernelIdeal ℝ L) : L) = ⁅(x : L), (y : L)⁆ := rfl

/-- In finite-dim Frobenius Lie algebras, `2 * traceAd (principalElement hα) = finrank`. -/
theorem two_mul_traceAd_principalElement [FiniteDimensional ℝ L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) :
    2 * LieAlgebra.traceAd ℝ L (principalElement hα) = Module.finrank ℝ L := by
  obtain ⟨m, x, y, hspan, hli, hdim, hxy, hxx, hyy⟩ :=
    exists_darboux_basis_of_isFrobeniusFunctional hα
  let b : Module.Basis (Fin m ⊕ Fin m) ℝ L := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hb_inl (i : Fin m) : b (Sum.inl i) = x i := by simp [b]
  have hb_inr (i : Fin m) : b (Sum.inr i) = y i := by simp [b]
  have hrepr_inl (v : L) (i : Fin m) : b.repr v (Sum.inl i) = α ⁅v, y i⁆ := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [Fintype.sum_sum_type, add_lie, sum_lie, smul_lie, map_add, map_sum, map_smul,
      smul_eq_mul, hb_inl, hb_inr, hxy, hyy, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrepr_inr (v : L) (i : Fin m) : b.repr v (Sum.inr i) = α ⁅x i, v⁆ := by
    conv_rhs => rw [← b.sum_repr v]
    simp only [Fintype.sum_sum_type, lie_add, lie_sum, lie_smul, map_add, map_sum, map_smul,
      smul_eq_mul, hb_inl, hb_inr, hxx, hxy, mul_zero, Finset.sum_const_zero, zero_add, mul_ite,
      mul_one, eq_comm (a := i), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have htr : LieAlgebra.traceAd ℝ L (principalElement hα) = (m : ℝ) := by
    rw [LieAlgebra.traceAd_apply, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace,
      Fintype.sum_sum_type]; simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
        LieAlgebra.ad_apply, hb_inl, hb_inr, hrepr_inl, hrepr_inr, ← Finset.sum_add_distrib]
    have hterm (i : Fin m) : α ⁅⁅principalElement hα, x i⁆, y i⁆ +
        α ⁅x i, ⁅principalElement hα, y i⁆⁆ = 1 := by
      rw [← map_add, ← leibniz_lie, apply_lie_principalElement hα, hxy i i]; simp
    simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [htr, ← hdim, Nat.cast_mul, Nat.cast_ofNat]

/-- On nontrivial finite-dim Frobenius Lie algebras, `traceAd (principalElement) ≠ 0`. -/
theorem traceAd_principalElement_ne_zero [FiniteDimensional ℝ L] [Nontrivial L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) : LieAlgebra.traceAd ℝ L (principalElement hα) ≠ 0 := by
  intro h0; linarith [two_mul_traceAd_principalElement hα,
    show (0 : ℝ) < Module.finrank ℝ L from Nat.cast_pos.mpr Module.finrank_pos]

theorem principalElement_notMem_unimodularKernelIdeal [FiniteDimensional ℝ L] [Nontrivial L]
    {α : Dual ℝ L} (hα : IsFrobeniusFunctional α) :
    principalElement hα ∉ unimodularKernelIdeal ℝ L := traceAd_principalElement_ne_zero hα

theorem finrank_unimodularKernelIdeal [FiniteDimensional ℝ L] [Nontrivial L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) : Module.finrank ℝ (unimodularKernelIdeal ℝ L) + 1 =
      Module.finrank ℝ L := Module.Dual.finrank_ker_add_one_of_ne_zero fun h ↦
  traceAd_principalElement_ne_zero hα (by rw [h, LinearMap.zero_apply])

/-- Splitting $L = \langle x_P \rangle \oplus \mathfrak{h}$ (`main.tex:330`). -/
theorem isCompl_span_principalElement_unimodularKernelIdeal [FiniteDimensional ℝ L] [Nontrivial L]
    {α : Dual ℝ L} (hα : IsFrobeniusFunctional α) :
    IsCompl (ℝ ∙ principalElement hα) (unimodularKernelIdeal ℝ L).toSubmodule := by
  have ht := traceAd_principalElement_ne_zero hα
  refine ⟨Submodule.disjoint_def.mpr fun v hvP hvH ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v
    _ ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvP
    rw [LieSubmodule.mem_toSubmodule, mem_unimodularKernelIdeal, map_smul, smul_eq_mul] at hvH
    rw [(mul_eq_zero.mp hvH).resolve_right ht, zero_smul]
  · let t := (LieAlgebra.traceAd ℝ L (principalElement hα))⁻¹ * LieAlgebra.traceAd ℝ L v
    refine add_sub_cancel (t • principalElement hα) v ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [LieSubmodule.mem_toSubmodule, mem_unimodularKernelIdeal, map_sub, map_smul, smul_eq_mul]
    dsimp only [t]; rw [mul_right_comm, inv_mul_cancel₀ ht, one_mul, sub_self]

/-- **[B-R-S] Unimodularity** (`main.tex:328`): `unimodularKernelIdeal ℝ L` is unimodular. -/
theorem isUnimodular_unimodularKernelIdeal [FiniteDimensional ℝ L] [Nontrivial L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) : LieAlgebra.IsUnimodular ℝ (unimodularKernelIdeal ℝ L) := by
  let H := unimodularKernelIdeal ℝ L; let xP := principalElement hα
  have ht := traceAd_principalElement_ne_zero hα
  let ψ : Dual ℝ L := (LieAlgebra.traceAd ℝ L xP)⁻¹ • LieAlgebra.traceAd ℝ L
  let e : (H × ℝ) ≃ₗ[ℝ] L :=
    { toFun := fun p ↦ (p.1 : L) + p.2 • xP, map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul], right_inv := fun _ ↦ by simp
      invFun := fun v ↦ (⟨v - ψ v • xP, by
        rw [mem_unimodularKernelIdeal, map_sub, map_smul]; simp only [ψ, LinearMap.smul_apply,
          smul_eq_mul]; rw [mul_right_comm, inv_mul_cancel₀ ht, one_mul, sub_self]⟩, ψ v)
      left_inv := fun ⟨z, _⟩ ↦ by
        ext <;> simp [show ψ xP = 1 by simpa [ψ, smul_eq_mul] using inv_mul_cancel₀ ht,
          show ψ (z : L) = 0 by simp [ψ, mem_unimodularKernelIdeal.mp z.2]] }
  rw [LieAlgebra.isUnimodular_iff]; intro y
  let v₀ : H := ⟨⁅(y : L), xP⁆, LieAlgebra.traceAd_lie ℝ L (y : L) xP⟩
  let π₁ := LinearMap.fst ℝ H ℝ; let π₂ := LinearMap.snd ℝ H ℝ; let ι := LinearMap.inl ℝ H ℝ
  have hA : e.symm.conj (LieAlgebra.ad ℝ L (y : L)) = (ι ∘ₗ LieAlgebra.ad ℝ H y) ∘ₗ π₁ +
      (ι ∘ₗ (LinearMap.id (R := ℝ) (M := ℝ)).smulRight v₀) ∘ₗ π₂ := by
    refine LinearMap.ext fun ⟨z, s⟩ ↦ ?_; have hψbr (w : L) : ψ ⁅(y : L), w⁆ = 0 := by simp [ψ]
    refine Prod.ext (Subtype.ext ?_) (by simp [e, LieAlgebra.ad_apply, hψbr, π₁, π₂, ι])
    change (e.symm ⁅(y : L), (z : L) + s • xP⁆).1.1 = (⁅y, z⁆ + s • v₀ : H).1
    simp only [e, LinearEquiv.coe_symm_mk, lie_add, lie_smul, map_add, map_smul, hψbr, zero_smul,
      sub_zero, AddMemClass.coe_add, SetLike.val_smul, v₀]; rfl
  have htr := (LinearMap.trace_conj' (LieAlgebra.ad ℝ L (y : L)) e.symm).trans
    (LieAlgebra.traceAd_apply ℝ L (y : L)).symm
  rw [hA, map_add, LinearMap.trace_comp_comm' π₁ _, LinearMap.trace_comp_comm' π₂ _,
    show π₁ ∘ₗ (ι ∘ₗ LieAlgebra.ad ℝ H y) = LieAlgebra.ad ℝ H y from rfl,
    show π₂ ∘ₗ (ι ∘ₗ (LinearMap.id (R := ℝ) (M := ℝ)).smulRight v₀) = 0 from rfl, map_zero,
    add_zero] at htr; rw [htr, mem_unimodularKernelIdeal.mp y.2]

/-- Restricted $1$-form $\bar{\alpha} = i^* \alpha \in \mathfrak{h}^*$ (`main.tex:1338-1340`). -/
noncomputable def unimodularIdealAlpha (α : Dual ℝ L) : Dual ℝ (unimodularKernelIdeal ℝ L) :=
  α.comp (unimodularKernelIdeal ℝ L).toLieSubalgebra.incl.toLinearMap
theorem unimodularIdealAlpha_def (α : Dual ℝ L) : unimodularIdealAlpha α =
    α.comp (unimodularKernelIdeal ℝ L).toLieSubalgebra.incl.toLinearMap := by rfl
@[simp] theorem unimodularIdealAlpha_apply (α : Dual ℝ L) (x : unimodularKernelIdeal ℝ L) :
    unimodularIdealAlpha α x = α (x : L) := by rw [unimodularIdealAlpha_def]; rfl

/-- **[B-R-S] Contact structure** (`main.tex:328, 1337`): `unimodularIdealAlpha α` is contact. -/
theorem isContactLieForm_unimodularIdealAlpha [FiniteDimensional ℝ L] [Nontrivial L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) : IsContactLieForm (unimodularIdealAlpha α) := by
  let H := unimodularKernelIdeal ℝ L; let xP := principalElement hα
  have hcomp := isCompl_span_principalElement_unimodularKernelIdeal hα
  have hz₀ : ∃ z₀ : H, α (z₀ : L) = 1 := by
    by_contra hnone; have hH0 (z : H) : α (z : L) = 0 := by_contra fun hne ↦
      hnone ⟨(α (z : L))⁻¹ • z, by simp [inv_mul_cancel₀ hne]⟩
    refine hα.ne_zero (LinearMap.ext fun y ↦ ?_); obtain ⟨p, hp, z, hz, rfl⟩ :=
      Submodule.mem_sup.mp (hcomp.sup_eq_top ▸ Submodule.mem_top : y ∈ (ℝ ∙ xP) ⊔ H.toSubmodule)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp; rw [LinearMap.zero_apply, map_add,
      map_smul, apply_principalElement hα, smul_zero, zero_add, hH0 ⟨z, hz⟩]
  obtain ⟨z₀, hz₀⟩ := hz₀; refine (isContactLieForm_iff _).mpr ⟨fun h0 ↦ one_ne_zero (hz₀ ▸
    show unimodularIdealAlpha α z₀ = 0 by rw [h0]; rfl), fun v hv hvw ↦ ?_⟩
  let c : ℝ := α ⁅(v : L), (z₀ : L)⁆; have hvy (y : L) : α ⁅(v : L), y⁆ = α ⁅c • xP, y⁆ := by
    obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (hcomp.sup_eq_top ▸ Submodule.mem_top : y ∈ (ℝ ∙ xP) ⊔ H.toSubmodule)
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hp
    have hvz : α ⁅(v : L), z⁆ = α z * c := by
      simpa [unimodularIdealAlpha_apply, lie_sub, lie_smul, sub_eq_zero] using
        hvw (⟨z, hz⟩ - α z • z₀) (by simp [hz₀])
    have hvxP : α ⁅(v : L), xP⁆ = 0 := by
      rw [← lie_skew, map_neg, apply_lie_principalElement hα]
      simpa [unimodularIdealAlpha_apply] using hv
    rw [lie_add, lie_smul, map_add, map_smul, smul_eq_mul, hvxP, mul_zero, zero_add, hvz,
      smul_lie, map_smul, smul_eq_mul, apply_lie_principalElement hα, map_add, map_smul,
      apply_principalElement hα, smul_zero, zero_add, mul_comm c]
  have hker : (v : L) - c • xP = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← hα.ker_eq_bot, LinearMap.mem_ker]; ext y
    simpa [Dual.kirillovForm_apply, sub_lie, sub_eq_zero] using hvy y
  rw [sub_eq_zero] at hker; have hc0 : c = 0 := by
    have htr := congrArg (LieAlgebra.traceAd ℝ L) hker
    rw [mem_unimodularKernelIdeal.mp v.2, map_smul, smul_eq_mul] at htr
    exact (mul_eq_zero.mp htr.symm).resolve_right (traceAd_principalElement_ne_zero hα)
  ext; rw [hker, hc0, zero_smul, ZeroMemClass.coe_zero]

private theorem unimodular_sub_ker [FiniteDimensional ℝ L] [Nontrivial L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) (w : unimodularKernelIdeal ℝ L) :
    w - unimodularIdealAlpha α w • reebVec (unimodularIdealAlpha α) ∈
      LinearMap.ker (unimodularIdealAlpha α) := by
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
    (isContactLieForm_unimodularIdealAlpha hα).apply_reebVec, mul_one, sub_self]

/-- **Remark 4.5 (1)** (`main.tex:1357`): `[x_P, ξ] = ξ` unconditionally. -/
theorem lie_principalElement_reebVec [FiniteDimensional ℝ L] [Nontrivial L] {α : Dual ℝ L}
    (hα : IsFrobeniusFunctional α) :
    ⁅principalElement hα, ((reebVec (unimodularIdealAlpha α) : unimodularKernelIdeal ℝ L) : L)⁆ =
      ((reebVec (unimodularIdealAlpha α) : unimodularKernelIdeal ℝ L) : L) := by
  let H := unimodularKernelIdeal ℝ L; let ξ := reebVec (unimodularIdealAlpha α)
  have halphaBar := isContactLieForm_unimodularIdealAlpha hα
  refine congrArg Subtype.val (?_ : (⟨⁅principalElement hα, (ξ : L)⁆,
    LieAlgebra.traceAd_lie ℝ L _ _⟩ : H) = ξ)
  rw [halphaBar.eq_reebVec_iff]; refine ⟨by simpa [apply_lie_principalElement hα] using
    halphaBar.apply_reebVec, fun w ↦ ?_⟩
  have h1 : ⁅⁅principalElement hα, (ξ : L)⁆, (w : L)⁆ = ⁅principalElement hα, ⁅(ξ : L),
      (w : L)⁆⁆ - ⁅(ξ : L), ⁅principalElement hα, (w : L)⁆⁆ :=
    eq_sub_of_add_eq (leibniz_lie (principalElement hα) (ξ : L) (w : L)).symm
  have hw1 : α ⁅(ξ : L), (w : L)⁆ = 0 := halphaBar.lie_reebVec_left w
  have hw2 : α ⁅(ξ : L), ⁅principalElement hα, (w : L)⁆⁆ = 0 :=
    halphaBar.lie_reebVec_left ⟨⁅principalElement hα, (w : L)⁆, H.lie_mem w.2⟩
  change α ⁅⁅principalElement hα, (ξ : L)⁆, (w : L)⁆ = 0
  rw [h1, map_sub, apply_lie_principalElement hα, hw1, hw2, sub_zero]

/-- Characterization of `unimodularKernelIdeal ℝ L` as `{y | α [ξ, y] = 0}`. -/
theorem mem_unimodularKernelIdeal_iff_apply_lie_reebVec [FiniteDimensional ℝ L] [Nontrivial L]
    {α : Dual ℝ L} (hα : IsFrobeniusFunctional α) (y : L) : y ∈ unimodularKernelIdeal ℝ L ↔
      α ⁅((reebVec (unimodularIdealAlpha α) : unimodularKernelIdeal ℝ L) : L), y⁆ = 0 := by
  let H := unimodularKernelIdeal ℝ L; let ξ := reebVec (unimodularIdealAlpha α)
  have halphaBar := isContactLieForm_unimodularIdealAlpha hα
  refine ⟨fun hy ↦ halphaBar.lie_reebVec_left ⟨y, hy⟩, fun hy ↦ ?_⟩
  obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_span_principalElement_unimodularKernelIdeal hα).sup_eq_top ▸ Submodule.mem_top :
      y ∈ (ℝ ∙ principalElement hα) ⊔ H.toSubmodule)
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hp
  have hz0 : α ⁅(ξ : L), z⁆ = 0 := halphaBar.lie_reebVec_left ⟨z, hz⟩
  have hξxP : α ⁅(ξ : L), principalElement hα⁆ = -1 := by
    rw [← lie_skew, map_neg, lie_principalElement_reebVec hα]; simpa using halphaBar.apply_reebVec
  change α ⁅(ξ : L), _ • principalElement hα + z⁆ = 0 at hy; rw [lie_add, lie_smul, map_add,
    map_smul, smul_eq_mul, hξxP, hz0, add_zero, mul_neg_one, neg_eq_zero] at hy
  rwa [hy, zero_smul, zero_add]

/-- If `F.J (ξ : L) = c • x_P` with `c ≠ 0`, then `F.J` preserves `ker ᾱ`. -/
theorem ker_unimodularIdealAlpha_invariant_of_J_reeb [FiniteDimensional ℝ L] [Nontrivial L]
    (F : FrobeniusKahlerStructure L) {c : ℝ} (hc : c ≠ 0) (hJξ : F.J ((reebVec
      (unimodularIdealAlpha F.α) : unimodularKernelIdeal ℝ L) : L) = c • principalElement
      F.frobenius) : ∀ x ∈ LinearMap.ker (unimodularIdealAlpha F.α), F.J (x : L) ∈
      (LinearMap.ker (unimodularIdealAlpha F.α)).map
        (unimodularKernelIdeal ℝ L).toLieSubalgebra.incl.toLinearMap := by
  intro x hx; have hx0 : F.α (x : L) = 0 := by simpa using LinearMap.mem_ker.mp hx
  have hJx_mem : F.J (x : L) ∈ unimodularKernelIdeal ℝ L := by
    rw [mem_unimodularKernelIdeal_iff_apply_lie_reebVec F.frobenius, ← F.invariant, hJξ,
      AlmostComplexStructure.apply_apply]; simp only [smul_lie, lie_neg, map_smul, map_neg,
        smul_eq_mul, apply_lie_principalElement, hx0, mul_zero, neg_zero]
  have hαJx : F.α (F.J (x : L)) = 0 := (mul_eq_zero.mp (by
    rw [← apply_lie_principalElement F.frobenius (F.J (x : L)), ← smul_eq_mul, ← map_smul,
      ← smul_lie, ← hJξ, F.invariant]
    exact (mem_unimodularKernelIdeal_iff_apply_lie_reebVec F.frobenius (x : L)).mp
      x.2)).resolve_left hc
  exact (Submodule.mem_map (M := unimodularKernelIdeal ℝ L)).mpr ⟨⟨F.J (x : L), hJx_mem⟩,
    LinearMap.mem_ker.mpr (by simpa [unimodularIdealAlpha_apply] using hαJx), rfl⟩

section UnimodularPhi

variable [FiniteDimensional ℝ L] [Nontrivial L] (F : FrobeniusKahlerStructure L)
  (hJker : ∀ x ∈ LinearMap.ker (unimodularIdealAlpha F.α), F.J (x : L) ∈
    (LinearMap.ker (unimodularIdealAlpha F.α)).map
      (unimodularKernelIdeal ℝ L).toLieSubalgebra.incl.toLinearMap)

/-- Endomorphism $\Phi : \mathfrak{h} \to \mathfrak{h}$ (`main.tex:1342-1343`). -/
noncomputable def unimodularIdealPhi :
    unimodularKernelIdeal ℝ L →ₗ[ℝ] unimodularKernelIdeal ℝ L :=
  let alphaBar := unimodularIdealAlpha F.α; let ξ := reebVec alphaBar
  { toFun := fun u ↦ ⟨F.J ((u - alphaBar u • ξ : unimodularKernelIdeal ℝ L) : L),
      by obtain ⟨y, _, hy⟩ := hJker _ (unimodular_sub_ker F.frobenius u); exact hy ▸ y.2⟩
    map_add' := fun _ _ ↦ Subtype.ext <| by
      simp only [AddSubgroupClass.coe_sub, AddMemClass.coe_add, SetLike.val_smul, map_add,
        add_smul, F.J.apply_add, F.J.apply_sub, F.J.apply_smul]; abel
    map_smul' := fun _ _ ↦ Subtype.ext <| by
      simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, map_smul, smul_eq_mul,
        RingHom.id_apply, F.J.apply_sub, F.J.apply_smul]; module }
theorem coe_unimodularIdealPhi (u : unimodularKernelIdeal ℝ L) : (unimodularIdealPhi F hJker u :
    L) = F.J ((u : L) - unimodularIdealAlpha F.α u • ((reebVec (unimodularIdealAlpha F.α) :
      unimodularKernelIdeal ℝ L) : L)) := by rfl
@[simp] theorem unimodularIdealPhi_reebVec :
    unimodularIdealPhi F hJker (reebVec (unimodularIdealAlpha F.α)) = 0 := by
  ext; rw [coe_unimodularIdealPhi, (isContactLieForm_unimodularIdealAlpha
    F.frobenius).apply_reebVec, one_smul, sub_self, F.J.apply_zero, ZeroMemClass.coe_zero]
theorem coe_unimodularIdealPhi_of_mem_ker {x : unimodularKernelIdeal ℝ L}
    (hx : x ∈ LinearMap.ker (unimodularIdealAlpha F.α)) :
    (unimodularIdealPhi F hJker x : L) = F.J (x : L) := by
  rw [coe_unimodularIdealPhi, LinearMap.mem_ker.mp hx, zero_smul, sub_zero]
theorem unimodularIdealAlpha_unimodularIdealPhi (u : unimodularKernelIdeal ℝ L) :
    unimodularIdealAlpha F.α (unimodularIdealPhi F hJker u) = 0 := by
  obtain ⟨y, hy, hy_eq⟩ := hJker _ (unimodular_sub_ker F.frobenius u)
  exact (Subtype.ext (coe_unimodularIdealPhi F hJker u ▸ hy_eq.symm) :
    unimodularIdealPhi F hJker u = y) ▸ LinearMap.mem_ker.mp hy

/-- Almost contact structure `(unimodularIdealPhi F hJker, reebVec ᾱ, ᾱ)` on `ker traceAd`. -/
noncomputable def unimodularIdealAlmostContact :
    AlmostContactStructure (unimodularKernelIdeal ℝ L) :=
  { φ := unimodularIdealPhi F hJker, ξ := reebVec (unimodularIdealAlpha F.α)
    η := unimodularIdealAlpha F.α
    η_ξ := (isContactLieForm_unimodularIdealAlpha F.frobenius).apply_reebVec
    φ_apply_φ := fun u ↦ by
      ext; rw [coe_unimodularIdealPhi_of_mem_ker F hJker (LinearMap.mem_ker.mpr
        (unimodularIdealAlpha_unimodularIdealPhi F hJker u)), coe_unimodularIdealPhi,
        AlmostComplexStructure.apply_apply]
      simp only [AddMemClass.coe_add, NegMemClass.coe_neg, SetLike.val_smul]; module }
@[simp] theorem unimodularIdealAlmostContact_φ :
    (unimodularIdealAlmostContact F hJker).φ = unimodularIdealPhi F hJker := by rfl
@[simp] theorem unimodularIdealAlmostContact_ξ :
    (unimodularIdealAlmostContact F hJker).ξ = reebVec (unimodularIdealAlpha F.α) := by rfl
@[simp] theorem unimodularIdealAlmostContact_η :
    (unimodularIdealAlmostContact F hJker).η = unimodularIdealAlpha F.α := by rfl

/-- Sasakian structure on `ker traceAd` from `[ad(ξ), Φ] = 0` (`main.tex:1347-1351`). -/
noncomputable def sasakianOfUnimodularKernelIdeal (hcomm : ∀ u : unimodularKernelIdeal ℝ L,
      ⁅reebVec (unimodularIdealAlpha F.α), unimodularIdealPhi F hJker u⁆ =
        unimodularIdealPhi F hJker ⁅reebVec (unimodularIdealAlpha F.α), u⁆) :
    SasakianStructure (unimodularKernelIdeal ℝ L) where
  toAlmostContactStructure := unimodularIdealAlmostContact F hJker
  isContact := isContactLieForm_unimodularIdealAlpha F.frobenius
  lie_ξ := (isContactLieForm_unimodularIdealAlpha F.frobenius).lie_reebVec_left
  kirillov_φ u v := by
    have hα := isContactLieForm_unimodularIdealAlpha F.frobenius
    rw [unimodularIdealAlmostContact_φ, unimodularIdealAlmostContact_η]
    change F.α ⁅(unimodularIdealPhi F hJker u : L), (unimodularIdealPhi F hJker v : L)⁆ =
      unimodularIdealAlpha F.α ⁅u, v⁆
    rw [coe_unimodularIdealPhi, coe_unimodularIdealPhi, F.invariant]
    have hL := hα.lie_reebVec_left v; have hR := hα.lie_reebVec_right u
    rw [unimodularIdealAlpha_apply, coe_unimodularIdeal_bracket] at hL hR
    simp only [sub_lie, lie_sub, smul_lie, lie_smul, map_sub, map_smul, smul_eq_mul, hL, hR,
      lie_self, map_zero, mul_zero, sub_zero, unimodularIdealAlpha_apply,
      coe_unimodularIdeal_bracket]
  normal u v := by
    let H := unimodularKernelIdeal ℝ L; let alphaBar := unimodularIdealAlpha F.α
    let ξ := reebVec alphaBar; let Φ := unimodularIdealPhi F hJker
    have halphaBar := isContactLieForm_unimodularIdealAlpha F.frobenius
    have hker (w : H) : w - alphaBar w • ξ ∈ LinearMap.ker alphaBar :=
      unimodular_sub_ker F.frobenius w
    have hΦsq (w : H) : Φ (Φ w) = -w + alphaBar w • ξ :=
      (unimodularIdealAlmostContact F hJker).φ_apply_φ w
    have hxy (x y : H) (hx : x ∈ LinearMap.ker alphaBar) (hy : y ∈ LinearMap.ker alphaBar) :
        nijenhuisTorsion (lieBracket ℝ H) Φ x y = (-dOneForm alphaBar x y) • ξ := by
      rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg]; simp only [lieBracket_apply]
      rw [hΦsq ⁅x, y⁆]; have hsub : ⁅Φ x, Φ y⁆ - Φ ⁅Φ x, y⁆ - Φ ⁅x, Φ y⁆ - ⁅x, y⁆ = 0 := by
        ext; have hΦx : (Φ x : L) = F.J (x : L) := coe_unimodularIdealPhi_of_mem_ker F hJker hx
        have hΦy : (Φ y : L) = F.J (y : L) := coe_unimodularIdealPhi_of_mem_ker F hJker hy
        have hinv : alphaBar ⁅Φ x, y⁆ + alphaBar ⁅x, Φ y⁆ = 0 := by
          change F.α ⁅(Φ x : L), (y : L)⁆ + F.α ⁅(x : L), (Φ y : L)⁆ = 0
          rw [hΦx, hΦy, ← F.invariant (F.J (x : L)) (y : L), AlmostComplexStructure.apply_apply,
            neg_lie, map_neg, neg_add_cancel]
        have hN := LinearMap.congr_fun (LinearMap.congr_fun F.integrable (x : L)) (y : L)
        rw [LinearMap.zero_apply, LinearMap.zero_apply, nijenhuis_apply] at hN
        have hN' : ⁅F.J (x : L), F.J (y : L)⁆ - F.J ⁅F.J (x : L), (y : L)⁆ - F.J ⁅(x : L),
            F.J (y : L)⁆ - ⁅(x : L), (y : L)⁆ = 0 := by rw [← hN]; abel
        simp only [AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, coe_unimodularIdeal_bracket,
          hΦx, hΦy]; rw [coe_unimodularIdealPhi, coe_unimodularIdeal_bracket, hΦx,
            coe_unimodularIdealPhi, coe_unimodularIdeal_bracket, hΦy]
        simp only [F.J.apply_sub, F.J.apply_smul]
        calc _ = (⁅F.J (x : L), F.J (y : L)⁆ - F.J ⁅F.J (x : L), (y : L)⁆ - F.J ⁅(x : L),
              F.J (y : L)⁆ - ⁅(x : L), (y : L)⁆) + (alphaBar ⁅Φ x, y⁆ + alphaBar ⁅x, Φ y⁆) •
            F.J (ξ : L) := by module
          _ = 0 := by rw [hN', hinv, zero_smul, add_zero]
      rw [← sub_eq_zero, ← sub_eq_zero.mpr hsub]; abel
    have hwξ (w : H) : nijenhuisTorsion (lieBracket ℝ H) Φ w ξ = (-dOneForm alphaBar w ξ) • ξ := by
      rw [nijenhuisTorsion_apply, dOneForm_apply, neg_neg, halphaBar.lie_reebVec_right, zero_smul]
      simp only [lieBracket_apply]
      rw [unimodularIdealPhi_reebVec, lie_zero, lie_zero, map_zero, sub_zero, ← lie_skew (Φ w) ξ,
        hcomm w, ← lie_skew w ξ]; simp only [map_neg]; abel
    have hξw (w : H) : nijenhuisTorsion (lieBracket ℝ H) Φ ξ w = (-dOneForm alphaBar ξ w) • ξ := by
      rw [nijenhuisTorsion_swap (lieBracket_self ℝ H), hwξ, dOneForm_apply, dOneForm_apply,
        neg_neg, neg_neg, halphaBar.lie_reebVec_right, halphaBar.lie_reebVec_left, zero_smul,
        neg_zero]
    change nijenhuisTorsion (lieBracket ℝ H) Φ u v = (-dOneForm alphaBar u v) • ξ
    conv_lhs => rw [← sub_add_cancel u (alphaBar u • ξ), ← sub_add_cancel v (alphaBar v • ξ)]
    conv_rhs => rw [← sub_add_cancel u (alphaBar u • ξ), ← sub_add_cancel v (alphaBar v • ξ)]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hxy _ _ (hker u) (hker v), hwξ, hξw]; module

/-- **Theorem 4.4** (`main.tex:1347-1351`): Sasakianness of `ker traceAd` iff `[ad(ξ), Φ] = 0`. -/
theorem sasakian_unimodularKernelIdeal_iff : (∃ S : SasakianStructure (unimodularKernelIdeal ℝ L),
      S.toAlmostContactStructure = unimodularIdealAlmostContact F hJker) ↔
    ∀ u : unimodularKernelIdeal ℝ L, ⁅reebVec (unimodularIdealAlpha F.α),
      unimodularIdealPhi F hJker u⁆ = unimodularIdealPhi F hJker
        ⁅reebVec (unimodularIdealAlpha F.α), u⁆ := by
  refine ⟨fun ⟨S, hS⟩ u ↦ ?_, fun hcomm ↦ ⟨sasakianOfUnimodularKernelIdeal F hJker hcomm, rfl⟩⟩
  have h := S.lie_ξ_φ u; rwa [(congrArg AlmostContactStructure.ξ hS).trans
    (unimodularIdealAlmostContact_ξ F hJker), (congrArg AlmostContactStructure.φ hS).trans
    (unimodularIdealAlmostContact_φ F hJker)] at h

end UnimodularPhi

/-- `ad(x_P)` preserves `ker (unimodularIdealAlpha α)`. -/
theorem ad_principalElement_mem_ker_unimodularIdealAlpha
    {α : Dual ℝ L} (hα : IsFrobeniusFunctional α) {x : unimodularKernelIdeal ℝ L}
    (hx : x ∈ LinearMap.ker (unimodularIdealAlpha α)) : (⟨⁅principalElement hα, (x : L)⁆,
      (unimodularKernelIdeal ℝ L).lie_mem x.2⟩ : unimodularKernelIdeal ℝ L) ∈
      LinearMap.ker (unimodularIdealAlpha α) := by
  rw [LinearMap.mem_ker, unimodularIdealAlpha_apply, apply_lie_principalElement hα]
  simpa [unimodularIdealAlpha_apply] using LinearMap.mem_ker.mp hx

/-- **Remark 4.5 (2)** (`main.tex:1358-1360`): `[ad(ξ), Φ] = 0` iff `[ad(x_P), Φ]|_{ker ᾱ} = 0`. -/
theorem comm_reeb_iff_comm_principal_on_ker [FiniteDimensional ℝ L] [Nontrivial L]
    (F : FrobeniusKahlerStructure L) {c : ℝ} (hc : c ≠ 0) (hJξ : F.J ((reebVec
      (unimodularIdealAlpha F.α) : unimodularKernelIdeal ℝ L) : L) = c • principalElement
      F.frobenius) : (∀ u : unimodularKernelIdeal ℝ L, ⁅reebVec (unimodularIdealAlpha F.α),
      unimodularIdealPhi F (ker_unimodularIdealAlpha_invariant_of_J_reeb F hc hJξ) u⁆ =
      unimodularIdealPhi F (ker_unimodularIdealAlpha_invariant_of_J_reeb F hc hJξ)
        ⁅reebVec (unimodularIdealAlpha F.α), u⁆) ↔ ∀ x : LinearMap.ker (unimodularIdealAlpha F.α),
      ⁅principalElement F.frobenius, (unimodularIdealPhi F
        (ker_unimodularIdealAlpha_invariant_of_J_reeb F hc hJξ) x.1 : L)⁆ = (unimodularIdealPhi F
          (ker_unimodularIdealAlpha_invariant_of_J_reeb F hc hJξ) ⟨⁅principalElement F.frobenius,
            (x.1 : L)⁆, (unimodularKernelIdeal ℝ L).lie_mem x.1.2⟩ : L) := by
  let H := unimodularKernelIdeal ℝ L; let alphaBar := unimodularIdealAlpha F.α
  let ξ := reebVec alphaBar; let hJker := ker_unimodularIdealAlpha_invariant_of_J_reeb F hc hJξ
  let Φ := unimodularIdealPhi F hJker; let S₀ := unimodularIdealAlmostContact F hJker
  have halphaBar := isContactLieForm_unimodularIdealAlpha F.frobenius
  have hrel (x : LinearMap.ker alphaBar) : c • (⁅principalElement F.frobenius, (Φ x.1 : L)⁆ -
      (Φ ⟨⁅principalElement F.frobenius, (x.1 : L)⁆, H.lie_mem x.1.2⟩ : L)) =
        (Φ (⁅ξ, Φ x.1⁆ - Φ ⁅ξ, x.1⁆) : L) := by
    have hΦx : (Φ x.1 : L) = F.J (x.1 : L) := coe_unimodularIdealPhi_of_mem_ker F hJker x.2
    have hΦPx : (Φ ⟨⁅principalElement F.frobenius, (x.1 : L)⁆, H.lie_mem x.1.2⟩ : L) =
        F.J ⁅principalElement F.frobenius, (x.1 : L)⁆ := coe_unimodularIdealPhi_of_mem_ker F hJker
      (ad_principalElement_mem_ker_unimodularIdealAlpha F.frobenius x.2)
    have hΦξΦx : (Φ ⁅ξ, Φ x.1⁆ : L) = F.J ⁅(ξ : L), F.J (x.1 : L)⁆ := by
      rw [coe_unimodularIdealPhi_of_mem_ker F hJker
        (LinearMap.mem_ker.mpr (halphaBar.lie_reebVec_left _)), coe_unimodularIdeal_bracket, hΦx]
    have hΦΦξx : (Φ (Φ ⁅ξ, x.1⁆) : L) = -⁅(ξ : L), (x.1 : L)⁆ := by
      have h2 := S₀.φ_apply_φ ⁅ξ, x.1⁆; rw [unimodularIdealAlmostContact_φ,
        unimodularIdealAlmostContact_η, halphaBar.lie_reebVec_left x.1, zero_smul, add_zero] at h2
      exact congrArg Subtype.val h2
    have hN := LinearMap.congr_fun (LinearMap.congr_fun F.integrable (ξ : L)) (x.1 : L)
    rw [LinearMap.zero_apply, LinearMap.zero_apply, nijenhuis_apply, hJξ, smul_lie, smul_lie,
      F.J.apply_smul] at hN; rw [map_sub, AddSubgroupClass.coe_sub, hΦξΦx, hΦΦξx, hΦx, hΦPx,
      smul_sub, sub_neg_eq_add, ← sub_eq_zero]
    calc _ = c • ⁅principalElement F.frobenius, F.J (x.1 : L)⁆ - ⁅(ξ : L), (x.1 : L)⁆ -
            c • F.J ⁅principalElement F.frobenius, (x.1 : L)⁆ - F.J ⁅(ξ : L), F.J (x.1 : L)⁆ := by
            module
      _ = 0 := hN
  refine ⟨fun hcomm x ↦ ?_, fun hP u ↦ ?_⟩
  · have h := hrel x; rw [hcomm x.1, sub_self, map_zero, ZeroMemClass.coe_zero] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hc)
  · conv_lhs => rw [← sub_add_cancel u (alphaBar u • ξ), map_add, map_smul,
      unimodularIdealPhi_reebVec, smul_zero, add_zero]
    conv_rhs => rw [← sub_add_cancel u (alphaBar u • ξ), lie_add, map_add, lie_smul, lie_self,
      smul_zero, map_zero, add_zero]
    let x : LinearMap.ker alphaBar := ⟨u - alphaBar u • ξ, unimodular_sub_ker F.frobenius u⟩
    have h := hrel x; rw [hP x, sub_self, smul_zero] at h
    have hdiff : alphaBar (⁅ξ, Φ x.1⁆ - Φ ⁅ξ, x.1⁆) = 0 := by
      rw [map_sub, halphaBar.lie_reebVec_left, unimodularIdealAlpha_unimodularIdealPhi, sub_zero]
    have hΦ0 : Φ (⁅ξ, Φ x.1⁆ - Φ ⁅ξ, x.1⁆) = 0 := Subtype.ext h.symm
    have hsq := S₀.φ_apply_φ (⁅ξ, Φ x.1⁆ - Φ ⁅ξ, x.1⁆)
    rw [unimodularIdealAlmostContact_φ, unimodularIdealAlmostContact_η, congrArg Φ hΦ0, map_zero,
      hdiff, zero_smul, add_zero, eq_comm, neg_eq_zero] at hsq; exact sub_eq_zero.mp hsq

/-- Companion to **Remark 4.5 (2)** (`main.tex:1359`): `[ad(x_P), F.J] (ξ : L) = -x_P ≠ 0`. -/
theorem comm_principal_J_reeb_ne_zero [FiniteDimensional ℝ L] [Nontrivial L]
    (F : FrobeniusKahlerStructure L) (hJξ : F.J ((reebVec (unimodularIdealAlpha F.α) :
      unimodularKernelIdeal ℝ L) : L) = principalElement F.frobenius) :
    ⁅principalElement F.frobenius, F.J ((reebVec (unimodularIdealAlpha F.α) :
      unimodularKernelIdeal ℝ L) : L)⁆ - F.J ⁅principalElement F.frobenius,
      ((reebVec (unimodularIdealAlpha F.α) : unimodularKernelIdeal ℝ L) : L)⁆ ≠ 0 := by
  rw [lie_principalElement_reebVec F.frobenius, hJξ, lie_self, zero_sub, neg_ne_zero]
  exact principalElement_ne_zero F.frobenius

/-- **Corollary 4.6** (`main.tex:1364-1367`): case `F.J ξ = x_P` of Theorem 4.4 / Remark 4.5. -/
theorem sasakian_unimodularKernelIdeal_iff_comm_principal [FiniteDimensional ℝ L] [Nontrivial L]
    (F : FrobeniusKahlerStructure L) (hJξ : F.J ((reebVec (unimodularIdealAlpha F.α) :
      unimodularKernelIdeal ℝ L) : L) = principalElement F.frobenius) :
    (∃ S : SasakianStructure (unimodularKernelIdeal ℝ L), S.toAlmostContactStructure =
      unimodularIdealAlmostContact F (ker_unimodularIdealAlpha_invariant_of_J_reeb F one_ne_zero
        (by simpa using hJξ))) ↔ ∀ x : LinearMap.ker (unimodularIdealAlpha F.α),
      ⁅principalElement F.frobenius, (unimodularIdealPhi F
        (ker_unimodularIdealAlpha_invariant_of_J_reeb F one_ne_zero (by simpa using hJξ)) x.1 :
          L)⁆ = (unimodularIdealPhi F (ker_unimodularIdealAlpha_invariant_of_J_reeb F one_ne_zero
        (by simpa using hJξ)) ⟨⁅principalElement F.frobenius, (x.1 : L)⁆,
          (unimodularKernelIdeal ℝ L).lie_mem x.1.2⟩ : L) :=
  (sasakian_unimodularKernelIdeal_iff F _).trans
    (comm_reeb_iff_comm_principal_on_ker F one_ne_zero (by simpa using hJξ))

end UnimodularIdeal

/-! ### 4. Witnesses and Counterexample on `AffineLine ℝ × AffineLine ℝ` (§4.2) -/

section Witnesses

open TauCeti.LieAlgebra (AffineLine)

/-- Complex structure `J_c(a, b) = (-c⁻¹ b, c a)` (`c ≠ 0`) on `AffineLine ℝ`. -/
noncomputable def affineLineKahlerJ {c : ℝ} (hc : c ≠ 0) :
    AlmostComplexStructure (AffineLine ℝ) where
  toLinearMap :=
    { toFun := fun u ↦ (-c⁻¹ * u.2, c * u.1), map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  square_neg := LinearMap.ext fun u ↦ Prod.ext
    (by change -c⁻¹ * (c * u.1) = -u.1; rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul])
    (by change c * (-c⁻¹ * u.2) = -u.2; rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc, neg_one_mul])
@[simp] theorem affineLineKahlerJ_apply {c : ℝ} (hc : c ≠ 0) (u : AffineLine ℝ) :
    affineLineKahlerJ hc u = (-c⁻¹ * u.2, c * u.1) := by rfl

/-- Concrete Frobenius-Kähler structures on `AffineLine ℝ` (`c = -1` gives `J ξ = x_P`). -/
noncomputable def frobeniusKahlerAffineLine {c : ℝ} (hc : c ≠ 0) :
    FrobeniusKahlerStructure (AffineLine ℝ) :=
  { α := affineLineFrobeniusFunctional ℝ, J := affineLineKahlerJ hc
    frobenius := isFrobeniusFunctional_affineLineFrobeniusFunctional ℝ
    invariant := fun u v ↦ by
      simp only [affineLineFrobeniusFunctional_apply, AffineLine.snd_lie, affineLineKahlerJ_apply]
      calc (-c⁻¹ * u.2) * (c * v.1) - (c * u.1) * (-c⁻¹ * v.2)
          = (c⁻¹ * c) * (u.1 * v.2 - u.2 * v.1) := by ring
        _ = u.1 * v.2 - u.2 * v.1 := by rw [inv_mul_cancel₀ hc, one_mul]
    integrable := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.zero_apply, nijenhuis_apply]; refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.fst_zero, AffineLine.fst_lie, affineLineKahlerJ_apply,
          AffineLine.snd_lie]; ring
      · simp only [Prod.snd_sub, affineLineKahlerJ_apply, AffineLine.snd_lie]
        calc (-c⁻¹ * u.2) * (c * v.1) - (c * u.1) * (-c⁻¹ * v.2) - (u.1 * v.2 - u.2 * v.1) -
              c * 0 - c * 0 = (c * c⁻¹ - 1) * (u.1 * v.2 - u.2 * v.1) := by ring
          _ = 0 := by rw [mul_inv_cancel₀ hc, sub_self, zero_mul] }

/-- Local product `LieRing` instance on `AffineLine ℝ × AffineLine ℝ`. -/
local instance instLieRingProdAffine : LieRing (AffineLine ℝ × AffineLine ℝ) :=
  LieAlgebra.Prod.instLieRing
/-- Local product `LieAlgebra` instance on `AffineLine ℝ × AffineLine ℝ`. -/
local instance instLieAlgebraProdAffine : LieAlgebra ℝ (AffineLine ℝ × AffineLine ℝ) :=
  LieAlgebra.Prod.instLieAlgebra

/-- Frobenius-Kähler witness on `AffineLine ℝ × AffineLine ℝ` (`α = e^2 + e^4`, `J₁` by `2`). -/
noncomputable def prodAffineFK : FrobeniusKahlerStructure (AffineLine ℝ × AffineLine ℝ) where
  α := (affineLineFrobeniusFunctional ℝ).comp (LinearMap.fst ℝ (AffineLine ℝ) (AffineLine ℝ)) +
    (affineLineFrobeniusFunctional ℝ).comp (LinearMap.snd ℝ (AffineLine ℝ) (AffineLine ℝ))
  frobenius := by
    let inv : Dual ℝ (AffineLine ℝ × AffineLine ℝ) → AffineLine ℝ × AffineLine ℝ := fun β ↦
      ((β (AffineLine.translation ℝ, 0), -β (AffineLine.dilation ℝ, 0)),
        (β (0, AffineLine.translation ℝ), -β (0, AffineLine.dilation ℝ)))
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun u ↦ by
      ext <;> simp [inv, Dual.kirillovForm_apply, LieAlgebra.Prod.bracket_apply], fun β ↦
      LinearMap.ext fun v ↦ by
        have hv : v = v.1.1 • (AffineLine.dilation ℝ, 0) + v.1.2 • (AffineLine.translation ℝ,
            0) + v.2.1 • (0, AffineLine.dilation ℝ) + v.2.2 • (0, AffineLine.translation ℝ) := by
          ext <;> simp
        rw [Dual.kirillovForm_apply]; conv_rhs => rw [hv]
        simp only [inv, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, affineLineFrobeniusFunctional_apply, LieAlgebra.Prod.bracket_apply,
          AffineLine.snd_lie, map_add, map_smul, smul_eq_mul]; ring⟩
  J :=
    { toLinearMap := LinearMap.prodMap (affineLineKahlerJ (by norm_num : (2 : ℝ) ≠ 0)).toLinearMap
        (affineLineKahlerJ one_ne_zero).toLinearMap
      square_neg := LinearMap.ext fun _ ↦ by ext <;> simp }
  invariant u v := by
    have hJ (w : AffineLine ℝ × AffineLine ℝ) : (LinearMap.prodMap (affineLineKahlerJ (by
        norm_num : (2 : ℝ) ≠ 0)).toLinearMap (affineLineKahlerJ one_ne_zero).toLinearMap) w =
        ((-2⁻¹ * w.1.2, 2 * w.1.1), (-w.2.2, w.2.1)) := by simp [LinearMap.prodMap_apply]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, affineLineFrobeniusFunctional_apply, LieAlgebra.Prod.bracket_apply,
      AffineLine.snd_lie]; rw [hJ u, hJ v]; ring
  integrable := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
    change nijenhuis _ u v = (0 : AffineLine ℝ × AffineLine ℝ)
    simp only [nijenhuis_apply, LinearMap.prodMap_apply, affineLineKahlerJ_apply,
      LieAlgebra.Prod.bracket_apply, AffineLine.fst_lie, AffineLine.snd_lie]; ext <;> simp <;> ring
@[simp] theorem prodAffineFK_α_apply (u : AffineLine ℝ × AffineLine ℝ) :
    prodAffineFK.α u = u.1.2 + u.2.2 := by rfl
@[simp] theorem prodAffineFK_J_apply (u : AffineLine ℝ × AffineLine ℝ) :
    prodAffineFK.J u = ((-2⁻¹ * u.1.2, 2 * u.1.1), (-u.2.2, u.2.1)) := by
  simp [prodAffineFK, LinearMap.prodMap_apply]

/-- Adjoint trace on `AffineLine ℝ × AffineLine ℝ` equals `u.1.1 + u.2.1`. -/
theorem traceAd_prodAffine (u : AffineLine ℝ × AffineLine ℝ) :
    LieAlgebra.traceAd ℝ (AffineLine ℝ × AffineLine ℝ) u = u.1.1 + u.2.1 := by
  have h1 (a : AffineLine ℝ) : LieAlgebra.traceAd ℝ (AffineLine ℝ) a = a.1 := by
    conv_lhs => rw [show a = a.1 • AffineLine.dilation ℝ + a.2 • AffineLine.translation ℝ by
      ext <;> simp]
    have h0 : LieAlgebra.traceAd ℝ (AffineLine ℝ) (AffineLine.translation ℝ) = 0 := by
      rw [← AffineLine.lie_dilation_translation, LieAlgebra.traceAd_lie]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, AffineLine.traceAd_dilation ℝ, h0,
      mul_one, mul_zero, add_zero]
  rw [LieAlgebra.traceAd_apply, show LieAlgebra.ad ℝ (AffineLine ℝ × AffineLine ℝ) u =
      LinearMap.prodMap (LieAlgebra.ad ℝ (AffineLine ℝ) u.1) (LieAlgebra.ad ℝ (AffineLine ℝ) u.2)
    from rfl, LinearMap.trace_prodMap', ← LieAlgebra.traceAd_apply, ← LieAlgebra.traceAd_apply,
    h1 u.1, h1 u.2]

/-- **Counterexample to unguarded `Φ` in Theorem 4.4** (`main.tex:1342-1351`). -/
theorem prodAffine_J_ker_not_mem_ideal :
    let hIdeal := unimodularKernelIdeal ℝ (AffineLine ℝ × AffineLine ℝ)
    let alphaBar := unimodularIdealAlpha prodAffineFK.α
    let v₀ : AffineLine ℝ × AffineLine ℝ := ((0, 1), (0, -1))
    ∃ hv₀ : v₀ ∈ hIdeal, (⟨v₀, hv₀⟩ : hIdeal) ∈ LinearMap.ker alphaBar ∧
      prodAffineFK.J v₀ ∉ hIdeal := by
  intro hIdeal alphaBar v₀
  refine ⟨by rw [mem_unimodularKernelIdeal, traceAd_prodAffine]; norm_num [v₀],
    by rw [LinearMap.mem_ker, unimodularIdealAlpha_apply, prodAffineFK_α_apply]; norm_num [v₀],
    by rw [mem_unimodularKernelIdeal, traceAd_prodAffine, prodAffineFK_J_apply]; norm_num [v₀]⟩

end Witnesses

end Papers.arxiv_2408_11236
