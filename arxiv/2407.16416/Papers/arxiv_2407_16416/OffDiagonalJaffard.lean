module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v3),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.JaffardSpace

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Brandenburg Algebras and Jaffard's Lemma for arXiv:2407.16416

Formalization of the second half of Section 4 (`\label{Busnorm}`, and
`\label{Jaffardinverseclosed}`) of Köhldorfer and
Balazs, *Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416`),
proved purely under standard Lean axioms.

## Main declarations

* `busWeight`, `BusMatrix`, `BusMatrix.instNormedRing`, `BusMatrix.instStarRing`,
  `BusMatrix.toOpStarAlgHom`, `BusMatrix.solidMatrixAlgebra`,
  `BusMatrix.jaffard_subset_bus_of_gt_dim`: Brandenburg algebra `B_{u,s}(X; B(H))`
  (Lemma 4.3).
* `BusMatrix.brandenburg_pow_two_mul_norm_le`, `BusMatrix.brandenburg_spectralRadius_eq`,
  `BusMatrix.brandenburg_isWienerPair`, `BusMatrix.brandenburg_isSymmetricStarAlgebra`:
  Brandenburg's trick and spectral-invariance theorem (Theorem 4.4).
* `jaffardSolidMatrixAlgebra`, `jaffardSolidMatrixAlgebra_isWienerPair`,
  `jaffard_inverseClosed_and_symmetric`: Jaffard's Lemma (Corollary 4.5).
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

/-! ### 1. Brandenburg Weight and Space `B_{u,s}(X; B(H))` (`\label{Busnorm}`, Lemma 4.3) -/

section BrandenburgSection

/-- Weight `u(x) * (1 + ‖x‖)^s` used in the Brandenburg algebra `B_{u,s}`. -/
def busWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u x * WeightSpace.polyWeight s x

/-- Entrywise evaluation of `busWeight`. -/
@[simp, grind =] theorem busWeight_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : busWeight u s x = u x * (1 + ‖x‖) ^ s := by
  rw [busWeight]; rfl

lemma isPosWeight_busWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : WeightSpace.IsAdmissibleWeight u) (s : ℝ) :
    WeightSpace.IsPosWeight (busWeight u s) :=
  fun x ↦ mul_pos (hu.isPosWeight x) (WeightSpace.isPosWeight_polyWeight s x)

lemma isSubmultWeight_busWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : WeightSpace.IsAdmissibleWeight u) {s : ℝ} (hs : 0 ≤ s) :
    WeightSpace.IsSubmultWeight (busWeight u s) :=
  hu.mul_polyWeight_isSubmultWeight hs

lemma isSymmWeight_busWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : WeightSpace.IsAdmissibleWeight u) (s : ℝ) :
    WeightSpace.IsSymmWeight (busWeight u s) :=
  hu.mul_polyWeight_isSymmWeight s

lemma one_le_busWeight {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : WeightSpace.IsAdmissibleWeight u) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ busWeight u s x :=
  hu.mul_polyWeight_one_le hs x

lemma busWeight_add_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : WeightSpace.IsAdmissibleWeight u) {s : ℝ} (hs : 0 ≤ s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    busWeight u s (x + y) ≤
      (2 : ℝ) ^ s * (busWeight u s x * u y + u x * busWeight u s y) := by
  have hu_pos : ∀ z, 0 < u z := hu.isPosWeight
  have hpoly_sub : (1 + ‖x + y‖) ^ s ≤ (2 : ℝ) ^ s * ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s) := by
    have htri : 1 + ‖x + y‖ ≤ 2 * max (1 + ‖x‖) (1 + ‖y‖) := by
      have htri0 : 1 + ‖x + y‖ ≤ (1 + ‖x‖) + (1 + ‖y‖) := by
        linarith [norm_add_le x y, norm_nonneg x, norm_nonneg y]
      linarith [le_max_left (1 + ‖x‖) (1 + ‖y‖), le_max_right (1 + ‖x‖) (1 + ‖y‖)]
    have hpow := Real.rpow_le_rpow (by positivity) htri hs
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow
    have hmx : max (1 + ‖x‖) (1 + ‖y‖) ^ s ≤ (1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s := by
      rcases le_total (1 + ‖x‖) (1 + ‖y‖) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmx (by positivity))
  calc busWeight u s (x + y) = u (x + y) * (1 + ‖x + y‖) ^ s := rfl
    _ ≤ (u x * u y) * ((2 : ℝ) ^ s * ((1 + ‖x‖) ^ s + (1 + ‖y‖) ^ s)) :=
        mul_le_mul (hu.isSubmultWeight x y) hpoly_sub (by positivity)
          (mul_nonneg (hu_pos x).le (hu_pos y).le)
    _ = (2 : ℝ) ^ s * (busWeight u s x * u y + u x * busWeight u s y) := by
        simp only [busWeight_apply]; ring

/-- Brandenburg matrix algebra `B_{u,s}(X; B(H)) := S_u^1 ∩ J_{u·ν_s}`,
equipped with norm `‖A‖_{B_{u,s}} = 2^s ‖A‖_{S_u^1} + ‖A‖_{J_{u·ν_s}}`. -/
structure BusMatrix {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ where
  ofParts ::
  /-- Schur component in `S_u^1(X; B(H))`. -/
  toSchur : SchurMatrix u 1 X H
  /-- Off-diagonal decay component in `J_{u·ν_s}(X; B(H))`. -/
  toJaffard : JaffardMatrix (busWeight u s) X H
  /-- Agreement of underlying matrix entries. -/
  matrix_eq : toSchur.toMatrix = toJaffard.toMatrix

namespace BusMatrix

section Basic

variable {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

instance instFunLike : FunLike (BusMatrix u s X H) X (X → (H →L[ℂ] H)) where
  coe A := A.toSchur.toMatrix
  coe_injective A B h := by
    cases A with | ofParts SA JA hSA =>
    cases B with | ofParts SB JB hSB =>
    dsimp only at h
    have hS : SA = SB := SchurMatrix.ext fun k l ↦ by
      have := congrFun (congrFun h k) l; exact this
    subst hS
    have hJ : JA = JB := JaffardMatrix.ext fun k l ↦ by
      change JA.toMatrix k l = JB.toMatrix k l
      rw [← hSA, ← hSB]
    subst hJ; rfl

@[ext] theorem ext {A B : BusMatrix u s X H} (h : ∀ k l, A k l = B k l) : A = B :=
  DFunLike.ext A B fun k ↦ funext fun l ↦ h k l

@[simp, grind =] theorem toSchur_apply (A : BusMatrix u s X H) (k l : X) :
    A.toSchur k l = A k l := rfl

@[simp, grind =] theorem toJaffard_apply (A : BusMatrix u s X H) (k l : X) :
    A.toJaffard k l = A k l := by
  change A.toJaffard.toMatrix k l = A.toSchur.toMatrix k l; rw [A.matrix_eq]

/-- Canonical constructor from an `OpMatrix X H` with finite Schur and Jaffard extended norms. -/
def ofMatrix (M : OpMatrix X H) (hS : schurENorm u 1 X M < ∞)
    (hJ : jaffardENorm (busWeight u s) X M < ∞) : BusMatrix u s X H where
  toSchur := SchurMatrix.ofMatrix M hS
  toJaffard := JaffardMatrix.ofMatrix M hJ
  matrix_eq := rfl

@[simp, grind =] theorem coe_ofMatrix (M : OpMatrix X H) (hS : schurENorm u 1 X M < ∞)
    (hJ : jaffardENorm (busWeight u s) X M < ∞) (k l : X) :
    ofMatrix M hS hJ k l = M k l := by
  rw [ofMatrix]; rfl

instance instNorm : Norm (BusMatrix u s X H) where
  norm A := (2 : ℝ) ^ s * ‖A.toSchur‖ + ‖A.toJaffard‖

/-- Definitional unfolding of the Brandenburg norm `(\ref{Busnorm})`. -/
theorem norm_def (A : BusMatrix u s X H) :
    ‖A‖ = (2 : ℝ) ^ s * ‖A.toSchur‖ + ‖A.toJaffard‖ := rfl

theorem norm_toSchur_le (A : BusMatrix u s X H) : (2 : ℝ) ^ s * ‖A.toSchur‖ ≤ ‖A‖ := by
  rw [norm_def]
  exact le_add_of_nonneg_right (by rw [JaffardMatrix.norm_def]; exact ENNReal.toReal_nonneg)

theorem norm_toJaffard_le (A : BusMatrix u s X H) : ‖A.toJaffard‖ ≤ ‖A‖ := by
  rw [norm_def]
  exact le_add_of_nonneg_left
    (mul_nonneg (by positivity) (by rw [SchurMatrix.norm_def]; exact ENNReal.toReal_nonneg))

section AlgebraicOps

variable [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < u x)]

instance instZero : Zero (BusMatrix u s X H) := ⟨⟨0, 0, rfl⟩⟩
@[simp, grind =] theorem zero_apply (k l : X) : (0 : BusMatrix u s X H) k l = 0 := rfl

instance instNeg : Neg (BusMatrix u s X H) :=
  ⟨fun A ↦ ⟨-A.toSchur, -A.toJaffard, funext₂ fun k l ↦ by
    change -A.toSchur k l = -A.toJaffard k l; rw [toSchur_apply, toJaffard_apply]⟩⟩
@[simp, grind =] theorem neg_apply (A : BusMatrix u s X H) (k l : X) : (-A) k l = -A k l := rfl

instance instAdd : Add (BusMatrix u s X H) :=
  ⟨fun A B ↦ ⟨A.toSchur + B.toSchur, A.toJaffard + B.toJaffard, funext₂ fun k l ↦ by
    change A.toSchur k l + B.toSchur k l = A.toJaffard k l + B.toJaffard k l
    simp only [toSchur_apply, toJaffard_apply]⟩⟩
@[simp, grind =] theorem add_apply (A B : BusMatrix u s X H) (k l : X) :
    (A + B) k l = A k l + B k l := rfl

instance instSub : Sub (BusMatrix u s X H) :=
  ⟨fun A B ↦ ⟨A.toSchur - B.toSchur, A.toJaffard - B.toJaffard, funext₂ fun k l ↦ by
    change A.toSchur k l - B.toSchur k l = A.toJaffard k l - B.toJaffard k l
    simp only [toSchur_apply, toJaffard_apply]⟩⟩
@[simp, grind =] theorem sub_apply (A B : BusMatrix u s X H) (k l : X) :
    (A - B) k l = A k l - B k l := rfl

instance instSMulNat : SMul ℕ (BusMatrix u s X H) :=
  ⟨fun n A ↦ ⟨n • A.toSchur, n • A.toJaffard, funext₂ fun k l ↦ by
    change n • A.toSchur.toMatrix k l = n • A.toJaffard.toMatrix k l
    rw [A.matrix_eq]⟩⟩

instance instSMulInt : SMul ℤ (BusMatrix u s X H) :=
  ⟨fun n A ↦ ⟨n • A.toSchur, n • A.toJaffard, funext₂ fun k l ↦ by
    change n • A.toSchur.toMatrix k l = n • A.toJaffard.toMatrix k l
    rw [A.matrix_eq]⟩⟩

instance instAddCommGroup : AddCommGroup (BusMatrix u s X H) :=
  Function.Injective.addCommGroup (DFunLike.coe : BusMatrix u s X H → X → X → (H →L[ℂ] H))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMul : SMul ℂ (BusMatrix u s X H) :=
  ⟨fun c A ↦ ⟨c • A.toSchur, c • A.toJaffard, funext₂ fun k l ↦ by
    change c • A.toSchur k l = c • A.toJaffard k l
    simp only [toSchur_apply, toJaffard_apply]⟩⟩
@[simp, grind =] theorem smul_apply (c : ℂ) (A : BusMatrix u s X H) (k l : X) :
    (c • A) k l = c • A k l := rfl

instance instModule : Module ℂ (BusMatrix u s X H) :=
  Function.Injective.module ℂ
    ⟨⟨(DFunLike.coe : BusMatrix u s X H → X → X → (H →L[ℂ] H)), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective fun _ _ ↦ rfl

end AlgebraicOps

section Normed

variable [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < u x)]
  [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < busWeight u s x)]

instance instNormedAddCommGroup : NormedAddCommGroup (BusMatrix u s X H) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def]
        change (2 : ℝ) ^ s * ‖(0 : SchurMatrix u 1 X H)‖ +
            ‖(0 : JaffardMatrix (busWeight u s) X H)‖ = 0
        rw [norm_zero, norm_zero, mul_zero, add_zero]
      neg' := fun A ↦ by
        rw [norm_def, norm_def]
        change (2 : ℝ) ^ s * ‖-A.toSchur‖ + ‖-A.toJaffard‖ =
          (2 : ℝ) ^ s * ‖A.toSchur‖ + ‖A.toJaffard‖
        rw [norm_neg, norm_neg]
      add_le' := fun A B ↦ by
        simp only [norm_def]
        change (2 : ℝ) ^ s * ‖A.toSchur + B.toSchur‖ + ‖A.toJaffard + B.toJaffard‖ ≤
          ((2 : ℝ) ^ s * ‖A.toSchur‖ + ‖A.toJaffard‖) +
            ((2 : ℝ) ^ s * ‖B.toSchur‖ + ‖B.toJaffard‖)
        have hs := norm_add_le A.toSchur B.toSchur
        have hj := norm_add_le A.toJaffard B.toJaffard
        have h2s : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hs h2s]
      eq_zero_of_map_eq_zero' := fun A hA ↦ by
        rw [norm_def] at hA
        have hs0 : (2 : ℝ) ^ s * ‖A.toSchur‖ = 0 := by
          linarith [norm_nonneg A.toJaffard,
            mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s) (norm_nonneg A.toSchur)]
        have hS : A.toSchur = 0 :=
          norm_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_left (by positivity))
        exact ext fun k l ↦ by rw [← toSchur_apply A k l, hS, SchurMatrix.zero_apply, zero_apply] }

instance instIsBoundedSMul : IsBoundedSMul ℂ (BusMatrix u s X H) :=
  IsBoundedSMul.of_norm_smul_le fun c A ↦ by
    rw [norm_def, norm_def]
    change (2 : ℝ) ^ s * ‖c • A.toSchur‖ + ‖c • A.toJaffard‖ ≤
      ‖c‖ * ((2 : ℝ) ^ s * ‖A.toSchur‖ + ‖A.toJaffard‖)
    rw [norm_smul, norm_smul]; exact le_of_eq (by ring)

instance instNormedSpace : NormedSpace ℂ (BusMatrix u s X H) where
  norm_smul_le := norm_smul_le

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (BusMatrix u s X H) :=
  Metric.complete_of_cauchySeq_tendsto fun f hf ↦ by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hfS : CauchySeq (fun n ↦ (f n).toSchur) := by
      rw [Metric.cauchySeq_iff] at hf ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hf ((2 : ℝ) ^ s * ε) (mul_pos h2pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt := hN m hm n hn
      rw [dist_eq_norm] at hlt ⊢
      have hle : (2 : ℝ) ^ s * ‖(f m).toSchur - (f n).toSchur‖ ≤ ‖f m - f n‖ :=
        (f m - f n).norm_toSchur_le
      nlinarith [lt_of_le_of_lt hle hlt]
    have hfJ : CauchySeq (fun n ↦ (f n).toJaffard) := by
      rw [Metric.cauchySeq_iff] at hf ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hf ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlt := hN m hm n hn
      rw [dist_eq_norm] at hlt ⊢
      exact (f m - f n).norm_toJaffard_le.trans_lt hlt
    obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hfS
    obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete hfJ
    have hSJ : S.toMatrix = J.toMatrix := funext₂ fun k l ↦ by
      have hevS : Continuous fun A : SchurMatrix u 1 X H ↦ A k l := by
        let ev : SchurMatrix u 1 X H →ₗ[ℂ] (H →L[ℂ] H) :=
          { toFun := fun A ↦ A k l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact (ev.mkContinuous (u (k.1 - l.1))⁻¹ fun A ↦ by
          have hpos : 0 < u (k.1 - l.1) := (Fact.out : ∀ x, 0 < u x) _
          calc ‖A k l‖ = (u (k.1 - l.1))⁻¹ * (u (k.1 - l.1) * ‖A k l‖) := by
                rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
            _ ≤ (u (k.1 - l.1))⁻¹ * ‖A‖ :=
                mul_le_mul_of_nonneg_left (SchurMatrix.weight_mul_norm_apply_le_norm A k l)
                  (inv_nonneg.mpr hpos.le)).continuous
      have hevJ : Continuous fun A : JaffardMatrix (busWeight u s) X H ↦ A k l := by
        let ev : JaffardMatrix (busWeight u s) X H →ₗ[ℂ] (H →L[ℂ] H) :=
          { toFun := fun A ↦ A k l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        exact (ev.mkContinuous (busWeight u s (k.1 - l.1))⁻¹ fun A ↦
          (A.norm_entry_le k l).trans_eq (mul_comm _ _)).continuous
      have hlimS := (hevS.tendsto S).comp hS
      have hlimJ := ((hevJ.tendsto J).comp hJ).congr fun n ↦ ((f n).toJaffard_apply k l)
      exact tendsto_nhds_unique hlimS hlimJ
    refine ⟨⟨S, J, hSJ⟩, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlimS : Tendsto (fun n ↦ (2 : ℝ) ^ s * ‖(f n).toSchur - S‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hS))
    have hlimJ : Tendsto (fun n ↦ ‖(f n).toJaffard - J‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hJ
    have hsum : Tendsto (fun n ↦ ‖f n - ⟨S, J, hSJ⟩‖) atTop (𝓝 (0 + 0)) := by
      refine (hlimS.add hlimJ).congr fun n ↦ ?_
      rw [norm_def]
      rfl
    simpa only [add_zero] using hsum

end Normed
end Basic

/-! ### 2. Banach `⋆`-Algebra Structure and Lemma 4.3 -/

section AlgebraAndLemma43

variable {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

instance instOne : One (BusMatrix u s X H) :=
  ⟨⟨1, 1, funext₂ fun k l ↦ by
    change (1 : SchurMatrix u 1 X H) k l = (1 : JaffardMatrix (busWeight u s) X H) k l
    by_cases hkl : k = l
    · subst hkl; rw [SchurMatrix.one_apply_self, JaffardMatrix.one_apply_self]
    · rw [SchurMatrix.one_apply_ne hkl, JaffardMatrix.one_apply_ne hkl]⟩⟩

@[simp, grind =] theorem one_apply_self (k : X) : (1 : BusMatrix u s X H) k k = 1 :=
  SchurMatrix.one_apply_self k

theorem one_apply_ne {k l : X} (hkl : k ≠ l) : (1 : BusMatrix u s X H) k l = 0 :=
  SchurMatrix.one_apply_ne hkl

section WithAdmissibleInstances

variable [hu : Fact (WeightSpace.IsAdmissibleWeight u)] [hs : Fact (0 ≤ s)]

local instance instFactPosU : Fact (∀ x, 0 < u x) := ⟨hu.out.isPosWeight⟩
local instance instFactSubmultU : Fact (WeightSpace.IsSubmultWeight u) := ⟨hu.out.isSubmultWeight⟩
local instance instFactSymmU : Fact (WeightSpace.IsSymmWeight u) := ⟨hu.out.isSymmWeight⟩
local instance instFactPosBus : Fact (∀ x, 0 < busWeight u s x) :=
  ⟨isPosWeight_busWeight u hu.out s⟩
local instance instFactSubmultBus : Fact (WeightSpace.IsSubmultWeight (busWeight u s)) :=
  ⟨isSubmultWeight_busWeight u hu.out hs.out⟩
local instance instFactSymmBus : Fact (WeightSpace.IsSymmWeight (busWeight u s)) :=
  ⟨isSymmWeight_busWeight u hu.out s⟩

private lemma jaffardENorm_bus_mul_le (A B : BusMatrix u s X H) :
    jaffardENorm (busWeight u s) X (opMatrixMul A.toSchur.toMatrix B.toSchur.toMatrix) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s *
        (‖A.toJaffard‖ * ‖B.toSchur‖ + ‖B.toJaffard‖ * ‖A.toSchur‖)) := by
  rw [jaffardENorm_def]
  refine iSup₂_le fun k l ↦ ENNReal.ofReal_le_ofReal ?_
  have hpos := (isPosWeight_busWeight u hu.out s (k.1 - l.1)).le
  have hmul_sum := SchurMatrix.summable_norm_mul_entry A.toSchur B.toSchur k l
  have hmaj : Summable fun n : X ↦ (2 : ℝ) ^ s *
      (‖A.toJaffard‖ * (u (n.1 - l.1) * ‖B.toSchur n l‖) +
       ‖B.toJaffard‖ * (u (k.1 - n.1) * ‖A.toSchur k n‖)) :=
    (((SchurMatrix.summable_col_norm_of_one B.toSchur l).mul_left ‖A.toJaffard‖).add
      ((SchurMatrix.summable_row_norm_of_one A.toSchur k).mul_left ‖B.toJaffard‖)).mul_left _
  have hpt (n : X) : busWeight u s (k.1 - l.1) * ‖A.toSchur k n ∘L B.toSchur n l‖ ≤
      (2 : ℝ) ^ s * (‖A.toJaffard‖ * (u (n.1 - l.1) * ‖B.toSchur n l‖) +
        ‖B.toJaffard‖ * (u (k.1 - n.1) * ‖A.toSchur k n‖)) := by
    have hbw : busWeight u s (k.1 - l.1) ≤
        (2 : ℝ) ^ s * (busWeight u s (k.1 - n.1) * u (n.1 - l.1) +
          u (k.1 - n.1) * busWeight u s (n.1 - l.1)) := by
      simpa only [sub_add_sub_cancel] using busWeight_add_le u hu.out hs.out (k.1 - n.1) (n.1 - l.1)
    have hcomp := ContinuousLinearMap.opNorm_comp_le (A.toSchur k n) (B.toSchur n l)
    have hA : busWeight u s (k.1 - n.1) * ‖A.toSchur k n‖ ≤ ‖A.toJaffard‖ := by
      simpa only [toJaffard_apply, toSchur_apply] using
        A.toJaffard.weight_mul_norm_apply_le_norm k n
    have hB : busWeight u s (n.1 - l.1) * ‖B.toSchur n l‖ ≤ ‖B.toJaffard‖ := by
      simpa only [toJaffard_apply, toSchur_apply] using
        B.toJaffard.weight_mul_norm_apply_le_norm n l
    have hnn1 : 0 ≤ u (n.1 - l.1) * ‖B.toSchur n l‖ :=
      mul_nonneg (hu.out.isPosWeight _).le (norm_nonneg _)
    have hnn2 : 0 ≤ u (k.1 - n.1) * ‖A.toSchur k n‖ :=
      mul_nonneg (hu.out.isPosWeight _).le (norm_nonneg _)
    have h2snn : 0 ≤ (2 : ℝ) ^ s := by positivity
    calc busWeight u s (k.1 - l.1) * ‖A.toSchur k n ∘L B.toSchur n l‖
        ≤ ((2 : ℝ) ^ s * (busWeight u s (k.1 - n.1) * u (n.1 - l.1) +
            u (k.1 - n.1) * busWeight u s (n.1 - l.1))) * (‖A.toSchur k n‖ * ‖B.toSchur n l‖) :=
          mul_le_mul hbw hcomp (norm_nonneg _)
            (mul_nonneg h2snn (add_nonneg
              (mul_nonneg (isPosWeight_busWeight u hu.out s _).le (hu.out.isPosWeight _).le)
              (mul_nonneg (hu.out.isPosWeight _).le (isPosWeight_busWeight u hu.out s _).le)))
      _ = (2 : ℝ) ^ s * ((busWeight u s (k.1 - n.1) * ‖A.toSchur k n‖) *
            (u (n.1 - l.1) * ‖B.toSchur n l‖) +
            (busWeight u s (n.1 - l.1) * ‖B.toSchur n l‖) *
              (u (k.1 - n.1) * ‖A.toSchur k n‖)) := by ring
      _ ≤ (2 : ℝ) ^ s * (‖A.toJaffard‖ * (u (n.1 - l.1) * ‖B.toSchur n l‖) +
            ‖B.toJaffard‖ * (u (k.1 - n.1) * ‖A.toSchur k n‖)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hA hnn1)
              (mul_le_mul_of_nonneg_right hB hnn2)) h2snn
  have hts : ∑' n : X, busWeight u s (k.1 - l.1) * ‖A.toSchur k n ∘L B.toSchur n l‖ ≤
      (2 : ℝ) ^ s * (‖A.toJaffard‖ * ‖B.toSchur‖ + ‖B.toJaffard‖ * ‖A.toSchur‖) := by
    refine ((hmul_sum.mul_left _).tsum_le_tsum hpt hmaj).trans ?_
    rw [tsum_mul_left,
      ((SchurMatrix.summable_col_norm_of_one B.toSchur l).mul_left ‖A.toJaffard‖).tsum_add
        ((SchurMatrix.summable_row_norm_of_one A.toSchur k).mul_left ‖B.toJaffard‖),
      tsum_mul_left, tsum_mul_left]
    gcongr
    · exact SchurMatrix.tsum_col_norm_le_of_one B.toSchur l
    · exact SchurMatrix.tsum_row_norm_le_of_one A.toSchur k
  calc busWeight u s (k.1 - l.1) * ‖opMatrixMul A.toSchur.toMatrix B.toSchur.toMatrix k l‖
      = busWeight u s (k.1 - l.1) * ‖∑' n : X, A.toSchur k n ∘L B.toSchur n l‖ := by
        rw [opMatrixMul_apply]; rfl
    _ ≤ busWeight u s (k.1 - l.1) * ∑' n : X, ‖A.toSchur k n ∘L B.toSchur n l‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hmul_sum) hpos
    _ = ∑' n : X, busWeight u s (k.1 - l.1) * ‖A.toSchur k n ∘L B.toSchur n l‖ :=
        tsum_mul_left.symm
    _ ≤ (2 : ℝ) ^ s * (‖A.toJaffard‖ * ‖B.toSchur‖ + ‖B.toJaffard‖ * ‖A.toSchur‖) := hts

lemma bus_mul_bound_aux (A B : BusMatrix u s X H) :
    jaffardENorm (busWeight u s) X (A.toSchur * B.toSchur).toMatrix ≤
      ENNReal.ofReal ((2 : ℝ) ^ s *
        (‖A.toJaffard‖ * ‖B.toSchur‖ + ‖B.toJaffard‖ * ‖A.toSchur‖)) := by
  have hmat : (A.toSchur * B.toSchur).toMatrix =
      opMatrixMul A.toSchur.toMatrix B.toSchur.toMatrix := funext₂ fun k l ↦ by
    change (A.toSchur * B.toSchur) k l = _; rw [SchurMatrix.mul_apply, opMatrixMul_apply]; rfl
  rw [hmat]; exact jaffardENorm_bus_mul_le A B

instance instMul : Mul (BusMatrix u s X H) :=
  ⟨fun A B ↦ ⟨A.toSchur * B.toSchur, JaffardMatrix.ofMatrix (A.toSchur * B.toSchur).toMatrix
    ((bus_mul_bound_aux A B).trans_lt ENNReal.ofReal_lt_top), rfl⟩⟩

@[simp, grind =] theorem mul_toSchur (A B : BusMatrix u s X H) :
    (A * B).toSchur = A.toSchur * B.toSchur := rfl

@[simp, grind =] theorem mul_apply (A B : BusMatrix u s X H) (k l : X) :
    (A * B) k l = ∑' n : X, A k n ∘L B n l := by
  change (A.toSchur * B.toSchur) k l = _; rw [SchurMatrix.mul_apply]; rfl

lemma norm_toJaffard_mul_le (A B : BusMatrix u s X H) :
    ‖(A * B).toJaffard‖ ≤
      (2 : ℝ) ^ s * (‖A.toJaffard‖ * ‖B.toSchur‖ + ‖B.toJaffard‖ * ‖A.toSchur‖) :=
  JaffardMatrix.norm_le_of_jaffardENorm_le (by positivity) _ (bus_mul_bound_aux A B)

section CompleteRing

variable [CompleteSpace H]

instance instNormedRing : NormedRing (BusMatrix u s X H) :=
  { instNormedAddCommGroup with
    mul := (· * ·)
    one := 1
    npow := @npowRec _ ⟨(1 : BusMatrix u s X H)⟩ ⟨(· * ·)⟩
    mul_assoc := fun A B D ↦ ext fun k l ↦ by
      change ((A.toSchur * B.toSchur) * D.toSchur) k l =
        (A.toSchur * (B.toSchur * D.toSchur)) k l
      rw [mul_assoc]
    one_mul := fun A ↦ ext fun k l ↦ by change (1 * A.toSchur) k l = A.toSchur k l; rw [one_mul]
    mul_one := fun A ↦ ext fun k l ↦ by change (A.toSchur * 1) k l = A.toSchur k l; rw [mul_one]
    left_distrib := fun A B D ↦ ext fun k l ↦ by
      change (A.toSchur * (B.toSchur + D.toSchur)) k l =
        (A.toSchur * B.toSchur + A.toSchur * D.toSchur) k l
      rw [mul_add]
    right_distrib := fun A B D ↦ ext fun k l ↦ by
      change ((A.toSchur + B.toSchur) * D.toSchur) k l =
        (A.toSchur * D.toSchur + B.toSchur * D.toSchur) k l
      rw [add_mul]
    zero_mul := fun A ↦ ext fun k l ↦ by
      change ((0 : SchurMatrix u 1 X H) * A.toSchur) k l = (0 : BusMatrix u s X H) k l
      rw [zero_mul]; rfl
    mul_zero := fun A ↦ ext fun k l ↦ by
      change (A.toSchur * (0 : SchurMatrix u 1 X H)) k l = (0 : BusMatrix u s X H) k l
      rw [mul_zero]; rfl
    dist_eq := fun _ _ ↦ dist_eq_norm_neg_add _ _
    norm_mul_le := fun A B ↦ by
      have hS : ‖A.toSchur * B.toSchur‖ ≤ ‖A.toSchur‖ * ‖B.toSchur‖ :=
        SchurMatrix.norm_mul_le A.toSchur B.toSchur
      have hJ := norm_toJaffard_mul_le A B
      rw [norm_def, norm_def, norm_def, mul_toSchur]
      have h2s : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
      calc (2 : ℝ) ^ s * ‖A.toSchur * B.toSchur‖ + ‖(A * B).toJaffard‖
          ≤ (2 : ℝ) ^ s * (‖A.toSchur‖ * ‖B.toSchur‖) +
              (2 : ℝ) ^ s * (‖A.toJaffard‖ * ‖B.toSchur‖ + ‖B.toJaffard‖ * ‖A.toSchur‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hS h2s) hJ
        _ ≤ ((2 : ℝ) ^ s * ‖A.toSchur‖ + ‖A.toJaffard‖) *
              ((2 : ℝ) ^ s * ‖B.toSchur‖ + ‖B.toJaffard‖) := by
            have h1 : (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
              rw [two_mul, Real.rpow_add (by norm_num)]
            have hpos_sq : ‖A.toSchur‖ * ‖B.toSchur‖ * (2 : ℝ) ^ s ≤
                ‖A.toSchur‖ * ‖B.toSchur‖ * ((2 : ℝ) ^ s * (2 : ℝ) ^ s) := by
              gcongr; exact le_mul_of_one_le_right h2s (Real.one_le_rpow (by norm_num) hs.out)
            have hAB : 0 ≤ ‖A.toJaffard‖ * ‖B.toJaffard‖ :=
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
            linarith }

instance instNormedAlgebra : NormedAlgebra ℂ (BusMatrix u s X H) :=
  { Algebra.ofModule
      (fun c A B ↦ ext fun k l ↦ by
        change ((c • A.toSchur) * B.toSchur) k l = (c • (A.toSchur * B.toSchur)) k l
        rw [smul_mul_assoc])
      (fun c A B ↦ ext fun k l ↦ by
        change (A.toSchur * (c • B.toSchur)) k l = (c • (A.toSchur * B.toSchur)) k l
        rw [mul_smul_comm]) with
    norm_smul_le := norm_smul_le }

instance instStarRing : StarRing (BusMatrix u s X H) where
  star A := ⟨star A.toSchur, star A.toJaffard, funext₂ fun k l ↦ by
    change (star A.toSchur) k l = (star A.toJaffard) k l
    rw [SchurMatrix.star_apply, JaffardMatrix.star_apply, toSchur_apply, toJaffard_apply]⟩
  star_involutive A := ext fun k l ↦ by
    change star (star A.toSchur) k l = A.toSchur k l; rw [star_star]
  star_mul A B := ext fun k l ↦ by
    rw [← toSchur_apply, ← toSchur_apply]
    change (star (A.toSchur * B.toSchur)) k l =
      ((star B.toSchur) * (star A.toSchur)) k l
    rw [star_mul]
  star_add A B := ext fun k l ↦ by
    rw [← toSchur_apply, ← toSchur_apply]
    change (star (A.toSchur + B.toSchur)) k l = (star A.toSchur + star B.toSchur) k l
    rw [star_add]

@[simp, grind =] theorem star_apply (A : BusMatrix u s X H) (k l : X) :
    (star A) k l = (A l k).adjoint := by
  change (star A.toSchur) k l = _; rw [SchurMatrix.star_apply]; rfl

instance instStarModule : StarModule ℂ (BusMatrix u s X H) where
  star_smul c A := ext fun k l ↦ by
    change star (c • A.toSchur) k l = (star c • star A.toSchur) k l; rw [star_smul]

instance instNormedStarGroup : NormedStarGroup (BusMatrix u s X H) where
  norm_star_le A := by
    rw [norm_def, norm_def]
    change (2 : ℝ) ^ s * ‖star A.toSchur‖ + ‖star A.toJaffard‖ ≤ _
    rw [SchurMatrix.norm_star_eq, JaffardMatrix.norm_star_eq]

/-- Continuous injective unital `⋆`-algebra homomorphism `BusMatrix u s X H →⋆ₐ[ℂ] S_u^1`. -/
def toSchurStarAlgHom : BusMatrix u s X H →⋆ₐ[ℂ] SchurMatrix u 1 X H where
  toFun := BusMatrix.toSchur
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl
  map_star' _ := rfl

@[simp, grind =] theorem toSchurStarAlgHom_apply (A : BusMatrix u s X H) :
    toSchurStarAlgHom A = A.toSchur := by
  rw [toSchurStarAlgHom]; rfl

/-- Continuous injective unital `⋆`-algebra homomorphism
`BusMatrix u s X H →⋆ₐ[ℂ] B(ℓ²(X; H))`. -/
def toOpStarAlgHom : BusMatrix u s X H →⋆ₐ[ℂ] BoundedHilbertSeqOp X H :=
  (SchurMatrix.toOpStarAlgHom (d := d) (ν := u) (X := X) (H := H)).comp
    (toSchurStarAlgHom (u := u) (s := s) (X := X) (H := H))

@[simp, grind =] theorem toOpStarAlgHom_apply (A : BusMatrix u s X H) :
    (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) A =
      (SchurMatrix.toOpStarAlgHom (d := d) (ν := u) (X := X) (H := H)) A.toSchur := by
  rw [toOpStarAlgHom]; rfl

theorem toOpStarAlgHom_injective :
    Function.Injective (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) :=
  fun A B h ↦
    let hS : A.toSchur = B.toSchur := SchurMatrix.toOpStarAlgHom_injective h
    ext fun k l ↦ by rw [← toSchur_apply, hS, toSchur_apply]

theorem continuous_toOpStarAlgHom :
    Continuous (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) := by
  have hcontS : Continuous (fun A : BusMatrix u s X H ↦ A.toSchur) := by
    let L : BusMatrix u s X H →ₗ[ℂ] SchurMatrix u 1 X H :=
      { toFun := BusMatrix.toSchur, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact (L.mkContinuous ((2 : ℝ) ^ (-s)) fun A ↦ by
      have h2 := A.norm_toSchur_le
      calc ‖A.toSchur‖ = (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ s * ‖A.toSchur‖) := by
            rw [← mul_assoc, Real.rpow_neg (by norm_num), inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ (-s) * ‖A‖ := mul_le_mul_of_nonneg_left h2 (by positivity)).continuous
  exact (SchurMatrix.continuous_toOpStarAlgHom (d := d) (ν := u) (X := X) (H := H)).comp hcontS

/-- `BusMatrix u s X H` packaged as a `SolidMatrixAlgebra` (`\label{Buslemma}`, Lemma 4.3). -/
def solidMatrixAlgebra : SolidMatrixAlgebra X H where
  Carrier := BusMatrix u s X H
  toOp := toOpStarAlgHom
  toOp_injective := toOpStarAlgHom_injective
  toOp_continuous := continuous_toOpStarAlgHom
  solid a M hM := by
    have hM' : ∀ k l : X, ‖M k l‖ ≤ ‖a.toSchur k l‖ := fun k l ↦ by
      have hkl := hM k l
      change ‖M k l‖ ≤
        ‖InnerProductSpace.opMatrix ((toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) a)
          k l‖ at hkl
      rwa [toOpStarAlgHom_apply, SchurMatrix.toOpStarAlgHom_apply,
        SchurMatrix.opMatrix_toOpCLM_apply] at hkl
    have hS : schurENorm u 1 X M ≤ ENNReal.ofReal ‖a.toSchur‖ := by
      rw [SchurMatrix.ofReal_norm_eq_schurENorm]
      exact schurENorm_mono (fun x ↦ (hu.out.isPosWeight x).le) 1 hM'
    have hJ : jaffardENorm (busWeight u s) X M ≤ ENNReal.ofReal ‖a.toJaffard‖ := by
      rw [JaffardMatrix.ofReal_norm_eq_jaffardENorm]
      refine jaffardENorm_mono (fun x ↦ (isPosWeight_busWeight u hu.out s x).le) fun k l ↦ ?_
      change ‖M k l‖ ≤ ‖a.toJaffard k l‖
      rw [toJaffard_apply, ← toSchur_apply]
      exact hM' k l
    let b : BusMatrix u s X H :=
      ofMatrix M (hS.trans_lt ENNReal.ofReal_lt_top) (hJ.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨b, funext₂ fun k l ↦ ?_, ?_⟩
    · rw [toOpStarAlgHom_apply, SchurMatrix.toOpStarAlgHom_apply,
        SchurMatrix.opMatrix_toOpCLM_apply]
      rfl
    · rw [norm_def, norm_def]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (SchurMatrix.norm_le_of_schurENorm_le (norm_nonneg _) _ hS) (by positivity))
        (JaffardMatrix.norm_le_of_jaffardENorm_le (norm_nonneg _) _ hJ)

end CompleteRing

section BrandenburgTheorem

variable [CompleteSpace H]

private lemma tendsto_rpow_inv_two_mul_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((2 * n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((2 * n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow (a := c) (b := (0 : ℝ)) hc.ne').tendsto.comp h0

/-- **Brandenburg's inequality**:
`‖A ^ (2 * n)‖_{B_{u,s}} ≤ 2^(s + 1) * ‖A^n‖_{S_u^1} * ‖A^n‖_{B_{u,s}}`. -/
theorem brandenburg_pow_two_mul_norm_le (A : BusMatrix u s X H) (n : ℕ) :
    ‖A ^ (2 * n)‖ ≤ (2 : ℝ) ^ (s + 1) * ‖(A ^ n).toSchur‖ * ‖A ^ n‖ := by
  have hpow : A ^ (2 * n) = (A ^ n) * (A ^ n) := by rw [two_mul, pow_add]
  rw [hpow]
  have hJ : ‖((A ^ n) * (A ^ n)).toJaffard‖ ≤
      (2 : ℝ) ^ (s + 1) * ‖(A ^ n).toJaffard‖ * ‖(A ^ n).toSchur‖ := by
    have h0 := norm_toJaffard_mul_le (A ^ n) (A ^ n)
    refine h0.trans_eq ?_
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hS : ‖((A ^ n) * (A ^ n)).toSchur‖ ≤ ‖(A ^ n).toSchur‖ ^ 2 := by
    rw [mul_toSchur]; exact (SchurMatrix.norm_mul_le _ _).trans_eq (sq _).symm
  have h2s : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h2s_nn : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
  rw [norm_def, norm_def]
  calc (2 : ℝ) ^ s * ‖((A ^ n) * (A ^ n)).toSchur‖ + ‖((A ^ n) * (A ^ n)).toJaffard‖
      ≤ (2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ ^ 2 +
          (2 : ℝ) ^ (s + 1) * ‖(A ^ n).toJaffard‖ * ‖(A ^ n).toSchur‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hS h2s_nn) hJ
    _ ≤ (2 : ℝ) ^ (s + 1) * ‖(A ^ n).toSchur‖ *
          ((2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ + ‖(A ^ n).toJaffard‖) := by
        have h12 : 1 ≤ 2 * (2 : ℝ) ^ s := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.out
          linarith
        have h1 : (2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ ^ 2 ≤
            2 * (2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ * ((2 : ℝ) ^ s * ‖(A ^ n).toSchur‖) := by
          have hsq : 0 ≤ (2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ ^ 2 := by positivity
          calc (2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ ^ 2
              ≤ (2 * (2 : ℝ) ^ s) * ((2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ ^ 2) :=
                le_mul_of_one_le_left hsq h12
            _ = 2 * (2 : ℝ) ^ s * ‖(A ^ n).toSchur‖ * ((2 : ℝ) ^ s * ‖(A ^ n).toSchur‖) := by
                ring
        rw [h2s]; linarith

/-- **Theorem 4.4 (`\label{Busthm}`, Brandenburg's spectral-invariance
theorem)**: if `X` is relatively separated, `u` is admissible with `u(x) ≥ (1 + ‖x‖)^δ` for some
`δ > 0`, and `s ≥ 0`, then `r_{B_{u,s}}(A) = r_{B(ℓ²(X; H))}(A)` for all self-adjoint
`A ∈ B_{u,s}`, `B_{u,s}` forms a Wiener pair in `B(ℓ²(X; H))`, and `B_{u,s}` is a symmetric
Banach `⋆`-algebra. -/
theorem brandenburg_spectralRadius_eq (hX : WeightSpace.IsRelativelySeparated X)
    {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ x : EuclideanSpace ℝ (Fin d), WeightSpace.polyWeight δ x ≤ u x)
    (A : BusMatrix u s X H) (hA_sa : IsSelfAdjoint A) :
    spectralRadius ℂ A =
      spectralRadius ℂ ((toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) A) := by
  have hle_S : gelfandRadius A ≤ gelfandRadius A.toSchur := by
    by_cases hg0 : gelfandRadius A = 0
    · rw [hg0]; exact gelfandRadius_nonneg _
    have hg_pos : 0 < gelfandRadius A :=
      lt_of_le_of_ne (gelfandRadius_nonneg A) (Ne.symm hg0)
    have hpow_le (n : ℕ) (hn : 1 ≤ n) :
        gelfandRadius A ≤ ((2 : ℝ) ^ (s + 1)) ^ ((2 * n : ℝ)⁻¹) *
          (‖A.toSchur ^ n‖ ^ ((n : ℝ)⁻¹)) ^ (1 / 2 : ℝ) *
          (‖A ^ n‖ ^ ((n : ℝ)⁻¹)) ^ (1 / 2 : ℝ) := by
      have h2n0 : 2 * n ≠ 0 := by omega
      have hbr := brandenburg_pow_two_mul_norm_le A n
      have hSn : (A ^ n).toSchur = A.toSchur ^ n := by
        change (toSchurStarAlgHom (u := u) (s := s) (X := X) (H := H)) (A ^ n) = _
        rw [map_pow]; rfl
      rw [hSn] at hbr
      have hg2n : gelfandRadius A ^ (2 * n) ≤
          (2 : ℝ) ^ (s + 1) * ‖A.toSchur ^ n‖ * ‖A ^ n‖ := by
        rw [← gelfandRadius_pow_of_ne_zero A h2n0]
        exact (gelfandRadius_le_norm (A ^ (2 * n))).trans hbr
      have hrt := Real.rpow_le_rpow (by positivity) hg2n (by positivity : (0 : ℝ) ≤ (2 * n : ℝ)⁻¹)
      have hlhs : (gelfandRadius A ^ (2 * n)) ^ ((2 * n : ℝ)⁻¹) = gelfandRadius A := by
        rw [← Real.rpow_natCast (gelfandRadius A) (2 * n), ← Real.rpow_mul (gelfandRadius_nonneg A)]
        push_cast
        rw [mul_inv_cancel₀ (by positivity : (2 * (n : ℝ)) ≠ 0), Real.rpow_one]
      have hrhs : ((2 : ℝ) ^ (s + 1) * ‖A.toSchur ^ n‖ * ‖A ^ n‖) ^ ((2 * n : ℝ)⁻¹) =
          ((2 : ℝ) ^ (s + 1)) ^ ((2 * n : ℝ)⁻¹) *
            (‖A.toSchur ^ n‖ ^ ((n : ℝ)⁻¹)) ^ (1 / 2 : ℝ) *
            (‖A ^ n‖ ^ ((n : ℝ)⁻¹)) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (norm_nonneg _),
          Real.mul_rpow (by positivity) (norm_nonneg _),
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
        simp_rw [show (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ * (1 / 2 : ℝ) by ring]
      rwa [hlhs, hrhs] at hrt
    have hlim : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (s + 1)) ^ ((2 * n : ℝ)⁻¹) *
        (‖A.toSchur ^ n‖ ^ ((n : ℝ)⁻¹)) ^ (1 / 2 : ℝ) *
        (‖A ^ n‖ ^ ((n : ℝ)⁻¹)) ^ (1 / 2 : ℝ)) atTop
        (𝓝 (1 * gelfandRadius A.toSchur ^ (1 / 2 : ℝ) * gelfandRadius A ^ (1 / 2 : ℝ))) :=
      ((tendsto_rpow_inv_two_mul_one (by positivity)).mul
        ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).tendsto.comp
          (tendsto_gelfandRadius A.toSchur))).mul
        ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).tendsto.comp
          (tendsto_gelfandRadius A))
    have hsq : gelfandRadius A ≤ gelfandRadius A.toSchur ^ (1 / 2 : ℝ) *
        gelfandRadius A ^ (1 / 2 : ℝ) := by
      have := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hpow_le⟩)
      simpa only [one_mul] using this
    have hpos_half : 0 < gelfandRadius A ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hg_pos _
    have hsq2 : gelfandRadius A ^ (1 / 2 : ℝ) * gelfandRadius A ^ (1 / 2 : ℝ) ≤
        gelfandRadius A.toSchur ^ (1 / 2 : ℝ) * gelfandRadius A ^ (1 / 2 : ℝ) := by
      calc gelfandRadius A ^ (1 / 2 : ℝ) * gelfandRadius A ^ (1 / 2 : ℝ)
          = gelfandRadius A ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) :=
            (Real.rpow_add hg_pos _ _).symm
        _ = gelfandRadius A := by norm_num
        _ ≤ gelfandRadius A.toSchur ^ (1 / 2 : ℝ) * gelfandRadius A ^ (1 / 2 : ℝ) := hsq
    have hle_half := le_of_mul_le_mul_right hsq2 hpos_half
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (gelfandRadius_nonneg _) _) hle_half
      (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← Real.rpow_mul (gelfandRadius_nonneg _), ← Real.rpow_mul (gelfandRadius_nonneg _),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h2
  have hsp_le : spectralRadius ℂ A ≤ spectralRadius ℂ A.toSchur := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
    exact ENNReal.ofReal_le_ofReal hle_S
  set δ' : ℝ := min δ 1
  have hδ' : δ' ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hδ zero_lt_one, min_le_right _ _⟩
  have hweak : ∃ δ₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ x : EuclideanSpace ℝ (Fin d), C * WeightSpace.polyWeight δ₀ x ≤ u x :=
    ⟨δ', hδ', 1, zero_lt_one, fun x ↦ by
      rw [one_mul, WeightSpace.polyWeight_apply]
      have h1x : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
      exact (Real.rpow_le_rpow_of_exponent_le h1x (min_le_left δ 1)).trans
        (by simpa only [WeightSpace.polyWeight_apply] using hdom x)⟩
  have hS_sa : IsSelfAdjoint A.toSchur := by
    rw [isSelfAdjoint_iff]
    exact SchurMatrix.ext fun k l ↦ by
      have h := congrArg (fun M : BusMatrix u s X H ↦ M k l) hA_sa.star_eq
      change star A.toSchur k l = A.toSchur k l; exact h
  have hS_eq := SchurMatrix.schur_spectralRadius_eq hX hu.out hweak A.toSchur hS_sa
  have hge :
      spectralRadius ℂ ((toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) A) ≤
        spectralRadius ℂ A :=
    StarAlgebra.spectralRadius_map_le_of_algHom
      (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)).toAlgHom A
  rw [toOpStarAlgHom_apply, ← hS_eq] at hge ⊢
  exact le_antisymm hsp_le hge

theorem brandenburg_isWienerPair
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ x : EuclideanSpace ℝ (Fin d), WeightSpace.polyWeight δ x ≤ u x) :
    IsWienerPair (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)).toAlgHom := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp X H) :=
    isSymmetricStarAlgebra_boundedOp X H
  exact (isWienerPair_and_isSymmetric_of_spectralRadius_le
    (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H)) toOpStarAlgHom_injective
    fun A hA ↦ (brandenburg_spectralRadius_eq hX hδ hdom A hA).le).1

theorem brandenburg_isSymmetricStarAlgebra
    (hX : WeightSpace.IsRelativelySeparated X) {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ x : EuclideanSpace ℝ (Fin d), WeightSpace.polyWeight δ x ≤ u x) :
    StarAlgebra.IsSymmetricStarAlgebra (BusMatrix u s X H) := by
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp X H) :=
    isSymmetricStarAlgebra_boundedOp X H
  exact isSymmetricStarAlgebra_of_isWienerPair
    (toOpStarAlgHom (u := u) (s := s) (X := X) (H := H))
    (brandenburg_isWienerPair hX hδ hdom)

end BrandenburgTheorem
end WithAdmissibleInstances

private lemma bus_row_schur_le [Fact (∀ x, 0 < busWeight u s x)]
    (hX : WeightSpace.IsRelativelySeparated X) (hsd : (d : ℝ) < s)
    {M : ℝ} (hMb : ∀ y : EuclideanSpace ℝ (Fin d), ∑' l : X, (1 + ‖y - l.1‖) ^ (-s) ≤ M)
    (A : JaffardMatrix (busWeight u s) X H) (k : X) :
    ∑' l : X, ENNReal.ofReal (u (k.1 - l.1) * ‖A k l‖) ≤ ENNReal.ofReal (M * ‖A‖) := by
  have hs1 : Summable fun l : X ↦ (1 + ‖k.1 - l.1‖) ^ (-s) :=
    hX.summable_one_add_norm_rpow_neg hsd k.1
  have hterm (l : X) : u (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-s) := by
    have hbw := A.weight_mul_norm_apply_le_norm k l
    have hpos : 0 < (1 + ‖k.1 - l.1‖) ^ s := by positivity
    rw [busWeight_apply, mul_assoc] at hbw
    have h1 : u (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ * ((1 + ‖k.1 - l.1‖) ^ s)⁻¹ := by
      calc u (k.1 - l.1) * ‖A k l‖
          = (1 + ‖k.1 - l.1‖) ^ s * (u (k.1 - l.1) * ‖A k l‖) *
              ((1 + ‖k.1 - l.1‖) ^ s)⁻¹ := by
            rw [mul_comm ((1 + ‖k.1 - l.1‖) ^ s), mul_inv_cancel_right₀ hpos.ne']
        _ ≤ ‖A‖ * ((1 + ‖k.1 - l.1‖) ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
    simpa only [← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k.1 - l.1‖)] using h1
  calc ∑' l : X, ENNReal.ofReal (u (k.1 - l.1) * ‖A k l‖)
      ≤ ∑' l : X, ENNReal.ofReal (‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-s)) :=
        tsum_le_tsum fun l ↦ ENNReal.ofReal_le_ofReal (hterm l)
    _ = ENNReal.ofReal (∑' l : X, ‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-s)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (norm_nonneg A) (by positivity))
          (hs1.mul_left ‖A‖)).symm
    _ ≤ ENNReal.ofReal (M * ‖A‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, mul_comm ‖A‖]
        exact mul_le_mul_of_nonneg_right (hMb k.1) (norm_nonneg A)

private lemma bus_col_schur_le [Fact (∀ x, 0 < busWeight u s x)]
    (hX : WeightSpace.IsRelativelySeparated X)
    (hu : WeightSpace.IsAdmissibleWeight u) (hsd : (d : ℝ) < s)
    {M : ℝ} (hMb : ∀ y : EuclideanSpace ℝ (Fin d), ∑' l : X, (1 + ‖y - l.1‖) ^ (-s) ≤ M)
    (A : JaffardMatrix (busWeight u s) X H) (l : X) :
    ∑' k : X, ENNReal.ofReal (u (k.1 - l.1) * ‖A k l‖) ≤ ENNReal.ofReal (M * ‖A‖) := by
  have hsym : (fun k : X ↦ ENNReal.ofReal (u (k.1 - l.1) * ‖A k l‖)) =
      fun k : X ↦ ENNReal.ofReal (u (l.1 - k.1) * ‖A k l‖) := funext fun k ↦ by
    rw [← hu.isSymmWeight (k.1 - l.1), neg_sub]
  have hs1 : Summable fun k : X ↦ (1 + ‖l.1 - k.1‖) ^ (-s) :=
    hX.summable_one_add_norm_rpow_neg hsd l.1
  have hterm (k : X) : u (l.1 - k.1) * ‖A k l‖ ≤ ‖A‖ * (1 + ‖l.1 - k.1‖) ^ (-s) := by
    have hbw := A.weight_mul_norm_apply_le_norm k l
    have hpos : 0 < (1 + ‖l.1 - k.1‖) ^ s := by positivity
    rw [busWeight_apply, ← hu.isSymmWeight (k.1 - l.1), neg_sub,
      show ‖k.1 - l.1‖ = ‖l.1 - k.1‖ from norm_sub_rev _ _, mul_assoc] at hbw
    have h1 : u (l.1 - k.1) * ‖A k l‖ ≤ ‖A‖ * ((1 + ‖l.1 - k.1‖) ^ s)⁻¹ := by
      calc u (l.1 - k.1) * ‖A k l‖
          = (1 + ‖l.1 - k.1‖) ^ s * (u (l.1 - k.1) * ‖A k l‖) *
              ((1 + ‖l.1 - k.1‖) ^ s)⁻¹ := by
            rw [mul_comm ((1 + ‖l.1 - k.1‖) ^ s), mul_inv_cancel_right₀ hpos.ne']
        _ ≤ ‖A‖ * ((1 + ‖l.1 - k.1‖) ^ s)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
    simpa only [← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖l.1 - k.1‖)] using h1
  rw [hsym]
  calc ∑' k : X, ENNReal.ofReal (u (l.1 - k.1) * ‖A k l‖)
      ≤ ∑' k : X, ENNReal.ofReal (‖A‖ * (1 + ‖l.1 - k.1‖) ^ (-s)) :=
        tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hterm k)
    _ = ENNReal.ofReal (∑' k : X, ‖A‖ * (1 + ‖l.1 - k.1‖) ^ (-s)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg A) (by positivity))
          (hs1.mul_left ‖A‖)).symm
    _ ≤ ENNReal.ofReal (M * ‖A‖) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, mul_comm ‖A‖]
        exact mul_le_mul_of_nonneg_right (hMb l.1) (norm_nonneg A)

/-- **Moreover part of Lemma 4.3**: when `s > d` and `X` is relatively
separated, `J_{u·ν_s} ⊆ S_u^1` continuously and `B_{u,s}` equals `J_{u·ν_s}` with equivalent
norms `‖A‖_{J_{u·ν_s}} ≤ ‖A‖_{B_{u,s}} ≤ (2^s * M + 1) * ‖A‖_{J_{u·ν_s}}`. -/
theorem jaffard_subset_bus_of_gt_dim (hX : WeightSpace.IsRelativelySeparated X)
    (hu : WeightSpace.IsAdmissibleWeight u) (hsd : (d : ℝ) < s) :
    ∃ M > 0, ∀ A : JaffardMatrix (busWeight u s) X H,
      schurENorm u 1 X A.toMatrix ≤ ENNReal.ofReal (M * ‖A‖) ∧
        ∀ B : BusMatrix u s X H, B.toJaffard = A →
          ‖A‖ ≤ ‖B‖ ∧ ‖B‖ ≤ ((2 : ℝ) ^ s * M + 1) * ‖A‖ := by
  let _ : Fact (∀ x, 0 < u x) := ⟨hu.isPosWeight⟩
  let _ : Fact (∀ x, 0 < busWeight u s x) := ⟨isPosWeight_busWeight u hu s⟩
  let _ : Fact (WeightSpace.IsAdmissibleWeight u) := ⟨hu⟩
  obtain ⟨M, hM_pos, hMb⟩ := separatedlemma_a_le hX hsd
  refine ⟨M, hM_pos, fun A ↦ ?_⟩
  have hS : schurENorm u 1 X A.toMatrix ≤ ENNReal.ofReal (M * ‖A‖) := by
    rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
    exact ⟨iSup_le (bus_row_schur_le hX hsd hMb A), iSup_le (bus_col_schur_le hX hu hsd hMb A)⟩
  refine ⟨hS, fun B hBA ↦ ⟨hBA ▸ B.norm_toJaffard_le, ?_⟩⟩
  have hS_le : ‖B.toSchur‖ ≤ M * ‖A‖ := by
    refine SchurMatrix.norm_le_of_schurENorm_le (mul_nonneg hM_pos.le (norm_nonneg A)) _ ?_
    have hm : B.toSchur.toMatrix = A.toMatrix := by rw [B.matrix_eq, hBA]
    rwa [hm]
  rw [norm_def, hBA]
  nlinarith [mul_le_mul_of_nonneg_left hS_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s)]

end AlgebraAndLemma43

end BusMatrix

/-! ### 4. Jaffard's Lemma (`\label{Jaffardinverseclosed}`, Corollary 4.5) -/

section JaffardsLemma

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def jaffardSplitDelta (d : ℕ) (s : ℝ) : ℝ := min ((s - d) / 2) (1 / 2)

private lemma jaffardSplitDelta_pos {s : ℝ} (hs : (d : ℝ) < s) : 0 < jaffardSplitDelta d s :=
  lt_min (div_pos (sub_pos.mpr hs) two_pos) (by norm_num)

private lemma jaffardSplitRest_gt_dim {s : ℝ} (hs : (d : ℝ) < s) :
    (d : ℝ) < s - jaffardSplitDelta d s := by
  have hle : jaffardSplitDelta d s ≤ (s - d) / 2 := min_le_left _ _; linarith

private lemma busWeight_split_eq {s : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    busWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))
      (s - jaffardSplitDelta d s) x = WeightSpace.polyWeight s x := by
  rw [busWeight_apply, WeightSpace.polyWeight_apply, WeightSpace.polyWeight_apply,
    ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖)]
  ring_nf

/-- Solid unital Banach `⋆`-algebra realization of `J_s(X; B(H))` (`s > d`) via splitting
`s = δ + (s - δ)` (`0 < δ ≤ 1/2`, `s - δ > d`) inside `B_{ν_δ, s - δ}(X; B(H))`. -/
def jaffardSolidMatrixAlgebra (_hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) : SolidMatrixAlgebra X H :=
  let δ := jaffardSplitDelta d s
  let s' := s - δ
  have hδ : 0 < δ := jaffardSplitDelta_pos hs
  have hs' : (d : ℝ) < s' := jaffardSplitRest_gt_dim hs
  let _ : Fact (WeightSpace.IsAdmissibleWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) :=
    ⟨WeightSpace.isAdmissibleWeight_polyWeight hδ.le⟩
  let _ : Fact (0 ≤ s') := ⟨(Nat.cast_nonneg d).trans hs'.le⟩
  BusMatrix.solidMatrixAlgebra
    (u := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) (s := s')

omit [CompleteSpace H] in
private lemma jaffardENorm_bus_lt_of_bound (s : ℝ)
    (M : OpMatrix X H) {C : ℝ} (hbd : ∀ k l : X, ‖M k l‖ ≤ C * (1 + ‖k.1 - l.1‖) ^ (-s)) :
    jaffardENorm (busWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d))
      (jaffardSplitDelta d s)) (s - jaffardSplitDelta d s)) X M < ∞ := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := max C 0))
  rw [jaffardENorm_def]
  refine iSup₂_le fun k l ↦ ENNReal.ofReal_le_ofReal ?_
  rw [busWeight_split_eq, WeightSpace.polyWeight_apply]
  have hpos : 0 < (1 + ‖k.1 - l.1‖) ^ s := by positivity
  have hle : (1 + ‖k.1 - l.1‖) ^ s * ‖M k l‖ ≤ C := by
    refine (mul_le_mul_of_nonneg_left (hbd k l) hpos.le).trans_eq ?_
    rw [mul_comm C _, ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + ‖k.1 - l.1‖),
      add_neg_cancel, Real.rpow_zero, one_mul]
  exact hle.trans (le_max_left _ _)

private noncomputable def busMatrixOfJaffardENorm (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (M : OpMatrix X H)
    (hJ : jaffardENorm (busWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d))
      (jaffardSplitDelta d s)) (s - jaffardSplitDelta d s)) X M < ∞) :
    BusMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))
      (s - jaffardSplitDelta d s) X H :=
  let hu : WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d))
      (jaffardSplitDelta d s)) :=
    WeightSpace.isAdmissibleWeight_polyWeight (jaffardSplitDelta_pos hs).le
  let _ : Fact (WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu⟩
  let _ : Fact (0 ≤ s - jaffardSplitDelta d s) :=
    ⟨(Nat.cast_nonneg d).trans (jaffardSplitRest_gt_dim hs).le⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s) x) := ⟨hu.isPosWeight⟩
  let _ : Fact (WeightSpace.IsSubmultWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu.isSubmultWeight⟩
  let _ : Fact (WeightSpace.IsSymmWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu.isSymmWeight⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < busWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s)) (s - jaffardSplitDelta d s) x) :=
    ⟨isPosWeight_busWeight _ hu _⟩
  let J_spec := BusMatrix.jaffard_subset_bus_of_gt_dim (H := H) hX hu (jaffardSplitRest_gt_dim hs)
  BusMatrix.ofMatrix M
    (((Classical.choose_spec J_spec).2 (JaffardMatrix.ofMatrix M hJ)).1.trans_lt
      ENNReal.ofReal_lt_top)
    hJ

private lemma busMatrixOfJaffardENorm_toOp_mat (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (M : OpMatrix X H)
    (hJ : jaffardENorm (busWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d))
      (jaffardSplitDelta d s)) (s - jaffardSplitDelta d s)) X M < ∞) :
    let _ : Fact (WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight
        (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) :=
      ⟨WeightSpace.isAdmissibleWeight_polyWeight (jaffardSplitDelta_pos hs).le⟩
    let _ : Fact (0 ≤ s - jaffardSplitDelta d s) :=
      ⟨(Nat.cast_nonneg d).trans (jaffardSplitRest_gt_dim hs).le⟩
    InnerProductSpace.opMatrix (BusMatrix.toOpStarAlgHom
      (u := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))
      (s := s - jaffardSplitDelta d s) (X := X) (H := H)
      (busMatrixOfJaffardENorm hX hs M hJ)) = M := by
  let hu : WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d))
      (jaffardSplitDelta d s)) :=
    WeightSpace.isAdmissibleWeight_polyWeight (jaffardSplitDelta_pos hs).le
  let _ : Fact (WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu⟩
  let _ : Fact (0 ≤ s - jaffardSplitDelta d s) :=
    ⟨(Nat.cast_nonneg d).trans (jaffardSplitRest_gt_dim hs).le⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s) x) := ⟨hu.isPosWeight⟩
  let _ : Fact (WeightSpace.IsSubmultWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu.isSubmultWeight⟩
  let _ : Fact (WeightSpace.IsSymmWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu.isSymmWeight⟩
  funext k l
  rw [BusMatrix.toOpStarAlgHom_apply, SchurMatrix.toOpStarAlgHom_apply,
    SchurMatrix.opMatrix_toOpCLM_apply]
  rfl

/-- Membership characterization for `jaffardSolidMatrixAlgebra` (`J_s(X; B(H))`). -/
theorem jaffardSolidMatrixAlgebra_mem_iff (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (T : BoundedHilbertSeqOp X H) :
    T ∈ (jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).toStarSubalgebra ↔
      ∃ C > 0, ∀ k l : X, ‖InnerProductSpace.opMatrix T k l‖ ≤ C * (1 + ‖k.1 - l.1‖) ^ (-s) := by
  let hu : WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s)) :=
    WeightSpace.isAdmissibleWeight_polyWeight (jaffardSplitDelta_pos hs).le
  let _ : Fact (WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu⟩
  let _ : Fact (0 ≤ s - jaffardSplitDelta d s) :=
    ⟨(Nat.cast_nonneg d).trans (jaffardSplitRest_gt_dim hs).le⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s) x) := ⟨hu.isPosWeight⟩
  let _ : Fact (WeightSpace.IsSubmultWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu.isSubmultWeight⟩
  let _ : Fact (WeightSpace.IsSymmWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))) := ⟨hu.isSymmWeight⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < busWeight (WeightSpace.polyWeight
      (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s)) (s - jaffardSplitDelta d s) x) :=
    ⟨isPosWeight_busWeight _ hu _⟩
  rw [(jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).mem_toStarSubalgebra_iff]
  unfold jaffardSolidMatrixAlgebra BusMatrix.solidMatrixAlgebra
  dsimp only
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨‖B.toJaffard‖ + 1, by positivity, fun k l ↦ ?_⟩
    have hbd := B.toJaffard.norm_entry_le k l
    change ‖InnerProductSpace.opMatrix ((BusMatrix.toOpStarAlgHom
      (u := WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) (jaffardSplitDelta d s))
      (s := s - jaffardSplitDelta d s) (X := X) (H := H)) B) k l‖ ≤ _
    rw [BusMatrix.toOpStarAlgHom_apply, SchurMatrix.toOpStarAlgHom_apply,
      SchurMatrix.opMatrix_toOpCLM_apply]
    have hbk : B.toJaffard k l = B.toSchur k l := by rw [B.toJaffard_apply, B.toSchur_apply]
    rw [← hbk]
    refine hbd.trans ?_
    rw [busWeight_split_eq, WeightSpace.polyWeight_apply,
      ← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k.1 - l.1‖)]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg B.toJaffard]) (by positivity)
  · rintro ⟨C, _, hbd⟩
    have hJ := jaffardENorm_bus_lt_of_bound s (InnerProductSpace.opMatrix T) hbd
    exact ⟨busMatrixOfJaffardENorm hX hs (InnerProductSpace.opMatrix T) hJ,
      InnerProductSpace.eq_of_opMatrix_eq
        (busMatrixOfJaffardENorm_toOp_mat hX hs (InnerProductSpace.opMatrix T) hJ)⟩

/-- Construction of an element in `jaffardSolidMatrixAlgebra.Carrier` from a polynomial-decay
matrix bound. -/
theorem jaffardSolidMatrixAlgebra_exists_of_bound (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (M : OpMatrix X H) {C : ℝ}
    (hbd : ∀ k l : X, ‖M k l‖ ≤ C * (1 + ‖k.1 - l.1‖) ^ (-s)) :
    ∃ w : (jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).Carrier,
      ∀ k l : X, (jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).mat w k l = M k l := by
  have hJ := jaffardENorm_bus_lt_of_bound s M hbd
  unfold jaffardSolidMatrixAlgebra BusMatrix.solidMatrixAlgebra
  refine ⟨busMatrixOfJaffardENorm hX hs M hJ, fun k l ↦ ?_⟩
  rw [SolidMatrixAlgebra.mat_apply]
  exact congrFun (congrFun (busMatrixOfJaffardENorm_toOp_mat hX hs M hJ) k) l

/-- **Jaffard's Lemma (`\label{Jaffardinverseclosed}`, Corollary 4.5, Wiener pair & symmetry)**:
for every relatively separated `X ⊆ ℝ^d` and `s > d`, the solid Banach `⋆`-algebra realization
of `J_s(X; B(H))` is a Wiener pair in `B(ℓ²(X; H))` and is symmetric. -/
theorem jaffardSolidMatrixAlgebra_isWienerPair (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    IsWienerPair (jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).toOp.toAlgHom ∧
      StarAlgebra.IsSymmetricStarAlgebra
        (jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).Carrier := by
  let δ := jaffardSplitDelta d s
  let s' := s - δ
  have hδ : 0 < δ := jaffardSplitDelta_pos hs
  have hs' : (d : ℝ) < s' := jaffardSplitRest_gt_dim hs
  let _ : Fact (WeightSpace.IsAdmissibleWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) :=
    ⟨WeightSpace.isAdmissibleWeight_polyWeight hδ.le⟩
  let _ : Fact (0 ≤ s') := ⟨(Nat.cast_nonneg d).trans hs'.le⟩
  have hW : IsWienerPair (jaffardSolidMatrixAlgebra (X := X) (H := H) hX hs).toOp.toAlgHom := by
    unfold jaffardSolidMatrixAlgebra
    exact BusMatrix.brandenburg_isWienerPair (u := WeightSpace.polyWeight δ) (s := s')
      hX hδ fun _ ↦ le_rfl
  exact ⟨hW, (jaffardSolidMatrixAlgebra hX hs).isSymmetricStarAlgebra_of_isWienerPair hW⟩

/-- **Jaffard's Lemma on `JaffardMatrix (polyWeight s) X H`**:
for any `(v1, v2)` bounds `(M, hv1)` and `(C, hv2)` on `polyWeight s` with `s > d`, every
`A ∈ J_s(X; B(H))` whose image in `B(ℓ²(X; H))` is invertible has its inverse in `J_s(X; B(H))`,
and `1 + A^* A` is invertible in `J_s(X; B(H))`. -/
theorem jaffard_inverseClosed_and_symmetric_of (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) {M C : ℝ} (hM : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (WeightSpace.polyWeight s (k.1 - l.1))⁻¹) ∧
      ∑' l : X, (WeightSpace.polyWeight s (k.1 - l.1))⁻¹ ≤ M)
    (hv2 : JaffardMatrix.IsSubconvolutive (WeightSpace.polyWeight s) X C) :
    (∀ A : JaffardMatrix (WeightSpace.polyWeight s) X H,
      IsUnit (@JaffardMatrix.toOpOfV1 d (WeightSpace.polyWeight s) X H _ _ _
        ⟨WeightSpace.isPosWeight_polyWeight s⟩ ⟨WeightSpace.isSymmWeight_polyWeight s⟩
        M hM hv1 A) →
      @IsUnit (JaffardMatrix (WeightSpace.polyWeight s) X H)
        (@JaffardMatrix.ringOfSubconv d (WeightSpace.polyWeight s) X H _ _ _
          ⟨WeightSpace.isPosWeight_polyWeight s⟩ C hv2).toSemiring.toMonoidWithZero.toMonoid A) ∧
    (∀ A : JaffardMatrix (WeightSpace.polyWeight s) X H,
      @IsUnit (JaffardMatrix (WeightSpace.polyWeight s) X H)
        (@JaffardMatrix.ringOfSubconv d (WeightSpace.polyWeight s) X H _ _ _
          ⟨WeightSpace.isPosWeight_polyWeight s⟩ C hv2).toSemiring.toMonoidWithZero.toMonoid
        ((1 : JaffardMatrix (WeightSpace.polyWeight s) X H) +
          @JaffardMatrix.mulOfSubconv d (WeightSpace.polyWeight s) X H _ _
            ⟨WeightSpace.isPosWeight_polyWeight s⟩ C hv2
            (@Star.star _ (@JaffardMatrix.instStar d (WeightSpace.polyWeight s) X H _ _ _
              ⟨WeightSpace.isSymmWeight_polyWeight s⟩) A) A)) := by
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < WeightSpace.polyWeight s x) :=
    ⟨WeightSpace.isPosWeight_polyWeight s⟩
  let _ : Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) s)) :=
    ⟨WeightSpace.isSymmWeight_polyWeight s⟩
  let _ := JaffardMatrix.ringOfSubconv (H := H) hv2
  let δ := jaffardSplitDelta d s
  let s' := s - δ
  have hδ : 0 < δ := jaffardSplitDelta_pos hs
  have hs' : (d : ℝ) < s' := jaffardSplitRest_gt_dim hs
  let hu : WeightSpace.IsAdmissibleWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) :=
    WeightSpace.isAdmissibleWeight_polyWeight hδ.le
  let _ : Fact (WeightSpace.IsAdmissibleWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) := ⟨hu⟩
  let _ : Fact (0 ≤ s') := ⟨(Nat.cast_nonneg d).trans hs'.le⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < WeightSpace.polyWeight δ x) :=
    ⟨hu.isPosWeight⟩
  let _ : Fact (WeightSpace.IsSubmultWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) :=
    ⟨hu.isSubmultWeight⟩
  let _ : Fact (WeightSpace.IsSymmWeight
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ)) :=
    ⟨hu.isSymmWeight⟩
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < busWeight (WeightSpace.polyWeight δ) s' x) :=
    ⟨isPosWeight_busWeight (WeightSpace.polyWeight δ) hu s'⟩
  obtain ⟨M', _, hJ_sub⟩ := BusMatrix.jaffard_subset_bus_of_gt_dim (H := H) hX hu hs'
  let toBus (A : JaffardMatrix (WeightSpace.polyWeight s) X H) :
      BusMatrix (WeightSpace.polyWeight δ) s' X H :=
    let A_bus : JaffardMatrix (busWeight (WeightSpace.polyWeight δ) s') X H :=
      JaffardMatrix.ofMatrix A.toMatrix (by
        have heq : jaffardENorm (busWeight (WeightSpace.polyWeight δ) s') X A.toMatrix =
            jaffardENorm (WeightSpace.polyWeight s) X A.toMatrix := by
          rw [jaffardENorm_def, jaffardENorm_def]
          congr 1; funext k; congr 1; funext l; rw [busWeight_split_eq]
        rw [heq]; exact A.jaffardENorm_lt_top)
    BusMatrix.ofMatrix A.toMatrix ((hJ_sub A_bus).1.trans_lt ENNReal.ofReal_lt_top)
      A_bus.jaffardENorm_lt_top
  let fromBus (B : BusMatrix (WeightSpace.polyWeight δ) s' X H) :
      JaffardMatrix (WeightSpace.polyWeight s) X H :=
    JaffardMatrix.ofMatrix B.toSchur.toMatrix (by
      have heq : jaffardENorm (WeightSpace.polyWeight s) X B.toSchur.toMatrix =
          jaffardENorm (busWeight (WeightSpace.polyWeight δ) s') X B.toJaffard.toMatrix := by
        rw [jaffardENorm_def, jaffardENorm_def, B.matrix_eq]
        congr 1; funext k; congr 1; funext l; rw [busWeight_split_eq]
      rw [heq]; exact B.toJaffard.jaffardENorm_lt_top)
  have hOp_eq (A : JaffardMatrix (WeightSpace.polyWeight s) X H) :
      (BusMatrix.toOpStarAlgHom (u := WeightSpace.polyWeight δ) (s := s') (X := X) (H := H))
          (toBus A) =
        JaffardMatrix.toOpOfV1 hM hv1 A := by
    apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
    rw [BusMatrix.toOpStarAlgHom_apply, SchurMatrix.toOpStarAlgHom_apply,
      SchurMatrix.opMatrix_toOpCLM_apply, JaffardMatrix.opMatrix_toOpOfV1_apply]
    rfl
  have hWiener := BusMatrix.brandenburg_isWienerPair (X := X) (H := H)
    (u := WeightSpace.polyWeight δ) (s := s') hX hδ fun _ ↦ le_rfl
  have hSym := BusMatrix.brandenburg_isSymmetricStarAlgebra (X := X) (H := H)
    (u := WeightSpace.polyWeight δ) (s := s') hX hδ fun _ ↦ le_rfl
  have fromBus_hom (B₁ B₂ : BusMatrix (WeightSpace.polyWeight δ) s' X H) :
      fromBus (B₁ * B₂) = JaffardMatrix.mulOfSubconv hv2 (fromBus B₁) (fromBus B₂) := by
    refine JaffardMatrix.ext fun k l ↦ ?_
    dsimp only [fromBus]
    rw [JaffardMatrix.coe_ofMatrix]
    change (B₁.toSchur * B₂.toSchur) k l =
      JaffardMatrix.mulOfSubconv hv2 (fromBus B₁) (fromBus B₂) k l
    rw [SchurMatrix.mul_apply, JaffardMatrix.mulOfSubconv_apply]
    rfl
  have fromBus_one : fromBus 1 = 1 := JaffardMatrix.ext fun k l ↦ by
    change (1 : BusMatrix (WeightSpace.polyWeight δ) s' X H) k l =
      (1 : JaffardMatrix (WeightSpace.polyWeight s) X H) k l
    by_cases hkl : k = l
    · subst hkl; rw [BusMatrix.one_apply_self, JaffardMatrix.one_apply_self]
    · rw [BusMatrix.one_apply_ne hkl, JaffardMatrix.one_apply_ne hkl]
  have fromBus_toBus (A : JaffardMatrix (WeightSpace.polyWeight s) X H) :
      fromBus (toBus A) = A := JaffardMatrix.ext fun k l ↦ rfl
  refine ⟨fun A hA ↦ ?_, fun A ↦ ?_⟩
  · rw [← hOp_eq A] at hA
    obtain ⟨u_bus, hu_bus⟩ := (isWienerPair_iff _).mp hWiener |>.2 (toBus A) hA
    have hu1 : JaffardMatrix.mulOfSubconv hv2 A (fromBus (↑u_bus⁻¹)) = 1 := by
      calc JaffardMatrix.mulOfSubconv hv2 A (fromBus (↑u_bus⁻¹))
          = JaffardMatrix.mulOfSubconv hv2 (fromBus (toBus A)) (fromBus (↑u_bus⁻¹)) := by
            rw [fromBus_toBus]
        _ = fromBus (toBus A * (↑u_bus⁻¹)) := (fromBus_hom _ _).symm
        _ = fromBus 1 := by rw [← hu_bus, Units.mul_inv]
        _ = 1 := fromBus_one
    have hu2 : JaffardMatrix.mulOfSubconv hv2 (fromBus (↑u_bus⁻¹)) A = 1 := by
      calc JaffardMatrix.mulOfSubconv hv2 (fromBus (↑u_bus⁻¹)) A
          = JaffardMatrix.mulOfSubconv hv2 (fromBus (↑u_bus⁻¹)) (fromBus (toBus A)) := by
            rw [fromBus_toBus]
        _ = fromBus ((↑u_bus⁻¹) * toBus A) := (fromBus_hom _ _).symm
        _ = fromBus 1 := by rw [← hu_bus, Units.inv_mul]
        _ = 1 := fromBus_one
    exact JaffardMatrix.isUnit_ringOfSubconv_of_mulOfSubconv hv2 A (fromBus (↑u_bus⁻¹)) hu1 hu2
  · obtain ⟨w, hw⟩ := @StarAlgebra.isUnit_one_add_star_mul_self _ _ _ _ hSym (toBus A)
    have hstar_toBus : fromBus (star (toBus A)) = star A := JaffardMatrix.ext fun k l ↦ by
      change (star (toBus A) : BusMatrix _ _ X H) k l = (star A) k l
      rw [BusMatrix.star_apply, JaffardMatrix.star_apply]; rfl
    have h1eq : fromBus (1 + star (toBus A) * toBus A) =
        1 + JaffardMatrix.mulOfSubconv hv2 (star A) A := by
      refine JaffardMatrix.ext fun k l ↦ ?_
      change (1 + star (toBus A) * toBus A : BusMatrix (WeightSpace.polyWeight δ) s' X H) k l =
        (1 + JaffardMatrix.mulOfSubconv hv2 (star A) A) k l
      rw [BusMatrix.add_apply, BusMatrix.mul_apply, JaffardMatrix.add_apply,
        JaffardMatrix.mulOfSubconv_apply]
      have hone' : (1 : BusMatrix (WeightSpace.polyWeight δ) s' X H) k l =
          (1 : JaffardMatrix (WeightSpace.polyWeight s) X H) k l := by
        by_cases hkl : k = l
        · subst hkl; rw [BusMatrix.one_apply_self, JaffardMatrix.one_apply_self]
        · rw [BusMatrix.one_apply_ne hkl, JaffardMatrix.one_apply_ne hkl]
      have hsum' : (∑' n : X, star (toBus A) k n ∘L toBus A n l) =
          ∑' n : X, (star A) k n ∘L A n l := tsum_congr fun n ↦ by
        rw [← hstar_toBus]; rfl
      rw [hone', hsum']
    have hw1 : JaffardMatrix.mulOfSubconv hv2
        (1 + JaffardMatrix.mulOfSubconv hv2 (star A) A) (fromBus (↑w⁻¹)) = 1 := by
      calc JaffardMatrix.mulOfSubconv hv2
            (1 + JaffardMatrix.mulOfSubconv hv2 (star A) A) (fromBus (↑w⁻¹))
          = JaffardMatrix.mulOfSubconv hv2
              (fromBus (1 + star (toBus A) * toBus A)) (fromBus (↑w⁻¹)) := by rw [h1eq]
        _ = fromBus ((1 + star (toBus A) * toBus A) * (↑w⁻¹)) := (fromBus_hom _ _).symm
        _ = fromBus 1 := by rw [← hw, Units.mul_inv]
        _ = 1 := fromBus_one
    have hw2 : JaffardMatrix.mulOfSubconv hv2
        (fromBus (↑w⁻¹)) (1 + JaffardMatrix.mulOfSubconv hv2 (star A) A) = 1 := by
      calc JaffardMatrix.mulOfSubconv hv2
            (fromBus (↑w⁻¹)) (1 + JaffardMatrix.mulOfSubconv hv2 (star A) A)
          = JaffardMatrix.mulOfSubconv hv2
              (fromBus (↑w⁻¹)) (fromBus (1 + star (toBus A) * toBus A)) := by rw [h1eq]
        _ = fromBus ((↑w⁻¹) * (1 + star (toBus A) * toBus A)) := (fromBus_hom _ _).symm
        _ = fromBus 1 := by rw [← hw, Units.inv_mul]
        _ = 1 := fromBus_one
    exact JaffardMatrix.isUnit_ringOfSubconv_of_mulOfSubconv hv2
      (1 + JaffardMatrix.mulOfSubconv hv2 (star A) A) (fromBus (↑w⁻¹)) hw1 hw2

/-- **Jaffard's Lemma on `JaffardMatrix (polyWeight s) X H`**:
under `s > d`, every `A ∈ J_s(X; B(H))` whose image in `B(ℓ²(X; H))` is invertible has its
inverse in `J_s(X; B(H))`, and `J_s` is symmetric (`1 + A^* A` is invertible in `J_s`). -/
theorem jaffard_inverseClosed_and_symmetric (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ (M : ℝ) (hM : 0 < M)
      (hv1 : ∀ k : X, Summable (fun l : X ↦ (WeightSpace.polyWeight s (k.1 - l.1))⁻¹) ∧
        ∑' l : X, (WeightSpace.polyWeight s (k.1 - l.1))⁻¹ ≤ M)
      (C : ℝ) (hv2 : JaffardMatrix.IsSubconvolutive (WeightSpace.polyWeight s) X C),
      (∀ A : JaffardMatrix (WeightSpace.polyWeight s) X H,
        IsUnit (@JaffardMatrix.toOpOfV1 d (WeightSpace.polyWeight s) X H _ _ _
          ⟨WeightSpace.isPosWeight_polyWeight s⟩ ⟨WeightSpace.isSymmWeight_polyWeight s⟩
          M hM hv1 A) →
        @IsUnit (JaffardMatrix (WeightSpace.polyWeight s) X H)
          (@JaffardMatrix.ringOfSubconv d (WeightSpace.polyWeight s) X H _ _ _
            ⟨WeightSpace.isPosWeight_polyWeight s⟩ C hv2).toSemiring.toMonoidWithZero.toMonoid A) ∧
      (∀ A : JaffardMatrix (WeightSpace.polyWeight s) X H,
        @IsUnit (JaffardMatrix (WeightSpace.polyWeight s) X H)
          (@JaffardMatrix.ringOfSubconv d (WeightSpace.polyWeight s) X H _ _ _
            ⟨WeightSpace.isPosWeight_polyWeight s⟩ C hv2).toSemiring.toMonoidWithZero.toMonoid
          ((1 : JaffardMatrix (WeightSpace.polyWeight s) X H) +
            @JaffardMatrix.mulOfSubconv d (WeightSpace.polyWeight s) X H _ _
              ⟨WeightSpace.isPosWeight_polyWeight s⟩ C hv2
              (@Star.star _ (@JaffardMatrix.instStar d (WeightSpace.polyWeight s) X H _ _ _
                ⟨WeightSpace.isSymmWeight_polyWeight s⟩) A) A)) := by
  obtain ⟨_, ⟨M, hM, hv1⟩, ⟨C, _, hv2⟩⟩ := JaffardMatrix.polyWeight_satisfies_v1_v2 hX hs
  exact ⟨M, hM, hv1, C, hv2, jaffard_inverseClosed_and_symmetric_of hX hs hM hv1 hv2⟩

end JaffardsLemma

end BrandenburgSection

end Papers.arxiv_2407_16416
