module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v2,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.LieClassification4Jordan

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Classification of Four-Dimensional Complex Lie Algebras with Three-Dimensional Derived Ideal

Structural classification of four-dimensional complex Lie algebras `L` satisfying
$\dim_{\mathbb{C}} [L, L] = 3$ up to Lie algebra isomorphism into canonical `BurdeSteinhoff4`
models, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.07957».exists_burdeSteinhoff4_of_finrank_derivedOne_three`: every
  four-dimensional complex Lie algebra with $\dim_{\mathbb{C}} [L, L] = 3$ is isomorphic to a
  canonical `BurdeSteinhoff4` model (`.sl2PlusC`, `.g7 α β`, `.g5 α`, `.g6`, `.heisDiag α`, or
  `.heisJordan`).

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the $\mathcal{A}_{01}$ case via Burde and Steinhoff 1999,
  Lemma 3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_07957

section DimThreeDerived

private lemma lie_comm_neg {L : Type*} [LieRing L] (x y : L) : ⁅x, y⁆ = -⁅y, x⁆ :=
  (lie_skew x y).symm

private lemma exists_three_coord_of_mem_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u₁ u₂ u₃ w : V} (hw : w ∈ Submodule.span ℂ ({u₁, u₂, u₃} : Set V)) :
    ∃ a b c : ℂ, w = a • u₁ + b • u₂ + c • u₃ := by
  refine Submodule.span_induction ?_ ⟨0, 0, 0, by simp⟩
    (fun p q _ _ ⟨a₁, b₁, c₁, hp⟩ ⟨a₂, b₂, c₂, hq⟩ ↦
      ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by rw [hp, hq]; module⟩)
    (fun r p _ ⟨a, b, c, hp⟩ ↦
      ⟨r * a, r * b, r * c, by rw [hp]; module⟩) hw
  rintro _ (rfl | rfl | rfl)
  · exact ⟨1, 0, 0, by simp⟩
  · exact ⟨0, 1, 0, by simp⟩
  · exact ⟨0, 0, 1, by simp⟩

private lemma exists_burdeSteinhoff4_of_derivedOne_sl2 {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 3)
    (eD : Lie3Sl2 ≃ₗ⁅ℂ⁆ LieAlgebra.derivedSeries ℂ L 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  have hD_fin : Module.finrank ℂ D = 3 := hD
  let h : L := (eD Lie3Sl2.e₁ : L)
  let e : L := (eD Lie3Sl2.e₂ : L)
  let f : L := (eD Lie3Sl2.e₃ : L)
  have hhe : ⁅h, e⁆ = e := by
    simpa [h, e, Lie3Sl2.lie_e₁_e₂] using
      (congr_arg Subtype.val (eD.map_lie Lie3Sl2.e₁ Lie3Sl2.e₂)).symm
  have hhf : ⁅h, f⁆ = -f := by
    simpa [h, f, Lie3Sl2.lie_e₁_e₃] using
      (congr_arg Subtype.val (eD.map_lie Lie3Sl2.e₁ Lie3Sl2.e₃)).symm
  have hef : ⁅e, f⁆ = h := by
    simpa [h, e, f, Lie3Sl2.lie_e₂_e₃] using
      (congr_arg Subtype.val (eD.map_lie Lie3Sl2.e₂ Lie3Sl2.e₃)).symm
  have heh : ⁅e, h⁆ = -e := by rw [lie_comm_neg e h, hhe]
  have hfh : ⁅f, h⁆ = f := by rw [lie_comm_neg f h, hhf, neg_neg]
  have hfe : ⁅f, e⁆ = -h := by rw [lie_comm_neg f e, hef]
  have hli3 : LinearIndependent ℂ ![h, e, f] :=
    coordLie3_mapped_linearIndependent eD.toLinearEquiv
  have hspanD : Submodule.span ℂ ({h, e, f} : Set L) = D :=
    span_three_eq_of_le hD_fin (eD Lie3Sl2.e₁).2 (eD Lie3Sl2.e₂).2 (eD Lie3Sl2.e₃).2 hli3
  obtain ⟨x, hx⟩ := exists_vector_not_mem_of_finrank_lt (S := D) (by omega)
  have hexp : ∀ y : L, ∃ a b c : ℂ, ⁅x, y⁆ = a • h + b • e + c • f := fun y ↦ by
    refine exists_three_coord_of_mem_span (hspanD.symm ▸ ?_)
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨x, y, rfl⟩
  obtain ⟨a₁, b₁, c₁, hxh⟩ := hexp h
  obtain ⟨a₂, b₂, c₂, hxe⟩ := hexp e
  obtain ⟨a₃, b₃, c₃, hxf⟩ := hexp f
  have hcoeff : ∀ p q r : ℂ, p • h + q • e + r • f = 0 → p = 0 ∧ q = 0 ∧ r = 0 :=
    fun p q r h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli3 ![p, q, r] (by
        rw [Fin.sum_univ_three]
        exact h0)
      exact ⟨hc 0, hc 1, hc 2⟩
  -- Jacobi on (x, h, e): ⁅x, e⁆ = ⁅⁅x, h⁆, e⁆ + ⁅h, ⁅x, e⁆⁆
  obtain ⟨ha₂, ha₁, hc₂⟩ : a₂ + c₁ = 0 ∧ -a₁ = 0 ∧ 2 * c₂ = 0 := by
    have hJ := leibniz_lie x h e
    rw [hhe, hxh, hxe] at hJ
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hhe, hhf, hfe, smul_zero,
      smul_neg] at hJ
    exact hcoeff _ _ _ (by
      calc (a₂ + c₁) • h + (-a₁) • e + (2 * c₂) • f
          = (a₂ • h + b₂ • e + c₂ • f) -
              ((a₁ • e + 0 + -(c₁ • h)) + (0 + b₂ • e + -(c₂ • f))) := by module
        _ = 0 := sub_eq_zero.mpr hJ)
  replace ha₁ : a₁ = 0 := neg_eq_zero.mp ha₁
  replace hc₂ : c₂ = 0 := (mul_eq_zero.mp hc₂).resolve_left two_ne_zero
  replace ha₂ : a₂ = -c₁ := eq_neg_of_add_eq_zero_left ha₂
  -- Jacobi on (x, h, f): -⁅x, f⁆ = ⁅⁅x, h⁆, f⁆ + ⁅h, ⁅x, f⁆⁆
  obtain ⟨ha₃, hb₃, _⟩ : -a₃ - b₁ = 0 ∧ -2 * b₃ = 0 ∧ (0 : ℂ) = 0 := by
    have hJ := leibniz_lie x h f
    rw [hhf, lie_neg, hxh, hxf, ha₁] at hJ
    simp only [zero_smul, zero_add, add_lie, lie_add, smul_lie, lie_smul, lie_self, hhe, hhf, hef,
      smul_zero, smul_neg] at hJ
    exact hcoeff _ _ _ (by
      calc (-a₃ - b₁) • h + (-2 * b₃) • e + (0 : ℂ) • f
          = -(a₃ • h + b₃ • e + c₃ • f) -
              ((b₁ • h + 0) + (b₃ • e + -(c₃ • f))) := by module
        _ = 0 := sub_eq_zero.mpr hJ)
  replace hb₃ : b₃ = 0 := (mul_eq_zero.mp hb₃).resolve_left (by norm_num)
  replace ha₃ : a₃ = -b₁ := by linear_combination -ha₃
  -- Jacobi on (x, e, f): ⁅x, h⁆ = ⁅⁅x, e⁆, f⁆ + ⁅e, ⁅x, f⁆⁆
  obtain ⟨hbc, _, _⟩ : -(b₂ + c₃) = 0 ∧ (0 : ℂ) = 0 ∧ (0 : ℂ) = 0 := by
    have hJ := leibniz_lie x e f
    rw [hef, hxh, hxe, hxf, ha₁, ha₂, hc₂, ha₃, hb₃] at hJ
    simp only [zero_smul, zero_add, add_zero, neg_smul, add_lie, lie_add, neg_lie, lie_neg,
      smul_lie, lie_smul, hhf, hef, heh, smul_neg, neg_neg] at hJ
    exact hcoeff _ _ _ (by
      calc (-(b₂ + c₃)) • h + (0 : ℂ) • e + (0 : ℂ) • f
          = (b₁ • e + c₁ • f) - ((c₁ • f + b₂ • h) + (b₁ • e + c₃ • h)) := by module
        _ = 0 := sub_eq_zero.mpr hJ)
  have hc₃ : c₃ = -b₂ := by linear_combination -hbc
  let x' : L := (1 : ℂ) • x + ((-b₂) • h + b₁ • e + (-c₁) • f)
  have hx'D : x' ∉ D := not_mem_smul_add_of_not_mem hx one_ne_zero
    (D.add_mem (D.add_mem (D.smul_mem _ (eD Lie3Sl2.e₁).2)
      (D.smul_mem _ (eD Lie3Sl2.e₂).2)) (D.smul_mem _ (eD Lie3Sl2.e₃).2))
  have hx'h : ⁅h, x'⁆ = 0 := by
    rw [lie_comm_neg h x']
    simp only [x', one_smul, add_lie, smul_lie, neg_smul, neg_lie, hxh, ha₁, zero_smul,
      zero_add, lie_self, heh, hfh, smul_zero, smul_neg]
    module
  have hx'e : ⁅e, x'⁆ = 0 := by
    rw [lie_comm_neg e x']
    simp only [x', one_smul, add_lie, smul_lie, neg_smul, neg_lie, hxe, ha₂, hc₂, zero_smul,
      add_zero, hhe, lie_self, hfe, smul_zero, smul_neg, neg_neg]
    module
  have hx'f : ⁅f, x'⁆ = 0 := by
    rw [lie_comm_neg f x']
    simp only [x', one_smul, add_lie, smul_lie, neg_smul, neg_lie, hxf, ha₃, hb₃, hc₃,
      zero_smul, add_zero, hhf, hef, lie_self, smul_zero, smul_neg, neg_neg]
    module
  have hli4 : LinearIndependent ℂ ![h, e, f, x'] :=
    linearIndependent_four_snoc_of_three_and_not_mem hli3 (by rwa [hspanD])
  let b := basisOfLinearIndependentFour hdim hli4
  have hb0 : b 0 = h := by simp [b]
  have hb1 : b 1 = e := by simp [b]
  have hb2 : b 2 = f := by simp [b]
  have hb3 : b 3 = x' := by simp [b]
  let iso : Lie4Sl2PlusC ≃ₗ⁅ℂ⁆ L :=
    lieEquivCoordLie4OfBasis (fun u v w ↦ LieRing.leibniz_lie u v w) b
      (by rw [hb0, hb1, hhe, ← hb1]; simp)
      (by rw [hb0, hb2, hhf, ← hb2]; simp)
      (by rw [hb0, hb3, hx'h]; simp)
      (by rw [hb1, hb2, hef, ← hb0]; simp)
      (by rw [hb1, hb3, hx'e]; simp)
      (by rw [hb2, hb3, hx'f]; simp)
  exact ⟨.sl2PlusC, trivial, ⟨iso.symm⟩⟩

private lemma not_derivedOne_solvable_two_step {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 3)
    {u₁ u₂ u₃ : L} (hu₁ : u₁ ∈ LieAlgebra.derivedSeries ℂ L 1)
    (hu₂ : u₂ ∈ LieAlgebra.derivedSeries ℂ L 1)
    (hu₃ : u₃ ∈ LieAlgebra.derivedSeries ℂ L 1)
    (hli3 : LinearIndependent ℂ ![u₁, u₂, u₃])
    {α β : ℂ} (h12 : ⁅u₁, u₂⁆ = 0) (h13 : ⁅u₁, u₃⁆ = u₁)
    (h23 : ⁅u₂, u₃⁆ = β • u₁ + α • u₂) : False := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  have hD_fin : Module.finrank ℂ D = 3 := hD
  have h21 : ⁅u₂, u₁⁆ = 0 := by rw [lie_comm_neg u₂ u₁, h12, neg_zero]
  have h31 : ⁅u₃, u₁⁆ = -u₁ := by rw [lie_comm_neg u₃ u₁, h13]
  have h32 : ⁅u₃, u₂⁆ = -(β • u₁ + α • u₂) := by rw [lie_comm_neg u₃ u₂, h23]
  have hspanD : Submodule.span ℂ ({u₁, u₂, u₃} : Set L) = D :=
    span_three_eq_of_le hD_fin hu₁ hu₂ hu₃ hli3
  obtain ⟨x, hx⟩ := exists_vector_not_mem_of_finrank_lt (S := D) (by omega)
  have hexp : ∀ y : L, ∃ a b c : ℂ, ⁅x, y⁆ = a • u₁ + b • u₂ + c • u₃ := fun y ↦ by
    refine exists_three_coord_of_mem_span (hspanD.symm ▸ ?_)
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨x, y, rfl⟩
  obtain ⟨a₁, b₁, c₁, hx1⟩ := hexp u₁
  obtain ⟨a₂, b₂, c₂, hx2⟩ := hexp u₂
  obtain ⟨a₃, b₃, c₃, hx3⟩ := hexp u₃
  have hcoeff : ∀ p q r : ℂ, p • u₁ + q • u₂ + r • u₃ = 0 → p = 0 ∧ q = 0 ∧ r = 0 :=
    fun p q r h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli3 ![p, q, r] (by
        rw [Fin.sum_univ_three]; exact h0)
      exact ⟨hc 0, hc 1, hc 2⟩
  -- Jacobi on (x, u₁, u₂)
  obtain ⟨hc21, _, _⟩ : c₂ - c₁ * β = 0 ∧ -(c₁ * α) = 0 ∧ (0 : ℂ) = 0 := by
    have hJ := leibniz_lie x u₁ u₂
    rw [h12, lie_zero, hx1, hx2] at hJ
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, h13, h32, smul_zero,
      smul_neg] at hJ
    exact hcoeff _ _ _ (by
      calc (c₂ - c₁ * β) • u₁ + (-(c₁ * α)) • u₂ + (0 : ℂ) • u₃
          = ((0 + 0 + -(c₁ • (β • u₁ + α • u₂))) + (0 + 0 + c₂ • u₁)) - 0 := by module
        _ = 0 := sub_eq_zero.mpr hJ.symm)
  -- Jacobi on (x, u₁, u₃)
  obtain ⟨hbc3, hb1α, hc₁⟩ : -(b₁ * β + c₃) = 0 ∧ b₁ - b₁ * α = 0 ∧ c₁ = 0 := by
    have hJ := leibniz_lie x u₁ u₃
    rw [h13, hx1, hx3] at hJ
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, h13, h23, smul_zero] at hJ
    exact hcoeff _ _ _ (by
      calc (-(b₁ * β + c₃)) • u₁ + (b₁ - b₁ * α) • u₂ + c₁ • u₃
          = (a₁ • u₁ + b₁ • u₂ + c₁ • u₃) -
              ((a₁ • u₁ + b₁ • (β • u₁ + α • u₂) + 0) + (0 + 0 + c₃ • u₁)) := by module
        _ = 0 := sub_eq_zero.mpr hJ)
  have hc₂ : c₂ = 0 := by rw [hc₁, zero_mul, sub_zero] at hc21; exact hc21
  -- Jacobi on (x, u₂, u₃)
  obtain ⟨_, hb1c3, _⟩ : β * a₁ + α * a₂ - (a₂ + b₂ * β + c₃ * β) = 0 ∧
      β * b₁ - c₃ * α = 0 ∧ (0 : ℂ) = 0 := by
    have hJ := leibniz_lie x u₂ u₃
    rw [h23, lie_add, lie_smul, lie_smul, hx1, hx2, hx3, hc₁, hc₂] at hJ
    simp only [zero_smul, add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self, h21, h13, h23,
      smul_zero] at hJ
    exact hcoeff _ _ _ (by
      calc (β * a₁ + α * a₂ - (a₂ + b₂ * β + c₃ * β)) • u₁ +
            (β * b₁ - c₃ * α) • u₂ + (0 : ℂ) • u₃
          = (β • (a₁ • u₁ + b₁ • u₂) + α • (a₂ • u₁ + b₂ • u₂)) -
              ((a₂ • u₁ + b₂ • (β • u₁ + α • u₂)) +
                (0 + c₃ • (β • u₁ + α • u₂))) := by module
        _ = 0 := sub_eq_zero.mpr hJ)
  have hc₃ : c₃ = 0 := by
    by_cases hα1 : α = 1
    · subst hα1
      have h2c : 2 * c₃ = 0 := by linear_combination -hbc3 - hb1c3
      exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
    · have hb1_zero : b₁ = 0 := by
        have hmul : b₁ * (1 - α) = 0 := by linear_combination hb1α
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (Ne.symm hα1))
      rw [hb1_zero, zero_mul, zero_add, neg_eq_zero] at hbc3
      exact hbc3
  -- All brackets of basis elements ![x, u₁, u₂, u₃] lie in W := span {u₁, u₂}.
  let W : Submodule ℂ L := Submodule.span ℂ (Set.range ![u₁, u₂])
  have hu₁W : u₁ ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hu₂W : u₂ ∈ W := Submodule.subset_span ⟨1, rfl⟩
  let bL := basisOfLinearIndependentFour hdim
    (linearIndependent_four_of_three_and_not_mem hli3 (by rwa [hspanD]))
  have hb0 : bL 0 = x := by simp [bL]
  have hb1 : bL 1 = u₁ := by simp [bL]
  have hb2 : bL 2 = u₂ := by simp [bL]
  have hb3 : bL 3 = u₃ := by simp [bL]
  have hbr_basis : ∀ i j : Fin 4, ⁅bL i, bL j⁆ ∈ W := fun i j ↦ by
    have hlin : ∀ p q : ℂ, p • u₁ + q • u₂ ∈ W := fun p q ↦
      W.add_mem (W.smul_mem p hu₁W) (W.smul_mem q hu₂W)
    have hx1W : ⁅x, u₁⁆ ∈ W := by rw [hx1, hc₁, zero_smul, add_zero]; exact hlin a₁ b₁
    have hx2W : ⁅x, u₂⁆ ∈ W := by rw [hx2, hc₂, zero_smul, add_zero]; exact hlin a₂ b₂
    have hx3W : ⁅x, u₃⁆ ∈ W := by rw [hx3, hc₃, zero_smul, add_zero]; exact hlin a₃ b₃
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb0, hb1, hb2, hb3]
    · rw [lie_self]; exact W.zero_mem
    · exact hx1W
    · exact hx2W
    · exact hx3W
    · rw [lie_comm_neg u₁ x]; exact W.neg_mem hx1W
    · rw [lie_self]; exact W.zero_mem
    · rw [h12]; exact W.zero_mem
    · rw [h13]; exact hu₁W
    · rw [lie_comm_neg u₂ x]; exact W.neg_mem hx2W
    · rw [h21]; exact W.zero_mem
    · rw [lie_self]; exact W.zero_mem
    · rw [h23]; exact hlin β α
    · rw [lie_comm_neg u₃ x]; exact W.neg_mem hx3W
    · rw [h31]; exact W.neg_mem hu₁W
    · rw [h32]; exact W.neg_mem (hlin β α)
    · rw [lie_self]; exact W.zero_mem
  have hD_le_W : D ≤ W := by
    change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ W
    rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
    rintro _ ⟨y, z, rfl⟩
    rw [← bL.sum_repr y, ← bL.sum_repr z, sum_lie]
    refine W.sum_mem fun i _ ↦ ?_
    rw [smul_lie, lie_sum]
    exact W.smul_mem _ (W.sum_mem fun j _ ↦ by rw [lie_smul]; exact W.smul_mem _ (hbr_basis i j))
  have hW_le : Module.finrank ℂ W ≤ 2 := (finrank_range_le_card ![u₁, u₂]).trans (by simp)
  have hD_le_2 : Module.finrank ℂ D ≤ 2 := (Submodule.finrank_mono hD_le_W).trans hW_le
  omega

private lemma exists_burdeSteinhoff4_of_derivedOne_abelian {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 3)
    (eD : Lie3Abelian ≃ₗ⁅ℂ⁆ LieAlgebra.derivedSeries ℂ L 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D := LieAlgebra.derivedSeries ℂ L 1
  let Dsub : Submodule ℂ L := (D : Submodule ℂ L)
  have hD_fin : Module.finrank ℂ Dsub = 3 := hD
  have hD_ab : ∀ y ∈ Dsub, ∀ z ∈ Dsub, ⁅y, z⁆ = 0 := fun y hy z hz ↦ by
    have h0 := eD.symm.map_lie (⟨y, hy⟩ : D) (⟨z, hz⟩ : D)
    rw [Lie3Abelian.lie_eq_zero] at h0
    exact congr_arg Subtype.val (eD.symm.injective (h0.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := exists_vector_not_mem_of_finrank_lt (S := Dsub) (by omega)
  have hinv : ∀ y ∈ Dsub, (LieAlgebra.ad ℂ L x) y ∈ Dsub := fun y _ ↦ by
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨x, y, rfl⟩
  let T : Module.End ℂ D := (LieAlgebra.ad ℂ L x).restrict hinv
  have hT_ne_zero : ∀ w : D, w ≠ 0 → T w ≠ 0 := by
    have hli0 := coordLie3_mapped_linearIndependent eD.toLinearEquiv
    have hsp0 := span_three_eq_of_le hD_fin (eD Lie3Abelian.e₁).2 (eD Lie3Abelian.e₂).2
      (eD Lie3Abelian.e₃).2 hli0
    let bL := basisOfLinearIndependentFour hdim
      (linearIndependent_four_of_three_and_not_mem hli0 (by simpa [hsp0] using hx))
    have hdecomp : ∀ y : L, ∃ (c : ℂ) (d : L), d ∈ Dsub ∧ y = c • x + d := fun y ↦ by
      refine ⟨bL.repr y 0, bL.repr y 1 • (eD Lie3Abelian.e₁ : L) +
        bL.repr y 2 • (eD Lie3Abelian.e₂ : L) + bL.repr y 3 • (eD Lie3Abelian.e₃ : L),
        Dsub.add_mem (Dsub.add_mem
          (Dsub.smul_mem _ (eD Lie3Abelian.e₁).2)
          (Dsub.smul_mem _ (eD Lie3Abelian.e₂).2))
          (Dsub.smul_mem _ (eD Lie3Abelian.e₃).2), ?_⟩
      conv_lhs => rw [← bL.sum_repr y, Fin.sum_univ_four]
      simp only [bL, basisOfLinearIndependentFour_apply]
      change bL.repr y 0 • x + bL.repr y 1 • (eD Lie3Abelian.e₁ : L) +
          bL.repr y 2 • (eD Lie3Abelian.e₂ : L) + bL.repr y 3 • (eD Lie3Abelian.e₃ : L) = _
      abel
    have hle_rng : Dsub ≤ (LinearMap.range T).map Dsub.subtype := by
      change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ _
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨y, z, rfl⟩
      obtain ⟨c₁, d₁, hd₁, rfl⟩ := hdecomp y
      obtain ⟨c₂, d₂, hd₂, rfl⟩ := hdecomp z
      have hbr : ⁅c₁ • x + d₁, c₂ • x + d₂⁆ = ⁅x, c₁ • d₂ - c₂ • d₁⁆ := by
        rw [add_lie, lie_add, lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_self,
          hD_ab d₁ hd₁ d₂ hd₂, lie_comm_neg d₁ x, lie_sub, lie_smul, lie_smul]
        simp only [smul_zero, zero_add, add_zero, smul_neg]
        abel
      rw [SetLike.mem_coe, hbr]
      refine ⟨⟨⁅x, c₁ • d₂ - c₂ • d₁⁆, hinv _ (Dsub.sub_mem
        (Dsub.smul_mem _ hd₂) (Dsub.smul_mem _ hd₁))⟩, ?_, rfl⟩
      exact ⟨⟨c₁ • d₂ - c₂ • d₁, Dsub.sub_mem
        (Dsub.smul_mem _ hd₂) (Dsub.smul_mem _ hd₁)⟩, rfl⟩
    have hrng_top : LinearMap.range T = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      obtain ⟨u, hu, huw⟩ := hle_rng w.2
      exact Subtype.ext huw ▸ hu
    have hD_eq : Module.finrank ℂ D = 3 := hD
    have hfin_rng : Module.finrank ℂ (LinearMap.range T) = 3 := by
      rw [hrng_top, finrank_top, hD_eq]
    have hker0 : Module.finrank ℂ (LinearMap.ker T) = 0 := by
      have h := LinearMap.finrank_range_add_finrank_ker T; omega
    have hker_bot : LinearMap.ker T = ⊥ := Submodule.finrank_eq_zero.mp hker0
    intro w hw hTw
    have : w ∈ LinearMap.ker T := hTw
    rw [hker_bot, Submodule.mem_bot] at this
    exact hw this
  have hli_sub : ∀ w₁ w₂ w₃ : D, LinearIndependent ℂ ![w₁, w₂, w₃] →
      LinearIndependent ℂ ![(w₁ : L), (w₂ : L), (w₃ : L)] := fun w₁ w₂ w₃ hli ↦ by
    have hcomp : ![(w₁ : L), (w₂ : L), (w₃ : L)] =
        Dsub.subtype ∘ ![w₁, w₂, w₃] := by ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact hli.map' Dsub.subtype (Submodule.ker_subtype _)
  rcases exists_jordan_basis_three hD T with
    ⟨lam₁, lam₂, lam₃, w₁, w₂, w₃, hli, hT1, hT2, hT3⟩ |
    ⟨lam₁, lam₂, w₁, w₂, w₃, hli, hT1, hT2, hT3⟩ |
    ⟨μ, w₁, w₂, w₃, hli, hT1, hT2, hT3⟩
  · -- Diagonal Jordan case → .g7
    have hw1_ne : w₁ ≠ 0 := hli.ne_zero 0
    have hw2_ne : w₂ ≠ 0 := hli.ne_zero 1
    have hlam₁ : lam₁ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hT1; exact hT_ne_zero w₁ hw1_ne hT1
    have hlam₂ : lam₂ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hT2; exact hT_ne_zero w₂ hw2_ne hT2
    let x' : L := lam₁⁻¹ • x
    let v₁ : L := (w₁ : L)
    let v₂ : L := (w₂ : L)
    let v₃ : L := (w₃ : L)
    let α : ℂ := lam₁⁻¹ * lam₂
    let β : ℂ := lam₁⁻¹ * lam₃
    have hx'D : x' ∉ Dsub := by
      simpa [x'] using not_mem_smul_add_of_not_mem hx (inv_ne_zero hlam₁) Dsub.zero_mem
    have hli3 := hli_sub w₁ w₂ w₃ hli
    have hsp := span_three_eq_of_le hD_fin w₁.2 w₂.2 w₃.2 hli3
    let b := basisOfLinearIndependentFour hdim
      (linearIndependent_four_of_three_and_not_mem hli3 (by rwa [hsp]))
    have hb0 : b 0 = x' := by simp [b]
    have hb1 : b 1 = v₁ := by simp [b, v₁]
    have hb2 : b 2 = v₂ := by simp [b, v₂]
    have hb3 : b 3 = v₃ := by simp [b, v₃]
    have hxv1 : ⁅x, v₁⁆ = lam₁ • v₁ := congr_arg Subtype.val hT1
    have hxv2 : ⁅x, v₂⁆ = lam₂ • v₂ := congr_arg Subtype.val hT2
    have hxv3 : ⁅x, v₃⁆ = lam₃ • v₃ := congr_arg Subtype.val hT3
    let iso : Lie4G7 α β ≃ₗ⁅ℂ⁆ L :=
      lieEquivCoordLie4OfBasis (fun p q r ↦ LieRing.leibniz_lie p q r) b
        (by
          rw [hb0, hb1, smul_lie, hxv1, smul_smul, inv_mul_cancel₀ hlam₁, one_smul, ← hb1]
          simp)
        (by rw [hb0, hb2, smul_lie, hxv2, smul_smul, ← hb2]; simp [α])
        (by rw [hb0, hb3, smul_lie, hxv3, smul_smul, ← hb3]; simp [β])
        (by rw [hb1, hb2, hD_ab v₁ w₁.2 v₂ w₂.2]; simp)
        (by rw [hb1, hb3, hD_ab v₁ w₁.2 v₃ w₃.2]; simp)
        (by rw [hb2, hb3, hD_ab v₂ w₂.2 v₃ w₃.2]; simp)
    exact ⟨.g7 α β, Or.inl (mul_ne_zero (inv_ne_zero hlam₁) hlam₂), ⟨iso.symm⟩⟩
  · -- 2×2 + 1×1 Jordan case → .g5
    have hw1_ne : w₁ ≠ 0 := hli.ne_zero 0
    have hlam₁ : lam₁ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hT1; exact hT_ne_zero w₁ hw1_ne hT1
    let x' : L := lam₁⁻¹ • x
    let v₁ : L := lam₁⁻¹ • (w₁ : L)
    let v₂ : L := (w₂ : L)
    let v₃ : L := (w₃ : L)
    let α : ℂ := lam₁⁻¹ * lam₂
    have hx'D : x' ∉ Dsub := by
      simpa [x'] using not_mem_smul_add_of_not_mem hx (inv_ne_zero hlam₁) Dsub.zero_mem
    have hli3₀ := hli_sub w₁ w₂ w₃ hli
    have hli3 : LinearIndependent ℂ ![v₁, v₂, v₃] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := Fintype.linearIndependent_iff.mp hli3₀ ![c 0 * lam₁⁻¹, c 1, c 2] (by
        rw [Fin.sum_univ_three] at hc ⊢
        simpa [v₁, v₂, v₃, smul_smul] using hc)
      intro i; fin_cases i
      · exact (mul_eq_zero.mp (h0 0)).resolve_right (inv_ne_zero hlam₁)
      · exact h0 1
      · exact h0 2
    have hv1D : v₁ ∈ Dsub := Dsub.smul_mem _ w₁.2
    have hsp := span_three_eq_of_le hD_fin hv1D w₂.2 w₃.2 hli3
    let b := basisOfLinearIndependentFour hdim
      (linearIndependent_four_of_three_and_not_mem hli3 (by rwa [hsp]))
    have hb0 : b 0 = x' := by simp [b]
    have hb1 : b 1 = v₁ := by simp [b]
    have hb2 : b 2 = v₂ := by simp [b]
    have hb3 : b 3 = v₃ := by simp [b]
    have hxv1 : ⁅x, (w₁ : L)⁆ = lam₁ • (w₁ : L) := congr_arg Subtype.val hT1
    have hxv2 : ⁅x, v₂⁆ = (w₁ : L) + lam₁ • v₂ := congr_arg Subtype.val hT2
    have hxv3 : ⁅x, v₃⁆ = lam₂ • v₃ := congr_arg Subtype.val hT3
    let iso : Lie4G5 α ≃ₗ⁅ℂ⁆ L :=
      lieEquivCoordLie4OfBasis (fun p q r ↦ LieRing.leibniz_lie p q r) b
        (by
          rw [hb0, hb1]
          change ⁅lam₁⁻¹ • x, lam₁⁻¹ • (w₁ : L)⁆ = _
          rw [smul_lie, lie_smul, hxv1, smul_smul, smul_smul,
            show lam₁⁻¹ * lam₁⁻¹ * lam₁ = lam₁⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hlam₁, mul_one]]
          simp [v₁])
        (by
          rw [hb0, hb2, smul_lie, hxv2, smul_add, smul_smul, inv_mul_cancel₀ hlam₁, one_smul,
            show lam₁⁻¹ • (w₁ : L) = b 1 from hb1.symm, ← hb2]
          simp)
        (by rw [hb0, hb3, smul_lie, hxv3, smul_smul, ← hb3]; simp [α])
        (by rw [hb1, hb2, hD_ab v₁ hv1D v₂ w₂.2]; simp)
        (by rw [hb1, hb3, hD_ab v₁ hv1D v₃ w₃.2]; simp)
        (by rw [hb2, hb3, hD_ab v₂ w₂.2 v₃ w₃.2]; simp)
    exact ⟨.g5 α, trivial, ⟨iso.symm⟩⟩
  · -- Single 3×3 Jordan block case → .g6
    have hw1_ne : w₁ ≠ 0 := hli.ne_zero 0
    have hμ : μ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hT1; exact hT_ne_zero w₁ hw1_ne hT1
    let x' : L := μ⁻¹ • x
    let v₁ : L := (μ⁻¹ * μ⁻¹) • (w₁ : L)
    let v₂ : L := μ⁻¹ • (w₂ : L)
    let v₃ : L := (w₃ : L)
    have hx'D : x' ∉ Dsub := by
      simpa [x'] using not_mem_smul_add_of_not_mem hx (inv_ne_zero hμ) Dsub.zero_mem
    have hli3₀ := hli_sub w₁ w₂ w₃ hli
    have hli3 : LinearIndependent ℂ ![v₁, v₂, v₃] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 := Fintype.linearIndependent_iff.mp hli3₀
        ![c 0 * (μ⁻¹ * μ⁻¹), c 1 * μ⁻¹, c 2] (by
          rw [Fin.sum_univ_three] at hc ⊢
          simpa [v₁, v₂, v₃, smul_smul] using hc)
      intro i; fin_cases i
      · exact (mul_eq_zero.mp (h0 0)).resolve_right
          (mul_ne_zero (inv_ne_zero hμ) (inv_ne_zero hμ))
      · exact (mul_eq_zero.mp (h0 1)).resolve_right (inv_ne_zero hμ)
      · exact h0 2
    have hv1D : v₁ ∈ Dsub := Dsub.smul_mem _ w₁.2
    have hv2D : v₂ ∈ Dsub := Dsub.smul_mem _ w₂.2
    have hsp := span_three_eq_of_le hD_fin hv1D hv2D w₃.2 hli3
    let b := basisOfLinearIndependentFour hdim
      (linearIndependent_four_of_three_and_not_mem hli3 (by rwa [hsp]))
    have hb0 : b 0 = x' := by simp [b]
    have hb1 : b 1 = v₁ := by simp [b]
    have hb2 : b 2 = v₂ := by simp [b]
    have hb3 : b 3 = v₃ := by simp [b]
    have hxv1 : ⁅x, (w₁ : L)⁆ = μ • (w₁ : L) := congr_arg Subtype.val hT1
    have hxv2 : ⁅x, (w₂ : L)⁆ = (w₁ : L) + μ • (w₂ : L) := congr_arg Subtype.val hT2
    have hxv3 : ⁅x, v₃⁆ = (w₂ : L) + μ • v₃ := congr_arg Subtype.val hT3
    let iso : Lie4G6 ≃ₗ⁅ℂ⁆ L :=
      lieEquivCoordLie4OfBasis (fun p q r ↦ LieRing.leibniz_lie p q r) b
        (by
          rw [hb0, hb1]
          change ⁅μ⁻¹ • x, (μ⁻¹ * μ⁻¹) • (w₁ : L)⁆ = _
          rw [smul_lie, lie_smul, hxv1, smul_smul, smul_smul,
            show μ⁻¹ * (μ⁻¹ * μ⁻¹) * μ = μ⁻¹ * μ⁻¹ by
              rw [show μ⁻¹ * (μ⁻¹ * μ⁻¹) * μ = (μ⁻¹ * μ⁻¹) * (μ⁻¹ * μ) by ring,
                inv_mul_cancel₀ hμ, mul_one]]
          simp [v₁])
        (by
          rw [hb0, hb2]
          change ⁅μ⁻¹ • x, μ⁻¹ • (w₂ : L)⁆ = _
          rw [smul_lie, lie_smul, hxv2, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            show μ⁻¹ * μ⁻¹ * μ = μ⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hμ, mul_one],
            show (μ⁻¹ * μ⁻¹) • (w₁ : L) = b 1 from hb1.symm]
          simp [v₂])
        (by
          rw [hb0, hb3, smul_lie, hxv3, smul_add, smul_smul, inv_mul_cancel₀ hμ, one_smul,
            show μ⁻¹ • (w₂ : L) = b 2 from hb2.symm, ← hb3]
          simp)
        (by rw [hb1, hb2, hD_ab v₁ hv1D v₂ hv2D]; simp)
        (by rw [hb1, hb3, hD_ab v₁ hv1D v₃ w₃.2]; simp)
        (by rw [hb2, hb3, hD_ab v₂ hv2D v₃ w₃.2]; simp)
    exact ⟨.g6, trivial, ⟨iso.symm⟩⟩

private lemma exists_burdeSteinhoff4_of_derivedOne_heisenberg {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 3)
    (eD : Lie3Heisenberg ≃ₗ⁅ℂ⁆ LieAlgebra.derivedSeries ℂ L 1) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  have hD_fin : Module.finrank ℂ D = 3 := hD
  let u₁ : L := (eD Lie3Heisenberg.e₂ : L)
  let u₂ : L := (eD Lie3Heisenberg.e₃ : L)
  let u₃ : L := (eD Lie3Heisenberg.e₁ : L)
  have h12 : ⁅u₁, u₂⁆ = u₃ := by
    simpa [u₁, u₂, u₃, Lie3Heisenberg.lie_e₂_e₃] using
      (congr_arg Subtype.val (eD.map_lie Lie3Heisenberg.e₂ Lie3Heisenberg.e₃)).symm
  have h13 : ⁅u₁, u₃⁆ = 0 := by
    rw [lie_comm_neg u₁ u₃]
    simpa [u₁, u₃, Lie3Heisenberg.lie_e₁_e₂] using
      congr_arg (fun z : LieAlgebra.derivedSeries ℂ L 1 ↦ -(z : L))
        (eD.map_lie Lie3Heisenberg.e₁ Lie3Heisenberg.e₂).symm
  have h23 : ⁅u₂, u₃⁆ = 0 := by
    rw [lie_comm_neg u₂ u₃]
    simpa [u₂, u₃, Lie3Heisenberg.lie_e₁_e₃] using
      congr_arg (fun z : LieAlgebra.derivedSeries ℂ L 1 ↦ -(z : L))
        (eD.map_lie Lie3Heisenberg.e₁ Lie3Heisenberg.e₃).symm
  have h21 : ⁅u₂, u₁⁆ = -u₃ := by rw [lie_comm_neg u₂ u₁, h12]
  have h31 : ⁅u₃, u₁⁆ = 0 := by rw [lie_comm_neg u₃ u₁, h13, neg_zero]
  have h32 : ⁅u₃, u₂⁆ = 0 := by rw [lie_comm_neg u₃ u₂, h23, neg_zero]
  have hli3 : LinearIndependent ℂ ![u₁, u₂, u₃] := by
    have hli0 := coordLie3_mapped_linearIndependent eD.toLinearEquiv
    rw [Fintype.linearIndependent_iff] at hli0 ⊢
    intro c hc
    rw [Fin.sum_univ_three] at hc
    change c 0 • u₁ + c 1 • u₂ + c 2 • u₃ = 0 at hc
    have h0 := hli0 ![c 2, c 0, c 1] (by
      rw [Fin.sum_univ_three]
      change c 2 • u₃ + c 0 • u₁ + c 1 • u₂ = 0
      rw [← hc]; abel)
    intro i; fin_cases i
    · exact h0 1
    · exact h0 2
    · exact h0 0
  have hu₁D : u₁ ∈ D := (eD Lie3Heisenberg.e₂).2
  have hu₂D : u₂ ∈ D := (eD Lie3Heisenberg.e₃).2
  have hu₃D : u₃ ∈ D := (eD Lie3Heisenberg.e₁).2
  have hspanD : Submodule.span ℂ ({u₁, u₂, u₃} : Set L) = D :=
    span_three_eq_of_le hD_fin hu₁D hu₂D hu₃D hli3
  obtain ⟨x, hx⟩ := exists_vector_not_mem_of_finrank_lt (S := D) (by omega)
  have hexp : ∀ y : L, ∃ a b c : ℂ, ⁅x, y⁆ = a • u₁ + b • u₂ + c • u₃ := fun y ↦ by
    refine exists_three_coord_of_mem_span (hspanD.symm ▸ ?_)
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]; exact Submodule.subset_span ⟨x, y, rfl⟩
  obtain ⟨a₁₁, a₂₁, r₁, hx1⟩ := hexp u₁
  obtain ⟨a₁₂, a₂₂, r₂, hx2⟩ := hexp u₂
  let x₀ : L := (1 : ℂ) • x + ((-r₂) • u₁ + r₁ • u₂)
  have hx₀D : x₀ ∉ D := not_mem_smul_add_of_not_mem hx one_ne_zero
    (D.add_mem (D.smul_mem _ hu₁D) (D.smul_mem _ hu₂D))
  have hx₀1 : ⁅x₀, u₁⁆ = a₁₁ • u₁ + a₂₁ • u₂ := by
    simp only [x₀, one_smul, add_lie, smul_lie, hx1, lie_self, h21, smul_zero, smul_neg]
    module
  have hx₀2 : ⁅x₀, u₂⁆ = a₁₂ • u₁ + a₂₂ • u₂ := by
    simp only [x₀, one_smul, add_lie, smul_lie, hx2, h12, lie_self, smul_zero]
    module
  have hx₀3 : ⁅x₀, u₃⁆ = (a₁₁ + a₂₂) • u₃ := by
    have hJ := leibniz_lie x₀ u₁ u₂
    rw [h12, hx₀1, hx₀2] at hJ
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, smul_zero] at hJ
    rw [hJ]; module
  -- Prove det A = a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0 since D = span {⁅x₀, u₁⁆, ⁅x₀, u₂⁆, u₃} has dim 3.
  have hdet : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0 := by
    intro hdet0
    let S : Submodule ℂ L := Submodule.span ℂ ({⁅x₀, u₁⁆, ⁅x₀, u₂⁆, u₃} : Set L)
    have hD_le_S : D ≤ S := by
      let b₀ := basisOfLinearIndependentFour hdim
        (linearIndependent_four_of_three_and_not_mem hli3 (by rwa [hspanD]))
      have hb₀0 : b₀ 0 = x₀ := by simp [b₀]
      have hb₀1 : b₀ 1 = u₁ := by simp [b₀]
      have hb₀2 : b₀ 2 = u₂ := by simp [b₀]
      have hb₀3 : b₀ 3 = u₃ := by simp [b₀]
      have hg1 : ⁅x₀, u₁⁆ ∈ S := Submodule.subset_span (by simp)
      have hg2 : ⁅x₀, u₂⁆ ∈ S := Submodule.subset_span (by simp)
      have hg3 : u₃ ∈ S := Submodule.subset_span (by simp)
      have hbr : ∀ i j : Fin 4, ⁅b₀ i, b₀ j⁆ ∈ S := fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb₀0, hb₀1, hb₀2, hb₀3]
        · rw [lie_self]; exact S.zero_mem
        · exact hg1
        · exact hg2
        · rw [hx₀3]; exact S.smul_mem _ hg3
        · rw [lie_comm_neg u₁ x₀]; exact S.neg_mem hg1
        · rw [lie_self]; exact S.zero_mem
        · rw [h12]; exact hg3
        · rw [h13]; exact S.zero_mem
        · rw [lie_comm_neg u₂ x₀]; exact S.neg_mem hg2
        · rw [h21]; exact S.neg_mem hg3
        · rw [lie_self]; exact S.zero_mem
        · rw [h23]; exact S.zero_mem
        · rw [lie_comm_neg u₃ x₀, hx₀3]; exact S.neg_mem (S.smul_mem _ hg3)
        · rw [h31]; exact S.zero_mem
        · rw [h32]; exact S.zero_mem
        · rw [lie_self]; exact S.zero_mem
      change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ S
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨y, z, rfl⟩
      rw [← b₀.sum_repr y, ← b₀.sum_repr z, sum_lie]
      refine S.sum_mem fun i _ ↦ ?_
      rw [smul_lie, lie_sum]
      exact S.smul_mem _ (S.sum_mem fun j _ ↦ by rw [lie_smul]; exact S.smul_mem _ (hbr i j))
    have hS_le2 : Module.finrank ℂ S ≤ 2 := by
      have hexists2 : ∃ w : L, S ≤ Submodule.span ℂ (Set.range ![w, u₃]) := by
        by_cases hcol1 : a₁₁ = 0 ∧ a₂₁ = 0
        · refine ⟨⁅x₀, u₂⁆, ?_⟩
          rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
          · simp [hx₀1, hcol1.1, hcol1.2]
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
        · refine ⟨⁅x₀, u₁⁆, ?_⟩
          have hdep : ∃ c : ℂ, ⁅x₀, u₂⁆ = c • ⁅x₀, u₁⁆ := by
            by_cases ha11 : a₁₁ = 0
            · have ha21 : a₂₁ ≠ 0 := fun h0 ↦ hcol1 ⟨ha11, h0⟩
              have ha12 : a₁₂ = 0 := by
                rw [ha11, zero_mul, zero_sub, neg_eq_zero] at hdet0
                exact (mul_eq_zero.mp hdet0).resolve_right ha21
              refine ⟨a₂₁⁻¹ * a₂₂, ?_⟩
              rw [hx₀1, hx₀2, ha11, ha12, zero_smul, zero_add, zero_add, smul_smul,
                mul_comm a₂₁⁻¹, mul_assoc, inv_mul_cancel₀ ha21, mul_one]
            · refine ⟨a₁₁⁻¹ * a₁₂, ?_⟩
              have hrel : a₂₂ = a₁₁⁻¹ * a₁₂ * a₂₁ := by
                have h1 : a₁₁ * a₂₂ = a₁₂ * a₂₁ := sub_eq_zero.mp hdet0
                calc a₂₂ = a₁₁⁻¹ * (a₁₁ * a₂₂) := by
                        rw [← mul_assoc, inv_mul_cancel₀ ha11, one_mul]
                  _ = a₁₁⁻¹ * a₁₂ * a₂₁ := by rw [h1, mul_assoc]
              rw [hx₀1, hx₀2, hrel, smul_add, smul_smul, smul_smul,
                show a₁₁⁻¹ * a₁₂ * a₁₁ = a₁₂ by
                  rw [mul_comm (a₁₁⁻¹ * a₁₂), ← mul_assoc, mul_inv_cancel₀ ha11, one_mul]]
          obtain ⟨c, hc⟩ := hdep
          rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
          · exact Submodule.subset_span ⟨0, rfl⟩
          · rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.subset_span ⟨1, rfl⟩
      obtain ⟨w, hw⟩ := hexists2
      exact (Submodule.finrank_mono hw).trans ((finrank_range_le_card ![w, u₃]).trans (by simp))
    have hD_le2 := (Submodule.finrank_mono hD_le_S).trans hS_le2
    omega
  -- Bracket and linear independence on the 2D Heisenberg plane + u₃
  have hpair_br : ∀ p₁ p₂ q₁ q₂ : ℂ,
      ⁅p₁ • u₁ + p₂ • u₂, q₁ • u₁ + q₂ • u₂⁆ = (p₁ * q₂ - p₂ * q₁) • u₃ := fun p₁ p₂ q₁ q₂ ↦ by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h12, h21, smul_zero, smul_neg]
    module
  have hpair_u3 : ∀ p₁ p₂ c : ℂ, ⁅p₁ • u₁ + p₂ • u₂, c • u₃⁆ = 0 := fun p₁ p₂ c ↦ by
    simp [add_lie, smul_lie, lie_smul, h13, h23]
  have hli_heis : ∀ p₁ p₂ q₁ q₂ δ : ℂ, p₁ * q₂ - p₂ * q₁ ≠ 0 → δ ≠ 0 →
      LinearIndependent ℂ ![p₁ • u₁ + p₂ • u₂, q₁ • u₁ + q₂ • u₂, δ • u₃] :=
    fun p₁ p₂ q₁ q₂ δ hδ2 hδ ↦ by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_three] at hc
      change c 0 • (p₁ • u₁ + p₂ • u₂) + c 1 • (q₁ • u₁ + q₂ • u₂) + c 2 • (δ • u₃) = 0 at hc
      have h0 := Fintype.linearIndependent_iff.mp hli3
        ![c 0 * p₁ + c 1 * q₁, c 0 * p₂ + c 1 * q₂, c 2 * δ] (by
          rw [Fin.sum_univ_three]
          change (c 0 * p₁ + c 1 * q₁) • u₁ + (c 0 * p₂ + c 1 * q₂) • u₂ + (c 2 * δ) • u₃ = 0
          rw [← hc]; module)
      have hc01_1 : c 0 * p₁ + c 1 * q₁ = 0 := h0 0
      have hc01_2 : c 0 * p₂ + c 1 * q₂ = 0 := h0 1
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (h0 2)).resolve_right hδ
      have hc0 : c 0 = 0 := by
        have hmul : c 0 * (p₁ * q₂ - p₂ * q₁) = 0 := by
          linear_combination q₂ * hc01_1 - q₁ * hc01_2
        exact (mul_eq_zero.mp hmul).resolve_right hδ2
      have hc1 : c 1 = 0 := by
        have hmul : c 1 * (p₁ * q₂ - p₂ * q₁) = 0 := by
          linear_combination -p₂ * hc01_1 + p₁ * hc01_2
        exact (mul_eq_zero.mp hmul).resolve_right hδ2
      intro i; fin_cases i; exacts [hc0, hc1, hc2]
  -- Solve 2×2 quadratic eigenvalue problem on span {u₁, u₂}
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ * a₂₁)
    (by omega : 0 < 2)
  by_cases hs0 : s = 0
  · -- Repeated eigenvalue μ = (a₁₁ + a₂₂) / 2
    have hdisc0 : (a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ * a₂₁ = 0 := by rw [← hs, hs0, zero_pow (by omega)]
    let μ : ℂ := (a₁₁ + a₂₂) / 2
    have hμ_sq : μ ^ 2 = a₁₁ * a₂₂ - a₁₂ * a₂₁ := by
      dsimp only [μ]; linear_combination 4⁻¹ * hdisc0
    have hμ : μ ≠ 0 := fun h0 ↦ hdet (by rw [← hμ_sq, h0, zero_pow (by omega)])
    -- Cayley-Hamilton (ad x₀ - μ)^2 = 0 on span {u₁, u₂}
    have hCH : ∀ c₁ c₂ : ℂ,
        let w := c₁ • u₁ + c₂ • u₂
        let nw := ⁅x₀, w⁆ - μ • w
        ⁅x₀, nw⁆ = μ • nw := fun c₁ c₂ ↦ by
      dsimp only
      have htr : a₁₁ + a₂₂ = 2 * μ := by dsimp only [μ]; ring
      have h1 : (a₁₁ - μ) ^ 2 + a₁₂ * a₂₁ = 0 := by
        calc (a₁₁ - μ) ^ 2 + a₁₂ * a₂₁
            = ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ * a₂₁) / 4 := by dsimp only [μ]; ring
          _ = 0 := by rw [hdisc0, zero_div]
      have h2 : (a₂₂ - μ) ^ 2 + a₁₂ * a₂₁ = 0 := by
        calc (a₂₂ - μ) ^ 2 + a₁₂ * a₂₁
            = ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ * a₂₁) / 4 := by dsimp only [μ]; ring
          _ = 0 := by rw [hdisc0, zero_div]
      have hnw : ⁅x₀, c₁ • u₁ + c₂ • u₂⁆ - μ • (c₁ • u₁ + c₂ • u₂) =
          (c₁ * (a₁₁ - μ) + c₂ * a₁₂) • u₁ + (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) • u₂ := by
        rw [lie_add, lie_smul, lie_smul, hx₀1, hx₀2]; module
      rw [hnw, lie_add, lie_smul, lie_smul, hx₀1, hx₀2]
      have hc_u1 : (c₁ * (a₁₁ - μ) + c₂ * a₁₂) * a₁₁ + (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) * a₁₂ =
          μ * (c₁ * (a₁₁ - μ) + c₂ * a₁₂) := by
        linear_combination c₁ * h1 + c₂ * a₁₂ * htr
      have hc_u2 : (c₁ * (a₁₁ - μ) + c₂ * a₁₂) * a₂₁ + (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) * a₂₂ =
          μ * (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) := by
        linear_combination c₂ * h2 + c₁ * a₂₁ * htr
      calc (c₁ * (a₁₁ - μ) + c₂ * a₁₂) • (a₁₁ • u₁ + a₂₁ • u₂) +
            (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) • (a₁₂ • u₁ + a₂₂ • u₂)
          = ((c₁ * (a₁₁ - μ) + c₂ * a₁₂) * a₁₁ + (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) * a₁₂) • u₁ +
            ((c₁ * (a₁₁ - μ) + c₂ * a₁₂) * a₂₁ + (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) * a₂₂) • u₂ := by
              module
        _ = (μ * (c₁ * (a₁₁ - μ) + c₂ * a₁₂)) • u₁ +
            (μ * (c₁ * a₂₁ + c₂ * (a₂₂ - μ))) • u₂ := by rw [hc_u1, hc_u2]
        _ = μ • ((c₁ * (a₁₁ - μ) + c₂ * a₁₂) • u₁ + (c₁ * a₂₁ + c₂ * (a₂₂ - μ)) • u₂) := by
              module
    by_cases hscalar : ⁅x₀, u₁⁆ = μ • u₁ ∧ ⁅x₀, u₂⁆ = μ • u₂
    · -- Scalar matrix μ I₂ → .heisDiag 1
      let x' : L := μ⁻¹ • x₀
      have hx'D : x' ∉ D := by
        simpa [x'] using not_mem_smul_add_of_not_mem hx₀D (inv_ne_zero hμ) D.zero_mem
      let b := basisOfLinearIndependentFour hdim
        (linearIndependent_four_of_three_and_not_mem hli3 (by rwa [hspanD]))
      have hb0 : b 0 = x' := by simp [b]
      have hb1 : b 1 = u₁ := by simp [b]
      have hb2 : b 2 = u₂ := by simp [b]
      have hb3 : b 3 = u₃ := by simp [b]
      have hx'3 : ⁅x', u₃⁆ = (1 + (1 : ℂ)) • u₃ := by
        have hJ := leibniz_lie x' u₁ u₂
        have hx'1 : ⁅x', u₁⁆ = u₁ := by
          rw [show x' = μ⁻¹ • x₀ from rfl, smul_lie, hscalar.1, smul_smul,
            inv_mul_cancel₀ hμ, one_smul]
        have hx'2 : ⁅x', u₂⁆ = u₂ := by
          rw [show x' = μ⁻¹ • x₀ from rfl, smul_lie, hscalar.2, smul_smul,
            inv_mul_cancel₀ hμ, one_smul]
        rw [h12, hx'1, hx'2, h12] at hJ
        rw [hJ]; module
      let iso : Lie4HeisDiag 1 ≃ₗ⁅ℂ⁆ L :=
        lieEquivCoordLie4OfBasis (fun p q r ↦ LieRing.leibniz_lie p q r) b
          (by
            rw [hb0, hb1, smul_lie, hscalar.1, smul_smul, inv_mul_cancel₀ hμ, one_smul, ← hb1]
            simp)
          (by
            rw [hb0, hb2, smul_lie, hscalar.2, smul_smul, inv_mul_cancel₀ hμ, one_smul, ← hb2]
            simp)
          (by rw [hb0, hb3, hx'3, ← hb3]; simp)
          (by rw [hb1, hb2, h12, ← hb3]; simp)
          (by rw [hb1, hb3, h13]; simp)
          (by rw [hb2, hb3, h23]; simp)
      exact ⟨.heisDiag 1, trivial, ⟨iso.symm⟩⟩
    · -- Non-scalar Jordan 2×2 block → .heisJordan
      obtain ⟨c₁, c₂, hnw_ne⟩ : ∃ c₁ c₂ : ℂ,
          ⁅x₀, c₁ • u₁ + c₂ • u₂⁆ - μ • (c₁ • u₁ + c₂ • u₂) ≠ 0 := by
        by_cases h1 : ⁅x₀, u₁⁆ = μ • u₁
        · have h2 : ⁅x₀, u₂⁆ ≠ μ • u₂ := fun h2 ↦ hscalar ⟨h1, h2⟩
          exact ⟨0, 1, by simpa [sub_ne_zero] using h2⟩
        · exact ⟨1, 0, by simpa [sub_ne_zero] using h1⟩
      let q₁ : ℂ := c₁ * (a₁₁ - μ) + c₂ * a₁₂
      let q₂ : ℂ := c₁ * a₂₁ + c₂ * (a₂₂ - μ)
      let v₂ : L := c₁ • u₁ + c₂ • u₂
      let v₁ : L := q₁ • u₁ + q₂ • u₂
      have hv1_eq : v₁ = ⁅x₀, v₂⁆ - μ • v₂ := by
        dsimp only [v₁, v₂, q₁, q₂]; rw [lie_add, lie_smul, lie_smul, hx₀1, hx₀2]; module
      have hv1_ne : v₁ ≠ 0 := hv1_eq ▸ hnw_ne
      have hxv1 : ⁅x₀, v₁⁆ = μ • v₁ := by rw [hv1_eq]; exact hCH c₁ c₂
      have hxv2 : ⁅x₀, v₂⁆ = v₁ + μ • v₂ := eq_add_of_sub_eq hv1_eq.symm
      have hδ2 : q₁ * c₂ - q₂ * c₁ ≠ 0 := by
        intro h0
        have hli12 : LinearIndependent ℂ ![v₁, v₂] := by
          rw [Fintype.linearIndependent_iff]; intro d hd
          have hd' : d 0 • v₁ + d 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hd
          have hN : ⁅x₀, d 0 • v₁ + d 1 • v₂⁆ - μ • (d 0 • v₁ + d 1 • v₂) = 0 := by
            rw [hd', lie_zero, smul_zero, sub_self]
          have hN' : d 1 • v₁ = 0 := by
            calc d 1 • v₁
                = (d 0 • (μ • v₁) + d 1 • (v₁ + μ • v₂)) - μ • (d 0 • v₁ + d 1 • v₂) := by module
              _ = ⁅x₀, d 0 • v₁ + d 1 • v₂⁆ - μ • (d 0 • v₁ + d 1 • v₂) := by
                    rw [lie_add, lie_smul, lie_smul, hxv1, hxv2]
              _ = 0 := hN
          have hd1 : d 1 = 0 := (smul_eq_zero.mp hN').resolve_right hv1_ne
          rw [hd1, zero_smul, add_zero] at hd'
          have hd0 : d 0 = 0 := (smul_eq_zero.mp hd').resolve_right hv1_ne
          intro i; fin_cases i; exacts [hd0, hd1]
        by_cases hq1 : q₁ ≠ 0
        · have hdep := Fintype.linearIndependent_iff.mp hli12 ![-c₁, q₁] (by
            rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v₁, v₂]
            calc (-c₁) • (q₁ • u₁ + q₂ • u₂) + q₁ • (c₁ • u₁ + c₂ • u₂)
                = (q₁ * c₂ - q₂ * c₁) • u₂ := by module
              _ = 0 := by rw [h0, zero_smul]) 1
          exact hq1 hdep
        · push Not at hq1
          have hq2 : q₂ ≠ 0 := fun hq2 ↦ hv1_ne (by simp [v₁, hq1, hq2])
          have hdep := Fintype.linearIndependent_iff.mp hli12 ![-c₂, q₂] (by
            rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, v₁, v₂]
            calc (-c₂) • (q₁ • u₁ + q₂ • u₂) + q₂ • (c₁ • u₁ + c₂ • u₂)
                = -(q₁ * c₂ - q₂ * c₁) • u₁ := by module
              _ = 0 := by rw [h0, neg_zero, zero_smul]) 1
          exact hq2 hdep
      let x' : L := μ⁻¹ • x₀
      let w₁ : L := (μ⁻¹ * q₁) • u₁ + (μ⁻¹ * q₂) • u₂
      let w₂ : L := v₂
      let δ : ℂ := (μ⁻¹ * q₁) * c₂ - (μ⁻¹ * q₂) * c₁
      let w₃ : L := δ • u₃
      have hδ : δ ≠ 0 := by
        have hfac : δ = μ⁻¹ * (q₁ * c₂ - q₂ * c₁) := by dsimp only [δ]; ring
        rw [hfac]; exact mul_ne_zero (inv_ne_zero hμ) hδ2
      have hw1_eq : w₁ = μ⁻¹ • v₁ := by dsimp only [w₁, v₁]; module
      have hx'D : x' ∉ D := by
        simpa [x'] using not_mem_smul_add_of_not_mem hx₀D (inv_ne_zero hμ) D.zero_mem
      have hli_w : LinearIndependent ℂ ![w₁, w₂, w₃] := hli_heis _ _ _ _ δ hδ hδ
      have hw1D : w₁ ∈ D := D.add_mem (D.smul_mem _ hu₁D) (D.smul_mem _ hu₂D)
      have hw2D : w₂ ∈ D := D.add_mem (D.smul_mem _ hu₁D) (D.smul_mem _ hu₂D)
      have hw3D : w₃ ∈ D := D.smul_mem _ hu₃D
      have hsp_w := span_three_eq_of_le hD_fin hw1D hw2D hw3D hli_w
      let b := basisOfLinearIndependentFour hdim
        (linearIndependent_four_of_three_and_not_mem hli_w (by rwa [hsp_w]))
      have hb0 : b 0 = x' := by simp [b]
      have hb1 : b 1 = w₁ := by simp [b]
      have hb2 : b 2 = w₂ := by simp [b]
      have hb3 : b 3 = w₃ := by simp [b]
      have hw12 : ⁅w₁, w₂⁆ = w₃ := hpair_br (μ⁻¹ * q₁) (μ⁻¹ * q₂) c₁ c₂
      have hx'w1 : ⁅x', w₁⁆ = w₁ := by
        rw [show x' = μ⁻¹ • x₀ from rfl, hw1_eq, smul_lie, lie_smul, hxv1, smul_smul, smul_smul,
          show μ⁻¹ * μ⁻¹ * μ = μ⁻¹ by rw [mul_assoc, inv_mul_cancel₀ hμ, mul_one]]
      have hx'w2 : ⁅x', w₂⁆ = w₁ + w₂ := by
        rw [show x' = μ⁻¹ • x₀ from rfl, hw1_eq, smul_lie, hxv2, smul_add, smul_smul,
          inv_mul_cancel₀ hμ, one_smul]
      have hx'w3 : ⁅x', w₃⁆ = (2 : ℂ) • w₃ := by
        have hJ := leibniz_lie x' w₁ w₂
        rw [hx'w1, hx'w2, lie_add w₁ w₁ w₂, lie_self, zero_add] at hJ
        rw [hw12] at hJ
        rw [hJ]; module
      let iso : Lie4HeisJordan ≃ₗ⁅ℂ⁆ L :=
        lieEquivCoordLie4OfBasis (fun p q r ↦ LieRing.leibniz_lie p q r) b
          (by rw [hb0, hb1, hx'w1, ← hb1]; simp)
          (by rw [hb0, hb2, hx'w2, ← hb1, ← hb2]; simp)
          (by rw [hb0, hb3, hx'w3, ← hb3]; simp)
          (by rw [hb1, hb2, hw12, ← hb3]; simp)
          (by rw [hb1, hb3]; exact (hpair_u3 _ _ δ).trans (by simp))
          (by rw [hb2, hb3]; exact (hpair_u3 _ _ δ).trans (by simp))
      exact ⟨.heisJordan, trivial, ⟨iso.symm⟩⟩
  · -- Distinct eigenvalues lam₁ ≠ lam₂ → .heisDiag (lam₁⁻¹ * lam₂)
    let lam₁ : ℂ := (a₁₁ + a₂₂ + s) / 2
    let lam₂ : ℂ := (a₁₁ + a₂₂ - s) / 2
    have hprod : lam₁ * lam₂ = a₁₁ * a₂₂ - a₁₂ * a₂₁ := by
      dsimp only [lam₁, lam₂]; linear_combination -4⁻¹ * hs
    have hsum : lam₁ + lam₂ = a₁₁ + a₂₂ := by dsimp only [lam₁, lam₂]; ring
    have hlam₁ : lam₁ ≠ 0 := left_ne_zero_of_mul (hprod ▸ hdet)
    have hlam_ne : lam₁ ≠ lam₂ := fun heq ↦ hs0 (by
      have hs' : s = lam₁ - lam₂ := by dsimp only [lam₁, lam₂]; ring
      rw [hs', heq, sub_self])
    -- Construct eigenvector for μ₁ given the other root μ₂ with μ₁ + μ₂ = tr, μ₁ * μ₂ = det
    have heig_pair : ∀ μ₁ μ₂ : ℂ, μ₁ + μ₂ = a₁₁ + a₂₂ → μ₁ * μ₂ = a₁₁ * a₂₂ - a₁₂ * a₂₁ →
        (a₁₁ - μ₂) ^ 2 + (a₂₂ - μ₂) ^ 2 + 2 * a₁₂ * a₂₁ ≠ 0 →
        ∃ p₁ p₂ : ℂ, (p₁ ≠ 0 ∨ p₂ ≠ 0) ∧
          ⁅x₀, p₁ • u₁ + p₂ • u₂⁆ = μ₁ • (p₁ • u₁ + p₂ • u₂) :=
      fun μ₁ μ₂ htr hpr hnz ↦ by
        have hvec : ∀ c₁ c₂ : ℂ,
            let p₁ := c₁ * (a₁₁ - μ₂) + c₂ * a₁₂
            let p₂ := c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)
            ⁅x₀, p₁ • u₁ + p₂ • u₂⁆ = μ₁ • (p₁ • u₁ + p₂ • u₂) := fun c₁ c₂ ↦ by
          dsimp only
          rw [lie_add, lie_smul, lie_smul, hx₀1, hx₀2]
          have hc1 : (c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) * a₁₁ +
              (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) * a₁₂ =
              μ₁ * (c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) := by
            linear_combination (-c₁ * a₁₁ - c₂ * a₁₂) * htr + c₁ * hpr
          have hc2 : (c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) * a₂₁ +
              (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) * a₂₂ =
              μ₁ * (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) := by
            linear_combination (-c₁ * a₂₁ - c₂ * a₂₂) * htr + c₂ * hpr
          calc (c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) • (a₁₁ • u₁ + a₂₁ • u₂) +
                (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) • (a₁₂ • u₁ + a₂₂ • u₂)
              = ((c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) * a₁₁ +
                  (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) * a₁₂) • u₁ +
                ((c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) * a₂₁ +
                  (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) * a₂₂) • u₂ := by module
            _ = (μ₁ * (c₁ * (a₁₁ - μ₂) + c₂ * a₁₂)) • u₁ +
                (μ₁ * (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂))) • u₂ := by rw [hc1, hc2]
            _ = μ₁ • ((c₁ * (a₁₁ - μ₂) + c₂ * a₁₂) • u₁ +
                (c₁ * a₂₁ + c₂ * (a₂₂ - μ₂)) • u₂) := by module
        by_cases hcol : a₁₁ - μ₂ ≠ 0 ∨ a₂₁ ≠ 0
        · refine ⟨a₁₁ - μ₂, a₂₁, hcol, ?_⟩
          simpa using hvec 1 0
        · push Not at hcol
          have hcol2 : a₁₂ ≠ 0 ∨ a₂₂ - μ₂ ≠ 0 := by
            by_contra hboth; push Not at hboth
            exact hnz (by rw [hcol.1, hboth.2, hcol.2]; ring)
          refine ⟨a₁₂, a₂₂ - μ₂, hcol2, ?_⟩
          simpa using hvec 0 1
    have hnz1 : (a₁₁ - lam₂) ^ 2 + (a₂₂ - lam₂) ^ 2 + 2 * a₁₂ * a₂₁ ≠ 0 := by
      have hid : (a₁₁ - lam₂) ^ 2 + (a₂₂ - lam₂) ^ 2 + 2 * a₁₂ * a₂₁ = s ^ 2 := by
        dsimp only [lam₂]; linear_combination -2⁻¹ * hs
      rw [hid]; exact pow_ne_zero 2 hs0
    have hnz2 : (a₁₁ - lam₁) ^ 2 + (a₂₂ - lam₁) ^ 2 + 2 * a₁₂ * a₂₁ ≠ 0 := by
      have hid : (a₁₁ - lam₁) ^ 2 + (a₂₂ - lam₁) ^ 2 + 2 * a₁₂ * a₂₁ = s ^ 2 := by
        dsimp only [lam₁]; linear_combination -2⁻¹ * hs
      rw [hid]; exact pow_ne_zero 2 hs0
    obtain ⟨p₁, p₂, hp_nz, hxp⟩ := heig_pair lam₁ lam₂ hsum hprod hnz1
    obtain ⟨q₁, q₂, hq_nz, hxq⟩ :=
      heig_pair lam₂ lam₁ (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod) hnz2
    let w₁ : L := p₁ • u₁ + p₂ • u₂
    let w₂ : L := q₁ • u₁ + q₂ • u₂
    let δ : ℂ := p₁ * q₂ - p₂ * q₁
    let w₃ : L := δ • u₃
    have hw1_ne : w₁ ≠ 0 := fun h0 ↦ by
      have hc := Fintype.linearIndependent_iff.mp hli3 ![p₁, p₂, 0] (by
        rw [Fin.sum_univ_three]
        simpa [w₁] using h0)
      rcases hp_nz with hp | hp
      · exact hp (hc 0)
      · exact hp (hc 1)
    have hδ : δ ≠ 0 := fun h0 ↦ by
      have hprop : ∃ c : ℂ, c ≠ 0 ∧ w₂ = c • w₁ := by
        rcases hp_nz with hp1 | hp2
        · have hq2_eq : q₂ = p₁⁻¹ * q₁ * p₂ := by
            have h1 : p₁ * q₂ = p₂ * q₁ := sub_eq_zero.mp h0
            calc q₂ = p₁⁻¹ * (p₁ * q₂) := by rw [← mul_assoc, inv_mul_cancel₀ hp1, one_mul]
              _ = p₁⁻¹ * q₁ * p₂ := by rw [h1]; ring
          have hq1 : q₁ ≠ 0 := by
            rcases hq_nz with hq1 | hq2
            · exact hq1
            · intro hq10; rw [hq10, mul_zero, zero_mul] at hq2_eq; exact hq2 hq2_eq
          refine ⟨p₁⁻¹ * q₁, mul_ne_zero (inv_ne_zero hp1) hq1, ?_⟩
          dsimp only [w₁, w₂]; rw [hq2_eq, smul_add, smul_smul, smul_smul,
            show p₁⁻¹ * q₁ * p₁ = q₁ by rw [mul_comm (p₁⁻¹ * q₁), ← mul_assoc,
              mul_inv_cancel₀ hp1, one_mul]]
        · have hq1_eq : q₁ = p₂⁻¹ * q₂ * p₁ := by
            have h1 : p₂ * q₁ = p₁ * q₂ := (sub_eq_zero.mp h0).symm
            calc q₁ = p₂⁻¹ * (p₂ * q₁) := by rw [← mul_assoc, inv_mul_cancel₀ hp2, one_mul]
              _ = p₂⁻¹ * q₂ * p₁ := by rw [h1]; ring
          have hq2 : q₂ ≠ 0 := by
            rcases hq_nz with hq1 | hq2
            · intro hq20; rw [hq20, mul_zero, zero_mul] at hq1_eq; exact hq1 hq1_eq
            · exact hq2
          refine ⟨p₂⁻¹ * q₂, mul_ne_zero (inv_ne_zero hp2) hq2, ?_⟩
          dsimp only [w₁, w₂]; rw [hq1_eq, smul_add, smul_smul, smul_smul,
            show p₂⁻¹ * q₂ * p₂ = q₂ by rw [mul_comm (p₂⁻¹ * q₂), ← mul_assoc,
              mul_inv_cancel₀ hp2, one_mul]]
      obtain ⟨c, hc_ne, hcw⟩ := hprop
      have heq : (c * (lam₂ - lam₁)) • w₁ = 0 := by
        calc (c * (lam₂ - lam₁)) • w₁ = lam₂ • (c • w₁) - c • (lam₁ • w₁) := by module
          _ = ⁅x₀, w₂⁆ - c • ⁅x₀, w₁⁆ := by rw [← hcw, hxq, hxp]
          _ = 0 := by rw [hcw, lie_smul, sub_self]
      have hcz := (smul_eq_zero.mp heq).resolve_right hw1_ne
      exact hlam_ne (sub_eq_zero.mp ((mul_eq_zero.mp hcz).resolve_left hc_ne)).symm
    let x' : L := lam₁⁻¹ • x₀
    let α : ℂ := lam₁⁻¹ * lam₂
    have hx'D : x' ∉ D := by
      simpa [x'] using not_mem_smul_add_of_not_mem hx₀D (inv_ne_zero hlam₁) D.zero_mem
    have hli_w : LinearIndependent ℂ ![w₁, w₂, w₃] := hli_heis p₁ p₂ q₁ q₂ δ hδ hδ
    have hw1D : w₁ ∈ D := D.add_mem (D.smul_mem _ hu₁D) (D.smul_mem _ hu₂D)
    have hw2D : w₂ ∈ D := D.add_mem (D.smul_mem _ hu₁D) (D.smul_mem _ hu₂D)
    have hw3D : w₃ ∈ D := D.smul_mem _ hu₃D
    have hsp_w := span_three_eq_of_le hD_fin hw1D hw2D hw3D hli_w
    let b := basisOfLinearIndependentFour hdim
      (linearIndependent_four_of_three_and_not_mem hli_w (by rwa [hsp_w]))
    have hb0 : b 0 = x' := by simp [b]
    have hb1 : b 1 = w₁ := by simp [b]
    have hb2 : b 2 = w₂ := by simp [b]
    have hb3 : b 3 = w₃ := by simp [b]
    have hw12 : ⁅w₁, w₂⁆ = w₃ := hpair_br p₁ p₂ q₁ q₂
    have hx'w1 : ⁅x', w₁⁆ = w₁ := by
      rw [show x' = lam₁⁻¹ • x₀ from rfl, smul_lie, hxp, smul_smul, inv_mul_cancel₀ hlam₁,
        one_smul]
    have hx'w2 : ⁅x', w₂⁆ = α • w₂ := by
      rw [show x' = lam₁⁻¹ • x₀ from rfl, smul_lie, hxq, smul_smul]
    have hx'w3 : ⁅x', w₃⁆ = (1 + α) • w₃ := by
      have hJ := leibniz_lie x' w₁ w₂
      rw [hx'w1, hx'w2, lie_smul α w₁ w₂] at hJ
      rw [hw12] at hJ
      rw [hJ]; module
    let iso : Lie4HeisDiag α ≃ₗ⁅ℂ⁆ L :=
      lieEquivCoordLie4OfBasis (fun p q r ↦ LieRing.leibniz_lie p q r) b
        (by rw [hb0, hb1, hx'w1, ← hb1]; simp)
        (by rw [hb0, hb2, hx'w2, ← hb2]; simp)
        (by rw [hb0, hb3, hx'w3, ← hb3]; simp)
        (by rw [hb1, hb2, hw12, ← hb3]; simp)
        (by rw [hb1, hb3]; exact (hpair_u3 p₁ p₂ δ).trans (by simp))
        (by rw [hb2, hb3]; exact (hpair_u3 q₁ q₂ δ).trans (by simp))
    exact ⟨.heisDiag α, trivial, ⟨iso.symm⟩⟩

/-- Every four-dimensional complex Lie algebra with three-dimensional derived ideal $[L, L]$ is
isomorphic to a canonical `BurdeSteinhoff4` model. -/
theorem exists_burdeSteinhoff4_of_finrank_derivedOne_three {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (hdim : Module.finrank ℂ L = 4)
    (hD : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1) = 3) :
    ∃ m : BurdeSteinhoff4, m.IsCanonical ∧ Nonempty (L ≃ₗ⁅ℂ⁆ m.toLie) := by
  obtain ⟨m₃, ⟨eD⟩⟩ := exists_lieEquiv_of_finrank_eq_three hD
  cases m₃ with
  | abelian =>
    exact exists_burdeSteinhoff4_of_derivedOne_abelian hdim hD eD
  | heisenberg =>
    exact exists_burdeSteinhoff4_of_derivedOne_heisenberg hdim hD eD
  | solvableJordan =>
    refine False.elim (not_derivedOne_solvable_two_step hdim hD
      (eD Lie3SolvableJordan.e₁).2 (eD Lie3SolvableJordan.e₂).2 (eD Lie3SolvableJordan.e₃).2
      (coordLie3_mapped_linearIndependent eD.toLinearEquiv) (α := 1) (β := 1) ?_ ?_ ?_)
    · simpa [Lie3SolvableJordan.lie_e₁_e₂] using
        (congr_arg Subtype.val (eD.map_lie Lie3SolvableJordan.e₁ Lie3SolvableJordan.e₂)).symm
    · simpa [Lie3SolvableJordan.lie_e₁_e₃] using
        (congr_arg Subtype.val (eD.map_lie Lie3SolvableJordan.e₁ Lie3SolvableJordan.e₃)).symm
    · simpa [Lie3SolvableJordan.lie_e₂_e₃] using
        (congr_arg Subtype.val (eD.map_lie Lie3SolvableJordan.e₂ Lie3SolvableJordan.e₃)).symm
  | solvableDiag α =>
    refine False.elim (not_derivedOne_solvable_two_step hdim hD
      (eD (Lie3SolvableDiag.e₁ α)).2 (eD (Lie3SolvableDiag.e₂ α)).2 (eD (Lie3SolvableDiag.e₃ α)).2
      (coordLie3_mapped_linearIndependent eD.toLinearEquiv) (α := α) (β := 0) ?_ ?_ ?_)
    · simpa [Lie3SolvableDiag.lie_e₁_e₂] using
        (congr_arg Subtype.val (eD.map_lie (Lie3SolvableDiag.e₁ α) (Lie3SolvableDiag.e₂ α))).symm
    · simpa [Lie3SolvableDiag.lie_e₁_e₃] using
        (congr_arg Subtype.val (eD.map_lie (Lie3SolvableDiag.e₁ α) (Lie3SolvableDiag.e₃ α))).symm
    · simpa [Lie3SolvableDiag.lie_e₂_e₃] using
        (congr_arg Subtype.val (eD.map_lie (Lie3SolvableDiag.e₂ α) (Lie3SolvableDiag.e₃ α))).symm
  | sl2 =>
    exact exists_burdeSteinhoff4_of_derivedOne_sl2 hdim hD eD

end DimThreeDerived

end Papers.arxiv_2410_07957
