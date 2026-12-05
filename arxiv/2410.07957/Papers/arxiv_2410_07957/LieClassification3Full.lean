module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hani Abdelwahab, José María Sánchez,
   "Classification of $4$-dimensional complex Poisson algebras", arXiv:2410.07957v1,
   https://arxiv.org/abs/2410.07957v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07957.LieClassification3

import Mathlib.Algebra.Lie.Engel
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-!
# Classification of Three-Dimensional Complex Lie Algebras

Complete unconditional proof of the classification of three-dimensional complex Lie algebras up
to Lie algebra isomorphism (`exists_lieEquiv_of_finrank_eq_three`), splitting into derived-ideal
dimension cases $\dim_\mathbb{C}[L, L] \in \{0, 1, 2, 3\}$.

## Main declarations

* `Papers.«arxiv-2410.07957».exists_lieEquiv_of_finrank_eq_three`: every three-dimensional complex
  Lie algebra `L` is isomorphic (`≃ₗ⁅ℂ⁆`) to `m.toLie` for some `m : Lie3Model`.

## Source correspondence

* Supports `main` in `arXiv:2410.07957` (the three-dimensional Lie subalgebra cases
  $\mathcal{A}_{15}$ and $\mathcal{A}_{27}$ and inductive inputs to the four-dimensional
  classification).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_07957

/-! ### Linear-Algebraic Basis Extension Helpers in Dimension 3 -/

private lemma finrank_derivedOne_le_three {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hL : Module.finrank ℂ L = 3) :
    Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ 3 := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  calc Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
      ≤ Module.finrank ℂ L := Submodule.finrank_le _
    _ = 3 := hL

private lemma exists_fin3_basis_of_span_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 3) {v₁ : V} (hv₁ : v₁ ≠ 0) :
    ∃ v₂ v₃ : V, ∃ b : Module.Basis (Fin 3) ℂ V, b 0 = v₁ ∧ b 1 = v₂ ∧ b 2 = v₃ := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have h1 : Module.finrank ℂ (ℂ ∙ v₁) = 1 := finrank_span_singleton hv₁
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (ℂ ∙ v₁)
  have hQdim : Module.finrank ℂ Q = 2 := by
    have hadd : Module.finrank ℂ (ℂ ∙ v₁) + Module.finrank ℂ Q = Module.finrank ℂ V := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ v₁) Q
      rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQdim
  let v₂ : V := (bQ 0 : V)
  let v₃ : V := (bQ 1 : V)
  have hli : LinearIndependent ℂ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem1 : c 0 • v₁ ∈ ℂ ∙ v₁ := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
    have hmemQ : c 1 • v₂ + c 2 • v₃ ∈ Q := by
      have h1Q : (bQ 0 : V) ∈ Q := (bQ 0).property
      have h2Q : (bQ 1 : V) ∈ Q := (bQ 1).property
      exact Q.add_mem (Q.smul_mem _ h1Q) (Q.smul_mem _ h2Q)
    have hsum : c 0 • v₁ + (c 1 • v₂ + c 2 • v₃) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc0_mem : c 0 • v₁ ∈ Q := by
      have heq : c 0 • v₁ = -(c 1 • v₂ + c 2 • v₃) := eq_neg_of_add_eq_zero_left hsum
      rw [heq]; exact Q.neg_mem hmemQ
    have hc0_zero : c 0 • v₁ = 0 := by
      have hdisj : (ℂ ∙ v₁) ⊓ Q = ⊥ := hQ.disjoint.eq_bot
      rw [← Submodule.mem_bot (R := ℂ), ← hdisj]
      exact ⟨hmem1, hc0_mem⟩
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc0_zero).resolve_right hv₁
    have hQeq : (c 1 • bQ 0 + c 2 • bQ 1 : Q) = 0 := by
      apply Subtype.ext
      change c 1 • v₂ + c 2 • v₃ = 0
      simpa [hc0] using hsum
    have hliQ := (Fintype.linearIndependent_iff.mp bQ.linearIndependent)
      ![c 1, c 2] (by simpa [Fin.sum_univ_two] using hQeq)
    intro i; fin_cases i
    · exact hc0
    · exact hliQ 0
    · exact hliQ 1
  let b := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hV])).ge
  exact ⟨v₂, v₃, b, by simp [b], by simp [b], by simp [b]⟩

private lemma exists_fin3_basis_of_span_two {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 3) {W : Submodule ℂ V} (hW : Module.finrank ℂ W = 2) :
    ∃ v₁ v₂ v₃ : V, v₁ ∈ W ∧ v₂ ∈ W ∧
      (∀ u : V, u ∈ W ↔ ∃ a b : ℂ, u = a • v₁ + b • v₂) ∧
      ∃ b : Module.Basis (Fin 3) ℂ V, b 0 = v₁ ∧ b 1 = v₂ ∧ b 2 = v₃ := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  let bW := Module.finBasisOfFinrankEq ℂ W hW
  let v₁ : V := (bW 0 : V)
  let v₂ : V := (bW 1 : V)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  have hQdim : Module.finrank ℂ Q = 1 := by
    have hadd : Module.finrank ℂ W + Module.finrank ℂ Q = Module.finrank ℂ V := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W Q
      rw [hQ.sup_eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    omega
  let bQ := Module.finBasisOfFinrankEq ℂ Q hQdim
  let v₃ : V := (bQ 0 : V)
  have hspanW : ∀ u : V, u ∈ W ↔ ∃ a b : ℂ, u = a • v₁ + b • v₂ := by
    intro u
    constructor
    · intro hu
      let uW : W := ⟨u, hu⟩
      have hrep := congr_arg Subtype.val (bW.sum_repr uW).symm
      rw [Fin.sum_univ_two] at hrep
      exact ⟨bW.repr uW 0, bW.repr uW 1, hrep⟩
    · rintro ⟨a, b, rfl⟩
      exact W.add_mem (W.smul_mem a (bW 0).property) (W.smul_mem b (bW 1).property)
  have hli : LinearIndependent ℂ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 • v₁ + c 1 • v₂) + c 2 • v₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hmemW : c 0 • v₁ + c 1 • v₂ ∈ W := (hspanW _).mpr ⟨c 0, c 1, rfl⟩
    have hmemQ : c 2 • v₃ ∈ Q := Q.smul_mem _ (bQ 0).property
    have hc2_mem : c 2 • v₃ ∈ W := by
      have heq : c 2 • v₃ = -(c 0 • v₁ + c 1 • v₂) := eq_neg_of_add_eq_zero_right hsum
      rw [heq]; exact W.neg_mem hmemW
    have hc2_zero : c 2 • v₃ = 0 := by
      rw [← Submodule.mem_bot (R := ℂ), ← hQ.disjoint.eq_bot]
      exact ⟨hc2_mem, hmemQ⟩
    have hv3_ne : v₃ ≠ 0 := by
      intro h0
      have h0Q : bQ 0 = 0 := Subtype.ext h0
      exact bQ.ne_zero 0 h0Q
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hc2_zero).resolve_right hv3_ne
    have hWeq : (c 0 • bW 0 + c 1 • bW 1 : W) = 0 := by
      apply Subtype.ext
      change c 0 • v₁ + c 1 • v₂ = 0
      simpa [hc2] using hsum
    have hliW := (Fintype.linearIndependent_iff.mp bW.linearIndependent)
      ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hWeq)
    intro i; fin_cases i
    · exact hliW 0
    · exact hliW 1
    · exact hc2
  let b := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hV])).ge
  exact ⟨v₁, v₂, v₃, (bW 0).property, (bW 1).property, hspanW, b,
    by simp [b], by simp [b], by simp [b]⟩

private lemma exists_fin3_basis_of_pair_span {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 3) {W : Submodule ℂ V}
    {v₁ v₂ : V} (hv₁ : v₁ ∈ W) (hv₂ : v₂ ∈ W) (hli12 : LinearIndependent ℂ ![v₁, v₂])
    {v₃ : V} (hv₃ : v₃ ∉ W) :
    ∃ b : Module.Basis (Fin 3) ℂ V, b 0 = v₁ ∧ b 1 = v₂ ∧ b 2 = v₃ := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hli : LinearIndependent ℂ ![v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 • v₁ + c 1 • v₂) + c 2 • v₃ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hne
      have hv3_eq : v₃ = (-(c 2)⁻¹ * c 0) • v₁ + (-(c 2)⁻¹ * c 1) • v₂ := by
        have h1 : c 2 • v₃ = -(c 0 • v₁ + c 1 • v₂) := eq_neg_of_add_eq_zero_right hsum
        calc v₃ = (c 2)⁻¹ • (c 2 • v₃) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (c 2)⁻¹ • (-(c 0 • v₁ + c 1 • v₂)) := by rw [h1]
          _ = (-(c 2)⁻¹ * c 0) • v₁ + (-(c 2)⁻¹ * c 1) • v₂ := by module
      have : v₃ ∈ W := by
        rw [hv3_eq]; exact W.add_mem (W.smul_mem _ hv₁) (W.smul_mem _ hv₂)
      exact hv₃ this
    have h12 : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [hc2] using hsum
    have hliW := (Fintype.linearIndependent_iff.mp hli12)
      ![c 0, c 1] (by simpa [Fin.sum_univ_two] using h12)
    intro i; fin_cases i
    · exact hliW 0
    · exact hliW 1
    · exact hc2
  let b := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hV])).ge
  exact ⟨b, by simp [b], by simp [b], by simp [b]⟩

/-! ### Case 0: $\dim_\mathbb{C}[L, L] = 0$ (Abelian) -/

private lemma exists_lieEquiv_of_finrank_derivedOne_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hL : Module.finrank ℂ L = 3)
    (hd : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = 0) :
    Nonempty (Lie3Abelian ≃ₗ⁅ℂ⁆ L) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  have hbot : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = ⊥ :=
    Submodule.finrank_eq_zero.mp hd
  have hzero : ∀ x y : L, ⁅x, y⁆ = 0 := by
    intro x y
    have hmem : ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by
      rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨x, y, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  let b := Module.finBasisOfFinrankEq ℂ L hL
  refine ⟨lieEquivCoordLie3OfBasis (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩ <;>
  · rw [hzero]; simp

/-! ### Case 1: $\dim_\mathbb{C}[L, L] = 1$ ($\mathfrak{n}_3$ or $\mathfrak{r}_{3,0}$) -/

private lemma exists_lieEquiv_of_finrank_derivedOne_one {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hL : Module.finrank ℂ L = 3)
    (hd : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = 1) :
    ∃ m : Lie3Model, Nonempty (m.toLie ≃ₗ⁅ℂ⁆ L) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  let bD := Module.finBasisOfFinrankEq ℂ D hd
  let v₁ : L := (bD 0 : L)
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0; exact bD.ne_zero 0 (Subtype.ext h0)
  have hD_span : D = ℂ ∙ v₁ := by
    apply le_antisymm
    · intro u hu
      let uD : D := ⟨u, hu⟩
      refine Submodule.mem_span_singleton.mpr ⟨bD.repr uD 0, ?_⟩
      have hrep := congr_arg Subtype.val (bD.sum_repr uD)
      simpa [v₁, Fin.sum_univ_one] using hrep
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (bD 0).property
  obtain ⟨u₂, u₃, bu, hbu0, hbu1, hbu2⟩ := exists_fin3_basis_of_span_one hL hv₁_ne
  have bracket_eq_smul : ∀ x y : L, ∃ c : ℂ, ⁅x, y⁆ = c • v₁ := by
    intro x y
    have hm : ⁅x, y⁆ ∈ D := by
      change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
      rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨x, y, rfl⟩
    rw [hD_span, Submodule.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, hc.symm⟩
  obtain ⟨a₁₂, ha₁₂⟩ := bracket_eq_smul v₁ u₂
  obtain ⟨a₁₃, ha₁₃⟩ := bracket_eq_smul v₁ u₃
  obtain ⟨a₂₃, ha₂₃⟩ := bracket_eq_smul u₂ u₃
  by_cases hcentral : a₁₂ = 0 ∧ a₁₃ = 0
  · obtain ⟨rfl, rfl⟩ := hcentral
    have ha₂₃_ne : a₂₃ ≠ 0 := by
      intro ha0
      have hall0 : ∀ x y : L, ⁅x, y⁆ = 0 := by
        intro x y
        have hx := (bu.sum_repr x).symm
        have hy := (bu.sum_repr y).symm
        rw [hx, hy]
        simp only [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_lie, lie_add, smul_lie, lie_smul,
          lie_self, smul_zero, add_zero, zero_add]
        have ha₂₁ : ⁅u₂, v₁⁆ = 0 := by rw [← lie_skew, ha₁₂, zero_smul, neg_zero]
        have ha₃₁ : ⁅u₃, v₁⁆ = 0 := by rw [← lie_skew, ha₁₃, zero_smul, neg_zero]
        have ha₃₂ : ⁅u₃, u₂⁆ = 0 := by rw [← lie_skew, ha₂₃, ha0, zero_smul, neg_zero]
        simp [ha₁₂, ha₁₃, ha₂₃, ha₂₁, ha₃₁, ha₃₂, ha0]
      have hmem : v₁ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := (bD 0).property
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hmem
      have hbot : Submodule.span ℂ {z : L | ∃ x y : L, ⁅x, y⁆ = z} = ⊥ := by
        rw [eq_bot_iff, Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_bot, hall0]
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv₁_ne hmem
    let w₂ : L := a₂₃⁻¹ • u₂
    have hli_vw : LinearIndependent ℂ ![v₁, w₂] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := (Fintype.linearIndependent_iff.mp bu.linearIndependent) ![c 0, a₂₃⁻¹ * c 1, 0]
        (by simpa [Fin.sum_univ_three, hbu0, hbu1, hbu2, w₂, smul_smul, mul_comm] using hc)
      intro i; fin_cases i
      · exact h0 0
      · exact (mul_eq_zero.mp (h0 1)).resolve_left (inv_ne_zero ha₂₃_ne)
    have hu3_not_mem : u₃ ∉ Submodule.span ℂ {v₁, w₂} := by
      intro hu3
      rw [Submodule.mem_span_pair] at hu3
      obtain ⟨c₁, c₂, hc⟩ := hu3
      have hsum : c₁ • v₁ + (c₂ * a₂₃⁻¹) • u₂ + (-1 : ℂ) • u₃ = 0 := by
        calc c₁ • v₁ + (c₂ * a₂₃⁻¹) • u₂ + (-1 : ℂ) • u₃
            = (c₁ • v₁ + c₂ • w₂) - u₃ := by simp [w₂, smul_smul]; module
          _ = 0 := by rw [hc, sub_self]
      have h0 := (Fintype.linearIndependent_iff.mp bu.linearIndependent)
        ![c₁, c₂ * a₂₃⁻¹, -1] (by simpa [Fin.sum_univ_three, hbu0, hbu1, hbu2] using hsum) 2
      exact neg_ne_zero.mpr one_ne_zero h0
    obtain ⟨b, hb0, hb1, hb2⟩ := exists_fin3_basis_of_pair_span hL
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) hli_vw hu3_not_mem
    refine ⟨.heisenberg, ⟨lieEquivCoordLie3OfBasis
      (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩⟩
    · rw [hb0, hb1, lie_smul, ha₁₂, zero_smul, smul_zero]; simp
    · rw [hb0, hb2, ha₁₃, zero_smul]; simp
    · rw [hb1, hb2, smul_lie, ha₂₃, smul_smul, inv_mul_cancel₀ ha₂₃_ne, ← hb0]; simp
  · have hne : a₁₂ ≠ 0 ∨ a₁₃ ≠ 0 := by tauto
    have hexists : ∃ w₂ w₃ : L, LinearIndependent ℂ ![v₁, w₂, w₃] ∧
        ⁅v₁, w₂⁆ = 0 ∧ ⁅v₁, w₃⁆ = v₁ := by
      rcases hne with h12 | h13
      · refine ⟨u₃ - (a₁₃ * a₁₂⁻¹) • u₂, a₁₂⁻¹ • u₂, ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have hlin : c 0 • v₁ + (c 2 * a₁₂⁻¹ - c 1 * (a₁₃ * a₁₂⁻¹)) • u₂ + c 1 • u₃ = 0 := by
            calc c 0 • v₁ + (c 2 * a₁₂⁻¹ - c 1 * (a₁₃ * a₁₂⁻¹)) • u₂ + c 1 • u₃
                = c 0 • v₁ + c 1 • (u₃ - (a₁₃ * a₁₂⁻¹) • u₂) + c 2 • (a₁₂⁻¹ • u₂) := by module
              _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
          have h0 := (Fintype.linearIndependent_iff.mp bu.linearIndependent)
            ![c 0, c 2 * a₁₂⁻¹ - c 1 * (a₁₃ * a₁₂⁻¹), c 1]
            (by simpa [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_assoc] using hlin)
          intro i; fin_cases i
          · exact h0 0
          · exact h0 2
          · have h1 := h0 1
            have hc1 : c 1 = 0 := h0 2
            rw [hc1, zero_mul, sub_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero h12)
        · rw [lie_sub, lie_smul, ha₁₃, ha₁₂, smul_smul, mul_assoc, inv_mul_cancel₀ h12,
            mul_one, sub_self]
        · rw [lie_smul, ha₁₂, smul_smul, inv_mul_cancel₀ h12, one_smul]
      · refine ⟨u₂ - (a₁₂ * a₁₃⁻¹) • u₃, a₁₃⁻¹ • u₃, ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have hlin : c 0 • v₁ + c 1 • u₂ + (c 2 * a₁₃⁻¹ - c 1 * (a₁₂ * a₁₃⁻¹)) • u₃ = 0 := by
            calc c 0 • v₁ + c 1 • u₂ + (c 2 * a₁₃⁻¹ - c 1 * (a₁₂ * a₁₃⁻¹)) • u₃
                = c 0 • v₁ + c 1 • (u₂ - (a₁₂ * a₁₃⁻¹) • u₃) + c 2 • (a₁₃⁻¹ • u₃) := by module
              _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
          have h0 := (Fintype.linearIndependent_iff.mp bu.linearIndependent)
            ![c 0, c 1, c 2 * a₁₃⁻¹ - c 1 * (a₁₂ * a₁₃⁻¹)]
            (by simpa [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_assoc] using hlin)
          intro i; fin_cases i
          · exact h0 0
          · exact h0 1
          · have h2 := h0 2
            have hc1 : c 1 = 0 := h0 1
            rw [hc1, zero_mul, sub_zero] at h2
            exact (mul_eq_zero.mp h2).resolve_right (inv_ne_zero h13)
        · rw [lie_sub, lie_smul, ha₁₂, ha₁₃, smul_smul, mul_assoc, inv_mul_cancel₀ h13,
            mul_one, sub_self]
        · rw [lie_smul, ha₁₃, smul_smul, inv_mul_cancel₀ h13, one_smul]
    obtain ⟨w₂, w₃, hli_w, h12_w, h13_w⟩ := hexists
    obtain ⟨c₂₃, hc₂₃⟩ := bracket_eq_smul w₂ w₃
    let w₂' : L := w₂ - c₂₃ • v₁
    have hli_w' : LinearIndependent ℂ ![v₁, w₂', w₃] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hlin : (c 0 - c 1 * c₂₃) • v₁ + c 1 • w₂ + c 2 • w₃ = 0 := by
        calc (c 0 - c 1 * c₂₃) • v₁ + c 1 • w₂ + c 2 • w₃
            = c 0 • v₁ + c 1 • w₂' + c 2 • w₃ := by simp [w₂']; module
          _ = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
      have h0 := (Fintype.linearIndependent_iff.mp hli_w) ![c 0 - c 1 * c₂₃, c 1, c 2]
        (by simpa [Fin.sum_univ_three, add_assoc] using hlin)
      intro i; fin_cases i
      · have h0' := h0 0; have h1' := h0 1
        dsimp at h0' h1'
        rw [h1', zero_mul, sub_zero] at h0'; exact h0'
      · exact h0 1
      · exact h0 2
    let b := Module.Basis.mk hli_w' (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli_w', Fintype.card_fin, hL])).ge
    have hb0 : b 0 = v₁ := by simp [b]
    have hb1 : b 1 = w₂' := by simp [b]
    have hb2 : b 2 = w₃ := by simp [b]
    refine ⟨.solvableDiag 0, ⟨lieEquivCoordLie3OfBasis
      (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩⟩
    · rw [hb0, hb1]
      dsimp [w₂']
      rw [lie_sub, lie_smul, h12_w, lie_self, smul_zero, sub_zero]; simp
    · rw [hb0, hb2, h13_w, ← hb0]; simp
    · rw [hb1, hb2]
      dsimp [w₂']
      rw [sub_lie, smul_lie, hc₂₃, h13_w, sub_self]; simp

/-! ### Case 2: $\dim_\mathbb{C}[L, L] = 2$ ($\mathfrak{r}_3$ or $\mathfrak{r}_{3,\alpha}$) -/

private lemma exists_lieEquiv_of_finrank_derivedOne_two {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hL : Module.finrank ℂ L = 3)
    (hd : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = 2) :
    ∃ m : Lie3Model, Nonempty (m.toLie ≃ₗ⁅ℂ⁆ L) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  let D : Submodule ℂ L := (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  obtain ⟨v₁, v₂, v₃, hv₁, hv₂, hspanD, bu, hbu0, hbu1, hbu2⟩ :=
    exists_fin3_basis_of_span_two hL hd
  have hv₃_not_mem : v₃ ∉ D := by
    intro h3
    obtain ⟨a, b, hab⟩ := (hspanD v₃).mp h3
    have hlin : a • v₁ + b • v₂ + (-1 : ℂ) • v₃ = 0 := by
      calc a • v₁ + b • v₂ + (-1 : ℂ) • v₃ = (a • v₁ + b • v₂) - v₃ := by module
        _ = 0 := by rw [← hab, sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp bu.linearIndependent) ![a, b, -1]
      (by simpa [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_assoc] using hlin) 2
    exact neg_ne_zero.mpr one_ne_zero h0
  have bracket_in_D : ∀ x y : L, ⁅x, y⁆ ∈ D := by
    intro x y
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, y, rfl⟩
  have hD_abelian : ⁅v₁, v₂⁆ = 0 := by
    obtain ⟨c₁, c₂, hc⟩ := (hspanD ⁅v₁, v₂⁆).mp (bracket_in_D v₁ v₂)
    obtain ⟨p₁, p₂, hp⟩ := (hspanD ⁅v₁, v₃⁆).mp (bracket_in_D v₁ v₃)
    obtain ⟨q₁, q₂, hq⟩ := (hspanD ⁅v₂, v₃⁆).mp (bracket_in_D v₂ v₃)
    have hspan_three : D = Submodule.span ℂ {⁅v₁, v₂⁆, ⁅v₁, v₃⁆, ⁅v₂, v₃⁆} := by
      apply le_antisymm
      · change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ _
        rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩
        have hx := (bu.sum_repr x).symm
        have hy := (bu.sum_repr y).symm
        rw [hx, hy]
        simp only [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_lie, lie_add, smul_lie, lie_smul,
          lie_self, smul_zero, add_zero, zero_add]
        have h21 : ⁅v₂, v₁⁆ = -⁅v₁, v₂⁆ := (lie_skew v₂ v₁).symm
        have h31 : ⁅v₃, v₁⁆ = -⁅v₁, v₃⁆ := (lie_skew v₃ v₁).symm
        have h32 : ⁅v₃, v₂⁆ = -⁅v₂, v₃⁆ := (lie_skew v₃ v₂).symm
        rw [h21, h31, h32]
        have hm12 : ⁅v₁, v₂⁆ ∈ Submodule.span ℂ {⁅v₁, v₂⁆, ⁅v₁, v₃⁆, ⁅v₂, v₃⁆} :=
          Submodule.subset_span (by simp)
        have hm13 : ⁅v₁, v₃⁆ ∈ Submodule.span ℂ {⁅v₁, v₂⁆, ⁅v₁, v₃⁆, ⁅v₂, v₃⁆} :=
          Submodule.subset_span (by simp)
        have hm23 : ⁅v₂, v₃⁆ ∈ Submodule.span ℂ {⁅v₁, v₂⁆, ⁅v₁, v₃⁆, ⁅v₂, v₃⁆} :=
          Submodule.subset_span (by simp)
        change _ ∈ Submodule.span ℂ {⁅v₁, v₂⁆, ⁅v₁, v₃⁆, ⁅v₂, v₃⁆}
        repeat' (first
          | refine Submodule.add_mem _ ?_ ?_
          | refine Submodule.smul_mem _ _ ?_
          | refine Submodule.neg_mem _ ?_
          | exact hm12
          | exact hm13
          | exact hm23)
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl | rfl)
        · exact bracket_in_D v₁ v₂
        · exact bracket_in_D v₁ v₃
        · exact bracket_in_D v₂ v₃
    by_contra hne
    have hhc : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra h0
      rw [not_or, not_ne_iff, not_ne_iff] at h0
      apply hne; rw [hc, h0.1, h0.2, zero_smul, zero_smul, add_zero]
    have hjac := LieRing.leibniz_lie v₁ v₂ v₃
    have hlhs : ⁅⁅v₁, v₂⁆, v₃⁆ = (c₁ * p₁ + c₂ * q₁) • v₁ + (c₁ * p₂ + c₂ * q₂) • v₂ := by
      rw [hc, add_lie, smul_lie, smul_lie, hp, hq]
      module
    have hrhs : ⁅v₁, ⁅v₂, v₃⁆⁆ - ⁅v₂, ⁅v₁, v₃⁆⁆ =
        ((p₁ + q₂) * c₁) • v₁ + ((p₁ + q₂) * c₂) • v₂ := by
      have hv21 : ⁅v₂, v₁⁆ = -⁅v₁, v₂⁆ := (lie_skew v₂ v₁).symm
      rw [hq, hp, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self,
        smul_zero, zero_add, hv21, smul_neg, smul_zero, add_zero, sub_neg_eq_add, hc]
      module
    have heq : ((c₁ * p₁ + c₂ * q₁) - (p₁ + q₂) * c₁) • v₁ +
        ((c₁ * p₂ + c₂ * q₂) - (p₁ + q₂) * c₂) • v₂ + (0 : ℂ) • v₃ = 0 := by
      have h0 : ⁅⁅v₁, v₂⁆, v₃⁆ = ⁅v₁, ⁅v₂, v₃⁆⁆ - ⁅v₂, ⁅v₁, v₃⁆⁆ :=
        eq_sub_of_add_eq hjac.symm
      rw [hlhs, hrhs] at h0
      have hsub := sub_eq_zero.mpr h0
      convert hsub using 1
      module
    have hcoeff := Fintype.linearIndependent_iff.mp bu.linearIndependent
      ![(c₁ * p₁ + c₂ * q₁) - (p₁ + q₂) * c₁, (c₁ * p₂ + c₂ * q₂) - (p₁ + q₂) * c₂, 0]
      (by simpa [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_assoc] using heq)
    have hrel1 : c₂ * q₁ = c₁ * q₂ := by
      have h0 := hcoeff 0; dsimp at h0; linear_combination h0
    have hrel2 : c₁ * p₂ = c₂ * p₁ := by
      have h1 := hcoeff 1; dsimp at h1; linear_combination h1
    have hdim1 : D ≤ ℂ ∙ ⁅v₁, v₂⁆ := by
      rw [hspan_three, Submodule.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact Submodule.mem_span_singleton_self _
      · rw [SetLike.mem_coe, Submodule.mem_span_singleton]
        rcases hhc with hc1 | hc2
        · refine ⟨p₁ * c₁⁻¹, ?_⟩
          rw [hc, smul_add, smul_smul, smul_smul, hp]
          congr 1
          · rw [mul_assoc, inv_mul_cancel₀ hc1, mul_one]
          · congr 1
            calc p₁ * c₁⁻¹ * c₂ = (c₂ * p₁) * c₁⁻¹ := by ring
              _ = (c₁ * p₂) * c₁⁻¹ := by rw [hrel2]
              _ = p₂ := by rw [mul_comm c₁ p₂, mul_assoc, mul_inv_cancel₀ hc1, mul_one]
        · refine ⟨p₂ * c₂⁻¹, ?_⟩
          rw [hc, smul_add, smul_smul, smul_smul, hp]
          congr 1
          · congr 1
            calc p₂ * c₂⁻¹ * c₁ = (c₁ * p₂) * c₂⁻¹ := by ring
              _ = (c₂ * p₁) * c₂⁻¹ := by rw [hrel2]
              _ = p₁ := by rw [mul_comm c₂ p₁, mul_assoc, mul_inv_cancel₀ hc2, mul_one]
          · rw [mul_assoc, inv_mul_cancel₀ hc2, mul_one]
      · rw [SetLike.mem_coe, Submodule.mem_span_singleton]
        rcases hhc with hc1 | hc2
        · refine ⟨q₁ * c₁⁻¹, ?_⟩
          rw [hc, smul_add, smul_smul, smul_smul, hq]
          congr 1
          · rw [mul_assoc, inv_mul_cancel₀ hc1, mul_one]
          · congr 1
            calc q₁ * c₁⁻¹ * c₂ = (c₂ * q₁) * c₁⁻¹ := by ring
              _ = (c₁ * q₂) * c₁⁻¹ := by rw [hrel1]
              _ = q₂ := by rw [mul_comm c₁ q₂, mul_assoc, mul_inv_cancel₀ hc1, mul_one]
        · refine ⟨q₂ * c₂⁻¹, ?_⟩
          rw [hc, smul_add, smul_smul, smul_smul, hq]
          congr 1
          · congr 1
            calc q₂ * c₂⁻¹ * c₁ = (c₁ * q₂) * c₂⁻¹ := by ring
              _ = (c₂ * q₁) * c₂⁻¹ := by rw [hrel1]
              _ = q₁ := by rw [mul_comm c₂ q₁, mul_assoc, mul_inv_cancel₀ hc2, mul_one]
          · rw [mul_assoc, inv_mul_cancel₀ hc2, mul_one]
    have hle := Submodule.finrank_mono hdim1
    have h1 : Module.finrank ℂ (ℂ ∙ ⁅v₁, v₂⁆) = 1 := finrank_span_singleton hne
    have hd' : Module.finrank ℂ D = 2 := hd
    omega
  let T : Module.End ℂ D := (LieAlgebra.ad ℂ L v₃).restrict fun u hu ↦ by
    change ⁅v₃, u⁆ ∈ D; exact bracket_in_D v₃ u
  have hT_surj : Function.Surjective T := by
    have hrange : LinearMap.range T = ⊤ := by
      rw [eq_top_iff]
      intro u _
      have huD : (u : L) ∈ D := u.property
      have hspan2 : D = Submodule.span ℂ {⁅v₃, v₁⁆, ⁅v₃, v₂⁆} := by
        apply le_antisymm
        · change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ _
          rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
          rintro _ ⟨x, y, rfl⟩
          have hx := (bu.sum_repr x).symm
          have hy := (bu.sum_repr y).symm
          rw [hx, hy]
          simp only [Fin.sum_univ_three, hbu0, hbu1, hbu2, add_lie, lie_add, smul_lie, lie_smul,
            lie_self, smul_zero, add_zero, hD_abelian, ← lie_skew v₂ v₁, neg_zero]
          have h13 : ⁅v₁, v₃⁆ = -⁅v₃, v₁⁆ := (lie_skew v₁ v₃).symm
          have h23 : ⁅v₂, v₃⁆ = -⁅v₃, v₂⁆ := (lie_skew v₂ v₃).symm
          rw [h13, h23]
          have hm31 : ⁅v₃, v₁⁆ ∈ Submodule.span ℂ {⁅v₃, v₁⁆, ⁅v₃, v₂⁆} :=
            Submodule.subset_span (by simp)
          have hm32 : ⁅v₃, v₂⁆ ∈ Submodule.span ℂ {⁅v₃, v₁⁆, ⁅v₃, v₂⁆} :=
            Submodule.subset_span (by simp)
          change _ ∈ Submodule.span ℂ {⁅v₃, v₁⁆, ⁅v₃, v₂⁆}
          simp only [zero_add]
          repeat' (first
            | refine Submodule.add_mem _ ?_ ?_
            | refine Submodule.smul_mem _ _ ?_
            | refine Submodule.neg_mem _ ?_
            | exact hm31
            | exact hm32)
        · rw [Submodule.span_le]
          rintro _ (rfl | rfl) <;> exact bracket_in_D _ _
      have huD' : (u : L) ∈ Submodule.span ℂ {⁅v₃, v₁⁆, ⁅v₃, v₂⁆} := by
        rw [← hspan2]; exact huD
      rw [Submodule.mem_span_pair] at huD'
      obtain ⟨a, b, hab⟩ := huD'
      refine ⟨a • ⟨v₁, hv₁⟩ + b • ⟨v₂, hv₂⟩, ?_⟩
      apply Subtype.ext
      change ⁅v₃, a • v₁ + b • v₂⁆ = (u : L)
      rw [lie_add, lie_smul, lie_smul, hab]
    exact LinearMap.range_eq_top.mp hrange
  have : Nontrivial D := Module.finrank_pos_iff.mp (by rw [hd]; decide)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  have hμ_ne : μ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
    have hw0 : T w = 0 := by
      have h1 : T w = (0 : ℂ) • w := Module.End.mem_eigenspace_iff.mp hw_mem
      simpa using h1
    have hinj := LinearMap.injective_iff_surjective.mpr hT_surj
    exact hw_ne (hinj (by rw [hw0, map_zero]))
  obtain ⟨w₁, hw₁_eig, hw₁_ne⟩ := hμ.exists_hasEigenvector
  have hw₁_eq : ⁅v₃, (w₁ : L)⁆ = μ • (w₁ : L) := by
    have h1 : T w₁ = μ • w₁ := Module.End.mem_eigenspace_iff.mp hw₁_eig
    have h2 := congr_arg Subtype.val h1
    simpa [T] using h2
  let v₃' : L := (-μ⁻¹) • v₃
  have hT'_w1 : ⁅(w₁ : L), v₃'⁆ = (w₁ : L) := by
    calc ⁅(w₁ : L), (-μ⁻¹) • v₃⁆ = (-μ⁻¹) • ⁅(w₁ : L), v₃⁆ := lie_smul _ _ _
      _ = (-μ⁻¹) • (-⁅v₃, (w₁ : L)⁆) := by rw [← lie_skew]
      _ = (-μ⁻¹) • (-(μ • (w₁ : L))) := by rw [hw₁_eq]
      _ = (μ⁻¹ * μ) • (w₁ : L) := by rw [smul_neg, neg_smul, neg_neg, smul_smul]
      _ = (w₁ : L) := by rw [inv_mul_cancel₀ hμ_ne, one_smul]
  have hv₃'_not_mem : v₃' ∉ D := by
    intro hmem
    have : v₃ ∈ D := by
      have : v₃ = (-μ) • v₃' := by
        simp [v₃', smul_smul, mul_inv_cancel₀ hμ_ne]
      rw [this]; exact D.smul_mem (-μ) hmem
    exact hv₃_not_mem this
  obtain ⟨Q₁, hQ₁⟩ := Submodule.exists_isCompl (ℂ ∙ w₁)
  have hQ₁_dim : Module.finrank ℂ Q₁ = 1 := by
    have h1 : Module.finrank ℂ (ℂ ∙ w₁) = 1 := finrank_span_singleton hw₁_ne
    have hadd : Module.finrank ℂ D = Module.finrank ℂ (ℂ ∙ w₁) + Module.finrank ℂ Q₁ := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ w₁) Q₁
      rw [hQ₁.sup_eq_top, hQ₁.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h
    have hd' : Module.finrank ℂ D = 2 := hd
    omega
  let bQ₁ := Module.finBasisOfFinrankEq ℂ Q₁ hQ₁_dim
  let w₂ : D := (bQ₁ 0 : D)
  have hli_w12 : LinearIndependent ℂ ![(w₁ : L), (w₂ : L)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hD_eq : c 0 • w₁ + c 1 • w₂ = 0 := Subtype.ext (by simpa [Fin.sum_univ_two] using hc)
    have hmem1 : c 0 • w₁ ∈ ℂ ∙ w₁ := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w₁)
    have hmemQ : c 1 • w₂ ∈ Q₁ := Q₁.smul_mem _ (bQ₁ 0).property
    have hc1_mem : c 1 • w₂ ∈ ℂ ∙ w₁ := by
      have heq : c 1 • w₂ = -(c 0 • w₁) := eq_neg_of_add_eq_zero_right hD_eq
      rw [heq]; exact Submodule.neg_mem _ hmem1
    have hc1_zero : c 1 • w₂ = 0 := by
      rw [← Submodule.mem_bot (R := ℂ), ← hQ₁.disjoint.eq_bot]
      exact ⟨hc1_mem, hmemQ⟩
    have hw2_ne : w₂ ≠ 0 := fun h0 ↦ bQ₁.ne_zero 0 (Subtype.ext h0)
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hc1_zero).resolve_right hw2_ne
    have hc0 : c 0 = 0 := by
      have : c 0 • w₁ = 0 := by simpa [hc1] using hD_eq
      exact (smul_eq_zero.mp this).resolve_right hw₁_ne
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hspan_w12 : ∀ u ∈ D, ∃ a b : ℂ, u = a • (w₁ : L) + b • (w₂ : L) := by
    intro u hu
    let uD : D := ⟨u, hu⟩
    have htop : (ℂ ∙ w₁) ⊔ Q₁ = ⊤ := hQ₁.sup_eq_top
    have hu_sup : uD ∈ (ℂ ∙ w₁) ⊔ Q₁ := by rw [htop]; trivial
    rw [Submodule.mem_sup] at hu_sup
    obtain ⟨x, hx, y, hy, hxy⟩ := hu_sup
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨a, ha⟩ := hx
    let yQ : Q₁ := ⟨y, hy⟩
    have hy_rep : y = bQ₁.repr yQ 0 • w₂ := by
      have hrep := congr_arg Subtype.val (bQ₁.sum_repr yQ)
      simpa [w₂, Fin.sum_univ_one] using hrep.symm
    refine ⟨a, bQ₁.repr yQ 0, ?_⟩
    have hxy' := congr_arg Subtype.val hxy
    rw [← ha, hy_rep] at hxy'
    exact hxy'.symm
  have hD_abelian' : ∀ x ∈ D, ∀ y ∈ D, ⁅x, y⁆ = 0 := by
    intro x hx y hy
    obtain ⟨x₁, x₂, rfl⟩ := (hspanD x).mp hx
    obtain ⟨y₁, y₂, rfl⟩ := (hspanD y).mp hy
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero,
      hD_abelian, ← lie_skew v₂ v₁, neg_zero]
  obtain ⟨a, α, hbracket_w2⟩ := hspan_w12 ⁅(w₂ : L), v₃'⁆ (bracket_in_D _ _)
  have hα_ne : α ≠ 0 := by
    intro h0; subst h0
    have hle1 : D ≤ ℂ ∙ (w₁ : L) := by
      change (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ _
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨b₀, hb₀0, hb₀1, hb₀2⟩ :=
        exists_fin3_basis_of_pair_span hL w₁.property w₂.property hli_w12 hv₃'_not_mem
      have hx := (b₀.sum_repr x).symm
      have hy := (b₀.sum_repr y).symm
      rw [hx, hy]
      simp only [Fin.sum_univ_three, hb₀0, hb₀1, hb₀2, add_lie, lie_add, smul_lie, lie_smul,
        lie_self, smul_zero, add_zero, zero_add]
      have hw12 : ⁅(w₁ : L), (w₂ : L)⁆ = 0 := hD_abelian' _ w₁.property _ w₂.property
      have hw21 : ⁅(w₂ : L), (w₁ : L)⁆ = 0 := by rw [← lie_skew, hw12, neg_zero]
      have hw31 : ⁅v₃', (w₁ : L)⁆ = -(w₁ : L) := by rw [← lie_skew, hT'_w1]
      have hw32 : ⁅v₃', (w₂ : L)⁆ = -(a • (w₁ : L)) := by
        rw [← lie_skew, hbracket_w2, zero_smul, add_zero]
      rw [hw12, hw21, hT'_w1, hw31, hbracket_w2, hw32, zero_smul, add_zero]
      simp only [smul_zero, zero_add]
      change _ ∈ Submodule.span ℂ {(w₁ : L)}
      repeat' (first
        | refine Submodule.add_mem _ ?_ ?_
        | refine Submodule.smul_mem _ _ ?_
        | refine Submodule.neg_mem _ ?_
        | exact Submodule.mem_span_singleton_self _)
    have hle := Submodule.finrank_mono hle1
    have h1 : Module.finrank ℂ (ℂ ∙ (w₁ : L)) = 1 :=
      finrank_span_singleton (fun h0 ↦ hw₁_ne (Subtype.ext h0))
    have hd' : Module.finrank ℂ D = 2 := hd
    omega
  by_cases hα1 : α = 1
  · subst hα1
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨b, hb0, hb1, hb2⟩ :=
        exists_fin3_basis_of_pair_span hL w₁.property w₂.property hli_w12 hv₃'_not_mem
      refine ⟨.solvableDiag 1, ⟨lieEquivCoordLie3OfBasis
        (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩⟩
      · rw [hb0, hb1, hD_abelian' _ w₁.property _ w₂.property]; simp
      · rw [hb0, hb2, hT'_w1, ← hb0]; simp
      · rw [hb1, hb2, hbracket_w2, ← hb1]; simp
    · let w₂' : L := a⁻¹ • (w₂ : L)
      have hli' : LinearIndependent ℂ ![(w₁ : L), w₂'] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := (Fintype.linearIndependent_iff.mp hli_w12) ![c 0, c 1 * a⁻¹] (by
          simpa [Fin.sum_univ_two, w₂', smul_smul] using hc)
        intro i; fin_cases i
        · exact h0 0
        · exact (mul_eq_zero.mp (h0 1)).resolve_right (inv_ne_zero ha0)
      obtain ⟨b, hb0, hb1, hb2⟩ :=
        exists_fin3_basis_of_pair_span hL w₁.property (D.smul_mem a⁻¹ w₂.property)
          hli' hv₃'_not_mem
      refine ⟨.solvableJordan, ⟨lieEquivCoordLie3OfBasis
        (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩⟩
      · rw [hb0, hb1, hD_abelian' _ w₁.property _ (D.smul_mem a⁻¹ w₂.property)]; simp
      · rw [hb0, hb2, hT'_w1, ← hb0]; simp
      · rw [hb1, hb2]
        dsimp [w₂']
        rw [smul_lie, hbracket_w2, one_smul, smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul,
          ← hb0, ← hb1]
        simp
  · let w₂' : L := (w₂ : L) + (a / (α - 1)) • (w₁ : L)
    have hw₂'_mem : w₂' ∈ D := D.add_mem w₂.property (D.smul_mem _ w₁.property)
    have hli' : LinearIndependent ℂ ![(w₁ : L), w₂'] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hlin : (c 0 + c 1 * (a / (α - 1))) • (w₁ : L) + c 1 • (w₂ : L) = 0 := by
        calc (c 0 + c 1 * (a / (α - 1))) • (w₁ : L) + c 1 • (w₂ : L)
            = c 0 • (w₁ : L) + c 1 • w₂' := by simp [w₂']; module
          _ = 0 := by simpa [Fin.sum_univ_two] using hc
      have h0 := (Fintype.linearIndependent_iff.mp hli_w12) ![c 0 + c 1 * (a / (α - 1)), c 1]
        (by simpa [Fin.sum_univ_two] using hlin)
      intro i; fin_cases i
      · have h0' := h0 0; have h1' := h0 1
        dsimp at h0' h1'
        rw [h1', zero_mul, add_zero] at h0'; exact h0'
      · exact h0 1
    obtain ⟨b, hb0, hb1, hb2⟩ :=
      exists_fin3_basis_of_pair_span hL w₁.property hw₂'_mem hli' hv₃'_not_mem
    refine ⟨.solvableDiag α, ⟨lieEquivCoordLie3OfBasis
      (fun x y z ↦ LieRing.leibniz_lie x y z) b ?_ ?_ ?_⟩⟩
    · rw [hb0, hb1, hD_abelian' _ w₁.property _ hw₂'_mem]; simp
    · rw [hb0, hb2, hT'_w1, ← hb0]; simp
    · rw [hb1, hb2]
      have hbr : ⁅w₂', v₃'⁆ = α • w₂' := by
        calc ⁅(w₂ : L) + (a / (α - 1)) • (w₁ : L), v₃'⁆
            = ⁅(w₂ : L), v₃'⁆ + (a / (α - 1)) • ⁅(w₁ : L), v₃'⁆ := by rw [add_lie, smul_lie]
          _ = (a • (w₁ : L) + α • (w₂ : L)) + (a / (α - 1)) • (w₁ : L) := by
              rw [hbracket_w2, hT'_w1]
          _ = α • ((w₂ : L) + (a / (α - 1)) • (w₁ : L)) := by
              have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
              have hcoef : a + a / (α - 1) = α * (a / (α - 1)) := by
                field_simp [hsub]
                ring
              rw [smul_add, smul_smul, ← hcoef]
              module
      rw [hbr, ← hb1]; simp

/-! ### Case 3: $\dim_\mathbb{C}[L, L] = 3$ ($\mathfrak{sl}_2(\mathbb{C})$) -/

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma exists_lieEquiv_of_finrank_derivedOne_three {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hL : Module.finrank ℂ L = 3)
    (hd : Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = 3) :
    Nonempty (Lie3Sl2 ≃ₗ⁅ℂ⁆ L) := by
  have : FiniteDimensional ℂ L := Module.finite_of_finrank_pos (by omega)
  have htop : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hd, hL])
  have htrace : ∀ x : L, LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) = 0 := by
    intro x
    have hx : x ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by rw [htop]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hx
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb ↦ ?_) (fun c a _ ha ↦ ?_) hx
    · rintro _ ⟨a, b, rfl⟩
      have had : LieAlgebra.ad ℂ L ⁅a, b⁆ = ⁅LieAlgebra.ad ℂ L a, LieAlgebra.ad ℂ L b⁆ :=
        (LieAlgebra.ad ℂ L).map_lie a b
      rw [had, LinearMap.trace_lie]
    · simp
    · rw [map_add, map_add, ha, hb, add_zero]
    · rw [map_smul, map_smul, ha, smul_zero]
  have hnot_nilp : ¬ LieRing.IsNilpotent L := by
    intro hnilp
    have : LieRing.IsNilpotent L := hnilp
    have : LieAlgebra.IsSolvable L := LieAlgebra.isSolvable_of_isNilpotent L
    have : Nontrivial L := Module.finrank_pos_iff.mp (by rw [hL]; decide)
    have hlt : LieAlgebra.derivedSeries ℂ L 1 < ⊤ :=
      LieAlgebra.derivedSeries_lt_top_of_solvable ℂ L
    exact hlt.ne (SetLike.ext fun x ↦ by
      have hx : x ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by rw [htop]; trivial
      simpa using hx)
  have hex_not_nilp : ∃ x₀ : L, ¬ IsNilpotent (LieAlgebra.ad ℂ L x₀) := by
    by_contra h
    push Not at h
    exact hnot_nilp ((LieAlgebra.isNilpotent_iff_forall (R := ℂ)).mpr h)
  obtain ⟨x₀, hx₀⟩ := hex_not_nilp
  let T : Module.End ℂ L := LieAlgebra.ad ℂ L x₀
  have hnonzero_eig : ∃ μ₀ : ℂ, μ₀ ≠ 0 ∧ T.HasEigenvalue μ₀ := by
    by_contra hnone
    push Not at hnone
    have hvanish : ∀ μ : ℂ, μ ≠ 0 → T.maxGenEigenspace μ = ⊥ := by
      intro μ hμ
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hL]
      by_contra hne
      have hgen : T.HasGenEigenvalue μ 3 := hne
      exact hnone μ hμ (Module.End.hasEigenvalue_of_hasGenEigenvalue hgen)
    have htop0 : T.maxGenEigenspace 0 = ⊤ := by
      have hsup := Module.End.iSup_maxGenEigenspace_eq_top T
      rw [← hsup]
      apply le_antisymm
      · exact le_iSup T.maxGenEigenspace 0
      · refine iSup_le fun μ ↦ ?_
        rcases eq_or_ne μ 0 with rfl | hne
        · exact le_rfl
        · rw [hvanish μ hne]; exact bot_le
    have hnilpT : IsNilpotent T := by
      let b := Module.finBasisOfFinrankEq ℂ L hL
      have hk : ∀ i : Fin 3, ∃ k : ℕ, (T ^ k) (b i) = 0 := by
        intro i
        have hi : b i ∈ T.maxGenEigenspace 0 := by rw [htop0]; trivial
        rw [Module.End.mem_maxGenEigenspace] at hi
        obtain ⟨k, hk⟩ := hi
        refine ⟨k, ?_⟩
        simpa using hk
      choose k hk using hk
      let N := k 0 + k 1 + k 2
      refine ⟨N, ?_⟩
      apply b.ext
      intro i
      rw [LinearMap.zero_apply]
      have hle : k i ≤ N := by fin_cases i <;> dsimp [N] <;> omega
      rw [← Nat.sub_add_cancel hle, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply,
        hk i, map_zero]
    exact hx₀ hnilpT
  obtain ⟨μ₀, hμ₀_ne, hμ₀⟩ := hnonzero_eig
  obtain ⟨y₀, hy₀_eig, hy₀_ne⟩ := hμ₀.exists_hasEigenvector
  have hy₀_eq : ⁅x₀, y₀⁆ = μ₀ • y₀ := by
    have h1 : T y₀ = μ₀ • y₀ := Module.End.mem_eigenspace_iff.mp hy₀_eig
    simpa [T] using h1
  let h : L := (2 * μ₀⁻¹) • x₀
  have hh_y₀ : ⁅h, y₀⁆ = (2 : ℂ) • y₀ := by
    calc ⁅(2 * μ₀⁻¹) • x₀, y₀⁆ = (2 * μ₀⁻¹) • ⁅x₀, y₀⁆ := smul_lie _ _ _
      _ = (2 * μ₀⁻¹) • (μ₀ • y₀) := by rw [hy₀_eq]
      _ = (2 * (μ₀⁻¹ * μ₀)) • y₀ := by rw [smul_smul, mul_assoc]
      _ = (2 : ℂ) • y₀ := by rw [inv_mul_cancel₀ hμ₀_ne, mul_one]
  let S : Module.End ℂ L := LieAlgebra.ad ℂ L h
  have hS_h : S h = 0 := lie_self h
  have hS_y₀ : S y₀ = (2 : ℂ) • y₀ := hh_y₀
  have hh_ne : h ≠ 0 := by
    intro h0; have := hh_y₀; rw [h0, zero_lie] at this
    have : (2 : ℂ) • y₀ = 0 := this.symm
    rcases smul_eq_zero.mp this with h2 | hy0
    · norm_num at h2
    · exact hy₀_ne hy0
  have hli_hy : LinearIndependent ℂ ![h, y₀] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hS_hc : c 0 • S h + c 1 • S y₀ = 0 := by
      have hc' : c 0 • h + c 1 • y₀ = 0 := by simpa [Fin.sum_univ_two] using hc
      calc c 0 • S h + c 1 • S y₀ = S (c 0 • h + c 1 • y₀) := by simp only [map_add, map_smul]
        _ = 0 := by rw [hc', map_zero]
    rw [hS_h, hS_y₀, smul_zero, zero_add, smul_smul] at hS_hc
    have hc1 : c 1 = 0 := by
      rcases smul_eq_zero.mp hS_hc with hc | hy0
      · linear_combination hc / 2
      · exact False.elim (hy₀_ne hy0)
    have hc0 : c 0 = 0 := by
      have : c 0 • h = 0 := by simpa [Fin.sum_univ_two, hc1] using hc
      exact (smul_eq_zero.mp this).resolve_right hh_ne
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hsp2 : Module.finrank ℂ (Submodule.span ℂ {h, y₀}) = 2 := by
    have hsp : Submodule.span ℂ {h, y₀} = Submodule.span ℂ (Set.range ![h, y₀]) := by
      congr 1; ext z; simp; tauto
    rw [hsp, finrank_span_eq_card hli_hy, Fintype.card_fin]
  have hw_not : ∃ w : L, w ∉ Submodule.span ℂ {h, y₀} := by
    by_contra hnone
    push Not at hnone
    have htop2 : Submodule.span ℂ {h, y₀} = ⊤ := eq_top_iff.mpr fun z _ ↦ hnone z
    have hfin := congr_arg (fun s : Submodule ℂ L ↦ Module.finrank ℂ s) htop2
    rw [hsp2, finrank_top, hL] at hfin
    omega
  obtain ⟨w, hw_not⟩ := hw_not
  obtain ⟨b, hb0, hb1, hb2⟩ := exists_fin3_basis_of_pair_span hL
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) hli_hy hw_not
  have hSw_rep := (b.sum_repr (S w)).symm
  let c₀ : ℂ := b.repr (S w) 0
  let c₁ : ℂ := b.repr (S w) 1
  let c₂ : ℂ := b.repr (S w) 2
  have hSw : S w = c₀ • h + c₁ • y₀ + c₂ • w := by
    have hrep := hSw_rep
    rw [Fin.sum_univ_three] at hrep
    calc S w = b.repr (S w) 0 • b 0 + b.repr (S w) 1 • b 1 + b.repr (S w) 2 • b 2 := by
          simpa only [add_assoc] using hrep
      _ = c₀ • h + c₁ • y₀ + c₂ • w := by rw [hb0, hb1, hb2]
  have hc₂ : c₂ = -2 := by
    have htr := htrace h
    change LinearMap.trace ℂ L S = 0 at htr
    rw [LinearMap.trace_eq_matrix_trace ℂ b] at htr
    have hdiag0 : LinearMap.toMatrix b b S 0 0 = 0 := by
      rw [LinearMap.toMatrix_apply, hb0]
      have h0 : b.repr (S h) = 0 := by rw [hS_h, map_zero]
      change b.repr (S h) 0 = 0
      rw [h0, Finsupp.zero_apply]
    have hdiag1 : LinearMap.toMatrix b b S 1 1 = 2 := by
      rw [LinearMap.toMatrix_apply, hb1]
      change b.repr (S y₀) 1 = 2
      rw [hS_y₀, map_smul, ← hb1, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hdiag2 : LinearMap.toMatrix b b S 2 2 = c₂ := by
      rw [LinearMap.toMatrix_apply, hb2]
    rw [Matrix.trace, Fin.sum_univ_three] at htr
    change LinearMap.toMatrix b b S 0 0 + LinearMap.toMatrix b b S 1 1 +
      LinearMap.toMatrix b b S 2 2 = 0 at htr
    rw [hdiag0, hdiag1, hdiag2] at htr
    linear_combination htr
  let z₀ : L := w - (c₀ / 2) • h - (c₁ / 4) • y₀
  have hS_z₀ : S z₀ = (-2 : ℂ) • z₀ := by
    calc S z₀ = S w - (c₀ / 2) • S h - (c₁ / 4) • S y₀ := by
          simp [z₀, map_sub, map_smul]
      _ = (c₀ • h + c₁ • y₀ + (-2 : ℂ) • w) - 0 - (c₁ / 4) • ((2 : ℂ) • y₀) := by
          rw [hSw, hc₂, hS_h, smul_zero, hS_y₀]
      _ = (-2 : ℂ) • (w - (c₀ / 2) • h - (c₁ / 4) • y₀) := by module
  have hz₀_not : z₀ ∉ Submodule.span ℂ {h, y₀} := by
    intro hz
    have hw_mem : w ∈ Submodule.span ℂ {h, y₀} := by
      have : w = z₀ + (c₀ / 2) • h + (c₁ / 4) • y₀ := by simp [z₀]; module
      rw [this]
      exact Submodule.add_mem _ (Submodule.add_mem _ hz
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    exact hw_not hw_mem
  obtain ⟨bz, hbz0, hbz1, hbz2⟩ := exists_fin3_basis_of_pair_span hL
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) hli_hy hz₀_not
  have hS_y0z0 : S ⁅y₀, z₀⁆ = 0 := by
    change ⁅h, ⁅y₀, z₀⁆⁆ = 0
    rw [LieRing.leibniz_lie]
    have h1 : ⁅h, y₀⁆ = (2 : ℂ) • y₀ := hS_y₀
    have h2 : ⁅h, z₀⁆ = (-2 : ℂ) • z₀ := hS_z₀
    rw [h1, h2, smul_lie, lie_smul]
    module
  have hy0z0_span : ∃ k : ℂ, ⁅y₀, z₀⁆ = k • h := by
    have hrep := (bz.sum_repr ⁅y₀, z₀⁆).symm
    rw [Fin.sum_univ_three] at hrep
    let a0 := bz.repr ⁅y₀, z₀⁆ 0
    let a1 := bz.repr ⁅y₀, z₀⁆ 1
    let a2 := bz.repr ⁅y₀, z₀⁆ 2
    have hsum : ⁅y₀, z₀⁆ = a0 • h + a1 • y₀ + a2 • z₀ := by
      have h1 : ⁅y₀, z₀⁆ = bz.repr ⁅y₀, z₀⁆ 0 • bz 0 +
          bz.repr ⁅y₀, z₀⁆ 1 • bz 1 + bz.repr ⁅y₀, z₀⁆ 2 • bz 2 := hrep
      rw [hbz0, hbz1, hbz2] at h1
      exact h1
    have hS0 : a0 • S h + a1 • S y₀ + a2 • S z₀ = 0 := by
      calc a0 • S h + a1 • S y₀ + a2 • S z₀ = S (a0 • h + a1 • y₀ + a2 • z₀) := by
            simp only [map_add, map_smul]
        _ = 0 := by rw [← hsum, hS_y0z0]
    rw [hS_h, hS_y₀, hS_z₀, smul_zero, zero_add, smul_smul, smul_smul] at hS0
    have hzero_lin : (0 : ℂ) • bz 0 + (a1 * 2) • bz 1 + (a2 * -2) • bz 2 = 0 := by
      rw [hbz0, hbz1, hbz2, zero_smul, zero_add]
      exact hS0
    have hcoeff := Fintype.linearIndependent_iff.mp bz.linearIndependent
      ![0, a1 * 2, a2 * -2] (by simpa [Fin.sum_univ_three, add_assoc] using hzero_lin)
    have ha1 : a1 = 0 := by have h1 := hcoeff 1; dsimp at h1; linear_combination h1 / 2
    have ha2 : a2 = 0 := by have h2 := hcoeff 2; dsimp at h2; linear_combination -h2 / 2
    refine ⟨a0, ?_⟩
    rw [hsum, ha1, ha2, zero_smul, zero_smul, add_zero, add_zero]
  obtain ⟨k, hk⟩ := hy0z0_span
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0; rw [zero_smul] at hk
    have hle2 : (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) ≤ Submodule.span ℂ {y₀, z₀} := by
      rw [LieAlgebra.coe_derivedSeries_one_eq, Submodule.span_le]
      rintro _ ⟨u, v, rfl⟩
      have hu := (bz.sum_repr u).symm
      have hv := (bz.sum_repr v).symm
      rw [hu, hv]
      simp only [Fin.sum_univ_three, hbz0, hbz1, hbz2, add_lie, lie_add, smul_lie, lie_smul,
        lie_self, smul_zero, add_zero, zero_add]
      have hy0h : ⁅y₀, h⁆ = -((2 : ℂ) • y₀) := by rw [← lie_skew]; exact congr_arg Neg.neg hS_y₀
      have hz0h : ⁅z₀, h⁆ = -((-2 : ℂ) • z₀) := by rw [← lie_skew]; exact congr_arg Neg.neg hS_z₀
      have hz0y0 : ⁅z₀, y₀⁆ = 0 := by rw [← lie_skew, hk, neg_zero]
      have hhy : ⁅h, y₀⁆ = (2 : ℂ) • y₀ := hS_y₀
      have hhz : ⁅h, z₀⁆ = (-2 : ℂ) • z₀ := hS_z₀
      change _ ∈ Submodule.span ℂ {y₀, z₀}
      rw [hhy, hhz, hy0h, hz0h, hk, hz0y0]
      have hy_mem : y₀ ∈ Submodule.span ℂ {y₀, z₀} := Submodule.subset_span (by simp)
      have hz_mem : z₀ ∈ Submodule.span ℂ {y₀, z₀} := Submodule.subset_span (by simp)
      let S2 := Submodule.span ℂ {y₀, z₀}
      change _ ∈ S2
      refine S2.add_mem (S2.add_mem (S2.smul_mem _ ?_) (S2.smul_mem _ ?_)) (S2.smul_mem _ ?_)
      · exact S2.add_mem (S2.smul_mem _ (S2.neg_mem (S2.smul_mem _ hy_mem)))
          (S2.smul_mem _ (S2.neg_mem (S2.smul_mem _ hz_mem)))
      · rw [smul_zero, add_zero]
        exact S2.smul_mem _ (S2.smul_mem _ hy_mem)
      · rw [smul_zero, add_zero]
        exact S2.smul_mem _ (S2.smul_mem _ hz_mem)
    have hle_fin := Submodule.finrank_mono hle2
    have hsp_le : Module.finrank ℂ (Submodule.span ℂ {y₀, z₀}) ≤ 2 := by
      have hsp : Submodule.span ℂ {y₀, z₀} = Submodule.span ℂ (Set.range ![y₀, z₀]) := by
        congr 1; ext z; simp; tauto
      rw [hsp]
      exact (finrank_range_le_card ![y₀, z₀]).trans (by simp)
    omega
  let e₁' : L := (2⁻¹ : ℂ) • h
  let e₂' : L := y₀
  let e₃' : L := (2 * k)⁻¹ • z₀
  have hli_sl2 : LinearIndependent ℂ ![e₁', e₂', e₃'] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp bz.linearIndependent)
      ![c 0 * 2⁻¹, c 1, c 2 * (2 * k)⁻¹] (by
        simpa [Fin.sum_univ_three, hbz0, hbz1, hbz2, e₁', e₂', e₃', smul_smul, mul_comm] using hc)
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (h0 0)).resolve_right (inv_ne_zero (by norm_num))
    · exact h0 1
    · exact (mul_eq_zero.mp (h0 2)).resolve_right (inv_ne_zero (mul_ne_zero (by norm_num) hk_ne))
  let b_sl2 := Module.Basis.mk hli_sl2 (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli_sl2, Fintype.card_fin, hL])).ge
  have hb0' : b_sl2 0 = e₁' := by simp [b_sl2]
  have hb1' : b_sl2 1 = e₂' := by simp [b_sl2]
  have hb2' : b_sl2 2 = e₃' := by simp [b_sl2]
  refine ⟨lieEquivCoordLie3OfBasis (fun x y z ↦ LieRing.leibniz_lie x y z) b_sl2 ?_ ?_ ?_⟩
  · have h12 : ⁅e₁', e₂'⁆ = e₂' := by
      have hhy : ⁅h, y₀⁆ = (2 : ℂ) • y₀ := hS_y₀
      change ⁅(2⁻¹ : ℂ) • h, y₀⁆ = y₀
      rw [smul_lie, hhy, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hb0', hb1', h12, ← hb1']; simp
  · have h13 : ⁅e₁', e₃'⁆ = (-1 : ℂ) • e₃' := by
      have hhz : ⁅h, z₀⁆ = (-2 : ℂ) • z₀ := hS_z₀
      change ⁅(2⁻¹ : ℂ) • h, (2 * k)⁻¹ • z₀⁆ = (-1 : ℂ) • ((2 * k)⁻¹ • z₀)
      rw [smul_lie, lie_smul, hhz, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    rw [hb0', hb2', h13]; simp
  · have h23 : ⁅e₂', e₃'⁆ = e₁' := by
      change ⁅y₀, (2 * k)⁻¹ • z₀⁆ = (2⁻¹ : ℂ) • h
      rw [lie_smul, hk, smul_smul]
      congr 1; field_simp [hk_ne]
    rw [hb1', hb2', h23, ← hb0']; simp

/-- Complete classification of three-dimensional complex Lie algebras: every three-dimensional
complex Lie algebra is isomorphic (`≃ₗ⁅ℂ⁆`) to `m.toLie` for some `m : Lie3Model`. -/
theorem exists_lieEquiv_of_finrank_eq_three {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (hL : Module.finrank ℂ L = 3) :
    ∃ m : Lie3Model, Nonempty (m.toLie ≃ₗ⁅ℂ⁆ L) := by
  have hd_le := finrank_derivedOne_le_three hL
  let d := Module.finrank ℂ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L)
  change d ≤ 3 at hd_le
  rcases Nat.lt_trichotomy d 2 with h01 | h2 | h3
  · rcases Nat.lt_trichotomy d 1 with h0 | h1 | h1'
    · exact ⟨.abelian, exists_lieEquiv_of_finrank_derivedOne_zero hL (by omega)⟩
    · exact exists_lieEquiv_of_finrank_derivedOne_one hL h1
    · omega
  · exact exists_lieEquiv_of_finrank_derivedOne_two hL h2
  · exact ⟨.sl2, exists_lieEquiv_of_finrank_derivedOne_three hL (by omega)⟩

end Papers.arxiv_2410_07957
