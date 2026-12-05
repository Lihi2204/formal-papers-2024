module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.ClassicalLagrangianAnnihilator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Derivative Order Upper Bound `R ≤ 4`

This module proves the Section 3 derivative-order upper bound `C.R ≤ 4` (`\label{R_1}`,
`main.tex:149`) for every minimally underactuated configuration flat classical Lagrangian control
system (`ConfigFlatClassicalLC p`) in `arXiv:2402.05023` by eliminating the generalized forces
along the adapted annihilator identity from `ClassicalLagrangianAnnihilator.lean` and applying
`C.minimal_R` and `C.rank_inputMatrix`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.ConfigFlatClassicalLC.R_le_four`

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{R_1}`, lines
149–153).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section OrderBounds

private lemma transform_jacFq_col_first_zero {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (S : AdaptedAnnihilatorSetup C T)
    {Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)}
    (hY : Y ∈ C.domFq) (hqUq : C.Fq Y ∈ S.Uq)
    (idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) (hα : idx.2.1 ≠ 0)
    (r : Fin (p - 1)) :
    (S.J (C.Fq Y) *ᵥ (fun i ↦ AdjointSensitivity.coordJacobian C.Fq Y i idx))
      (Fin.castLT r (by have := C.two_le_p; omega)) = 0 := by
  have hq_dom : C.Fq Y ∈ C.mech.domain := hqUq.1
  have hFq_diff : DifferentiableAt ℝ C.Fq Y :=
    (C.smooth_Fq.differentiableOn (by simp) Y hY).differentiableAt (C.isOpen_domFq.mem_nhds hY)
  have hT_diff : DifferentiableAt ℝ T.toFun (C.Fq Y) :=
    (T.smooth_toFun.differentiableOn (by simp) (C.Fq Y) hq_dom).differentiableAt
      (C.mech.isOpen_domain.mem_nhds hq_dom)
  have hcomp := AdjointSensitivity.coordJacobian_comp hFq_diff hT_diff
  have hev : (fun Z ↦ T.FqBar Z (Fin.castLT r (by have := C.two_le_p; omega))) =ᶠ[𝓝 Y]
      (fun Z ↦ Z ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩) := by
    filter_upwards [C.isOpen_domFq.mem_nhds hY] with Z hZ
    exact T.FqBar_first_components hZ r
  have hproj_eq : (fun Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) ↦
        Z ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩) := rfl
  have hne : idx ≠ ⟨r, ⟨0, le_rfl, C.zero_le_R_sub_two r⟩⟩ := fun h ↦
    hα (congrArg (fun z ↦ z.2.1) h)
  have hLHS : AdjointSensitivity.coordJacobian T.FqBar Y
      (Fin.castLT r (by have := C.two_le_p; omega)) idx = 0 := by
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hproj_eq,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply,
      Pi.single_eq_of_ne hne.symm]
  have hmul_eq : (S.J (C.Fq Y) *ᵥ (fun i ↦ AdjointSensitivity.coordJacobian C.Fq Y i idx))
      (Fin.castLT r (by have := C.two_le_p; omega)) =
      AdjointSensitivity.coordJacobian (T.toFun ∘ C.Fq) Y
        (Fin.castLT r (by have := C.two_le_p; omega)) idx := by
    change ((AdjointSensitivity.coordJacobian T.toFun (C.Fq Y)) *ᵥ
      (fun i ↦ AdjointSensitivity.coordJacobian C.Fq Y i idx)) _ = _
    rw [hcomp]; rfl
  rw [hmul_eq]; exact hLHS

private lemma transform_jacFq_col_eq_last {p : ℕ} {C : ConfigFlatClassicalLC p}
    (T : ConfigStateTransform C) (S : AdaptedAnnihilatorSetup C T)
    {Y : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)}
    (hY : Y ∈ C.domFq) (hqUq : C.Fq Y ∈ S.Uq)
    (idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) (hα : idx.2.1 ≠ 0) :
    let i_last : Fin p := ⟨p - 1, by have := C.two_le_p; omega⟩
    let d := (S.J (C.Fq Y) *ᵥ (fun i ↦ AdjointSensitivity.coordJacobian C.Fq Y i idx)) i_last
    S.J (C.Fq Y) *ᵥ (fun i ↦ AdjointSensitivity.coordJacobian C.Fq Y i idx) =
      d • Pi.single i_last (1 : ℝ) := by
  intro i_last d
  ext i
  by_cases hi : i.1 < p - 1
  · have heq : Fin.castLT ⟨i.1, hi⟩ (by have := C.two_le_p; omega) = i := Fin.ext rfl
    have hne : i ≠ i_last := fun h ↦ by
      have := congrArg Fin.val h; dsimp [i_last] at this; omega
    rw [← heq, transform_jacFq_col_first_zero T S hY hqUq idx hα ⟨i.1, hi⟩, heq, Pi.smul_apply,
      smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
  · have heq : i = i_last := Fin.ext (by dsimp [i_last]; have := C.two_le_p; omega)
    rw [heq, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]

private lemma r_sub_one_le {p : ℕ} (C : ConfigFlatClassicalLC p) :
    C.R - MultiIndex.const (p - 1) 1 ≤ C.R := fun j ↦ by
  simp only [Pi.sub_apply, MultiIndex.const_apply]; omega

private lemma r_sub_two_add_one_le {p : ℕ} (C : ConfigFlatClassicalLC p) :
    (C.R - MultiIndex.const (p - 1) 2) + MultiIndex.const (p - 1) 1 ≤
      C.R - MultiIndex.const (p - 1) 1 := fun j ↦ by
  simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega

private lemma r_sub_one_add_one_le {p : ℕ} (C : ConfigFlatClassicalLC p) :
    (C.R - MultiIndex.const (p - 1) 1) + MultiIndex.const (p - 1) 1 ≤ C.R := fun j ↦ by
  simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega

private noncomputable def bπ₂₁ {p : ℕ} (C : ConfigFlatClassicalLC p) :
    JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) →L[ℝ]
      JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) where
  toFun := jetRestrict le_rfl C.R_sub_two_le_R_sub_one
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict le_rfl C.R_sub_two_le_R_sub_one).continuous

private noncomputable def bπ₁ {p : ℕ} (C : ConfigFlatClassicalLC p) :
    JetSpace 0 C.R →L[ℝ] JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) where
  toFun := jetRestrict le_rfl (r_sub_one_le C)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (contDiff_jetRestrict le_rfl (r_sub_one_le C)).continuous

private noncomputable def bπ₂ {p : ℕ} (C : ConfigFlatClassicalLC p) :
    JetSpace 0 C.R →L[ℝ] JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) :=
  (bπ₂₁ C).comp (bπ₁ C)

private noncomputable def bqFn {p : ℕ} (C : ConfigFlatClassicalLC p) (Y : JetSpace 0 C.R) :
    Fin p → ℝ :=
  C.Fq (bπ₂ C Y)

private noncomputable def bvFn {p : ℕ} (C : ConfigFlatClassicalLC p) (Y : JetSpace 0 C.R) :
    Fin p → ℝ :=
  C.Fv (bπ₁ C Y)

private noncomputable def baFn {p : ℕ} (C : ConfigFlatClassicalLC p) (Y : JetSpace 0 C.R) :
    Fin p → ℝ :=
  jetTotalDeriv C.Fv (jetRestrict le_rfl (r_sub_one_add_one_le C) Y)

private structure BoundsCtx {p : ℕ} (C : ConfigFlatClassicalLC p) where
  K : ℕ
  j₀ : Fin (p - 1)
  hK3 : 3 ≤ K
  hj₀_R : C.R j₀ = ((K + 2 : ℕ) : ℤ)
  hR_le_K2 : ∀ j : Fin (p - 1), C.R j ≤ ((K + 2 : ℕ) : ℤ)
  T : ConfigStateTransform C
  S : AdaptedAnnihilatorSetup C T

private def BoundsCtx.idx_q {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
  ⟨B.j₀, ⟨B.K, Nat.cast_nonneg _, by
    have := B.hj₀_R; simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩

private def BoundsCtx.idx_v {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    JetIdx 0 (C.R - MultiIndex.const (p - 1) 1) :=
  ⟨B.j₀, ⟨B.K + 1, Nat.cast_nonneg _, by
    have := B.hj₀_R; simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩

private def BoundsCtx.idx_R_q {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    JetIdx 0 C.R :=
  ⟨B.j₀, ⟨B.K, Nat.cast_nonneg _, by have := B.hj₀_R; omega⟩⟩

private def BoundsCtx.idx_R_v {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    JetIdx 0 C.R :=
  ⟨B.j₀, ⟨B.K + 1, Nat.cast_nonneg _, by have := B.hj₀_R; omega⟩⟩

private def BoundsCtx.idx_R_u {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    JetIdx 0 C.R :=
  ⟨B.j₀, ⟨B.K + 2, Nat.cast_nonneg _, by have := B.hj₀_R; omega⟩⟩

private noncomputable def BoundsCtx.U_dom {p : ℕ} {C : ConfigFlatClassicalLC p}
    (B : BoundsCtx C) : Set (JetSpace 0 C.R) :=
  C.domFu ∩ bqFn C ⁻¹' B.S.Uq

private noncomputable def BoundsCtx.vBarFn {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Y : JetSpace 0 C.R) : Fin p → ℝ :=
  B.T.FvBar (bπ₁ C Y)

private noncomputable def BoundsCtx.aBarFn {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Y : JetSpace 0 C.R) : Fin p → ℝ :=
  jetTotalDeriv B.T.FvBar (jetRestrict le_rfl (r_sub_one_add_one_le C) Y)

private def BoundsCtx.i_last {p : ℕ} {C : ConfigFlatClassicalLC p} (_B : BoundsCtx C) : Fin p :=
  ⟨p - 1, by have := C.two_le_p; omega⟩

private noncomputable def BoundsCtx.dVec {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Y : JetSpace 0 C.R) : Fin p → ℝ :=
  B.S.J (bqFn C Y) *ᵥ (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q)

private noncomputable def BoundsCtx.d₀ {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Y : JetSpace 0 C.R) : ℝ :=
  B.dVec Y B.i_last

private lemma b_pi21_single_v {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    bπ₂₁ C (Pi.single B.idx_v (1 : ℝ)) = 0 := by
  ext ⟨r, ⟨α, h0, hα⟩⟩
  have hne : (⟨r, ⟨α, h0, hα.trans (C.R_sub_two_le_R_sub_one r)⟩⟩ :
      JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ B.idx_v := fun h ↦ by
    have hα_eq : α = B.K + 1 := congrArg (fun z ↦ z.2.1) h
    have hr_le := B.hR_le_K2 r
    simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
  change (Pi.single B.idx_v (1 : ℝ) : JetSpace 0 _) _ = 0
  rw [Pi.single_eq_of_ne hne]

private lemma b_pi1_single_u {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    bπ₁ C (Pi.single B.idx_R_u (1 : ℝ)) = 0 := by
  ext ⟨r, ⟨α, h0, hα⟩⟩
  have hne : (⟨r, ⟨α, h0, hα.trans (r_sub_one_le C r)⟩⟩ : JetIdx 0 C.R) ≠ B.idx_R_u := fun h ↦ by
    have hα_eq : α = B.K + 2 := congrArg (fun z ↦ z.2.1) h
    have hr_le := B.hR_le_K2 r
    simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
  change (Pi.single B.idx_R_u (1 : ℝ) : JetSpace 0 _) _ = 0
  rw [Pi.single_eq_of_ne hne]

private lemma b_pi2_single_u {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    bπ₂ C (Pi.single B.idx_R_u (1 : ℝ)) = 0 := by
  change bπ₂₁ C (bπ₁ C (Pi.single B.idx_R_u (1 : ℝ))) = 0
  rw [b_pi1_single_u, map_zero]

private lemma b_pi1_single_v {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    bπ₁ C (Pi.single B.idx_R_v (1 : ℝ)) = Pi.single B.idx_v (1 : ℝ) := by
  ext ⟨r, ⟨α, h0, hα⟩⟩
  by_cases h : r = B.j₀ ∧ α = B.K + 1
  · rcases h with ⟨rfl, rfl⟩
    have h1 : (⟨B.j₀, ⟨B.K + 1, h0, hα.trans (r_sub_one_le C B.j₀)⟩⟩ : JetIdx 0 C.R) =
        B.idx_R_v := rfl
    have h2 : (⟨B.j₀, ⟨B.K + 1, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) =
        B.idx_v := rfl
    change (Pi.single B.idx_R_v (1 : ℝ) : JetSpace 0 C.R) _ = _
    rw [h1, h2, Pi.single_eq_same, Pi.single_eq_same]
  · have hne1 : (⟨r, ⟨α, h0, hα.trans (r_sub_one_le C r)⟩⟩ : JetIdx 0 C.R) ≠ B.idx_R_v :=
      fun heq ↦ h ⟨congrArg Sigma.fst heq, congrArg (fun z ↦ z.2.1) heq⟩
    have hne2 : (⟨r, ⟨α, h0, hα⟩⟩ : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ B.idx_v :=
      fun heq ↦ h ⟨congrArg Sigma.fst heq, congrArg (fun z ↦ z.2.1) heq⟩
    change (Pi.single B.idx_R_v (1 : ℝ) : JetSpace 0 C.R) _ = _
    rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]

private lemma b_pi2_single_v {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    bπ₂ C (Pi.single B.idx_R_v (1 : ℝ)) = 0 := by
  change bπ₂₁ C (bπ₁ C (Pi.single B.idx_R_v (1 : ℝ))) = 0
  rw [b_pi1_single_v, b_pi21_single_v]

private lemma b_Fv_affine {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)) (t : ℝ)
    (hZ : Z ∈ C.domFv) (hZt : Z + t • Pi.single B.idx_v (1 : ℝ) ∈ C.domFv) :
    C.Fv (Z + t • Pi.single B.idx_v (1 : ℝ)) =
      C.Fv Z + t • (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q) := by
  ext i
  have hπ_eq : bπ₂₁ C (Z + t • Pi.single B.idx_v (1 : ℝ)) = bπ₂₁ C Z := by
    rw [map_add, map_smul, b_pi21_single_v, smul_zero, add_zero]
  have hZt_eq := C.Fv_eq_deriv (Z + t • Pi.single B.idx_v (1 : ℝ)) hZt
  have hZ_eq := C.Fv_eq_deriv Z hZ
  rw [hZt_eq, hZ_eq, jetTotalDeriv_def, jetTotalDeriv_def, jetRestrict_comp, jetRestrict_comp]
  have hπ_eq' : jetRestrict le_rfl
      ((MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 2) one_pos.le).trans
        (r_sub_two_add_one_le C))
      (Z + t • Pi.single B.idx_v (1 : ℝ)) = bπ₂₁ C Z := hπ_eq
  have hπ_eq0 : jetRestrict le_rfl
      ((MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 2) one_pos.le).trans
        (r_sub_two_add_one_le C))
      Z = bπ₂₁ C Z := rfl
  rw [hπ_eq', hπ_eq0]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
      AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i idx *
        (Z ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ +
        t * (Pi.single B.idx_v (1 : ℝ) : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1))
          ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩)) =
    (∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2),
      AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i idx *
        Z ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩) +
      t * AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single B.idx_q]
  · have heq : (⟨B.idx_q.1, ⟨B.idx_q.2.1 + 1, by have := B.idx_q.2.2.1; omega,
        by
          have := B.idx_q.2.2.2
          simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
        JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) = B.idx_v := rfl
    rw [heq, Pi.single_eq_same, mul_one, mul_comm]
  · intro idx _ hne
    have hne' : (⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
        by
          have := idx.2.2.2
          simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
        JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) ≠ B.idx_v := fun h ↦ by
      apply hne
      rcases idx with ⟨r, ⟨α, h0, hα⟩⟩
      have hr : r = B.j₀ := congrArg Sigma.fst h
      have hαK : α + 1 = B.K + 1 := congrArg (fun z ↦ z.2.1) h
      subst hr
      have hα' : α = B.K := by omega
      subst hα'
      rfl
    rw [Pi.single_eq_of_ne hne', mul_zero, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ B.idx_q)).elim

private lemma b_Fv_jac_v {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)} (hZ : Z ∈ C.domFv) (i : Fin p) :
    AdjointSensitivity.coordJacobian C.Fv Z i B.idx_v =
      AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q := by
  have hcont : ContinuousAt (fun t : ℝ ↦ Z + t • Pi.single B.idx_v (1 : ℝ)) 0 := by fun_prop
  have hev_mem : ∀ᶠ t in 𝓝 (0 : ℝ), Z + t • Pi.single B.idx_v (1 : ℝ) ∈ C.domFv :=
    hcont.preimage_mem_nhds (by simpa using C.isOpen_domFv.mem_nhds hZ)
  have hev_eq : (fun t : ℝ ↦ C.Fv (Z + t • Pi.single B.idx_v (1 : ℝ)) i) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ C.Fv Z i + t * AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q) := by
    filter_upwards [hev_mem] with t ht
    have haff := congrFun (b_Fv_affine B Z t hZ ht) i
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using haff
  have hFv_diff : DifferentiableAt ℝ (fun W ↦ C.Fv W i) Z :=
    ((contDiffOn_pi.mp C.smooth_Fv i).differentiableOn (by simp) Z hZ).differentiableAt
      (C.isOpen_domFv.mem_nhds hZ)
  have hline : HasDerivAt (fun t : ℝ ↦ Z + t • Pi.single B.idx_v (1 : ℝ))
      (Pi.single B.idx_v (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single B.idx_v (1 : ℝ))).const_add Z
  have hFv_at0 : HasFDerivAt (fun W ↦ C.Fv W i) (fderiv ℝ (fun W ↦ C.Fv W i) Z)
      (Z + (0 : ℝ) • Pi.single B.idx_v (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hFv_diff.hasFDerivAt
  have hd1 : HasDerivAt (fun t : ℝ ↦ C.Fv (Z + t • Pi.single B.idx_v (1 : ℝ)) i)
      (AdjointSensitivity.coordJacobian C.Fv Z i B.idx_v) 0 := by
    have hcomp := (hFv_at0.comp_hasDerivAt (0 : ℝ) hline).congr_deriv
      (AdjointSensitivity.coordJacobian_apply C.Fv Z i B.idx_v).symm
    exact hcomp
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ C.Fv Z i + t * AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q)
      (AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (AdjointSensitivity.coordJacobian C.Fq (bπ₂₁ C Z) i B.idx_q)).const_add (C.Fv Z i)
  exact (hd1.congr_of_eventuallyEq hev_eq.symm).unique hd2

private lemma b_a_add_u {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Y : JetSpace 0 C.R) (t : ℝ) (hY : Y ∈ C.domFu) :
    baFn C (Y + t • Pi.single B.idx_R_u (1 : ℝ)) =
      baFn C Y + t • (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q) := by
  ext i
  have hπ1_eq : bπ₁ C (Y + t • Pi.single B.idx_R_u (1 : ℝ)) = bπ₁ C Y := by
    rw [map_add, map_smul, b_pi1_single_u, smul_zero, add_zero]
  have hπ1_mem : bπ₁ C Y ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY
  dsimp only [baFn]
  rw [jetTotalDeriv_def, jetTotalDeriv_def, jetRestrict_comp, jetRestrict_comp]
  have hr1 : jetRestrict le_rfl
      ((MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 1) one_pos.le).trans
        (r_sub_one_add_one_le C))
      (Y + t • Pi.single B.idx_R_u (1 : ℝ)) = bπ₁ C Y := hπ1_eq
  have hr0 : jetRestrict le_rfl
      ((MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 1) one_pos.le).trans
        (r_sub_one_add_one_le C))
      Y = bπ₁ C Y := rfl
  rw [hr1, hr0]
  change ∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1),
      AdjointSensitivity.coordJacobian C.Fv (bπ₁ C Y) i idx *
        ((Y + t • Pi.single B.idx_R_u (1 : ℝ) : JetSpace 0 C.R) ⟨idx.1, ⟨idx.2.1 + 1,
          by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩) =
    (∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1),
      AdjointSensitivity.coordJacobian C.Fv (bπ₁ C Y) i idx *
        Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩) +
    t * AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single B.idx_v]
  · have heq : (⟨B.idx_v.1, ⟨B.idx_v.2.1 + 1, by have := B.idx_v.2.2.1; omega,
        by
          have := B.idx_v.2.2.2
          simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
        JetIdx 0 C.R) = B.idx_R_u := rfl
    rw [heq, Pi.single_eq_same, mul_one, b_Fv_jac_v B hπ1_mem i, mul_comm]; rfl
  · intro idx _ hne
    have hne' : (⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
        by
          have := idx.2.2.2
          simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
        JetIdx 0 C.R) ≠ B.idx_R_u := fun h ↦ by
      apply hne
      rcases idx with ⟨r, ⟨α, h0, hα⟩⟩
      have hr : r = B.j₀ := congrArg Sigma.fst h
      have hαK : α + 1 = B.K + 2 := congrArg (fun z ↦ z.2.1) h
      subst hr
      have hα' : α = B.K + 1 := by omega
      subst hα'
      rfl
    rw [Pi.single_eq_of_ne hne', mul_zero, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ B.idx_v)).elim

private lemma b_M_q_eq_G_u {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Y : JetSpace 0 C.R} (hY : Y ∈ C.domFu) :
    C.mech.metric (bqFn C Y) *ᵥ
        (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q) =
      C.mech.inputMatrix (bqFn C Y) *ᵥ
        (fun l ↦ AdjointSensitivity.coordJacobian C.Fu Y l B.idx_R_u) := by
  have hπ1_mem : bπ₁ C Y ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY
  have hπ2_mem : bπ₂ C Y ∈ C.domFq := C.restrict_domFv_subset_domFq (bπ₁ C Y) hπ1_mem
  have hq_dom : bqFn C Y ∈ C.mech.domain := C.mem_domain_Fq (bπ₂ C Y) hπ2_mem
  have hcont : ContinuousAt (fun t : ℝ ↦ Y + t • Pi.single B.idx_R_u (1 : ℝ)) 0 := by fun_prop
  have hev_mem : ∀ᶠ t in 𝓝 (0 : ℝ), Y + t • Pi.single B.idx_R_u (1 : ℝ) ∈ C.domFu :=
    hcont.preimage_mem_nhds (by simpa using C.isOpen_domFu.mem_nhds hY)
  let lhsFn : ℝ → Fin p → ℝ := fun t ↦
    C.mech.metric (bqFn C Y) *ᵥ baFn C Y +
      t • (C.mech.metric (bqFn C Y) *ᵥ
        (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q))
  let rhsFn : ℝ → Fin p → ℝ := fun t ↦
    C.mech.inputMatrix (bqFn C Y) *ᵥ C.Fu (Y + t • Pi.single B.idx_R_u (1 : ℝ)) -
      C.mech.coriolisVec (bqFn C Y) (bvFn C Y) -
      AdjointSensitivity.coordGrad C.mech.potential (bqFn C Y)
  have hev_eq : lhsFn =ᶠ[𝓝 (0 : ℝ)] rhsFn := by
    filter_upwards [hev_mem] with t ht
    have hπ1_t : bπ₁ C (Y + t • Pi.single B.idx_R_u (1 : ℝ)) = bπ₁ C Y := by
      rw [map_add, map_smul, b_pi1_single_u, smul_zero, add_zero]
    have hπ2_t : bπ₂ C (Y + t • Pi.single B.idx_R_u (1 : ℝ)) = bπ₂ C Y := by
      rw [map_add, map_smul, b_pi2_single_u, smul_zero, add_zero]
    have hacc := C.accel_eq_Fu (Y + t • Pi.single B.idx_R_u (1 : ℝ)) ht
    have hmul := C.mech.metric_mulVec_accelField hq_dom (bvFn C Y)
      (C.Fu (Y + t • Pi.single B.idx_R_u (1 : ℝ)))
    have hacc' : baFn C (Y + t • Pi.single B.idx_R_u (1 : ℝ)) =
        C.mech.accelField (bqFn C Y) (bvFn C Y) (C.Fu (Y + t • Pi.single B.idx_R_u (1 : ℝ))) := by
      dsimp only [baFn, bqFn, bvFn]
      rw [← hπ1_t, ← hπ2_t]
      exact hacc
    dsimp only [lhsFn, rhsFn]
    rw [← hmul, ← hacc', b_a_add_u B Y t hY, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hFu_diff : DifferentiableAt ℝ C.Fu Y :=
    (C.smooth_Fu.differentiableOn (by simp) Y hY).differentiableAt (C.isOpen_domFu.mem_nhds hY)
  have hline : HasDerivAt (fun t : ℝ ↦ Y + t • Pi.single B.idx_R_u (1 : ℝ))
      (Pi.single B.idx_R_u (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single B.idx_R_u (1 : ℝ))).const_add Y
  have hFu_d : HasDerivAt (fun t : ℝ ↦ C.Fu (Y + t • Pi.single B.idx_R_u (1 : ℝ)))
      (fun l ↦ AdjointSensitivity.coordJacobian C.Fu Y l B.idx_R_u) 0 := by
    rw [hasDerivAt_pi]
    intro l
    have hFu_at0 : HasFDerivAt (fun Z ↦ C.Fu Z l) (fderiv ℝ (fun Z ↦ C.Fu Z l) Y)
        (Y + (0 : ℝ) • Pi.single B.idx_R_u (1 : ℝ)) := by
      rw [zero_smul, add_zero]; exact (differentiableAt_pi.mp hFu_diff l).hasFDerivAt
    exact (hFu_at0.comp_hasDerivAt (0 : ℝ) hline).congr_deriv
      (AdjointSensitivity.coordJacobian_apply C.Fu Y l B.idx_R_u).symm
  have hrhs_d : HasDerivAt rhsFn
      (C.mech.inputMatrix (bqFn C Y) *ᵥ
        (fun l ↦ AdjointSensitivity.coordJacobian C.Fu Y l B.idx_R_u)) 0 := by
    dsimp only [rhsFn]
    rw [hasDerivAt_pi]
    intro i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ l : Fin (p - 1), C.mech.inputMatrix (bqFn C Y) i l *
          C.Fu (Y + t • Pi.single B.idx_R_u (1 : ℝ)) l)
        (∑ l : Fin (p - 1), C.mech.inputMatrix (bqFn C Y) i l *
          AdjointSensitivity.coordJacobian C.Fu Y l B.idx_R_u) 0 :=
      HasDerivAt.fun_sum fun l _ ↦
        (hasDerivAt_pi.mp hFu_d l).const_mul (C.mech.inputMatrix (bqFn C Y) i l)
    exact (hsum.sub_const _).sub_const _
  have hlhs_d : HasDerivAt lhsFn
      (C.mech.metric (bqFn C Y) *ᵥ
        (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (C.mech.metric (bqFn C Y) *ᵥ
      (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q))).const_add
      (C.mech.metric (bqFn C Y) *ᵥ baFn C Y)
    rwa [one_smul] at h1
  exact (hlhs_d.congr_of_eventuallyEq hev_eq.symm).unique hrhs_d

private lemma b_exists_Ystar_ball {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C) :
    ∃ (Ystar : JetSpace 0 C.R) (δ : ℝ),
      Ystar ∈ B.U_dom ∧ B.d₀ Ystar ≠ 0 ∧ 0 < δ ∧
      Metric.ball Ystar δ ⊆ {Y ∈ B.U_dom | B.d₀ Y ≠ 0} := by
  have h_not_all_zero : ¬ ∀ᶠ Y in 𝓝 (eqJet 0 C.R C.ys),
      ∀ i : Fin p, AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q = 0 := by
    intro hall
    apply C.minimal_R B.j₀
    filter_upwards [C.isOpen_domFu.mem_nhds C.eqJet_mem_domFu, hall] with Y hY hzero
    have hπ1_mem : bπ₁ C Y ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY
    have hπ2_mem : bπ₂ C Y ∈ C.domFq := C.restrict_domFv_subset_domFq (bπ₁ C Y) hπ1_mem
    have hq_dom : bqFn C Y ∈ C.mech.domain := C.mem_domain_Fq (bπ₂ C Y) hπ2_mem
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun l ↦ ?_⟩
    · have hid : (⟨B.j₀, ⟨(C.R B.j₀ - 2).toNat, Nat.cast_nonneg _, by
          have h := C.two_le_R B.j₀
          simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega⟩⟩ :
          JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) = B.idx_q :=
        Sigma.ext rfl (heq_of_eq (JetOrderRange.ext
          (by have := B.hj₀_R; dsimp [BoundsCtx.idx_q]; omega)))
      rw [hid]; exact hzero i
    · have hid : (⟨B.j₀, ⟨(C.R B.j₀ - 1).toNat, Nat.cast_nonneg _, by
          have h := C.two_le_R B.j₀
          simp only [MultiIndex.const_apply, Pi.sub_apply] at h ⊢; omega⟩⟩ :
          JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) = B.idx_v :=
        Sigma.ext rfl (heq_of_eq (JetOrderRange.ext
          (by have := B.hj₀_R; dsimp [BoundsCtx.idx_v]; omega)))
      rw [hid]
      change AdjointSensitivity.coordJacobian C.Fv (bπ₁ C Y) i B.idx_v = 0
      rw [b_Fv_jac_v B hπ1_mem i]; exact hzero i
    · have hid : (⟨B.j₀, ⟨(C.R B.j₀).toNat, Nat.cast_nonneg _, by
          have h := C.two_le_R B.j₀; simp only [MultiIndex.const_apply] at h ⊢; omega⟩⟩ :
          JetIdx 0 C.R) = B.idx_R_u :=
        Sigma.ext rfl (heq_of_eq (JetOrderRange.ext
          (by have := B.hj₀_R; dsimp [BoundsCtx.idx_R_u]; omega)))
      have hGu := b_M_q_eq_G_u B hY
      have hzero_vec : (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q) = 0 :=
        funext hzero
      rw [hzero_vec, Matrix.mulVec_zero] at hGu
      have hinj : Function.Injective (C.mech.inputMatrix (bqFn C Y)).mulVec := by
        change Function.Injective (C.mech.inputMatrix (bqFn C Y)).mulVecLin
        rw [← LinearMap.ker_eq_bot]
        have hsum := LinearMap.finrank_range_add_finrank_ker
          (C.mech.inputMatrix (bqFn C Y)).mulVecLin
        have hrk : (C.mech.inputMatrix (bqFn C Y)).rank = p - 1 :=
          C.rank_inputMatrix (bqFn C Y) hq_dom
        change (C.mech.inputMatrix (bqFn C Y)).rank +
            Module.finrank ℝ (LinearMap.ker (C.mech.inputMatrix (bqFn C Y)).mulVecLin) =
          Module.finrank ℝ (Fin (p - 1) → ℝ) at hsum
        rw [hrk, Module.finrank_pi, Fintype.card_fin] at hsum
        exact Submodule.finrank_eq_zero.mp (by omega)
      rw [hid]
      exact congrFun (hinj (hGu.symm.trans (Matrix.mulVec_zero _).symm)) l
  have hq_cd : ContDiffOn ℝ ∞ (bqFn C) C.domFu :=
    C.smooth_Fq.comp (bπ₂ C).contDiff.contDiffOn fun Y hY ↦
      C.restrict_domFv_subset_domFq (bπ₁ C Y) (C.restrict_domFu_subset_domFv Y hY)
  have hUdom_open : IsOpen B.U_dom :=
    hq_cd.continuousOn.isOpen_inter_preimage C.isOpen_domFu B.S.isOpen_Uq
  have hYeq_Udom : eqJet 0 C.R C.ys ∈ B.U_dom := ⟨C.eqJet_mem_domFu, B.S.eq_mem_Uq⟩
  have h_exists_Ystar : ∃ Ystar ∈ B.U_dom, ∃ i : Fin p,
      AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i B.idx_q ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply h_not_all_zero
    filter_upwards [hUdom_open.mem_nhds hYeq_Udom] with Y hY
    exact hnone Y hY
  obtain ⟨Ystar, hYstar, i_star, hi_star⟩ := h_exists_Ystar
  have hd₀_star_ne : B.d₀ Ystar ≠ 0 := by
    intro hd0
    have hπ2_star : bπ₂ C Ystar ∈ C.domFq :=
      C.restrict_domFv_subset_domFq (bπ₁ C Ystar) (C.restrict_domFu_subset_domFv Ystar hYstar.1)
    have hd_vec := transform_jacFq_col_eq_last B.T B.S hπ2_star hYstar.2 B.idx_q
      (by have := B.hK3; dsimp [BoundsCtx.idx_q]; omega)
    have hvec0 : B.dVec Ystar = 0 := by
      change B.S.J (C.Fq (bπ₂ C Ystar)) *ᵥ
        (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i B.idx_q) = 0
      rw [hd_vec]
      change B.d₀ Ystar • Pi.single B.i_last (1 : ℝ) = 0
      rw [hd0, zero_smul]
    have hinj : Function.Injective (B.S.J (bqFn C Ystar)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (B.S.isUnit_J hYstar.2)
    have hcol0 : (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i B.idx_q) = 0 :=
      hinj (by rw [Matrix.mulVec_zero]; exact hvec0)
    exact hi_star (congrFun hcol0 i_star)
  have hd₀_cont : ContinuousOn B.d₀ B.U_dom := by
    have h1 : ∀ i, ContDiffOn ℝ ∞
        (fun Y ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q) C.domFu := fun i ↦ by
      have hcd_Fq : ContDiffOn ℝ ∞
          (fun Z ↦ AdjointSensitivity.coordJacobian C.Fq Z i B.idx_q) C.domFq := by
        have hun : ContDiffOn ℝ (∞ + 1)
            (Function.uncurry fun (_ : Unit) (Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)) ↦
              C.Fq Z i) (Set.univ ×ˢ C.domFq) :=
          (contDiffOn_pi.mp C.smooth_Fq i).comp contDiffOn_snd fun _ h ↦ h.2
        have hc : ContDiffOn ℝ ∞ (fun _ : Unit × JetSpace 0 (C.R - MultiIndex.const (p - 1) 2) ↦
            (Pi.single B.idx_q (1 : ℝ) : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)))
            (Set.univ ×ˢ C.domFq) := contDiffOn_const
        exact (((hun.fderiv_right C.isOpen_domFq).clm_apply hc).comp
          (contDiffOn_const.prodMk contDiffOn_id) fun _ h ↦ ⟨Set.mem_univ (), h⟩).congr
          fun Z _ ↦ by rw [AdjointSensitivity.coordJacobian_apply]; rfl
      exact hcd_Fq.comp (bπ₂ C).contDiff.contDiffOn fun Y hY ↦
        C.restrict_domFv_subset_domFq (bπ₁ C Y) (C.restrict_domFu_subset_domFv Y hY)
    have h2 : ContDiffOn ℝ ∞ (fun Y ↦ ∑ k, B.S.J (bqFn C Y) B.i_last k *
        AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) k B.idx_q) B.U_dom := by
      refine ContDiffOn.sum fun k _ ↦ ?_
      exact ((B.S.smooth_J B.i_last k).comp (hq_cd.mono Set.inter_subset_left)
        fun (Y : JetSpace 0 C.R) (hY : Y ∈ B.U_dom) ↦ hY.2.1).mul
        ((h1 k).comp contDiffOn_id fun (Y : JetSpace 0 C.R) (hY : Y ∈ B.U_dom) ↦ hY.1)
    exact h2.continuousOn
  have hB_open : IsOpen {Y ∈ B.U_dom | B.d₀ Y ≠ 0} :=
    hd₀_cont.isOpen_inter_preimage hUdom_open isOpen_ne
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hB_open Ystar ⟨hYstar, hd₀_star_ne⟩
  exact ⟨Ystar, δ, hYstar, hd₀_star_ne, hδ_pos, hδ_ball⟩

private lemma b_step1_gBar_last {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Ystar : JetSpace 0 C.R} {δ : ℝ}
    (hδ_ball : Metric.ball Ystar δ ⊆ {Y ∈ B.U_dom | B.d₀ Y ≠ 0})
    {Y : JetSpace 0 C.R} (hY_ball : Y ∈ Metric.ball Ystar δ) :
    B.S.gBar (bqFn C Y) B.i_last = 0 := by
  obtain ⟨hY_Udom, hd₀_Y_ne⟩ := hδ_ball hY_ball
  let t := (δ - dist Y Ystar) / 2
  have hdist_lt : dist Y Ystar < δ := Metric.mem_ball.mp hY_ball
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  let Y' := Y + t • Pi.single B.idx_R_u (1 : ℝ)
  have hY'_ball : Y' ∈ Metric.ball Ystar δ := by
    rw [Metric.mem_ball]
    calc dist Y' Ystar ≤ dist Y' Y + dist Y Ystar := dist_triangle Y' Y Ystar
      _ = ‖t • Pi.single B.idx_R_u (1 : ℝ)‖ + dist Y Ystar := by
          rw [dist_eq_norm, add_sub_cancel_left]
      _ = t + dist Y Ystar := by
          rw [norm_smul, Pi.norm_single, Real.norm_eq_abs, abs_of_pos ht_pos, norm_one, mul_one]
      _ < δ := by dsimp only [t]; linarith
  have hY'_Udom : Y' ∈ B.U_dom := (hδ_ball hY'_ball).1
  have hπ1_eq : bπ₁ C Y' = bπ₁ C Y := by
    dsimp only [Y']; rw [map_add, map_smul, b_pi1_single_u, smul_zero, add_zero]
  have hπ2_eq : bπ₂ C Y' = bπ₂ C Y := by
    dsimp only [Y']; rw [map_add, map_smul, b_pi2_single_u, smul_zero, add_zero]
  have hq_eq : bqFn C Y' = bqFn C Y := by dsimp only [bqFn]; rw [hπ2_eq]
  have hv_eq : B.vBarFn Y' = B.vBarFn Y := by dsimp only [BoundsCtx.vBarFn]; rw [hπ1_eq]
  have haBar_eq : B.aBarFn Y' = B.aBarFn Y + (t * B.d₀ Y) • Pi.single B.i_last (1 : ℝ) := by
    have hπ1_mem : bπ₁ C Y ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY_Udom.1
    have hπ2_mem : bπ₂ C Y ∈ C.domFq := C.restrict_domFv_subset_domFq (bπ₁ C Y) hπ1_mem
    have hq_dom : bqFn C Y ∈ C.mech.domain := hY_Udom.2.1
    have hFq_diff : DifferentiableAt ℝ C.Fq (bπ₂ C Y) :=
      (C.smooth_Fq.differentiableOn (by simp) (bπ₂ C Y) hπ2_mem).differentiableAt
        (C.isOpen_domFq.mem_nhds hπ2_mem)
    have hFv_diff : DifferentiableAt ℝ C.Fv (bπ₁ C Y) :=
      (C.smooth_Fv.differentiableOn (by simp) (bπ₁ C Y) hπ1_mem).differentiableAt
        (C.isOpen_domFv.mem_nhds hπ1_mem)
    have hJ_diff : ∀ i k, DifferentiableAt ℝ (fun q' ↦ B.S.J q' i k) (bqFn C Y) := fun i k ↦
      ((B.S.smooth_J i k).differentiableOn (by simp) (bqFn C Y) hq_dom).differentiableAt
        (C.mech.isOpen_domain.mem_nhds hq_dom)
    have hstep_d : jetTotalDeriv B.T.FvBar (jetRestrict le_rfl (r_sub_one_add_one_le C) Y') =
        jetTotalDeriv B.T.FvBar (jetRestrict le_rfl (r_sub_one_add_one_le C) Y) +
          t • (B.S.J (bqFn C Y) *ᵥ
            (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) i B.idx_q)) := by
      ext i
      rw [jetTotalDeriv_def, jetTotalDeriv_def, jetRestrict_comp, jetRestrict_comp]
      have hr1 : jetRestrict le_rfl
          ((MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 1) one_pos.le).trans
            (r_sub_one_add_one_le C)) Y' = bπ₁ C Y := hπ1_eq
      have hr0 : jetRestrict le_rfl
          ((MultiIndex.le_add_const (C.R - MultiIndex.const (p - 1) 1) one_pos.le).trans
            (r_sub_one_add_one_le C)) Y = bπ₁ C Y := rfl
      rw [hr1, hr0]
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change ∑ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1),
          AdjointSensitivity.coordJacobian B.T.FvBar (bπ₁ C Y) i idx *
            (Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
              by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ +
              t * (Pi.single B.idx_R_u (1 : ℝ) : JetSpace 0 C.R)
                ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
                  by
                    have := idx.2.2.2
                    simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩) = _
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single B.idx_v]
      · have heq : (⟨B.idx_v.1, ⟨B.idx_v.2.1 + 1, by have := B.idx_v.2.2.1; omega,
            by
              have := B.idx_v.2.2.2
              simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
            JetIdx 0 C.R) = B.idx_R_u := rfl
        rw [heq, Pi.single_eq_same, mul_one]
        have hT_comp : AdjointSensitivity.coordJacobian B.T.FvBar (bπ₁ C Y) i B.idx_v =
            (B.S.J (bqFn C Y) *ᵥ
              (fun l ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Y) l B.idx_q)) i := by
          have hder : ∀ k : Fin p,
              HasFDerivAt (fun Z ↦ B.S.J (C.Fq (bπ₂₁ C Z)) i k)
                ((fderiv ℝ (fun q' ↦ B.S.J q' i k) (bqFn C Y)).comp
                  ((fderiv ℝ C.Fq (bπ₂ C Y)).comp (bπ₂₁ C))) (bπ₁ C Y) := fun k ↦ by
            have hcomp1 : HasFDerivAt (fun W ↦ B.S.J (C.Fq W) i k)
                ((fderiv ℝ (fun q' ↦ B.S.J q' i k) (bqFn C Y)).comp
                  (fderiv ℝ C.Fq (bπ₂ C Y))) (bπ₂ C Y) :=
              (hJ_diff i k).hasFDerivAt.comp (bπ₂ C Y) hFq_diff.hasFDerivAt
            exact hcomp1.comp (bπ₁ C Y) (bπ₂₁ C).hasFDerivAt
          have hsum_fd : HasFDerivAt (fun Z ↦ B.T.FvBar Z i)
              (∑ k : Fin p, (B.S.J (bqFn C Y) i k • fderiv ℝ (fun Z ↦ C.Fv Z k) (bπ₁ C Y) +
                C.Fv (bπ₁ C Y) k • ((fderiv ℝ (fun q' ↦ B.S.J q' i k) (bqFn C Y)).comp
                  ((fderiv ℝ C.Fq (bπ₂ C Y)).comp (bπ₂₁ C))))) (bπ₁ C Y) := by
            change HasFDerivAt (fun Z ↦ ∑ k : Fin p, B.S.J (C.Fq (bπ₂₁ C Z)) i k * C.Fv Z k) _
              (bπ₁ C Y)
            exact HasFDerivAt.fun_sum fun k _ ↦
              (hder k).mul (differentiableAt_pi.mp hFv_diff k).hasFDerivAt
          rw [AdjointSensitivity.coordJacobian_apply, hsum_fd.fderiv]
          simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
            b_pi21_single_v, map_zero, mul_zero, add_zero]
          change ∑ k : Fin p, B.S.J (bqFn C Y) i k *
              AdjointSensitivity.coordJacobian C.Fv (bπ₁ C Y) k B.idx_v = _
          simp_rw [b_Fv_jac_v B hπ1_mem]
          rfl
        rw [hT_comp, mul_comm]; rfl
      · intro idx _ hne
        have hne' : (⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by
              have := idx.2.2.2
              simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩ :
            JetIdx 0 C.R) ≠ B.idx_R_u := fun h ↦ by
          apply hne
          rcases idx with ⟨r, ⟨α, h0, hα⟩⟩
          have hr : r = B.j₀ := congrArg Sigma.fst h
          have hαK : α + 1 = B.K + 2 := congrArg (fun z ↦ z.2.1) h
          subst hr
          have hα' : α = B.K + 1 := by omega
          subst hα'
          rfl
        rw [Pi.single_eq_of_ne hne', mul_zero, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ B.idx_v)).elim
    have hdVec_eq := transform_jacFq_col_eq_last B.T B.S hπ2_mem hY_Udom.2 B.idx_q
      (by have := B.hK3; dsimp [BoundsCtx.idx_q]; omega)
    change B.dVec Y = B.d₀ Y • Pi.single B.i_last (1 : ℝ) at hdVec_eq
    change jetTotalDeriv B.T.FvBar (jetRestrict le_rfl (r_sub_one_add_one_le C) Y') = _
    rw [hstep_d]
    change B.aBarFn Y + t • B.dVec Y = _
    rw [hdVec_eq, smul_smul]
  have h0 := B.S.identity hY_Udom.1 hY_Udom.2
  have h1 := B.S.identity hY'_Udom.1 hY'_Udom.2
  change B.S.gBar (bqFn C Y) ⬝ᵥ B.aBarFn Y +
      B.vBarFn Y ⬝ᵥ (B.S.BBar (bqFn C Y) *ᵥ B.vBarFn Y) + B.S.H0 (bqFn C Y) = 0 at h0
  change B.S.gBar (bqFn C Y') ⬝ᵥ B.aBarFn Y' +
      B.vBarFn Y' ⬝ᵥ (B.S.BBar (bqFn C Y') *ᵥ B.vBarFn Y') + B.S.H0 (bqFn C Y') = 0 at h1
  rw [hq_eq, hv_eq, haBar_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  have hmul0 : t * B.d₀ Y * (B.S.gBar (bqFn C Y) ⬝ᵥ Pi.single B.i_last (1 : ℝ)) = 0 := by linarith
  have hdot : B.S.gBar (bqFn C Y) ⬝ᵥ Pi.single B.i_last (1 : ℝ) =
      B.S.gBar (bqFn C Y) B.i_last := by
    rw [dotProduct_single, mul_one]
  rw [hdot] at hmul0
  exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero ht_pos.ne' hd₀_Y_ne)

private lemma b_aBar_first {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Y : JetSpace 0 C.R} (hY : Y ∈ C.domFu) (r : Fin (p - 1)) :
    B.aBarFn Y (Fin.castLT r (by have := C.two_le_p; omega)) =
      Y ⟨r, ⟨2, Nat.cast_nonneg _, by
        have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ := by
  have hπ1_mem : bπ₁ C Y ∈ C.domFv := C.restrict_domFu_subset_domFv Y hY
  have hev : (fun Z ↦ B.T.FvBar Z (Fin.castLT r (by have := C.two_le_p; omega))) =ᶠ[𝓝 (bπ₁ C Y)]
      (fun Z ↦ Z ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩) := by
    filter_upwards [C.isOpen_domFv.mem_nhds hπ1_mem] with Z hZ
    exact B.T.FvBar_first_components hZ r
  have hproj_eq : (fun Z : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1) ↦
        Z ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩) =
      ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩) := rfl
  dsimp only [BoundsCtx.aBarFn]
  rw [jetTotalDeriv_def]
  change (AdjointSensitivity.coordJacobian B.T.FvBar (bπ₁ C Y) *ᵥ
    fun idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1) ↦
      Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
        by have := idx.2.2.2; simp only [Pi.sub_apply, MultiIndex.const_apply] at *; omega⟩⟩)
    (Fin.castLT r (by have := C.two_le_p; omega)) = _
  rw [Matrix.mulVec, dotProduct]
  have hjac_eq : ∀ idx : JetIdx 0 (C.R - MultiIndex.const (p - 1) 1),
      AdjointSensitivity.coordJacobian B.T.FvBar (bπ₁ C Y)
          (Fin.castLT r (by have := C.two_le_p; omega)) idx =
        if idx = ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩ then 1 else 0 := by
    intro idx
    rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq, hproj_eq,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply]
    by_cases hidx : idx = ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩
    · subst hidx
      change (Pi.single (⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩ :
          JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) (1 : ℝ) : JetSpace 0 _) _ =
        if (⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩ :
            JetIdx 0 (C.R - MultiIndex.const (p - 1) 1)) =
          ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩ then 1 else 0
      rw [Pi.single_eq_same, ite_eq_left rfl]
    · rw [ite_eq_right hidx, Pi.single_eq_of_ne (Ne.symm hidx)]
  simp_rw [hjac_eq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma b_hg_aBar_eq {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Ystar : JetSpace 0 C.R} {δ : ℝ}
    (hδ_ball : Metric.ball Ystar δ ⊆ {Y ∈ B.U_dom | B.d₀ Y ≠ 0})
    {Y : JetSpace 0 C.R} (hY_ball : Y ∈ Metric.ball Ystar δ) :
    B.S.gBar (bqFn C Y) ⬝ᵥ B.aBarFn Y =
      ∑ r : Fin (p - 1), B.S.gBar (bqFn C Y) (Fin.castLT r (by have := C.two_le_p; omega)) *
        Y ⟨r, ⟨2, Nat.cast_nonneg _, by
          have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ := by
  have hp_eq : (p - 1) + 1 = p := by have := C.two_le_p; omega
  have hY := (hδ_ball hY_ball).1
  rw [dotProduct, ← (finCongr hp_eq).sum_comp, Fin.sum_univ_castSucc]
  have hlast : (finCongr hp_eq) (Fin.last (p - 1)) = B.i_last := Fin.ext rfl
  rw [hlast, b_step1_gBar_last B hδ_ball hY_ball, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast : (finCongr hp_eq) (Fin.castSucc r) =
      Fin.castLT r (by have := C.two_le_p; omega) := Fin.ext rfl
  rw [hcast, b_aBar_first B hY.1 r]

private lemma b_step2_BBar_last {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Ystar : JetSpace 0 C.R} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_ball : Metric.ball Ystar δ ⊆ {Y ∈ B.U_dom | B.d₀ Y ≠ 0}) :
    (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) B.i_last = 0 := by
  have hYstar := (hδ_ball (Metric.mem_ball_self hδ_pos)).1
  have hd₀_star_ne := (hδ_ball (Metric.mem_ball_self hδ_pos)).2
  let t := δ / 2
  have ht_pos : 0 < t := by positivity
  let Y_plus := Ystar + t • Pi.single B.idx_R_v (1 : ℝ)
  let Y_minus := Ystar - t • Pi.single B.idx_R_v (1 : ℝ)
  have hYp_ball : Y_plus ∈ Metric.ball Ystar δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Pi.norm_single,
      Real.norm_eq_abs, abs_of_pos ht_pos, norm_one, mul_one]
    dsimp only [t]; linarith
  have hYm_ball : Y_minus ∈ Metric.ball Ystar δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Y_minus - Ystar = (-t) • Pi.single B.idx_R_v (1 : ℝ) := by
      dsimp only [Y_minus]; rw [sub_sub_cancel_left, neg_smul]
    rw [hsub, norm_smul, Pi.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
      norm_one, mul_one]
    dsimp only [t]; linarith
  have hYp_Udom := (hδ_ball hYp_ball).1
  have hYm_Udom := (hδ_ball hYm_ball).1
  have hπ2_p : bπ₂ C Y_plus = bπ₂ C Ystar := by
    dsimp only [Y_plus]; rw [map_add, map_smul, b_pi2_single_v, smul_zero, add_zero]
  have hπ2_m : bπ₂ C Y_minus = bπ₂ C Ystar := by
    dsimp only [Y_minus]; rw [map_sub, map_smul, b_pi2_single_v, smul_zero, sub_zero]
  have hq_p : bqFn C Y_plus = bqFn C Ystar := by dsimp only [bqFn]; rw [hπ2_p]
  have hq_m : bqFn C Y_minus = bqFn C Ystar := by dsimp only [bqFn]; rw [hπ2_m]
  have hg_aBar_p : B.S.gBar (bqFn C Y_plus) ⬝ᵥ B.aBarFn Y_plus =
      B.S.gBar (bqFn C Ystar) ⬝ᵥ B.aBarFn Ystar := by
    rw [b_hg_aBar_eq B hδ_ball hYp_ball,
      b_hg_aBar_eq B hδ_ball (Metric.mem_ball_self hδ_pos), hq_p]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    have hne : (⟨r, ⟨2, Nat.cast_nonneg _, by
        have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ :
        JetIdx 0 C.R) ≠ B.idx_R_v := fun h ↦ by
      have h2 : (2 : ℕ) = B.K + 1 := congrArg (fun z ↦ z.2.1) h
      have := B.hK3; omega
    dsimp only [Y_plus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
  have hg_aBar_m : B.S.gBar (bqFn C Y_minus) ⬝ᵥ B.aBarFn Y_minus =
      B.S.gBar (bqFn C Ystar) ⬝ᵥ B.aBarFn Ystar := by
    rw [b_hg_aBar_eq B hδ_ball hYm_ball,
      b_hg_aBar_eq B hδ_ball (Metric.mem_ball_self hδ_pos), hq_m]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
    have hne : (⟨r, ⟨2, Nat.cast_nonneg _, by
        have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ :
        JetIdx 0 C.R) ≠ B.idx_R_v := fun h ↦ by
      have h2 : (2 : ℕ) = B.K + 1 := congrArg (fun z ↦ z.2.1) h
      have := B.hK3; omega
    dsimp only [Y_minus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne hne, mul_zero, sub_zero]
  have hπ1_star_mem : bπ₁ C Ystar ∈ C.domFv := C.restrict_domFu_subset_domFv Ystar hYstar.1
  have hπ2_star_mem : bπ₂ C Ystar ∈ C.domFq :=
    C.restrict_domFv_subset_domFq (bπ₁ C Ystar) hπ1_star_mem
  have hdVec_eq := transform_jacFq_col_eq_last B.T B.S hπ2_star_mem hYstar.2 B.idx_q
    (by have := B.hK3; dsimp [BoundsCtx.idx_q]; omega)
  change B.dVec Ystar = B.d₀ Ystar • Pi.single B.i_last (1 : ℝ) at hdVec_eq
  have hv_p : B.vBarFn Y_plus = B.vBarFn Ystar + (t * B.d₀ Ystar) • Pi.single B.i_last (1 : ℝ) := by
    have hπ1_p : bπ₁ C Y_plus = bπ₁ C Ystar + t • Pi.single B.idx_v (1 : ℝ) := by
      dsimp only [Y_plus]; rw [map_add, map_smul, b_pi1_single_v]
    have hπ1_p_mem : bπ₁ C Ystar + t • Pi.single B.idx_v (1 : ℝ) ∈ C.domFv := by
      rw [← hπ1_p]; exact C.restrict_domFu_subset_domFv Y_plus hYp_Udom.1
    have hπ21_p : bπ₂₁ C (bπ₁ C Ystar + t • Pi.single B.idx_v (1 : ℝ)) = bπ₂ C Ystar := by
      rw [← hπ1_p]; exact hπ2_p
    have hFv_p := b_Fv_affine B (bπ₁ C Ystar) t hπ1_star_mem hπ1_p_mem
    change B.T.vBar (C.Fq (bπ₂₁ C (bπ₁ C Y_plus))) (C.Fv (bπ₁ C Y_plus)) = _
    rw [hπ1_p, hFv_p, ConfigStateTransform.vBar_apply, hπ21_p, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    change B.vBarFn Ystar + t • B.dVec Ystar = _
    rw [hdVec_eq, smul_smul]
  have hv_m : B.vBarFn Y_minus =
      B.vBarFn Ystar - (t * B.d₀ Ystar) • Pi.single B.i_last (1 : ℝ) := by
    have hπ1_m : bπ₁ C Y_minus = bπ₁ C Ystar + (-t) • Pi.single B.idx_v (1 : ℝ) := by
      dsimp only [Y_minus]
      rw [map_sub, map_smul, b_pi1_single_v, sub_eq_add_neg ((bπ₁ C) Ystar), ← neg_smul]
    have hπ1_m_mem : bπ₁ C Ystar + (-t) • Pi.single B.idx_v (1 : ℝ) ∈ C.domFv := by
      rw [← hπ1_m]; exact C.restrict_domFu_subset_domFv Y_minus hYm_Udom.1
    have hπ21_m : bπ₂₁ C (bπ₁ C Ystar + (-t) • Pi.single B.idx_v (1 : ℝ)) = bπ₂ C Ystar := by
      rw [← hπ1_m]; exact hπ2_m
    have hFv_m := b_Fv_affine B (bπ₁ C Ystar) (-t) hπ1_star_mem hπ1_m_mem
    change B.T.vBar (C.Fq (bπ₂₁ C (bπ₁ C Y_minus))) (C.Fv (bπ₁ C Y_minus)) = _
    rw [hπ1_m, hFv_m, ConfigStateTransform.vBar_apply, hπ21_m, Matrix.mulVec_add,
      Matrix.mulVec_smul]
    change B.vBarFn Ystar + (-t) • B.dVec Ystar = _
    rw [hdVec_eq, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]
  have hp_eq0 := B.S.identity hYp_Udom.1 hYp_Udom.2
  have hm_eq0 := B.S.identity hYm_Udom.1 hYm_Udom.2
  change B.S.gBar (bqFn C Y_plus) ⬝ᵥ B.aBarFn Y_plus +
      B.vBarFn Y_plus ⬝ᵥ (B.S.BBar (bqFn C Y_plus) *ᵥ B.vBarFn Y_plus) +
      B.S.H0 (bqFn C Y_plus) = 0 at hp_eq0
  change B.S.gBar (bqFn C Y_minus) ⬝ᵥ B.aBarFn Y_minus +
      B.vBarFn Y_minus ⬝ᵥ (B.S.BBar (bqFn C Y_minus) *ᵥ B.vBarFn Y_minus) +
      B.S.H0 (bqFn C Y_minus) = 0 at hm_eq0
  rw [hg_aBar_p, hq_p, hv_p] at hp_eq0
  rw [hg_aBar_m, hq_m, hv_m] at hm_eq0
  let wv : Fin p → ℝ := (t * B.d₀ Ystar) • Pi.single B.i_last (1 : ℝ)
  have hquad_diff :
      (B.vBarFn Ystar + wv) ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ (B.vBarFn Ystar + wv)) -
      (B.vBarFn Ystar - wv) ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ (B.vBarFn Ystar - wv)) =
      4 * (wv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar)) := by
    have hsym : wv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) =
        B.vBarFn Ystar ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ wv) := by
      calc wv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar)
          = ((B.S.BBar (bqFn C Ystar))ᵀ *ᵥ wv) ⬝ᵥ B.vBarFn Ystar :=
            (dotProduct_mulVec_transpose (B.S.BBar (bqFn C Ystar)) wv (B.vBarFn Ystar)).symm
        _ = (B.S.BBar (bqFn C Ystar) *ᵥ wv) ⬝ᵥ B.vBarFn Ystar := by rw [B.S.BBar_symm]
        _ = B.vBarFn Ystar ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ wv) := dotProduct_comm _ _
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct]
    linarith
  have hwv_dot : wv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) =
      (t * B.d₀ Ystar) * (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) B.i_last := by
    dsimp only [wv]; rw [smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
  have h4 : 4 * ((t * B.d₀ Ystar) * (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) B.i_last) = 0 := by
    rw [← hwv_dot, ← hquad_diff]; linarith
  have htd : (4 : ℝ) * (t * B.d₀ Ystar) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero ht_pos.ne' hd₀_star_ne)
  exact (mul_eq_zero.mp (by rw [← mul_assoc] at h4; exact h4)).resolve_left htd

private def b_idx_R_2 {p : ℕ} (C : ConfigFlatClassicalLC p) (r : Fin (p - 1)) :
    JetIdx 0 C.R :=
  ⟨r, ⟨2, Nat.cast_nonneg _, by
    have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩

private def b_cast {p : ℕ} (C : ConfigFlatClassicalLC p) (r : Fin (p - 1)) : Fin p :=
  Fin.castLT r (by have := C.two_le_p; omega)

private noncomputable def b_wc {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Ystar : JetSpace 0 C.R) (c : Fin (p - 1)) : JetSpace 0 C.R :=
  if h4 : 4 ≤ C.R c then
    let idx_q_c2 : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
      ⟨c, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    let d₂ : ℝ := (B.S.J (bqFn C Ystar) *ᵥ
      (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i idx_q_c2)) B.i_last
    Pi.single (b_idx_R_2 C c) (1 : ℝ) - (d₂ / B.d₀ Ystar) • Pi.single B.idx_R_q (1 : ℝ)
  else Pi.single (b_idx_R_2 C c) (1 : ℝ)

private lemma b_wc_r2 {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Ystar : JetSpace 0 C.R) (c r : Fin (p - 1)) :
    b_wc B Ystar c (b_idx_R_2 C r) = if r = c then 1 else 0 := by
  have hne_q : b_idx_R_2 C r ≠ B.idx_R_q := fun h ↦ by
    have h2K : (2 : ℕ) = B.K := congrArg (fun z ↦ z.2.1) h
    have := B.hK3; omega
  by_cases h4 : 4 ≤ C.R c
  · dsimp only [b_wc]; rw [dite_eq_left h4]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne_q,
      mul_zero, sub_zero]
    by_cases hrc : r = c
    · subst hrc; rw [ite_eq_left rfl, Pi.single_eq_same]
    · have hne_c : b_idx_R_2 C r ≠ b_idx_R_2 C c := fun h ↦ hrc (congrArg Sigma.fst h)
      rw [ite_eq_right hrc, Pi.single_eq_of_ne hne_c]
  · dsimp only [b_wc]; rw [dite_eq_right h4]
    by_cases hrc : r = c
    · subst hrc; rw [ite_eq_left rfl, Pi.single_eq_same]
    · have hne_c : b_idx_R_2 C r ≠ b_idx_R_2 C c := fun h ↦ hrc (congrArg Sigma.fst h)
      rw [ite_eq_right hrc, Pi.single_eq_of_ne hne_c]

private lemma b_wc_r1 {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Ystar : JetSpace 0 C.R) (c r : Fin (p - 1)) :
    (bπ₁ C (b_wc B Ystar c)) ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩ = 0 := by
  have hne_c : (⟨r, ⟨1, Nat.cast_nonneg _, by
      have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ :
      JetIdx 0 C.R) ≠ b_idx_R_2 C c := fun h ↦ by
    have h12 : (1 : ℕ) = 2 := congrArg (fun z ↦ z.2.1) h
    omega
  have hne_q : (⟨r, ⟨1, Nat.cast_nonneg _, by
      have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ :
      JetIdx 0 C.R) ≠ B.idx_R_q := fun h ↦ by
    have h1K : (1 : ℕ) = B.K := congrArg (fun z ↦ z.2.1) h
    have := B.hK3; omega
  change b_wc B Ystar c ⟨r, ⟨1, Nat.cast_nonneg _, by
    have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega⟩⟩ = 0
  by_cases h4 : 4 ≤ C.R c
  · dsimp only [b_wc]
    rw [dite_eq_left h4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hne_c, Pi.single_eq_of_ne hne_q, mul_zero, sub_zero]
  · dsimp only [b_wc]; rw [dite_eq_right h4, Pi.single_eq_of_ne hne_c]

private lemma b_wc_ker {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Ystar : JetSpace 0 C.R} (hYstar : Ystar ∈ B.U_dom) (hd₀_star_ne : B.d₀ Ystar ≠ 0)
    (c : Fin (p - 1)) :
    fderiv ℝ C.Fq (bπ₂ C Ystar) (bπ₂ C (b_wc B Ystar c)) = 0 := by
  have hπ1_star_mem : bπ₁ C Ystar ∈ C.domFv := C.restrict_domFu_subset_domFv Ystar hYstar.1
  have hπ2_star_mem : bπ₂ C Ystar ∈ C.domFq :=
    C.restrict_domFv_subset_domFq (bπ₁ C Ystar) hπ1_star_mem
  have hFq_star_diff : DifferentiableAt ℝ C.Fq (bπ₂ C Ystar) :=
    (C.smooth_Fq.differentiableOn (by simp) (bπ₂ C Ystar) hπ2_star_mem).differentiableAt
      (C.isOpen_domFq.mem_nhds hπ2_star_mem)
  by_cases h4 : 4 ≤ C.R c
  · let idx_q_c2 : JetIdx 0 (C.R - MultiIndex.const (p - 1) 2) :=
      ⟨c, ⟨2, Nat.cast_nonneg _, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    let d₂ : ℝ := (B.S.J (bqFn C Ystar) *ᵥ
      (fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i idx_q_c2)) B.i_last
    have hpi2_c2 : bπ₂ C (Pi.single (b_idx_R_2 C c) (1 : ℝ)) = Pi.single idx_q_c2 (1 : ℝ) := by
      ext ⟨r, ⟨α, h0, hα⟩⟩
      by_cases hrc : r = c ∧ α = 2
      · rcases hrc with ⟨rfl, rfl⟩
        change (Pi.single (b_idx_R_2 C r) (1 : ℝ) : JetSpace 0 C.R) (b_idx_R_2 C r) =
          (Pi.single idx_q_c2 (1 : ℝ) :
            JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)) idx_q_c2
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · have hne1 : (⟨r, ⟨α, h0,
            hα.trans ((C.R_sub_two_le_R_sub_one.trans (r_sub_one_le C)) r)⟩⟩ :
            JetIdx 0 C.R) ≠ b_idx_R_2 C c := fun h ↦
          hrc ⟨congrArg Sigma.fst h, congrArg (fun z ↦ z.2.1) h⟩
        have hne2 : (⟨r, ⟨α, h0, hα⟩⟩ :
            JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠ idx_q_c2 := fun h ↦
          hrc ⟨congrArg Sigma.fst h, congrArg (fun z ↦ z.2.1) h⟩
        change (Pi.single (b_idx_R_2 C c) (1 : ℝ) : JetSpace 0 C.R) _ = _
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    have hpi2_q : bπ₂ C (Pi.single B.idx_R_q (1 : ℝ)) = Pi.single B.idx_q (1 : ℝ) := by
      ext ⟨r, ⟨α, h0, hα⟩⟩
      by_cases hrq : r = B.j₀ ∧ α = B.K
      · rcases hrq with ⟨rfl, rfl⟩
        change (Pi.single B.idx_R_q (1 : ℝ) : JetSpace 0 C.R) B.idx_R_q =
          (Pi.single B.idx_q (1 : ℝ) : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)) B.idx_q
        rw [Pi.single_eq_same, Pi.single_eq_same]
      · have hne1 : (⟨r, ⟨α, h0,
            hα.trans ((C.R_sub_two_le_R_sub_one.trans (r_sub_one_le C)) r)⟩⟩ :
            JetIdx 0 C.R) ≠ B.idx_R_q := fun h ↦
          hrq ⟨congrArg Sigma.fst h, congrArg (fun z ↦ z.2.1) h⟩
        have hne2 : (⟨r, ⟨α, h0, hα⟩⟩ :
            JetIdx 0 (C.R - MultiIndex.const (p - 1) 2)) ≠ B.idx_q := fun h ↦
          hrq ⟨congrArg Sigma.fst h, congrArg (fun z ↦ z.2.1) h⟩
        change (Pi.single B.idx_R_q (1 : ℝ) : JetSpace 0 C.R) _ = _
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    have hpi2_wc : bπ₂ C (b_wc B Ystar c) =
        Pi.single idx_q_c2 (1 : ℝ) - (d₂ / B.d₀ Ystar) • Pi.single B.idx_q (1 : ℝ) := by
      dsimp only [b_wc]; rw [dite_eq_left h4, map_sub, map_smul, hpi2_c2, hpi2_q]
    rw [← AdjointSensitivity.coordJacobian_mulVec hFq_star_diff, hpi2_wc,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
    have hd2_vec := transform_jacFq_col_eq_last B.T B.S hπ2_star_mem hYstar.2 idx_q_c2
      (by dsimp [idx_q_c2]; omega)
    have hd0_vec := transform_jacFq_col_eq_last B.T B.S hπ2_star_mem hYstar.2 B.idx_q
      (by have := B.hK3; dsimp [BoundsCtx.idx_q]; omega)
    change _ = B.d₀ Ystar • Pi.single B.i_last (1 : ℝ) at hd0_vec
    have hinjJ : Function.Injective (B.S.J (bqFn C Ystar)).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (B.S.isUnit_J hYstar.2)
    apply hinjJ
    rw [Matrix.mulVec_zero, Matrix.mulVec_sub, Matrix.mulVec_smul]
    have hcol2_eq : (AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) *ᵥ
        Pi.single idx_q_c2 (1 : ℝ)) =
        fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i idx_q_c2 := by
      ext i; rw [Matrix.mulVec, dotProduct_single, mul_one]
    have hcolq_eq : (AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) *ᵥ
        Pi.single B.idx_q (1 : ℝ)) =
        fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i B.idx_q := by
      ext i; rw [Matrix.mulVec, dotProduct_single, mul_one]
    rw [hcol2_eq, hcolq_eq]
    have hd2_vec' : (B.S.J (C.Fq (bπ₂ C Ystar)) *ᵥ
        fun i ↦ AdjointSensitivity.coordJacobian C.Fq (bπ₂ C Ystar) i idx_q_c2) =
        d₂ • Pi.single B.i_last (1 : ℝ) := hd2_vec
    dsimp only [bqFn] at hd0_vec ⊢
    rw [hd2_vec', hd0_vec, smul_smul, div_mul_cancel₀ _ hd₀_star_ne, sub_self]
  · have hpi2_wc : bπ₂ C (b_wc B Ystar c) = 0 := by
      dsimp only [b_wc]; rw [dite_eq_right h4]
      ext ⟨r, ⟨α, h0, hα⟩⟩
      have hne : (⟨r, ⟨α, h0, hα.trans ((C.R_sub_two_le_R_sub_one.trans (r_sub_one_le C)) r)⟩⟩ :
          JetIdx 0 C.R) ≠ b_idx_R_2 C c := fun h ↦ by
        have hr : r = c := congrArg Sigma.fst h
        have hα2 : α = 2 := congrArg (fun z ↦ z.2.1) h
        subst hr; subst hα2
        simp only [Pi.sub_apply, MultiIndex.const_apply] at hα
        omega
      change (Pi.single (b_idx_R_2 C c) (1 : ℝ) : JetSpace 0 C.R) _ = 0
      rw [Pi.single_eq_of_ne hne]
    rw [hpi2_wc, map_zero]

private lemma b_step3_term1 {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Ystar : JetSpace 0 C.R) (c : Fin (p - 1))
    (hgBar_d : ∀ i,
      HasDerivAt (fun s : ℝ ↦ B.S.gBar (bqFn C (Ystar + s • b_wc B Ystar c)) i) 0 0) :
    HasDerivAt (fun s : ℝ ↦ ∑ r : Fin (p - 1),
        B.S.gBar (bqFn C (Ystar + s • b_wc B Ystar c)) (b_cast C r) *
          (Ystar + s • b_wc B Ystar c) (b_idx_R_2 C r))
      (B.S.gBar (bqFn C Ystar) (b_cast C c)) 0 := by
  have hY_line_d : HasDerivAt (fun s : ℝ ↦ Ystar + s • b_wc B Ystar c) (b_wc B Ystar c) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • b_wc B Ystar c) ((1 : ℝ) • b_wc B Ystar c) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (b_wc B Ystar c)
    rw [one_smul] at h1
    exact h1.const_add Ystar
  have hsum_d : HasDerivAt
      (fun s : ℝ ↦ ∑ r : Fin (p - 1),
        B.S.gBar (bqFn C (Ystar + s • b_wc B Ystar c)) (b_cast C r) *
          (Ystar + s • b_wc B Ystar c) (b_idx_R_2 C r))
      (∑ r : Fin (p - 1), (0 * Ystar (b_idx_R_2 C r) +
        B.S.gBar (bqFn C Ystar) (b_cast C r) * b_wc B Ystar c (b_idx_R_2 C r))) 0 := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    have hcoord : HasDerivAt (fun s : ℝ ↦ (Ystar + s • b_wc B Ystar c) (b_idx_R_2 C r))
        (b_wc B Ystar c (b_idx_R_2 C r)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (b_idx_R_2 C r)).hasFDerivAt.comp_hasDerivAt 0 hY_line_d)
    exact ((hgBar_d (b_cast C r)).fun_mul hcoord).congr_deriv (by rw [zero_smul, add_zero])
  refine hsum_d.congr_deriv ?_
  simp_rw [zero_mul, zero_add, b_wc_r2]
  rw [Finset.sum_eq_single c]
  · simp
  · intro r _ hr; simp [hr]
  · intro hnot; exact (hnot (Finset.mem_univ c)).elim

private lemma b_step3_term2 {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    (Ystar : JetSpace 0 C.R) (c : Fin (p - 1))
    (hstep2 : (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) B.i_last = 0)
    (hBBar_d : ∀ i j,
      HasDerivAt (fun s : ℝ ↦ B.S.BBar (bqFn C (Ystar + s • b_wc B Ystar c)) i j) 0 0)
    {dv : Fin p → ℝ}
    (hvBar_d : ∀ i, HasDerivAt (fun s : ℝ ↦ B.vBarFn (Ystar + s • b_wc B Ystar c) i) (dv i) 0)
    (hdv_single : dv = dv B.i_last • Pi.single B.i_last (1 : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ B.vBarFn (Ystar + s • b_wc B Ystar c) ⬝ᵥ
        (B.S.BBar (bqFn C (Ystar + s • b_wc B Ystar c)) *ᵥ
          B.vBarFn (Ystar + s • b_wc B Ystar c))) 0 0 := by
  have hquad_eq :
      (fun s : ℝ ↦ B.vBarFn (Ystar + s • b_wc B Ystar c) ⬝ᵥ
        (B.S.BBar (bqFn C (Ystar + s • b_wc B Ystar c)) *ᵥ
          B.vBarFn (Ystar + s • b_wc B Ystar c))) =
      fun s : ℝ ↦ ∑ i : Fin p, ∑ j : Fin p,
        B.vBarFn (Ystar + s • b_wc B Ystar c) i *
          B.S.BBar (bqFn C (Ystar + s • b_wc B Ystar c)) i j *
          B.vBarFn (Ystar + s • b_wc B Ystar c) j := by
    ext s; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq]
  have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (((hvBar_d i).fun_mul (hBBar_d i j)).fun_mul (hvBar_d j))
  refine hsum_d.congr_deriv ?_
  simp only [zero_smul, add_zero, mul_zero]
  have hsym_sum : (∑ i : Fin p, ∑ j : Fin p,
        (dv i * B.S.BBar (bqFn C Ystar) i j * B.vBarFn Ystar j +
          B.vBarFn Ystar i * B.S.BBar (bqFn C Ystar) i j * dv j)) =
      2 * (dv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar)) := by
    simp_rw [Finset.sum_add_distrib]
    have hA : (∑ i : Fin p, ∑ j : Fin p,
          dv i * B.S.BBar (bqFn C Ystar) i j * B.vBarFn Ystar j) =
        dv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : (∑ i : Fin p, ∑ j : Fin p,
          B.vBarFn Ystar i * B.S.BBar (bqFn C Ystar) i j * dv j) =
        dv ⬝ᵥ (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hs := congr_fun (congr_fun (B.S.BBar_symm (bqFn C Ystar)) j) i
      rw [Matrix.transpose_apply] at hs
      rw [hs]; ring
    rw [hA, hB]; ring
  rw [hsym_sum, hdv_single, smul_dotProduct, smul_eq_mul]
  have hdot_last : (Pi.single B.i_last (1 : ℝ) : Fin p → ℝ) ⬝ᵥ
      (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) =
      (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) B.i_last := by
    rw [single_dotProduct, one_mul]
  rw [hdot_last, hstep2, mul_zero, mul_zero]

private lemma b_step3_eval_zero {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Ystar : JetSpace 0 C.R} {δ : ℝ}
    (hδ_ball : Metric.ball Ystar δ ⊆ {Y ∈ B.U_dom | B.d₀ Y ≠ 0})
    {Y : JetSpace 0 C.R} (hY : Y ∈ Metric.ball Ystar δ) :
    (∑ r : Fin (p - 1),
        B.S.gBar (bqFn C Y) (b_cast C r) * Y (b_idx_R_2 C r)) +
      B.vBarFn Y ⬝ᵥ (B.S.BBar (bqFn C Y) *ᵥ B.vBarFn Y) +
      B.S.H0 (bqFn C Y) = 0 := by
  have hid := B.S.identity (hδ_ball hY).1.1 (hδ_ball hY).1.2
  have hq : C.Fq (jetRestrict le_rfl (C.R_sub_two_le_R_sub_one.trans (fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega)) Y) = bqFn C Y := rfl
  have hv : B.T.FvBar (jetRestrict le_rfl (fun j ↦ by
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y) = B.vBarFn Y := rfl
  have ha : jetTotalDeriv B.T.FvBar (jetRestrict le_rfl (fun j ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega) Y) =
      B.aBarFn Y := rfl
  dsimp only at hid
  rw [hq, hv, ha] at hid
  have hsum : (∑ r : Fin (p - 1),
        B.S.gBar (bqFn C Y) (b_cast C r) * Y (b_idx_R_2 C r)) =
      B.S.gBar (bqFn C Y) ⬝ᵥ B.aBarFn Y :=
    (b_hg_aBar_eq B hδ_ball hY).symm
  rw [hsum]
  exact hid

private lemma b_step3_gBar_first {p : ℕ} {C : ConfigFlatClassicalLC p} (B : BoundsCtx C)
    {Ystar : JetSpace 0 C.R} {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_ball : Metric.ball Ystar δ ⊆ {Y ∈ B.U_dom | B.d₀ Y ≠ 0})
    (hstep2 : (B.S.BBar (bqFn C Ystar) *ᵥ B.vBarFn Ystar) B.i_last = 0)
    (c : Fin (p - 1)) :
    B.S.gBar (bqFn C Ystar) (b_cast C c) = 0 := by
  have hYstar := (hδ_ball (Metric.mem_ball_self hδ_pos)).1
  have hd₀_star_ne := (hδ_ball (Metric.mem_ball_self hδ_pos)).2
  have hπ1_star_mem : bπ₁ C Ystar ∈ C.domFv := C.restrict_domFu_subset_domFv Ystar hYstar.1
  have hπ2_star_mem : bπ₂ C Ystar ∈ C.domFq :=
    C.restrict_domFv_subset_domFq (bπ₁ C Ystar) hπ1_star_mem
  have hFq_star_diff : DifferentiableAt ℝ C.Fq (bπ₂ C Ystar) :=
    (C.smooth_Fq.differentiableOn (by simp) (bπ₂ C Ystar) hπ2_star_mem).differentiableAt
      (C.isOpen_domFq.mem_nhds hπ2_star_mem)
  let w_c := b_wc B Ystar c
  let Y_line : ℝ → JetSpace 0 C.R := fun s ↦ Ystar + s • w_c
  have hY_line0 : Y_line 0 = Ystar := by dsimp only [Y_line]; rw [zero_smul, add_zero]
  have hY_line_d : HasDerivAt Y_line w_c 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w_c) ((1 : ℝ) • w_c) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const w_c
    rw [one_smul] at h1
    exact h1.const_add Ystar
  have hq_line_d : HasDerivAt (fun s ↦ bqFn C (Y_line s)) 0 0 := by
    have hπ2_d : HasDerivAt (fun s ↦ bπ₂ C (Y_line s)) (bπ₂ C w_c) 0 :=
      (bπ₂ C).hasFDerivAt.comp_hasDerivAt 0 hY_line_d
    have hdiff : HasFDerivAt C.Fq (fderiv ℝ C.Fq (bπ₂ C Ystar)) (bπ₂ C (Y_line 0)) := by
      rw [hY_line0]; exact hFq_star_diff.hasFDerivAt
    exact (hdiff.comp_hasDerivAt 0 hπ2_d).congr_deriv (b_wc_ker B hYstar hd₀_star_ne c)
  have hball_ev : ∀ᶠ s in 𝓝 (0 : ℝ), Y_line s ∈ Metric.ball Ystar δ := by
    have hcont : ContinuousAt Y_line 0 := hY_line_d.continuousAt
    refine hcont.preimage_mem_nhds ?_
    rw [hY_line0]
    exact Metric.ball_mem_nhds Ystar hδ_pos
  have hgBar_d : ∀ i, HasDerivAt (fun s ↦ B.S.gBar (bqFn C (Y_line s)) i) 0 0 := fun i ↦ by
    have hdiff :=
      ((B.S.smooth_gBar i).differentiableOn (by simp) (bqFn C Ystar) hYstar.2).differentiableAt
        (B.S.isOpen_Uq.mem_nhds hYstar.2)
    have hdiff0 : HasFDerivAt (fun q ↦ B.S.gBar q i)
        (fderiv ℝ (fun q ↦ B.S.gBar q i) (bqFn C Ystar)) (bqFn C (Y_line 0)) := by
      dsimp only [bqFn]; rw [hY_line0]; exact hdiff.hasFDerivAt
    exact (hdiff0.comp_hasDerivAt 0 hq_line_d).congr_deriv (map_zero _)
  have hH₀_d : HasDerivAt (fun s ↦ B.S.H0 (bqFn C (Y_line s))) 0 0 := by
    have hdiff :=
      (B.S.smooth_H0.differentiableOn (by simp) (bqFn C Ystar) hYstar.2).differentiableAt
        (B.S.isOpen_Uq.mem_nhds hYstar.2)
    have hdiff0 : HasFDerivAt B.S.H0 (fderiv ℝ B.S.H0 (bqFn C Ystar)) (bqFn C (Y_line 0)) := by
      dsimp only [bqFn]; rw [hY_line0]; exact hdiff.hasFDerivAt
    exact (hdiff0.comp_hasDerivAt 0 hq_line_d).congr_deriv (map_zero _)
  have hBBar_d : ∀ i j, HasDerivAt (fun s ↦ B.S.BBar (bqFn C (Y_line s)) i j) 0 0 := fun i j ↦ by
    have hdiff :=
      ((B.S.smooth_BBar i j).differentiableOn (by simp) (bqFn C Ystar) hYstar.2).differentiableAt
        (B.S.isOpen_Uq.mem_nhds hYstar.2)
    have hdiff0 : HasFDerivAt (fun q ↦ B.S.BBar q i j)
        (fderiv ℝ (fun q ↦ B.S.BBar q i j) (bqFn C Ystar)) (bqFn C (Y_line 0)) := by
      dsimp only [bqFn]; rw [hY_line0]; exact hdiff.hasFDerivAt
    exact (hdiff0.comp_hasDerivAt 0 hq_line_d).congr_deriv (map_zero _)
  have hFvBar_star_diff : DifferentiableAt ℝ B.T.FvBar (bπ₁ C Ystar) :=
    differentiableAt_FvBar_of_domFu B.T hYstar.1
  let dv : Fin p → ℝ := fun i ↦ fderiv ℝ B.T.FvBar (bπ₁ C Ystar) (bπ₁ C w_c) i
  have hvBar_d : ∀ i, HasDerivAt (fun s ↦ B.vBarFn (Y_line s) i) (dv i) 0 := fun i ↦ by
    have hπ1_d : HasDerivAt (fun s ↦ bπ₁ C (Y_line s)) (bπ₁ C w_c) 0 :=
      (bπ₁ C).hasFDerivAt.comp_hasDerivAt 0 hY_line_d
    have hdiff0 : HasFDerivAt (fun Z ↦ B.T.FvBar Z i)
        (fderiv ℝ (fun Z ↦ B.T.FvBar Z i) (bπ₁ C Ystar)) (bπ₁ C (Y_line 0)) := by
      rw [hY_line0]; exact (differentiableAt_pi.mp hFvBar_star_diff i).hasFDerivAt
    have hproj : fderiv ℝ (fun Z ↦ B.T.FvBar Z i) (bπ₁ C Ystar) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
          (fderiv ℝ B.T.FvBar (bπ₁ C Ystar)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).hasFDerivAt.comp
        (bπ₁ C Ystar) hFvBar_star_diff.hasFDerivAt).fderiv
    exact (hdiff0.comp_hasDerivAt 0 hπ1_d).congr_deriv (by
      rw [hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply])
  have hdv_first : ∀ r : Fin (p - 1), dv (b_cast C r) = 0 := fun r ↦ by
    have h1R : (1 : ℤ) ≤ C.R r := by
      have h := C.two_le_R r; simp only [MultiIndex.const_apply] at h; omega
    have hev_v : (fun s ↦ B.vBarFn (Y_line s) (b_cast C r)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ (Y_line s) ⟨r, ⟨1, Nat.cast_nonneg _, h1R⟩⟩) := by
      filter_upwards [hball_ev] with s hs
      have hmem1 : bπ₁ C (Y_line s) ∈ C.domFv :=
        C.restrict_domFu_subset_domFv (Y_line s) (hδ_ball hs).1.1
      change B.T.FvBar (bπ₁ C (Y_line s))
        (Fin.castLT r (by have := C.two_le_p; omega)) = _
      rw [B.T.FvBar_first_components hmem1 r]; rfl
    have hproj1_d : HasDerivAt
        (fun s ↦ (Y_line s) ⟨r, ⟨1, Nat.cast_nonneg _, h1R⟩⟩)
        ((bπ₁ C w_c) ⟨r, ⟨1, Nat.cast_nonneg _, C.one_le_R_sub_one r⟩⟩) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
        (⟨r, ⟨1, Nat.cast_nonneg _, h1R⟩⟩ : JetIdx 0 C.R)).hasFDerivAt.comp_hasDerivAt 0 hY_line_d)
    rw [b_wc_r1 B Ystar c r] at hproj1_d
    have heq_deriv := hev_v.deriv_eq
    rw [(hvBar_d (b_cast C r)).deriv, hproj1_d.deriv] at heq_deriv
    exact heq_deriv
  have hdv_single : dv = dv B.i_last • Pi.single B.i_last (1 : ℝ) := by
    ext i
    by_cases hi : i.1 < p - 1
    · have heq : b_cast C ⟨i.1, hi⟩ = i := Fin.ext rfl
      have hne : i ≠ B.i_last := fun h ↦ by
        have := congrArg Fin.val h; dsimp [BoundsCtx.i_last] at this; omega
      rw [← heq, hdv_first ⟨i.1, hi⟩, heq, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hne, mul_zero]
    · have heq : i = B.i_last := Fin.ext (by dsimp [BoundsCtx.i_last]; have := C.two_le_p; omega)
      rw [heq, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  have hterm1_d := b_step3_term1 B Ystar c hgBar_d
  have hterm2_d := b_step3_term2 B Ystar c hstep2 hBBar_d hvBar_d hdv_single
  have htotal_d : HasDerivAt (fun s : ℝ ↦
        (∑ r : Fin (p - 1),
          B.S.gBar (bqFn C (Y_line s)) (b_cast C r) * (Y_line s) (b_idx_R_2 C r)) +
        B.vBarFn (Y_line s) ⬝ᵥ (B.S.BBar (bqFn C (Y_line s)) *ᵥ B.vBarFn (Y_line s)) +
        B.S.H0 (bqFn C (Y_line s)))
      (B.S.gBar (bqFn C Ystar) (b_cast C c)) 0 :=
    ((hterm1_d.fun_add hterm2_d).fun_add hH₀_d).congr_deriv (by ring)
  have hzero_ev : (fun s : ℝ ↦
        (∑ r : Fin (p - 1),
          B.S.gBar (bqFn C (Y_line s)) (b_cast C r) * (Y_line s) (b_idx_R_2 C r)) +
        B.vBarFn (Y_line s) ⬝ᵥ (B.S.BBar (bqFn C (Y_line s)) *ᵥ B.vBarFn (Y_line s)) +
        B.S.H0 (bqFn C (Y_line s))) =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [hball_ev] with s hs
    exact b_step3_eval_zero B hδ_ball hs
  exact htotal_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_ev)

/-- Upper derivative-order bound `R ≤ 4` (`main.tex:149`) for every minimally underactuated
configuration flat classical Lagrangian control system `C : ConfigFlatClassicalLC p`. -/
theorem ConfigFlatClassicalLC.R_le_four {p : ℕ} (C : ConfigFlatClassicalLC p) :
    C.R ≤ MultiIndex.const (p - 1) 4 := by
  by_contra hnot
  have hex5 : ∃ j : Fin (p - 1), 5 ≤ C.R j := by
    by_contra hle4
    apply hnot
    intro j
    have h4 : ¬ (5 ≤ C.R j) := fun h ↦ hle4 ⟨j, h⟩
    simp only [MultiIndex.const_apply]; omega
  have hne_fin : (Finset.univ : Finset (Fin (p - 1))).Nonempty :=
    ⟨⟨0, by have := C.two_le_p; omega⟩, Finset.mem_univ _⟩
  let K : ℕ := Finset.univ.sup fun j : Fin (p - 1) ↦ (C.R j - 2).toNat
  obtain ⟨j₀, _, hj₀_eq⟩ :=
    Finset.univ.exists_mem_eq_sup hne_fin fun j : Fin (p - 1) ↦ (C.R j - 2).toNat
  have hK3 : 3 ≤ K := by
    obtain ⟨j₅, hj₅⟩ := hex5
    have hle : (C.R j₅ - 2).toNat ≤ K :=
      Finset.le_sup (f := fun j : Fin (p - 1) ↦ (C.R j - 2).toNat) (Finset.mem_univ j₅)
    omega
  have hj₀_R : C.R j₀ = ((K + 2 : ℕ) : ℤ) := by
    have h := C.two_le_R j₀; simp only [MultiIndex.const_apply] at h; omega
  have hR_le_K2 : ∀ j : Fin (p - 1), C.R j ≤ ((K + 2 : ℕ) : ℤ) := fun j ↦ by
    have hle : (C.R j - 2).toNat ≤ K :=
      Finset.le_sup (f := fun j : Fin (p - 1) ↦ (C.R j - 2).toNat) (Finset.mem_univ j)
    have h := C.two_le_R j; simp only [MultiIndex.const_apply] at h; omega
  obtain ⟨T⟩ := exists_configStateTransform C
  let B : BoundsCtx C := ⟨K, j₀, hK3, hj₀_R, hR_le_K2, T, mkAdaptedAnnihilatorSetup C T⟩
  obtain ⟨Ystar, δ, hYstar, _, hδ_pos, hδ_ball⟩ := b_exists_Ystar_ball B
  have hstep1 := b_step1_gBar_last B hδ_ball (Metric.mem_ball_self hδ_pos)
  have hstep2 := b_step2_BBar_last B hδ_pos hδ_ball
  have hstep3 := b_step3_gBar_first B hδ_pos hδ_ball hstep2
  have hgBar_zero : B.S.gBar (bqFn C Ystar) = 0 := by
    ext i
    by_cases hi : i.1 < p - 1
    · have heq : b_cast C ⟨i.1, hi⟩ = i := Fin.ext rfl
      rw [← heq]; exact hstep3 ⟨i.1, hi⟩
    · have heq : i = B.i_last := Fin.ext (by dsimp [BoundsCtx.i_last]; have := C.two_le_p; omega)
      rw [heq]; exact hstep1
  have hJT_unit : IsUnit ((B.S.J (bqFn C Ystar))⁻¹)ᵀ := by
    have hdetJ : IsUnit (B.S.J (bqFn C Ystar)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (B.S.isUnit_J hYstar.2)
    have hmul : ((B.S.J (bqFn C Ystar))⁻¹)ᵀ * (B.S.J (bqFn C Ystar))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdetJ, Matrix.transpose_one]
    exact IsUnit.of_mul_eq_one _ hmul
  have hinj_JT : Function.Injective ((B.S.J (bqFn C Ystar))⁻¹)ᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hJT_unit
  have hMann : C.mech.metric (bqFn C Ystar) *ᵥ B.S.ann (bqFn C Ystar) = 0 :=
    hinj_JT (by rw [Matrix.mulVec_zero]; exact hgBar_zero)
  have hinj_M : Function.Injective (C.mech.metric (bqFn C Ystar)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (C.mech.isUnit_metric hYstar.2.1)
  have hann0 : B.S.ann (bqFn C Ystar) = 0 :=
    hinj_M (by rw [Matrix.mulVec_zero]; exact hMann)
  exact hYstar.2.2.1 (congrFun hann0 B.S.i₀)

end OrderBounds

end Papers.arxiv_2402_05023
