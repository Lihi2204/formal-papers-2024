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

public import Papers.arxiv_2402_05023.GeneralizedLagrangian

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fintype

/-!
# Theorem 5: Classification of Linearizing Multi-Indices for Generalized LC Systems

This module formalizes Theorem 5 of `arXiv:2402.05023`, proving under standard
Lean axioms that every linearizing multi-index `κ̃` admitting a smooth quasi-static generalized
state feedback around equilibrium belongs to either Case i) or Case ii), together with the
sharp rank equivalences in both cases.

## Main declarations

* **Linearizing multi-index forms and Jacobian submatrices**:
  `Papers.arxiv_2402_05023.IsKappaFormI`,
  `Papers.arxiv_2402_05023.IsKappaFormII`,
  `Papers.arxiv_2402_05023.permSubJac0`,
  `Papers.arxiv_2402_05023.permSubJac2`.
* **Theorem 5**:
  `Papers.arxiv_2402_05023.thm_5_jacobian_classification`,
  `Papers.arxiv_2402_05023.thm_5_necessity`,
  `Papers.arxiv_2402_05023.thm_5_case_i`,
  `Papers.arxiv_2402_05023.thm_5_case_ii`.

## Source correspondence

Corresponds to `main.tex`, Section 6, Theorem 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section Theorem5

/-- Multi-index form i): after permuting output components by `σ`,
`κ̃^{σ(j)} = 2` for `j ∈ {0, ..., p - k - 1}` and `0` otherwise. -/
def IsKappaFormI (p k : ℕ) (σ : Equiv.Perm (Fin (p - 1))) (κ : MultiIndex (p - 1)) : Prop :=
  ∀ j : Fin (p - 1), κ (σ j) = if j.1 < p - k then 2 else 0

lemma isKappaFormI_iff (p k : ℕ) (σ : Equiv.Perm (Fin (p - 1))) (κ : MultiIndex (p - 1)) :
    IsKappaFormI p k σ κ ↔ ∀ j : Fin (p - 1), κ (σ j) = if j.1 < p - k then 2 else 0 :=
  Iff.rfl

/-- Multi-index form ii): after permuting output components by `σ`,
`κ̃^{σ(j₀)} = 4` for one `j₀ ∈ {0, ..., p - k - 2}`, `κ̃^{σ(j)} = 2` for all other
`j ∈ {0, ..., p - k - 2}`, and `0` for `j ≥ p - k - 1`. -/
def IsKappaFormII (p k : ℕ) (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1))
    (κ : MultiIndex (p - 1)) : Prop :=
  ∀ j : Fin (p - 1),
    κ (σ j) = if j.1 = j₀.1 then 4 else if j.1 < p - k - 1 then 2 else 0

lemma isKappaFormII_iff (p k : ℕ) (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1))
    (κ : MultiIndex (p - 1)) :
    IsKappaFormII p k σ j₀ κ ↔
      ∀ j : Fin (p - 1),
        κ (σ j) = if j.1 = j₀.1 then 4 else if j.1 < p - k - 1 then 2 else 0 :=
  Iff.rfl

/-- Case i) `(p - k) × (p - k)` Jacobian submatrix `∂_{ȳ} F_{q̃}|_{y_s}`
consisting of the first `p - k` permuted columns of `∂_y F_{q̃}|_{y_s}`. -/
@[expose] noncomputable def permSubJac0 {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (σ : Equiv.Perm (Fin (p - 1))) : Matrix (Fin (p - k)) (Fin (p - k)) ℝ :=
  Matrix.of fun i j ↦
    jacFqTilde0 G i (σ ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩)

lemma permSubJac0_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (σ : Equiv.Perm (Fin (p - 1))) :
    permSubJac0 G σ = Matrix.of fun i j ↦
      jacFqTilde0 G i (σ ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩) :=
  rfl

@[simp] lemma permSubJac0_apply {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (σ : Equiv.Perm (Fin (p - 1))) (i j : Fin (p - k)) :
    permSubJac0 G σ i j =
      jacFqTilde0 G i (σ ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩) :=
  rfl

/-- Case ii) `(p - k) × (p - k)` Jacobian matrix
`(∂_{ȳ} F_{q̃}|_{y_s}, ∂_{ȳ^{j₀}_{[2]}} F_{q̃}|_{y_s})` combining the
first `p - k - 1` permuted columns of `∂_y F_{q̃}|_{y_s}` with the `j₀`-th permuted column of
`∂_{y_{[2]}} F_{q̃}|_{y_s}`. -/
@[expose] noncomputable def permSubJac2 {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)) :
    Matrix (Fin (p - k)) (Fin (p - k)) ℝ :=
  Matrix.of fun i j ↦
    if h : j.1 < p - k - 1 then
      jacFqTilde0 G i (σ ⟨j.1, by have := G.hkp; have := C.two_le_p; omega⟩)
    else
      jacFqTilde2 G i (σ ⟨j₀.1, by have := G.hkp; have := C.two_le_p; omega⟩)

lemma permSubJac2_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)) :
    permSubJac2 G σ j₀ = Matrix.of fun i j ↦
      if h : j.1 < p - k - 1 then
        jacFqTilde0 G i (σ ⟨j.1, by have := G.hkp; have := C.two_le_p; omega⟩)
      else
        jacFqTilde2 G i (σ ⟨j₀.1, by have := G.hkp; have := C.two_le_p; omega⟩) :=
  rfl

@[simp] lemma permSubJac2_apply {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)) (i j : Fin (p - k)) :
    permSubJac2 G σ j₀ i j =
      if h : j.1 < p - k - 1 then
        jacFqTilde0 G i (σ ⟨j.1, by have := G.hkp; have := C.two_le_p; omega⟩)
      else
        jacFqTilde2 G i (σ ⟨j₀.1, by have := G.hkp; have := C.two_le_p; omega⟩) :=
  rfl

private noncomputable def liftJetCLM {m : ℕ} (A B : MultiIndex m) :
    JetSpace 0 A →L[ℝ] JetSpace 0 B where
  toFun Y idx :=
    if h : (idx.2.1 : ℤ) ≤ A idx.1 then
      Y ⟨idx.1, ⟨idx.2.1, Nat.cast_nonneg _, h⟩⟩
    else 0
  map_add' _ _ := by ext idx; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext idx; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  cont := continuous_pi fun idx ↦ by
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

private lemma liftJetCLM_single {m : ℕ} (A B : MultiIndex m) (r : Fin m) (α : ℕ)
    (h0A : (0 : ℤ) ≤ α) (hαA : (α : ℤ) ≤ A r) :
    liftJetCLM A B (Pi.single ⟨r, ⟨α, h0A, hαA⟩⟩ (1 : ℝ)) =
      if hαB : (α : ℤ) ≤ B r then Pi.single ⟨r, ⟨α, Nat.cast_nonneg _, hαB⟩⟩ 1 else 0 := by
  ext ⟨r', ⟨β, h0', hβB⟩⟩
  dsimp only [liftJetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hβA hαB hαB
  · by_cases hidx : (⟨r', ⟨β, h0', hβA⟩⟩ : JetIdx 0 A) = ⟨r, ⟨α, h0A, hαA⟩⟩
    · cases hidx; rw [Pi.single_eq_same, Pi.single_eq_same]
    · have hne : (⟨r', ⟨β, h0', hβB⟩⟩ : JetIdx 0 B) ≠ ⟨r, ⟨α, Nat.cast_nonneg _, hαB⟩⟩ := by
        intro h; apply hidx; cases h; rfl
      rw [Pi.single_eq_of_ne hidx, Pi.single_eq_of_ne hne]
  · rw [Pi.single_eq_of_ne (M := fun _ : JetIdx 0 A ↦ ℝ) (fun h ↦ by
      have hr : r' = r := congrArg (Sigma.fst (α := Fin m)) h
      have hβα : β = α := congrArg (fun z : JetIdx 0 A ↦ z.2.1) h
      exact hαB (hr ▸ hβα ▸ hβB))]; rfl
  · rw [Pi.single_eq_of_ne]
    intro h
    have hr : r' = r := (Sigma.mk.inj_iff.mp h).1
    have hβα : β = α := congrArg (fun z : JetIdx 0 B ↦ z.2.1) h
    exact hβA (hr ▸ hβα ▸ hαA)
  · rfl

private lemma isUnit_iff_rank_eq_fin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    IsUnit A ↔ A.rank = N := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective A.mulVecLin ↔ _
  rw [LinearMap.injective_iff_surjective]
  change Function.Surjective A.mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]

private noncomputable def rawKappaJacobian {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ) :
    Matrix (Fin (2 * (p - k))) (JetIdx 0 (κ - MultiIndex.const (p - 1) 1)) ℝ :=
  AdjointSensitivity.coordJacobian (flatParamStateSlice G.flat hκ)
    (jetOfSeq 0 (κ - MultiIndex.const (p - 1) 1) G.flat.ySeq₀)

private lemma isUnit_genStateKappaJacobian_iff_mulVec_injective {p k : ℕ}
    {C : ConfigFlatClassicalLC p} {split : ActuationSplit p (p - 1) k}
    (G : GeneralizedLCSystem C split) {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ)) :
    IsUnit (genStateKappaJacobian G κ hκ hweight) ↔
      Function.Injective (rawKappaJacobian G hκ).mulVec := by
  let eIdx := Fintype.equivFinOfCardEq ((card_jetIdx_zero_sub_one_eq_iff hκ).mpr hweight)
  rw [genStateKappaJacobian_def, flatJacobianMatrix_def, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj v₁ v₂ heq
    have h1 := hinj (a₁ := fun i ↦ v₁ (eIdx.symm i)) (a₂ := fun i ↦ v₂ (eIdx.symm i)) (by
      ext row
      have hrow := congr_fun heq row
      simp only [Matrix.mulVec, dotProduct] at hrow
      change ∑ i, rawKappaJacobian G hκ row (eIdx.symm i) * v₁ (eIdx.symm i) =
        ∑ i, rawKappaJacobian G hκ row (eIdx.symm i) * v₂ (eIdx.symm i)
      rw [eIdx.symm.sum_comp (fun x ↦ rawKappaJacobian G hκ row x * v₁ x),
        eIdx.symm.sum_comp (fun x ↦ rawKappaJacobian G hκ row x * v₂ x)]
      exact hrow)
    ext idx; simpa using congr_fun h1 (eIdx idx)
  · intro hinj w₁ w₂ heq
    have h1 := hinj (a₁ := fun idx ↦ w₁ (eIdx idx)) (a₂ := fun idx ↦ w₂ (eIdx idx)) (by
      ext row
      have hrow := congr_fun heq row
      simp only [Matrix.mulVec, dotProduct] at hrow
      change ∑ idx, rawKappaJacobian G hκ row idx * w₁ (eIdx idx) =
        ∑ idx, rawKappaJacobian G hκ row idx * w₂ (eIdx idx)
      rw [← eIdx.symm.sum_comp (fun idx ↦ rawKappaJacobian G hκ row idx * w₁ (eIdx idx)),
        ← eIdx.symm.sum_comp (fun idx ↦ rawKappaJacobian G hκ row idx * w₂ (eIdx idx))]
      simp only [Equiv.apply_symm_apply]
      exact hrow)
    ext i; simpa using congr_fun h1 (eIdx.symm i)

private lemma jetIdx_lt_four {p : ℕ} {κ R : MultiIndex (p - 1)}
    (hκR : κ ≤ R) (hR4 : R ≤ MultiIndex.const (p - 1) 4)
    (idx : JetIdx 0 (κ - MultiIndex.const (p - 1) 1)) : idx.2.1 < 4 := by
  have h1 := idx.2.2.2
  have h2 : κ idx.1 ≤ R idx.1 := Pi.le_def.mp hκR idx.1
  have h3 : R idx.1 ≤ MultiIndex.const (p - 1) 4 idx.1 := Pi.le_def.mp hR4 idx.1
  simp only [Pi.sub_apply, MultiIndex.const_apply] at h1 h3; omega

private lemma rawKappaJacobian_eq_block {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (row : Fin (2 * (p - k))) (idx : JetIdx 0 (κ - MultiIndex.const (p - 1) 1)) :
    rawKappaJacobian G hκ row idx =
      genStateEqBlockMatrix G row (⟨idx.2.1, jetIdx_lt_four hκR G.R_le_four idx⟩, idx.1) := by
  have hblk := congr_fun (congr_fun (genState_eq_jacobian_block_structure G) row)
    (⟨idx.2.1, jetIdx_lt_four hκR G.R_le_four idx⟩, idx.1)
  have hαR : (idx.2.1 : ℤ) ≤ (G.flat.R - MultiIndex.const (p - 1) 1) idx.1 := by
    have h1 := idx.2.2.2; have h2 : κ idx.1 ≤ G.flat.R idx.1 := Pi.le_def.mp hκR idx.1
    simp only [Pi.sub_apply, MultiIndex.const_apply] at h1 ⊢; omega
  simp only [genStateEqJacobian_def, Matrix.of_apply, hαR, ↓reduceDIte] at hblk
  rw [← hblk]
  dsimp only [rawKappaJacobian]
  rw [AdjointSensitivity.coordJacobian_apply, AdjointSensitivity.coordJacobian_apply]
  simp only [flatParamStateSlice_def]
  have hZ₀ : jetOfSeq 0 (κ - MultiIndex.const (p - 1) 1) G.flat.ySeq₀ =
      eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys := by rw [G.ys_eq]; rfl
  rw [hZ₀]
  have hκ1 : κ - MultiIndex.const (p - 1) 1 ≤ G.flat.R - MultiIndex.const (p - 1) 1 := by
    intro r; have h : κ r ≤ G.flat.R r := Pi.le_def.mp hκR r
    simp only [Pi.sub_apply, MultiIndex.const_apply]; omega
  let Y₀ := eqJet 0 (G.flat.R - MultiIndex.const (p - 1) 1) C.ys
  let ψ_sp : JetSpace 0 (κ - MultiIndex.const (p - 1) 1) →
      JetSpace 0 (G.flat.R - MultiIndex.const (p - 1) 1) :=
    fun Z ↦ jetSplice hκ (G.flat.R - MultiIndex.const (p - 1) 1) Z
      (jetOfSeq 0 ((G.flat.R - MultiIndex.const (p - 1) 1) - κ) (shiftedSeq κ G.flat.ySeq₀))
  have hψ₀ : ψ_sp (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys) = Y₀ := by
    ext ⟨r', ⟨β, h0', hβ⟩⟩
    dsimp only [ψ_sp, Y₀]
    rw [jetSplice_def]; dsimp only
    split_ifs with hlt
    · rw [eqJet_apply (hαA := h0') (hαB := by
          simp only [Pi.zero_apply, Pi.sub_apply, MultiIndex.const_apply] at *; omega),
        eqJet_apply (hαA := h0') (hαB := hβ)]
    · rw [jetOfSeq_apply (hαA := by simp only [Pi.zero_apply] at *; omega)
          (hαB := by simp only [Pi.zero_apply, Pi.sub_apply, MultiIndex.const_apply] at *; omega),
        shiftedSeq_apply, G.ys_eq, eqSeq_apply, eqJet_apply (hαA := h0') (hαB := hβ)]
      have hk_nonneg : (0 : ℤ) ≤ κ r' := hκ r'
      congr 1; rw [Nat.sub_add_cancel (Int.ofNat_le.mp (by omega))]
  have hψ_aff : ∀ Z, ψ_sp Z = Y₀ + liftJetCLM (κ - MultiIndex.const (p - 1) 1)
      (G.flat.R - MultiIndex.const (p - 1) 1)
      (Z - eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys) := by
    intro Z
    ext ⟨r', ⟨β, h0', hβ⟩⟩
    dsimp only [ψ_sp, Y₀, liftJetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
    rw [jetSplice_def]; dsimp only
    split_ifs with hlt hle
    · rw [eqJet_apply (hαA := h0') (hαB := hβ)]
      change Z ⟨r', ⟨β, h0', hle⟩⟩ =
        (if β = 0 then C.ys r' else 0) + (Z ⟨r', ⟨β, h0', hle⟩⟩ - (if β = 0 then C.ys r' else 0))
      ring
    · exfalso; simp only [Pi.zero_apply, MultiIndex.const_apply] at *; omega
    · exfalso; simp only [Pi.zero_apply, MultiIndex.const_apply] at *; omega
    · rw [eqJet_apply (hαA := h0') (hαB := hβ)]
      change shiftedSeq κ G.flat.ySeq₀ (β - (κ r').toNat) r' = (if β = 0 then C.ys r' else 0) + 0
      rw [shiftedSeq_apply, G.ys_eq, eqSeq_apply, add_zero]
      have hk_nonneg : (0 : ℤ) ≤ κ r' := hκ r'
      congr 1; rw [Nat.sub_add_cancel (Int.ofNat_le.mp (by omega))]
  have hψ_fderiv : HasFDerivAt ψ_sp
      (liftJetCLM (κ - MultiIndex.const (p - 1) 1) (G.flat.R - MultiIndex.const (p - 1) 1))
      (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys) := by
    have hsub : HasFDerivAt
        (fun Z ↦ Z - eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys)
        (ContinuousLinearMap.id ℝ (JetSpace 0 (κ - MultiIndex.const (p - 1) 1)))
        (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys) :=
      (hasFDerivAt_id (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys)).sub_const
        (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys)
    have h1 : HasFDerivAt
        (fun Z ↦ liftJetCLM (κ - MultiIndex.const (p - 1) 1)
          (G.flat.R - MultiIndex.const (p - 1) 1)
          (Z - eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys))
        ((liftJetCLM (κ - MultiIndex.const (p - 1) 1)
          (G.flat.R - MultiIndex.const (p - 1) 1)).comp
          (ContinuousLinearMap.id ℝ (JetSpace 0 (κ - MultiIndex.const (p - 1) 1))))
        (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys) :=
      ((liftJetCLM (κ - MultiIndex.const (p - 1) 1)
        (G.flat.R - MultiIndex.const (p - 1) 1)).hasFDerivAt).comp
        (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys) hsub
    have h2 := h1.const_add Y₀
    rw [funext hψ_aff]
    convert h2 using 2
    ext v; simp
  have hps_diff : DifferentiableAt ℝ G.flat.paramState Y₀ := by
    have h := G.flat.smooth_paramState.differentiableAt (by decide)
    rw [G.ys_eq] at h
    exact h
  have hc := fderiv_comp (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys)
    (by rw [hψ₀]; exact differentiableAt_pi.mp hps_diff row) hψ_fderiv.differentiableAt
  change (fderiv ℝ ((fun z' ↦ G.flat.paramState z' row) ∘ ψ_sp)
    (eqJet 0 (κ - MultiIndex.const (p - 1) 1) C.ys)) (Pi.single idx 1) = _
  rw [hc, ContinuousLinearMap.comp_apply, hψ_fderiv.fderiv, hψ₀, liftJetCLM_single]
  · rw [dite_eq_left hαR]
  · exact idx.2.2.1
  · exact idx.2.2.2

private abbrev EvenIdx {m : ℕ} (κ : MultiIndex m) :=
  { idx : JetIdx 0 (κ - MultiIndex.const m 1) // Even idx.2.1 }

private abbrev OddIdx {m : ℕ} (κ : MultiIndex m) :=
  { idx : JetIdx 0 (κ - MultiIndex.const m 1) // ¬Even idx.2.1 }

private noncomputable def evenTopMatrix {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) : Matrix (Fin (p - k)) (EvenIdx κ) ℝ :=
  Matrix.of fun i c ↦
    if c.1.2.1 = 0 then jacFqTilde0 G i c.1.1
    else if c.1.2.1 = 2 then jacFqTilde2 G i c.1.1
    else 0

private noncomputable def oddBotMatrix {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) : Matrix (Fin (p - k)) (OddIdx κ) ℝ :=
  Matrix.of fun i c ↦
    if c.1.2.1 = 1 then jacFqTilde0 G i c.1.1
    else if c.1.2.1 = 3 then jacFqTilde2 G i c.1.1
    else 0

private lemma rawKappaJacobian_mulVec_injective_iff {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R) :
    Function.Injective (rawKappaJacobian G hκ).mulVec ↔
      Function.Injective (evenTopMatrix G κ).mulVec ∧
      Function.Injective (oddBotMatrix G κ).mulVec := by
  have h1 : ∀ (v : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) → ℝ) (i : Fin (p - k)),
      (rawKappaJacobian G hκ *ᵥ v) (Fin.castLT i (by have := G.hkp; have := C.two_le_p; omega)) =
        (evenTopMatrix G κ *ᵥ fun c : EvenIdx κ ↦ v c.1) i := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, rawKappaJacobian_eq_block G hκ hκR,
      genStateEqBlockMatrix_def, Matrix.of_apply, evenTopMatrix]
    have hlt : i.1 < p - k := i.2
    simp only [Fin.val_castLT, hlt, ↓reduceDIte]
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun idx : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) ↦ Even idx.2.1)
      (by intro x; simp) (fun idx ↦
        (if idx.2.1 = 0 then jacFqTilde0 G i idx.1
         else if idx.2.1 = 2 then jacFqTilde2 G i idx.1 else 0) * v idx)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have h0 : idx.2.1 ≠ 0 := fun h ↦ by rw [h] at hnot; exact hnot Even.zero
    have h2 : idx.2.1 ≠ 2 := fun h ↦ by rw [h] at hnot; exact hnot (by simp)
    simp only [h0, h2, ↓reduceIte, zero_mul]
  have h2 : ∀ (v : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) → ℝ) (i : Fin (p - k)),
      (rawKappaJacobian G hκ *ᵥ v)
          ⟨(p - k) + i.1, by have := G.hkp; have := C.two_le_p; omega⟩ =
        (oddBotMatrix G κ *ᵥ fun c : OddIdx κ ↦ v c.1) i := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, rawKappaJacobian_eq_block G hκ hκR,
      genStateEqBlockMatrix_def, Matrix.of_apply, oddBotMatrix]
    have hnotlt : ¬((p - k) + i.1 < p - k) := by omega
    have hsub : (p - k) + i.1 - (p - k) = i.1 := by omega
    simp only [hnotlt, ↓reduceDIte, hsub]
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun idx : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) ↦ ¬Even idx.2.1)
      (by intro x; simp) (fun idx ↦
        (if idx.2.1 = 1 then jacFqTilde0 G i idx.1
         else if idx.2.1 = 3 then jacFqTilde2 G i idx.1 else 0) * v idx)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    have h1' : idx.2.1 ≠ 1 := fun h ↦ by rw [h] at hnot; exact Nat.not_even_one hnot
    have h3' : idx.2.1 ≠ 3 := fun h ↦ by rw [h] at hnot; exact (by decide : ¬Even 3) hnot
    simp [h1', h3']
  constructor
  · intro hinj
    constructor
    · intro ve₁ ve₂ heq
      let v₁ : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) → ℝ :=
        fun idx ↦ if h : Even idx.2.1 then ve₁ ⟨idx, h⟩ else 0
      let v₂ : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) → ℝ :=
        fun idx ↦ if h : Even idx.2.1 then ve₂ ⟨idx, h⟩ else 0
      have hv : v₁ = v₂ := hinj (by
        ext row
        by_cases hr : row.1 < p - k
        · have hrow :
              row = Fin.castLT ⟨row.1, hr⟩ (by have := G.hkp; have := C.two_le_p; omega) := by
            ext; rfl
          rw [hrow, h1, h1]
          have hv1 : (fun c : EvenIdx κ ↦ v₁ c.1) = ve₁ :=
            funext fun c ↦ by simp [v₁, c.2]
          have hv2 : (fun c : EvenIdx κ ↦ v₂ c.1) = ve₂ :=
            funext fun c ↦ by simp [v₂, c.2]
          rw [hv1, hv2]
          exact congr_fun heq ⟨row.1, hr⟩
        · let i : Fin (p - k) :=
            ⟨row.1 - (p - k), by have := row.2; have := G.hkp; have := C.two_le_p; omega⟩
          have hrow : row = ⟨p - k + i.1, by have := row.2; omega⟩ := by
            ext; dsimp only [i]; omega
          rw [hrow, h2, h2]
          congr 1; ext ⟨idx, hodd⟩; simp [v₁, v₂, hodd])
      ext ⟨idx, hev⟩
      simpa [v₁, v₂, hev] using congr_fun hv idx
    · intro vo₁ vo₂ heq
      let v₁ : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) → ℝ :=
        fun idx ↦ if h : Even idx.2.1 then 0 else vo₁ ⟨idx, h⟩
      let v₂ : JetIdx 0 (κ - MultiIndex.const (p - 1) 1) → ℝ :=
        fun idx ↦ if h : Even idx.2.1 then 0 else vo₂ ⟨idx, h⟩
      have hv : v₁ = v₂ := hinj (by
        ext row
        by_cases hr : row.1 < p - k
        · have hrow :
              row = Fin.castLT ⟨row.1, hr⟩ (by have := G.hkp; have := C.two_le_p; omega) := by
            ext; rfl
          rw [hrow, h1, h1]
          congr 1; ext ⟨idx, hev⟩; simp [v₁, v₂, hev]
        · let i : Fin (p - k) :=
            ⟨row.1 - (p - k), by have := row.2; have := G.hkp; have := C.two_le_p; omega⟩
          have hrow : row = ⟨p - k + i.1, by have := row.2; omega⟩ := by
            ext; dsimp only [i]; omega
          rw [hrow, h2, h2]
          have hv1 : (fun c : OddIdx κ ↦ v₁ c.1) = vo₁ :=
            funext fun c ↦ by simp [v₁, c.2]
          have hv2 : (fun c : OddIdx κ ↦ v₂ c.1) = vo₂ :=
            funext fun c ↦ by simp [v₂, c.2]
          rw [hv1, hv2]
          exact congr_fun heq i)
      ext ⟨idx, hodd⟩
      simpa [v₁, v₂, hodd] using congr_fun hv idx
  · rintro ⟨hinjE, hinjO⟩ v₁ v₂ heq
    have hE : (fun c : EvenIdx κ ↦ v₁ c.1) = (fun c : EvenIdx κ ↦ v₂ c.1) :=
      hinjE (by ext i; rw [← h1, ← h1]; exact congr_fun heq _)
    have hO : (fun c : OddIdx κ ↦ v₁ c.1) = (fun c : OddIdx κ ↦ v₂ c.1) :=
      hinjO (by ext i; rw [← h2, ← h2]; exact congr_fun heq _)
    ext idx
    by_cases hev : Even idx.2.1
    · exact congr_fun hE ⟨idx, hev⟩
    · exact congr_fun hO ⟨idx, hev⟩

private def isEvenNat (n : ℕ) : Bool := n % 2 == 0

private lemma isEvenNat_iff (n : ℕ) : isEvenNat n = true ↔ Even n := by
  simp [isEvenNat, Nat.even_iff]

private lemma card_evenIdx_oddIdx {m : ℕ} {κ : MultiIndex m}
    (hκ : 0 ≤ κ) (hκ4 : κ ≤ MultiIndex.const m 4) :
    Fintype.card (EvenIdx κ) = ∑ r : Fin m, ((κ r).toNat + 1) / 2 ∧
    Fintype.card (OddIdx κ) = ∑ r : Fin m, (κ r).toNat / 2 := by
  have h1 : EvenIdx κ ≃ Σ r : Fin m, { α : Fin (κ r).toNat // isEvenNat α.1 = true } :=
    { toFun := fun ⟨⟨r, ⟨α, h0, hα⟩⟩, hev⟩ ↦ ⟨r, ⟨⟨α, by
        have hkr := hκ r; simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega⟩,
        (isEvenNat_iff α).mpr hev⟩⟩
      invFun := fun ⟨r, ⟨α, hev⟩⟩ ↦ ⟨⟨r, ⟨α.1, Nat.cast_nonneg _, by
        have hkr := hκ r; have hlt := α.2
        simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩,
        (isEvenNat_iff α.1).mp hev⟩
      left_inv := fun ⟨⟨_, ⟨_, _, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  have h2 : OddIdx κ ≃ Σ r : Fin m, { α : Fin (κ r).toNat // isEvenNat α.1 = false } :=
    { toFun := fun ⟨⟨r, ⟨α, h0, hα⟩⟩, hodd⟩ ↦ ⟨r, ⟨⟨α, by
        have hkr := hκ r; simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega⟩,
        Bool.eq_false_iff.mpr fun h ↦ hodd ((isEvenNat_iff α).mp h)⟩⟩
      invFun := fun ⟨r, ⟨α, hodd⟩⟩ ↦ ⟨⟨r, ⟨α.1, Nat.cast_nonneg _, by
        have hkr := hκ r; have hlt := α.2
        simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩,
        fun hev ↦ by rw [(isEvenNat_iff α.1).mpr hev] at hodd; exact Bool.false_ne_true hodd.symm⟩
      left_inv := fun ⟨⟨_, ⟨_, _, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  constructor
  · rw [Fintype.card_congr h1, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr0 := hκ r; have hr4 := hκ4 r; simp only [MultiIndex.const_apply] at hr4
    have hle : (κ r).toNat ≤ 4 := by omega
    interval_cases h : (κ r).toNat <;> decide
  · rw [Fintype.card_congr h2, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr0 := hκ r; have hr4 := hκ4 r; simp only [MultiIndex.const_apply] at hr4
    have hle : (κ r).toNat ≤ 4 := by omega
    interval_cases h : (κ r).toNat <;> decide

private lemma kappa_entries_even_of_injective {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ) (hκ4 : κ ≤ MultiIndex.const (p - 1) 4)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ))
    (hinjE : Function.Injective (evenTopMatrix G κ).mulVec)
    (hinjO : Function.Injective (oddBotMatrix G κ).mulVec) :
    ∀ r : Fin (p - 1), κ r = 0 ∨ κ r = 2 ∨ κ r = 4 := by
  have hcardE : Fintype.card (EvenIdx κ) ≤ p - k := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (evenTopMatrix G κ).mulVecLin) hinjE
    simpa [Module.finrank_pi] using h
  have hcardO : Fintype.card (OddIdx κ) ≤ p - k := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (f := (oddBotMatrix G κ).mulVecLin) hinjO
    simpa [Module.finrank_pi] using h
  obtain ⟨hsumE, hsumO⟩ := card_evenIdx_oddIdx hκ hκ4
  rw [hsumE] at hcardE
  rw [hsumO] at hcardO
  have hw : ∑ r : Fin (p - 1), (κ r).toNat = 2 * (p - k) := by
    have hw' : ((∑ r : Fin (p - 1), (κ r).toNat : ℕ) : ℤ) = ((2 * (p - k) : ℕ) : ℤ) := by
      push_cast
      calc ∑ r : Fin (p - 1), ((κ r).toNat : ℤ) = ∑ r : Fin (p - 1), κ r :=
            Finset.sum_congr rfl fun r _ ↦ Int.toNat_of_nonneg (hκ r)
        _ = MultiIndex.weight κ := rfl
        _ = ((2 * (p - k) : ℕ) : ℤ) := hweight
    exact Nat.cast_injective hw'
  have hsum_split :
      (∑ r : Fin (p - 1), ((κ r).toNat + 1) / 2) + (∑ r : Fin (p - 1), (κ r).toNat / 2) =
        2 * (p - k) := by
    rw [← Finset.sum_add_distrib, ← hw]
    refine Finset.sum_congr rfl fun r _ ↦ by omega
  have hdiff_zero : ∑ r : Fin (p - 1), (((κ r).toNat + 1) / 2 - (κ r).toNat / 2) = 0 := by
    rw [Finset.sum_tsub_distrib (s := Finset.univ)
      (f := fun r ↦ ((κ r).toNat + 1) / 2) (g := fun r ↦ (κ r).toNat / 2)
      (fun r _ ↦ Nat.div_le_div_right (Nat.le_succ _))]
    omega
  rw [Finset.sum_eq_zero_iff] at hdiff_zero
  intro r
  have hr := hdiff_zero r (Finset.mem_univ r)
  have hr0 := hκ r; have hr4 := hκ4 r; simp only [MultiIndex.const_apply] at hr4
  have hle : (κ r).toNat ≤ 4 := by omega
  interval_cases h : (κ r).toNat <;> simp_all <;> omega

private lemma at_most_one_four_of_injective {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)}
    (hinjE : Function.Injective (evenTopMatrix G κ).mulVec) :
    (Finset.univ.filter fun r : Fin (p - 1) ↦ κ r = 4).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
  let c₁ : EvenIdx κ := ⟨⟨r₁, ⟨2, by simp, by
    simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩, by simp⟩
  let c₂ : EvenIdx κ := ⟨⟨r₂, ⟨2, by simp, by
    simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩, by simp⟩
  have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg (fun z ↦ z.1.1) h)
  let M2 : Matrix (Fin (p - k)) (Fin 2) ℝ :=
    Matrix.of fun i b ↦ jacFqTilde2 G i (if b = 0 then r₁ else r₂)
  have hM2_rank : M2.rank ≤ 1 := by
    have hsub : M2 = (jacFqTilde2 G).submatrix id (fun b : Fin 2 ↦ if b = 0 then r₁ else r₂) :=
      rfl
    rw [hsub]
    exact (Matrix.rank_submatrix_le _ _ _).trans (gen_rank_FqTilde2_le_one G)
  have hnot_inj : ¬Function.Injective M2.mulVec := by
    intro h
    have hfr : M2.rank = 2 := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj (f := M2.mulVecLin) h,
        Module.finrank_pi, Fintype.card_fin]
    omega
  rw [Function.not_injective_iff] at hnot_inj
  obtain ⟨u₁, u₂, hu_eq, hu_ne⟩ := hnot_inj
  let u : Fin 2 → ℝ := u₁ - u₂
  have hu0 : M2 *ᵥ u = 0 := by simp [u, Matrix.mulVec_sub, hu_eq]
  have hu_nz : u ≠ 0 := sub_ne_zero.mpr hu_ne
  let ve : EvenIdx κ → ℝ := fun c ↦ if c = c₁ then u 0 else if c = c₂ then u 1 else 0
  have hve0 : evenTopMatrix G κ *ᵥ ve = 0 := by
    ext i
    have hi := congr_fun hu0 i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M2, Matrix.of_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, Pi.zero_apply] at hi ⊢
    rw [Finset.sum_eq_add (f := fun c ↦ evenTopMatrix G κ i c * ve c) c₁ c₂ hc_ne
      (fun c _ h1 ↦ by simp [ve, h1.1, h1.2])
      (fun h ↦ (h (Finset.mem_univ c₁)).elim) (fun h ↦ (h (Finset.mem_univ c₂)).elim)]
    simp only [ve, c₁, c₂, ↓reduceIte, hc_ne.symm, evenTopMatrix, Matrix.of_apply]
    simpa using hi
  have hve_eq := hinjE (hve0.trans (Matrix.mulVec_zero _).symm)
  apply hu_nz
  ext b; fin_cases b
  · have h0 := congr_fun hve_eq c₁; simp only [ve, ↓reduceIte, Pi.zero_apply] at h0; exact h0
  · have h1 := congr_fun hve_eq c₂
    simp only [ve, ↓reduceIte, hc_ne.symm, Pi.zero_apply] at h1; exact h1

private lemma perm_from_two_disjoint {N a : ℕ} (ha : a ≤ N)
    (S₁ S₂ : Finset (Fin N)) (hdisj : Disjoint S₁ S₂)
    (hc₁ : S₁.card = a) (hc₂ : S₂.card = N - a) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ j : Fin N, j.1 < a → σ j ∈ S₁) ∧
      (∀ j : Fin N, a ≤ j.1 → σ j ∈ S₂) := by
  let P : Fin N → Prop := fun j ↦ j.1 < a
  let Q : Fin N → Prop := fun r ↦ r ∈ S₁
  have hcardP : Fintype.card { j : Fin N // P j } = a := by
    have e : { j : Fin N // P j } ≃ Fin a :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, hj⟩
        invFun := fun ⟨n, hn⟩ ↦ ⟨⟨n, by omega⟩, hn⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcardQ : Fintype.card { r : Fin N // Q r } = a := by rw [Fintype.card_coe, hc₁]
  let e : { j : Fin N // P j } ≃ { r : Fin N // Q r } :=
    Fintype.equivOfCardEq (hcardP.trans hcardQ.symm)
  let σ : Equiv.Perm (Fin N) := e.extendSubtype
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hc₁, hc₂, Fintype.card_fin]; omega
  refine ⟨σ, fun j hj ↦ Equiv.extendSubtype_mem e j hj, fun j hj ↦ ?_⟩
  have hnotQ : ¬Q (σ j) := Equiv.extendSubtype_not_mem e j (by dsimp only [P]; omega)
  have hmem : σ j ∈ S₁ ∪ S₂ := huniv ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact (hnotQ h1).elim
  · exact h2

private lemma jetIdx_ext {m : ℕ} {A B : MultiIndex m} {x y : JetIdx A B}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨r₁, ⟨α₁, hα₁⟩⟩; rcases y with ⟨r₂, ⟨α₂, hα₂⟩⟩
  dsimp only at h1 h2; subst h1; subst h2; rfl

private lemma formI_isUnit_iff {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ))
    {σ : Equiv.Perm (Fin (p - 1))} (hI : IsKappaFormI p k σ κ) :
    IsUnit (genStateKappaJacobian G κ hκ hweight) ↔ (permSubJac0 G σ).rank = p - k := by
  rw [isUnit_genStateKappaJacobian_iff_mulVec_injective G hκ hweight,
    rawKappaJacobian_mulVec_injective_iff G hκ hκR, ← isUnit_iff_rank_eq_fin,
    ← Matrix.mulVec_injective_iff_isUnit]
  let eE : Fin (p - k) ≃ EvenIdx κ :=
    { toFun := fun j ↦
        let r := σ ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩
        have hκr : κ r = 2 := by
          have h := hI ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩
          simpa [r, j.2] using h
        ⟨⟨r, ⟨0, le_rfl, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩, Even.zero⟩
      invFun := fun ⟨⟨r, ⟨α, h0, hα⟩⟩, hev⟩ ↦
        have hlt : (σ.symm r).1 < p - k := by
          by_contra hge
          have h := hI (σ.symm r)
          simp only [Equiv.apply_symm_apply, hge, ↓reduceIte] at h
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
        ⟨(σ.symm r).1, hlt⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun ⟨⟨r, ⟨α, h0, hα⟩⟩, hev⟩ ↦ by
        have hlt : (σ.symm r).1 < p - k := by
          by_contra hge
          have h := hI (σ.symm r)
          simp only [Equiv.apply_symm_apply, hge, ↓reduceIte] at h
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
        have hκr : κ r = 2 := by
          have h := hI (σ.symm r); simp only [Equiv.apply_symm_apply, hlt, ↓reduceIte] at h; exact h
        have hα0 : α = 0 := by
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hα
          rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
          · rfl
          · exfalso; dsimp only at hev; obtain ⟨t, ht⟩ := hev; omega
        subst hα0; exact Subtype.ext (jetIdx_ext (by simp) rfl) }
  let eO : Fin (p - k) ≃ OddIdx κ :=
    { toFun := fun j ↦
        let r := σ ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩
        have hκr : κ r = 2 := by
          have h := hI ⟨j.1, by have := j.2; have := G.hk1; have := C.two_le_p; omega⟩
          simpa [r, j.2] using h
        ⟨⟨r, ⟨1, by simp, by simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩,
          Nat.not_even_one⟩
      invFun := fun ⟨⟨r, ⟨α, h0, hα⟩⟩, hodd⟩ ↦
        have hlt : (σ.symm r).1 < p - k := by
          by_contra hge
          have h := hI (σ.symm r)
          simp only [Equiv.apply_symm_apply, hge, ↓reduceIte] at h
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
        ⟨(σ.symm r).1, hlt⟩
      left_inv := fun j ↦ by ext; simp
      right_inv := fun ⟨⟨r, ⟨α, h0, hα⟩⟩, hodd⟩ ↦ by
        have hlt : (σ.symm r).1 < p - k := by
          by_contra hge
          have h := hI (σ.symm r)
          simp only [Equiv.apply_symm_apply, hge, ↓reduceIte] at h
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega
        have hκr : κ r = 2 := by
          have h := hI (σ.symm r); simp only [Equiv.apply_symm_apply, hlt, ↓reduceIte] at h; exact h
        have hα1 : α = 1 := by
          simp only [Pi.sub_apply, MultiIndex.const_apply] at hα
          rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
          · exfalso; dsimp only at hodd; exact hodd Even.zero
          · rfl
        subst hα1; exact Subtype.ext (jetIdx_ext (by simp) rfl) }
  have hE_eq : ∀ (v : EvenIdx κ → ℝ) (i : Fin (p - k)),
      (evenTopMatrix G κ *ᵥ v) i = (permSubJac0 G σ *ᵥ fun j ↦ v (eE j)) i := by
    intro v i; simp only [Matrix.mulVec, dotProduct]
    rw [← eE.sum_comp (fun c : EvenIdx κ ↦ evenTopMatrix G κ i c * v c)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [evenTopMatrix, permSubJac0, eE, Matrix.of_apply]
  have hO_eq : ∀ (v : OddIdx κ → ℝ) (i : Fin (p - k)),
      (oddBotMatrix G κ *ᵥ v) i = (permSubJac0 G σ *ᵥ fun j ↦ v (eO j)) i := by
    intro v i; simp only [Matrix.mulVec, dotProduct]
    rw [← eO.sum_comp (fun c : OddIdx κ ↦ oddBotMatrix G κ i c * v c)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [oddBotMatrix, permSubJac0, eO, Matrix.of_apply]
  have hiffE : Function.Injective (evenTopMatrix G κ).mulVec ↔
      Function.Injective (permSubJac0 G σ).mulVec := by
    constructor
    · intro hinj w₁ w₂ heq
      have h1 := hinj (a₁ := fun c ↦ w₁ (eE.symm c)) (a₂ := fun c ↦ w₂ (eE.symm c)) (by
        ext i; rw [hE_eq, hE_eq]; simpa using congr_fun heq i)
      ext j; simpa using congr_fun h1 (eE j)
    · intro hinj v₁ v₂ heq
      have h1 := hinj (a₁ := fun j ↦ v₁ (eE j)) (a₂ := fun j ↦ v₂ (eE j)) (by
        ext i; rw [← hE_eq, ← hE_eq]; exact congr_fun heq i)
      ext c; simpa using congr_fun h1 (eE.symm c)
  have hiffO : Function.Injective (oddBotMatrix G κ).mulVec ↔
      Function.Injective (permSubJac0 G σ).mulVec := by
    constructor
    · intro hinj w₁ w₂ heq
      have h1 := hinj (a₁ := fun c ↦ w₁ (eO.symm c)) (a₂ := fun c ↦ w₂ (eO.symm c)) (by
        ext i; rw [hO_eq, hO_eq]; simpa using congr_fun heq i)
      ext j; simpa using congr_fun h1 (eO j)
    · intro hinj v₁ v₂ heq
      have h1 := hinj (a₁ := fun j ↦ v₁ (eO j)) (a₂ := fun j ↦ v₂ (eO j)) (by
        ext i; rw [← hO_eq, ← hO_eq]; exact congr_fun heq i)
      ext c; simpa using congr_fun h1 (eO.symm c)
  rw [hiffE, hiffO, and_self]

private lemma formII_symm_lt {p k : ℕ} {κ : MultiIndex (p - 1)}
    {σ : Equiv.Perm (Fin (p - 1))} {j₀ : Fin (p - k - 1)}
    (hII : IsKappaFormII p k σ j₀ κ) {r : Fin (p - 1)} {α : ℕ}
    (hα : (α : ℤ) ≤ (κ - MultiIndex.const (p - 1) 1) r) :
    (σ.symm r).1 < p - k - 1 := by
  by_contra hge
  have h := hII (σ.symm r)
  have hne : (σ.symm r).1 ≠ j₀.1 := by have := j₀.2; omega
  simp only [Equiv.apply_symm_apply, hne, hge, ↓reduceIte] at h
  simp only [Pi.sub_apply, MultiIndex.const_apply] at hα; omega

private def formIIEvenEquiv {p k : ℕ} {κ : MultiIndex (p - 1)}
    (_hkp : k ≤ p - 1) {σ : Equiv.Perm (Fin (p - 1))} {j₀ : Fin (p - k - 1)}
    (hII : IsKappaFormII p k σ j₀ κ) : Fin (p - k) ≃ EvenIdx κ where
  toFun j :=
    if hj : j.1 < p - k - 1 then
      ⟨⟨σ ⟨j.1, by have := j.2; omega⟩,
        ⟨0, le_rfl, by
          have h := hII ⟨j.1, by have := j.2; omega⟩
          simp only [Pi.sub_apply, MultiIndex.const_apply] at h ⊢
          split_ifs at h <;> omega⟩⟩, Even.zero⟩
    else
      ⟨⟨σ ⟨j₀.1, by have := j₀.2; omega⟩,
        ⟨2, by simp, by
          have h := hII ⟨j₀.1, by have := j₀.2; omega⟩
          simp only [eq_self, ↓reduceIte, Pi.sub_apply, MultiIndex.const_apply] at h ⊢; omega⟩⟩,
        (by decide : Even 2)⟩
  invFun := fun ⟨⟨r, ⟨α, _, hα⟩⟩, _⟩ ↦
    have hlt := formII_symm_lt hII hα
    if α = 0 then ⟨(σ.symm r).1, by omega⟩ else ⟨p - k - 1, by omega⟩
  left_inv j := by
    dsimp only
    by_cases hj : j.1 < p - k - 1
    · rw [dite_eq_left hj]; simp only [↓reduceIte, Equiv.symm_apply_apply, Fin.eta]
    · rw [dite_eq_right hj]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      ext; dsimp only; have := j.2; omega
  right_inv := fun ⟨⟨r, ⟨α, _, hα⟩⟩, hev⟩ ↦ by
    have hlt := formII_symm_lt hII hα
    have hκr_le : κ r ≤ 4 := by
      have h := hII (σ.symm r); rw [Equiv.apply_symm_apply] at h; split_ifs at h <;> omega
    have hα' := hα; simp only [Pi.sub_apply, MultiIndex.const_apply] at hα'
    have hα02 : α = 0 ∨ α = 2 := by
      rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso; dsimp only at hev; obtain ⟨t, ht⟩ := hev; omega
      · exact Or.inr rfl
      · exfalso; dsimp only at hev; obtain ⟨t, ht⟩ := hev; omega
    rcases hα02 with rfl | rfl
    · dsimp only; simp only [↓reduceIte]; rw [dite_eq_left hlt]
      exact Subtype.ext (jetIdx_ext (by simp) rfl)
    · have hj₀_eq : (σ.symm r).1 = j₀.1 := by
        by_contra hne
        have h := hII (σ.symm r); simp only [Equiv.apply_symm_apply, hne, hlt, ↓reduceIte] at h
        omega
      dsimp only; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      rw [dite_eq_right (lt_irrefl (p - k - 1))]
      have hr_eq : σ ⟨j₀.1, by have := j₀.2; omega⟩ = r := by
        have hfin : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin (p - 1)) = σ.symm r :=
          Fin.ext hj₀_eq.symm
        rw [hfin, Equiv.apply_symm_apply]
      exact Subtype.ext (jetIdx_ext hr_eq rfl)

private def formIIOddEquiv {p k : ℕ} {κ : MultiIndex (p - 1)}
    (_hkp : k ≤ p - 1) {σ : Equiv.Perm (Fin (p - 1))} {j₀ : Fin (p - k - 1)}
    (hII : IsKappaFormII p k σ j₀ κ) : Fin (p - k) ≃ OddIdx κ where
  toFun j :=
    if hj : j.1 < p - k - 1 then
      ⟨⟨σ ⟨j.1, by have := j.2; omega⟩,
        ⟨1, by simp, by
          have h := hII ⟨j.1, by have := j.2; omega⟩
          simp only [Pi.sub_apply, MultiIndex.const_apply] at h ⊢
          split_ifs at h <;> omega⟩⟩, Nat.not_even_one⟩
    else
      ⟨⟨σ ⟨j₀.1, by have := j₀.2; omega⟩,
        ⟨3, by simp, by
          have h := hII ⟨j₀.1, by have := j₀.2; omega⟩
          simp only [eq_self, ↓reduceIte, Pi.sub_apply, MultiIndex.const_apply] at h ⊢; omega⟩⟩,
        (by decide : ¬Even 3)⟩
  invFun := fun ⟨⟨r, ⟨α, _, hα⟩⟩, _⟩ ↦
    have hlt := formII_symm_lt hII hα
    if α = 1 then ⟨(σ.symm r).1, by omega⟩ else ⟨p - k - 1, by omega⟩
  left_inv j := by
    dsimp only
    have h31 : (3 : ℕ) ≠ 1 := by decide
    by_cases hj : j.1 < p - k - 1
    · rw [dite_eq_left hj]; simp only [↓reduceIte, Equiv.symm_apply_apply, Fin.eta]
    · rw [dite_eq_right hj]; simp only [h31, ↓reduceIte]
      ext; dsimp only; have := j.2; omega
  right_inv := fun ⟨⟨r, ⟨α, _, hα⟩⟩, hodd⟩ ↦ by
    have hlt := formII_symm_lt hII hα
    have hκr_le : κ r ≤ 4 := by
      have h := hII (σ.symm r); rw [Equiv.apply_symm_apply] at h; split_ifs at h <;> omega
    have hα' := hα; simp only [Pi.sub_apply, MultiIndex.const_apply] at hα'
    have hα13 : α = 1 ∨ α = 3 := by
      rcases (by omega : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3) with rfl | rfl | rfl | rfl
      · exfalso; dsimp only at hodd; exact hodd Even.zero
      · exact Or.inl rfl
      · exfalso; dsimp only at hodd; exact hodd (by decide : Even 2)
      · exact Or.inr rfl
    rcases hα13 with rfl | rfl
    · dsimp only; simp only [↓reduceIte]; rw [dite_eq_left hlt]
      exact Subtype.ext (jetIdx_ext (by simp) rfl)
    · have hj₀_eq : (σ.symm r).1 = j₀.1 := by
        by_contra hne
        have h := hII (σ.symm r); simp only [Equiv.apply_symm_apply, hne, hlt, ↓reduceIte] at h
        omega
      have h31 : (3 : ℕ) ≠ 1 := by decide
      dsimp only; simp only [h31, ↓reduceIte]
      rw [dite_eq_right (lt_irrefl (p - k - 1))]
      have hr_eq : σ ⟨j₀.1, by have := j₀.2; omega⟩ = r := by
        have hfin : (⟨j₀.1, by have := j₀.2; omega⟩ : Fin (p - 1)) = σ.symm r :=
          Fin.ext hj₀_eq.symm
        rw [hfin, Equiv.apply_symm_apply]
      exact Subtype.ext (jetIdx_ext hr_eq rfl)

private lemma formII_isUnit_iff {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    {κ : MultiIndex (p - 1)} (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ))
    {σ : Equiv.Perm (Fin (p - 1))} {j₀ : Fin (p - k - 1)} (hII : IsKappaFormII p k σ j₀ κ) :
    IsUnit (genStateKappaJacobian G κ hκ hweight) ↔ (permSubJac2 G σ j₀).rank = p - k := by
  rw [isUnit_genStateKappaJacobian_iff_mulVec_injective G hκ hweight,
    rawKappaJacobian_mulVec_injective_iff G hκ hκR, ← isUnit_iff_rank_eq_fin,
    ← Matrix.mulVec_injective_iff_isUnit]
  let eE := formIIEvenEquiv G.hkp hII
  let eO := formIIOddEquiv G.hkp hII
  have hE_eq : ∀ (v : EvenIdx κ → ℝ) (i : Fin (p - k)),
      (evenTopMatrix G κ *ᵥ v) i = (permSubJac2 G σ j₀ *ᵥ fun j ↦ v (eE j)) i := by
    intro v i; simp only [Matrix.mulVec, dotProduct]
    rw [← eE.sum_comp (fun c : EvenIdx κ ↦ evenTopMatrix G κ i c * v c)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [evenTopMatrix, permSubJac2, formIIEvenEquiv, eE, Matrix.of_apply, Equiv.coe_fn_mk]
    by_cases hj : j.1 < p - k - 1
    · rw [dite_eq_left hj, dite_eq_left hj]; simp
    · rw [dite_eq_right hj, dite_eq_right hj]; simp
  have hO_eq : ∀ (v : OddIdx κ → ℝ) (i : Fin (p - k)),
      (oddBotMatrix G κ *ᵥ v) i = (permSubJac2 G σ j₀ *ᵥ fun j ↦ v (eO j)) i := by
    intro v i; simp only [Matrix.mulVec, dotProduct]
    rw [← eO.sum_comp (fun c : OddIdx κ ↦ oddBotMatrix G κ i c * v c)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h31 : (3 : ℕ) ≠ 1 := by decide
    simp only [oddBotMatrix, permSubJac2, formIIOddEquiv, eO, Matrix.of_apply, Equiv.coe_fn_mk]
    by_cases hj : j.1 < p - k - 1
    · rw [dite_eq_left hj, dite_eq_left hj]; simp
    · rw [dite_eq_right hj, dite_eq_right hj]; simp [h31]
  have hiffE : Function.Injective (evenTopMatrix G κ).mulVec ↔
      Function.Injective (permSubJac2 G σ j₀).mulVec :=
    ⟨fun hinj w₁ w₂ heq ↦ by
      have h1 := hinj (a₁ := fun c ↦ w₁ (eE.symm c)) (a₂ := fun c ↦ w₂ (eE.symm c))
        (by ext i; rw [hE_eq, hE_eq]; simpa using congr_fun heq i)
      ext j; simpa using congr_fun h1 (eE j),
     fun hinj v₁ v₂ heq ↦ by
      have h1 := hinj (a₁ := fun j ↦ v₁ (eE j)) (a₂ := fun j ↦ v₂ (eE j))
        (by ext i; rw [← hE_eq, ← hE_eq]; exact congr_fun heq i)
      ext c; simpa using congr_fun h1 (eE.symm c)⟩
  have hiffO : Function.Injective (oddBotMatrix G κ).mulVec ↔
      Function.Injective (permSubJac2 G σ j₀).mulVec :=
    ⟨fun hinj w₁ w₂ heq ↦ by
      have h1 := hinj (a₁ := fun c ↦ w₁ (eO.symm c)) (a₂ := fun c ↦ w₂ (eO.symm c))
        (by ext i; rw [hO_eq, hO_eq]; simpa using congr_fun heq i)
      ext j; simpa using congr_fun h1 (eO j),
     fun hinj v₁ v₂ heq ↦ by
      have h1 := hinj (a₁ := fun j ↦ v₁ (eO j)) (a₂ := fun j ↦ v₂ (eO j))
        (by ext i; rw [← hO_eq, ← hO_eq]; exact congr_fun heq i)
      ext c; simpa using congr_fun h1 (eO.symm c)⟩
  rw [hiffE, hiffO, and_self]

/-- Algebraic classification of regular `2(p - k) × 2(p - k)` Jacobian submatrices
(`\label{thm_5}` proof): for any `0 ≤ κ̃ ≤ R̃` with `#κ̃ = 2(p - k)`,
`∂_{y_{[0, κ̃ - 1]}} (F_{q̃}, F_{ṽ})|_{y_s}` is regular if and only if either Case i) or Case ii)
holds. -/
theorem thm_5_jacobian_classification {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ)) :
    IsUnit (genStateKappaJacobian G κ hκ hweight) ↔
      (∃ σ : Equiv.Perm (Fin (p - 1)),
        IsKappaFormI p k σ κ ∧ (permSubJac0 G σ).rank = p - k) ∨
      (∃ (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)),
        IsKappaFormII p k σ j₀ κ ∧ (permSubJac2 G σ j₀).rank = p - k) := by
  constructor
  · intro hJ
    have hκ4 : κ ≤ MultiIndex.const (p - 1) 4 := hκR.trans G.R_le_four
    have hinj := (isUnit_genStateKappaJacobian_iff_mulVec_injective G hκ hweight).mp hJ
    obtain ⟨hinjE, hinjO⟩ := (rawKappaJacobian_mulVec_injective_iff G hκ hκR).mp hinj
    have heven := kappa_entries_even_of_injective G hκ hκ4 hweight hinjE hinjO
    have hatmost1 := at_most_one_four_of_injective G hinjE
    let S₂ := Finset.univ.filter fun r : Fin (p - 1) ↦ κ r = 2
    let S₄ := Finset.univ.filter fun r : Fin (p - 1) ↦ κ r = 4
    let S₀ := Finset.univ.filter fun r : Fin (p - 1) ↦ κ r = 0
    have hpart : ∀ r : Fin (p - 1), r ∈ S₀ ∨ r ∈ S₂ ∨ r ∈ S₄ := fun r ↦ by
      simp only [S₀, S₂, S₄, Finset.mem_filter, Finset.mem_univ, true_and]; exact heven r
    have hw_sum : 2 * S₂.card + 4 * S₄.card = 2 * (p - k) := by
      have hw : ∑ r : Fin (p - 1), κ r = ((2 * (p - k) : ℕ) : ℤ) := hweight
      have h12 : Disjoint S₀ S₂ := Finset.disjoint_filter.mpr fun r _ h0 h2 ↦ by omega
      have h14 : Disjoint S₀ S₄ := Finset.disjoint_filter.mpr fun r _ h0 h4 ↦ by omega
      have h24 : Disjoint S₂ S₄ := Finset.disjoint_filter.mpr fun r _ h2 h4 ↦ by omega
      have hu : S₀ ∪ S₂ ∪ S₄ = Finset.univ := by
        ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases hpart r with h0 | h2 | h4
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h4
      have hsplit : ∑ r : Fin (p - 1), κ r =
          (∑ r ∈ S₀, κ r) + (∑ r ∈ S₂, κ r) + (∑ r ∈ S₄, κ r) := by
        rw [← hu, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h14, h24⟩),
          Finset.sum_union h12]
      have hs0 : ∑ r ∈ S₀, κ r = 0 := Finset.sum_eq_zero fun r hr ↦ (Finset.mem_filter.mp hr).2
      have hs2 : ∑ r ∈ S₂, κ r = (S₂.card : ℤ) * 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
      have hs4 : ∑ r ∈ S₄, κ r = (S₄.card : ℤ) * 4 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
      rw [hsplit, hs0, hs2, hs4] at hw; omega
    have hS4_le : S₄.card ≤ 1 := hatmost1
    interval_cases hc4 : S₄.card
    · left
      have hc2 : S₂.card = p - k := by omega
      have hdisj : Disjoint S₂ S₀ := Finset.disjoint_filter.mpr fun r _ h2 h0 ↦ by omega
      have hc0 : S₀.card = (p - 1) - (p - k) := by
        have hu : S₂ ∪ S₀ = Finset.univ := by
          ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          rcases hpart r with h0 | h2 | h4
          · exact Or.inr h0
          · exact Or.inl h2
          · exfalso; have hpos : 0 < S₄.card := Finset.card_pos.mpr ⟨r, h4⟩; omega
        have hc := congr_arg Finset.card hu
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hc2] at hc
        omega
      obtain ⟨σ, hσ1, hσ2⟩ := perm_from_two_disjoint (by have := G.hk1; omega) S₂ S₀ hdisj hc2 hc0
      have hformI : IsKappaFormI p k σ κ := fun j ↦ by
        split_ifs with hj
        · exact (Finset.mem_filter.mp (hσ1 j hj)).2
        · exact (Finset.mem_filter.mp (hσ2 j (by omega))).2
      exact ⟨σ, hformI, (formI_isUnit_iff G hκ hκR hweight hformI).mp hJ⟩
    · right
      have hc2 : S₂.card = p - k - 2 := by omega
      have hdisj : Disjoint (S₂ ∪ S₄) S₀ := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun r _ h2 h0 ↦ by omega,
         Finset.disjoint_filter.mpr fun r _ h4 h0 ↦ by omega⟩
      have hc24 : (S₂ ∪ S₄).card = p - k - 1 := by
        have hdisj24 : Disjoint S₂ S₄ := Finset.disjoint_filter.mpr fun r _ h2 h4 ↦ by omega
        rw [Finset.card_union_of_disjoint hdisj24, hc2, hc4]; omega
      have hc0 : S₀.card = (p - 1) - (p - k - 1) := by
        have hu : (S₂ ∪ S₄) ∪ S₀ = Finset.univ := by
          ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          rcases hpart r with h0 | h2 | h4
          · exact Or.inr h0
          · exact Or.inl (Or.inl h2)
          · exact Or.inl (Or.inr h4)
        have hc := congr_arg Finset.card hu
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hc24] at hc
        omega
      obtain ⟨σ, hσ1, hσ2⟩ := perm_from_two_disjoint (by have := G.hk1; omega)
        (S₂ ∪ S₄) S₀ hdisj hc24 hc0
      obtain ⟨r₄, hr₄⟩ := Finset.card_eq_one.mp hc4
      have hr₄_mem : r₄ ∈ S₂ ∪ S₄ :=
        Finset.mem_union_right _ (by rw [hr₄]; exact Finset.mem_singleton_self r₄)
      have hj₀_lt : (σ.symm r₄).1 < p - k - 1 := by
        by_contra hge
        have hmem := hσ2 (σ.symm r₄) (by omega)
        rw [Equiv.apply_symm_apply] at hmem; exact Finset.disjoint_left.mp hdisj hr₄_mem hmem
      let j₀ : Fin (p - k - 1) := ⟨(σ.symm r₄).1, hj₀_lt⟩
      have hformII : IsKappaFormII p k σ j₀ κ := fun j ↦ by
        by_cases hj : j.1 = j₀.1
        · have hj_eq : j = σ.symm r₄ := Fin.ext hj
          simp only [hj, ↓reduceIte]; rw [hj_eq, Equiv.apply_symm_apply]
          have hmem4 : r₄ ∈ S₄ := by rw [hr₄]; exact Finset.mem_singleton_self r₄
          exact (Finset.mem_filter.mp hmem4).2
        · simp only [hj, ↓reduceIte]; split_ifs with hlt
          · rcases Finset.mem_union.mp (hσ1 j hlt) with h2 | h4
            · exact (Finset.mem_filter.mp h2).2
            · exfalso; rw [hr₄, Finset.mem_singleton] at h4; apply hj
              exact congrArg Fin.val (σ.injective (h4.trans (Equiv.apply_symm_apply σ r₄).symm))
          · exact (Finset.mem_filter.mp (hσ2 j (by omega))).2
      exact ⟨σ, j₀, hformII, (formII_isUnit_iff G hκ hκR hweight hformII).mp hJ⟩
  · rintro (⟨σ, hI, hrk⟩ | ⟨σ, j₀, hII, hrk⟩)
    · exact (formI_isUnit_iff G hκ hκR hweight hI).mpr hrk
    · exact (formII_isUnit_iff G hκ hκR hweight hII).mpr hrk

/-- **Theorem 5, Necessity**: any multi-index `0 ≤ κ̃ ≤ R̃` with
`#κ̃ = 2(p - k)` for which a smooth linearizing quasi-static feedback law exists must take
either form i) or form ii). -/
theorem thm_5_necessity {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ))
    (hex : ∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (p - k)) (p - 1) M),
      IsLinearizingFeedback G.sys G.flat.x₀ G.flat.uSeq₀ G.flat.ySeq₀
        G.flat.hB_le G.flat.outputMap κ hκ M fb) :
    (∃ σ : Equiv.Perm (Fin (p - 1)),
      IsKappaFormI p k σ κ ∧ (permSubJac0 G σ).rank = p - k) ∨
    (∃ (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)),
      IsKappaFormII p k σ j₀ κ ∧ (permSubJac2 G σ j₀).rank = p - k) :=
  (thm_5_jacobian_classification G κ hκ hκR hweight).mp
    ((prop_4_lc G κ hκ hκR hweight).mp hex)

/-- **Theorem 5, Case i**: for a multi-index `κ̃ ≤ R̃`
of form i) under permutation `σ`, there exists a smooth linearizing
quasi-static feedback law around `y_s` if and only if `rank(∂_{ȳ} F_{q̃}|_{y_s}) = p - k`. -/
theorem thm_5_case_i {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ))
    (σ : Equiv.Perm (Fin (p - 1))) (hI : IsKappaFormI p k σ κ) :
    (∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (p - k)) (p - 1) M),
      IsLinearizingFeedback G.sys G.flat.x₀ G.flat.uSeq₀ G.flat.ySeq₀
        G.flat.hB_le G.flat.outputMap κ hκ M fb) ↔
    (permSubJac0 G σ).rank = p - k :=
  (prop_4_lc G κ hκ hκR hweight).trans (formI_isUnit_iff G hκ hκR hweight hI)

/-- **Theorem 5, Case ii**: for a multi-index `κ̃ ≤ R̃`
of form ii) under permutation `σ` and distinguished index `j₀`, there exists
a smooth linearizing quasi-static feedback law around `y_s` if and only if
`rank(∂_{ȳ} F_{q̃}|_{y_s}, ∂_{ȳ^{j₀}_{[2]}} F_{q̃}|_{y_s}) = p - k`. -/
theorem thm_5_case_ii {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ))
    (σ : Equiv.Perm (Fin (p - 1))) (j₀ : Fin (p - k - 1)) (hII : IsKappaFormII p k σ j₀ κ) :
    (∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (p - k)) (p - 1) M),
      IsLinearizingFeedback G.sys G.flat.x₀ G.flat.uSeq₀ G.flat.ySeq₀
        G.flat.hB_le G.flat.outputMap κ hκ M fb) ↔
    (permSubJac2 G σ j₀).rank = p - k :=
  (prop_4_lc G κ hκ hκR hweight).trans (formII_isUnit_iff G hκ hκR hweight hII)

end Theorem5

end Papers.arxiv_2402_05023
