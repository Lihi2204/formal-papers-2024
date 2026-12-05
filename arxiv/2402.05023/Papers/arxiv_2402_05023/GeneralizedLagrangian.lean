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

public import Papers.arxiv_2402_05023.ClassicalLagrangianLemma1
public import Papers.arxiv_2402_05023.Theorem3Linearization

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Generalized Lagrangian Control Systems and Proposition 4

This module formalizes Section 5 and Proposition 4 in Section 6 of
`arXiv:2402.05023` on minimally underactuated configuration flat generalized Lagrangian control
(LC) systems obtained by replacing `k` classical force inputs with `k` configuration coordinates,
the equilibrium block structure and rank bounds of the state parameterization Jacobian, and the
square Jacobian regularity criterion (Proposition 4, proved in full generality for arbitrary
`GeneralizedDynamics` and `GeneralizedFlatOutput`, plus specialization `prop_4_lc`). Theorem 5
is proved in `Theorem5Classification.lean`.

## Main declarations

* **Generalized LC system carrier (Section 5)**:
  `Papers.arxiv_2402_05023.GeneralizedLCSystem`.
* **Equilibrium Jacobian block structure and rank bounds**:
  `Papers.arxiv_2402_05023.jacFqTilde0`,
  `Papers.arxiv_2402_05023.jacFqTilde2`,
  `Papers.arxiv_2402_05023.genStateEqJacobian`,
  `Papers.arxiv_2402_05023.genStateEqBlockMatrix`,
  `Papers.arxiv_2402_05023.genState_eq_jacobian_block_structure`,
  `Papers.arxiv_2402_05023.gen_rank_FqTilde0_bounds`,
  `Papers.arxiv_2402_05023.gen_rank_FqTilde2_le_one`.
* **Proposition 4**:
  `Papers.arxiv_2402_05023.genStateKappaJacobian`,
  `Papers.arxiv_2402_05023.prop_4`,
  `Papers.arxiv_2402_05023.prop_4_lc`.

## Source correspondence

Corresponds to `main.tex`:
* Section 5: `GeneralizedLCSystem`.
* Section 6, Proposition 4:
  `genStateKappaJacobian`, `prop_4`, `prop_4_lc`.
* Section 6, equilibrium Jacobian block structure:
  `genState_eq_jacobian_block_structure`, `gen_rank_FqTilde0_bounds`, `gen_rank_FqTilde2_le_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Generalized Lagrangian Control System Carrier (Section 5) -/

section GeneralizedLCCarrier

/-- A minimally underactuated configuration flat generalized Lagrangian control (LC) system
obtained from a
configuration flat classical LC system `C` by replacing `k` classical forces with `k`
configuration variables (`1 ≤ k ≤ p - 1`), leaving a `2(p - k)`-dimensional generalized state
`(q̃, ṽ)` and `(p - 1)`-dimensional generalized input `ũ`. -/
structure GeneralizedLCSystem {p k : ℕ} (C : ConfigFlatClassicalLC p)
    (split : ActuationSplit p (p - 1) k) where
  /-- At least one classical input is replaced (`1 ≤ k`). -/
  hk1 : 1 ≤ k
  /-- At most `p - 1` classical inputs are replaced (`k ≤ p - 1`). -/
  hkp : k ≤ p - 1
  /-- Generalized state dynamics `ẋ = f̃(x, ũ_{[0, B̃]})` of dimension `2(p - k)`. -/
  sys : GeneralizedDynamics (2 * (p - k)) (p - 1)
  /-- Input derivative order bound `0 ≤ B̃ ≤ 2`. -/
  B_le_two : sys.B ≤ MultiIndex.const (p - 1) 2
  /-- Induced configuration flat output witness around the equilibrium `y_s`. -/
  flat : GeneralizedFlatOutput sys
  /-- Lower order bound `2 ≤ R̃` on the state parameterization multi-index. -/
  two_le_R : MultiIndex.const (p - 1) 2 ≤ flat.R
  /-- Upper order bound `R̃ ≤ 4` on the state parameterization multi-index. -/
  R_le_four : flat.R ≤ MultiIndex.const (p - 1) 4
  /-- Relative-degree multi-index preservation `R̃ = R`. -/
  R_eq : flat.R = C.R
  /-- Nominal flat output trajectory is the constant equilibrium `y_s`. -/
  ys_eq : flat.ySeq₀ = eqSeq C.ys
  /-- Configuration flat output `y = φ(q̃, ũ^1, ..., ũ^k)`. -/
  flatOutput_is_config :
    ∀ (x : Fin (2 * (p - k)) → ℝ)
      (U : JetSpace 0 (MultiIndex.const (p - 1) (flat.l₀ : ℤ))) (q : Fin p → ℝ),
      (∀ j : Fin (p - k), q (split.configEquiv (Sum.inr j)) = x (Fin.castLT j (by omega))) →
      (∀ i : Fin k, q (split.configEquiv (Sum.inl i)) =
        U ⟨split.genInputEquiv (Sum.inl i), ⟨0, le_rfl, Nat.cast_nonneg _⟩⟩) →
      flat.outputMap x U = C.flatOutput q
  /-- Generalized configuration parameterization `q̃ = F_{q̃}(y_{[0, R̃ - 2]})`. -/
  paramState_q_eq :
    ∀ (Y : JetSpace 0 (flat.R - MultiIndex.const (p - 1) 1))
      (Y_q : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)) (j : Fin (p - k)),
      (∀ (r : Fin (p - 1)) (α : ℕ) (h0 : (0 : ℤ) ≤ α)
        (hYq : (α : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) r)
        (hY : (α : ℤ) ≤ (flat.R - MultiIndex.const (p - 1) 1) r),
        Y_q ⟨r, ⟨α, h0, hYq⟩⟩ = Y ⟨r, ⟨α, h0, hY⟩⟩) →
      flat.paramState Y (Fin.castLT j (by omega)) = C.Fq Y_q (split.configEquiv (Sum.inr j))
  /-- Generalized velocity parameterization `ṽ = F_{ṽ}(y_{[0, R̃ - 1]})`. -/
  paramState_v_eq :
    ∀ (Y : JetSpace 0 (flat.R - MultiIndex.const (p - 1) 1))
      (Y_v : JetSpace 0 (C.R - MultiIndex.const (p - 1) 1)) (j : Fin (p - k)),
      (∀ (r : Fin (p - 1)) (α : ℕ) (h0 : (0 : ℤ) ≤ α)
        (hYv : (α : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 1) r)
        (hY : (α : ℤ) ≤ (flat.R - MultiIndex.const (p - 1) 1) r),
        Y_v ⟨r, ⟨α, h0, hYv⟩⟩ = Y ⟨r, ⟨α, h0, hY⟩⟩) →
      flat.paramState Y ⟨(p - k) + j.1, by omega⟩ = C.Fv Y_v (split.configEquiv (Sum.inr j))
  /-- Promoted configuration components `(ũ^1, ..., ũ^k) = F_q^{(1..k)}(y_{[0, S̃]})` of
  `F_{ũ}`. -/
  paramInput_promoted_eq :
    ∀ (Y : JetSpace 0 flat.S)
      (Y_q : JetSpace 0 (C.R - MultiIndex.const (p - 1) 2)) (i : Fin k),
      (∀ (r : Fin (p - 1)) (α : ℕ) (h0 : (0 : ℤ) ≤ α)
        (hYq : (α : ℤ) ≤ (C.R - MultiIndex.const (p - 1) 2) r)
        (hY : (α : ℤ) ≤ flat.S r),
        Y_q ⟨r, ⟨α, h0, hYq⟩⟩ = Y ⟨r, ⟨α, h0, hY⟩⟩) →
      flat.paramInput Y (split.genInputEquiv (Sum.inl i)) =
        C.Fq Y_q (split.configEquiv (Sum.inl i))
  /-- Retained input components `(ũ^{k+1}, ..., ũ^{p-1}) = F_u^{(k+1..p-1)}(y_{[0, S̃]})` of
  `F_{ũ}`. -/
  paramInput_retained_eq :
    ∀ (Y : JetSpace 0 flat.S) (Y_u : JetSpace 0 C.R) (l : Fin ((p - 1) - k)),
      (∀ (r : Fin (p - 1)) (α : ℕ) (h0 : (0 : ℤ) ≤ α)
        (hYu : (α : ℤ) ≤ C.R r) (hY : (α : ℤ) ≤ flat.S r),
        Y_u ⟨r, ⟨α, h0, hYu⟩⟩ = Y ⟨r, ⟨α, h0, hY⟩⟩) →
      flat.paramInput Y (split.genInputEquiv (Sum.inr l)) =
        C.Fu Y_u (split.classicalInputEquiv (Sum.inr l))

lemma GeneralizedLCSystem.zero_le_R_sub_one {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (r : Fin (p - 1)) : (0 : ℤ) ≤ (G.flat.R - MultiIndex.const (p - 1) 1) r := by
  have h := G.two_le_R r; simp only [Pi.sub_apply, MultiIndex.const_apply] at h ⊢; omega

end GeneralizedLCCarrier

/-! ### 2. Equilibrium Jacobian Block Structure and Rank Bounds -/

section GeneralizedJacobianStructure

/-- Zero-order `(p - k) × (p - 1)` equilibrium Jacobian block `∂_y F_{q̃}|_{y_s}`, obtained by
selecting the `p - k` generalized configuration rows from `jacFq0 C`. -/
@[expose] noncomputable def jacFqTilde0 {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (_G : GeneralizedLCSystem C split) :
    Matrix (Fin (p - k)) (Fin (p - 1)) ℝ :=
  Matrix.of fun j r ↦ jacFq0 C (split.configEquiv (Sum.inr j)) r

lemma jacFqTilde0_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    jacFqTilde0 G = Matrix.of fun j r ↦ jacFq0 C (split.configEquiv (Sum.inr j)) r := rfl

@[simp, grind =] lemma jacFqTilde0_apply {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (j : Fin (p - k)) (r : Fin (p - 1)) :
    jacFqTilde0 G j r = jacFq0 C (split.configEquiv (Sum.inr j)) r := rfl

/-- Second-order `(p - k) × (p - 1)` equilibrium Jacobian block `∂_{y_{[2]}} F_{q̃}|_{y_s}`,
obtained by selecting the `p - k` generalized configuration rows from `jacFq2 C`. -/
@[expose] noncomputable def jacFqTilde2 {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (_G : GeneralizedLCSystem C split) :
    Matrix (Fin (p - k)) (Fin (p - 1)) ℝ :=
  Matrix.of fun j r ↦ jacFq2 C (split.configEquiv (Sum.inr j)) r

lemma jacFqTilde2_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    jacFqTilde2 G = Matrix.of fun j r ↦ jacFq2 C (split.configEquiv (Sum.inr j)) r := rfl

@[simp, grind =] lemma jacFqTilde2_apply {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (j : Fin (p - k)) (r : Fin (p - 1)) :
    jacFqTilde2 G j r = jacFq2 C (split.configEquiv (Sum.inr j)) r := rfl

/-- The `2(p - k) × 4(p - 1)` equilibrium Jacobian `∂_{y_{[0, 3]}} (F_{q̃}, F_{ṽ})|_{y_s}`
padded by zeros for orders exceeding `R̃ - 1`. -/
@[expose] noncomputable def genStateEqJacobian {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    Matrix (Fin (2 * (p - k))) (Fin 4 × Fin (p - 1)) ℝ :=
  Matrix.of fun row c ↦
    if hα : (c.1.1 : ℤ) ≤ (G.flat.R - MultiIndex.const (p - 1) 1) c.2 then
      AdjointSensitivity.coordJacobian G.flat.paramState
        (eqJet 0 (G.flat.R - MultiIndex.const (p - 1) 1) C.ys) row
        ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
    else 0

lemma genStateEqJacobian_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    genStateEqJacobian G = Matrix.of fun row c ↦
      if hα : (c.1.1 : ℤ) ≤ (G.flat.R - MultiIndex.const (p - 1) 1) c.2 then
        AdjointSensitivity.coordJacobian G.flat.paramState
          (eqJet 0 (G.flat.R - MultiIndex.const (p - 1) 1) C.ys) row
          ⟨c.2, ⟨c.1.1, Nat.cast_nonneg _, hα⟩⟩
      else 0 := rfl

/-- Explicit `2 × 4` block matrix
`[[∂_y F_{q̃}, 0, ∂_{y_{[2]}} F_{q̃}, 0], [0, ∂_y F_{q̃}, 0, ∂_{y_{[2]}} F_{q̃}]]`
evaluated at `y_s`. -/
@[expose] noncomputable def genStateEqBlockMatrix {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    Matrix (Fin (2 * (p - k))) (Fin 4 × Fin (p - 1)) ℝ :=
  Matrix.of fun row c ↦
    if hrow : row.1 < p - k then
      if c.1.1 = 0 then jacFqTilde0 G ⟨row.1, hrow⟩ c.2
      else if c.1.1 = 2 then jacFqTilde2 G ⟨row.1, hrow⟩ c.2
      else 0
    else
      if c.1.1 = 1 then jacFqTilde0 G ⟨row.1 - (p - k), by omega⟩ c.2
      else if c.1.1 = 3 then jacFqTilde2 G ⟨row.1 - (p - k), by omega⟩ c.2
      else 0

lemma genStateEqBlockMatrix_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    genStateEqBlockMatrix G = Matrix.of fun row c ↦
      if hrow : row.1 < p - k then
        if c.1.1 = 0 then jacFqTilde0 G ⟨row.1, hrow⟩ c.2
        else if c.1.1 = 2 then jacFqTilde2 G ⟨row.1, hrow⟩ c.2
        else 0
      else
        if c.1.1 = 1 then jacFqTilde0 G ⟨row.1 - (p - k), by omega⟩ c.2
        else if c.1.1 = 3 then jacFqTilde2 G ⟨row.1 - (p - k), by omega⟩ c.2
        else 0 := rfl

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

private noncomputable def liftJetAffine {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ)
    (Y : JetSpace 0 A) : JetSpace 0 B :=
  liftJetCLM A B Y + fun idx ↦ if idx.2.1 = 0 ∧ ¬((idx.2.1 : ℤ) ≤ A idx.1) then ys idx.1 else 0

private lemma liftJetAffine_eqJet {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ) :
    liftJetAffine A B ys (eqJet 0 A ys) = eqJet 0 B ys := by
  ext ⟨r, ⟨α, h0, hB⟩⟩
  dsimp only [liftJetAffine, liftJetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply]
  by_cases hA : (α : ℤ) ≤ A r
  · rw [dite_eq_left hA, ite_eq_right (fun h ↦ h.2 hA),
      eqJet_apply (hαA := h0) (hαB := hA), eqJet_apply (hαA := h0) (hαB := hB), add_zero]
  · rw [dite_eq_right hA, zero_add, eqJet_apply (hαA := h0) (hαB := hB)]
    by_cases h0' : α = 0
    · rw [ite_eq_left ⟨h0', hA⟩, ite_eq_left h0']
    · rw [ite_eq_right (fun h ↦ h0' h.1), ite_eq_right h0']

private lemma liftJetAffine_agrees {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ)
    (Y : JetSpace 0 A) (r : Fin m) (α : ℕ) (h0 : (0 : ℤ) ≤ α) (hB : (α : ℤ) ≤ B r)
    (hA : (α : ℤ) ≤ A r) :
    liftJetAffine A B ys Y ⟨r, ⟨α, h0, hB⟩⟩ = Y ⟨r, ⟨α, h0, hA⟩⟩ := by
  dsimp only [liftJetAffine, liftJetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Pi.add_apply]
  rw [dite_eq_left hA, ite_eq_right (fun h ↦ h.2 hA), add_zero]

private lemma liftJetAffine_hasFDerivAt {m : ℕ} (A B : MultiIndex m) (ys : Fin m → ℝ)
    (Y₀ : JetSpace 0 A) :
    HasFDerivAt (liftJetAffine A B ys) (liftJetCLM A B) Y₀ :=
  (liftJetCLM A B).hasFDerivAt.add_const _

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

/-- Equilibrium Jacobian block structure (`\label{jacobian_1_ys}`, eq. (25) proof): the
`2(p - k) × 4(p - 1)` equilibrium Jacobian of `(F_{q̃}, F_{ṽ})` wrt `y_{[0, 3]}` has the exact
block structure
`[[∂_y F_{q̃}|_{y_s}, 0, ∂_{y_{[2]}} F_{q̃}|_{y_s}, 0],`
` [0, ∂_y F_{q̃}|_{y_s}, 0, ∂_{y_{[2]}} F_{q̃}|_{y_s}]]`. -/
theorem genState_eq_jacobian_block_structure {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    genStateEqJacobian G = genStateEqBlockMatrix G := by
  have hcl := lem_2_jacobian_block_structure C
  let Y₀ := eqJet 0 (G.flat.R - MultiIndex.const (p - 1) 1) C.ys
  let Yq₀ := eqJet 0 (C.R - MultiIndex.const (p - 1) 2) C.ys
  let Yv₀ := eqJet 0 (C.R - MultiIndex.const (p - 1) 1) C.ys
  let Aq := liftJetAffine (G.flat.R - MultiIndex.const (p - 1) 1)
    (C.R - MultiIndex.const (p - 1) 2) C.ys
  let Av := liftJetAffine (G.flat.R - MultiIndex.const (p - 1) 1)
    (C.R - MultiIndex.const (p - 1) 1) C.ys
  have hAqY₀ : Aq Y₀ = Yq₀ := liftJetAffine_eqJet _ _ C.ys
  have hAvY₀ : Av Y₀ = Yv₀ := liftJetAffine_eqJet _ _ C.ys
  have hAq_diff : Differentiable ℝ Aq :=
    fun Y ↦ (liftJetAffine_hasFDerivAt _ _ _ Y).differentiableAt
  have hAv_diff : Differentiable ℝ Av :=
    fun Y ↦ (liftJetAffine_hasFDerivAt _ _ _ Y).differentiableAt
  have hFq_diff : DifferentiableAt ℝ C.Fq Yq₀ :=
    (C.smooth_Fq.differentiableOn (by simp) Yq₀ C.eqJet_mem_domFq).differentiableAt
      (C.isOpen_domFq.mem_nhds C.eqJet_mem_domFq)
  have hFv_diff : DifferentiableAt ℝ C.Fv Yv₀ :=
    (C.smooth_Fv.differentiableOn (by simp) Yv₀ C.eqJet_mem_domFv).differentiableAt
      (C.isOpen_domFv.mem_nhds C.eqJet_mem_domFv)
  ext row ⟨⟨α, hαlt⟩, r⟩
  have hblock := congr_fun (congr_fun hcl
    (if hrow : row.1 < p - k then
      Sum.inl (split.configEquiv (Sum.inr ⟨row.1, hrow⟩))
    else
      Sum.inr (split.configEquiv (Sum.inr ⟨row.1 - (p - k), by have := row.2; omega⟩))))
    (⟨α, hαlt⟩, r)
  simp only [genStateEqJacobian_def, genStateEqBlockMatrix_def, Matrix.of_apply]
  by_cases hrow : row.1 < p - k
  · simp only [hrow, ↓reduceDIte] at hblock ⊢
    simp only [classicalStateEqJacobian_apply_inl, classicalStateEqBlockMatrix_apply_inl] at hblock
    refine Eq.trans ?_ hblock
    by_cases hαR : (α : ℤ) ≤ (G.flat.R - MultiIndex.const (p - 1) 1) r
    · rw [dite_eq_left hαR]
      let j : Fin (p - k) := ⟨row.1, hrow⟩
      have hrow_eq : row = Fin.castLT j (by have := G.hkp; have := C.two_le_p; omega) := by
        ext; rfl
      have hev : (fun Y ↦ G.flat.paramState Y row) =ᶠ[𝓝 Y₀]
          (fun Y ↦ C.Fq (Aq Y) (split.configEquiv (Sum.inr j))) := by
        have hnh : ∀ᶠ Y in 𝓝 Y₀, Aq Y ∈ C.domFq :=
          (hAq_diff.continuous.continuousAt (x := Y₀)).eventually
            (by rw [hAqY₀]; exact C.isOpen_domFq.mem_nhds C.eqJet_mem_domFq)
        filter_upwards [hnh] with Y hY
        rw [hrow_eq]
        exact G.paramState_q_eq Y (Aq Y) j fun r' β h0 hYq hY' ↦
          liftJetAffine_agrees _ _ C.ys Y r' β h0 hYq hY'
      rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq]
      have hFqj : DifferentiableAt ℝ (fun Y ↦ C.Fq Y (split.configEquiv (Sum.inr j))) (Aq Y₀) := by
        rw [hAqY₀]; exact differentiableAt_pi.mp hFq_diff (split.configEquiv (Sum.inr j))
      have hc := fderiv_comp Y₀ hFqj (hAq_diff Y₀)
      change (fderiv ℝ ((fun Y ↦ C.Fq Y (split.configEquiv (Sum.inr j))) ∘ Aq) Y₀) _ = _
      rw [hc, ContinuousLinearMap.comp_apply, (liftJetAffine_hasFDerivAt _ _ _ Y₀).fderiv,
        liftJetCLM_single]
      · split_ifs with hαq
        · rw [hAqY₀, AdjointSensitivity.coordJacobian_apply]
        · simp
      · exact Nat.cast_nonneg _
      · exact hαR
    · rw [dite_eq_right hαR]
      split_ifs with hαq
      · exfalso
        have hR : G.flat.R r = C.R r := congrFun G.R_eq r
        have h1 : (2 : ℤ) ≤ G.flat.R r := Pi.le_def.mp G.two_le_R r
        have h2 : G.flat.R r ≤ MultiIndex.const (p - 1) 4 r := Pi.le_def.mp G.R_le_four r
        simp only [Pi.sub_apply, MultiIndex.const_apply] at hαR hαq h1 h2
        omega
      · rfl
  · simp only [hrow, ↓reduceDIte] at hblock ⊢
    simp only [classicalStateEqJacobian_apply_inr, classicalStateEqBlockMatrix_apply_inr] at hblock
    refine Eq.trans ?_ hblock
    by_cases hαR : (α : ℤ) ≤ (G.flat.R - MultiIndex.const (p - 1) 1) r
    · rw [dite_eq_left hαR]
      let j : Fin (p - k) := ⟨row.1 - (p - k), by have := row.2; omega⟩
      have hrow_eq : row = ⟨(p - k) + j.1, by have := G.hkp; have := C.two_le_p; omega⟩ := by
        ext; dsimp only [j]; omega
      have hev : (fun Y ↦ G.flat.paramState Y row) =ᶠ[𝓝 Y₀]
          (fun Y ↦ C.Fv (Av Y) (split.configEquiv (Sum.inr j))) := by
        have hnh : ∀ᶠ Y in 𝓝 Y₀, Av Y ∈ C.domFv :=
          (hAv_diff.continuous.continuousAt (x := Y₀)).eventually
            (by rw [hAvY₀]; exact C.isOpen_domFv.mem_nhds C.eqJet_mem_domFv)
        filter_upwards [hnh] with Y hY
        rw [hrow_eq]
        exact G.paramState_v_eq Y (Av Y) j fun r' β h0 hYv hY' ↦
          liftJetAffine_agrees _ _ C.ys Y r' β h0 hYv hY'
      rw [AdjointSensitivity.coordJacobian_apply, hev.fderiv_eq]
      have hFvj : DifferentiableAt ℝ (fun Y ↦ C.Fv Y (split.configEquiv (Sum.inr j))) (Av Y₀) := by
        rw [hAvY₀]; exact differentiableAt_pi.mp hFv_diff (split.configEquiv (Sum.inr j))
      have hc := fderiv_comp Y₀ hFvj (hAv_diff Y₀)
      change (fderiv ℝ ((fun Y ↦ C.Fv Y (split.configEquiv (Sum.inr j))) ∘ Av) Y₀) _ = _
      rw [hc, ContinuousLinearMap.comp_apply, (liftJetAffine_hasFDerivAt _ _ _ Y₀).fderiv,
        liftJetCLM_single]
      · split_ifs with hαv
        · rw [hAvY₀, AdjointSensitivity.coordJacobian_apply]
        · simp
      · exact Nat.cast_nonneg _
      · exact hαR
    · rw [dite_eq_right hαR]
      split_ifs with hαv
      · exfalso
        have hR : G.flat.R r = C.R r := congrFun G.R_eq r
        have h1 : (2 : ℤ) ≤ G.flat.R r := Pi.le_def.mp G.two_le_R r
        have h2 : G.flat.R r ≤ MultiIndex.const (p - 1) 4 r := Pi.le_def.mp G.R_le_four r
        simp only [Pi.sub_apply, MultiIndex.const_apply] at hαR hαv h1 h2
        omega
      · rfl

private noncomputable def rowSelectMatrix {p k : ℕ}
    (split : ActuationSplit p (p - 1) k) : Matrix (Fin (p - k)) (Fin p) ℝ :=
  Matrix.of fun j i ↦ if split.configEquiv (Sum.inr j) = i then 1 else 0

private lemma rowSelectMatrix_mul_transpose {p k : ℕ} (split : ActuationSplit p (p - 1) k) :
    rowSelectMatrix split * (rowSelectMatrix split)ᵀ =
      (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (split.configEquiv (Sum.inr j₁))]
  · simp only [rowSelectMatrix, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte, one_mul,
      Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · have hne : split.configEquiv (Sum.inr j₁) ≠ split.configEquiv (Sum.inr j₂) :=
        fun h ↦ hj (Sum.inr.inj (split.configEquiv.injective h))
      rw [ite_eq_right (Ne.symm hne), ite_eq_right hj]
  · intro i _ hne
    simp [rowSelectMatrix, Matrix.of_apply, Ne.symm hne]
  · intro hnotmem
    exact (hnotmem (Finset.mem_univ _)).elim

private lemma rowSelectMatrix_rank {p k : ℕ} (split : ActuationSplit p (p - 1) k) :
    (rowSelectMatrix split).rank = p - k := by
  refine le_antisymm ?_ ?_
  · simpa using Matrix.rank_le_height (rowSelectMatrix split)
  · calc p - k = (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ).rank := by simp
      _ = (rowSelectMatrix split * (rowSelectMatrix split)ᵀ).rank := by
        rw [rowSelectMatrix_mul_transpose]
      _ ≤ (rowSelectMatrix split).rank := Matrix.rank_mul_le_left _ _

private lemma jacFqTilde0_eq_mul {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    jacFqTilde0 G = rowSelectMatrix split * jacFq0 C := by
  ext j r
  rw [jacFqTilde0_apply, Matrix.mul_apply, Finset.sum_eq_single (split.configEquiv (Sum.inr j))]
  · simp [rowSelectMatrix, Matrix.of_apply]
  · intro i _ hne; simp [rowSelectMatrix, Matrix.of_apply, Ne.symm hne]
  · intro hnotmem; exact (hnotmem (Finset.mem_univ _)).elim

private lemma jacFqTilde2_eq_mul {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    jacFqTilde2 G = rowSelectMatrix split * jacFq2 C := by
  ext j r
  rw [jacFqTilde2_apply, Matrix.mul_apply, Finset.sum_eq_single (split.configEquiv (Sum.inr j))]
  · simp [rowSelectMatrix, Matrix.of_apply]
  · intro i _ hne; simp [rowSelectMatrix, Matrix.of_apply, Ne.symm hne]
  · intro hnotmem; exact (hnotmem (Finset.mem_univ _)).elim

/-- Rank bounds on `∂_y F_{q̃}|_{y_s}` (line 416 of `main.tex`): omitting `k` rows from the rank
`p - 1` matrix `∂_y F_q|_{y_s}` yields `rank(∂_y F_{q̃}|_{y_s}) ∈ {p - k, p - k - 1}`. -/
theorem gen_rank_FqTilde0_bounds {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    (jacFqTilde0 G).rank = p - k ∨ (jacFqTilde0 G).rank = p - k - 1 := by
  have hle : (jacFqTilde0 G).rank ≤ p - k := by
    simpa using Matrix.rank_le_height (jacFqTilde0 G)
  have hge : p - k - 1 ≤ (jacFqTilde0 G).rank := by
    have hsylv := Matrix.rank_mul_ge (rowSelectMatrix split) (jacFq0 C)
    rw [← jacFqTilde0_eq_mul G, rowSelectMatrix_rank, lem_1_rank_y C, Fintype.card_fin] at hsylv
    have := G.hk1; have := G.hkp; have := C.two_le_p
    omega
  omega

/-- Rank bound `rank(∂_{y_{[2]}} F_{q̃}|_{y_s}) ≤ 1` (line 416 of `main.tex`). -/
theorem gen_rank_FqTilde2_le_one {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split) :
    (jacFqTilde2 G).rank ≤ 1 := by
  rw [jacFqTilde2_eq_mul]
  exact (Matrix.rank_mul_le_right _ _).trans (lem_1_rank_y2 C)

end GeneralizedJacobianStructure

/-! ### 3. Proposition 4: Square Jacobian Regularity Criterion -/

section Proposition4

/-- The `2(p - k) × 2(p - k)` Jacobian matrix `∂_{y_{[0, κ̃ - 1]}} (F_{q̃}, F_{ṽ})|_{y_s}`. -/
@[expose] noncomputable def genStateKappaJacobian {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ)) :
    Matrix (Fin (2 * (p - k))) (Fin (2 * (p - k))) ℝ :=
  flatJacobianMatrix G.flat hκ hweight

lemma genStateKappaJacobian_def {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ)) :
    genStateKappaJacobian G κ hκ hweight = flatJacobianMatrix G.flat hκ hweight := rfl

/-- **Proposition 4**: for any generalized state control system `sys` of
dimension `n` (in particular, any `2(p - k)`-dimensional generalized LC system
`\label{lag_gen_sys_1}`) with flat output `y = φ(x̃, ũ_{[0, l₀]})`, an
`m`-tuple of time derivatives `y_{[κ̃]} = φ_{[κ̃]}(x̃, ũ, ...)` with `κ̃ ≤ R̃` and `#κ̃ = n` can be
introduced as a new input `w̃` by a smooth quasi-static feedback law `ũ = α̃(x̃, w̃, ...)` if and
only if the `n × n` Jacobian matrix `∂_{y_{[0, κ̃ - 1]}} F_{x̃}|_{y₀}` is
regular. -/
theorem prop_4 {n m : ℕ} {sys : GeneralizedDynamics n m} (F : GeneralizedFlatOutput sys)
    (κ : MultiIndex m) (hκ : 0 ≤ κ) (hκR : κ ≤ F.R)
    (hweight : MultiIndex.weight κ = (n : ℤ)) :
    (∃ (M : ℕ) (fb : QuasiStaticFeedback n m M),
      IsLinearizingFeedback sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap κ hκ M fb) ↔
    IsUnit (flatJacobianMatrix F hκ hweight) :=
  ⟨fun hex ↦ isUnit_flatJacobianMatrix_of_linearlyIndependentOutputDiffs F κ hκ hκR hweight
      (thm_3_necessity F κ hκ hex),
   fun hJ ↦ exists_quasiStaticFeedback_of_isUnit_jacobian F κ hκ hκR hweight hJ⟩

/-- Specialization of Proposition 4 to a `GeneralizedLCSystem C split` with
`2(p - k)`-dimensional generalized state `(q̃, ṽ)` and equilibrium Jacobian
`genStateKappaJacobian`. -/
theorem prop_4_lc {p k : ℕ} {C : ConfigFlatClassicalLC p}
    {split : ActuationSplit p (p - 1) k} (G : GeneralizedLCSystem C split)
    (κ : MultiIndex (p - 1)) (hκ : 0 ≤ κ) (hκR : κ ≤ G.flat.R)
    (hweight : MultiIndex.weight κ = ((2 * (p - k) : ℕ) : ℤ)) :
    (∃ (M : ℕ) (fb : QuasiStaticFeedback (2 * (p - k)) (p - 1) M),
      IsLinearizingFeedback G.sys G.flat.x₀ G.flat.uSeq₀ G.flat.ySeq₀
        G.flat.hB_le G.flat.outputMap κ hκ M fb) ↔
    IsUnit (genStateKappaJacobian G κ hκ hweight) :=
  prop_4 G.flat κ hκ hκR hweight

end Proposition4

end Papers.arxiv_2402_05023
