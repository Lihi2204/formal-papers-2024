module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumBinSearch

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.QuantumQAE
import Papers.lipics_stacs_2024_39.QuantumStep

/-!
# Conditional Branching and Weight-Dispatch Multiplexers (`altCond`, `altWeightExchange`)

Implements:
- `altCond`: sequential quantum conditional (`acceptProb = pS * pL + (1 - pS) * pR`) with
  additive round count `PS.rounds.length + 2 + PL.rounds.length`.
- `altWeightExchange`: Hamming-weight exchange (`3 * Nat.clog 2 (n + 1)` rounds) followed by
  coherent controlled execution of `Q (|x|, |y|)`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Quantum Finset

/-! ### Helper Tensor-Slot Unitaries -/

private noncomputable def fiberLift {κ α γ : Type*} [Fintype κ] [Fintype α] [Fintype γ]
    (e : (κ × α) ≃ γ)
    (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ γ :=
  conjUnitary e (controlledFiberUnitary U)

private theorem fiberLift_ofLp {κ α γ : Type*} [Fintype κ] [Fintype α] [Fintype γ]
    (e : (κ × α) ≃ γ) (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (ψ : EuclideanSpace ℂ γ) (k : κ) (a : α) :
    (fiberLift e U ψ).ofLp (e (k, a)) =
      (U k (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e (k, a')))).ofLp a := by
  dsimp only [fiberLift]
  rw [conjUnitary_apply, e.symm_apply_apply, controlledFiberUnitary_apply]
  congr 2

private theorem fiberLift_ofLp_mul {κ α γ : Type*} [Fintype κ] [Fintype α] [Fintype γ]
    (e : (κ × α) ≃ γ) (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (ψ : EuclideanSpace ℂ γ) (k : κ) (a : α) (s : ℂ) (φ : EuclideanSpace ℂ α)
    (hψ : ∀ a', ψ.ofLp (e (k, a')) = s * φ.ofLp a') :
    (fiberLift e U ψ).ofLp (e (k, a)) = s * (U k φ).ofLp a := by
  rw [fiberLift_ofLp]
  have hvec : (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e (k, a'))) = s • φ := by
    ext a'; simp [hψ a']
  rw [hvec, (U k).map_smul]; rfl

private theorem measureProb_filter_univ {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (S : Finset (Bool × β)) :
    measureProb ψ (@Finset.filter _ (fun p : α × Bool × β ↦ (p.2.1, p.2.2) ∈ S)
        (Classical.decPred _) Finset.univ) =
      ∑ a : α, ∑ c : Bool, ∑ b : β,
        @ite ℝ ((c, b) ∈ S) (Classical.propDecidable _) (‖ψ.ofLp (a, c, b)‖ ^ 2) 0 := by
  classical
  rw [measureProb, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]

private theorem genLiftAliceWs_ofLp_mul {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (a : α) (c : Bool) (b : β)
    (s : ℂ) (φ : EuclideanSpace ℂ α) (hψ : ∀ a', ψ.ofLp (a', c, b) = s * φ.ofLp a') :
    (genLiftAliceWs U ψ).ofLp (a, c, b) = s * (U φ).ofLp a := by
  change (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b))).ofLp a = _
  have hvec : (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b)) = s • φ := by
    ext a'; simp [hψ a']
  rw [hvec, U.map_smul]; rfl

private theorem genLiftBobWs_ofLp_mul {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (a : α) (c : Bool) (b : β)
    (s : ℂ) (φ : EuclideanSpace ℂ β) (hψ : ∀ b', ψ.ofLp (a, c, b') = s * φ.ofLp b') :
    (genLiftBobWs V ψ).ofLp (a, c, b) = s * (V φ).ofLp b := by
  change (V (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b'))).ofLp b = _
  have hvec : (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b')) = s • φ := by
    ext b'; simp [hψ b']
  rw [hvec, V.map_smul]; rfl

/-! ### Conditional Branching (`altCond`) -/

section AltCond

private def condAliceWsEquiv (dAS dAL dAR : ℕ) :
    ((Bool × Fin dAL × Fin dAR) × Fin dAS) ≃ (Fin dAS × Bool × Fin dAL × Fin dAR) :=
  ⟨fun p ↦ (p.2, p.1.1, p.1.2.1, p.1.2.2),
   fun q ↦ ((q.2.1, q.2.2.1, q.2.2.2), q.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condAliceLeftWsEquiv (dAS dAL dAR : ℕ) :
    ((Fin dAS × Bool × Fin dAR) × Fin dAL) ≃ (Fin dAS × Bool × Fin dAL × Fin dAR) :=
  ⟨fun p ↦ (p.1.1, p.1.2.1, p.2, p.1.2.2),
   fun q ↦ ((q.1, q.2.1, q.2.2.2), q.2.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condAliceRightWsEquiv (dAS dAL dAR : ℕ) :
    ((Fin dAS × Bool × Fin dAL) × Fin dAR) ≃ (Fin dAS × Bool × Fin dAL × Fin dAR) :=
  ⟨fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2),
   fun q ↦ ((q.1, q.2.1, q.2.2.1), q.2.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobWsEquiv (dBS dBL dBR : ℕ) :
    ((Bool × Bool × Fin dBL × Fin dBR) × Fin dBS) ≃
      (Fin dBS × Bool × Bool × Fin dBL × Fin dBR) :=
  ⟨fun p ↦ (p.2, p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2),
   fun q ↦ ((q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2), q.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobLeftWsEquiv (dBS dBL dBR : ℕ) :
    ((Fin dBS × Bool × Bool × Fin dBR) × Fin dBL) ≃
      (Fin dBS × Bool × Bool × Fin dBL × Fin dBR) :=
  ⟨fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.2, p.1.2.2.2),
   fun q ↦ ((q.1, q.2.1, q.2.2.1, q.2.2.2.2), q.2.2.2.1), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobRightWsEquiv (dBS dBL dBR : ℕ) :
    ((Fin dBS × Bool × Bool × Fin dBL) × Fin dBR) ≃
      (Fin dBS × Bool × Bool × Fin dBL × Fin dBR) :=
  ⟨fun p ↦ (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2),
   fun q ↦ ((q.1, q.2.1, q.2.2.1, q.2.2.2.1), q.2.2.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condAliceChSEquiv (dAS dAL dAR : ℕ) :
    ((Bool × Fin dAL × Fin dAR) × (Fin dAS × Bool)) ≃
      ((Fin dAS × Bool × Fin dAL × Fin dAR) × Bool) :=
  ⟨fun p ↦ ((p.2.1, p.1.1, p.1.2.1, p.1.2.2), p.2.2),
   fun q ↦ ((q.1.2.1, q.1.2.2.1, q.1.2.2.2), (q.1.1, q.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobChSEquiv (dBS dBL dBR : ℕ) :
    ((Bool × Bool × Fin dBL × Fin dBR) × (Bool × Fin dBS)) ≃
      (Bool × (Fin dBS × Bool × Bool × Fin dBL × Fin dBR)) :=
  ⟨fun p ↦ (p.2.1, (p.2.2, p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2)),
   fun q ↦ ((q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2), (q.1, q.2.1)),
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condAliceChBranchEquiv (dAS dAL dAR : ℕ) :
    Bool × ((Fin dAS × Fin dAL × Fin dAR) × Bool) ≃
      ((Fin dAS × Bool × Fin dAL × Fin dAR) × Bool) :=
  ⟨fun p ↦ ((p.2.1.1, p.1, p.2.1.2.1, p.2.1.2.2), p.2.2),
   fun q ↦ (q.1.2.1, ((q.1.1, q.1.2.2.1, q.1.2.2.2), q.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condAliceInnerL (dAS dAL dAR : ℕ) :
    (Fin dAS × Fin dAR) × (Fin dAL × Bool) ≃ ((Fin dAS × Fin dAL × Fin dAR) × Bool) :=
  ⟨fun p ↦ ((p.1.1, p.2.1, p.1.2), p.2.2),
   fun q ↦ ((q.1.1, q.1.2.2), (q.1.2.1, q.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condAliceInnerR (dAS dAL dAR : ℕ) :
    (Fin dAS × Fin dAL) × (Fin dAR × Bool) ≃ ((Fin dAS × Fin dAL × Fin dAR) × Bool) :=
  ⟨fun p ↦ ((p.1.1, p.1.2, p.2.1), p.2.2),
   fun q ↦ ((q.1.1, q.1.2.1), (q.1.2.2, q.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobChBranchEquiv (dBS dBL dBR : ℕ) :
    Bool × (Bool × (Fin dBS × Bool × Fin dBL × Fin dBR)) ≃
      (Bool × (Fin dBS × Bool × Bool × Fin dBL × Fin dBR)) :=
  ⟨fun p ↦ (p.2.1, (p.2.2.1, p.2.2.2.1, p.1, p.2.2.2.2.1, p.2.2.2.2.2)),
   fun q ↦ (q.2.2.2.1, (q.1, (q.2.1, q.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2))),
   fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobInnerL (dBS dBL dBR : ℕ) :
    (Fin dBS × Bool × Fin dBR) × (Bool × Fin dBL) ≃
      (Bool × (Fin dBS × Bool × Fin dBL × Fin dBR)) :=
  ⟨fun p ↦ (p.2.1, (p.1.1, p.1.2.1, p.2.2, p.1.2.2)),
   fun q ↦ ((q.2.1, q.2.2.1, q.2.2.2.2), (q.1, q.2.2.2.1)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condBobInnerR (dBS dBL dBR : ℕ) :
    (Fin dBS × Bool × Fin dBL) × (Bool × Fin dBR) ≃
      (Bool × (Fin dBS × Bool × Fin dBL × Fin dBR)) :=
  ⟨fun p ↦ (p.2.1, (p.1.1, p.1.2.1, p.1.2.2, p.2.2)),
   fun q ↦ ((q.2.1, q.2.2.1, q.2.2.2.1), (q.1, q.2.2.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def condGluePerm1 {dBS dBL dBR : ℕ} (accS : Finset (Bool × Fin dBS)) :
    (Bool × (Fin dBS × Bool × Bool × Fin dBL × Fin dBR)) ≃
      (Bool × (Fin dBS × Bool × Bool × Fin dBL × Fin dBR)) :=
  ⟨fun p ↦ let ans := decide ((p.1, p.2.1) ∈ accS)
     (p.2.2.1 ^^ ans, (p.2.1, p.1, p.2.2.2.1 ^^ ans, p.2.2.2.2)),
   fun q ↦ let ans := decide ((q.2.2.1, q.2.1) ∈ accS)
     (q.2.2.1, (q.2.1, q.1 ^^ ans, q.2.2.2.1 ^^ ans, q.2.2.2.2)),
   fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩

private def condGluePerm2 (dAS dAL dAR : ℕ) :
    ((Fin dAS × Bool × Fin dAL × Fin dAR) × Bool) ≃
      ((Fin dAS × Bool × Fin dAL × Fin dAR) × Bool) :=
  ⟨fun p ↦ ((p.1.1, p.1.2.1 ^^ p.2, p.1.2.2), p.2),
   fun q ↦ ((q.1.1, q.1.2.1 ^^ q.2, q.1.2.2), q.2),
   fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩

private def condGluePerm3 (dBS dBL dBR : ℕ) :
    (Bool × (Fin dBS × Bool × Bool × Fin dBL × Fin dBR)) ≃
      (Bool × (Fin dBS × Bool × Bool × Fin dBL × Fin dBR)) :=
  ⟨fun p ↦ (p.1 ^^ p.2.2.2.1, p.2),
   fun q ↦ (q.1 ^^ q.2.2.2.1, q.2),
   fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩

/-- Conditional quantum protocol `altCond PS PL PR`: executes `PS`, branches coherently on
`PS`'s measurement outcome into `PL` (`true`) or `PR` (`false`). -/
noncomputable def AltQuantumProto.altCond {X Y : Type*} (PS PL PR : AltQuantumProto X Y)
    (_heq : PL.rounds.length = PR.rounds.length) : AltQuantumProto X Y :=
  let α := Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA
  let β := Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let initA_vec : EuclideanSpace ℂ α :=
    WithLp.toLp 2 fun a ↦
      PS.initA_vec.ofLp a.1 * (if a.2.1 then 0 else 1) *
        PL.initA_vec.ofLp a.2.2.1 * PR.initA_vec.ofLp a.2.2.2
  let initB_vec : EuclideanSpace ℂ β :=
    WithLp.toLp 2 fun b ↦
      PS.initB_vec.ofLp b.1 * (if b.2.1 then 0 else 1) * (if b.2.2.1 then 0 else 1) *
        PL.initB_vec.ofLp b.2.2.2.1 * PR.initB_vec.ofLp b.2.2.2.2
  have hA : ‖initA_vec‖ = 1 := by
    have hsq : ‖initA_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      dsimp only [α, initA_vec]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
        mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add,
        norm_one, one_pow, mul_one, norm_mul, mul_pow]
      have h1 : ∀ aS aL,
          ∑ aR : Fin PR.dA,
            (‖PS.initA_vec.ofLp aS‖ ^ 2 * ‖PL.initA_vec.ofLp aL‖ ^ 2) *
              ‖PR.initA_vec.ofLp aR‖ ^ 2 =
            ‖PS.initA_vec.ofLp aS‖ ^ 2 * ‖PL.initA_vec.ofLp aL‖ ^ 2 := fun aS aL ↦ by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, PR.norm_initA, one_pow, mul_one]
      have h2 : ∀ aS,
          ∑ aL : Fin PL.dA, ∑ aR : Fin PR.dA,
            (‖PS.initA_vec.ofLp aS‖ ^ 2 * ‖PL.initA_vec.ofLp aL‖ ^ 2) *
              ‖PR.initA_vec.ofLp aR‖ ^ 2 =
            ‖PS.initA_vec.ofLp aS‖ ^ 2 := fun aS ↦ by
        simp_rw [h1 aS, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, PL.norm_initA, one_pow,
          mul_one]
      simp_rw [h2, ← EuclideanSpace.norm_sq_eq, PS.norm_initA, one_pow]
    nlinarith [norm_nonneg initA_vec]
  have hB : ‖initB_vec‖ = 1 := by
    have hsq : ‖initB_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      dsimp only [β, initB_vec]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
        mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add,
        norm_one, one_pow, mul_one, norm_mul, mul_pow]
      have h1 : ∀ bS bL,
          ∑ bR : Fin PR.dB,
            (‖PS.initB_vec.ofLp bS‖ ^ 2 * ‖PL.initB_vec.ofLp bL‖ ^ 2) *
              ‖PR.initB_vec.ofLp bR‖ ^ 2 =
            ‖PS.initB_vec.ofLp bS‖ ^ 2 * ‖PL.initB_vec.ofLp bL‖ ^ 2 := fun bS bL ↦ by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, PR.norm_initB, one_pow, mul_one]
      have h2 : ∀ bS,
          ∑ bL : Fin PL.dB, ∑ bR : Fin PR.dB,
            (‖PS.initB_vec.ofLp bS‖ ^ 2 * ‖PL.initB_vec.ofLp bL‖ ^ 2) *
              ‖PR.initB_vec.ofLp bR‖ ^ 2 =
            ‖PS.initB_vec.ofLp bS‖ ^ 2 := fun bS ↦ by
        simp_rw [h1 bS, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, PL.norm_initB, one_pow,
          mul_one]
      simp_rw [h2, ← EuclideanSpace.norm_sq_eq, PS.norm_initB, one_pow]
    nlinarith [norm_nonneg initB_vec]
  let initA : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) := fun x ↦
    ((fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PS.initA x).trans
      (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PL.initA x)).trans
      (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PR.initA x)
  let initB : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) := fun y ↦
    ((fiberLift (condBobWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.initB y).trans
      (fiberLift (condBobLeftWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PL.initB y)).trans
      (fiberLift (condBobRightWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PR.initB y)
  let phase1 := PS.rounds.map fun r ↦
    (fun x ↦ fiberLift (condAliceChSEquiv PS.dA PL.dA PR.dA) fun _ ↦ r.1 x,
     fun y ↦ fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ r.2 y)
  let glue :=
    [ (fun _ ↦ LinearIsometryEquiv.refl _ _,
       fun y ↦ (fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.finalB y).trans
         (permUnitary (condGluePerm1 (PS.accept y)))),
      (fun _ ↦ permUnitary (condGluePerm2 PS.dA PL.dA PR.dA),
       fun _ ↦ permUnitary (condGluePerm3 PS.dB PL.dB PR.dB)) ]
  let phase2 := (PL.rounds.zip PR.rounds).map fun (rL, rR) ↦
    (fun x ↦ fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
        if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
        else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x,
     fun y ↦ fiberLift (condBobChBranchEquiv PS.dB PL.dB PR.dB) fun b ↦
        if b then fiberLift (condBobInnerL PS.dB PL.dB PR.dB) fun _ ↦ rL.2 y
        else fiberLift (condBobInnerR PS.dB PL.dB PR.dB) fun _ ↦ rR.2 y)
  let finalB : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)) := fun y ↦
    fiberLift (condBobChBranchEquiv PS.dB PL.dB PR.dB) fun b ↦
      if b then fiberLift (condBobInnerL PS.dB PL.dB PR.dB) fun _ ↦ PL.finalB y
      else fiberLift (condBobInnerR PS.dB PL.dB PR.dB) fun _ ↦ PR.finalB y
  let accept : Y → Finset (Bool × β) := fun y ↦ by
    classical
    exact Finset.univ.filter fun cb ↦
      if cb.2.2.2.1 then (cb.1, cb.2.2.2.2.1) ∈ PL.accept y else (cb.1, cb.2.2.2.2.2) ∈ PR.accept y
  mkAltProto eA eB initA_vec initB_vec hA hB initA initB (phase1 ++ glue ++ phase2) finalB accept

private theorem alt_finalState_eq {X Y : Type*} (P : AltQuantumProto X Y) (x : X) (y : Y) :
    P.toQuantumProtocol.finalState x y =
      genLiftBobCh (P.finalB y) (genRoundsState x y P.rounds
        (genLiftBobWs (P.initB y) (genLiftAliceWs (P.initA x)
          (genInitState P.initA_vec P.initB_vec)))) := by
  change liftBobChannel (P.finalB y)
      ((P.rounds.flatMap fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]).foldl
        (fun ψ s ↦ applyStep x y s ψ)
        (liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x)
          (WithLp.toLp 2 fun p : Fin P.dA × Bool × Fin P.dB ↦
            if p.2.1 then 0 else P.initA_vec.ofLp p.1 * P.initB_vec.ofLp p.2.2)))) = _
  rw [foldl_applyStep_eq_stepsUnitary]
  have hinit : liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x)
      (WithLp.toLp 2 fun p : Fin P.dA × Bool × Fin P.dB ↦
        if p.2.1 then 0 else P.initA_vec.ofLp p.1 * P.initB_vec.ofLp p.2.2)) =
      genLiftBobWs (P.initB y) (genLiftAliceWs (P.initA x)
        (genInitState P.initA_vec P.initB_vec)) := by
    ext ⟨a, c, b⟩
    cases c <;> rfl
  rw [hinit]
  have hsteps : ∀ (rs : List _) (ψ : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB)),
      stepsUnitary x y (rs.flatMap fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]) ψ =
        genRoundsState x y rs ψ := by
    intro rs
    induction rs with
    | nil => intro ψ; rfl
    | cons r rest ih =>
      intro ψ
      rw [List.flatMap_cons, stepsUnitary_append]
      exact ih _
  exact congrArg (liftBobChannel (P.finalB y)) (hsteps P.rounds _)

theorem AltQuantumProto.rounds_length_altCond {X Y : Type*} (PS PL PR : AltQuantumProto X Y)
    (heq : PL.rounds.length = PR.rounds.length) :
    (AltQuantumProto.altCond PS PL PR heq).rounds.length =
      PS.rounds.length + 2 + PL.rounds.length := by
  dsimp only [AltQuantumProto.altCond]
  erw [rounds_length_mkAltProto]
  rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_zip]
  simp [heq]

private noncomputable def condPsi0 {X Y : Type*} (P : AltQuantumProto X Y) (x : X) (y : Y) :
    EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB) :=
  genLiftBobWs (P.initB y) (genLiftAliceWs (P.initA x) (genInitState P.initA_vec P.initB_vec))

private noncomputable def condPhase1Lift {X Y : Type*} (PS PL PR : AltQuantumProto X Y)
    (r : (X → (EuclideanSpace ℂ (Fin PS.dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin PS.dA × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × Fin PS.dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin PS.dB)))) :
    (X → (EuclideanSpace ℂ ((Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) × Bool))) ×
    (Y → (EuclideanSpace ℂ (Bool × Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB))) :=
  (fun x' ↦ fiberLift (condAliceChSEquiv PS.dA PL.dA PR.dA) fun _ ↦ r.1 x',
   fun y' ↦ fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ r.2 y')

private theorem cond_hst0 {X Y : Type*} (PS PL PR : AltQuantumProto X Y) (x : X) (y : Y) :
    let α := Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA
    let β := Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB
    let initA0 : EuclideanSpace ℂ α := WithLp.toLp 2 fun a ↦
      PS.initA_vec.ofLp a.1 * (if a.2.1 then 0 else 1) *
        PL.initA_vec.ofLp a.2.2.1 * PR.initA_vec.ofLp a.2.2.2
    let initB0 : EuclideanSpace ℂ β := WithLp.toLp 2 fun b ↦
      PS.initB_vec.ofLp b.1 * (if b.2.1 then 0 else 1) * (if b.2.2.1 then 0 else 1) *
        PL.initB_vec.ofLp b.2.2.2.1 * PR.initB_vec.ofLp b.2.2.2.2
    let st0 := genLiftBobWs
      (((fiberLift (condBobWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.initB y).trans
        (fiberLift (condBobLeftWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PL.initB y)).trans
        (fiberLift (condBobRightWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PR.initB y))
      (genLiftAliceWs
        (((fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PS.initA x).trans
          (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PL.initA x)).trans
          (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PR.initA x))
        (genInitState initA0 initB0))
    ∀ aS brA aL aR ch bS trB brB bL bR,
      st0.ofLp ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        if brA = false ∧ trB = false ∧ brB = false then
          (condPsi0 PS x y).ofLp (aS, ch, bS) * (PL.initA x PL.initA_vec).ofLp aL *
            (PR.initA x PR.initA_vec).ofLp aR * (PL.initB y PL.initB_vec).ofLp bL *
            (PR.initB y PR.initB_vec).ofLp bR
        else 0 := by
  classical
  intro α β initA0 initB0 st0 aS brA aL aR ch bS trB brB bL bR
  let uL := PL.initA x PL.initA_vec
  let vL := PL.initB y PL.initB_vec
  let uR := PR.initA x PR.initA_vec
  let vR := PR.initB y PR.initB_vec
  have hψ0S : (condPsi0 PS x y).ofLp (aS, ch, bS) =
      if ch then 0
      else (PS.initA x PS.initA_vec).ofLp aS * (PS.initB y PS.initB_vec).ofLp bS := by
    cases ch
    · dsimp only [condPsi0]
      have hstepA : ∀ b',
          (genLiftAliceWs (PS.initA x) (genInitState PS.initA_vec PS.initB_vec)).ofLp (aS, false,
            b') =
            (PS.initA x PS.initA_vec).ofLp aS * PS.initB_vec.ofLp b' := fun b' ↦ by
        rw [genLiftAliceWs_ofLp]
        simp_rw [genInitState_ofLp]
        have hva : (WithLp.toLp 2 fun a' ↦
              if (false : Bool) then (0 : ℂ) else PS.initA_vec.ofLp a' * PS.initB_vec.ofLp b') =
            PS.initB_vec.ofLp b' • PS.initA_vec := by
          ext a'; simp [mul_comm]
        rw [hva, (PS.initA x).map_smul]; simp [mul_comm]
      exact genLiftBobWs_ofLp_mul (PS.initB y) _ aS false bS
        ((PS.initA x PS.initA_vec).ofLp aS) PS.initB_vec hstepA
    · have h0a : ∀ b',
          (genLiftAliceWs (PS.initA x) (genInitState PS.initA_vec PS.initB_vec)).ofLp
            (aS, true, b') = 0 := fun b' ↦ by
        rw [genLiftAliceWs_ofLp]
        have hvec : (WithLp.toLp 2 fun a' ↦
            (genInitState PS.initA_vec PS.initB_vec).ofLp (a', true, b')) = 0 := by
          ext a'; rw [genInitState_ofLp]; simp
        rw [hvec, (PS.initA x).map_zero]; rfl
      have h0b := genLiftBobWs_ofLp_mul (PS.initB y)
        (genLiftAliceWs (PS.initA x) (genInitState PS.initA_vec PS.initB_vec))
        aS true bS 0 PS.initB_vec (fun b' ↦ by simp [h0a b'])
      simpa [condPsi0] using h0b
  have hA1 : ∀ (bS' : Fin PS.dB) (trB' brB' : Bool) (bL' : Fin PL.dB) (bR' : Fin PR.dB),
      (genLiftAliceWs
        (((fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PS.initA x).trans
          (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PL.initA x)).trans
          (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PR.initA x))
        (genInitState initA0 initB0)).ofLp ((aS, brA, aL, aR), ch, (bS', trB', brB', bL', bR')) =
        if brA = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
          (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
            (PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR')
        else 0 := by
    intro bS' trB' brB' bL' bR'
    let stA0 : EuclideanSpace ℂ (Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) :=
      WithLp.toLp 2 fun a' ↦ (genInitState initA0 initB0).ofLp (a', ch, (bS', trB', brB', bL', bR'))
    have hstA0_eq : ∀ a', stA0.ofLp a' =
        (if ch = false ∧ trB' = false ∧ brB' = false then
          PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' else 0) *
        (if a'.2.1 = false then PS.initA_vec.ofLp a'.1 * PL.initA_vec.ofLp a'.2.2.1 *
          PR.initA_vec.ofLp a'.2.2.2 else 0) := by
      intro a'
      cases ch <;> cases trB' <;> cases brB' <;> cases ha2 : a'.2.1 <;>
        simp [stA0, genInitState_ofLp, initA0, initB0, ha2]; ring
    let φ1 := fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PS.initA x) stA0
    have hφ1 : ∀ a', φ1.ofLp a' =
        (if a'.2.1 = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
          PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' *
            PL.initA_vec.ofLp a'.2.2.1 * PR.initA_vec.ofLp a'.2.2.2 else 0) *
        (PS.initA x PS.initA_vec).ofLp a'.1 := by
      intro ⟨aS', brA', aL', aR'⟩
      change (fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PS.initA x) stA0).ofLp
        (condAliceWsEquiv PS.dA PL.dA PR.dA ((brA', aL', aR'), aS')) = _
      refine (fiberLift_ofLp_mul (condAliceWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PS.initA x) stA0
        (brA', aL', aR') aS'
        (if brA' = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
          PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' *
            PL.initA_vec.ofLp aL' * PR.initA_vec.ofLp aR' else 0)
        PS.initA_vec fun a'' ↦ ?_).trans ?_
      · rw [hstA0_eq]
        cases ch <;> cases trB' <;> cases brB' <;> cases brA' <;>
          simp [condAliceWsEquiv]; ring
      · cases ch <;> cases trB' <;> cases brB' <;> cases brA' <;>
          simp [condAliceWsEquiv]
    let φ2 := fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PL.initA x) φ1
    have hφ2 : ∀ a', φ2.ofLp a' =
        (if a'.2.1 = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
          PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' *
            (PS.initA x PS.initA_vec).ofLp a'.1 * PR.initA_vec.ofLp a'.2.2.2 else 0) *
        uL.ofLp a'.2.2.1 := by
      intro ⟨aS', brA', aL', aR'⟩
      change (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PL.initA x) φ1).ofLp
        (condAliceLeftWsEquiv PS.dA PL.dA PR.dA ((aS', brA', aR'), aL')) = _
      refine (fiberLift_ofLp_mul (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PL.initA x) φ1
        (aS', brA', aR') aL'
        (if brA' = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
          PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' *
            (PS.initA x PS.initA_vec).ofLp aS' * PR.initA_vec.ofLp aR' else 0)
        PL.initA_vec fun a'' ↦ ?_).trans ?_
      · rw [hφ1]
        cases ch <;> cases trB' <;> cases brB' <;> cases brA' <;>
          simp [condAliceLeftWsEquiv]; ring
      · cases ch <;> cases trB' <;> cases brB' <;> cases brA' <;>
          simp [uL, condAliceLeftWsEquiv]
    let φ3 := fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PR.initA x) φ2
    change φ3.ofLp (aS, brA, aL, aR) = _
    change (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PR.initA x) φ2).ofLp
      (condAliceRightWsEquiv PS.dA PL.dA PR.dA ((aS, brA, aL), aR)) = _
    refine (fiberLift_ofLp_mul (condAliceRightWsEquiv PS.dA PL.dA PR.dA) (fun _ ↦ PR.initA x) φ2
      (aS, brA, aL) aR
      (if brA = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
        PS.initB_vec.ofLp bS' * PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' *
          (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL else 0)
      PR.initA_vec fun a'' ↦ ?_).trans ?_
    · rw [hφ2]
      cases ch <;> cases trB' <;> cases brB' <;> cases brA <;>
        simp [condAliceRightWsEquiv]; ring
    · cases ch <;> cases trB' <;> cases brB' <;> cases brA <;>
        simp [uR, condAliceRightWsEquiv]; ring
  dsimp only [st0]
  let stA := genLiftAliceWs
    (((fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PS.initA x).trans
      (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PL.initA x)).trans
      (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PR.initA x))
    (genInitState initA0 initB0)
  let stB0 : EuclideanSpace ℂ β := WithLp.toLp 2 fun b' ↦ stA.ofLp ((aS, brA, aL, aR), ch, b')
  have hstB0 : ∀ b', stB0.ofLp b' =
      (if brA = false ∧ ch = false ∧ b'.2.1 = false ∧ b'.2.2.1 = false then
        (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
          PL.initB_vec.ofLp b'.2.2.2.1 * PR.initB_vec.ofLp b'.2.2.2.2 else 0) *
      PS.initB_vec.ofLp b'.1 := by
    intro b'
    change stA.ofLp ((aS, brA, aL, aR), ch, b') = _
    rw [hA1]
    cases brA <;> cases ch <;> cases b'.2.1 <;> cases b'.2.2.1 <;> simp; ring
  let ψB1 := fiberLift (condBobWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PS.initB y) stB0
  have hψB1 : ∀ b', ψB1.ofLp b' =
      (if brA = false ∧ ch = false ∧ b'.2.1 = false ∧ b'.2.2.1 = false then
        (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
          (PS.initB y PS.initB_vec).ofLp b'.1 * PR.initB_vec.ofLp b'.2.2.2.2 else 0) *
      PL.initB_vec.ofLp b'.2.2.2.1 := by
    intro ⟨bS', trB', brB', bL', bR'⟩
    change (fiberLift (condBobWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PS.initB y) stB0).ofLp
      (condBobWsEquiv PS.dB PL.dB PR.dB ((trB', brB', bL', bR'), bS')) = _
    refine (fiberLift_ofLp_mul (condBobWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PS.initB y) stB0
      (trB', brB', bL', bR') bS'
      (if brA = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
        (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
          PL.initB_vec.ofLp bL' * PR.initB_vec.ofLp bR' else 0)
      PS.initB_vec fun b'' ↦ ?_).trans ?_
    · rw [hstB0]
      cases brA <;> cases ch <;> cases trB' <;> cases brB' <;>
        simp [condBobWsEquiv]
    · cases brA <;> cases ch <;> cases trB' <;> cases brB' <;>
        simp [condBobWsEquiv]; ring
  let ψB2 := fiberLift (condBobLeftWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PL.initB y) ψB1
  have hψB2 : ∀ b', ψB2.ofLp b' =
      (if brA = false ∧ ch = false ∧ b'.2.1 = false ∧ b'.2.2.1 = false then
        (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
          (PS.initB y PS.initB_vec).ofLp b'.1 * vL.ofLp b'.2.2.2.1 else 0) *
      PR.initB_vec.ofLp b'.2.2.2.2 := by
    intro ⟨bS', trB', brB', bL', bR'⟩
    change (fiberLift (condBobLeftWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PL.initB y) ψB1).ofLp
      (condBobLeftWsEquiv PS.dB PL.dB PR.dB ((bS', trB', brB', bR'), bL')) = _
    refine (fiberLift_ofLp_mul (condBobLeftWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PL.initB y) ψB1
      (bS', trB', brB', bR') bL'
      (if brA = false ∧ ch = false ∧ trB' = false ∧ brB' = false then
        (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
          (PS.initB y PS.initB_vec).ofLp bS' * PR.initB_vec.ofLp bR' else 0)
      PL.initB_vec fun b'' ↦ ?_).trans ?_
    · rw [hψB1]
      cases brA <;> cases ch <;> cases trB' <;> cases brB' <;>
        simp [condBobLeftWsEquiv]
    · cases brA <;> cases ch <;> cases trB' <;> cases brB' <;>
        simp [vL, condBobLeftWsEquiv]; ring
  let ψB3 := fiberLift (condBobRightWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PR.initB y) ψB2
  change ψB3.ofLp (bS, trB, brB, bL, bR) = _
  change (fiberLift (condBobRightWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PR.initB y) ψB2).ofLp
    (condBobRightWsEquiv PS.dB PL.dB PR.dB ((bS, trB, brB, bL), bR)) = _
  refine (fiberLift_ofLp_mul (condBobRightWsEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PR.initB y) ψB2
    (bS, trB, brB, bL) bR
    (if brA = false ∧ ch = false ∧ trB = false ∧ brB = false then
      (PS.initA x PS.initA_vec).ofLp aS * uL.ofLp aL * uR.ofLp aR *
        (PS.initB y PS.initB_vec).ofLp bS * vL.ofLp bL else 0)
    PR.initB_vec fun b'' ↦ ?_).trans ?_
  · rw [hψB2]
    cases brA <;> cases ch <;> cases trB <;> cases brB <;>
      simp [condBobRightWsEquiv]
  · rw [hψ0S]
    cases brA <;> cases ch <;> cases trB <;> cases brB <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, and_true,
        true_and, zero_mul, uL, uR, vL]; ring

private theorem cond_hphase1 {X Y : Type*} (PS PL PR : AltQuantumProto X Y) (x : X) (y : Y)
    (uL : EuclideanSpace ℂ (Fin PL.dA)) (uR : EuclideanSpace ℂ (Fin PR.dA))
    (vL : EuclideanSpace ℂ (Fin PL.dB)) (vR : EuclideanSpace ℂ (Fin PR.dB))
    (rs : List ((X →
      (EuclideanSpace ℂ (Fin PS.dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin PS.dA × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × Fin PS.dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin PS.dB)))))
    (φ : EuclideanSpace ℂ (Fin PS.dA × Bool × Fin PS.dB))
    (ψ : EuclideanSpace ℂ ((Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) × Bool ×
      (Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB)))
    (hψ : ∀ aS brA aL aR ch bS trB brB bL bR,
      ψ.ofLp ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        if brA = false ∧ trB = false ∧ brB = false then
          φ.ofLp (aS, ch, bS) * uL.ofLp aL * uR.ofLp aR * vL.ofLp bL * vR.ofLp bR
        else 0) :
    ∀ aS brA aL aR ch bS trB brB bL bR,
      (genRoundsState x y (rs.map (condPhase1Lift PS PL PR)) ψ).ofLp
          ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        if brA = false ∧ trB = false ∧ brB = false then
          (genRoundsState x y rs φ).ofLp (aS, ch, bS) *
            uL.ofLp aL * uR.ofLp aR * vL.ofLp bL * vR.ofLp bR
        else 0 := by
  induction rs generalizing φ ψ with
  | nil => exact hψ
  | cons r rest ih =>
    simp only [List.map_cons, genRoundsState_cons]
    refine ih (genLiftBobCh (r.2 y) (genLiftAliceCh (r.1 x) φ)) _
      fun aS brA aL aR ch bS trB brB bL bR ↦ ?_
    have ha : ∀ aS' ch' bS',
        (genLiftAliceCh ((condPhase1Lift PS PL PR r).1 x) ψ).ofLp
            ((aS', brA, aL, aR), ch', (bS', trB, brB, bL, bR)) =
          if brA = false ∧ trB = false ∧ brB = false then
            (genLiftAliceCh (r.1 x) φ).ofLp (aS', ch', bS') *
              uL.ofLp aL * uR.ofLp aR * vL.ofLp bL * vR.ofLp bR
          else 0 := fun aS' ch' bS' ↦ by
      rw [genLiftAliceCh_ofLp]
      rw [show ((aS', brA, aL, aR), ch') =
          condAliceChSEquiv PS.dA PL.dA PR.dA ((brA, aL, aR), (aS', ch')) from rfl]
      have hmul := fiberLift_ofLp_mul (condAliceChSEquiv PS.dA PL.dA PR.dA) (fun _ ↦ r.1 x)
        (WithLp.toLp 2 fun q ↦ ψ.ofLp (q.1, q.2, (bS', trB, brB, bL, bR)))
        (brA, aL, aR) (aS', ch')
        (if brA = false ∧ trB = false ∧ brB = false then
          uL.ofLp aL * uR.ofLp aR * vL.ofLp bL * vR.ofLp bR else 0)
        (WithLp.toLp 2 fun q : Fin PS.dA × Bool ↦ φ.ofLp (q.1, q.2, bS'))
        fun ⟨a'', c''⟩ ↦ by
          change ψ.ofLp ((a'', brA, aL, aR), c'', (bS', trB, brB, bL, bR)) = _
          rw [hψ]
          cases brA <;> cases trB <;> cases brB <;> simp; ring
      rw [show (condPhase1Lift PS PL PR r).1 x =
          fiberLift (condAliceChSEquiv PS.dA PL.dA PR.dA) (fun _ ↦ r.1 x) from rfl, hmul]
      cases brA <;> cases trB <;> cases brB <;> simp [genLiftAliceCh_ofLp]; ring
    rw [genLiftBobCh_ofLp]
    rw [show (ch, (bS, trB, brB, bL, bR)) =
        condBobChSEquiv PS.dB PL.dB PR.dB ((trB, brB, bL, bR), (ch, bS)) from rfl]
    have hmul := fiberLift_ofLp_mul (condBobChSEquiv PS.dB PL.dB PR.dB) (fun _ ↦ r.2 y)
      (WithLp.toLp 2 fun q ↦
        (genLiftAliceCh ((condPhase1Lift PS PL PR r).1 x) ψ).ofLp ((aS, brA, aL, aR), q.1, q.2))
      (trB, brB, bL, bR) (ch, bS)
      (if brA = false ∧ trB = false ∧ brB = false then
        uL.ofLp aL * uR.ofLp aR * vL.ofLp bL * vR.ofLp bR else 0)
      (WithLp.toLp 2 fun q : Bool × Fin PS.dB ↦ (genLiftAliceCh (r.1 x) φ).ofLp (aS, q.1, q.2))
      fun ⟨c'', b''⟩ ↦ by
        change (genLiftAliceCh ((condPhase1Lift PS PL PR r).1 x) ψ).ofLp
          ((aS, brA, aL, aR), c'', (b'', trB, brB, bL, bR)) = _
        rw [ha]
        cases brA <;> cases trB <;> cases brB <;> simp; ring
    rw [show (condPhase1Lift PS PL PR r).2 y =
        fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) (fun _ ↦ r.2 y) from rfl, hmul]
    cases brA <;> cases trB <;> cases brB <;> simp [genLiftBobCh_ofLp]; ring

private theorem cond_hphase2 {X Y : Type*} (PS PL PR : AltQuantumProto X Y) (x : X) (y : Y)
    (ψS_fin : EuclideanSpace ℂ (Fin PS.dA × Bool × Fin PS.dB))
    (uL : EuclideanSpace ℂ (Fin PL.dA)) (vL : EuclideanSpace ℂ (Fin PL.dB))
    (uR : EuclideanSpace ℂ (Fin PR.dA)) (vR : EuclideanSpace ℂ (Fin PR.dB))
    (rsL : List ((X →
      (EuclideanSpace ℂ (Fin PL.dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin PL.dA × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × Fin PL.dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin PL.dB)))))
    (rsR : List ((X →
      (EuclideanSpace ℂ (Fin PR.dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin PR.dA × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × Fin PR.dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin PR.dB)))))
    (hl : rsL.length = rsR.length)
    (φL : EuclideanSpace ℂ (Fin PL.dA × Bool × Fin PL.dB))
    (φR : EuclideanSpace ℂ (Fin PR.dA × Bool × Fin PR.dB))
    (ψ : EuclideanSpace ℂ ((Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) × Bool ×
      (Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB)))
    (hψ : ∀ aS brA aL aR ch bS trB brB bL bR,
      ψ.ofLp ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        let ans := decide ((trB, bS) ∈ PS.accept y)
        if brA = ans ∧ brB = ans then
          ψS_fin.ofLp (aS, trB, bS) *
            (if ans then φL.ofLp (aL, ch, bL) * uR.ofLp aR * vR.ofLp bR
             else uL.ofLp aL * vL.ofLp bL * φR.ofLp (aR, ch, bR))
        else 0) :
    ∀ aS brA aL aR ch bS trB brB bL bR,
      (genRoundsState x y ((rsL.zip rsR).map fun (rL, rR) ↦
        (fun x' ↦ fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
          if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x'
          else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x',
         fun y' ↦ fiberLift (condBobChBranchEquiv PS.dB PL.dB PR.dB) fun b ↦
          if b then fiberLift (condBobInnerL PS.dB PL.dB PR.dB) fun _ ↦ rL.2 y'
          else fiberLift (condBobInnerR PS.dB PL.dB PR.dB) fun _ ↦ rR.2 y')) ψ).ofLp
          ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        let ans := decide ((trB, bS) ∈ PS.accept y)
        if brA = ans ∧ brB = ans then
          ψS_fin.ofLp (aS, trB, bS) *
            (if ans then
              (genRoundsState x y rsL φL).ofLp (aL, ch, bL) * uR.ofLp aR * vR.ofLp bR
             else
              uL.ofLp aL * vL.ofLp bL * (genRoundsState x y rsR φR).ofLp (aR, ch, bR))
        else 0 := by
  classical
  induction rsL generalizing rsR φL φR ψ with
  | nil =>
    cases rsR with
    | nil => exact hψ
    | cons _ _ => simp at hl
  | cons rL restL ih =>
    cases rsR with
    | nil => simp at hl
    | cons rR restR =>
      simp only [List.zip_cons_cons, List.map_cons, genRoundsState_cons]
      refine ih restR (Nat.succ.inj hl)
        (genLiftBobCh (rL.2 y) (genLiftAliceCh (rL.1 x) φL))
        (genLiftBobCh (rR.2 y) (genLiftAliceCh (rR.1 x) φR)) _
        fun aS brA aL aR ch bS trB brB bL bR ↦ ?_
      have ha : ∀ aS' brA' aL' aR' ch' bS' trB' brB' bL' bR',
          (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
            if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
            else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS', brA', aL', aR'), ch', (bS', trB', brB', bL', bR')) =
            let ans := decide ((trB', bS') ∈ PS.accept y)
            if brA' = ans ∧ brB' = ans then
              ψS_fin.ofLp (aS', trB', bS') *
                (if ans then (genLiftAliceCh (rL.1 x) φL).ofLp (aL', ch',
                  bL') * uR.ofLp aR' * vR.ofLp bR'
                 else uL.ofLp aL' * vL.ofLp bL' *
                   (genLiftAliceCh (rR.1 x) φR).ofLp (aR', ch', bR'))
            else 0 := fun aS' brA' aL' aR' ch' bS' trB' brB' bL' bR' ↦ by
        rw [genLiftAliceCh_ofLp]
        rw [show ((aS', brA', aL', aR'), ch') =
            condAliceChBranchEquiv PS.dA PL.dA PR.dA (brA', ((aS', aL', aR'), ch')) from rfl]
        rw [fiberLift_ofLp]
        dsimp only [condAliceChBranchEquiv, Equiv.coe_fn_mk]
        cases hbrA : brA' <;> cases hbrB : brB' <;> cases hans : decide ((trB', bS') ∈ PS.accept y)
        · simp only [↓reduceIte, Bool.false_eq_true]
          rw [show ((aS', aL', aR'), ch') =
              condAliceInnerR PS.dA PL.dA PR.dA ((aS', aL'), (aR', ch')) from rfl]
          have hm := fiberLift_ofLp_mul (condAliceInnerR PS.dA PL.dA PR.dA) (fun _ ↦ rR.1 x)
            (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, false, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', false, bL', bR')))
            (aS', aL') (aR', ch') (ψS_fin.ofLp (aS', trB', bS') * uL.ofLp aL' * vL.ofLp bL')
            (WithLp.toLp 2 fun q : Fin PR.dA × Bool ↦ φR.ofLp (q.1, q.2, bR'))
            fun ⟨aR'', c'⟩ ↦ by
              change ψ.ofLp ((aS', false, aL', aR''), c', (bS', trB', false, bL', bR')) = _
              rw [hψ]; simp [hans]; ring
          rw [hm]; simp [genLiftAliceCh_ofLp]; ring
        · have hz : (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, false, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', false, bL', bR'))) =
              0 := by
            ext ⟨⟨aS'', aL'', aR''⟩, c''⟩
            change ψ.ofLp ((aS'', false, aL'', aR''), c'', (bS', trB', false, bL', bR')) = 0
            rw [hψ]; simp [hans]
          rw [hz, LinearIsometryEquiv.map_zero]; simp
        · have hz : (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, false, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', true, bL', bR'))) =
              0 := by
            ext ⟨⟨aS'', aL'', aR''⟩, c''⟩
            change ψ.ofLp ((aS'', false, aL'', aR''), c'', (bS', trB', true, bL', bR')) = 0
            rw [hψ]; simp
          rw [hz, LinearIsometryEquiv.map_zero]; simp
        · have hz : (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, false, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', true, bL', bR'))) =
              0 := by
            ext ⟨⟨aS'', aL'', aR''⟩, c''⟩
            change ψ.ofLp ((aS'', false, aL'', aR''), c'', (bS', trB', true, bL', bR')) = 0
            rw [hψ]; simp
          rw [hz, LinearIsometryEquiv.map_zero]; simp
        · have hz : (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, true, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', false, bL', bR'))) =
              0 := by
            ext ⟨⟨aS'', aL'', aR''⟩, c''⟩
            change ψ.ofLp ((aS'', true, aL'', aR''), c'', (bS', trB', false, bL', bR')) = 0
            rw [hψ]; simp
          rw [hz, LinearIsometryEquiv.map_zero]; simp
        · have hz : (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, true, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', false, bL', bR'))) =
              0 := by
            ext ⟨⟨aS'', aL'', aR''⟩, c''⟩
            change ψ.ofLp ((aS'', true, aL'', aR''), c'', (bS', trB', false, bL', bR')) = 0
            rw [hψ]; simp
          rw [hz, LinearIsometryEquiv.map_zero]; simp
        · have hz : (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, true, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', true, bL', bR'))) =
              0 := by
            ext ⟨⟨aS'', aL'', aR''⟩, c''⟩
            change ψ.ofLp ((aS'', true, aL'', aR''), c'', (bS', trB', true, bL', bR')) = 0
            rw [hψ]; simp [hans]
          rw [hz, LinearIsometryEquiv.map_zero]; simp
        · simp only [↓reduceIte]
          rw [show ((aS', aL', aR'), ch') =
              condAliceInnerL PS.dA PL.dA PR.dA ((aS', aR'), (aL', ch')) from rfl]
          have hm := fiberLift_ofLp_mul (condAliceInnerL PS.dA PL.dA PR.dA) (fun _ ↦ rL.1 x)
            (WithLp.toLp 2 fun a' : (Fin PS.dA × Fin PL.dA × Fin PR.dA) × Bool ↦
              ψ.ofLp ((a'.1.1, true, a'.1.2.1, a'.1.2.2), a'.2, (bS', trB', true, bL', bR')))
            (aS', aR') (aL', ch') (ψS_fin.ofLp (aS', trB', bS') * uR.ofLp aR' * vR.ofLp bR')
            (WithLp.toLp 2 fun q : Fin PL.dA × Bool ↦ φL.ofLp (q.1, q.2, bL'))
            fun ⟨aL'', c'⟩ ↦ by
              change ψ.ofLp ((aS', true, aL'', aR'), c', (bS', trB', true, bL', bR')) = _
              rw [hψ]; simp [hans]; ring
          rw [hm]; simp [genLiftAliceCh_ofLp]; ring
      rw [genLiftBobCh_ofLp]
      rw [show (ch, (bS, trB, brB, bL, bR)) =
          condBobChBranchEquiv PS.dB PL.dB PR.dB (brB, (ch, (bS, trB, bL, bR))) from rfl]
      rw [fiberLift_ofLp]
      dsimp only [condBobChBranchEquiv, Equiv.coe_fn_mk]
      cases hbrA : brA <;> cases hbrB : brB <;> cases hans : decide ((trB, bS) ∈ PS.accept y)
      · simp only [↓reduceIte, Bool.false_eq_true]
        rw [show (ch, (bS, trB, bL, bR)) =
            condBobInnerR PS.dB PL.dB PR.dB ((bS, trB, bL), (ch, bR)) from rfl]
        have hm := fiberLift_ofLp_mul (condBobInnerR PS.dB PL.dB PR.dB) (fun _ ↦ rR.2 y)
          (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
              if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
              else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2)))
          (bS, trB, bL) (ch, bR) (ψS_fin.ofLp (aS, trB, bS) * uL.ofLp aL * vL.ofLp bL)
          (WithLp.toLp 2 fun q : Bool × Fin PR.dB ↦ (genLiftAliceCh (rR.1 x) φR).ofLp (aR, q.1,
            q.2))
          fun ⟨c', bR'⟩ ↦ by
            dsimp only [condBobInnerR, Equiv.coe_fn_mk]
            rw [ha]; simp [hans]; ring
        rw [hm]; simp [genLiftBobCh_ofLp]; ring
      · simp only [↓reduceIte, Bool.false_eq_true]
        rw [show (ch, (bS, trB, bL, bR)) =
            condBobInnerR PS.dB PL.dB PR.dB ((bS, trB, bL), (ch, bR)) from rfl]
        rw [fiberLift_ofLp]
        have hz : (WithLp.toLp 2 fun q : Bool × Fin PR.dB ↦
            (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
              (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
                if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
                else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
                ((aS, false, aL, aR), b'.1,
                  (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2))).ofLp
              (condBobInnerR PS.dB PL.dB PR.dB ((bS, trB, bL), q))) = 0 := by
          ext ⟨c'', bR''⟩; dsimp [condBobInnerR]; rw [ha]; simp [hans]
        rw [hz, LinearIsometryEquiv.map_zero]; simp
      · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
              if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
              else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2))) =
            0 := by
          ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [ha]; simp
        rw [hz, LinearIsometryEquiv.map_zero]; simp
      · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
              if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
              else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2))) =
            0 := by
          ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [ha]; simp
        rw [hz, LinearIsometryEquiv.map_zero]; simp
      · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
              if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
              else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2))) =
            0 := by
          ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [ha]; simp
        rw [hz, LinearIsometryEquiv.map_zero]; simp
      · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
              if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
              else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2))) =
            0 := by
          ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [ha]; simp
        rw [hz, LinearIsometryEquiv.map_zero]; simp
      · simp only [↓reduceIte]
        rw [show (ch, (bS, trB, bL, bR)) =
            condBobInnerL PS.dB PL.dB PR.dB ((bS, trB, bR), (ch, bL)) from rfl]
        rw [fiberLift_ofLp]
        have hz : (WithLp.toLp 2 fun q : Bool × Fin PL.dB ↦
            (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
              (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
                if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
                else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
                ((aS, true, aL, aR), b'.1,
                  (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2))).ofLp
              (condBobInnerL PS.dB PL.dB PR.dB ((bS, trB, bR), q))) = 0 := by
          ext ⟨c'', bL''⟩; dsimp [condBobInnerL]; rw [ha]; simp [hans]
        rw [hz, LinearIsometryEquiv.map_zero]; simp
      · simp only [↓reduceIte]
        rw [show (ch, (bS, trB, bL, bR)) =
            condBobInnerL PS.dB PL.dB PR.dB ((bS, trB, bR), (ch, bL)) from rfl]
        have hm := fiberLift_ofLp_mul (condBobInnerL PS.dB PL.dB PR.dB) (fun _ ↦ rL.2 y)
          (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            (genLiftAliceCh (fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
              if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x
              else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x) ψ).ofLp
              ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2)))
          (bS, trB, bR) (ch, bL) (ψS_fin.ofLp (aS, trB, bS) * uR.ofLp aR * vR.ofLp bR)
          (WithLp.toLp 2 fun q : Bool × Fin PL.dB ↦ (genLiftAliceCh (rL.1 x) φL).ofLp (aL, q.1,
            q.2))
          fun ⟨c', bL'⟩ ↦ by
            dsimp only [condBobInnerL, Equiv.coe_fn_mk]
            rw [ha]; simp [hans]; ring
        rw [hm]; simp [genLiftBobCh_ofLp]; ring

private theorem cond_hmid {X Y : Type*} (PS PL PR : AltQuantumProto X Y) (x : X) (y : Y)
    (stP1 : EuclideanSpace ℂ ((Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) × Bool ×
      (Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB)))
    (hP1 : ∀ aS' brA' aL' aR' ch' bS' trB' brB' bL' bR',
      stP1.ofLp ((aS', brA', aL', aR'), ch', (bS', trB', brB', bL', bR')) =
        if brA' = false ∧ trB' = false ∧ brB' = false then
          (genRoundsState x y PS.rounds (condPsi0 PS x y)).ofLp (aS', ch', bS') *
            (PL.initA x PL.initA_vec).ofLp aL' * (PR.initA x PR.initA_vec).ofLp aR' *
            (PL.initB y PL.initB_vec).ofLp bL' * (PR.initB y PR.initB_vec).ofLp bR'
        else 0) :
    ∀ aS brA aL aR ch bS trB brB bL bR,
      (genRoundsState x y ([
          (fun _ ↦ LinearIsometryEquiv.refl _ _,
           fun y' ↦ (fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.finalB y').trans
             (permUnitary (condGluePerm1 (PS.accept y')))),
          (fun _ ↦ permUnitary (condGluePerm2 PS.dA PL.dA PR.dA),
           fun _ ↦ permUnitary (condGluePerm3 PS.dB PL.dB PR.dB))] :
          List _) stP1).ofLp ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        let ans := decide ((trB, bS) ∈ PS.accept y)
        let ψS_fin := genLiftBobCh (PS.finalB y) (genRoundsState x y PS.rounds (condPsi0 PS x y))
        if brA = ans ∧ brB = ans then
          ψS_fin.ofLp (aS, trB, bS) *
            (if ans then (condPsi0 PL x y).ofLp (aL, ch, bL) * (PR.initA x PR.initA_vec).ofLp aR *
                (PR.initB y PR.initB_vec).ofLp bR
             else (PL.initA x PL.initA_vec).ofLp aL * (PL.initB y PL.initB_vec).ofLp bL *
                (condPsi0 PR x y).ofLp (aR, ch, bR))
        else 0 := by
  classical
  intro aS brA aL aR ch bS trB brB bL bR
  let uL := PL.initA x PL.initA_vec
  let vL := PL.initB y PL.initB_vec
  let uR := PR.initA x PR.initA_vec
  let vR := PR.initB y PR.initB_vec
  let ψS_fin := genLiftBobCh (PS.finalB y) (genRoundsState x y PS.rounds (condPsi0 PS x y))
  have hg1A : genLiftAliceCh (LinearIsometryEquiv.refl ℂ
      (EuclideanSpace ℂ ((Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA) × Bool))) stP1 = stP1 := by
    ext ⟨a, c, b⟩; rfl
  let stG1 := genLiftBobCh
    ((fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.finalB y).trans
      (permUnitary (condGluePerm1 (PS.accept y)))) stP1
  have hstG1 : ∀ aS' brA' aL' aR' ch' bS' trB' brB' bL' bR',
      stG1.ofLp ((aS', brA', aL', aR'), ch', (bS', trB', brB', bL', bR')) =
        let ans := decide ((trB', bS') ∈ PS.accept y)
        if brA' = false ∧ brB' = ans ∧ ch' = ans then
          ψS_fin.ofLp (aS', trB', bS') *
            uL.ofLp aL' * uR.ofLp aR' * vL.ofLp bL' * vR.ofLp bR'
        else 0 := by
    intro aS' brA' aL' aR' ch' bS' trB' brB' bL' bR'
    dsimp only [stG1]; rw [genLiftBobCh_ofLp]
    change ((permUnitary (condGluePerm1 (PS.accept y)))
      (fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PS.finalB y)
        (WithLp.toLp 2 fun q ↦ stP1.ofLp ((aS', brA', aL', aR'), q.1, q.2)))).ofLp
          (ch', (bS', trB', brB', bL', bR')) = _
    rw [permUnitary_apply]
    dsimp only [condGluePerm1, Equiv.coe_fn_symm_mk]
    set ans := decide ((trB', bS') ∈ PS.accept y)
    change (fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PS.finalB y) _).ofLp
      (condBobChSEquiv PS.dB PL.dB PR.dB
        ((ch' ^^ ans, brB' ^^ ans, bL', bR'), (trB', bS'))) = _
    have hmul := fiberLift_ofLp_mul (condBobChSEquiv PS.dB PL.dB PR.dB) (fun _ ↦ PS.finalB y)
      (WithLp.toLp 2 fun q ↦ stP1.ofLp ((aS', brA', aL', aR'), q.1, q.2))
      (ch' ^^ ans, brB' ^^ ans, bL', bR') (trB', bS')
      (if brA' = false ∧ (ch' ^^ ans) = false ∧ (brB' ^^ ans) = false then
        uL.ofLp aL' * uR.ofLp aR' * vL.ofLp bL' * vR.ofLp bR' else 0)
      (WithLp.toLp 2 fun q : Bool × Fin PS.dB ↦
        (genRoundsState x y PS.rounds (condPsi0 PS x y)).ofLp (aS', q.1, q.2))
      fun ⟨c'', bS''⟩ ↦ by
        change stP1.ofLp ((aS', brA', aL', aR'), c'', (bS'', ch' ^^ ans, brB' ^^ ans, bL', bR')) = _
        rw [hP1]
        cases brA' <;> cases (ch' ^^ ans) <;> cases (brB' ^^ ans) <;> simp [uL, uR, vL, vR]; ring
    rw [hmul]
    have hfinS : (PS.finalB y (WithLp.toLp 2 fun q : Bool × Fin PS.dB ↦
        (genRoundsState x y PS.rounds (condPsi0 PS x y)).ofLp (aS', q.1, q.2))).ofLp (trB', bS') =
        ψS_fin.ofLp (aS', trB', bS') := rfl
    rw [hfinS]
    have hch_iff : (ch' ^^ ans) = false ↔ ch' = ans := by cases ch' <;> cases ans <;> simp
    have hbr_iff : (brB' ^^ ans) = false ↔ brB' = ans := by cases brB' <;> cases ans <;> simp
    simp only [hch_iff, hbr_iff]
    by_cases hba : brA' = false <;> by_cases hbb : brB' = ans <;> by_cases hcb : ch' = ans <;>
      simp [hba, hbb, hcb]; ring
  simp only [genRoundsState_cons, genRoundsState_nil]
  change (genLiftBobCh (permUnitary (condGluePerm3 PS.dB PL.dB PR.dB))
    (genLiftAliceCh (permUnitary (condGluePerm2 PS.dA PL.dA PR.dA))
      (genLiftBobCh ((fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.finalB y).trans
        (permUnitary (condGluePerm1 (PS.accept y))))
        (genLiftAliceCh (LinearIsometryEquiv.refl ℂ _) stP1)))).ofLp
      ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) = _
  rw [hg1A]
  have hg2A : ∀ ch' brB',
      (genLiftAliceCh (permUnitary (condGluePerm2 PS.dA PL.dA PR.dA)) stG1).ofLp
          ((aS, brA, aL, aR), ch', (bS, trB, brB', bL, bR)) =
        let ans := decide ((trB, bS) ∈ PS.accept y)
        if brA = ch' ∧ brB' = ans ∧ ch' = ans then
          ψS_fin.ofLp (aS, trB, bS) * uL.ofLp aL * uR.ofLp aR * vL.ofLp bL * vR.ofLp bR
        else 0 := fun ch' brB' ↦ by
    rw [genLiftAliceCh_ofLp, permUnitary_apply]
    change stG1.ofLp ((aS, brA ^^ ch', aL, aR), ch', (bS, trB, brB', bL, bR)) = _
    rw [hstG1]
    have hx : (brA ^^ ch') = false ↔ brA = ch' := by cases brA <;> cases ch' <;> simp
    simp only [hx]
  rw [genLiftBobCh_ofLp, permUnitary_apply]
  change (genLiftAliceCh (permUnitary (condGluePerm2 PS.dA PL.dA PR.dA)) stG1).ofLp
    ((aS, brA, aL, aR), ch ^^ brB, (bS, trB, brB, bL, bR)) = _
  rw [hg2A]
  set ans := decide ((trB, bS) ∈ PS.accept y)
  by_cases hc : brA = ans ∧ brB = ans ∧ ch = false
  · rcases hc with ⟨h1, h2, h3⟩
    simp only [h1, h2, h3, Bool.false_xor, and_self, ↓reduceIte]
    have hψ0L : (condPsi0 PL x y).ofLp (aL, false, bL) = uL.ofLp aL * vL.ofLp bL := by
      have h1 : ∀ bL',
          (genLiftAliceWs (PL.initA x) (genInitState PL.initA_vec PL.initB_vec)).ofLp (aL, false,
            bL') =
            uL.ofLp aL * PL.initB_vec.ofLp bL' := fun bL' ↦ by
        rw [genLiftAliceWs_ofLp]
        have hvec : (WithLp.toLp 2 fun a' ↦
              (genInitState PL.initA_vec PL.initB_vec).ofLp (a', false, bL')) =
            PL.initB_vec.ofLp bL' • PL.initA_vec := by
          ext a'; rw [genInitState_ofLp]; simp [mul_comm]
        rw [hvec, (PL.initA x).map_smul]; simp [uL, mul_comm]
      exact genLiftBobWs_ofLp_mul (PL.initB y) _ aL false bL (uL.ofLp aL) PL.initB_vec h1
    have hψ0R : (condPsi0 PR x y).ofLp (aR, false, bR) = uR.ofLp aR * vR.ofLp bR := by
      have h1 : ∀ bR',
          (genLiftAliceWs (PR.initA x) (genInitState PR.initA_vec PR.initB_vec)).ofLp (aR, false,
            bR') =
            uR.ofLp aR * PR.initB_vec.ofLp bR' := fun bR' ↦ by
        rw [genLiftAliceWs_ofLp]
        have hvec : (WithLp.toLp 2 fun a' ↦
              (genInitState PR.initA_vec PR.initB_vec).ofLp (a', false, bR')) =
            PR.initB_vec.ofLp bR' • PR.initA_vec := by
          ext a'; rw [genInitState_ofLp]; simp [mul_comm]
        rw [hvec, (PR.initA x).map_smul]; simp [uR, mul_comm]
      exact genLiftBobWs_ofLp_mul (PR.initB y) _ aR false bR (uR.ofLp aR) PR.initB_vec h1
    by_cases hans : ans = true
    · simp only [hans, ↓reduceIte, hψ0L, uL, uR, vL, vR]; ring
    · simp only [hans, Bool.false_eq_true, ↓reduceIte, hψ0R, uL, uR, vL, vR]; ring
  · have hne : ¬ (brA = (ch ^^ brB) ∧ brB = ans ∧ (ch ^^ brB) = ans) := by
      intro ⟨h1, h2, h3⟩
      have hchf : ch = false := by
        rw [h2] at h3
        cases ch
        · rfl
        · simp only [Bool.true_xor] at h3; cases ans <;> simp at h3
      exact hc ⟨h1.trans h3, h2, hchf⟩
    have hne2 : ¬ (brA = ans ∧ brB = ans) ∨ ch = true := by
      by_cases h1 : brA = ans ∧ brB = ans
      · right; cases hch : ch
        · exfalso; exact hc ⟨h1.1, h1.2, hch⟩
        · rfl
      · left; exact h1
    simp only [hne, ↓reduceIte]
    rcases hne2 with h1 | rfl
    · simp only [h1, ↓reduceIte]
    · split_ifs with h1 hans
      · have hψ0L : (condPsi0 PL x y).ofLp (aL, true, bL) = 0 := by
          have h1 : ∀ bL',
              (genLiftAliceWs (PL.initA x) (genInitState PL.initA_vec PL.initB_vec)).ofLp
                (aL, true, bL') = 0 := fun bL' ↦ by
            rw [genLiftAliceWs_ofLp]
            have hv : (WithLp.toLp 2 fun a' ↦
                (genInitState PL.initA_vec PL.initB_vec).ofLp (a', true, bL')) = 0 := by
              ext a'; rw [genInitState_ofLp]; simp
            rw [hv, (PL.initA x).map_zero]; rfl
          have h0b := genLiftBobWs_ofLp_mul (PL.initB y) _ aL true bL 0 PL.initB_vec
            (fun b' ↦ by rw [h1 b', zero_mul])
          rwa [zero_mul] at h0b
        simp only [hψ0L, zero_mul, mul_zero]
      · have hψ0R : (condPsi0 PR x y).ofLp (aR, true, bR) = 0 := by
          have h1 : ∀ bR',
              (genLiftAliceWs (PR.initA x) (genInitState PR.initA_vec PR.initB_vec)).ofLp
                (aR, true, bR') = 0 := fun bR' ↦ by
            rw [genLiftAliceWs_ofLp]
            have hv : (WithLp.toLp 2 fun a' ↦
                (genInitState PR.initA_vec PR.initB_vec).ofLp (a', true, bR')) = 0 := by
              ext a'; rw [genInitState_ofLp]; simp
            rw [hv, (PR.initA x).map_zero]; rfl
          have h0b := genLiftBobWs_ofLp_mul (PR.initB y) _ aR true bR 0 PR.initB_vec
            (fun b' ↦ by rw [h1 b', zero_mul])
          rwa [zero_mul] at h0b
        simp only [hψ0R, mul_zero]
      · rfl

private theorem cond_ht1 {X Y : Type*} (PS PL PR : AltQuantumProto X Y) (x : X) (y : Y)
    (ψS_fin : EuclideanSpace ℂ (Fin PS.dA × Bool × Fin PS.dB))
    (ψL_fin : EuclideanSpace ℂ (Fin PL.dA × Bool × Fin PL.dB))
    (uR : EuclideanSpace ℂ (Fin PR.dA)) (vR : EuclideanSpace ℂ (Fin PR.dB))
    (huR : ∑ aR, ‖uR.ofLp aR‖ ^ 2 = 1) (hvR : ∑ bR, ‖vR.ofLp bR‖ ^ 2 = 1)
    (hpS_eq : PS.toQuantumProtocol.acceptProb x y =
      ∑ aS, ∑ trB, ∑ bS, if (trB, bS) ∈ PS.accept y then ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 else 0)
    (hpL_eq : PL.toQuantumProtocol.acceptProb x y =
      ∑ aL, ∑ ch, ∑ bL, if (ch, bL) ∈ PL.accept y then ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 else 0) :
    (∑ aS : Fin PS.dA, ∑ aL : Fin PL.dA, ∑ aR : Fin PR.dA, ∑ ch : Bool,
      ∑ bS : Fin PS.dB, ∑ trB : Bool, ∑ bL : Fin PL.dB, ∑ bR : Fin PR.dB,
        if (trB, bS) ∈ PS.accept y then
          (if (ch, bL) ∈ PL.accept y then
            ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 *
              ‖uR.ofLp aR‖ ^ 2 * ‖vR.ofLp bR‖ ^ 2 else 0) else 0) =
      PS.toQuantumProtocol.acceptProb x y * PL.toQuantumProtocol.acceptProb x y := by
  classical
  let gS : Fin PS.dA → Bool → Fin PS.dB → ℝ := fun aS trB bS ↦
    if (trB, bS) ∈ PS.accept y then ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 else 0
  let gL : Fin PL.dA → Bool → Fin PL.dB → ℝ := fun aL ch bL ↦
    if (ch, bL) ∈ PL.accept y then ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 else 0
  let gS_sum : Fin PS.dA → ℝ := fun aS ↦ ∑ trB, ∑ bS, gS aS trB bS
  let gL_sum : Fin PL.dA → ℝ := fun aL ↦ ∑ ch, ∑ bL, gL aL ch bL
  have hstep1 : ∀ aS aL aR ch bS trB bL,
      (∑ bR : Fin PR.dB, if (trB, bS) ∈ PS.accept y then
          (if (ch, bL) ∈ PL.accept y then
            ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 *
              ‖uR.ofLp aR‖ ^ 2 * ‖vR.ofLp bR‖ ^ 2 else 0) else 0) =
        gS aS trB bS * (‖uR.ofLp aR‖ ^ 2 * gL aL ch bL) := fun aS aL aR ch bS trB bL ↦ by
    dsimp only [gS, gL]
    by_cases hs : (trB, bS) ∈ PS.accept y <;> by_cases hl : (ch, bL) ∈ PL.accept y
    · simp only [hs, hl, ↓reduceIte]; rw [← Finset.mul_sum, hvR, mul_one]; ring
    · simp [hs, hl]
    · simp [hs]
    · simp [hs]
  have hstep2 : ∀ aS aL aR ch,
      (∑ bS, ∑ trB, ∑ bL, gS aS trB bS * (‖uR.ofLp aR‖ ^ 2 * gL aL ch bL)) =
        gS_sum aS * (‖uR.ofLp aR‖ ^ 2 * ∑ bL, gL aL ch bL) := fun aS aL aR ch ↦ by
    have hA : ∀ bS trB, (∑ bL, gS aS trB bS * (‖uR.ofLp aR‖ ^ 2 * gL aL ch bL)) =
        gS aS trB bS * (‖uR.ofLp aR‖ ^ 2 * ∑ bL, gL aL ch bL) := fun _ _ ↦ by
      simp only [← Finset.mul_sum]
    simp_rw [hA]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, gS_sum]
  calc _ = ∑ aS, ∑ aL, ∑ aR, ∑ ch, ∑ bS, ∑ trB, ∑ bL,
          gS aS trB bS * (‖uR.ofLp aR‖ ^ 2 * gL aL ch bL) :=
        Finset.sum_congr rfl fun aS _ ↦ Finset.sum_congr rfl fun aL _ ↦
          Finset.sum_congr rfl fun aR _ ↦ Finset.sum_congr rfl fun ch _ ↦
          Finset.sum_congr rfl fun bS _ ↦ Finset.sum_congr rfl fun trB _ ↦
          Finset.sum_congr rfl fun bL _ ↦ hstep1 aS aL aR ch bS trB bL
    _ = ∑ aS, ∑ aL, ∑ aR, ∑ ch, gS_sum aS * (‖uR.ofLp aR‖ ^ 2 * ∑ bL, gL aL ch bL) :=
        Finset.sum_congr rfl fun aS _ ↦ Finset.sum_congr rfl fun aL _ ↦
          Finset.sum_congr rfl fun aR _ ↦ Finset.sum_congr rfl fun ch _ ↦ hstep2 aS aL aR ch
    _ = ∑ aS, ∑ aL, ∑ aR, (gS_sum aS * gL_sum aL) * ‖uR.ofLp aR‖ ^ 2 := by
        refine Finset.sum_congr rfl fun aS _ ↦ Finset.sum_congr rfl fun aL _ ↦
          Finset.sum_congr rfl fun aR _ ↦ ?_
        simp only [← Finset.mul_sum, gL_sum]; ring
    _ = ∑ aS, ∑ aL, gS_sum aS * gL_sum aL :=
        Finset.sum_congr rfl fun aS _ ↦ Finset.sum_congr rfl fun aL _ ↦ by
          rw [← Finset.mul_sum, huR, mul_one]
    _ = (∑ aS, gS_sum aS) * (∑ aL, gL_sum aL) := by simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by rw [hpS_eq, hpL_eq]

private theorem cond_ht2 {X Y : Type*} (PS PL PR : AltQuantumProto X Y) (x : X) (y : Y)
    (ψS_fin : EuclideanSpace ℂ (Fin PS.dA × Bool × Fin PS.dB))
    (ψR_fin : EuclideanSpace ℂ (Fin PR.dA × Bool × Fin PR.dB))
    (uL : EuclideanSpace ℂ (Fin PL.dA)) (vL : EuclideanSpace ℂ (Fin PL.dB))
    (huL : ∑ aL, ‖uL.ofLp aL‖ ^ 2 = 1) (hvL : ∑ bL, ‖vL.ofLp bL‖ ^ 2 = 1)
    (hpS_compl : 1 - PS.toQuantumProtocol.acceptProb x y =
      ∑ aS, ∑ trB, ∑ bS, if (trB, bS) ∈ PS.accept y then 0 else ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2)
    (hpR_eq : PR.toQuantumProtocol.acceptProb x y =
      ∑ aR, ∑ ch, ∑ bR, if (ch, bR) ∈ PR.accept y then ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0) :
    (∑ aS : Fin PS.dA, ∑ aL : Fin PL.dA, ∑ aR : Fin PR.dA, ∑ ch : Bool,
      ∑ bS : Fin PS.dB, ∑ trB : Bool, ∑ bL : Fin PL.dB, ∑ bR : Fin PR.dB,
        if (trB, bS) ∈ PS.accept y then 0
        else (if (ch, bR) ∈ PR.accept y then
            ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2 *
              ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0)) =
      (1 - PS.toQuantumProtocol.acceptProb x y) * PR.toQuantumProtocol.acceptProb x y := by
  classical
  let gSc : Fin PS.dA → Bool → Fin PS.dB → ℝ := fun aS trB bS ↦
    if (trB, bS) ∈ PS.accept y then 0 else ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2
  let gR : Fin PR.dA → Bool → Fin PR.dB → ℝ := fun aR ch bR ↦
    if (ch, bR) ∈ PR.accept y then ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0
  let gSc_sum : Fin PS.dA → ℝ := fun aS ↦ ∑ trB, ∑ bS, gSc aS trB bS
  let gR_sum : Fin PR.dA → ℝ := fun aR ↦ ∑ ch, ∑ bR, gR aR ch bR
  have hstep1 : ∀ aS aL aR ch bS trB,
      (∑ bL : Fin PL.dB, ∑ bR : Fin PR.dB, if (trB, bS) ∈ PS.accept y then 0
          else (if (ch, bR) ∈ PR.accept y then
              ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2 *
                ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0)) =
        gSc aS trB bS * (‖uL.ofLp aL‖ ^ 2 * ∑ bR, gR aR ch bR) := fun aS aL aR ch bS trB ↦ by
    have hinner : ∀ bL, (∑ bR : Fin PR.dB, if (trB, bS) ∈ PS.accept y then 0
          else (if (ch, bR) ∈ PR.accept y then
              ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2 *
                ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0)) =
        (gSc aS trB bS * (‖uL.ofLp aL‖ ^ 2 * ∑ bR, gR aR ch bR)) * ‖vL.ofLp bL‖ ^ 2 := fun bL ↦ by
      dsimp only [gSc, gR]
      by_cases hs : (trB, bS) ∈ PS.accept y
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        have hbody : ∀ bR, (if (ch, bR) ∈ PR.accept y then
              ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2 *
                ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0) =
            (‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2) *
              (if (ch, bR) ∈ PR.accept y then ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0) :=
          fun bR ↦ by by_cases hr : (ch, bR) ∈ PR.accept y <;> simp [hr]
        simp_rw [hbody, ← Finset.mul_sum]; ring
    simp_rw [hinner, ← Finset.mul_sum, hvL, mul_one]
  have hstep2 : ∀ aS aL aR ch,
      (∑ bS, ∑ trB, gSc aS trB bS * (‖uL.ofLp aL‖ ^ 2 * ∑ bR, gR aR ch bR)) =
        gSc_sum aS * (‖uL.ofLp aL‖ ^ 2 * ∑ bR, gR aR ch bR) := fun aS aL aR ch ↦ by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, gSc_sum]
  calc _ = ∑ aS, ∑ aL, ∑ aR, ∑ ch,
          gSc_sum aS * (‖uL.ofLp aL‖ ^ 2 * ∑ bR, gR aR ch bR) :=
        Finset.sum_congr rfl fun aS _ ↦ Finset.sum_congr rfl fun aL _ ↦
          Finset.sum_congr rfl fun aR _ ↦ Finset.sum_congr rfl fun ch _ ↦ by
          refine (Finset.sum_congr rfl fun bS _ ↦ Finset.sum_congr rfl fun trB _ ↦
            hstep1 aS aL aR ch bS trB).trans (hstep2 aS aL aR ch)
    _ = ∑ aS, ∑ aL, (gSc_sum aS * ∑ aR, gR_sum aR) * ‖uL.ofLp aL‖ ^ 2 := by
        refine Finset.sum_congr rfl fun aS _ ↦ Finset.sum_congr rfl fun aL _ ↦ ?_
        have hch : ∀ aR, (∑ ch, gSc_sum aS * (‖uL.ofLp aL‖ ^ 2 * ∑ bR, gR aR ch bR)) =
            (gSc_sum aS * ‖uL.ofLp aL‖ ^ 2) * gR_sum aR := fun aR ↦ by
          simp only [← Finset.mul_sum, gR_sum, mul_assoc]
        simp_rw [hch, ← Finset.mul_sum]; ring
    _ = ∑ aS, gSc_sum aS * ∑ aR, gR_sum aR := Finset.sum_congr rfl fun aS _ ↦ by
        rw [← Finset.mul_sum, huL, mul_one]
    _ = (∑ aS, gSc_sum aS) * (∑ aR, gR_sum aR) := by rw [← Finset.sum_mul]
    _ = _ := by rw [hpS_compl, hpR_eq]

theorem AltQuantumProto.acceptProb_altCond {X Y : Type*} (PS PL PR : AltQuantumProto X Y)
    (heq : PL.rounds.length = PR.rounds.length) (x : X) (y : Y) :
    (AltQuantumProto.altCond PS PL PR heq).toQuantumProtocol.acceptProb x y =
      PS.toQuantumProtocol.acceptProb x y * PL.toQuantumProtocol.acceptProb x y +
        (1 - PS.toQuantumProtocol.acceptProb x y) * PR.toQuantumProtocol.acceptProb x y := by
  classical
  dsimp only [AltQuantumProto.altCond]
  rw [mkAltProto_acceptProb]
  set α := Fin PS.dA × Bool × Fin PL.dA × Fin PR.dA
  set β := Fin PS.dB × Bool × Bool × Fin PL.dB × Fin PR.dB
  let ψ0 := fun (P : AltQuantumProto X Y) ↦ condPsi0 P x y
  let ψS_fin := genLiftBobCh (PS.finalB y) (genRoundsState x y PS.rounds (ψ0 PS))
  let ψL_fin := genLiftBobCh (PL.finalB y) (genRoundsState x y PL.rounds (ψ0 PL))
  let ψR_fin := genLiftBobCh (PR.finalB y) (genRoundsState x y PR.rounds (ψ0 PR))
  let uL := PL.initA x PL.initA_vec
  let vL := PL.initB y PL.initB_vec
  let uR := PR.initA x PR.initA_vec
  let vR := PR.initB y PR.initB_vec
  let initA0 : EuclideanSpace ℂ α := WithLp.toLp 2 fun a ↦
    PS.initA_vec.ofLp a.1 * (if a.2.1 then 0 else 1) *
      PL.initA_vec.ofLp a.2.2.1 * PR.initA_vec.ofLp a.2.2.2
  let initB0 : EuclideanSpace ℂ β := WithLp.toLp 2 fun b ↦
    PS.initB_vec.ofLp b.1 * (if b.2.1 then 0 else 1) * (if b.2.2.1 then 0 else 1) *
      PL.initB_vec.ofLp b.2.2.2.1 * PR.initB_vec.ofLp b.2.2.2.2
  let st0 := genLiftBobWs
      (((fiberLift (condBobWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.initB y).trans
        (fiberLift (condBobLeftWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PL.initB y)).trans
        (fiberLift (condBobRightWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PR.initB y))
      (genLiftAliceWs
        (((fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PS.initA x).trans
          (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PL.initA x)).trans
          (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PR.initA x))
        (genInitState initA0 initB0))
  have hS_eq : PS.toQuantumProtocol.finalState x y = ψS_fin := alt_finalState_eq PS x y
  have hL_eq : PL.toQuantumProtocol.finalState x y = ψL_fin := alt_finalState_eq PL x y
  have hR_eq : PR.toQuantumProtocol.finalState x y = ψR_fin := alt_finalState_eq PR x y
  have hst0 := cond_hst0 PS PL PR x y
  have hphase1 := cond_hphase1 PS PL PR x y uL uR vL vR
  have hmid :=
    cond_hmid PS PL PR x y (genRoundsState x y (PS.rounds.map (condPhase1Lift PS PL PR)) st0)
      (hphase1 PS.rounds (ψ0 PS) st0 hst0)
  have hphase2 := cond_hphase2 PS PL PR x y ψS_fin uL vL uR vR
  let initAC : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) := fun x' ↦
    ((fiberLift (condAliceWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PS.initA x').trans
      (fiberLift (condAliceLeftWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PL.initA x')).trans
      (fiberLift (condAliceRightWsEquiv PS.dA PL.dA PR.dA) fun _ ↦ PR.initA x')
  let initBC : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) := fun y' ↦
    ((fiberLift (condBobWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.initB y').trans
      (fiberLift (condBobLeftWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PL.initB y')).trans
      (fiberLift (condBobRightWsEquiv PS.dB PL.dB PR.dB) fun _ ↦ PR.initB y')
  let glueC : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) :=
    [(fun _ ↦ LinearIsometryEquiv.refl _ _,
      fun y' ↦ (fiberLift (condBobChSEquiv PS.dB PL.dB PR.dB) fun _ ↦ PS.finalB y').trans
        (permUnitary (condGluePerm1 (PS.accept y')))),
     (fun _ ↦ permUnitary (condGluePerm2 PS.dA PL.dA PR.dA),
      fun _ ↦ permUnitary (condGluePerm3 PS.dB PL.dB PR.dB))]
  let phase2C : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) :=
    (PL.rounds.zip PR.rounds).map fun (rL, rR) ↦
      (fun x' ↦ fiberLift (condAliceChBranchEquiv PS.dA PL.dA PR.dA) fun b ↦
          if b then fiberLift (condAliceInnerL PS.dA PL.dA PR.dA) fun _ ↦ rL.1 x'
          else fiberLift (condAliceInnerR PS.dA PL.dA PR.dA) fun _ ↦ rR.1 x',
       fun y' ↦ fiberLift (condBobChBranchEquiv PS.dB PL.dB PR.dB) fun b ↦
          if b then fiberLift (condBobInnerL PS.dB PL.dB PR.dB) fun _ ↦ rL.2 y'
          else fiberLift (condBobInnerR PS.dB PL.dB PR.dB) fun _ ↦ rR.2 y')
  let finalBC : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)) := fun y' ↦
    fiberLift (condBobChBranchEquiv PS.dB PL.dB PR.dB) fun b ↦
      if b then fiberLift (condBobInnerL PS.dB PL.dB PR.dB) fun _ ↦ PL.finalB y'
      else fiberLift (condBobInnerR PS.dB PL.dB PR.dB) fun _ ↦ PR.finalB y'
  let roundsC := PS.rounds.map (condPhase1Lift PS PL PR) ++ glueC ++ phase2C
  let stFin := genFinalState initA0 initB0 initAC initBC roundsC finalBC x y
  let stP2 := genRoundsState x y roundsC st0
  have hfin_coord : ∀ aS brA aL aR ch bS trB brB bL bR,
      stFin.ofLp ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) =
        let ans := decide ((trB, bS) ∈ PS.accept y)
        if brA = ans ∧ brB = ans then
          ψS_fin.ofLp (aS, trB, bS) *
            (if ans then ψL_fin.ofLp (aL, ch, bL) * uR.ofLp aR * vR.ofLp bR
             else uL.ofLp aL * vL.ofLp bL * ψR_fin.ofLp (aR, ch, bR))
        else 0 := by
    intro aS brA aL aR ch bS trB brB bL bR
    have hp2 : ∀ aS' brA' aL' aR' ch' bS' trB' brB' bL' bR',
        stP2.ofLp ((aS', brA', aL', aR'), ch', (bS', trB', brB', bL', bR')) =
          let ans := decide ((trB', bS') ∈ PS.accept y)
          if brA' = ans ∧ brB' = ans then
            ψS_fin.ofLp (aS', trB', bS') *
              (if ans then (genRoundsState x y PL.rounds (ψ0 PL)).ofLp (aL', ch', bL') *
                  uR.ofLp aR' * vR.ofLp bR'
               else uL.ofLp aL' * vL.ofLp bL' *
                  (genRoundsState x y PR.rounds (ψ0 PR)).ofLp (aR', ch', bR'))
          else 0 := by
      dsimp only [stP2, roundsC]
      rw [genRoundsState_append, genRoundsState_append]
      exact hphase2 PL.rounds PR.rounds heq (ψ0 PL) (ψ0 PR) _ hmid
    -- Apply finalB:
    dsimp only [stFin, finalBC]
    rw [genFinalState_def]
    change (genLiftBobCh _ stP2).ofLp ((aS, brA, aL, aR), ch, (bS, trB, brB, bL, bR)) = _
    rw [genLiftBobCh_ofLp]
    rw [show (ch, (bS, trB, brB, bL, bR)) =
        condBobChBranchEquiv PS.dB PL.dB PR.dB (brB, (ch, (bS, trB, bL, bR))) from rfl]
    rw [fiberLift_ofLp]
    dsimp only [condBobChBranchEquiv, Equiv.coe_fn_mk]
    cases hbrA : brA <;> cases hbrB : brB <;> cases hans : decide ((trB, bS) ∈ PS.accept y)
    · simp only [↓reduceIte, Bool.false_eq_true]
      rw [show (ch, (bS, trB, bL, bR)) =
          condBobInnerR PS.dB PL.dB PR.dB ((bS, trB, bL), (ch, bR)) from rfl]
      have hm := fiberLift_ofLp_mul (condBobInnerR PS.dB PL.dB PR.dB) (fun _ ↦ PR.finalB y)
        (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
          stP2.ofLp ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2)))
        (bS, trB, bL) (ch, bR) (ψS_fin.ofLp (aS, trB, bS) * uL.ofLp aL * vL.ofLp bL)
        (WithLp.toLp 2 fun q : Bool × Fin PR.dB ↦ (genRoundsState x y PR.rounds (ψ0 PR)).ofLp (aR,
          q.1, q.2))
        fun ⟨c', bR'⟩ ↦ by
          dsimp only [condBobInnerR, Equiv.coe_fn_mk]
          rw [hp2]; simp [hans]; ring
      rw [hm]
      change _ * (PR.finalB y _).ofLp (ch, bR) = _
      simp only [ψR_fin, genLiftBobCh_ofLp, ↓reduceIte, and_self]; ring
    · simp only [↓reduceIte, Bool.false_eq_true]
      rw [show (ch, (bS, trB, bL, bR)) =
          condBobInnerR PS.dB PL.dB PR.dB ((bS, trB, bL), (ch, bR)) from rfl]
      rw [fiberLift_ofLp]
      have hz : (WithLp.toLp 2 fun q : Bool × Fin PR.dB ↦
          (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            stP2.ofLp
              ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2))).ofLp
            (condBobInnerR PS.dB PL.dB PR.dB ((bS, trB, bL), q))) = 0 := by
        ext ⟨c'', bR''⟩; dsimp [condBobInnerR]; rw [hp2]; simp [hans]
      rw [hz, LinearIsometryEquiv.map_zero]; simp
    · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
          stP2.ofLp
            ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2))) = 0 := by
        ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [hp2]; simp
      rw [hz, LinearIsometryEquiv.map_zero]; simp
    · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
          stP2.ofLp
            ((aS, false, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2))) = 0 := by
        ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [hp2]; simp
      rw [hz, LinearIsometryEquiv.map_zero]; simp
    · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
          stP2.ofLp
            ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2))) = 0 := by
        ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [hp2]; simp
      rw [hz, LinearIsometryEquiv.map_zero]; simp
    · have hz : (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
          stP2.ofLp
            ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, false, b'.2.2.2.1, b'.2.2.2.2))) = 0 := by
        ext ⟨c'', ⟨bS'', trB'', bL'', bR''⟩⟩; dsimp; rw [hp2]; simp
      rw [hz, LinearIsometryEquiv.map_zero]; simp
    · simp only [↓reduceIte]
      rw [show (ch, (bS, trB, bL, bR)) =
          condBobInnerL PS.dB PL.dB PR.dB ((bS, trB, bR), (ch, bL)) from rfl]
      rw [fiberLift_ofLp]
      have hz : (WithLp.toLp 2 fun q : Bool × Fin PL.dB ↦
          (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
            stP2.ofLp
              ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2))).ofLp
            (condBobInnerL PS.dB PL.dB PR.dB ((bS, trB, bR), q))) = 0 := by
        ext ⟨c'', bL''⟩; dsimp [condBobInnerL]; rw [hp2]; simp [hans]
      rw [hz, LinearIsometryEquiv.map_zero]; simp
    · simp only [↓reduceIte]
      rw [show (ch, (bS, trB, bL, bR)) =
          condBobInnerL PS.dB PL.dB PR.dB ((bS, trB, bR), (ch, bL)) from rfl]
      have hm := fiberLift_ofLp_mul (condBobInnerL PS.dB PL.dB PR.dB) (fun _ ↦ PL.finalB y)
        (WithLp.toLp 2 fun b' : Bool × (Fin PS.dB × Bool × Fin PL.dB × Fin PR.dB) ↦
          stP2.ofLp ((aS, true, aL, aR), b'.1, (b'.2.1, b'.2.2.1, true, b'.2.2.2.1, b'.2.2.2.2)))
        (bS, trB, bR) (ch, bL) (ψS_fin.ofLp (aS, trB, bS) * uR.ofLp aR * vR.ofLp bR)
        (WithLp.toLp 2 fun q : Bool × Fin PL.dB ↦ (genRoundsState x y PL.rounds (ψ0 PL)).ofLp (aL,
          q.1, q.2))
        fun ⟨c', bL'⟩ ↦ by
          dsimp only [condBobInnerL, Equiv.coe_fn_mk]
          rw [hp2]; simp [hans]; ring
      rw [hm]
      simp only [ψL_fin, genLiftBobCh_ofLp, ↓reduceIte, and_self]; ring
  -- Finally sum the squared norms:
  have huL : ∑ aL : Fin PL.dA, ‖uL.ofLp aL‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]; simp [uL, PL.norm_initA]
  have hvL : ∑ bL : Fin PL.dB, ‖vL.ofLp bL‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]; simp [vL, PL.norm_initB]
  have huR : ∑ aR : Fin PR.dA, ‖uR.ofLp aR‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]; simp [uR, PR.norm_initA]
  have hvR : ∑ bR : Fin PR.dB, ‖vR.ofLp bR‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]; simp [vR, PR.norm_initB]
  have hnorm_S : ∑ aS : Fin PS.dA, ∑ cS : Bool, ∑ bS : Fin PS.dB,
      ‖ψS_fin.ofLp (aS, cS, bS)‖ ^ 2 = 1 := by
    have hn : ‖ψS_fin‖ = 1 := hS_eq ▸ PS.toQuantumProtocol.norm_finalState x y
    have hn2 : ‖ψS_fin‖ ^ 2 = 1 := by rw [hn, one_pow]
    simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using hn2
  have hpS_eq : PS.toQuantumProtocol.acceptProb x y =
      ∑ aS : Fin PS.dA, ∑ trB : Bool, ∑ bS : Fin PS.dB,
        if (trB, bS) ∈ PS.accept y then ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 else 0 := by
    rw [AltQuantumProto.acceptProb_eq_sum_univ, hS_eq]
    simp only [Fintype.sum_prod_type]; rfl
  have hpS_compl : 1 - PS.toQuantumProtocol.acceptProb x y =
      ∑ aS : Fin PS.dA, ∑ trB : Bool, ∑ bS : Fin PS.dB,
        if (trB, bS) ∈ PS.accept y then 0 else ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 := by
    have hsum : (∑ aS : Fin PS.dA, ∑ trB : Bool, ∑ bS : Fin PS.dB,
          if (trB, bS) ∈ PS.accept y then ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 else 0) +
        (∑ aS : Fin PS.dA, ∑ trB : Bool, ∑ bS : Fin PS.dB,
          if (trB, bS) ∈ PS.accept y then 0 else ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2) = 1 := by
      simp_rw [← Finset.sum_add_distrib]
      trans ∑ aS : Fin PS.dA, ∑ trB : Bool, ∑ bS : Fin PS.dB, ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2
      · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
      · exact hnorm_S
    linarith
  have hpL_eq : PL.toQuantumProtocol.acceptProb x y =
      ∑ aL : Fin PL.dA, ∑ ch : Bool, ∑ bL : Fin PL.dB,
        if (ch, bL) ∈ PL.accept y then ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 else 0 := by
    rw [AltQuantumProto.acceptProb_eq_sum_univ, hL_eq]
    simp only [Fintype.sum_prod_type]; rfl
  have hpR_eq : PR.toQuantumProtocol.acceptProb x y =
      ∑ aR : Fin PR.dA, ∑ ch : Bool, ∑ bR : Fin PR.dB,
        if (ch, bR) ∈ PR.accept y then ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0 := by
    rw [AltQuantumProto.acceptProb_eq_sum_univ, hR_eq]
    simp only [Fintype.sum_prod_type]; rfl
  change measureProb stFin _ = _
  rw [measureProb_filter_univ]
  dsimp only [α, β]
  simp only [Fintype.sum_prod_type, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hfin_coord]
  -- Swap sums to isolate brB on the inside or sum over brA and brB first:
  have hsum_br : ∀ aS aL aR ch bS trB bL bR,
      ∑ brA : Bool, ∑ brB : Bool,
        (if (if brB then (ch, bL) ∈ PL.accept y else (ch, bR) ∈ PR.accept y) then
          ‖let ans := decide ((trB, bS) ∈ PS.accept y)
           if brA = ans ∧ brB = ans then
             ψS_fin.ofLp (aS, trB, bS) *
               (if ans then ψL_fin.ofLp (aL, ch, bL) * uR.ofLp aR * vR.ofLp bR
                else uL.ofLp aL * vL.ofLp bL * ψR_fin.ofLp (aR, ch, bR))
           else 0‖ ^ 2 else 0) =
      (if (trB, bS) ∈ PS.accept y then
        (if (ch, bL) ∈ PL.accept y then
          ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 *
            ‖uR.ofLp aR‖ ^ 2 * ‖vR.ofLp bR‖ ^ 2 else 0)
       else
        (if (ch, bR) ∈ PR.accept y then
          ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2 *
            ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0)) := by
    intro aS aL aR ch bS trB bL bR
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    by_cases hs : (trB, bS) ∈ PS.accept y
    · by_cases hl : (ch, bL) ∈ PL.accept y
      · simp [hs, hl, mul_pow]; ring
      · simp [hs, hl]
    · by_cases hr : (ch, bR) ∈ PR.accept y
      · simp [hs, hr, mul_pow]; ring
      · simp [hs, hr]
  trans ∑ aS : Fin PS.dA, ∑ aL : Fin PL.dA, ∑ aR : Fin PR.dA, ∑ ch : Bool,
      ∑ bS : Fin PS.dB, ∑ trB : Bool, ∑ bL : Fin PL.dB, ∑ bR : Fin PR.dB,
        (if (trB, bS) ∈ PS.accept y then
          (if (ch, bL) ∈ PL.accept y then
            ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖ψL_fin.ofLp (aL, ch, bL)‖ ^ 2 *
              ‖uR.ofLp aR‖ ^ 2 * ‖vR.ofLp bR‖ ^ 2 else 0)
         else
          (if (ch, bR) ∈ PR.accept y then
            ‖ψS_fin.ofLp (aS, trB, bS)‖ ^ 2 * ‖uL.ofLp aL‖ ^ 2 * ‖vL.ofLp bL‖ ^ 2 *
              ‖ψR_fin.ofLp (aR, ch, bR)‖ ^ 2 else 0))
  · refine Finset.sum_congr rfl fun aS _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aL _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aR _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ch _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bS _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun trB _ ↦ ?_
    have s1 : ∀ g : Bool → Fin PL.dB → Fin PR.dB → ℝ,
        (∑ brB, ∑ bL, ∑ bR, g brB bL bR) = ∑ bL, ∑ bR, ∑ brB, g brB bL bR := fun g ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hbr_in : ∀ (F : Bool → Bool → Fin PL.dB → Fin PR.dB → ℝ),
        (∑ brA, ∑ brB, ∑ bL, ∑ bR, F brA brB bL bR) =
          ∑ bL, ∑ bR, ∑ brA, ∑ brB, F brA brB bL bR := fun F ↦ by
      simp_rw [s1]
    rw [hbr_in]
    exact Finset.sum_congr rfl fun bL _ ↦ Finset.sum_congr rfl fun bR _ ↦
      hsum_br aS aL aR ch bS trB bL bR
  · rw [← cond_ht1 PS PL PR x y ψS_fin ψL_fin uR vR huR hvR hpS_eq hpL_eq,
      ← cond_ht2 PS PL PR x y ψS_fin ψR_fin uL vL huL hvL hpS_compl hpR_eq]
    iterate 8 (rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    split_ifs <;> simp

end AltCond

end Papers.lipics_stacs_2024_39
