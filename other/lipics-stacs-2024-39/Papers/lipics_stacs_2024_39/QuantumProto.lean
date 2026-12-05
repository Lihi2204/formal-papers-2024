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
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.lipics_stacs_2024_39.Defs

import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction Transcript Decomposition for Quantum Communication Protocols

This module develops the channel-transcript matrix decomposition for bounded-qubit
`QuantumProtocol`s (`acceptProb_eq_real_bilinear` and `acceptProb_zero_cost_eq`). Every `c`-qubit
protocol `P` decomposes over channel transcripts `ch : BitString c` into products of contraction
matrices for Alice (`stepAMat`) and Bob (`finalBOp`), yielding a sum of `2 * 4^c` real
bilinear forms with norm-bounded factors `qVecU` and `qVecV` independent of the private workspace
dimensions `dA, dB`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix

/-! ### Contraction Matrices and Unitary Blocks -/

private def IsContraction {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : Prop :=
  ∀ v : n → ℂ, ∑ i : m, ‖(M *ᵥ v) i‖ ^ 2 ≤ ∑ j : n, ‖v j‖ ^ 2

private theorem isContraction_zero {m n : Type*} [Fintype m] [Fintype n] :
    IsContraction (0 : Matrix m n ℂ) := by
  intro v
  simp only [zero_mulVec, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem isContraction_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {M : Matrix m n ℂ} {N : Matrix n p ℂ} (hM : IsContraction M) (hN : IsContraction N) :
    IsContraction (M * N) := by
  intro v
  rw [← mulVec_mulVec]
  exact (hM (N *ᵥ v)).trans (hN v)

private theorem norm_sq_eq_re_star_mul (u : ℂ) : ‖u‖ ^ 2 = (star u * u).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem isContraction_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} (hM : IsContraction M) : IsContraction Mᴴ := by
  intro w
  let z : n → ℂ := Mᴴ *ᵥ w
  have hid : (∑ j : n, star (z j) * z j) = ∑ i : m, star ((M *ᵥ z) i) * w i := by
    calc ∑ j : n, star (z j) * z j
        = ∑ j : n, star (z j) * ∑ i : m, star (M i j) * w i := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (star (z j) * ·) ?_
          simp [z, mulVec, dotProduct, conjTranspose_apply]
      _ = ∑ j : n, ∑ i : m, (star (M i j * z j)) * w i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_mul]; ring
      _ = ∑ i : m, ∑ j : n, (star (M i j * z j)) * w i := Finset.sum_comm
      _ = ∑ i : m, star ((M *ᵥ z) i) * w i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, ← star_sum]
          rfl
  have hre : ∑ j : n, ‖z j‖ ^ 2 = ∑ i : m, (star ((M *ᵥ z) i) * w i).re := by
    simp_rw [norm_sq_eq_re_star_mul]
    rw [← Complex.re_sum, hid, Complex.re_sum]
  have hcs : ∑ j : n, ‖z j‖ ^ 2 ≤
      Real.sqrt (∑ i : m, ‖(M *ᵥ z) i‖ ^ 2) * Real.sqrt (∑ i : m, ‖w i‖ ^ 2) := by
    rw [hre]
    calc ∑ i : m, (star ((M *ᵥ z) i) * w i).re
        ≤ ∑ i : m, ‖star ((M *ᵥ z) i) * w i‖ := Finset.sum_le_sum fun i _ ↦ Complex.re_le_norm _
      _ = ∑ i : m, ‖(M *ᵥ z) i‖ * ‖w i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ i : m, ‖(M *ᵥ z) i‖ ^ 2) * Real.sqrt (∑ i : m, ‖w i‖ ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset m)
            (fun i ↦ ‖(M *ᵥ z) i‖) (fun i ↦ ‖w i‖)
          have hsq := Real.sqrt_le_sqrt h
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            at hsq
          exact hsq
  have hstep : ∑ j : n, ‖z j‖ ^ 2 ≤
      Real.sqrt (∑ j : n, ‖z j‖ ^ 2) * Real.sqrt (∑ i : m, ‖w i‖ ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM z)) (Real.sqrt_nonneg _))
  by_cases hz0 : ∑ j : n, ‖z j‖ ^ 2 = 0
  · rw [hz0]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hz_pos : 0 < ∑ j : n, ‖z j‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hz0)
    have hrs_pos : 0 < Real.sqrt (∑ j : n, ‖z j‖ ^ 2) := Real.sqrt_pos.mpr hz_pos
    have hmul : Real.sqrt (∑ j : n, ‖z j‖ ^ 2) * Real.sqrt (∑ j : n, ‖z j‖ ^ 2) ≤
        Real.sqrt (∑ j : n, ‖z j‖ ^ 2) * Real.sqrt (∑ i : m, ‖w i‖ ^ 2) := by
      rwa [Real.mul_self_sqrt hz_pos.le]
    have hle_sqrt := le_of_mul_le_mul_left hmul hrs_pos
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
    rwa [Real.sq_sqrt hz_pos.le, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

private noncomputable def matOfLI {α : Type*} [DecidableEq α]
    (U : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) : Matrix α α ℂ :=
  fun i j ↦ (U (WithLp.toLp 2 (Pi.single j 1))).ofLp i

private theorem toLp_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    WithLp.toLp 2 v = ∑ j : α, v j • WithLp.toLp 2 (Pi.single j (1 : ℂ) : α → ℂ) := by
  ext i
  rw [PiLp.toLp_apply]
  have hsum : (∑ j : α, v j • WithLp.toLp 2 (Pi.single j (1 : ℂ) : α → ℂ)).ofLp i =
      ∑ j : α, v j * (WithLp.toLp 2 (Pi.single j (1 : ℂ) : α → ℂ)).ofLp i := by
    induction (univ : Finset α) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
  rw [hsum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (mem_univ i) hi

private theorem matOfLI_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) (v : α → ℂ) (i : α) :
    (matOfLI U *ᵥ v) i = (U (WithLp.toLp 2 v)).ofLp i := by
  have hlin : U (WithLp.toLp 2 v) =
      ∑ j : α, v j • U (WithLp.toLp 2 (Pi.single j (1 : ℂ) : α → ℂ)) := by
    conv_lhs => rw [toLp_eq_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ map_smul U (v j) _
  rw [hlin]
  have hsum : (∑ j : α, v j • U (WithLp.toLp 2 (Pi.single j (1 : ℂ) : α → ℂ))).ofLp i =
      ∑ j : α, v j * (U (WithLp.toLp 2 (Pi.single j (1 : ℂ) : α → ℂ))).ofLp i := by
    induction (univ : Finset α) using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha, smul_eq_mul]
  rw [hsum]
  simp only [mulVec, dotProduct, matOfLI]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem isContraction_matOfLI {α : Type*} [Fintype α] [DecidableEq α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    IsContraction (matOfLI U.toLinearMap) := by
  intro v
  have hnorm : ∑ i : α, ‖(matOfLI U.toLinearMap *ᵥ v) i‖ ^ 2 = ‖U (WithLp.toLp 2 v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matOfLI_mulVec]
    rfl
  rw [hnorm, U.norm_map, EuclideanSpace.norm_sq_eq]

private noncomputable def aliceBlock {dA : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))
    (cOut cIn : Bool) : Matrix (Fin dA) (Fin dA) ℂ :=
  fun a a' ↦ matOfLI U (a, cOut) (a', cIn)

private noncomputable def bobBlock {dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (cOut cIn : Bool) : Matrix (Fin dB) (Fin dB) ℂ :=
  fun b b' ↦ matOfLI V (cOut, b) (cIn, b')

private theorem isContraction_aliceBlock {dA : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))
    (cOut cIn : Bool) : IsContraction (aliceBlock U.toLinearMap cOut cIn) := by
  intro v
  let w : Fin dA × Bool → ℂ := fun p ↦ if p.2 = cIn then v p.1 else 0
  have hmul (a : Fin dA) :
      (aliceBlock U.toLinearMap cOut cIn *ᵥ v) a = (matOfLI U.toLinearMap *ᵥ w) (a, cOut) := by
    simp only [mulVec, dotProduct, aliceBlock, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_eq_single cIn]
    · simp [w]
    · intro c _ hc; simp [w, hc]
    · intro hc; exact absurd (mem_univ cIn) hc
  have hle1 : ∑ a : Fin dA, ‖(aliceBlock U.toLinearMap cOut cIn *ᵥ v) a‖ ^ 2 ≤
      ∑ p : Fin dA × Bool, ‖(matOfLI U.toLinearMap *ᵥ w) p‖ ^ 2 := by
    simp_rw [hmul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖(matOfLI U.toLinearMap *ᵥ w) (a, c)‖)
      (mem_univ cOut)
  have hle2 : ∑ p : Fin dA × Bool, ‖(matOfLI U.toLinearMap *ᵥ w) p‖ ^ 2 ≤
      ∑ p : Fin dA × Bool, ‖w p‖ ^ 2 := isContraction_matOfLI U w
  have hw_eq : ∑ p : Fin dA × Bool, ‖w p‖ ^ 2 = ∑ a : Fin dA, ‖v a‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single cIn]
    · simp [w]
    · intro c _ hc; simp [w, hc]
    · intro hc; exact absurd (mem_univ cIn) hc
  exact hle1.trans (hle2.trans_eq hw_eq)

private theorem sum_sq_bobBlock_eq {dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (cIn : Bool) (v : Fin dB → ℂ) :
    ∑ cOut : Bool, ∑ b : Fin dB, ‖(bobBlock V.toLinearMap cOut cIn *ᵥ v) b‖ ^ 2 =
      ∑ b : Fin dB, ‖v b‖ ^ 2 := by
  let w : Bool × Fin dB → ℂ := fun p ↦ if p.1 = cIn then v p.2 else 0
  have hmul (cOut : Bool) (b : Fin dB) :
      (bobBlock V.toLinearMap cOut cIn *ᵥ v) b = (matOfLI V.toLinearMap *ᵥ w) (cOut, b) := by
    simp only [mulVec, dotProduct, bobBlock, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single cIn]
    · simp [w]
    · intro c _ hc; simp [w, hc]
    · intro hc; exact absurd (mem_univ cIn) hc
  have h1 : ∑ cOut : Bool, ∑ b : Fin dB, ‖(bobBlock V.toLinearMap cOut cIn *ᵥ v) b‖ ^ 2 =
      ‖V (WithLp.toLp 2 w)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun cOut _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hmul, matOfLI_mulVec]; rfl
  have hw_eq : ‖WithLp.toLp 2 w‖ ^ 2 = ∑ b : Fin dB, ‖v b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single cIn]
    · simp [w]
    · intro c _ hc; simp [w, hc]
    · intro hc; exact absurd (mem_univ cIn) hc
  rw [h1, V.norm_map, hw_eq]

private theorem isContraction_bobBlock {dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (cOut cIn : Bool) : IsContraction (bobBlock V.toLinearMap cOut cIn) := by
  intro v
  calc ∑ b : Fin dB, ‖(bobBlock V.toLinearMap cOut cIn *ᵥ v) b‖ ^ 2
      ≤ ∑ c : Bool, ∑ b : Fin dB, ‖(bobBlock V.toLinearMap c cIn *ᵥ v) b‖ ^ 2 :=
        Finset.single_le_sum (f :=
          fun c ↦ ∑ b : Fin dB, ‖(bobBlock V.toLinearMap c cIn *ᵥ v) b‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ cOut)
    _ = ∑ b : Fin dB, ‖v b‖ ^ 2 := sum_sq_bobBlock_eq V cIn v

/-! ### Channel-Transcript Decomposition of `QuantumProtocol` -/

private def curBit : {t : ℕ} → BitString t → Bool
  | 0, _ => false
  | t + 1, ch => ch ⟨t, Nat.lt_succ_self t⟩

private def stepPrefix {t : ℕ} (ch : BitString (t + 1)) : BitString t :=
  fun i ↦ ch ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private def snocBit {t : ℕ} (ch : BitString t) (b : Bool) : BitString (t + 1) :=
  fun i ↦ if h : i.val < t then ch ⟨i.val, h⟩ else b

private def bitStringSuccEquiv (t : ℕ) : (BitString t × Bool) ≃ BitString (t + 1) where
  toFun p := snocBit p.1 p.2
  invFun ch := (stepPrefix ch, ch ⟨t, Nat.lt_succ_self t⟩)
  left_inv p := by
    ext i
    · simp only [stepPrefix, snocBit, i.isLt, ↓reduceDIte, Fin.eta]
    · simp only [snocBit, lt_self_iff_false, ↓reduceDIte]
  right_inv ch := by
    funext i
    by_cases h : i.val < t
    · simp only [snocBit, h, ↓reduceDIte, stepPrefix]
    · have hi : i.val = t := by have := i.isLt; omega
      simp only [snocBit, h, ↓reduceDIte]
      congr 1; exact Fin.ext hi.symm

private noncomputable def stepAMat {X Y : Type*} (P : QuantumProtocol X Y) (x : X) :
    ∀ t : ℕ, BitString t → Matrix (Fin P.dA) (Fin P.dA) ℂ
  | 0, _ => matOfLI (P.initA x).toLinearMap
  | t + 1, ch =>
    match P.steps[t]? with
    | none => 0
    | some (.alice U) =>
      aliceBlock (U x).toLinearMap (curBit ch) (curBit (stepPrefix ch)) *
        stepAMat P x t (stepPrefix ch)
    | some (.bob _) => stepAMat P x t (stepPrefix ch)

private noncomputable def stepBMat {X Y : Type*} (P : QuantumProtocol X Y) (y : Y) :
    ∀ t : ℕ, BitString t → Matrix (Fin P.dB) (Fin P.dB) ℂ
  | 0, _ => matOfLI (P.initB y).toLinearMap
  | t + 1, ch =>
    match P.steps[t]? with
    | none => 0
    | some (.alice _) => stepBMat P y t (stepPrefix ch)
    | some (.bob V) =>
      bobBlock (V y).toLinearMap (curBit ch) (curBit (stepPrefix ch)) *
        stepBMat P y t (stepPrefix ch)

private theorem isContraction_stepAMat {X Y : Type*} (P : QuantumProtocol X Y) (x : X) :
    ∀ (t : ℕ) (ch : BitString t), IsContraction (stepAMat P x t ch)
  | 0, _ => isContraction_matOfLI (P.initA x)
  | t + 1, ch => by
    dsimp only [stepAMat]
    cases P.steps[t]? with
    | none => exact isContraction_zero
    | some s =>
      cases s with
      | alice U =>
        exact isContraction_mul (isContraction_aliceBlock (U x) _ _)
          (isContraction_stepAMat P x t (stepPrefix ch))
      | bob _ => exact isContraction_stepAMat P x t (stepPrefix ch)

private theorem isContraction_stepBMat {X Y : Type*} (P : QuantumProtocol X Y) (y : Y) :
    ∀ (t : ℕ) (ch : BitString t), IsContraction (stepBMat P y t ch)
  | 0, _ => isContraction_matOfLI (P.initB y)
  | t + 1, ch => by
    dsimp only [stepBMat]
    cases P.steps[t]? with
    | none => exact isContraction_zero
    | some s =>
      cases s with
      | alice _ => exact isContraction_stepBMat P y t (stepPrefix ch)
      | bob V =>
        exact isContraction_mul (isContraction_bobBlock (V y) _ _)
          (isContraction_stepBMat P y t (stepPrefix ch))

private noncomputable def prefixState {X Y : Type*} (P : QuantumProtocol X Y) (x : X) (y : Y)
    (t : ℕ) : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB) :=
  (P.steps.take t).foldl (fun ψ s ↦ applyStep x y s ψ)
    (liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState))

private theorem liftAliceWorkspace_apply_mat {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftAliceWorkspace U ψ).ofLp (a, c, b) =
      ∑ a' : Fin dA, matOfLI U.toLinearMap a a' * ψ.ofLp (a', c, b) := by
  have h1 : (liftAliceWorkspace U ψ).ofLp (a, c, b) =
      (U.toLinearMap (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b))).ofLp a := rfl
  rw [h1, ← matOfLI_mulVec]
  rfl

private theorem liftBobWorkspace_apply_mat {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftBobWorkspace V ψ).ofLp (a, c, b) =
      ∑ b' : Fin dB, matOfLI V.toLinearMap b b' * ψ.ofLp (a, c, b') := by
  have h1 : (liftBobWorkspace V ψ).ofLp (a, c, b) =
      (V.toLinearMap (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b'))).ofLp b := rfl
  rw [h1, ← matOfLI_mulVec]
  rfl

private theorem liftAliceChannel_apply_mat {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftAliceChannel U ψ).ofLp (a, c, b) =
      ∑ a' : Fin dA, ∑ c' : Bool, aliceBlock U.toLinearMap c c' a a' * ψ.ofLp (a', c', b) := by
  have h1 : (liftAliceChannel U ψ).ofLp (a, c, b) =
      (U.toLinearMap (WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, b))).ofLp (a, c) :=
        rfl
  rw [h1, ← matOfLI_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, aliceBlock]

private theorem liftBobChannel_apply_mat {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftBobChannel V ψ).ofLp (a, c, b) =
      ∑ c' : Bool, ∑ b' : Fin dB, bobBlock V.toLinearMap c c' b b' * ψ.ofLp (a, c', b') := by
  have h1 : (liftBobChannel V ψ).ofLp (a, c, b) =
      (V.toLinearMap (WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (a, q.1, q.2))).ofLp (c, b) :=
        rfl
  rw [h1, ← matOfLI_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, bobBlock]

private theorem prefixState_apply {X Y : Type*} (P : QuantumProtocol X Y) (x : X) (y : Y) :
    ∀ t ≤ P.steps.length, ∀ a c b,
      (prefixState P x y t).ofLp (a, c, b) =
        ∑ ch : BitString t, (if curBit ch = c then (1 : ℂ) else 0) *
          ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
            stepAMat P x t ch a a₀ * stepBMat P y t ch b b₀ * P.init.ofLp (a₀, b₀)
  | 0, _, a, c, b => by
    have hpref : prefixState P x y 0 =
        liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState) := rfl
    rw [hpref, liftBobWorkspace_apply_mat]
    simp_rw [liftAliceWorkspace_apply_mat]
    have hinit : ∀ a' b', P.initState.ofLp (a', c, b') =
        if false = c then P.init.ofLp (a', b') else 0 := by
      intro a' b'
      change (if c then (0 : ℂ) else P.init.ofLp (a', b')) =
        if false = c then P.init.ofLp (a', b') else 0
      cases c <;> simp
    simp_rw [hinit]
    have hsum0 : ∑ ch : BitString 0, (if curBit ch = c then (1 : ℂ) else 0) *
          ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
            stepAMat P x 0 ch a a₀ * stepBMat P y 0 ch b b₀ * P.init.ofLp (a₀, b₀) =
        (if false = c then (1 : ℂ) else 0) *
          ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
            matOfLI (P.initA x).toLinearMap a a₀ * matOfLI (P.initB y).toLinearMap b b₀ *
              P.init.ofLp (a₀, b₀) := by
      rw [Fintype.sum_unique]; rfl
    rw [hsum0]
    cases c
    · simp only [one_mul, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₀ _ ↦ by ring
    · simp
  | t + 1, ht, a, c, b => by
    have ht' : t < P.steps.length := ht
    have htake : P.steps.take (t + 1) = P.steps.take t ++ [P.steps[t]] :=
      List.take_succ_eq_append_getElem ht'
    have hpref : prefixState P x y (t + 1) =
        applyStep x y P.steps[t] (prefixState P x y t) := by
      simp only [prefixState, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := prefixState_apply P x y t (by omega)
    rw [hpref]
    have hsplit_sum :
        ∀ F : BitString (t + 1) → ℂ,
          ∑ ch : BitString (t + 1), F ch =
            ∑ chPrev : BitString t, ∑ cNext : Bool, F (snocBit chPrev cNext) := fun F ↦ by
      rw [← Fintype.sum_equiv (bitStringSuccEquiv t) _ F (fun _ ↦ rfl), Fintype.sum_prod_type]
      rfl
    rw [hsplit_sum]
    have hget : P.steps[t]? = some P.steps[t] := List.getElem?_eq_getElem ht'
    cases hs : P.steps[t] with
    | alice U =>
      have happ : applyStep x y (.alice U) (prefixState P x y t) =
          liftAliceChannel (U x) (prefixState P x y t) := rfl
      rw [happ, liftAliceChannel_apply_mat]
      simp_rw [ih]
      have hterm : ∀ chPrev : BitString t,
          ∑ cNext : Bool,
              (if curBit (snocBit chPrev cNext) = c then (1 : ℂ) else 0) *
                ∑ a₀, ∑ b₀, stepAMat P x (t + 1) (snocBit chPrev cNext) a a₀ *
                  stepBMat P y (t + 1) (snocBit chPrev cNext) b b₀ * P.init.ofLp (a₀, b₀) =
            ∑ a₀, ∑ b₀,
              (aliceBlock (U x).toLinearMap c (curBit chPrev) * stepAMat P x t chPrev) a a₀ *
                stepBMat P y t chPrev b b₀ * P.init.ofLp (a₀, b₀) := by
        intro chPrev
        rw [Finset.sum_eq_single c]
        · have hc_eq : curBit (snocBit chPrev c) = c := by
            simp only [curBit, snocBit, lt_self_iff_false, ↓reduceDIte]
          have hp_eq : stepPrefix (snocBit chPrev c) = chPrev := by
            ext i; simp [stepPrefix, snocBit, i.isLt]
          simp only [hc_eq, ↓reduceIte, one_mul, stepAMat, stepBMat, hget, hs, hp_eq]
        · intro cNext _ hcne
          have hc_eq : curBit (snocBit chPrev cNext) = cNext := by
            simp only [curBit, snocBit, lt_self_iff_false, ↓reduceDIte]
          simp [hc_eq, hcne]
        · intro hc; exact absurd (mem_univ c) hc
      simp_rw [hterm]
      calc ∑ a' : Fin P.dA, ∑ c' : Bool, aliceBlock (U x).toLinearMap c c' a a' *
              ∑ chPrev : BitString t, (if curBit chPrev = c' then (1 : ℂ) else 0) *
                ∑ a₀, ∑ b₀, stepAMat P x t chPrev a' a₀ * stepBMat P y t chPrev b b₀ *
                  P.init.ofLp (a₀, b₀)
          = ∑ a' : Fin P.dA, ∑ chPrev : BitString t, ∑ c' : Bool,
              aliceBlock (U x).toLinearMap c c' a a' *
                ((if curBit chPrev = c' then (1 : ℂ) else 0) *
                  ∑ a₀, ∑ b₀, stepAMat P x t chPrev a' a₀ * stepBMat P y t chPrev b b₀ *
                    P.init.ofLp (a₀, b₀)) := by
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ ↦ Finset.mul_sum _ _ _
        _ = ∑ a' : Fin P.dA, ∑ chPrev : BitString t,
              aliceBlock (U x).toLinearMap c (curBit chPrev) a a' *
                ∑ a₀, ∑ b₀, stepAMat P x t chPrev a' a₀ * stepBMat P y t chPrev b b₀ *
                  P.init.ofLp (a₀, b₀) := by
            refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun chPrev _ ↦ ?_
            rw [Finset.sum_eq_single (curBit chPrev)]
            · simp
            · intro c' _ hc'; simp [hc'.symm]
            · intro hc; exact absurd (mem_univ _) hc
        _ = ∑ chPrev : BitString t, ∑ a' : Fin P.dA,
              aliceBlock (U x).toLinearMap c (curBit chPrev) a a' *
                ∑ a₀, ∑ b₀, stepAMat P x t chPrev a' a₀ * stepBMat P y t chPrev b b₀ *
                  P.init.ofLp (a₀, b₀) := Finset.sum_comm
        _ = ∑ chPrev : BitString t, ∑ a₀, ∑ b₀,
              (aliceBlock (U x).toLinearMap c (curBit chPrev) * stepAMat P x t chPrev) a a₀ *
                stepBMat P y t chPrev b b₀ * P.init.ofLp (a₀, b₀) := by
            refine Finset.sum_congr rfl fun chPrev _ ↦ ?_
            have hmat : ∀ a₀ : Fin P.dA,
                (aliceBlock (U x).toLinearMap c (curBit chPrev) * stepAMat P x t chPrev) a a₀ =
                  ∑ a' : Fin P.dA, aliceBlock (U x).toLinearMap c (curBit chPrev) a a' *
                    stepAMat P x t chPrev a' a₀ := fun a₀ ↦ Matrix.mul_apply
            simp_rw [hmat, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm (s := univ) (t := univ)]
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [Finset.sum_comm (s := univ) (t := univ)]
            refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
    | bob V =>
      have happ : applyStep x y (.bob V) (prefixState P x y t) =
          liftBobChannel (V y) (prefixState P x y t) := rfl
      rw [happ, liftBobChannel_apply_mat]
      simp_rw [ih]
      have hterm : ∀ chPrev : BitString t,
          ∑ cNext : Bool,
              (if curBit (snocBit chPrev cNext) = c then (1 : ℂ) else 0) *
                ∑ a₀, ∑ b₀, stepAMat P x (t + 1) (snocBit chPrev cNext) a a₀ *
                  stepBMat P y (t + 1) (snocBit chPrev cNext) b b₀ * P.init.ofLp (a₀, b₀) =
            ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ *
              (bobBlock (V y).toLinearMap c (curBit chPrev) * stepBMat P y t chPrev) b b₀ *
                P.init.ofLp (a₀, b₀) := by
        intro chPrev
        rw [Finset.sum_eq_single c]
        · have hc_eq : curBit (snocBit chPrev c) = c := by
            simp only [curBit, snocBit, lt_self_iff_false, ↓reduceDIte]
          have hp_eq : stepPrefix (snocBit chPrev c) = chPrev := by
            ext i; simp [stepPrefix, snocBit, i.isLt]
          simp only [hc_eq, ↓reduceIte, one_mul, stepAMat, stepBMat, hget, hs, hp_eq]
        · intro cNext _ hcne
          have hc_eq : curBit (snocBit chPrev cNext) = cNext := by
            simp only [curBit, snocBit, lt_self_iff_false, ↓reduceDIte]
          simp [hc_eq, hcne]
        · intro hc; exact absurd (mem_univ c) hc
      simp_rw [hterm]
      calc ∑ c' : Bool, ∑ b' : Fin P.dB, bobBlock (V y).toLinearMap c c' b b' *
              ∑ chPrev : BitString t, (if curBit chPrev = c' then (1 : ℂ) else 0) *
                ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                  P.init.ofLp (a₀, b₀)
          = ∑ chPrev : BitString t, ∑ c' : Bool, ∑ b' : Fin P.dB,
              bobBlock (V y).toLinearMap c c' b b' *
                ((if curBit chPrev = c' then (1 : ℂ) else 0) *
                  ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                    P.init.ofLp (a₀, b₀)) := by
            have hc1 : ∀ c' : Bool, ∑ b' : Fin P.dB, bobBlock (V y).toLinearMap c c' b b' *
                  ∑ chPrev : BitString t, (if curBit chPrev = c' then (1 : ℂ) else 0) *
                    ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                      P.init.ofLp (a₀, b₀) =
                ∑ chPrev : BitString t, ∑ b' : Fin P.dB,
                  bobBlock (V y).toLinearMap c c' b b' *
                    ((if curBit chPrev = c' then (1 : ℂ) else 0) *
                      ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                        P.init.ofLp (a₀, b₀)) := by
              intro c'
              trans ∑ b' : Fin P.dB, ∑ chPrev : BitString t,
                  bobBlock (V y).toLinearMap c c' b b' *
                    ((if curBit chPrev = c' then (1 : ℂ) else 0) *
                      ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                        P.init.ofLp (a₀, b₀))
              · exact Finset.sum_congr rfl fun b' _ ↦ Finset.mul_sum _ _ _
              · exact Finset.sum_comm (s := univ) (t := univ)
            simp_rw [hc1]
            exact Finset.sum_comm (s := univ) (t := univ)
        _ = ∑ chPrev : BitString t, ∑ b' : Fin P.dB,
              bobBlock (V y).toLinearMap c (curBit chPrev) b b' *
                ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                  P.init.ofLp (a₀, b₀) := by
            refine Finset.sum_congr rfl fun chPrev _ ↦ ?_
            rw [Finset.sum_eq_single (curBit chPrev)]
            · simp
            · intro c' _ hc'; simp [hc'.symm]
            · intro hc; exact absurd (mem_univ _) hc
        _ = ∑ chPrev : BitString t, ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ *
              (bobBlock (V y).toLinearMap c (curBit chPrev) * stepBMat P y t chPrev) b b₀ *
                P.init.ofLp (a₀, b₀) := by
            refine Finset.sum_congr rfl fun chPrev _ ↦ ?_
            have hmat : ∀ b₀ : Fin P.dB,
                (bobBlock (V y).toLinearMap c (curBit chPrev) * stepBMat P y t chPrev) b b₀ =
                  ∑ b' : Fin P.dB, bobBlock (V y).toLinearMap c (curBit chPrev) b b' *
                    stepBMat P y t chPrev b' b₀ := fun b₀ ↦ Matrix.mul_apply
            have hlhs : ∑ b' : Fin P.dB, bobBlock (V y).toLinearMap c (curBit chPrev) b b' *
                  ∑ a₀, ∑ b₀, stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                    P.init.ofLp (a₀, b₀) =
                ∑ b' : Fin P.dB, ∑ a₀, ∑ b₀,
                  bobBlock (V y).toLinearMap c (curBit chPrev) b b' *
                    (stepAMat P x t chPrev a a₀ * stepBMat P y t chPrev b' b₀ *
                      P.init.ofLp (a₀, b₀)) := by
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.mul_sum _ _ _
            rw [hlhs, Finset.sum_comm (s := univ) (t := univ)]
            refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            rw [Finset.sum_comm (s := univ) (t := univ)]
            refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
            rw [hmat b₀, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b' _ ↦ by ring

private noncomputable def finalBOp {X Y : Type*} (P : QuantumProtocol X Y) (y : Y)
    (ch : BitString P.steps.length) : Matrix (Bool × Fin P.dB) (Fin P.dB) ℂ :=
  fun p b₀ ↦
    if p ∈ P.accept y then
      (bobBlock (P.finalB y).toLinearMap p.1 (curBit ch) * stepBMat P y P.steps.length ch) p.2 b₀
    else 0

private theorem isContraction_finalBOp {X Y : Type*} (P : QuantumProtocol X Y) (y : Y)
    (ch : BitString P.steps.length) : IsContraction (finalBOp P y ch) := by
  intro v
  let w : Fin P.dB → ℂ := stepBMat P y P.steps.length ch *ᵥ v
  have hle1 : ∑ p : Bool × Fin P.dB, ‖(finalBOp P y ch *ᵥ v) p‖ ^ 2 ≤
      ∑ cOut : Bool, ∑ b : Fin P.dB,
        ‖(bobBlock (P.finalB y).toLinearMap cOut (curBit ch) *ᵥ w) b‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun cOut _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hp : (cOut, b) ∈ P.accept y
    · have heq : (finalBOp P y ch *ᵥ v) (cOut, b) =
          (bobBlock (P.finalB y).toLinearMap cOut (curBit ch) *ᵥ w) b := by
        simp only [mulVec, dotProduct, finalBOp, hp, ↓reduceIte, w]
        have hmat : ∀ x : Fin P.dB,
            (bobBlock (P.finalB y).toLinearMap cOut (curBit ch) * stepBMat P y P.steps.length ch)
              b x =
              ∑ b', bobBlock (P.finalB y).toLinearMap cOut (curBit ch) b b' *
                stepBMat P y P.steps.length ch b' x := fun x ↦ Matrix.mul_apply
        simp_rw [hmat, Finset.sum_mul]
        rw [Finset.sum_comm (s := univ) (t := univ)]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
      rw [heq]
    · have h0 : (finalBOp P y ch *ᵥ v) (cOut, b) = 0 := by
        simp [mulVec, dotProduct, finalBOp, hp]
      rw [h0, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  have hle2 : ∑ cOut : Bool, ∑ b : Fin P.dB,
        ‖(bobBlock (P.finalB y).toLinearMap cOut (curBit ch) *ᵥ w) b‖ ^ 2 =
      ∑ b : Fin P.dB, ‖w b‖ ^ 2 := sum_sq_bobBlock_eq (P.finalB y) (curBit ch) w
  have hle3 : ∑ b : Fin P.dB, ‖w b‖ ^ 2 ≤ ∑ b₀ : Fin P.dB, ‖v b₀‖ ^ 2 :=
    isContraction_stepBMat P y P.steps.length ch v
  exact hle1.trans (hle2.le.trans hle3)

private theorem finalState_ofLp_eq {X Y : Type*} (P : QuantumProtocol X Y) (x : X) (y : Y)
    (a : Fin P.dA) (p : Bool × Fin P.dB) :
    (if p ∈ P.accept y then (P.finalState x y).ofLp (a, p.1, p.2) else 0) =
      ∑ ch : BitString P.steps.length, ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
        stepAMat P x P.steps.length ch a a₀ * finalBOp P y ch p b₀ * P.init.ofLp (a₀, b₀) := by
  by_cases hp : p ∈ P.accept y
  · simp only [hp, ↓reduceIte]
    have hfin : P.finalState x y =
        liftBobChannel (P.finalB y) (prefixState P x y P.steps.length) := by
      change liftBobChannel (P.finalB y) _ = liftBobChannel (P.finalB y) _
      congr 1
      simp only [prefixState, List.take_length]
    rw [hfin, liftBobChannel_apply_mat]
    have hpref := fun a c' b' ↦ prefixState_apply P x y P.steps.length le_rfl a c' b'
    simp_rw [hpref]
    calc ∑ c' : Bool, ∑ b' : Fin P.dB, bobBlock (P.finalB y).toLinearMap p.1 c' p.2 b' *
            ∑ ch : BitString P.steps.length, (if curBit ch = c' then (1 : ℂ) else 0) *
              ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀)
        = ∑ ch : BitString P.steps.length, ∑ c' : Bool, ∑ b' : Fin P.dB,
            bobBlock (P.finalB y).toLinearMap p.1 c' p.2 b' *
              ((if curBit ch = c' then (1 : ℂ) else 0) *
                ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                  stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀)) := by
          have hc1 : ∀ c' : Bool, ∑ b' : Fin P.dB,
                bobBlock (P.finalB y).toLinearMap p.1 c' p.2 b' *
                  ∑ ch : BitString P.steps.length, (if curBit ch = c' then (1 : ℂ) else 0) *
                    ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                      stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀) =
              ∑ ch : BitString P.steps.length, ∑ b' : Fin P.dB,
                bobBlock (P.finalB y).toLinearMap p.1 c' p.2 b' *
                  ((if curBit ch = c' then (1 : ℂ) else 0) *
                    ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                      stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀)) := by
            intro c'
            trans ∑ b' : Fin P.dB, ∑ ch : BitString P.steps.length,
                bobBlock (P.finalB y).toLinearMap p.1 c' p.2 b' *
                  ((if curBit ch = c' then (1 : ℂ) else 0) *
                    ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                      stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀))
            · exact Finset.sum_congr rfl fun b' _ ↦ Finset.mul_sum _ _ _
            · exact Finset.sum_comm (s := univ) (t := univ)
          simp_rw [hc1]
          exact Finset.sum_comm (s := univ) (t := univ)
      _ = ∑ ch : BitString P.steps.length, ∑ b' : Fin P.dB,
            bobBlock (P.finalB y).toLinearMap p.1 (curBit ch) p.2 b' *
              ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀) := by
          refine Finset.sum_congr rfl fun ch _ ↦ ?_
          rw [Finset.sum_eq_single (curBit ch)]
          · simp
          · intro c' _ hc'; simp [hc'.symm]
          · intro hc; exact absurd (mem_univ _) hc
      _ = ∑ ch : BitString P.steps.length, ∑ a₀, ∑ b₀,
            stepAMat P x P.steps.length ch a a₀ * finalBOp P y ch p b₀ * P.init.ofLp (a₀, b₀) := by
          refine Finset.sum_congr rfl fun ch _ ↦ ?_
          have hmat : ∀ b₀ : Fin P.dB, finalBOp P y ch p b₀ =
              ∑ b' : Fin P.dB, bobBlock (P.finalB y).toLinearMap p.1 (curBit ch) p.2 b' *
                stepBMat P y P.steps.length ch b' b₀ := fun b₀ ↦ by
            simp only [finalBOp, hp, ↓reduceIte]; exact Matrix.mul_apply
          have hlhs : ∑ b' : Fin P.dB, bobBlock (P.finalB y).toLinearMap p.1 (curBit ch) p.2 b' *
                ∑ a₀, ∑ b₀, stepAMat P x P.steps.length ch a a₀ *
                  stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀) =
              ∑ b' : Fin P.dB, ∑ a₀, ∑ b₀,
                bobBlock (P.finalB y).toLinearMap p.1 (curBit ch) p.2 b' *
                  (stepAMat P x P.steps.length ch a a₀ *
                    stepBMat P y P.steps.length ch b' b₀ * P.init.ofLp (a₀, b₀)) := by
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.mul_sum _ _ _
          rw [hlhs, Finset.sum_comm (s := univ) (t := univ)]
          refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
          rw [Finset.sum_comm (s := univ) (t := univ)]
          refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
          rw [hmat b₀, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ ↦ by ring
  · simp [hp, finalBOp]

private theorem acceptProb_eq_sum_norm_sq {X Y : Type*} (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.acceptProb x y = ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
      ‖∑ ch : BitString P.steps.length, ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
        stepAMat P x P.steps.length ch a a₀ * finalBOp P y ch p b₀ * P.init.ofLp (a₀, b₀)‖ ^ 2 := by
  classical
  have hmeas : P.acceptProb x y =
      ∑ r : Fin P.dA × Bool × Fin P.dB,
        if (r.2.1, r.2.2) ∈ P.accept y then ‖(P.finalState x y).ofLp r‖ ^ 2 else 0 := by
    change measureProb (P.finalState x y) (univ.filter fun q ↦ (q.2.1, q.2.2) ∈ P.accept y) = _
    rw [measureProb, Finset.sum_filter]
  rw [hmeas, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← finalState_ofLp_eq P x y a (c, b)]
  split_ifs <;> simp

private theorem stepAMat_zero {X Y : Type*} (P : QuantumProtocol X Y) (x : X)
    (hlen : P.steps.length = 0) (ch : BitString P.steps.length) :
    stepAMat P x P.steps.length ch = matOfLI (P.initA x).toLinearMap := by
  revert ch; rw [hlen]; intro ch; rfl

/-- A zero-step quantum protocol (`steps = []`) has acceptance probability independent of Alice's
input `x`. -/
theorem acceptProb_zero_cost_eq {X Y : Type*} (P : QuantumProtocol X Y)
    (hlen : P.steps = []) (x₁ x₂ : X) (y : Y) :
    P.acceptProb x₁ y = P.acceptProb x₂ y := by
  replace hlen : P.steps.length = 0 := by simp [hlen]
  have hform (x : X) :
      P.acceptProb x y = ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
        ‖∑ a₀ : Fin P.dA,
          matOfLI (P.initA x).toLinearMap a a₀ *
            ∑ b₀ : Fin P.dB,
              finalBOp P y (fun i ↦ False.elim (Nat.not_lt_zero i.val (hlen ▸ i.isLt))) p b₀ *
              P.init.ofLp (a₀, b₀)‖ ^ 2 := by
    rw [acceptProb_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    have hch : (univ : Finset (BitString P.steps.length)) =
        {fun i ↦ False.elim (Nat.not_lt_zero i.val (hlen ▸ i.isLt))} := by
      ext ch; simp only [mem_univ, mem_singleton, true_iff]
      funext i; exact absurd (hlen ▸ i.isLt) (Nat.not_lt_zero i.val)
    rw [hch, Finset.sum_singleton, stepAMat_zero P x hlen _]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₀ _ ↦ by ring
  have hindep (x : X) (p : Bool × Fin P.dB) :
      ∑ a : Fin P.dA,
          ‖∑ a₀ : Fin P.dA,
            matOfLI (P.initA x).toLinearMap a a₀ *
              ∑ b₀ : Fin P.dB,
                finalBOp P y (fun i ↦ False.elim (Nat.not_lt_zero i.val (hlen ▸ i.isLt))) p b₀ *
                  P.init.ofLp (a₀, b₀)‖ ^ 2 =
        ∑ a₀ : Fin P.dA,
          ‖∑ b₀ : Fin P.dB,
            finalBOp P y (fun i ↦ False.elim (Nat.not_lt_zero i.val (hlen ▸ i.isLt))) p b₀ *
              P.init.ofLp (a₀, b₀)‖ ^ 2 := by
    let v : Fin P.dA → ℂ := fun a₀ ↦ ∑ b₀ : Fin P.dB,
      finalBOp P y (fun i ↦ False.elim (Nat.not_lt_zero i.val (hlen ▸ i.isLt))) p b₀ *
        P.init.ofLp (a₀, b₀)
    have hnorm : ∑ a : Fin P.dA, ‖∑ a₀ : Fin P.dA,
      matOfLI (P.initA x).toLinearMap a a₀ * v a₀‖ ^ 2 =
        ‖(P.initA x).toLinearMap (WithLp.toLp 2 v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← matOfLI_mulVec]; rfl
    rw [hnorm]
    change ‖(P.initA x) (WithLp.toLp 2 v)‖ ^ 2 = _
    rw [(P.initA x).norm_map, EuclideanSpace.norm_sq_eq]
  rw [hform x₁, hform x₂, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hindep x₁ p, hindep x₂ p]

/-! ### Bilinear Contraction Factors -/

private noncomputable def chanAOp {X Y : Type*} (P : QuantumProtocol X Y) (x : X)
    (ch₁ ch₂ : BitString P.steps.length) : Matrix (Fin P.dA) (Fin P.dA) ℂ :=
  (stepAMat P x P.steps.length ch₂)ᴴ * stepAMat P x P.steps.length ch₁

private noncomputable def chanBOp {X Y : Type*} (P : QuantumProtocol X Y) (y : Y)
    (ch₁ ch₂ : BitString P.steps.length) : Matrix (Fin P.dB) (Fin P.dB) ℂ :=
  (finalBOp P y ch₂)ᴴ * finalBOp P y ch₁

/-- Alice-side contraction factor indexed by channel transcripts `(ch₁, ch₂)` and initial basis
state `(a₀', b₀)`. -/
noncomputable def qVecU {X Y : Type*} (P : QuantumProtocol X Y) (x : X)
    (ch₁ ch₂ : BitString P.steps.length) (idx : Fin P.dA × Fin P.dB) : ℂ :=
  ∑ a₀ : Fin P.dA, chanAOp P x ch₁ ch₂ idx.1 a₀ * P.init.ofLp (a₀, idx.2)

/-- Bob-side contraction factor indexed by channel transcripts `(ch₁, ch₂)` and initial basis
state `(a₀', b₀)`. -/
noncomputable def qVecV {X Y : Type*} (P : QuantumProtocol X Y) (y : Y)
    (ch₁ ch₂ : BitString P.steps.length) (idx : Fin P.dA × Fin P.dB) : ℂ :=
  ∑ b₀' : Fin P.dB, chanBOp P y ch₁ ch₂ b₀' idx.2 * star (P.init.ofLp (idx.1, b₀'))

/-- Squared `ℓ₂` norm bound `∑ idx, ‖qVecU P x ch₁ ch₂ idx‖ ^ 2 ≤ 1`. -/
theorem sum_norm_sq_qVecU_le_one {X Y : Type*} (P : QuantumProtocol X Y) (x : X)
    (ch₁ ch₂ : BitString P.steps.length) :
    ∑ idx : Fin P.dA × Fin P.dB, ‖qVecU P x ch₁ ch₂ idx‖ ^ 2 ≤ 1 := by
  have hMA : IsContraction (chanAOp P x ch₁ ch₂) :=
    isContraction_mul (isContraction_conjTranspose (isContraction_stepAMat P x _ _))
      (isContraction_stepAMat P x _ _)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ b₀ : Fin P.dB, ∑ a₀' : Fin P.dA, ‖qVecU P x ch₁ ch₂ (a₀', b₀)‖ ^ 2
      ≤ ∑ b₀ : Fin P.dB, ∑ a₀ : Fin P.dA, ‖P.init.ofLp (a₀, b₀)‖ ^ 2 := by
        refine Finset.sum_le_sum fun b₀ _ ↦ hMA (fun a₀ ↦ P.init.ofLp (a₀, b₀))
    _ = ‖P.init‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    _ = 1 := by rw [P.norm_init, one_pow]

/-- Squared `ℓ₂` norm bound `∑ idx, ‖qVecV P y ch₁ ch₂ idx‖ ^ 2 ≤ 1`. -/
theorem sum_norm_sq_qVecV_le_one {X Y : Type*} (P : QuantumProtocol X Y) (y : Y)
    (ch₁ ch₂ : BitString P.steps.length) :
    ∑ idx : Fin P.dA × Fin P.dB, ‖qVecV P y ch₁ ch₂ idx‖ ^ 2 ≤ 1 := by
  have hMB : IsContraction (chanBOp P y ch₁ ch₂)ᴴ :=
    isContraction_conjTranspose
      (isContraction_mul (isContraction_conjTranspose (isContraction_finalBOp P y ch₂))
        (isContraction_finalBOp P y ch₁))
  have hst (a₀' : Fin P.dA) (b₀ : Fin P.dB) :
      qVecV P y ch₁ ch₂ (a₀', b₀) =
        star (((chanBOp P y ch₁ ch₂)ᴴ *ᵥ (fun b₀' ↦ P.init.ofLp (a₀', b₀'))) b₀) := by
    simp only [qVecV, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul, star_star]
    refine Finset.sum_congr rfl fun b₀' _ ↦ mul_comm _ _
  rw [Fintype.sum_prod_type]
  calc ∑ a₀' : Fin P.dA, ∑ b₀ : Fin P.dB, ‖qVecV P y ch₁ ch₂ (a₀', b₀)‖ ^ 2
      = ∑ a₀' : Fin P.dA, ∑ b₀ : Fin P.dB,
          ‖((chanBOp P y ch₁ ch₂)ᴴ *ᵥ (fun b₀' ↦ P.init.ofLp (a₀', b₀'))) b₀‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a₀' _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ ?_
        rw [hst, norm_star]
    _ ≤ ∑ a₀' : Fin P.dA, ∑ b₀' : Fin P.dB, ‖P.init.ofLp (a₀', b₀')‖ ^ 2 := by
        refine Finset.sum_le_sum fun a₀' _ ↦ hMB (fun b₀' ↦ P.init.ofLp (a₀', b₀'))
    _ = ‖P.init‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    _ = 1 := by rw [P.norm_init, one_pow]

/-- Real part squared is at most complex norm squared. -/
theorem re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- Imaginary part squared is at most complex norm squared. -/
theorem im_sq_le_norm_sq (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

/-- Decomposition of `P.acceptProb x y` as a sum of `2 * 4^(P.steps.length)` real inner products
of `qVecU` and `qVecV` components. -/
theorem acceptProb_eq_real_bilinear {X Y : Type*} (P : QuantumProtocol X Y)
    (x : X) (y : Y) :
    P.acceptProb x y =
      ∑ q : BitString P.steps.length × BitString P.steps.length × Bool,
        ∑ idx : Fin P.dA × Fin P.dB,
          (if q.2.2 then -(qVecU P x q.1 q.2.1 idx).im else (qVecU P x q.1 q.2.1 idx).re) *
          (if q.2.2 then (qVecV P y q.1 q.2.1 idx).im else (qVecV P y q.1 q.2.1 idx).re) := by
  let c := P.steps.length
  let zTerm : BitString c → Fin P.dA → (Bool × Fin P.dB) → ℂ := fun ch a p ↦
    ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
      stepAMat P x c ch a a₀ * finalBOp P y ch p b₀ * P.init.ofLp (a₀, b₀)
  have h1 : P.acceptProb x y =
      ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
        (∑ ch₁ : BitString c, ∑ ch₂ : BitString c, star (zTerm ch₂ a p) * zTerm ch₁ a p).re := by
    rw [acceptProb_eq_sum_norm_sq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    have hfold : (∑ ch : BitString c, ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
          stepAMat P x c ch a a₀ * finalBOp P y ch p b₀ * P.init.ofLp (a₀, b₀)) =
        ∑ ch : BitString c, zTerm ch a p := rfl
    rw [hfold, norm_sq_eq_re_star_mul, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := univ) (t := univ)]
  have h2 : ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
        ∑ ch₁ : BitString c, ∑ ch₂ : BitString c, star (zTerm ch₂ a p) * zTerm ch₁ a p =
      ∑ ch₁ : BitString c, ∑ ch₂ : BitString c, ∑ idx : Fin P.dA × Fin P.dB,
        qVecU P x ch₁ ch₂ idx * qVecV P y ch₁ ch₂ idx := by
    have hcomm :
        ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
            ∑ ch₁ : BitString c, ∑ ch₂ : BitString c, star (zTerm ch₂ a p) * zTerm ch₁ a p =
          ∑ ch₁ : BitString c, ∑ ch₂ : BitString c,
            ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB, star (zTerm ch₂ a p) * zTerm ch₁ a p := by
      have hc_p : ∀ a : Fin P.dA,
          ∑ p : Bool × Fin P.dB, ∑ ch₁ : BitString c, ∑ ch₂ : BitString c,
              star (zTerm ch₂ a p) * zTerm ch₁ a p =
            ∑ ch₁ : BitString c, ∑ ch₂ : BitString c, ∑ p : Bool × Fin P.dB,
              star (zTerm ch₂ a p) * zTerm ch₁ a p := fun a ↦ by
        trans ∑ ch₁ : BitString c, ∑ p : Bool × Fin P.dB, ∑ ch₂ : BitString c,
            star (zTerm ch₂ a p) * zTerm ch₁ a p
        · exact Finset.sum_comm (s := univ) (t := univ)
        · exact Finset.sum_congr rfl fun ch₁ _ ↦ Finset.sum_comm (s := univ) (t := univ)
      simp_rw [hc_p]
      trans ∑ ch₁ : BitString c, ∑ a : Fin P.dA, ∑ ch₂ : BitString c, ∑ p : Bool × Fin P.dB,
          star (zTerm ch₂ a p) * zTerm ch₁ a p
      · exact Finset.sum_comm (s := univ) (t := univ)
      · exact Finset.sum_congr rfl fun ch₁ _ ↦ Finset.sum_comm (s := univ) (t := univ)
    rw [hcomm]
    refine Finset.sum_congr rfl fun ch₁ _ ↦ Finset.sum_congr rfl fun ch₂ _ ↦ ?_
    have hexp (a : Fin P.dA) (p : Bool × Fin P.dB) :
        star (zTerm ch₂ a p) * zTerm ch₁ a p =
          ∑ a₀' : Fin P.dA, ∑ b₀' : Fin P.dB, ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
            (star (stepAMat P x c ch₂ a a₀') * stepAMat P x c ch₁ a a₀ * P.init.ofLp (a₀, b₀)) *
              (star (finalBOp P y ch₂ p b₀') * finalBOp P y ch₁ p b₀ *
                star (P.init.ofLp (a₀', b₀'))) := by
      dsimp only [zTerm]
      simp only [star_sum, star_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₀' _ ↦ Finset.sum_congr rfl fun b₀' _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ by ring
    simp_rw [hexp]
    let T := fun (a : Fin P.dA) (p : Bool × Fin P.dB)
        (a₀' : Fin P.dA) (b₀' : Fin P.dB) (a₀ : Fin P.dA) (b₀ : Fin P.dB) ↦
      (star (stepAMat P x c ch₂ a a₀') * stepAMat P x c ch₁ a a₀ * P.init.ofLp (a₀, b₀)) *
        (star (finalBOp P y ch₂ p b₀') * finalBOp P y ch₁ p b₀ * star (P.init.ofLp (a₀', b₀')))
    have hfactor :
        ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
            ∑ a₀' : Fin P.dA, ∑ b₀' : Fin P.dB, ∑ a₀ : Fin P.dA, ∑ b₀ : Fin P.dB,
              T a p a₀' b₀' a₀ b₀ =
          ∑ a₀' : Fin P.dA, ∑ b₀ : Fin P.dB,
            (∑ a₀ : Fin P.dA,
              (∑ a : Fin P.dA, star (stepAMat P x c ch₂ a a₀') * stepAMat P x c ch₁ a a₀) *
                P.init.ofLp (a₀, b₀)) *
            (∑ b₀' : Fin P.dB,
              (∑ p : Bool × Fin P.dB, star (finalBOp P y ch₂ p b₀') * finalBOp P y ch₁ p b₀) *
                star (P.init.ofLp (a₀', b₀'))) := by
      have s1 : ∑ a, ∑ p, ∑ a₀', ∑ b₀', ∑ a₀, ∑ b₀, T a p a₀' b₀' a₀ b₀ =
          ∑ a₀', ∑ b₀, ∑ a₀, ∑ b₀', ∑ a, ∑ p, T a p a₀' b₀' a₀ b₀ := by
        have hstep1 : ∀ a p a₀',
            ∑ b₀', ∑ a₀, ∑ b₀, T a p a₀' b₀' a₀ b₀ =
              ∑ b₀, ∑ a₀, ∑ b₀', T a p a₀' b₀' a₀ b₀ := fun a p a₀' ↦ by
          trans ∑ b₀', ∑ b₀, ∑ a₀, T a p a₀' b₀' a₀ b₀
          · exact Finset.sum_congr rfl fun b₀' _ ↦ Finset.sum_comm (s := univ) (t := univ)
          · trans ∑ b₀, ∑ b₀', ∑ a₀, T a p a₀' b₀' a₀ b₀
            · exact Finset.sum_comm (s := univ) (t := univ)
            · exact Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_comm (s := univ) (t := univ)
        have hstep2 : ∑ a, ∑ p, ∑ a₀', ∑ b₀', ∑ a₀, ∑ b₀, T a p a₀' b₀' a₀ b₀ =
            ∑ a₀', ∑ a, ∑ p, ∑ b₀, ∑ a₀, ∑ b₀', T a p a₀' b₀' a₀ b₀ := by
          simp_rw [hstep1]
          trans ∑ a, ∑ a₀', ∑ p, ∑ b₀, ∑ a₀, ∑ b₀', T a p a₀' b₀' a₀ b₀
          · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm (s := univ) (t := univ)
          · exact Finset.sum_comm (s := univ) (t := univ)
        rw [hstep2]
        refine Finset.sum_congr rfl fun a₀' _ ↦ ?_
        have hstep3 : ∀ a,
            ∑ p, ∑ b₀, ∑ a₀, ∑ b₀', T a p a₀' b₀' a₀ b₀ =
              ∑ b₀, ∑ a₀, ∑ b₀', ∑ p, T a p a₀' b₀' a₀ b₀ := fun a ↦ by
          trans ∑ b₀, ∑ p, ∑ a₀, ∑ b₀', T a p a₀' b₀' a₀ b₀
          · exact Finset.sum_comm (s := univ) (t := univ)
          · refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
            trans ∑ a₀, ∑ p, ∑ b₀', T a p a₀' b₀' a₀ b₀
            · exact Finset.sum_comm (s := univ) (t := univ)
            · exact Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_comm (s := univ) (t := univ)
        simp_rw [hstep3]
        trans ∑ b₀, ∑ a, ∑ a₀, ∑ b₀', ∑ p, T a p a₀' b₀' a₀ b₀
        · exact Finset.sum_comm (s := univ) (t := univ)
        · refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
          trans ∑ a₀, ∑ a, ∑ b₀', ∑ p, T a p a₀' b₀' a₀ b₀
          · exact Finset.sum_comm (s := univ) (t := univ)
          · refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
            trans ∑ b₀', ∑ a, ∑ p, T a p a₀' b₀' a₀ b₀
            · exact Finset.sum_comm (s := univ) (t := univ)
            · exact Finset.sum_congr rfl fun b₀' _ ↦ rfl
      rw [s1]
      refine Finset.sum_congr rfl fun a₀' _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ ?_
      have hfactor_inner :
          ∑ a₀ : Fin P.dA, ∑ b₀' : Fin P.dB, ∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
              T a p a₀' b₀' a₀ b₀ =
            (∑ a₀ : Fin P.dA,
              (∑ a : Fin P.dA, star (stepAMat P x c ch₂ a a₀') * stepAMat P x c ch₁ a a₀) *
                P.init.ofLp (a₀, b₀)) *
            (∑ b₀' : Fin P.dB,
              (∑ p : Bool × Fin P.dB, star (finalBOp P y ch₂ p b₀') * finalBOp P y ch₁ p b₀) *
                star (P.init.ofLp (a₀', b₀'))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₀' _ ↦ ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
      exact hfactor_inner
    rw [hfactor, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀' _ ↦ Finset.sum_congr rfl fun b₀ _ ↦ ?_
    rfl
  have h1c : P.acceptProb x y =
      (∑ a : Fin P.dA, ∑ p : Bool × Fin P.dB,
        ∑ ch₁ : BitString c, ∑ ch₂ : BitString c, star (zTerm ch₂ a p) * zTerm ch₁ a p).re := by
    rw [h1]; simp only [Complex.re_sum]
  rw [h1c, h2]
  simp_rw [Complex.re_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ch₁ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ch₂ _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, Complex.mul_re]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ by ring

end Papers.lipics_stacs_2024_39
