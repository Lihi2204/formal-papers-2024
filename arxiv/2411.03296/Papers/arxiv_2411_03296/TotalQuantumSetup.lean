module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.ZhandryHash

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Bipartite NullCodeword (`T-BiNC`) Definition and Algorithm 3 Construction

This module defines the Total Bipartite NullCodeword relation `TotalBiNCRel` (`defn:tbinc`,
`main.tex:909-918`), builds the tensor-product and controlled linear isometries needed on finite
Hilbert spaces, constructs Algorithm 3 (`alg:smp_protocol for TbNC`, `main.tex:943-1005`) as an
explicit pure-state `QSMPProtocol` without shared randomness or entanglement, proves its
`poly(n)` qubit cost bound, and reduces its worst-case failure probability to the sum of
per-instance average single-block failure probabilities over the hash key space for
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.tbincInstances`, `Papers.arxiv_2411_03296.tbincCopies`: repetition
  count `t = n * r` and per-coordinate query copy count `M = 1000 * P.t`.
* `Papers.arxiv_2411_03296.TotalBiNCRel`: the total bipartite search problem `T-BiNC`
  (`defn:tbinc`, using XOR-before-AND so `and6 (H_j(x_j) ⊕ h_k(x_j)) = 0`).
* `Papers.arxiv_2411_03296.idTensorRight`, `Papers.arxiv_2411_03296.leftTensorId`,
  `Papers.arxiv_2411_03296.controlledIsometry`, `Papers.arxiv_2411_03296.tensorPiIsometry`:
  tensor-product and controlled unitary linear isometries on finite `EuclideanSpace ℂ`.
* `Papers.arxiv_2411_03296.tbincQSMPProtocol`: explicit pure-state quantum SMP protocol
  implementing Algorithm 3 with `poly(n)` qubits and zero shared randomness or entanglement.

## Main results

* `Papers.arxiv_2411_03296.and6_xor_and6_not_one_sixtyfourth`: formalization-note witness
  showing that literal AND-before-XOR (`main.tex:917`) breaks the `1 / 64`-biased distribution on
  `H = 1^6`, whereas XOR-before-AND preserves `Pr[0] = 63 / 64`.
* `Papers.arxiv_2411_03296.tbincQSMPProtocol_cost_le`: Algorithm 3 uses at most `49000 * P.n ^ 9`
  qubits.
* `Papers.arxiv_2411_03296.tbinc_fail_le_sum_expect_block`: union-bound reduction from full
  Algorithm 3 failure probability to the sum over instances of key-averaged single-block failure.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace

/-! ### 1. Definition of `T-BiNC` (`defn:tbinc`) and XOR-before-AND witness -/

section TotalBiNCDefinition

/-- Number of parallel `BiNC` instances `t = n * r` (`main.tex:911`). -/
@[expose] def tbincInstances (P : CodeParams) : ℕ :=
  P.n * keyBits P

theorem tbincInstances_eq (P : CodeParams) : tbincInstances P = P.n * keyBits P := rfl

/-- Number of disentangled oracle query copies `M = 1000 * P.t` per coordinate in Algorithm 3. -/
@[expose] def tbincCopies (P : CodeParams) : ℕ :=
  1000 * P.t

theorem tbincCopies_eq (P : CodeParams) : tbincCopies P = 1000 * P.t := rfl

/-- Alice's single-instance 6-bit oracle input (`n / 2` coordinates). -/
abbrev Alice6Oracle (P : CodeParams) : Type :=
  Fin (P.n / 2) → P.Alphabet → (Fin 6 → Bool)

/-- Bob's single-instance 6-bit oracle input (`n - n / 2` coordinates). -/
abbrev Bob6Oracle (P : CodeParams) : Type :=
  Fin (P.n - P.n / 2) → P.Alphabet → (Fin 6 → Bool)

/-- Combine Alice's first `n / 2` 6-bit oracles and Bob's remaining `n - n / 2` 6-bit oracles. -/
@[expose] def combine6Oracles {n : ℕ} {Alpha : Type*}
    (hA : Fin (n / 2) → Alpha → (Fin 6 → Bool))
    (hB : Fin (n - n / 2) → Alpha → (Fin 6 → Bool)) : Fin n → Alpha → (Fin 6 → Bool) :=
  fun i =>
    if hi : (i : ℕ) < n / 2 then hA ⟨i, hi⟩
    else hB ⟨(i : ℕ) - n / 2, by omega⟩

theorem combine6Oracles_apply {n : ℕ} {Alpha : Type*}
    (hA : Fin (n / 2) → Alpha → (Fin 6 → Bool))
    (hB : Fin (n - n / 2) → Alpha → (Fin 6 → Bool)) (i : Fin n) :
    combine6Oracles hA hB i =
      if hi : (i : ℕ) < n / 2 then hA ⟨i, hi⟩ else hB ⟨(i : ℕ) - n / 2, by omega⟩ := rfl

/-- Split an `n`-tuple of 6-bit oracles into Alice's and Bob's halves. -/
@[expose] def split6Oracles {n : ℕ} {Alpha : Type*} (H : Fin n → Alpha → (Fin 6 → Bool)) :
    (Fin (n / 2) → Alpha → (Fin 6 → Bool)) × (Fin (n - n / 2) → Alpha → (Fin 6 → Bool)) :=
  (fun i => H ⟨i, by omega⟩, fun j => H ⟨n / 2 + j, by omega⟩)

theorem combine6Oracles_split6Oracles {n : ℕ} {Alpha : Type*}
    (H : Fin n → Alpha → (Fin 6 → Bool)) :
    combine6Oracles (split6Oracles H).1 (split6Oracles H).2 = H := by
  funext i a
  unfold combine6Oracles split6Oracles
  split_ifs with hi
  · rfl
  · have heq : (⟨n / 2 + ((i : ℕ) - n / 2), by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    simp [heq]

theorem split6Oracles_combine6Oracles {n : ℕ} {Alpha : Type*}
    (hA : Fin (n / 2) → Alpha → (Fin 6 → Bool))
    (hB : Fin (n - n / 2) → Alpha → (Fin 6 → Bool)) :
    split6Oracles (combine6Oracles hA hB) = (hA, hB) := by
  apply Prod.ext <;> funext i a
  · simp [split6Oracles, combine6Oracles]
  · simp [split6Oracles, combine6Oracles]

/-- **Total Bipartite NullCodeword (`defn:tbinc`, `main.tex:909-918`)**: Alice and Bob hold `t = nr`
instances of 6-bit bipartite oracles and must output a common hash key `k : HashKey P` together with
`t` codewords `x : Fin t → Fin P.n → P.Alphabet` such that for every instance `i` and coordinate
`j`, `and6 (xorBits (H_i_j (x_i_j)) (hashEval P k j (x_i_j))) = false`. -/
@[expose] def TotalBiNCRel (P : CodeParams)
    (hA : Fin (tbincInstances P) → Alice6Oracle P)
    (hB : Fin (tbincInstances P) → Bob6Oracle P)
    (sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) : Prop :=
  ∀ i : Fin (tbincInstances P),
    NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet))
      (and6Oracle (xorOracle (combine6Oracles (hA i) (hB i)) (hashEval P sol.1))) (sol.2 i)

theorem totalBiNCRel_iff (P : CodeParams)
    (hA : Fin (tbincInstances P) → Alice6Oracle P)
    (hB : Fin (tbincInstances P) → Bob6Oracle P)
    (sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) :
    TotalBiNCRel P hA hB sol ↔
      ∀ i : Fin (tbincInstances P),
        NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet))
          (and6Oracle (xorOracle (combine6Oracles (hA i) (hB i)) (hashEval P sol.1))) (sol.2 i) :=
  Iff.rfl

/-- **Formalization Note witness (`main.tex:917, 951, 991-993, 1038`)**: literal AND-before-XOR
(`and6 H ⊕ and6 h_k`) on `H = 1^6` outputs `false` with probability `1 / 64` (instead of `63 / 64`),
breaking the `1 / 64`-biased oracle distribution; XOR-before-AND (`and6 (H ⊕ h_k)`) preserves
`Pr[false] = 63 / 64`. -/
theorem and6_xor_and6_not_one_sixtyfourth :
    ((PMF.uniformOfFintype (Fin 6 → Bool)).map
        (fun b => xor (and6 (fun _ => true)) (and6 b))) false = (1 : ℝ≥0∞) / 64 ∧
      ((PMF.uniformOfFintype (Fin 6 → Bool)).map
        (fun b => and6 (xorBits (fun _ => true) b))) false = (63 : ℝ≥0∞) / 64 := by
  have hand1 : and6 (fun _ : Fin 6 => true) = true := by decide
  have h1 : ((PMF.uniformOfFintype (Fin 6 → Bool)).map
      (fun b => xor (and6 (fun _ => true)) (and6 b))) false =
      ((PMF.uniformOfFintype (Fin 6 → Bool)).map and6) true := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hand1]
    cases and6 b <;> simp
  have h2 : ((PMF.uniformOfFintype (Fin 6 → Bool)).map
      (fun b => and6 (xorBits (fun _ => true) b))) false =
      ((PMF.uniformOfFintype (Fin 6 → Bool)).map and6) false := by
    let e : (Fin 6 → Bool) ≃ (Fin 6 → Bool) :=
      { toFun := xorBits (fun _ => true)
        invFun := xorBits (fun _ => true)
        left_inv := xorBits_involutive _
        right_inv := xorBits_involutive _ }
    have hcomp : (fun b => and6 (xorBits (fun _ => true) b)) = and6 ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rw [h1, h2, map_and6_uniform]
  constructor
  · simp only [pBiasedBit_apply, ↓reduceIte]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  · simp only [pBiasedBit_apply, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 64),
      show (1 : ℝ) - 1 / 64 = 63 / 64 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]

end TotalBiNCDefinition

/-! ### 2. Generic tensor-product and controlled linear isometries on finite spaces -/

section TensorIsometries

/-- Tensor product `I_α ⊗ U` acting on the second factor of `α × β`. -/
def idTensorRight (α : Type*) {β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) :=
  let toF (W : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :
      EuclideanSpace ℂ (α × β) →ₗ[ℂ] EuclideanSpace ℂ (α × β) :=
    { toFun := fun ψ => WithLp.toLp 2 fun ab =>
        (W (WithLp.toLp 2 fun b => ψ.ofLp (ab.1, b))).ofLp ab.2
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨a, b⟩
        have hs : (WithLp.toLp 2 fun b' => ψ₁.ofLp (a, b') + ψ₂.ofLp (a, b')) =
            (WithLp.toLp 2 fun b' => ψ₁.ofLp (a, b')) +
            (WithLp.toLp 2 fun b' => ψ₂.ofLp (a, b')) := by ext b'; rfl
        change (W (WithLp.toLp 2 fun b' => ψ₁.ofLp (a, b') + ψ₂.ofLp (a, b'))).ofLp b = _
        rw [hs, map_add]; rfl
      map_smul' := fun c ψ => by
        ext ⟨a, b⟩
        have hs : (WithLp.toLp 2 fun b' => c • ψ.ofLp (a, b')) =
            c • (WithLp.toLp 2 fun b' => ψ.ofLp (a, b')) := by ext b'; rfl
        change (W (WithLp.toLp 2 fun b' => c • ψ.ofLp (a, b'))).ofLp b = _
        rw [hs, map_smul]; rfl }
  have hnorm : ∀ (W : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (ψ : EuclideanSpace ℂ (α × β)),
      ‖toF W ψ‖ = ‖ψ‖ := fun W ψ => by
    have hsq : ‖toF W ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : ∑ b : β, ‖(toF W ψ).ofLp (a, b)‖ ^ 2 =
          ‖W (WithLp.toLp 2 fun b => ψ.ofLp (a, b))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (toF W ψ), norm_nonneg ψ]
  LinearIsometryEquiv.ofBounds
    { toLinearMap := toF U
      invFun := toF U.symm
      left_inv := fun ψ => by
        ext ⟨a, b⟩
        have hs : (WithLp.toLp 2 fun b' => (toF U ψ).ofLp (a, b')) =
            U (WithLp.toLp 2 fun b' => ψ.ofLp (a, b')) := by ext b'; rfl
        change (U.symm (WithLp.toLp 2 fun b' => (toF U ψ).ofLp (a, b'))).ofLp b = ψ.ofLp (a, b)
        rw [hs, U.symm_apply_apply]
      right_inv := fun ψ => by
        ext ⟨a, b⟩
        have hs : (WithLp.toLp 2 fun b' => (toF U.symm ψ).ofLp (a, b')) =
            U.symm (WithLp.toLp 2 fun b' => ψ.ofLp (a, b')) := by ext b'; rfl
        change (U (WithLp.toLp 2 fun b' => (toF U.symm ψ).ofLp (a, b'))).ofLp b = ψ.ofLp (a, b)
        rw [hs, U.apply_symm_apply] }
    (fun ψ => (hnorm U ψ).le)
    (fun ψ => (hnorm U.symm ψ).le)

theorem idTensorRight_apply {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (ψ : EuclideanSpace ℂ (α × β))
    (a : α) (b : β) :
    (idTensorRight α U ψ).ofLp (a, b) = (U (WithLp.toLp 2 fun b' => ψ.ofLp (a, b'))).ofLp b := by
  rfl

theorem idTensorRight_prodState {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (φ : EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ β) :
    idTensorRight α U (prodState φ ψ) = prodState φ (U ψ) := by
  ext ⟨a, b⟩
  rw [idTensorRight_apply, prodState_apply]
  have hs : (WithLp.toLp 2 fun b' => (prodState φ ψ).ofLp (a, b')) = φ.ofLp a • ψ := by
    ext b'; simp [prodState_apply]
  rw [hs, map_smul]; rfl

/-- Tensor product `U ⊗ I_β` acting on the first factor of `α × β`. -/
def leftTensorId {α : Type*} (β : Type*) [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) :=
  (reindexIsometry (Equiv.prodComm α β)).trans
    ((idTensorRight β U).trans (reindexIsometry (Equiv.prodComm α β)).symm)

theorem leftTensorId_prodState {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (φ : EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ β) :
    leftTensorId β U (prodState φ ψ) = prodState (U φ) ψ := by
  unfold leftTensorId
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_eq]
  have hswap : ∀ (φ' : EuclideanSpace ℂ α) (ψ' : EuclideanSpace ℂ β),
      reindexIsometry (Equiv.prodComm α β) (prodState φ' ψ') = prodState ψ' φ' := by
    intro φ' ψ'; ext ⟨b, a⟩
    simp [reindexIsometry_apply, prodState_apply, mul_comm]
  rw [hswap φ ψ, idTensorRight_prodState, hswap (U φ) ψ]

/-- Tensor product `U ⊗ V` on `α × β`. -/
def prodIsometry {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × β) :=
  (leftTensorId β U).trans (idTensorRight α V)

theorem prodIsometry_prodState {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (φ : EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ β) :
    prodIsometry U V (prodState φ ψ) = prodState (U φ) (V ψ) := by
  unfold prodIsometry
  rw [LinearIsometryEquiv.trans_apply, leftTensorId_prodState, idTensorRight_prodState]

/-- Controlled unitary `∑_k |k⟩⟨k| ⊗ U k` on `κ × β`. -/
def controlledIsometry {κ β : Type*} [Fintype κ] [Fintype β]
    (U : κ → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)) :
    EuclideanSpace ℂ (κ × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ × β) :=
  let toF (W : κ → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)) :
      EuclideanSpace ℂ (κ × β) →ₗ[ℂ] EuclideanSpace ℂ (κ × β) :=
    { toFun := fun ψ => WithLp.toLp 2 fun kb =>
        (W kb.1 (WithLp.toLp 2 fun b => ψ.ofLp (kb.1, b))).ofLp kb.2
      map_add' := fun ψ₁ ψ₂ => by
        ext ⟨k, b⟩
        have hs : (WithLp.toLp 2 fun b' => ψ₁.ofLp (k, b') + ψ₂.ofLp (k, b')) =
            (WithLp.toLp 2 fun b' => ψ₁.ofLp (k, b')) +
            (WithLp.toLp 2 fun b' => ψ₂.ofLp (k, b')) := by ext b'; rfl
        change (W k (WithLp.toLp 2 fun b' => ψ₁.ofLp (k, b') + ψ₂.ofLp (k, b'))).ofLp b = _
        rw [hs, map_add]; rfl
      map_smul' := fun c ψ => by
        ext ⟨k, b⟩
        have hs : (WithLp.toLp 2 fun b' => c • ψ.ofLp (k, b')) =
            c • (WithLp.toLp 2 fun b' => ψ.ofLp (k, b')) := by ext b'; rfl
        change (W k (WithLp.toLp 2 fun b' => c • ψ.ofLp (k, b'))).ofLp b = _
        rw [hs, map_smul]; rfl }
  have hnorm : ∀ (W : κ → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β))
      (ψ : EuclideanSpace ℂ (κ × β)), ‖toF W ψ‖ = ‖ψ‖ := fun W ψ => by
    have hsq : ‖toF W ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∑ b : β, ‖(toF W ψ).ofLp (k, b)‖ ^ 2 =
          ‖W k (WithLp.toLp 2 fun b => ψ.ofLp (k, b))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (toF W ψ), norm_nonneg ψ]
  LinearIsometryEquiv.ofBounds
    { toLinearMap := toF U
      invFun := toF (fun k => (U k).symm)
      left_inv := fun ψ => by
        ext ⟨k, b⟩
        have hs : (WithLp.toLp 2 fun b' => (toF U ψ).ofLp (k, b')) =
            U k (WithLp.toLp 2 fun b' => ψ.ofLp (k, b')) := by ext b'; rfl
        change ((U k).symm (WithLp.toLp 2 fun b' => (toF U ψ).ofLp (k, b'))).ofLp b = ψ.ofLp (k, b)
        rw [hs, (U k).symm_apply_apply]
      right_inv := fun ψ => by
        ext ⟨k, b⟩
        have hs : (WithLp.toLp 2 fun b' => (toF (fun k => (U k).symm) ψ).ofLp (k, b')) =
            (U k).symm (WithLp.toLp 2 fun b' => ψ.ofLp (k, b')) := by ext b'; rfl
        change (U k (WithLp.toLp 2 fun b' => (toF (fun k => (U k).symm) ψ).ofLp (k, b'))).ofLp b =
          ψ.ofLp (k, b)
        rw [hs, (U k).apply_symm_apply] }
    (fun ψ => (hnorm U ψ).le)
    (fun ψ => (hnorm (fun k => (U k).symm) ψ).le)

theorem controlledIsometry_apply {κ β : Type*} [Fintype κ] [Fintype β]
    (U : κ → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)) (ψ : EuclideanSpace ℂ (κ × β))
    (k : κ) (b : β) :
    (controlledIsometry U ψ).ofLp (k, b) = (U k (WithLp.toLp 2 fun b' => ψ.ofLp (k, b'))).ofLp b :=
  by rfl

/-- Product state `⊗_{i : ι} f i` on `ι → α`. -/
@[expose] def piProdState {ι α : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℂ α) : EuclideanSpace ℂ (ι → α) :=
  WithLp.toLp 2 fun x => ∏ i : ι, (f i).ofLp (x i)

theorem piProdState_ofLp {ι α : Type*} [Fintype ι]
    (f : ι → EuclideanSpace ℂ α) (x : ι → α) :
    (piProdState f).ofLp x = ∏ i : ι, (f i).ofLp (x i) := rfl

theorem norm_piProdState {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → EuclideanSpace ℂ α) (hf : ∀ i, ‖f i‖ = 1) :
    ‖piProdState f‖ = 1 := by
  have hsq : ‖piProdState f‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : ι → α, ‖(piProdState f).ofLp x‖ ^ 2 =
        ∏ i : ι, ‖(f i).ofLp (x i)‖ ^ 2 := fun x => by
      simp only [piProdState, WithLp.ofLp_toLp, norm_prod, Finset.prod_pow]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i a => ‖(f i).ofLp a‖ ^ 2)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← EuclideanSpace.norm_sq_eq, hf i, one_pow]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (piProdState f)]

private def finSuccPiEquiv (k : ℕ) (α : Type*) : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv := fun ⟨g, a⟩ => by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

/-- `k`-fold tensor product `U^{⊗ k}` on `Fin k → α`. -/
def tensorFinIsometry {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    (k : ℕ) → (EuclideanSpace ℂ (Fin k → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k → α))
  | 0 => LinearIsometryEquiv.refl ℂ _
  | k + 1 =>
      (reindexIsometry (finSuccPiEquiv k α).symm).trans
        ((prodIsometry (tensorFinIsometry U k) U).trans
          (reindexIsometry (finSuccPiEquiv k α)))

theorem tensorFinIsometry_piProdState {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    ∀ (k : ℕ) (f : Fin k → EuclideanSpace ℂ α),
      tensorFinIsometry U k (piProdState f) = piProdState (fun i => U (f i))
  | 0, f => by
      ext x
      simp [tensorFinIsometry, piProdState]
  | k + 1, f => by
      have hpre : reindexIsometry (finSuccPiEquiv k α).symm (piProdState f) =
          prodState (piProdState (fun i : Fin k => f i.castSucc)) (f (Fin.last k)) := by
        ext ⟨g, a⟩
        rw [reindexIsometry_apply, Equiv.symm_symm, prodState_apply]
        simp only [finSuccPiEquiv, Equiv.coe_fn_mk, piProdState, WithLp.ofLp_toLp,
          Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      unfold tensorFinIsometry
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hpre,
        prodIsometry_prodState, tensorFinIsometry_piProdState U k]
      ext x
      rw [reindexIsometry_apply, prodState_apply]
      simp only [finSuccPiEquiv, Equiv.coe_fn_symm_mk, piProdState, WithLp.ofLp_toLp,
        Fin.prod_univ_castSucc, Fin.init]

/-- Tensor power `U^{⊗ ι}` on `ι → α` for any finite index type `ι`. -/
def tensorPiIsometry {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (ι → α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → α) :=
  let e : (ι → α) ≃ (Fin (Fintype.card ι) → α) :=
    Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl α)
  (reindexIsometry e).trans ((tensorFinIsometry U (Fintype.card ι)).trans (reindexIsometry e).symm)

theorem tensorPiIsometry_piProdState {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (f : ι → EuclideanSpace ℂ α) :
    tensorPiIsometry U (piProdState f) = piProdState (fun i => U (f i)) := by
  let e : (ι → α) ≃ (Fin (Fintype.card ι) → α) :=
    Equiv.arrowCongr (Fintype.equivFin ι) (Equiv.refl α)
  have hpre : reindexIsometry e (piProdState f) =
      piProdState (fun k => f ((Fintype.equivFin ι).symm k)) := by
    ext g
    rw [reindexIsometry_apply]
    simp only [piProdState, WithLp.ofLp_toLp, e, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.refl_symm, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply]
    exact Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i => by simp
  unfold tensorPiIsometry
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hpre,
    tensorFinIsometry_piProdState]
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext g
  rw [reindexIsometry_apply]
  simp only [piProdState, WithLp.ofLp_toLp, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply]
  exact (Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i => by simp).symm

/-- Uniform superposition `|κ|^{-1/2} ∑_{k : κ} |k⟩`. -/
@[expose] def uniformSuperposition (κ : Type*) [Fintype κ] : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun _ => ((Real.sqrt (Fintype.card κ))⁻¹ : ℂ)

theorem norm_uniformSuperposition (κ : Type*) [Fintype κ] [Nonempty κ] :
    ‖uniformSuperposition κ‖ = 1 := by
  have hsq : ‖uniformSuperposition κ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformSuperposition, WithLp.ofLp_toLp, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (uniformSuperposition κ)]

end TensorIsometries

/-! ### 3. Algorithm 3 (`alg:smp_protocol for TbNC`, `main.tex:943-1005`) -/

section Algorithm3

/-- Single-block query-copy register holding `M` copies of `(a, b) ∈ Σ × {0,1}^6` per coordinate
`j : Fin P.n`. -/
abbrev CopyReg (P : CodeParams) : Type :=
  Fin P.n × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)

/-- Single-block register combining the `n * M` query copies with Charlie's ancilla `(|ψ_C⟩, |0⟩)`.
-/
abbrev BlockReg (P : CodeParams) : Type :=
  CopyReg P × ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))

/-- First copy index `r : Fin (tbincCopies P)` at coordinate `j` whose 6-bit flag equals `0^6`. -/
@[expose] def firstZeroCopy (P : CodeParams) (c : CopyReg P) (j : Fin P.n) :
    Option (Fin (tbincCopies P)) :=
  (List.finRange (tbincCopies P)).find? fun r => decide ((c (j, r)).2 = fun _ => false)

/-- Predicate stating that every coordinate `j : Fin P.n` has at least one copy with flag `0^6`. -/
@[expose] def GoodFlags (P : CodeParams) (c : CopyReg P) : Prop :=
  ∀ j : Fin P.n, (firstZeroCopy P c j).isSome = true

theorem goodFlags_iff (P : CodeParams) (c : CopyReg P) :
    GoodFlags P c ↔ ∀ j : Fin P.n, (firstZeroCopy P c j).isSome = true := Iff.rfl

instance instDecidablePredGoodFlags (P : CodeParams) : DecidablePred (GoodFlags P) :=
  fun c => inferInstanceAs (Decidable (∀ j : Fin P.n, (firstZeroCopy P c j).isSome = true))

theorem firstZeroCopy_isSome_iff (P : CodeParams) (c : CopyReg P) (j : Fin P.n) :
    (firstZeroCopy P c j).isSome = true ↔
      ∃ r : Fin (tbincCopies P), (c (j, r)).2 = fun _ => false := by
  unfold firstZeroCopy
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, of_decide_eq_true
      (List.find?_some (p := fun r => decide ((c (j, r)).2 = fun _ => false)) hr)⟩
  · rintro ⟨r, hr⟩
    have hmem : r ∈ List.finRange (tbincCopies P) := List.mem_finRange r
    have hne : ((List.finRange (tbincCopies P)).find?
        fun r' => decide ((c (j, r')).2 = fun _ => false)).isSome :=
      List.find?_isSome.mpr ⟨r, hmem, decide_eq_true hr⟩
    exact Option.isSome_iff_exists.mp hne

theorem firstZeroCopy_flag_eq_zero (P : CodeParams) (c : CopyReg P) (j : Fin P.n)
    {r : Fin (tbincCopies P)} (hr : firstZeroCopy P c j = some r) :
    (c (j, r)).2 = fun _ => false :=
  of_decide_eq_true (List.find?_some (p := fun r => decide ((c (j, r)).2 = fun _ => false)) hr)

/-- Classical XOR permutation `|a, b⟩ ↦ |a, b ⊕ h_k(j, a)⟩` on `CopyReg P`. -/
def tbincXorPerm (P : CodeParams) (k : HashKey P) : CopyReg P ≃ CopyReg P where
  toFun c jr := ((c jr).1, xorBits (c jr).2 (hashEval P k jr.1 (c jr).1))
  invFun c jr := ((c jr).1, xorBits (c jr).2 (hashEval P k jr.1 (c jr).1))
  left_inv _ := funext fun _ => Prod.ext rfl (xorBits_right_involutive _ _)
  right_inv _ := funext fun _ => Prod.ext rfl (xorBits_right_involutive _ _)

/-- Classical involutive swap `U_select`: for each `j`, if `firstZeroCopy P c j = some r*`,
swaps `(c (j, r*)).1` with the `j`-th coordinate `w j` of Charlie's workspace. Because flags
`(c (j, r)).2` are untouched, `firstZeroCopy` is strictly preserved and the map is an involution. -/
@[expose] def tbincSelectFun (P : CodeParams) (z : BlockReg P) : BlockReg P :=
  let c := z.1
  let x := z.2.1
  let w := z.2.2
  let c' : CopyReg P := fun jr =>
    if firstZeroCopy P c jr.1 = some jr.2 then (w jr.1, (c jr).2) else c jr
  let w' : Fin P.n → P.Alphabet := fun j =>
    match firstZeroCopy P c j with
    | some r => (c (j, r)).1
    | none => w j
  (c', (x, w'))

theorem tbincSelectFun_fst_apply (P : CodeParams) (z : BlockReg P)
    (jr : Fin P.n × Fin (tbincCopies P)) :
    (tbincSelectFun P z).1 jr =
      if firstZeroCopy P z.1 jr.1 = some jr.2 then (z.2.2 jr.1, (z.1 jr).2) else z.1 jr := rfl

theorem tbincSelectFun_snd_fst (P : CodeParams) (z : BlockReg P) :
    (tbincSelectFun P z).2.1 = z.2.1 := rfl

theorem tbincSelectFun_snd_snd_apply (P : CodeParams) (z : BlockReg P) (j : Fin P.n) :
    (tbincSelectFun P z).2.2 j =
      match firstZeroCopy P z.1 j with
      | some r => (z.1 (j, r)).1
      | none => z.2.2 j := rfl

theorem firstZeroCopy_tbincSelectFun (P : CodeParams) (z : BlockReg P) (j : Fin P.n) :
    firstZeroCopy P (tbincSelectFun P z).1 j = firstZeroCopy P z.1 j := by
  unfold firstZeroCopy tbincSelectFun
  congr 1; funext r
  dsimp only
  split_ifs <;> rfl

theorem tbincSelectFun_involutive (P : CodeParams) (z : BlockReg P) :
    tbincSelectFun P (tbincSelectFun P z) = z := by
  rcases z with ⟨c, x, w⟩
  have hfz' : ∀ j, firstZeroCopy P (fun jr : Fin P.n × Fin (tbincCopies P) =>
      if firstZeroCopy P c jr.1 = some jr.2 then (w jr.1, (c jr).2) else c jr) j =
      firstZeroCopy P c j :=
    firstZeroCopy_tbincSelectFun P (c, x, w)
  apply Prod.ext
  · funext ⟨j, r⟩
    simp only [tbincSelectFun, hfz']
    split_ifs with h
    · simp [h]
    · rfl
  · apply Prod.ext
    · rfl
    · funext j
      simp only [tbincSelectFun, hfz']
      cases h : firstZeroCopy P c j with
      | none => rfl
      | some r => simp

/-- Involutive equivalence underlying `U_select` on `BlockReg P`. -/
@[expose] def tbincSelectEquiv (P : CodeParams) : BlockReg P ≃ BlockReg P where
  toFun := tbincSelectFun P
  invFun := tbincSelectFun P
  left_inv := tbincSelectFun_involutive P
  right_inv := tbincSelectFun_involutive P

@[simp]
theorem tbincSelectEquiv_apply (P : CodeParams) (z : BlockReg P) :
    tbincSelectEquiv P z = tbincSelectFun P z := rfl

@[simp]
theorem tbincSelectEquiv_symm_apply (P : CodeParams) (z : BlockReg P) :
    (tbincSelectEquiv P).symm z = tbincSelectFun P z := rfl

/-- Algorithm 2's core unitary `(I ⊗ QFT^{-1}) ∘ U_decode ∘ U_add ∘ (QFT ⊗ QFT)` for `p = 1/64`. -/
@[expose] def tbincCoreUnitary (P : CodeParams) :
    EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
  let F_dec : (Fin P.n → P.Alphabet) → (Fin P.n → P.Alphabet) :=
    fun z => (dualDecode P (1 / 64) z).getD 0
  (qftTensorQft 2 P.Field P.n P.m).trans
    ((unitaryAdd P.Field P.n P.m).trans
      ((unitaryDecode F_dec).trans (idTensorQftInv 2 P.Field P.n P.m)))

/-- Fixed oracle-independent processing unitary `U_alg2 ∘ U_select ∘ (U_vU0 ⊗ I)` on `BlockReg P`.
-/
@[expose] def tbincFixedBlockUnitary (P : CodeParams) :
    EuclideanSpace ℂ (BlockReg P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BlockReg P) :=
  (leftTensorId ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
      (tensorPiIsometry (idTensorVU0 P.Alphabet))).trans
    ((reindexIsometry (tbincSelectEquiv P)).trans
      (idTensorRight (CopyReg P) (tbincCoreUnitary P)))

/-- Full per-block unitary `U_fixed ∘ (U_xor(k) ⊗ I)` for key `k`. -/
def tbincBlockUnitary (P : CodeParams) (k : HashKey P) :
    EuclideanSpace ℂ (BlockReg P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BlockReg P) :=
  (leftTensorId ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
      (reindexIsometry (tbincXorPerm P k))).trans
    (tbincFixedBlockUnitary P)

/-- Single-block initial quantum state `ψ_block(G) = (⊗_{j, r} |φ(G_j)⟩) ⊗ |ψ_C⟩ ⊗ |0⟩`. -/
@[expose] def tbincBlockInputState (P : CodeParams) (G : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    EuclideanSpace ℂ (BlockReg P) :=
  prodState
    (piProdState fun jr : Fin P.n × Fin (tbincCopies P) => querySingleVec (G jr.1))
    (prodState (WithLp.toLp 2 (codeAmp P.code)) (ket (0 : Fin P.n → P.Alphabet)))

theorem tbincBlockInputState_eq (P : CodeParams) (G : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    tbincBlockInputState P G =
      prodState
        (piProdState fun jr : Fin P.n × Fin (tbincCopies P) => querySingleVec (G jr.1))
        (prodState (WithLp.toLp 2 (codeAmp P.code)) (ket (0 : Fin P.n → P.Alphabet))) := rfl

theorem tbincXor_on_blockInputState (P : CodeParams) (k : HashKey P)
    (H : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    leftTensorId ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
      (reindexIsometry (tbincXorPerm P k)) (tbincBlockInputState P H) =
      tbincBlockInputState P (xorOracle H (hashEval P k)) := by
  unfold tbincBlockInputState
  rw [leftTensorId_prodState]
  congr 1
  ext c
  rw [reindexIsometry_apply]
  simp only [piProdState, WithLp.ofLp_toLp]
  refine Finset.prod_congr rfl fun jr _ => ?_
  rw [querySingleVec_ofLp, querySingleVec_ofLp]
  dsimp only [tbincXorPerm, Equiv.coe_fn_symm_mk]
  by_cases h1 : H jr.1 (c jr).1 = xorBits (c jr).2 (hashEval P k jr.1 (c jr).1)
  · have h2 : xorOracle H (hashEval P k) jr.1 (c jr).1 = (c jr).2 := by
      rw [xorOracle_apply, h1, xorBits_right_involutive]
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬(xorOracle H (hashEval P k) jr.1 (c jr).1 = (c jr).2) := by
      intro h; apply h1; rw [xorOracle_apply] at h; rw [← h, xorBits_right_involutive]
    simp only [h1, h2, ↓reduceIte]

/-- Single-block failure event `{(c, (x, z)) | ¬NullCodewordRel P.code (and6Oracle G) z}`. -/
@[expose] def tbincBlockFailSet (P : CodeParams) (G : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    Finset (BlockReg P) :=
  @Finset.filter _ (fun q =>
    ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) (and6Oracle G) q.2.2)
    (Classical.decPred _) Finset.univ

theorem mem_tbincBlockFailSet_iff (P : CodeParams) (G : Fin P.n → P.Alphabet → (Fin 6 → Bool))
    (q : BlockReg P) :
    q ∈ tbincBlockFailSet P G ↔
      ¬NullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)) (and6Oracle G) q.2.2 := by
  classical
  simp [tbincBlockFailSet]

/-- Single-block failure probability `Pr[output fails for G]` under `tbincFixedBlockUnitary`. -/
@[expose] def tbincBlockFailProb (P : CodeParams) (G : Fin P.n → P.Alphabet → (Fin 6 → Bool)) : ℝ :=
  Cslib.Quantum.measureProb (tbincFixedBlockUnitary P (tbincBlockInputState P G))
    (tbincBlockFailSet P G)

theorem tbincBlockFailProb_eq (P : CodeParams) (G : Fin P.n → P.Alphabet → (Fin 6 → Bool)) :
    tbincBlockFailProb P G =
      Cslib.Quantum.measureProb (tbincFixedBlockUnitary P (tbincBlockInputState P G))
        (tbincBlockFailSet P G) := rfl

/-- Reindexing equivalence splitting `CopyReg P` into Alice's `n / 2` and Bob's `n - n / 2` halves.
-/
private def tbincCopySplitEquiv (P : CodeParams) :
    ((Fin (P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)) ×
      (Fin (P.n - P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool))) ≃
      CopyReg P where
  toFun ab jr :=
    if hi : (jr.1 : ℕ) < P.n / 2 then ab.1 (⟨jr.1, hi⟩, jr.2)
    else ab.2 (⟨(jr.1 : ℕ) - P.n / 2, by omega⟩, jr.2)
  invFun c := (fun jr => c (⟨jr.1, by omega⟩, jr.2), fun jr => c (⟨P.n / 2 + jr.1, by omega⟩, jr.2))
  left_inv := fun ⟨a, b⟩ => by
    apply Prod.ext <;> funext ⟨i, r⟩
    · simp [i.isLt]
    · simp [show ¬(P.n / 2 + (i : ℕ) < P.n / 2) by omega]
  right_inv c := funext fun ⟨i, r⟩ => by
    dsimp only
    split_ifs with hi
    · rfl
    · congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

/-- Total register equivalence between Alice/Bob/Charlie's raw `Fin` bases and
`HashKey P × (Fin (tbincInstances P) → BlockReg P)`. -/
private def tbincFullEquiv (P : CodeParams) :
    let AliceReg := Fin (tbincInstances P) →
      Fin (P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
    let BobReg := Fin (tbincInstances P) →
      Fin (P.n - P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
    let AncReg := HashKey P ×
      (Fin (tbincInstances P) → (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
    ((Fin (Fintype.card AliceReg) × Fin (Fintype.card BobReg)) × Fin (Fintype.card AncReg)) ≃
      (HashKey P × (Fin (tbincInstances P) → BlockReg P)) :=
  let AliceReg := Fin (tbincInstances P) →
    Fin (P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
  let BobReg := Fin (tbincInstances P) →
    Fin (P.n - P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
  let AncReg := HashKey P ×
    (Fin (tbincInstances P) → (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
  let eA := Fintype.equivFin AliceReg
  let eB := Fintype.equivFin BobReg
  let eC := Fintype.equivFin AncReg
  let eRaw :
      ((Fin (Fintype.card AliceReg) × Fin (Fintype.card BobReg)) × Fin (Fintype.card AncReg)) ≃
        ((AliceReg × BobReg) × AncReg) :=
    (eA.symm.prodCongr eB.symm).prodCongr eC.symm
  let eZip :
      ((AliceReg × BobReg) × AncReg) ≃ (HashKey P × (Fin (tbincInstances P) → BlockReg P)) :=
    { toFun := fun q => (q.2.1, fun i => (tbincCopySplitEquiv P (q.1.1 i, q.1.2 i), q.2.2 i))
      invFun := fun q =>
        ((fun i => ((tbincCopySplitEquiv P).symm (q.2 i).1).1,
          fun i => ((tbincCopySplitEquiv P).symm (q.2 i).1).2),
          (q.1, fun i => (q.2 i).2))
      left_inv := fun ⟨⟨a, b⟩, ⟨k, w⟩⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> funext i <;> simp
        · exact Prod.ext rfl (funext fun i => rfl)
      right_inv := fun ⟨k, f⟩ => by
        apply Prod.ext
        · rfl
        · funext i; exact Prod.ext (by simp) rfl }
  eRaw.trans eZip

/-- Unit norm of the uniform codeword superposition `codeAmp P.code`. -/
theorem norm_codeAmp_vec (P : CodeParams) :
    ‖WithLp.toLp 2 (codeAmp P.code)‖ = 1 := by
  classical
  have hsq : ‖WithLp.toLp 2 (codeAmp P.code)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let : Fintype P.code := Fintype.ofFinite _
    have hsum : ∑ x : Fin P.n → P.Alphabet, ‖codeAmp P.code x‖ ^ 2 =
        ∑ _x ∈ Finset.univ.filter (· ∈ P.code), ((Real.sqrt (Nat.card P.code))⁻¹) ^ 2 := by
      symm; rw [Finset.sum_filter]; symm
      refine Finset.sum_congr rfl fun x _ => by
        by_cases hx : x ∈ P.code <;> simp [codeAmp_of_mem, codeAmp_of_not_mem, hx]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcard_eq : (Finset.univ.filter (· ∈ P.code)).card = Nat.card P.code := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_eq]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := P.code)).ne')
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (WithLp.toLp 2 (codeAmp P.code))]

/-- **Algorithm 3 (`alg:smp_protocol for TbNC`, `main.tex:943-1005`)**: explicit pure-state quantum
SMP protocol for `TotalBiNCRel P` using no shared randomness or entanglement. -/
def tbincQSMPProtocol (P : CodeParams) :
    QSMPProtocol (Fin (tbincInstances P) → Alice6Oracle P)
      (Fin (tbincInstances P) → Bob6Oracle P)
      (HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) :=
  let AliceReg := Fin (tbincInstances P) →
    Fin (P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
  let BobReg := Fin (tbincInstances P) →
    Fin (P.n - P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
  let AncReg := HashKey P ×
    (Fin (tbincInstances P) → (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
  let eA := Fintype.equivFin AliceReg
  let eB := Fintype.equivFin BobReg
  let eC := Fintype.equivFin AncReg
  let eFull := tbincFullEquiv P
  let U_full :
      EuclideanSpace ℂ (HashKey P × (Fin (tbincInstances P) → BlockReg P)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (HashKey P × (Fin (tbincInstances P) → BlockReg P)) :=
    controlledIsometry fun k => tensorPiIsometry (tbincBlockUnitary P k)
  let ancBlock : EuclideanSpace ℂ ((Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet)) :=
    prodState (WithLp.toLp 2 (codeAmp P.code)) (ket (0 : Fin P.n → P.Alphabet))
  { aliceQubits := tbincInstances P * (P.n / 2) * tbincCopies P * (2 * P.t * P.m + 6)
    bobQubits := tbincInstances P * (P.n - P.n / 2) * tbincCopies P * (2 * P.t * P.m + 6)
    aliceDim := Fintype.card AliceReg
    bobDim := Fintype.card BobReg
    ancDim := Fintype.card AncReg
    aliceDim_le := by
      simp only [AliceReg, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, P.card_alphabet, CodeParams.q_eq, ← pow_mul, ← pow_add]
      exact le_of_eq (congrArg (2 ^ ·) (by ring))
    bobDim_le := by
      simp only [BobReg, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, P.card_alphabet, CodeParams.q_eq, ← pow_mul, ← pow_add]
      exact le_of_eq (congrArg (2 ^ ·) (by ring))
    aliceState := fun hA =>
      reindexIsometry eA (piProdState fun i => piProdState fun jr => querySingleVec (hA i jr.1))
    bobState := fun hB =>
      reindexIsometry eB (piProdState fun i => piProdState fun jr => querySingleVec (hB i jr.1))
    charlieAnc :=
      reindexIsometry eC
        (prodState (uniformSuperposition (HashKey P)) (piProdState fun _ => ancBlock))
    norm_aliceState := fun hA => by
      rw [LinearIsometryEquiv.norm_map]
      exact norm_piProdState _ fun i => norm_piProdState _ fun jr => norm_querySingleVec _
    norm_bobState := fun hB => by
      rw [LinearIsometryEquiv.norm_map]
      exact norm_piProdState _ fun i => norm_piProdState _ fun jr => norm_querySingleVec _
    norm_charlieAnc := by
      rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_uniformSuperposition, one_mul]
      refine norm_piProdState _ fun _ => ?_
      rw [norm_prodState, norm_codeAmp_vec, norm_ket, mul_one]
    charlieUnitary := (reindexIsometry eFull).trans (U_full.trans (reindexIsometry eFull).symm)
    charlieDecode := fun q => ((eFull q).1, fun i => ((eFull q).2 i).2.2) }

theorem tbincQSMPProtocol_cost_le (P : CodeParams) :
    (tbincQSMPProtocol P).cost ≤ 49000 * P.n ^ 9 := by
  have hcost : (tbincQSMPProtocol P).cost =
      tbincInstances P * P.n * tbincCopies P * (2 * P.t * P.m + 6) := by
    rw [QSMPProtocol.cost_eq]; unfold tbincQSMPProtocol
    dsimp only
    have hsum : P.n / 2 + (P.n - P.n / 2) = P.n := Nat.add_sub_of_le (Nat.div_le_self P.n 2)
    calc tbincInstances P * (P.n / 2) * tbincCopies P * (2 * P.t * P.m + 6) +
          tbincInstances P * (P.n - P.n / 2) * tbincCopies P * (2 * P.t * P.m + 6)
        = tbincInstances P * (P.n / 2 + (P.n - P.n / 2)) * tbincCopies P *
            (2 * P.t * P.m + 6) := by
          ring
      _ = tbincInstances P * P.n * tbincCopies P * (2 * P.t * P.m + 6) := by rw [hsum]
  rw [hcost]
  have ht_le : P.t ≤ P.n := by
    have hpow : P.t + 1 ≤ 2 ^ P.t := by
      induction P.t with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        omega
    rw [CodeParams.n_eq]; omega
  have hn3 : 3 ≤ P.n := by
    have : 4 ≤ 2 ^ P.t := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) P.ht
    rw [CodeParams.n_eq]; omega
  have hm_le : P.m ≤ 3 * P.n := by rw [CodeParams.m_eq, CodeParams.n_eq] at *; omega
  have hinst : tbincInstances P ≤ 7 * P.n ^ 5 := by
    unfold tbincInstances
    calc P.n * keyBits P ≤ P.n * (7 * P.n ^ 4) := Nat.mul_le_mul_left _ (keyBits_le P)
      _ = 7 * P.n ^ 5 := by ring
  have hcop : tbincCopies P ≤ 1000 * P.n := by
    unfold tbincCopies; exact Nat.mul_le_mul_left _ ht_le
  have hbits : 2 * P.t * P.m + 6 ≤ 7 * P.n ^ 2 := by nlinarith
  calc tbincInstances P * P.n * tbincCopies P * (2 * P.t * P.m + 6)
      ≤ (7 * P.n ^ 5) * P.n * (1000 * P.n) * (7 * P.n ^ 2) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hinst) hcop) hbits
    _ = 49000 * P.n ^ 9 := by ring

/-- **Union-bound reduction from full Algorithm 3 to per-instance average over keys `k`**. -/
theorem tbinc_fail_le_sum_expect_block (P : CodeParams)
    (hA : Fin (tbincInstances P) → Alice6Oracle P)
    (hB : Fin (tbincInstances P) → Bob6Oracle P) :
    1 - (tbincQSMPProtocol P).successProb (TotalBiNCRel P) hA hB ≤
      ∑ i : Fin (tbincInstances P),
        𝔼 k : HashKey P,
          tbincBlockFailProb P (xorOracle (combine6Oracles (hA i) (hB i)) (hashEval P k)) := by
  classical
  let AliceReg := Fin (tbincInstances P) →
    Fin (P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
  let BobReg := Fin (tbincInstances P) →
    Fin (P.n - P.n / 2) × Fin (tbincCopies P) → P.Alphabet × (Fin 6 → Bool)
  let AncReg := HashKey P ×
    (Fin (tbincInstances P) → (Fin P.n → P.Alphabet) × (Fin P.n → P.Alphabet))
  let RawIdx := (Fin (Fintype.card AliceReg) × Fin (Fintype.card BobReg)) ×
    Fin (Fintype.card AncReg)
  let proto := tbincQSMPProtocol P
  let eFull := tbincFullEquiv P
  let H : Fin (tbincInstances P) → Fin P.n → P.Alphabet → (Fin 6 → Bool) :=
    fun i => combine6Oracles (hA i) (hB i)
  let ψ_k : HashKey P → Fin (tbincInstances P) → EuclideanSpace ℂ (BlockReg P) :=
    fun k i => tbincFixedBlockUnitary P (tbincBlockInputState P (xorOracle (H i) (hashEval P k)))
  have hnorm_ψk : ∀ k i, ‖ψ_k k i‖ = 1 := fun k i => by
    dsimp only [ψ_k]
    rw [LinearIsometryEquiv.norm_map]
    unfold tbincBlockInputState
    rw [norm_prodState, norm_piProdState _ (fun _ => norm_querySingleVec _), one_mul,
      norm_prodState, norm_codeAmp_vec, norm_ket, mul_one]
  -- Compute `reindexIsometry eFull (proto.finalState hA hB)` explicitly!
  have hfinal :
      reindexIsometry eFull (proto.finalState hA hB) =
        WithLp.toLp 2 fun q : HashKey P × (Fin (tbincInstances P) → BlockReg P) =>
          ((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ) *
            ∏ i : Fin (tbincInstances P), (ψ_k q.1 i).ofLp (q.2 i) := by
    have hin :
        reindexIsometry eFull
          (prodState (prodState (proto.aliceState hA) (proto.bobState hB)) proto.charlieAnc) =
          prodState (uniformSuperposition (HashKey P))
            (piProdState fun i => tbincBlockInputState P (H i)) := by
      ext ⟨k, f⟩
      rw [reindexIsometry_apply, prodState_apply]
      dsimp only [proto, tbincQSMPProtocol, eFull, tbincFullEquiv]
      simp only [Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk, prodState_apply,
        reindexIsometry_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst,
        Prod.map_snd, Equiv.symm_symm, Equiv.symm_apply_apply, uniformSuperposition, piProdState,
        WithLp.ofLp_toLp]
      -- Rearrange products over `i : Fin t` and `jr : Fin n × Fin M`.
      have hsplit_i : ∀ i : Fin (tbincInstances P),
          (∏ jr : Fin (P.n / 2) × Fin (tbincCopies P),
              (querySingleVec (hA i jr.1)).ofLp (((tbincCopySplitEquiv P).symm (f i).1).1 jr)) *
            (∏ jr : Fin (P.n - P.n / 2) × Fin (tbincCopies P),
              (querySingleVec (hB i jr.1)).ofLp (((tbincCopySplitEquiv P).symm (f i).1).2 jr)) =
          ∏ jr : Fin P.n × Fin (tbincCopies P),
            (querySingleVec (H i jr.1)).ofLp ((f i).1 jr) := fun i => by
        let idxE : (Fin (P.n / 2) × Fin (tbincCopies P)) ⊕
            (Fin (P.n - P.n / 2) × Fin (tbincCopies P)) ≃ Fin P.n × Fin (tbincCopies P) :=
          ((Equiv.sumProdDistrib _ _ _).symm.trans
            ((finSumFinEquiv.trans
              (finCongr (Nat.add_sub_of_le (Nat.div_le_self P.n 2)))).prodCongr (Equiv.refl _)))
        rw [← Fintype.prod_equiv idxE
          (fun s => (querySingleVec (H i (idxE s).1)).ofLp ((f i).1 (idxE s)))
          (fun jr => (querySingleVec (H i jr.1)).ofLp ((f i).1 jr)) (fun _ => rfl),
          Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun ⟨j, r⟩ _ => ?_
          have h1 : idxE (Sum.inl (j, r)) = (⟨j, by omega⟩, r) :=
            Prod.ext (Fin.ext (by simp [idxE])) rfl
          rw [h1]
          simp [H, combine6Oracles, j.isLt, tbincCopySplitEquiv]
        · refine Finset.prod_congr rfl fun ⟨j, r⟩ _ => ?_
          have h1 : idxE (Sum.inr (j, r)) = (⟨P.n / 2 + j, by omega⟩, r) :=
            Prod.ext (Fin.ext (by simp [idxE])) rfl
          rw [h1]
          simp [H, combine6Oracles, show ¬(P.n / 2 + (j : ℕ) < P.n / 2) by omega,
            tbincCopySplitEquiv]
      rw [← Finset.prod_mul_distrib]
      have hcomm :
          (∏ i : Fin (tbincInstances P),
            (∏ jr : Fin (P.n / 2) × Fin (tbincCopies P),
              (querySingleVec (hA i jr.1)).ofLp (((tbincCopySplitEquiv P).symm (f i).1).1 jr)) *
            (∏ jr : Fin (P.n - P.n / 2) × Fin (tbincCopies P),
              (querySingleVec (hB i jr.1)).ofLp (((tbincCopySplitEquiv P).symm (f i).1).2 jr))) *
          (((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ) *
            ∏ i : Fin (tbincInstances P),
              codeAmp P.code (f i).2.1 * (ket (0 : Fin P.n → P.Alphabet)).ofLp (f i).2.2) =
          ((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ) *
            ∏ i : Fin (tbincInstances P),
              (tbincBlockInputState P (H i)).ofLp (f i) := by
        simp_rw [hsplit_i]
        rw [← mul_assoc, mul_comm _ (((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ)), mul_assoc,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [tbincBlockInputState, prodState_apply, piProdState]
      exact hcomm
    have hstep : reindexIsometry eFull (proto.finalState hA hB) =
        controlledIsometry (fun k => tensorPiIsometry (tbincBlockUnitary P k))
          (prodState (uniformSuperposition (HashKey P))
            (piProdState fun i => tbincBlockInputState P (H i))) := by
      let v : EuclideanSpace ℂ RawIdx :=
        prodState (prodState (proto.aliceState hA) (proto.bobState hB)) proto.charlieAnc
      rw [← hin]
      change reindexIsometry eFull (((reindexIsometry eFull).trans
        ((controlledIsometry fun k => tensorPiIsometry (tbincBlockUnitary P k)).trans
          (reindexIsometry eFull).symm)) v) =
        (controlledIsometry fun k => tensorPiIsometry (tbincBlockUnitary P k))
          (reindexIsometry eFull v)
      rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hstep]
    ext ⟨k, f⟩
    rw [controlledIsometry_apply]
    have hslice : (WithLp.toLp 2 fun f' =>
        (prodState (uniformSuperposition (HashKey P))
          (piProdState fun i => tbincBlockInputState P (H i))).ofLp (k, f')) =
        (((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ)) •
          (piProdState fun i => tbincBlockInputState P (H i)) := by
      ext f'; simp [prodState_apply, uniformSuperposition]
    rw [hslice, map_smul, tensorPiIsometry_piProdState]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, piProdState]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold tbincBlockUnitary
    rw [LinearIsometryEquiv.trans_apply, tbincXor_on_blockInputState]
  -- Compute `proto.successProb` as `𝔼 k, ∏ i, (1 - tbincBlockFailProb P (xorOracle (H i) ...))`.
  have hsucc : proto.successProb (TotalBiNCRel P) hA hB =
      𝔼 k : HashKey P, ∏ i : Fin (tbincInstances P),
        (1 - tbincBlockFailProb P (xorOracle (H i) (hashEval P k))) := by
    rw [QSMPProtocol.successProb_eq_measureProb]
    unfold Cslib.Quantum.measureProb
    let ψFinal : EuclideanSpace ℂ RawIdx := proto.finalState hA hB
    let dec : RawIdx → HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet) :=
      fun z => ((eFull z).1, fun i => ((eFull z).2 i).2.2)
    have hbij :
        ∑ z ∈ Finset.univ.filter (fun z : RawIdx => TotalBiNCRel P hA hB (dec z)),
          ‖ψFinal.ofLp z‖ ^ 2 =
        ∑ q ∈ Finset.univ.filter (fun q : HashKey P × (Fin (tbincInstances P) → BlockReg P) =>
            ∀ i, (q.2 i) ∉ tbincBlockFailSet P (xorOracle (H i) (hashEval P q.1))),
          ‖(reindexIsometry eFull ψFinal).ofLp q‖ ^ 2 := by
      refine Finset.sum_nbij' (fun z => eFull z) (fun q => eFull.symm q) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        intro i hmem
        simp only [tbincBlockFailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem (hz i)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        intro i
        have hnot := hq i
        simp only [tbincBlockFailSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        have hdec : dec (eFull.symm q) = (q.1, fun i => (q.2 i).2.2) := by
          simp [dec]
        simpa [hdec, H] using hnot
      · intro z _; exact eFull.symm_apply_apply z
      · intro q _; exact eFull.apply_symm_apply q
      · intro z _
        rw [reindexIsometry_apply, eFull.symm_apply_apply]
    change ∑ z ∈ Finset.univ.filter (fun z : RawIdx => TotalBiNCRel P hA hB (dec z)),
        ‖ψFinal.ofLp z‖ ^ 2 = _
    rw [hbij]
    change ∑ q ∈ Finset.univ.filter _,
        ‖(reindexIsometry eFull (proto.finalState hA hB)).ofLp q‖ ^ 2 = _
    rw [hfinal, Finset.sum_filter, Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnorm_sq : ∀ f : Fin (tbincInstances P) → BlockReg P,
        ‖((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ) *
            ∏ i : Fin (tbincInstances P), (ψ_k k i).ofLp (f i)‖ ^ 2 =
          (Fintype.card (HashKey P) : ℝ)⁻¹ *
            ∏ i : Fin (tbincInstances P), ‖(ψ_k k i).ofLp (f i)‖ ^ 2 := fun f => by
      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        norm_prod, Finset.prod_pow]
    have hpull :
        ∑ f : Fin (tbincInstances P) → BlockReg P,
          (if ∀ i, f i ∉ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)) then
            ‖((Real.sqrt (Fintype.card (HashKey P)))⁻¹ : ℂ) *
              ∏ i : Fin (tbincInstances P), (ψ_k k i).ofLp (f i)‖ ^ 2 else 0) =
        (Fintype.card (HashKey P) : ℝ)⁻¹ *
          ∑ f : Fin (tbincInstances P) → BlockReg P,
            ∏ i : Fin (tbincInstances P),
              (if f i ∉ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)) then
                ‖(ψ_k k i).ofLp (f i)‖ ^ 2 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hall : ∀ i, f i ∉ tbincBlockFailSet P (xorOracle (H i) (hashEval P k))
      · simp only [hall, hnorm_sq, not_false_eq_true, implies_true, ↓reduceIte]
      · simp only [hall, ↓reduceIte]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
    rw [hpull]
    refine congrArg ((Fintype.card (HashKey P) : ℝ)⁻¹ * ·) ?_
    rw [← Fintype.prod_sum (fun i b =>
      if b ∉ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)) then
        ‖(ψ_k k i).ofLp b‖ ^ 2 else 0)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have htot : ∑ b : BlockReg P, ‖(ψ_k k i).ofLp b‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm_ψk k i, one_pow]
    have hsplit_b :
        (∑ b : BlockReg P,
          if b ∉ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)) then
            ‖(ψ_k k i).ofLp b‖ ^ 2 else 0) +
          tbincBlockFailProb P (xorOracle (H i) (hashEval P k)) = 1 := by
      unfold tbincBlockFailProb Cslib.Quantum.measureProb
      have hfail_eq :
          (∑ b ∈ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)), ‖(ψ_k k i).ofLp b‖ ^ 2) =
            ∑ b : BlockReg P,
              if b ∈ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)) then
                ‖(ψ_k k i).ofLp b‖ ^ 2 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      change (∑ b : BlockReg P, _) +
          (∑ b ∈ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)), ‖(ψ_k k i).ofLp b‖ ^ 2) = 1
      rw [hfail_eq, ← Finset.sum_add_distrib, ← htot]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)) <;> simp [hb]
    linarith
  -- Elementary union bound: `1 - ∏_i (1 - p_i) ≤ ∑_i p_i` for `p_i ∈ [0, 1]`.
  have hprod_ge : ∀ (p : Fin (tbincInstances P) → ℝ),
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) →
      1 - ∏ i : Fin (tbincInstances P), (1 - p i) ≤ ∑ i : Fin (tbincInstances P), p i := by
    intro p hp0 hp1
    have hps_le : ∀ t : Finset (Fin (tbincInstances P)), ∏ i ∈ t, (1 - p i) ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.prod_insert hb]
        have hb1 : 1 - p b ≤ 1 := by linarith [hp0 b]
        have ht0 : 0 ≤ ∏ i ∈ t, (1 - p i) := Finset.prod_nonneg fun i _ => by linarith [hp1 i]
        nlinarith
    have hgen : ∀ s : Finset (Fin (tbincInstances P)),
        1 - ∏ i ∈ s, (1 - p i) ≤ ∑ i ∈ s, p i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpa0 : 0 ≤ p a := hp0 a
        have hpa1 : 0 ≤ 1 - p a := by linarith [hp1 a]
        have hs1 : ∏ i ∈ s, (1 - p i) ≤ 1 := hps_le s
        have hps_nn : 0 ≤ ∏ i ∈ s, (1 - p i) :=
          Finset.prod_nonneg fun i _ => by linarith [hp1 i]
        nlinarith
    exact hgen Finset.univ
  rw [hsucc]
  have h1 : (1 : ℝ) - 𝔼 k : HashKey P, ∏ i : Fin (tbincInstances P),
      (1 - tbincBlockFailProb P (xorOracle (H i) (hashEval P k))) =
      𝔼 k : HashKey P, (1 - ∏ i : Fin (tbincInstances P),
        (1 - tbincBlockFailProb P (xorOracle (H i) (hashEval P k)))) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const (Finset.univ_nonempty)]
  rw [h1, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun k _ => hprod_ge _ (fun i => ?_) (fun i => ?_)
  · exact Cslib.Quantum.measureProb_nonneg _ _
  · unfold tbincBlockFailProb Cslib.Quantum.measureProb
    calc ∑ b ∈ tbincBlockFailSet P (xorOracle (H i) (hashEval P k)), ‖(ψ_k k i).ofLp b‖ ^ 2
        ≤ ∑ b : BlockReg P, ‖(ψ_k k i).ofLp b‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = ‖ψ_k k i‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
      _ = 1 := by rw [hnorm_ψk k i, one_pow]

end Algorithm3

end Papers.arxiv_2411_03296
