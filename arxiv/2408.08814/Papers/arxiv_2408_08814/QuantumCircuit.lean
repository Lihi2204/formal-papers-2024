module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Rossini, Felix M. Weidner, Joachim
   Ankerhold, Hans A. Kestler, "A Novel Quantum Algorithm for Efficient Attractor Search in Gene
   Regulatory Networks", arXiv:2408.08814, https://arxiv.org/abs/2408.08814. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Papers.arxiv_2408_08814.AmplitudeSuppression
public import Papers.arxiv_2408_08814.BooleanNetwork

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Construction on `(T + 1) * n` Qubits

This module constructs the concrete quantum circuit operators of Rossini, Weidner, Ankerhold, and
Kestler (`arXiv:2408.08814`, Section "Algorithm description", `main.tex:136-161`) directly on
`Cslib.Quantum.Qubits ((T + 1) * n)` using `Cslib.Quantum.Circuit`, `Cslib.Quantum.hadamardCodes`,
`Cslib.Quantum.place`, and `Cslib.Quantum.Gate.ofInvolutive`.

## Main definitions

* `Papers.arxiv_2408_08814.allZero`: the computational basis state `|0⟩_m`.
* `Papers.arxiv_2408_08814.regEmb`, `readReg`, `packRegs`: register indexing for the `T + 1`
  contiguous `n`-qubit blocks inside `(T + 1) * n` qubits (`main.tex:137`).
* `Papers.arxiv_2408_08814.initBasis`, `trajectoryBasis`, `embedZeroAncillas`, `finalRegEvent`:
  initial-state embedding `|x⟩|0⟩^{⊗ T}`, evolved history basis `|x⟩|f(x)⟩⋯|f^T(x)⟩`, zero-ancilla
  isometry, and final-register measurement events.
* `Papers.arxiv_2408_08814.hadamardCircuit`, `hadamardCircuit0`: Hadamard layers `H^{⊗ n}` on `n`
  qubits and on register `0` of `(T + 1) * n` qubits (`main.tex:139, 154, 160`).
* `Papers.arxiv_2408_08814.timeEvolution`: reversible unitary time-evolution operator `\hat{T}_T`
  implementing `T` transitions of a Boolean network on `(T + 1) * n` qubits (`main.tex:137`).
* `Papers.arxiv_2408_08814.backpropagatedOracle`: `\hat{T}_T† (\hat{I}_c)_T \hat{T}_T`
  (`main.tex:143, 149-153`).
* `Papers.arxiv_2408_08814.suppressionOp`: full basin-suppression operator
  `\hat{S}_T = H_0 (-\hat{I}_0)_0 H_0 (\hat{T}_T† (\hat{I}_c)_T \hat{T}_T)` (`main.tex:143`).

## Main results

* `Papers.arxiv_2408_08814.hadamard_conj_negPhaseShiftZero_eq_diffusionOp`:
  `H^{⊗ n} (-\hat{I}_0) H^{⊗ n} = diffusionOp φ`.
* `Papers.arxiv_2408_08814.timeEvolution_ket_initBasis`:
  `\hat{T}_T |x⟩|0⟩^{⊗ T} = |x⟩|f(x)⟩⋯|f^T(x)⟩`.
* `Papers.arxiv_2408_08814.backpropagatedOracle_ket_initBasis`: exact phase marking of
  `{x | f^[T] x ∈ τ}` with complete uncomputation of all `T` ancilla registers.
* `Papers.arxiv_2408_08814.suppressionOp_pow_embedZeroAncillas`: `k` iterations of the full
  `(T + 1) * n`-qubit circuit operator `\hat{S}_T` preserve the zero-ancilla subspace and act on
  register `0` identically to `abstractSuppressionOp {x | f^[T] x ∈ τ} φ ^ k`.
-/

public section

namespace Papers.arxiv_2408_08814

open Cslib.Quantum Finset Matrix

section WireLayout

/-- The all-zero computational basis string `0^m` (`|0⟩_m`). -/
def allZero (m : ℕ) : Fin m → Bool :=
  fun _ ↦ false

/-- Wire embedding of the `r`-th `n`-qubit register (`0 ≤ r ≤ T`) inside `(T + 1) * n` qubits
(`main.tex:137`). -/
def regEmb (n T : ℕ) (r : Fin (T + 1)) : Fin n ↪ Fin ((T + 1) * n) :=
  blockEmb (r.1 * n) (by
    have hr : r.1 + 1 ≤ T + 1 := r.2
    have hmul : (r.1 + 1) * n ≤ (T + 1) * n := Nat.mul_le_mul_right n hr
    linarith)

private lemma regEmb_eq_finProdFinEquiv (n T : ℕ) (r : Fin (T + 1)) (j : Fin n) :
    regEmb n T r j = finProdFinEquiv (r, j) := by
  apply Fin.ext
  simp only [regEmb, blockEmb_apply_val, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

/-- Read the `r`-th `n`-qubit register from a `(T + 1) * n`-bit configuration. -/
def readReg (n T : ℕ) (r : Fin (T + 1)) (w : Fin ((T + 1) * n) → Bool) : BooleanState n :=
  w ∘ regEmb n T r

/-- Pack `T + 1` registers of `n` bits into a single `(T + 1) * n`-bit configuration. -/
def packRegs (n T : ℕ) (regs : Fin (T + 1) → BooleanState n) : Fin ((T + 1) * n) → Bool :=
  fun w ↦ regs (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2

/-- Reading register `r` after `packRegs` recovers `regs r`. -/
theorem readReg_packRegs (n T : ℕ) (regs : Fin (T + 1) → BooleanState n) (r : Fin (T + 1)) :
    readReg n T r (packRegs n T regs) = regs r := by
  funext j
  change regs (finProdFinEquiv.symm (regEmb n T r j)).1
    (finProdFinEquiv.symm (regEmb n T r j)).2 = regs r j
  rw [regEmb_eq_finProdFinEquiv, Equiv.symm_apply_apply]

/-- Packing all `T + 1` registers of `w` recovers `w`. -/
theorem packRegs_readReg (n T : ℕ) (w : Fin ((T + 1) * n) → Bool) :
    packRegs n T (fun r ↦ readReg n T r w) = w := by
  funext i
  change w (regEmb n T (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) = w i
  rw [regEmb_eq_finProdFinEquiv, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Two `(T + 1) * n`-bit strings are equal iff all their `T + 1` registers agree. -/
theorem eq_iff_forall_readReg (n T : ℕ) (w₁ w₂ : Fin ((T + 1) * n) → Bool) :
    w₁ = w₂ ↔ ∀ r : Fin (T + 1), readReg n T r w₁ = readReg n T r w₂ := by
  constructor
  · rintro rfl _; rfl
  · intro h
    rw [← packRegs_readReg n T w₁, ← packRegs_readReg n T w₂]
    congr 1
    funext r
    exact h r

/-- Initial computational basis state `|x⟩|0⟩^{⊗ T}` with `x` in register `0` and zeros in
ancilla registers `1, …, T`. -/
def initBasis (n T : ℕ) (x : BooleanState n) : Fin ((T + 1) * n) → Bool :=
  packRegs n T fun r ↦ if r = 0 then x else allZero n

/-- Register `0` of `initBasis n T x` is `x`. -/
theorem readReg_zero_initBasis (n T : ℕ) (x : BooleanState n) :
    readReg n T 0 (initBasis n T x) = x := by
  simp [initBasis, readReg_packRegs]

/-- Ancilla register `r ≠ 0` of `initBasis n T x` is `allZero n`. -/
theorem readReg_ne_zero_initBasis (n T : ℕ) (x : BooleanState n) {r : Fin (T + 1)} (hr : r ≠ 0) :
    readReg n T r (initBasis n T x) = allZero n := by
  simp [initBasis, readReg_packRegs, hr]

/-- `initBasis n T` is injective. -/
theorem initBasis_injective (n T : ℕ) : Function.Injective (initBasis n T) := by
  intro x y h
  have := congrArg (readReg n T 0) h
  simpa [readReg_zero_initBasis] using this

/-- `initBasis n T (allZero n)` is the global all-zero basis string `allZero ((T + 1) * n)`. -/
theorem initBasis_allZero (n T : ℕ) :
    initBasis n T (allZero n) = allZero ((T + 1) * n) := by
  rw [eq_iff_forall_readReg]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [readReg_zero_initBasis]
    rfl
  · rw [readReg_ne_zero_initBasis n T _ hr]
    rfl

/-- `glue (regEmb n T 0) x (allZero ((T + 1) * n))` equals `initBasis n T x`. -/
theorem glue_regEmb_zero_allZero (n T : ℕ) (x : BooleanState n) :
    glue (regEmb n T 0) x (allZero ((T + 1) * n)) = initBasis n T x := by
  rw [eq_iff_forall_readReg]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [readReg_zero_initBasis]
    exact glue_comp (regEmb n T 0) x (allZero ((T + 1) * n))
  · rw [readReg_ne_zero_initBasis n T x hr]
    funext j
    change glue (regEmb n T 0) x (allZero ((T + 1) * n)) (regEmb n T r j) = false
    rw [glue_of_not]
    · rfl
    · intro i hi
      have h1 := congrArg Fin.val hi
      change i.1 + 0 * n = j.1 + r.1 * n at h1
      have hrpos : 1 ≤ r.1 := Nat.pos_of_ne_zero (fun h0 ↦ hr (Fin.ext h0))
      have : n ≤ r.1 * n := Nat.le_mul_of_pos_left n hrpos
      omega

/-- Evolved trajectory basis state `|x⟩|f(x)⟩⋯|f^T(x)⟩` storing the `T`-step orbit of `x` across
registers `0, …, T` (`main.tex:137`). -/
def trajectoryBasis {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) (x : BooleanState n) :
    Fin ((T + 1) * n) → Bool :=
  packRegs n T fun r ↦ f^[r.1] x

/-- Register `r` of `trajectoryBasis f T x` holds `f^[r] x`. -/
theorem readReg_trajectoryBasis {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (x : BooleanState n) (r : Fin (T + 1)) :
    readReg n T r (trajectoryBasis f T x) = f^[r.1] x :=
  readReg_packRegs n T _ r

/-- Final register `T` of `trajectoryBasis f T x` holds `f^[T] x`. -/
theorem readReg_last_trajectoryBasis {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (x : BooleanState n) :
    readReg n T (Fin.last T) (trajectoryBasis f T x) = f^[T] x :=
  readReg_trajectoryBasis f T x (Fin.last T)

/-- `trajectoryBasis f T` is injective in the initial state `x`. -/
theorem trajectoryBasis_injective {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) :
    Function.Injective (trajectoryBasis f T) := by
  intro x y h
  have := congrArg (readReg n T 0) h
  simpa [readReg_trajectoryBasis] using this

/-- The computational-basis event corresponding to observing a state in `S` upon measuring the
final `n`-qubit register `T` (`main.tex:92, 173`). -/
def finalRegEvent (n T : ℕ) (S : Finset (BooleanState n)) :
    Finset (Fin ((T + 1) * n) → Bool) :=
  Finset.univ.filter fun w ↦ readReg n T (Fin.last T) w ∈ S

/-- Membership characterization for `finalRegEvent n T S`. -/
theorem mem_finalRegEvent_iff (n T : ℕ) (S : Finset (BooleanState n))
    (w : Fin ((T + 1) * n) → Bool) :
    w ∈ finalRegEvent n T S ↔ readReg n T (Fin.last T) w ∈ S := by
  simp [finalRegEvent]

/-- The zero-ancilla isometric embedding `Qubits n →ₗᵢ[ℂ] Qubits ((T + 1) * n)` sending
`|x⟩ ↦ |x⟩|0⟩^{⊗ T}`. -/
noncomputable def embedZeroAncillas (n T : ℕ) : Qubits n →ₗᵢ[ℂ] Qubits ((T + 1) * n) where
  toFun ψ := ∑ x : BooleanState n, ψ.ofLp x • ket (initBasis n T x)
  map_add' ψ₁ ψ₂ := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
      Finset.smul_sum]
  norm_map' ψ := by
    have horth : Orthonormal ℂ (fun x : BooleanState n ↦ ket (initBasis n T x)) := by
      refine ⟨fun x ↦ norm_ket _, fun x y hxy ↦ ?_⟩
      dsimp only
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp only [ket_apply]
      by_cases hwx : w = initBasis n T x
      · subst hwx
        have hne : initBasis n T x ≠ initBasis n T y := fun h ↦ hxy (initBasis_injective n T h)
        simp [hne]
      · simp [hwx]
    have hsq : ‖∑ x : BooleanState n, ψ.ofLp x • ket (initBasis n T x)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [← @inner_self_eq_norm_sq ℂ, Orthonormal.inner_sum horth, EuclideanSpace.norm_sq_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [RCLike.conj_mul]
      norm_cast
    change ‖∑ x : BooleanState n, ψ.ofLp x • ket (initBasis n T x)‖ = ‖ψ‖
    nlinarith [norm_nonneg (∑ x : BooleanState n, ψ.ofLp x • ket (initBasis n T x)), norm_nonneg ψ]

/-- Action of `embedZeroAncillas n T` on basis kets: `|x⟩ ↦ |x⟩|0⟩^{⊗ T}`. -/
theorem embedZeroAncillas_ket (n T : ℕ) (x : BooleanState n) :
    embedZeroAncillas n T (ket x) = ket (initBasis n T x) := by
  change ∑ y : BooleanState n, (ket x).ofLp y • ket (initBasis n T y) = ket (initBasis n T x)
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro y _ hyx
    simp [ket_apply, hyx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Action of `place (regEmb n T r) U` on a basis ket `|w⟩` when `U` is diagonal or general. -/
theorem place_regEmb_zero_embedZeroAncillas (n T : ℕ) (U : Matrix.unitaryGroup (BooleanState n) ℂ)
    (ψ : Qubits n) :
    unitaryEquiv (place (regEmb n T 0) U) (embedZeroAncillas n T ψ) =
      embedZeroAncillas n T (unitaryEquiv U ψ) := by
  have hket (x : BooleanState n) :
      unitaryEquiv (place (regEmb n T 0) U) (ket (initBasis n T x)) =
        embedZeroAncillas n T (unitaryEquiv U (ket x)) := by
    ext w
    rw [unitaryEquiv_apply]
    have hLHS :
        ((place (regEmb n T 0) U : Matrix _ _ ℂ) *ᵥ (ket (initBasis n T x)).ofLp) w =
          (place (regEmb n T 0) U : Matrix _ _ ℂ) w (initBasis n T x) := by
      simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0 : initBasis n T x ∘ regEmb n T 0 = x := readReg_zero_initBasis n T x
    rw [hLHS, place_apply, h0]
    have hRHS :
        (embedZeroAncillas n T (unitaryEquiv U (ket x))).ofLp w =
          if ∀ r : Fin (T + 1), r ≠ 0 → readReg n T r w = allZero n then
            (U : Matrix _ _ ℂ) (readReg n T 0 w) x
          else 0 := by
      change (∑ y : BooleanState n,
        (unitaryEquiv U (ket x)).ofLp y • ket (initBasis n T y)).ofLp w = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm (y : BooleanState n) :
          ((unitaryEquiv U (ket x)).ofLp y • ket (initBasis n T y)).ofLp w =
            if w = initBasis n T y then (U : Matrix _ _ ℂ) y x else 0 := by
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, unitaryEquiv_apply]
        have hU : ((U : Matrix _ _ ℂ) *ᵥ (ket x).ofLp) y = (U : Matrix _ _ ℂ) y x := by
          simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hU]
        split_ifs <;> simp
      simp_rw [hterm]
      by_cases hanc : ∀ r : Fin (T + 1), r ≠ 0 → readReg n T r w = allZero n
      · rw [ite_eq_left hanc]
        have hw_eq : w = initBasis n T (readReg n T 0 w) := by
          rw [eq_iff_forall_readReg]
          intro r
          by_cases hr : r = 0
          · subst hr; rw [readReg_zero_initBasis]
          · rw [readReg_ne_zero_initBasis n T _ hr, hanc r hr]
        rw [Finset.sum_eq_single (readReg n T 0 w)]
        · exact ite_eq_left hw_eq
        · intro y _ hyne
          have hne : w ≠ initBasis n T y :=
            fun h ↦ hyne (initBasis_injective n T (hw_eq.symm.trans h)).symm
          exact ite_eq_right hne
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right hanc]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hne : w ≠ initBasis n T y := by
          intro h
          apply hanc
          intro r hr
          rw [h, readReg_ne_zero_initBasis n T y hr]
        simp [hne]
    rw [hRHS]
    have hcond :
        (∀ j : Fin ((T + 1) * n), (¬∃ i : Fin n, regEmb n T 0 i = j) →
            w j = initBasis n T x j) ↔
          (∀ r : Fin (T + 1), r ≠ 0 → readReg n T r w = allZero n) := by
      constructor
      · intro h r hr
        funext j
        have hnot : ¬∃ i : Fin n, regEmb n T 0 i = regEmb n T r j := by
          rintro ⟨i, hi⟩
          have hval := congrArg Fin.val hi
          change i.1 + 0 * n = j.1 + r.1 * n at hval
          have hrpos : 1 ≤ r.1 := Nat.pos_of_ne_zero (fun h0 ↦ hr (Fin.ext h0))
          have : n ≤ r.1 * n := Nat.le_mul_of_pos_left n hrpos
          omega
        have h1 := h (regEmb n T r j) hnot
        have h2 : initBasis n T x (regEmb n T r j) = false := by
          have := congrFun (readReg_ne_zero_initBasis n T x hr) j
          simpa [readReg, allZero] using this
        exact h1.trans h2
      · intro h j hnot
        let r := (finProdFinEquiv.symm j).1
        let k := (finProdFinEquiv.symm j).2
        have hj : j = regEmb n T r k := by
          rw [regEmb_eq_finProdFinEquiv, Prod.mk.eta, Equiv.apply_symm_apply]
        have hr : r ≠ 0 := by
          intro hr0
          apply hnot
          refine ⟨k, ?_⟩
          rw [hj, hr0]
        rw [hj]
        have h1 : w (regEmb n T r k) = false := by
          have := congrFun (h r hr) k
          simpa [readReg, allZero] using this
        have h2 : initBasis n T x (regEmb n T r k) = false := by
          have := congrFun (readReg_ne_zero_initBasis n T x hr) k
          simpa [readReg, allZero] using this
        rw [h1, h2]
    by_cases hc : ∀ r : Fin (T + 1), r ≠ 0 → readReg n T r w = allZero n
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
      rfl
    · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
  calc
    unitaryEquiv (place (regEmb n T 0) U) (embedZeroAncillas n T ψ)
        = unitaryEquiv (place (regEmb n T 0) U)
            (embedZeroAncillas n T (∑ x, ψ.ofLp x • ket x)) := by
            rw [sum_smul_ket]
    _ = ∑ x : BooleanState n, ψ.ofLp x •
          unitaryEquiv (place (regEmb n T 0) U) (ket (initBasis n T x)) := by
            simp only [map_sum, map_smul, embedZeroAncillas_ket]
    _ = ∑ x : BooleanState n, ψ.ofLp x • embedZeroAncillas n T (unitaryEquiv U (ket x)) := by
            simp_rw [hket]
    _ = embedZeroAncillas n T (unitaryEquiv U (∑ x, ψ.ofLp x • ket x)) := by
            simp only [map_sum, map_smul]
    _ = embedZeroAncillas n T (unitaryEquiv U ψ) := by
            rw [sum_smul_ket]

end WireLayout

section HadamardLayerSection

/-- Hadamard layer `H^{⊗ n}` on `n` qubits built from `Cslib.Quantum.hadamardCodes`
(`main.tex:139, 154, 160`). -/
noncomputable def hadamardCircuit (n : ℕ) : Circuit n :=
  Circuit.ofCodes n (hadamardCodes 0 n)

/-- Hadamard layer `H_0 = H^{⊗ n} ⊗ I^{⊗ Tn}` acting on register `0` of `(T + 1) * n` qubits
(`main.tex:139, 143, 154, 160`). -/
noncomputable def hadamardCircuit0 (n T : ℕ) : Circuit ((T + 1) * n) :=
  Circuit.ofCodes ((T + 1) * n) (hadamardCodes 0 n)

/-- `Circuit.matrix (Circuit.mapWires e C)` equals `place e (Circuit.matrix C)`. -/
theorem circuit_matrix_mapWires_eq_place {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    Circuit.matrix (Circuit.mapWires e C) = place e (Circuit.matrix C) := by
  apply Subtype.ext
  ext y x
  rw [Circuit.matrix_mapWires, place_apply]
  by_cases h : AgreeOff e y x
  · have h' : ∀ j, (¬∃ i, e i = j) → y j = x j := by
      intro j hj
      exact h j fun i hi ↦ hj ⟨i, hi⟩
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬∀ j, (¬∃ i, e i = j) → y j = x j := by
      intro hall
      apply h
      intro j hj
      exact hall j fun ⟨i, hi⟩ ↦ hj i hi
    rw [ite_eq_right h, ite_eq_right h']

/-- Register-0 Hadamard layer matrix equals
`place (regEmb n T 0) (Circuit.matrix (hadamardCircuit n))`. -/
theorem hadamardCircuit0_matrix_eq_place (n T : ℕ) :
    Circuit.matrix (hadamardCircuit0 n T) =
      place (regEmb n T 0) (Circuit.matrix (hadamardCircuit n)) := by
  have hcodes : (hadamardCodes 0 n).map (GateCode.shift 0) = hadamardCodes 0 n := by
    induction hadamardCodes 0 n with
    | nil => rfl
    | cons g gs ih => simp [GateCode.shift_zero, ih]
  have hwf : ∀ g ∈ hadamardCodes 0 n, GateCode.WellFormed n g :=
    wellFormed_hadamardCodes (by omega)
  have hcirc : hadamardCircuit0 n T = (hadamardCircuit n).mapWires (regEmb n T 0) := by
    unfold hadamardCircuit0 hadamardCircuit
    conv_lhs => rw [← hcodes]
    have hshift := Circuit.ofCodes_map_shift (o := 0) (m := n) (N := (T + 1) * n)
      (by have : 1 ≤ T + 1 := Nat.succ_pos T; nlinarith) hwf
    simpa [regEmb, Nat.zero_mul] using hshift
  rw [hcirc, circuit_matrix_mapWires_eq_place]

private lemma hadamardCodes_matrix_apply {n m : ℕ} (hm : m ≤ n) (y x : Fin n → Bool) :
    (Circuit.matrix (Circuit.ofCodes n (hadamardCodes 0 m)) : Matrix _ _ ℂ) y x =
      if ∀ j : Fin n, m ≤ j.1 → y j = x j then
        ∏ i : Fin m,
          (if y ⟨i.1, by omega⟩ && x ⟨i.1, by omega⟩ then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  induction m generalizing y x with
  | zero =>
    simp only [hadamardCodes, List.range_zero, List.map_nil, Circuit.ofCodes, List.filterMap_nil,
      Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply, Nat.zero_le, forall_const,
      Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hyx : y = x
    · simp [hyx]
    · have hne : ¬∀ j : Fin n, y j = x j := fun h ↦ hyx (funext h)
      simp [hyx, hne]
  | succ m ih =>
    have hm' : m ≤ n := by omega
    have ht : m < n := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    have hprev : (List.range m).map (fun j ↦ ((true, 0 + j, []) : GateCode)) = hadamardCodes 0 m :=
      rfl
    rw [hprev]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? n (true, m, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes n [(true, 0 + m, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    rw [List.map_cons, List.map_nil, hC, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    let emb : Fin 1 ↪ Fin n := ⟨fun _ ↦ ⟨m, ht⟩, fun a b _ ↦ Subsingleton.elim a b⟩
    have hg_eq : g = ⟨1, Gate.hadamard, emb⟩ := by
      simp only [GateCode.toPlacedGate?, ht, ↓reduceDIte, Option.some.injEq] at hg
      rw [← hg]
      simp only [PlacedGate.mk.injEq, heq_eq_eq, true_and]
      ext i
      fin_cases i
      rfl
    have hg_apply (z : Fin n → Bool) :
        (g.matrix : Matrix _ _ ℂ) y z =
          if ∀ j : Fin n, j ≠ ⟨m, ht⟩ → y j = z j then
            (if y ⟨m, ht⟩ && z ⟨m, ht⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := by
      rw [hg_eq, PlacedGate.matrix_apply]
      dsimp only
      by_cases h : ∀ j : Fin n, j ≠ ⟨m, ht⟩ → y j = z j
      · have h' : ∀ j : Fin n, (¬∃ i : Fin 1, emb i = j) → y j = z j :=
          fun j hj ↦ h j fun heq ↦ hj ⟨0, heq.symm⟩
        rw [ite_eq_left h', ite_eq_left h, Gate.hadamard_apply]
        rfl
      · have h' : ¬∀ j : Fin n, (¬∃ i : Fin 1, emb i = j) → y j = z j :=
          fun hall ↦ h fun j hj ↦ hall j fun ⟨_, hi⟩ ↦ hj hi.symm
        rw [ite_eq_right h', ite_eq_right h]
    simp_rw [hg_apply, ih hm']
    let z₀ : Fin n → Bool := Function.update y ⟨m, ht⟩ (x ⟨m, ht⟩)
    rw [Finset.sum_eq_single z₀]
    · have hz₀_g : ∀ j : Fin n, j ≠ ⟨m, ht⟩ → y j = z₀ j := by
        intro j hj
        simp [z₀, Function.update_of_ne hj]
      have hz₀_m : z₀ ⟨m, ht⟩ = x ⟨m, ht⟩ := by simp [z₀]
      have hcond_iff :
          (∀ j : Fin n, m ≤ j.1 → z₀ j = x j) ↔ (∀ j : Fin n, m + 1 ≤ j.1 → y j = x j) := by
        constructor
        · intro h j hj
          have hjne : j ≠ ⟨m, ht⟩ := fun heq ↦ by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            omega
          have h1 := h j (by omega)
          rwa [show z₀ j = y j by simp [z₀, Function.update_of_ne hjne]] at h1
        · intro h j hj
          by_cases hjm : j.1 = m
          · have hjeq : j = ⟨m, ht⟩ := Fin.ext hjm
            rw [hjeq, hz₀_m]
          · have hjne : j ≠ ⟨m, ht⟩ := fun heq ↦ hjm (congrArg Fin.val heq)
            rw [show z₀ j = y j by simp [z₀, Function.update_of_ne hjne]]
            exact h j (by omega)
      rw [ite_eq_left hz₀_g, hz₀_m]
      by_cases htail : ∀ j : Fin n, m + 1 ≤ j.1 → y j = x j
      · rw [ite_eq_left (hcond_iff.mpr htail), ite_eq_left htail, Fin.prod_univ_castSucc, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hine : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨m, ht⟩ := fun heq ↦ by
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
        have hzi : z₀ ⟨i.1, by omega⟩ = y ⟨i.1, by omega⟩ := by
          simp [z₀, Function.update_of_ne hine]
        rw [hzi]
        rfl
      · rw [ite_eq_right (mt hcond_iff.mp htail), ite_eq_right htail, mul_zero]
    · intro z _ hzne
      by_cases h1 : ∀ j : Fin n, j ≠ ⟨m, ht⟩ → y j = z j
      · by_cases h2 : ∀ j : Fin n, m ≤ j.1 → z j = x j
        · exfalso
          apply hzne
          funext j
          by_cases hj : j = ⟨m, ht⟩
          · subst hj
            simp only [z₀, Function.update_self]
            exact h2 ⟨m, ht⟩ (le_refl m)
          · simp only [z₀, Function.update_of_ne hj]
            exact (h1 j hj).symm
        · simp [h2]
      · simp [h1]
    · intro hmem
      exact absurd (Finset.mem_univ z₀) hmem

/-- Exact Walsh-Hadamard matrix entry formula for `hadamardCircuit n`. -/
theorem hadamardCircuit_matrix_apply (n : ℕ) (y x : BooleanState n) :
    (Circuit.matrix (hadamardCircuit n) : Matrix _ _ ℂ) y x =
      ∏ i : Fin n, (if y i && x i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h := hadamardCodes_matrix_apply (n := n) (m := n) (le_refl n) y x
  have hvac : ∀ j : Fin n, n ≤ j.1 → y j = x j := fun j hj ↦ absurd hj (not_le_of_gt j.2)
  simpa [hadamardCircuit, hvac] using h

/-- `Circuit.matrix (hadamardCircuit n)` is Hermitian (`H^* = H`). -/
theorem hadamardCircuit_matrix_hermitian (n : ℕ) :
    ((Circuit.matrix (hadamardCircuit n)).1)ᴴ = (Circuit.matrix (hadamardCircuit n)).1 := by
  ext y x
  rw [Matrix.conjTranspose_apply, hadamardCircuit_matrix_apply, hadamardCircuit_matrix_apply]
  change (starRingEnd ℂ) (∏ i : Fin n, _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, Bool.and_comm]
  by_cases h : y i && x i <;> simp [h]

/-- `Circuit.matrix (hadamardCircuit n)` is involutive (`H^2 = I`). -/
theorem hadamardCircuit_matrix_mul_self (n : ℕ) :
    Circuit.matrix (hadamardCircuit n) * Circuit.matrix (hadamardCircuit n) = 1 := by
  apply Subtype.ext
  have hunit := Matrix.mem_unitaryGroup_iff'.mp (Circuit.matrix (hadamardCircuit n)).2
  change ((Circuit.matrix (hadamardCircuit n)).1)ᴴ * (Circuit.matrix (hadamardCircuit n)).1 = 1
    at hunit
  rw [hadamardCircuit_matrix_hermitian] at hunit
  exact hunit

private lemma sqrt_two_pow (n : ℕ) : Real.sqrt ((2 ^ n : ℕ) : ℝ) = Real.sqrt 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]
    norm_num

private lemma inv_sqrt_two_pow (n : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n =
      (((Real.sqrt (Fintype.card (BooleanState n)))⁻¹ : ℝ) : ℂ) := by
  have hcard : Fintype.card (BooleanState n) = 2 ^ n := card_booleanState n
  rw [hcard]
  have hreal : ((Real.sqrt 2)⁻¹ : ℝ) ^ n = (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ := by
    rw [inv_pow, sqrt_two_pow]
  simpa [Complex.ofReal_pow] using congrArg Complex.ofReal hreal

/-- `hadamardCircuit n` applied to `|0⟩_n` prepares `uniformState` (`main.tex:92, 139`). -/
theorem hadamardCircuit_eval_allZero (n : ℕ) :
    Circuit.eval (hadamardCircuit n) (ket (allZero n)) = uniformState := by
  ext y
  rw [Circuit.eval_ket_apply, hadamardCircuit_matrix_apply, uniformState_apply]
  simp only [allZero, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact inv_sqrt_two_pow n

/-- Register-0 Hadamard layer applied to `|0⟩_{(T+1)n}` prepares `|ψ⟩|0⟩^{⊗ T}`. -/
theorem hadamardCircuit0_eval_allZero (n T : ℕ) :
    Circuit.eval (hadamardCircuit0 n T) (ket (allZero ((T + 1) * n))) =
      embedZeroAncillas n T uniformState := by
  rw [← initBasis_allZero n T, ← embedZeroAncillas_ket n T (allZero n)]
  change unitaryEquiv (Circuit.matrix (hadamardCircuit0 n T))
    (embedZeroAncillas n T (ket (allZero n))) = _
  rw [hadamardCircuit0_matrix_eq_place, place_regEmb_zero_embedZeroAncillas]
  congr 1
  exact hadamardCircuit_eval_allZero n

/-- **Exact circuit identity for the diffusion operator** (`main.tex:143, 154-160`):
`H^{⊗ n} (-\hat{I}_0(φ)) H^{⊗ n} = diffusionOp φ = -I - (e^{iφ} - 1)|ψ⟩⟨ψ|`. -/
theorem hadamard_conj_negPhaseShiftZero_eq_diffusionOp (n : ℕ) (φ : ℝ) :
    Circuit.matrix (hadamardCircuit n) * negPhaseShiftZero (allZero n) φ *
        Circuit.matrix (hadamardCircuit n) =
      diffusionOp φ := by
  apply Subtype.ext
  set H : Matrix (BooleanState n) (BooleanState n) ℂ := (Circuit.matrix (hadamardCircuit n)).1
  have hHH : H * H = 1 := congrArg Subtype.val (hadamardCircuit_matrix_mul_self n)
  have hcol0 (y : BooleanState n) :
      H y (allZero n) = (((Real.sqrt (Fintype.card (BooleanState n)))⁻¹ : ℝ) : ℂ) := by
    dsimp only [H]
    rw [hadamardCircuit_matrix_apply]
    simp only [allZero, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact inv_sqrt_two_pow n
  have hrow0 (x : BooleanState n) :
      H (allZero n) x = (((Real.sqrt (Fintype.card (BooleanState n)))⁻¹ : ℝ) : ℂ) := by
    dsimp only [H]
    rw [hadamardCircuit_matrix_apply]
    simp only [allZero, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact inv_sqrt_two_pow n
  have hproj :
      H * Matrix.diagonal (fun x : BooleanState n ↦ if x = allZero n then (1 : ℂ) else 0) * H =
        uniformProjMatrix := by
    ext y x
    rw [Matrix.mul_apply, uniformProjMatrix_apply]
    have hmul_diag (k : BooleanState n) :
        (H * Matrix.diagonal (fun z : BooleanState n ↦ if z = allZero n then (1 : ℂ) else 0)) y k =
          if k = allZero n then H y (allZero n) else 0 := by
      rw [Matrix.mul_diagonal]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp_rw [hmul_diag]
    rw [Finset.sum_eq_single (allZero n)]
    · simp only [↓reduceIte, hcol0, hrow0]
      have hN : (0 : ℝ) < Fintype.card (BooleanState n) := Nat.cast_pos.mpr Fintype.card_pos
      have hreal :
          (Real.sqrt (Fintype.card (BooleanState n)))⁻¹ *
              (Real.sqrt (Fintype.card (BooleanState n)))⁻¹ =
            (Fintype.card (BooleanState n) : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hN.le]
      simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
        congrArg Complex.ofReal hreal
    · intro k _ hkne
      simp [hkne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [Submonoid.coe_mul, Submonoid.coe_mul, diffusionOp_coe]
  change H * (negPhaseShiftZero (allZero n) φ : Matrix _ _ ℂ) * H = _
  rw [negPhaseShiftZero_eq_neg_id_sub, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hHH, hproj]

end HadamardLayerSection

section ReversibleTimeEvolution

/-- One reversible Boolean-network transition step `k ↦ k + 1`: XORs `f` applied to register `k`
into register `k + 1` (`main.tex:137`). -/
def stepInvol {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) (k : Fin T)
    (w : Fin ((T + 1) * n) → Bool) : Fin ((T + 1) * n) → Bool :=
  packRegs n T fun r ↦
    if r = k.succ then
      fun j ↦ xor (readReg n T k.succ w j) (f (readReg n T k.castSucc w) j)
    else
      readReg n T r w

/-- Reading register `r` after `stepInvol f T k`. -/
theorem readReg_stepInvol {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) (k : Fin T)
    (w : Fin ((T + 1) * n) → Bool) (r : Fin (T + 1)) :
    readReg n T r (stepInvol f T k w) =
      if r = k.succ then
        fun j ↦ xor (readReg n T k.succ w j) (f (readReg n T k.castSucc w) j)
      else
        readReg n T r w :=
  readReg_packRegs n T _ r

/-- Each reversible step `stepInvol f T k` is an involution on `(T + 1) * n` bits. -/
theorem stepInvol_involutive {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) (k : Fin T) :
    Function.Involutive (stepInvol f T k) := by
  intro w
  rw [eq_iff_forall_readReg]
  intro r
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt (by simp [Fin.lt_def])
  rw [readReg_stepInvol]
  by_cases hr : r = k.succ
  · subst hr
    simp only [↓reduceIte, readReg_stepInvol, hne]
    funext j
    simp
  · simp [hr, readReg_stepInvol]

/-- Single-step reversible time-evolution unitary on `(T + 1) * n` qubits. -/
noncomputable def stepUnitary {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) (k : Fin T) :
    Matrix.unitaryGroup (Fin ((T + 1) * n) → Bool) ℂ :=
  Gate.ofInvolutive (stepInvol f T k) (stepInvol_involutive f T k)

/-- Action of `stepUnitary f T k` on a basis ket `|w⟩`. -/
theorem stepUnitary_ket {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) (k : Fin T)
    (w : Fin ((T + 1) * n) → Bool) :
    unitaryEquiv (stepUnitary f T k) (ket w) = ket (stepInvol f T k w) := by
  ext y
  rw [unitaryEquiv_apply, ket_apply]
  change ((Gate.ofInvolutive (stepInvol f T k) (stepInvol_involutive f T k) : Matrix _ _ ℂ) *ᵥ
    (ket w).ofLp) y = _
  simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Gate.ofInvolutive, Gate.ofPerm_apply,
    Function.Involutive.coe_toPerm]
  rfl

/-- Prefix of `m` reversible evolution steps (`m ≤ T`) on `(T + 1) * n` qubits. -/
noncomputable def timeEvolutionPrefix {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) :
    ∀ m : ℕ, m ≤ T → Matrix.unitaryGroup (Fin ((T + 1) * n) → Bool) ℂ
  | 0, _ => 1
  | m + 1, hm => stepUnitary f T ⟨m, hm⟩ * timeEvolutionPrefix f T m (Nat.le_of_succ_le hm)

/-- Reversible unitary time-evolution operator `\hat{T}_T` implementing `T` transitions of `f` on
`(T + 1) * n` qubits (`main.tex:137, 143, 149, 173`). -/
noncomputable def timeEvolution {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ) :
    Matrix.unitaryGroup (Fin ((T + 1) * n) → Bool) ℂ :=
  timeEvolutionPrefix f T T (le_refl T)

private lemma timeEvolutionPrefix_ket_initBasis {n : ℕ} (f : BooleanState n → BooleanState n)
    (T : ℕ) (x : BooleanState n) :
    ∀ (m : ℕ) (hm : m ≤ T),
      unitaryEquiv (timeEvolutionPrefix f T m hm) (ket (initBasis n T x)) =
        ket (packRegs n T fun r ↦ if r.1 ≤ m then f^[r.1] x else allZero n)
  | 0, _ => by
    rw [timeEvolutionPrefix, unitaryEquiv_one]
    congr 1
    rw [eq_iff_forall_readReg]
    intro r
    rw [readReg_packRegs]
    by_cases hr : r = 0
    · subst hr
      simp [readReg_zero_initBasis]
    · have hr0 : ¬(r.1 ≤ 0) := by
        intro hle
        exact hr (Fin.ext (Nat.eq_zero_of_le_zero hle))
      simp [readReg_ne_zero_initBasis n T x hr, hr0]
  | m + 1, hm => by
    rw [timeEvolutionPrefix, unitaryEquiv_mul,
      timeEvolutionPrefix_ket_initBasis f T x m (Nat.le_of_succ_le hm), stepUnitary_ket]
    congr 1
    rw [eq_iff_forall_readReg]
    intro r
    rw [readReg_stepInvol, readReg_packRegs]
    by_cases hr : r = (⟨m, hm⟩ : Fin T).succ
    · subst hr
      simp only [↓reduceIte, readReg_packRegs, Fin.val_succ, Fin.val_castSucc, le_refl,
        Nat.not_succ_le_self, allZero, Bool.false_xor]
      rw [Function.iterate_succ_apply']
    · simp only [hr, ↓reduceIte, readReg_packRegs]
      have hne : r.1 ≠ m + 1 := fun h ↦ hr (Fin.ext h)
      have hiff : r.1 ≤ m ↔ r.1 ≤ m + 1 := by omega
      simp [hiff]

/-- **Exact reversible Boolean-network evolution** (`main.tex:137, 149`): `\hat{T}_T` maps
`|x⟩|0⟩^{⊗ T}` to `|x⟩|f(x)⟩⋯|f^T(x)⟩`. -/
theorem timeEvolution_ket_initBasis {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (x : BooleanState n) :
    unitaryEquiv (timeEvolution f T) (ket (initBasis n T x)) = ket (trajectoryBasis f T x) := by
  rw [timeEvolution, timeEvolutionPrefix_ket_initBasis f T x T (le_refl T)]
  congr 1
  rw [eq_iff_forall_readReg]
  intro r
  have hr : r.1 ≤ T := Nat.le_of_lt_succ r.2
  simp [readReg_packRegs, readReg_trajectoryBasis, hr]

/-- Backpropagation `\hat{T}_T†` uncomputes `|x⟩|f(x)⟩⋯|f^T(x)⟩` back to `|x⟩|0⟩^{⊗ T}`
(`main.tex:153`). -/
theorem inv_timeEvolution_ket_trajectoryBasis {n : ℕ} (f : BooleanState n → BooleanState n)
    (T : ℕ) (x : BooleanState n) :
    unitaryEquiv (timeEvolution f T)⁻¹ (ket (trajectoryBasis f T x)) = ket (initBasis n T x) := by
  rw [← timeEvolution_ket_initBasis f T x, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]

/-- Preimage `{x | f^[T] x ∈ τ}` of target states `τ` under `T`-step evolution. -/
def preimageT {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) : Finset (BooleanState n) :=
  Finset.univ.filter fun x : BooleanState n ↦ f^[T] x ∈ τ

/-- Membership characterization for `preimageT f T τ`. -/
theorem mem_preimageT_iff {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) (x : BooleanState n) :
    x ∈ preimageT f T τ ↔ f^[T] x ∈ τ := by
  simp [preimageT]

/-- Step 1.2 backpropagated phase oracle `\hat{T}_T† (\hat{I}_c)_T \hat{T}_T` on `(T + 1) * n`
qubits (`main.tex:143, 149-153`). -/
noncomputable def backpropagatedOracle {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) (φ : ℝ) :
    Matrix.unitaryGroup (Fin ((T + 1) * n) → Bool) ℂ :=
  (timeEvolution f T)⁻¹ * place (regEmb n T (Fin.last T)) (phaseShiftNotMarked τ φ) *
    timeEvolution f T

/-- **Exact ancilla-uncomputing action of Step 1.2** (`main.tex:149-153`):
`\hat{T}_T† (\hat{I}_c)_T \hat{T}_T` applies phase `1` if `f^[T] x ∈ τ` and `e^{iφ}` otherwise,
restoring all `T` ancilla registers to `|0⟩_n`. -/
theorem backpropagatedOracle_ket_initBasis {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) (φ : ℝ) (x : BooleanState n) :
    unitaryEquiv (backpropagatedOracle f T τ φ) (ket (initBasis n T x)) =
      (if f^[T] x ∈ τ then 1 else Complex.exp (Complex.I * (φ : ℂ))) • ket (initBasis n T x) := by
  rw [backpropagatedOracle, unitaryEquiv_mul, unitaryEquiv_mul, timeEvolution_ket_initBasis]
  have hmid :
      unitaryEquiv (place (regEmb n T (Fin.last T)) (phaseShiftNotMarked τ φ))
          (ket (trajectoryBasis f T x)) =
        (if f^[T] x ∈ τ then 1 else Complex.exp (Complex.I * (φ : ℂ))) •
          ket (trajectoryBasis f T x) := by
    ext w
    rw [unitaryEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, place_apply, phaseShiftNotMarked_matrix_apply]
    change (if ∀ j, (¬∃ i, regEmb n T (Fin.last T) i = j) → w j = trajectoryBasis f T x j then
      if readReg n T (Fin.last T) w = readReg n T (Fin.last T) (trajectoryBasis f T x) then
        if readReg n T (Fin.last T) w ∈ τ then (1 : ℂ) else Complex.exp (Complex.I * (φ : ℂ))
      else 0 else 0) = _
    rw [readReg_last_trajectoryBasis]
    by_cases hw : w = trajectoryBasis f T x
    · subst hw
      have hagree : ∀ j, (¬∃ i, regEmb n T (Fin.last T) i = j) →
          trajectoryBasis f T x j = trajectoryBasis f T x j := fun _ _ ↦ rfl
      rw [ite_eq_left hagree, readReg_last_trajectoryBasis]
      simp
    · simp only [hw, ↓reduceIte]
      by_cases hagree : ∀ j, (¬∃ i, regEmb n T (Fin.last T) i = j) → w j = trajectoryBasis f T x j
      · rw [ite_eq_left hagree]
        by_cases hlast : readReg n T (Fin.last T) w = f^[T] x
        · exfalso
          apply hw
          funext j
          by_cases hj : ∃ i, regEmb n T (Fin.last T) i = j
          · rcases hj with ⟨i, rfl⟩
            have h1 := congrFun hlast i
            have h2 := congrFun (readReg_last_trajectoryBasis f T x) i
            exact h1.trans h2.symm
          · exact hagree j hj
        · exact ite_eq_right hlast
      · exact ite_eq_right hagree
  rw [hmid, map_smul, inv_timeEvolution_ket_trajectoryBasis]

/-- Action of `backpropagatedOracle` on the entire zero-ancilla subspace. -/
theorem backpropagatedOracle_embedZeroAncillas {n : ℕ} (f : BooleanState n → BooleanState n)
    (T : ℕ) (τ : Finset (BooleanState n)) (φ : ℝ) (ψ : Qubits n) :
    unitaryEquiv (backpropagatedOracle f T τ φ) (embedZeroAncillas n T ψ) =
      embedZeroAncillas n T (unitaryEquiv (phaseShiftNotMarked (preimageT f T τ) φ) ψ) := by
  calc
    unitaryEquiv (backpropagatedOracle f T τ φ) (embedZeroAncillas n T ψ)
        = unitaryEquiv (backpropagatedOracle f T τ φ)
            (embedZeroAncillas n T (∑ x, ψ.ofLp x • ket x)) := by
              rw [sum_smul_ket]
    _ = ∑ x : BooleanState n, ψ.ofLp x •
          unitaryEquiv (backpropagatedOracle f T τ φ) (ket (initBasis n T x)) := by
            simp only [map_sum, map_smul, embedZeroAncillas_ket]
    _ = ∑ x : BooleanState n, ψ.ofLp x •
          embedZeroAncillas n T
            (unitaryEquiv (phaseShiftNotMarked (preimageT f T τ) φ) (ket x)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [backpropagatedOracle_ket_initBasis, phaseShiftNotMarked_ket, map_smul,
              embedZeroAncillas_ket]
            simp only [mem_preimageT_iff]
    _ = embedZeroAncillas n T
          (unitaryEquiv (phaseShiftNotMarked (preimageT f T τ) φ) (∑ x, ψ.ofLp x • ket x)) := by
            simp only [map_sum, map_smul]
    _ = embedZeroAncillas n T (unitaryEquiv (phaseShiftNotMarked (preimageT f T τ) φ) ψ) := by
            rw [sum_smul_ket]

/-- **Full `(T + 1) * n`-qubit basin-suppression operator** (`main.tex:143`):
`\hat{S}_T(τ, φ) = H_0 (-\hat{I}_0(φ))_0 H_0 (\hat{T}_T† (\hat{I}_c(τ, φ))_T \hat{T}_T)`. -/
noncomputable def suppressionOp {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) (φ : ℝ) :
    Matrix.unitaryGroup (Fin ((T + 1) * n) → Bool) ℂ :=
  Circuit.matrix (hadamardCircuit0 n T) *
    place (regEmb n T 0) (negPhaseShiftZero (allZero n) φ) *
    Circuit.matrix (hadamardCircuit0 n T) *
    backpropagatedOracle f T τ φ

/-- **Single-step lifting theorem**: `\hat{S}_T(τ, φ)` preserves the zero-ancilla subspace and
acts on register `0` identically to `abstractSuppressionOp (preimageT f T τ) φ`. -/
theorem suppressionOp_embedZeroAncillas {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) (φ : ℝ) (ψ : Qubits n) :
    unitaryEquiv (suppressionOp f T τ φ) (embedZeroAncillas n T ψ) =
      embedZeroAncillas n T (unitaryEquiv (abstractSuppressionOp (preimageT f T τ) φ) ψ) := by
  have hdiff :
      Circuit.matrix (hadamardCircuit0 n T) *
          place (regEmb n T 0) (negPhaseShiftZero (allZero n) φ) *
          Circuit.matrix (hadamardCircuit0 n T) =
        place (regEmb n T 0) (diffusionOp φ) := by
    rw [hadamardCircuit0_matrix_eq_place, ← map_mul, ← map_mul,
      hadamard_conj_negPhaseShiftZero_eq_diffusionOp]
  rw [suppressionOp, unitaryEquiv_mul, hdiff, backpropagatedOracle_embedZeroAncillas,
    place_regEmb_zero_embedZeroAncillas, ← unitaryEquiv_mul, ← abstractSuppressionOp_eq_mul]

/-- **Iterated lifting theorem**: `k` iterations of the full `(T + 1) * n`-qubit operator
`\hat{S}_T(τ, φ)` preserve the zero-ancilla subspace and act identically to `k` iterations of
`abstractSuppressionOp (preimageT f T τ) φ` on register `0`. -/
theorem suppressionOp_pow_embedZeroAncillas {n : ℕ} (f : BooleanState n → BooleanState n) (T : ℕ)
    (τ : Finset (BooleanState n)) (φ : ℝ) (k : ℕ) (ψ : Qubits n) :
    unitaryEquiv (suppressionOp f T τ φ ^ k) (embedZeroAncillas n T ψ) =
      embedZeroAncillas n T
        (unitaryEquiv (abstractSuppressionOp (preimageT f T τ) φ ^ k) ψ) := by
  induction k with
  | zero =>
    simp [unitaryEquiv_one]
  | succ k ih =>
    rw [pow_succ', pow_succ', unitaryEquiv_mul, ih, suppressionOp_embedZeroAncillas,
      ← unitaryEquiv_mul]

end ReversibleTimeEvolution

end Papers.arxiv_2408_08814
