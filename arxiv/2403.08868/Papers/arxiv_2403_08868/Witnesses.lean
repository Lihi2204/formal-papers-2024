module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom O'Leary, Lewis W. Anderson, Dieter
   Jaksch, Martin Kiffner, "Partitioned Quantum Subspace Expansion", arXiv:2403.08868,
   https://arxiv.org/abs/2403.08868, DOI: https://doi.org/10.22331/q-2025-05-05-1726. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08868.ModelsAndRTE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Concrete intended-domain quantum witnesses demonstrating joint satisfiability and non-vacuity of
all main structures, predicates, and theorems across `QSE`, `PQSE`, `Reconstruction`, and
`ModelsAndRTE` on genuine interacting 2-qubit (`4`-dimensional) Heisenberg spin-ring and
2-orbital (`4`-dimensional) Jordan–Wigner fermionic systems.

## Main results

* `heisenberg_two_qubit_pqse_nonvacuity`: unconditional joint witness on the interacting 2-qubit
  disordered periodic Heisenberg spin ring (`J = 1/2`, `h = ![1, 0]`) with single-layer bit-flip
  initial state `|10⟩`, proving Hermiticity, `energyVariance = 4 > 0`, Hankel QSE matrices,
  nonempty positive-definite TQSE kept eigenspace at `τ = 1/10`, and a concrete 2-step PQSE chain
  `r = [2, 2]` with `O(ℛ) = 3` and `N_2 = 5`.
* `pqseRun_early_termination_nonvacuity`: concrete early-termination witness for `pqseRun` where
  the variance score increases for all `q ≥ 2`, returning `O(ℛ) = 1 < R = 4`.
* `fermionic_two_orbital_car_nonvacuity`: unconditional witness for `IsFermionicCAR` and nonzero
  symmetric `electronicStructureHam` on 2 spin orbitals (`4`-dimensional Fock space) via
  Jordan–Wigner operators.
* `rte_two_qubit_toeplitz_nonvacuity`: unconditional witness for unitary RTE evolution and
  Toeplitz RTE QSE matrices on the 2-qubit Heisenberg spin ring.
-/

public section

namespace Papers.arxiv_2403_08868

open scoped ComplexOrder InnerProductSpace Matrix
open PaperLib Cslib.Quantum Cslib.BitString

section QuantumWitnesses

/-- Concrete 2-qubit disordered periodic Heisenberg spin-ring Hamiltonian (`J = 1/2`,
`h = ![1, 0]`). -/
noncomputable def twoQubitHeisenbergHam : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  heisenbergRingHam 2 (1 / 2) ![1, 0]

/-- Concrete 2-qubit bit-flip initial reference state
`|10⟩ = heisenbergZeroCouplingInit ![1, 0]`. -/
noncomputable def twoQubitInitState : EuclideanSpace ℂ (Fin 2 → Bool) :=
  heisenbergZeroCouplingInit ![1, 0]

private lemma twoQubit_config_eq :
    heisenbergZeroCouplingConfig (![1, 0] : Fin 2 → ℝ) = ![true, false] := by
  ext i
  fin_cases i <;> norm_num [heisenbergZeroCouplingConfig_apply]

private lemma bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := rfl
private lemma bool_mul_eq_and (a b : Bool) : a * b = (a && b) := rfl
private lemma bool_zero_eq_false : (0 : Bool) = false := rfl

private lemma ringNext_fin2_zero : ringNext (0 : Fin 2) = 1 :=
  Fin.ext (by simp [ringNext_val])

private lemma ringNext_fin2_one : ringNext (1 : Fin 2) = 0 :=
  Fin.ext (by simp [ringNext_val])

private lemma twoQubit_H_apply_init :
    twoQubitHeisenbergHam.toEuclideanLin twoQubitInitState =
      (-2 : ℂ) • twoQubitInitState + (2 : ℂ) • EuclideanSpace.single ![false, true] 1 := by
  have hinit : twoQubitInitState = EuclideanSpace.single ![true, false] 1 := by
    rw [twoQubitInitState, heisenbergZeroCouplingInit_eq_single, twoQubit_config_eq]
  rw [hinit]
  ext x
  simp only [twoQubitHeisenbergHam, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, PiLp.single_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (![true, false] : Fin 2 → Bool)]
  · simp only [↓reduceIte, mul_one, heisenbergRingHam_apply, Fin.sum_univ_two, ringNext_fin2_zero,
      ringNext_fin2_one, Matrix.mul_apply, sitePauliX_apply, sitePauliY_apply, sitePauliZ_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx_cases :
        x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, false] ∨ x = ![true, true] := by
      cases hx0 : x 0 <;> cases hx1 : x 1
      · left; ext i; fin_cases i <;> simp [hx0, hx1]
      · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
      · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
      · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
    have hsum4 : ∀ f : (Fin 2 → Bool) → ℂ,
        ∑ w : Fin 2 → Bool, f w =
          f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
      intro f
      have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hw0 : w 0 <;> cases hw1 : w 1
        · left; ext i; fin_cases i <;> simp [hw0, hw1]
        · right; left; ext i; fin_cases i <;> simp [hw0, hw1]
        · right; right; left; ext i; fin_cases i <;> simp [hw0, hw1]
        · right; right; right; ext i; fin_cases i <;> simp [hw0, hw1]
      rw [huniv]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [funext_iff, Fin.forall_fin_two]
      · simp [funext_iff, Fin.forall_fin_two]
      · simp [funext_iff, Fin.forall_fin_two]
    have hsb0 : siteBit 2 0 = ![true, false] := by
      ext i
      fin_cases i <;> simp [siteBit_apply]
    have hsb1 : siteBit 2 1 = ![false, true] := by
      ext i
      fin_cases i <;> simp [siteBit_apply]
    simp only [hsum4, hsb0, hsb1]
    rcases hx_cases with rfl | rfl | rfl | rfl <;>
      (simp only [funext_iff, Fin.forall_fin_two, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, bool_add_eq_xor, signVal_false, signVal_true]
       norm_num [Complex.I_mul_I])
  · intro y _ hy
    simp [hy]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Unconditional non-degenerate joint-hypothesis witness** on the interacting 2-qubit disordered
periodic Heisenberg spin ring (`J = 1/2`, `h = ![1, 0]`, 4-dimensional Hilbert space) with
single-layer bit-flip initial state `|φ_0⟩ = |10⟩`:
simultaneously satisfies Hermiticity, `H ≠ 0`, `‖φ_0‖ = 1`, `energyVariance = 4 > 0`
(non-eigenstate), Hankel QSE matrices, nonempty positive-definite TQSE kept eigenspace at
`τ = 1/10`, and a nontrivial 2-step PQSE chain `r = [2, 2]` with `O(ℛ) = 3` and `N_2 = 5`. -/
theorem heisenberg_two_qubit_pqse_nonvacuity :
    let Hmat := twoQubitHeisenbergHam
    let H := Hmat.toEuclideanLin
    let φ₀ := twoQubitInitState
    let S3 := krylovQSEOverlapMatrix H φ₀ 3
    let H3 := krylovQSEHamMatrix H H φ₀ 3
    let s₁ : PQSEStep := ⟨2, by omega, ![1, (1 / 2 : ℂ)]⟩
    let s₂ : PQSEStep := ⟨2, by omega, ![1, -(1 / 4 : ℂ)]⟩
    Hmat.IsHermitian ∧ Hmat ≠ 0 ∧ ‖φ₀‖ = 1 ∧ φ₀ ≠ 0 ∧
      energyVariance H φ₀ = 4 ∧ 0 < energyVariance H φ₀ ∧
      IsHankel H3 ∧ IsHankel S3 ∧
      Nonempty (tqseKeptIndices (qseOverlapMatrix_isHermitian (krylovBasis H φ₀ 3)) (1 / 10)) ∧
      (tqseOverlapMatrix (qseOverlapMatrix_isHermitian (krylovBasis H φ₀ 3)) (1 / 10)).PosDef ∧
      partitionOrder [s₁.order, s₂.order] = 3 ∧
      innerCoeffCount [s₁.order, s₂.order] = 5 ∧
      (∃ ψ : Fin 3 → EuclideanSpace ℂ (Fin 2 → Bool),
        IsPQSEChain H φ₀ [s₁.order, s₂.order] ψ ∧
        ψ (Fin.last 2) = pqseState H φ₀ [s₁, s₂] ∧
        pqseState H φ₀ [s₁, s₂] ∈ krylovSubspace H φ₀ 3) := by
  intro Hmat H φ₀ S3 H3 s₁ s₂
  have hH_herm : Hmat.IsHermitian := heisenbergRingHam_isHermitian 2 (1 / 2) ![1, 0]
  have hH_sym : H.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_herm
  have hnorm : ‖φ₀‖ = 1 := heisenbergZeroCouplingInit_norm ![1, 0]
  have hφ₀_ne : φ₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hinit : φ₀ = EuclideanSpace.single ![true, false] 1 := by
    change twoQubitInitState = _
    rw [twoQubitInitState, heisenbergZeroCouplingInit_eq_single, twoQubit_config_eq]
  have hHφ : H φ₀ = (-2 : ℂ) • φ₀ + (2 : ℂ) • EuclideanSpace.single ![false, true] 1 :=
    twoQubit_H_apply_init
  have horth : ⟪φ₀, EuclideanSpace.single (![false, true] : Fin 2 → Bool) (1 : ℂ)⟫_ℂ = 0 := by
    rw [hinit, EuclideanSpace.inner_single_left]
    simp [funext_iff, Fin.forall_fin_two]
  have hnorm_e : ‖EuclideanSpace.single (![false, true] : Fin 2 → Bool) (1 : ℂ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 ![false, true]
  have hinner1 : ⟪φ₀, H φ₀⟫_ℂ = -2 := by
    rw [hHφ, inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero]
    have hself : ⟪φ₀, φ₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [hself, mul_one]
  have hHφ_norm_sq : ‖H φ₀‖ ^ 2 = 8 := by
    have hinner_sq : (⟪H φ₀, H φ₀⟫_ℂ).re = ‖H φ₀‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (H φ₀)
    rw [← hinner_sq, hHφ]
    have horth' : ⟪EuclideanSpace.single (![false, true] : Fin 2 → Bool) (1 : ℂ), φ₀⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    have hself1 : ⟪φ₀, φ₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have hself2 : ⟪EuclideanSpace.single (![false, true] : Fin 2 → Bool) (1 : ℂ),
        EuclideanSpace.single (![false, true] : Fin 2 → Bool) (1 : ℂ)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm_e]
      simp
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, horth, horth',
      hself1, hself2]
    norm_num
  have hH_ne : Hmat ≠ 0 := by
    intro h0
    have hzero : H φ₀ = 0 := by simp [H, h0]
    rw [hzero, norm_zero] at hHφ_norm_sq
    norm_num at hHφ_norm_sq
  have hvar : energyVariance H φ₀ = 4 := by
    have hH2 : (⟪φ₀, (H ^ 2) φ₀⟫_ℂ).re = 8 := by
      rw [sq, mul_apply_eq_comp, ← hH_sym φ₀ (H φ₀)]
      have h1 : (⟪H φ₀, H φ₀⟫_ℂ).re = ‖H φ₀‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (H φ₀)
      rw [h1, hHφ_norm_sq]
    rw [energyVariance_eq, hH2, ritzQuotient_eq, hinner1, hnorm]
    norm_num
  have hS_herm := qseOverlapMatrix_isHermitian (krylovBasis H φ₀ 3)
  have hS_nonempty : Nonempty (tqseKeptIndices hS_herm (1 / 10)) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hall : ∀ i : Fin 3, hS_herm.eigenvalues i ≤ 1 / 10 := by
      intro i
      by_contra hgt
      exact hempty.false ⟨i, lt_of_not_ge hgt⟩
    have htr_eq := hS_herm.trace_eq_sum_eigenvalues
    have htr_re : (qseOverlapMatrix (krylovBasis H φ₀ 3)).trace.re =
        ∑ i : Fin 3, hS_herm.eigenvalues i := by
      rw [htr_eq, Complex.re_sum]
      simp
    have htr_ge : 9 ≤ (qseOverlapMatrix (krylovBasis H φ₀ 3)).trace.re := by
      rw [Matrix.trace, Complex.re_sum, Fin.sum_univ_three]
      simp only [Matrix.diag_apply, qseOverlapMatrix_apply, krylovBasis_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, pow_zero, pow_one, one_apply_eq_self]
      have h0 : (⟪φ₀, φ₀⟫_ℂ).re = 1 := by
        have h1 : (⟪φ₀, φ₀⟫_ℂ).re = ‖φ₀‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) φ₀
        rw [h1, hnorm]
        norm_num
      have h1 : (⟪H φ₀, H φ₀⟫_ℂ).re = 8 := by
        have h2 : (⟪H φ₀, H φ₀⟫_ℂ).re = ‖H φ₀‖ ^ 2 := by
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (H φ₀)
        rw [h2, hHφ_norm_sq]
      have h2 : 0 ≤ (⟪(H ^ 2) φ₀, (H ^ 2) φ₀⟫_ℂ).re := by
        have h3 : (⟪(H ^ 2) φ₀, (H ^ 2) φ₀⟫_ℂ).re = ‖(H ^ 2) φ₀‖ ^ 2 := by
          simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ((H ^ 2) φ₀)
        rw [h3]
        exact sq_nonneg _
      linarith
    have htr_le : ∑ i : Fin 3, hS_herm.eigenvalues i ≤ 3 / 10 := by
      rw [Fin.sum_univ_three]
      linarith [hall 0, hall 1, hall 2]
    linarith
  let ψ1 := pqseState H φ₀ [s₁]
  let ψ2 := pqseState H φ₀ [s₁, s₂]
  let chain : Fin 3 → EuclideanSpace ℂ (Fin 2 → Bool) := ![φ₀, ψ1, ψ2]
  have hchain : IsPQSEChain H φ₀ [s₁.order, s₂.order] chain := by
    rw [isPQSEChain_iff]
    refine ⟨rfl, fun k ↦ ?_⟩
    fin_cases k
    · change ψ1 ∈ krylovSubspace H φ₀ s₁.order
      have hψ1 : ψ1 = pqseStepApply H φ₀ s₁ := by
        simpa [ψ1] using pqseState_concat H φ₀ [] s₁
      rw [hψ1]
      exact pqseStepApply_mem_krylovSubspace H φ₀ s₁
    · change ψ2 ∈ krylovSubspace H ψ1 s₂.order
      have hψ2 : ψ2 = pqseStepApply H ψ1 s₂ := by
        simpa [ψ2, ψ1] using pqseState_concat H φ₀ [s₁] s₂
      rw [hψ2]
      exact pqseStepApply_mem_krylovSubspace H ψ1 s₂
  have hord3 : partitionOrder [s₁.order, s₂.order] = 3 := by
    rw [partitionOrder_pair s₁.order_pos s₂.order_pos]
    rfl
  have hcount5 : innerCoeffCount [s₁.order, s₂.order] = 5 :=
    (innerCoeffCount_exceeds_two_mul_sub_two_at_budget (R := 3) (by omega) hord3).1
  have hmem3 : ψ2 ∈ krylovSubspace H φ₀ 3 := by
    have h := (pqse_krylovSubspace_le_of_order_le H
      (r := [s₁.order, s₂.order]) (R := 3)
      (fun x hx ↦ by simp only [s₁, s₂, List.mem_cons, List.not_mem_nil, or_false] at hx; omega)
      (le_of_eq hord3) hchain).2
    simpa [chain] using h
  refine ⟨hH_herm, hH_ne, hnorm, hφ₀_ne, hvar, by linarith,
    krylovQSEHamMatrix_self_isHankel hH_sym φ₀ 3,
    krylovQSEOverlapMatrix_self_isHankel hH_sym φ₀ 3,
    hS_nonempty, tqseOverlapMatrix_posDef hS_herm (by norm_num),
    hord3, hcount5, ⟨chain, hchain, rfl, hmem3⟩⟩

/-- Concrete early-termination witness for `pqseRun` (Sec. 2.2.1 & Sec. 3, Fig. 3):
when the variance score increases on all `q ∈ [2, 4]`, `pqseRun` terminates early at the first
check with `O(ℛ) = 1 < R = 4`, returning the initial state and its exact Ritz energy. -/
theorem pqseRun_early_termination_nonvacuity :
    let H := twoQubitHeisenbergHam.toEuclideanLin
    let φ₀ := twoQubitInitState
    let badState : EuclideanSpace ℂ (Fin 2 → Bool) := (2 : ℂ) • φ₀
    let solve : EuclideanSpace ℂ (Fin 2 → Bool) → ℕ → EuclideanSpace ℂ (Fin 2 → Bool) :=
      fun _ _ ↦ badState
    let score : EuclideanSpace ℂ (Fin 2 → Bool) → ℝ :=
      fun ψ ↦ if ψ = φ₀ then 1 else 5
    let out := pqseRun H solve score 4 φ₀
    out.state = φ₀ ∧ out.partitions = [] ∧ partitionOrder out.partitions < 4 ∧
      out.energy = ritzQuotient H φ₀ := by
  intro H φ₀ badState solve score out
  have hnorm : ‖φ₀‖ = 1 := heisenbergZeroCouplingInit_norm ![1, 0]
  have hne : badState ≠ φ₀ := by
    intro h
    have hnorm_bad : ‖badState‖ = 2 := by
      simp [badState, norm_smul, hnorm]
    rw [h, hnorm] at hnorm_bad
    norm_num at hnorm_bad
  have hscore_φ₀ : score φ₀ = 1 := by simp [score]
  have hscore_bad : score badState = 5 := by simp [score, hne]
  have hout : out = ⟨φ₀, ritzQuotient H φ₀, []⟩ :=
    pqseRun_early_stop H solve score (by omega) φ₀ fun q _ _ ↦ by
      simp only [solve, hscore_φ₀, hscore_bad]
      norm_num
  rw [hout]
  exact ⟨rfl, rfl, by simp, rfl⟩

/-- **Unconditional non-degenerate witness for fermionic CAR and electronic structure Hamiltonians**
(Sec. 3, Eq. (14)): on 2 spin orbitals (`4`-dimensional Fock space), `jwAnnihilate 2` and
`jwCreate 2` satisfy `IsFermionicCAR`, are nonzero, and generate a nonzero symmetric
`electronicStructureHam`. -/
theorem fermionic_two_orbital_car_nonvacuity :
    let a := jwAnnihilate 2
    let adag := jwCreate 2
    let h1 : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = j then 1 else 0
    let h2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ _ _ ↦ 1
    let Helec := electronicStructureHam a adag h1 h2
    IsFermionicCAR a adag ∧ a 0 ≠ 0 ∧ adag 0 ≠ 0 ∧
      Helec.IsSymmetric ∧ Helec ≠ 0 := by
  intro a adag h1 h2 Helec
  have hcar := jw_isFermionicCAR 2
  have hadj := ((isFermionicCAR_iff a adag).mp hcar).1
  have hh1 : ∀ i j, h1 j i = star (h1 i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [h1]
    · simp [h1, hij, Ne.symm hij]
  have hh2 : ∀ i j k l, h2 l k j i = star (h2 i j k l) := by
    intro _ _ _ _
    simp [h2]
  have hsym := electronicStructureHam_isSymmetric hcar hh1 hh2
  let e10 : EuclideanSpace ℂ (Fin 2 → Bool) := EuclideanSpace.single ![true, false] 1
  let e00 : EuclideanSpace ℂ (Fin 2 → Bool) := EuclideanSpace.single ![false, false] 1
  have ha0_e10 : a 0 e10 = e00 := by
    change jwAnnihilate 2 0 (EuclideanSpace.single ![true, false] 1) = e00
    rw [jwAnnihilate_single]
    have hbit : (![true, false] : Fin 2 → Bool) 0 = true := rfl
    have hflip : (![true, false] : Fin 2 → Bool) + siteBit 2 0 = ![false, false] := by
      ext i
      fin_cases i <;> simp [Pi.add_apply, siteBit_apply, bool_add_eq_xor]
    have hdot : jwPrefix 2 0 ⬝ᵥ (![true, false] : Fin 2 → Bool) = false := by
      simp [dotProduct, jwPrefix_apply, bool_mul_eq_and]
    simp only [hbit, ↓reduceIte, hflip, hdot, signVal_false, Complex.ofReal_one, one_smul]
    rfl
  have hnorm_e00 : ‖e00‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 ![false, false]
  have ha0_ne : a 0 ≠ 0 := by
    intro h0
    have hzero : e00 = 0 := by rw [← ha0_e10, h0, LinearMap.zero_apply]
    rw [hzero, norm_zero] at hnorm_e00
    norm_num at hnorm_e00
  have hadag0_ne : adag 0 ≠ 0 := by
    intro h0
    have hinner := hadj 0 e00 e10
    rw [h0, LinearMap.zero_apply, inner_zero_left, ha0_e10] at hinner
    have hnorm1 : ⟪e00, e00⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm_e00]
      simp
    rw [hnorm1] at hinner
    norm_num at hinner
  have hHelec_ne : Helec ≠ 0 := by
    intro h0
    have hquad : ⟪e10, Helec e10⟫_ℂ = 0 := by rw [h0, LinearMap.zero_apply, inner_zero_right]
    have ha1_e10 : a 1 e10 = 0 := by
      change jwAnnihilate 2 1 (EuclideanSpace.single ![true, false] 1) = 0
      rw [jwAnnihilate_single]
      simp
    have ha_a_e10 : ∀ k l : Fin 2, (a k * a l) e10 = 0 := by
      intro k l
      rw [mul_apply_eq_comp]
      fin_cases l
      · change a k (a 0 e10) = 0
        rw [ha0_e10]
        change jwAnnihilate 2 k (EuclideanSpace.single ![false, false] 1) = 0
        rw [jwAnnihilate_single]
        fin_cases k <;> simp
      · change a k (a 1 e10) = 0
        rw [ha1_e10, map_zero]
    have hval : ⟪e10, Helec e10⟫_ℂ = 1 := by
      change ⟪e10, electronicStructureHam a adag h1 h2 e10⟫_ℂ = 1
      rw [electronicStructureHam_apply]
      simp only [inner_add_right, inner_smul_right, inner_sum]
      have h2_zero :
          ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            h2 i j k l * ⟪e10, (adag i * adag j * a k * a l) e10⟫_ℂ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        have hact : (adag i * adag j * a k * a l) e10 = 0 := by
          rw [mul_assoc (adag i * adag j), mul_apply_eq_comp, ha_a_e10 k l, map_zero]
        rw [hact, inner_zero_right, mul_zero]
      rw [h2_zero, mul_zero, add_zero]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, h1, ↓reduceIte, Fin.zero_ne_one, h10, one_mul,
        zero_mul, add_zero]
      rw [ha1_e10, map_zero, inner_zero_right, add_zero]
      have hsub : ⟪e10, adag 0 (a 0 e10)⟫_ℂ = ⟪a 0 e10, a 0 e10⟫_ℂ := by
        rw [← inner_conj_symm, hadj 0 (a 0 e10) e10, inner_conj_symm]
      rw [hsub, ha0_e10, inner_self_eq_norm_sq_to_K, hnorm_e00]
      simp
    rw [hval] at hquad
    norm_num at hquad
  exact ⟨hcar, ha0_ne, hadag0_ne, hsym, hHelec_ne⟩

/-- **Unconditional non-degenerate witness for RTE unitary evolution and Toeplitz QSE matrices**
(Appendix B, Eqs. (19)–(20)): on the 2-qubit Heisenberg spin ring at `dt = 1/2` and `R = 3`. -/
theorem rte_two_qubit_toeplitz_nonvacuity :
    let Hmat := twoQubitHeisenbergHam
    let φ₀ := twoQubitInitState
    rteOperator Hmat (1 / 2) ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ ∧
      (∃ a : Fin (3 + 3 - 1) → ℂ, Matrix.toeplitz a = rteQSEOverlapMatrix Hmat (1 / 2) φ₀ 3) ∧
      (∃ a : Fin (3 + 3 - 1) → ℂ, Matrix.toeplitz a = rteQSEHamMatrix Hmat (1 / 2) φ₀ 3) := by
  have hH : twoQubitHeisenbergHam.IsHermitian := heisenbergRingHam_isHermitian 2 (1 / 2) ![1, 0]
  exact ⟨rteOperator_mem_unitaryGroup hH (1 / 2),
    rteQSEOverlapMatrix_isToeplitz hH (1 / 2) twoQubitInitState (by omega),
    rteQSEHamMatrix_isToeplitz hH (1 / 2) twoQubitInitState (by omega)⟩

end QuantumWitnesses

end Papers.arxiv_2403_08868
