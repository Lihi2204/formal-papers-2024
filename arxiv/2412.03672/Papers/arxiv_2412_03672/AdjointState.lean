module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2412_03672.AdjointRecursion
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteLagrangian
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.PropagatorSensitivity
public import Papers.arxiv_2412_03672.RealRepresentation
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# State Stationarity of the Discrete-Time Lagrangian and Adjoint Equivalence

This module formalizes the first variation of the discrete-time TDHF optimal control Lagrangian
with respect to the state trajectory `P`, the equivalence between state stationarity `∇_P L = 0`
and the backward adjoint state recursion (over all complex variations or Hermitian variations), and
the constant-`H₀` specialization (Bhat, Bassi, and Isborn, 2024, Section 3.3). See
`Papers.arxiv_2412_03672.AdjointCounterexample` for the `2 × 2` density-dependent Hartree-Fock
counterexample separating the omitted-`∂H₀/∂P` recursion from genuine Lagrangian stationarity.

## Main declarations

* `Papers.arxiv_2412_03672.hasDerivAt_lagrangian_state`,
  `Papers.arxiv_2412_03672.hasDerivAt_lagrangian_state_hermitian`: first variation of
  `L(P + ε • δP, Λ, θ)` with respect to complex or Hermitian `δP` along Hermitian adjoint
  trajectories.
* `Papers.arxiv_2412_03672.state_stationarity_iff_repairedAdjointSeq`,
  `Papers.arxiv_2412_03672.hermitian_state_stationarity_iff_repairedAdjointSeq`: equivalence
  between state stationarity (over all variations or Hermitian variations) and
  `Λ = repairedAdjointSeq ...`.
* `Papers.arxiv_2412_03672.state_stationarity_iff_paperAdjointSeq_of_const_H0`: equivalence
  between state stationarity and `paperAdjointSeq` when `H₀` is constant (`∂H₀ / ∂P = 0`).
* `Papers.arxiv_2412_03672.twoLevelH0`,
  `Papers.arxiv_2412_03672.twoLevel_isHermitian_paperAdjointSeq`,
  `Papers.arxiv_2412_03672.twoLevel_state_stationarity_iff_paperAdjointSeq`: two-level
  benchmark instantiation.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section StateStationarity

variable {N M K : ℕ}

private theorem hasDerivAt_affine_real (c m : ℝ) : HasDerivAt (fun ε : ℝ ↦ c + ε * m) m 0 := by
  simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).mul_const m).add_const c

private theorem sum_shift_one_fin {α : Type*} [AddCommMonoid α] (K : ℕ) (f : ℕ → α) :
    (∑ k' : Fin K, if 0 < k'.1 then f (k'.1 - 1) else 0) =
      ∑ k : Fin K, if k.1 + 1 < K then f k.1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if 0 < j then f (j - 1) else 0),
    Fin.sum_univ_eq_sum_range (fun j ↦ if j + 1 < K then f j else 0)]
  cases K with
  | zero => simp
  | succ K' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, add_zero, Nat.add_lt_add_iff_right]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [ite_eq_left (Nat.succ_pos x), ite_eq_left (Finset.mem_range.mp hx)]
        rfl

private theorem sum_shift_two_fin {α : Type*} [AddCommMonoid α] (K : ℕ) (g : ℕ → α) :
    (∑ k' : Fin K, if 1 < k'.1 then g (k'.1 - 2) else 0) =
      ∑ k : Fin K, if k.1 + 2 < K then g k.1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if 1 < j then g (j - 2) else 0),
    Fin.sum_univ_eq_sum_range (fun j ↦ if j + 2 < K then g j else 0)]
  rcases K with _ | _ | K'
  · simp
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ,
      Finset.sum_range_succ, ite_eq_right (by omega : ¬ (K' + 1 + 2 < K' + 1 + 1)),
      ite_eq_right (by omega : ¬ (K' + 2 < K' + 1 + 1))]
    simp only [lt_irrefl, Nat.not_lt_of_gt Nat.zero_lt_one, ↓reduceIte, add_zero,
      Nat.add_lt_add_iff_right]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [ite_eq_left (by omega : 1 < x + 1 + 1), ite_eq_left (Finset.mem_range.mp hx),
        show x + 1 + 1 - 2 = x by omega]

private def stateSeqDeriv (δP : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 0
  | j + 1 => if hj : j < K then δP ⟨j, hj⟩ else 0

private theorem isHermitian_stateSeq (P0 : Matrix (Fin N) (Fin N) ℂ)
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) {m : ℕ} (hm : m < K) :
    (stateSeq P0 P m).IsHermitian := by
  cases m with
  | zero => simpa using hP0
  | succ j => rw [stateSeq_succ_of_lt P0 P (Nat.lt_of_succ_lt hm)]; exact hP _

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P Y : E) :
    HasDerivAt (fun ε : ℝ ↦ P + ε • Y) Y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add P

private theorem hasDerivAt_stateSeq (P0 : Matrix (Fin N) (Fin N) ℂ)
    (P δP : Fin K → Matrix (Fin N) (Fin N) ℂ) {m : ℕ} (hm : m < K) :
    HasDerivAt (fun ε : ℝ ↦ stateSeq P0 (P + ε • δP) m) (stateSeqDeriv δP m) 0 := by
  cases m with
  | zero => simp only [stateSeq_zero, stateSeqDeriv]; exact hasDerivAt_const 0 P0
  | succ j =>
      have hj : j < K := Nat.lt_of_succ_lt hm
      simp only [stateSeqDeriv, dite_eq_left hj]
      rw [show (fun ε : ℝ ↦ stateSeq P0 (P + ε • δP) (j + 1)) =
          fun ε : ℝ ↦ P ⟨j, hj⟩ + ε • δP ⟨j, hj⟩ by
        funext ε; rw [stateSeq_succ_of_lt P0 (P + ε • δP) hj, Pi.add_apply, Pi.smul_apply]]
      exact hasDerivAt_line (P ⟨j, hj⟩) (δP ⟨j, hj⟩)

private def mmutDZeta (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (P Λ δP : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (m : ℕ) : ℝ :=
  if hm : m + 1 < K then
    let km : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let km1 : Fin K := ⟨m + 1, hm⟩
    let Pseq := stateSeq P0 P
    let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
    (frobeniusInner ((2 * Complex.I * (dt : ℂ)) • rightContract (Λ km1 * U (m + 1) * Pseq m)
        (conjTensor4 (zetaMinus H0 H0Jac model dt (P km) θ)) -
      (2 * Complex.I * (dt : ℂ)) • rightContract (Pseq m * (U (m + 1))ᴴ * Λ km1)
        (conjTensor4 (zetaPlus H0 H0Jac model dt (P km) θ))) (δP km)).re
  else 0

private def mmutDProp (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (P Λ δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M)) (j : ℕ) : ℝ :=
  if hj : j + 2 < K then
    let U := mmutPropagator (totalHamiltonian H0 model θ) dt (stateSeq P0 P)
    (frobeniusInner ((U (j + 2))ᴴ * Λ ⟨j + 2, hj⟩ * U (j + 2)) (δP ⟨j, by omega⟩)).re
  else 0

private theorem hasDerivAt_mmutResidual_term_aux
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ) (P Λ δP : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hunit : ∀ m : ℕ, (hm : m + 1 < K) → (Λ ⟨m + 1, hm⟩).IsHermitian →
      let hm_lt : m < K := Nat.lt_of_succ_lt hm
      let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦ NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ
          (P ⟨m, hm_lt⟩ + ε • δP ⟨m, hm_lt⟩) (((m + 1 : ℕ) : ℝ) * dt))
      let U₀ := U 0
      let Q : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦ stateSeq P0 (P + ε • δP) m
      HasDerivAt (fun ε : ℝ ↦ (frobeniusInner (Λ ⟨m + 1, hm⟩) (U ε * Q ε * (U ε)ᴴ)).re)
        ((frobeniusInner (U₀ᴴ * Λ ⟨m + 1, hm⟩ * U₀) (stateSeqDeriv δP m)).re +
          (frobeniusInner
            ((2 * Complex.I * (dt : ℂ)) •
              rightContract (Λ ⟨m + 1, hm⟩ * U₀ * Q 0)
                (conjTensor4 (zetaMinus H0 H0Jac model dt (P ⟨m, hm_lt⟩) θ)) -
             (2 * Complex.I * (dt : ℂ)) •
              rightContract (Q 0 * U₀ᴴ * Λ ⟨m + 1, hm⟩)
                (conjTensor4 (zetaPlus H0 H0Jac model dt (P ⟨m, hm_lt⟩) θ)))
            (δP ⟨m, hm_lt⟩)).re) 0)
    (hcompat : ∀ m : ℕ, (hm : m + 1 < K) → (Λ ⟨m + 1, hm⟩).IsHermitian ∨
      (δP ⟨m, Nat.lt_of_succ_lt hm⟩ = 0 ∧ ∀ j : ℕ, ∀ hj_eq : m = j + 1, δP ⟨j, by omega⟩ = 0))
    (k' : Fin K) :
    HasDerivAt
      (fun ε : ℝ ↦ (frobeniusInner (Λ k') (mmutResidual H0 model dt P0 (P + ε • δP) θ k')).re)
      ((frobeniusInner (Λ k') (δP k')).re -
        ((if 0 < k'.1 then mmutDZeta H0 H0Jac model dt P0 P Λ δP θ (k'.1 - 1) else 0) +
         (if 1 < k'.1 then mmutDProp H0 model dt P0 P Λ δP θ (k'.1 - 2) else 0))) 0 := by
  let Pseq := stateSeq P0 P
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  obtain ⟨kval, hkval⟩ := k'
  cases kval with
  | zero =>
      simp only [lt_irrefl, ↓reduceIte, Nat.not_lt_zero, add_zero, sub_zero]
      have haff := hasDerivAt_affine_real
        (frobeniusInner (Λ ⟨0, hkval⟩) (P ⟨0, hkval⟩ - U 0 * P0 * (U 0)ᴴ)).re
        (frobeniusInner (Λ ⟨0, hkval⟩) (δP ⟨0, hkval⟩)).re
      refine haff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
      dsimp only
      rw [mmutResidual_def]
      dsimp only
      rw [mmutPropagator_zero, stateSeq_zero, Pi.add_apply, Pi.smul_apply,
        show NormedSpace.exp ((-Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ P0 0) =
          U 0 by simp [U, mmutPropagator_zero, Pseq],
        show P ⟨0, hkval⟩ + ε • δP ⟨0, hkval⟩ - U 0 * P0 * (U 0)ᴴ =
          (P ⟨0, hkval⟩ - U 0 * P0 * (U 0)ᴴ) + ε • δP ⟨0, hkval⟩ by abel,
        frobeniusInner_add_right, Complex.add_re, re_frobeniusInner_real_smul_right]
  | succ m =>
      have hm_lt : m < K := Nat.lt_of_succ_lt hkval
      simp only [Nat.succ_pos m, ↓reduceIte, Nat.add_sub_cancel]
      let U_eps : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦ NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) •
          totalHamiltonian H0 model θ (P ⟨m, hm_lt⟩ + ε • δP ⟨m, hm_lt⟩) (((m + 1 : ℕ) : ℝ) * dt))
      have haff := hasDerivAt_affine_real
        (frobeniusInner (Λ ⟨m + 1, hkval⟩) (P ⟨m + 1, hkval⟩)).re
        (frobeniusInner (Λ ⟨m + 1, hkval⟩) (δP ⟨m + 1, hkval⟩)).re
      have hsub : HasDerivAt (fun ε : ℝ ↦ (frobeniusInner (Λ ⟨m + 1, hkval⟩)
          (U_eps ε * stateSeq P0 (P + ε • δP) m * (U_eps ε)ᴴ)).re)
          (mmutDZeta H0 H0Jac model dt P0 P Λ δP θ m +
            if 1 < m + 1 then mmutDProp H0 model dt P0 P Λ δP θ (m + 1 - 2) else 0) 0 := by
        rcases hcompat m hkval with hΛm1 | ⟨hzm, hzj⟩
        · refine (hunit m hkval hΛm1).congr_deriv ?_
          dsimp only
          rw [show NormedSpace.exp ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ
              (P ⟨m, hm_lt⟩ + (0 : ℝ) • δP ⟨m, hm_lt⟩) (((m + 1 : ℕ) : ℝ) * dt)) = U (m + 1) by
              simp [U, mmutPropagator_succ, Pseq, stateSeq_succ_of_lt P0 P hm_lt],
            show stateSeq P0 (P + (0 : ℝ) • δP) m = Pseq m by simp [Pseq],
            mmutDZeta, dite_eq_left hkval, add_comm]
          congr 1
          cases m with
          | zero => simp [stateSeqDeriv]
          | succ j =>
              have hj2 : j + 1 + 1 - 2 + 2 < K := by omega
              have hjK : j < K := by omega
              have hidx1 : (⟨j + 1 + 1 - 2 + 2, hj2⟩ : Fin K) = ⟨j + 1 + 1, hkval⟩ :=
                Fin.ext (by dsimp; omega)
              have hidx2 : (⟨j + 1 + 1 - 2, by omega⟩ : Fin K) = ⟨j, hjK⟩ :=
                Fin.ext (by dsimp; omega)
              rw [ite_eq_left (by omega : 1 < j + 1 + 1), mmutDProp, dite_eq_left hj2,
                stateSeqDeriv, dite_eq_left hjK, hidx1, hidx2,
                show j + 1 + 1 - 2 + 2 = j + 1 + 1 by omega]
        · refine ((hasDerivAt_const 0 (frobeniusInner (Λ ⟨m + 1, hkval⟩)
            (U_eps 0 * Pseq m * (U_eps 0)ᴴ)).re).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
          · dsimp only
            rw [show U_eps ε = U_eps 0 by
                dsimp only [U_eps]; rw [hzm, smul_zero, add_zero, smul_zero, add_zero],
              show stateSeq P0 (P + ε • δP) m = Pseq m by
                cases m with
                | zero => simp [Pseq]
                | succ j =>
                    have hjK : j < K := Nat.lt_of_succ_lt hm_lt
                    rw [stateSeq_succ_of_lt P0 (P + ε • δP) hjK, Pi.add_apply, Pi.smul_apply,
                      hzj j rfl, smul_zero, add_zero]
                    exact (stateSeq_succ_of_lt P0 P hjK).symm]
          · rw [mmutDZeta, dite_eq_left hkval]
            dsimp only
            rw [show δP ⟨m, Nat.lt_of_succ_lt hkval⟩ = 0 from hzm, frobeniusInner_zero_right,
              Complex.zero_re, zero_add]
            split_ifs with h1lt
            · rw [mmutDProp]
              split_ifs with hj2
              · dsimp only
                rw [show (⟨m + 1 - 2, by omega⟩ : Fin K) = ⟨m - 1, by omega⟩ from
                  Fin.ext (by dsimp; omega), hzj (m - 1) (by omega), frobeniusInner_zero_right,
                  Complex.zero_re]
              · rfl
            · rfl
      refine (haff.sub hsub).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
      dsimp only
      rw [mmutResidual_def]
      dsimp only
      rw [Pi.sub_apply, mmutPropagator_succ, stateSeq_succ_of_lt P0 (P + ε • δP) hm_lt,
        Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, frobeniusInner_sub_right,
        Complex.sub_re, frobeniusInner_add_right, Complex.add_re,
        re_frobeniusInner_real_smul_right]

private theorem hasDerivAt_lagrangian_state_aux
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k)))
    (hunit : ∀ m : ℕ, (hm : m + 1 < K) → (Λ ⟨m + 1, hm⟩).IsHermitian →
      let hm_lt : m < K := Nat.lt_of_succ_lt hm
      let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦ NormedSpace.exp
        ((-2 * Complex.I * (dt : ℂ)) • totalHamiltonian H0 model θ
          (P ⟨m, hm_lt⟩ + ε • δP ⟨m, hm_lt⟩) (((m + 1 : ℕ) : ℝ) * dt))
      let U₀ := U 0
      let Q : ℝ → Matrix (Fin N) (Fin N) ℂ := fun ε ↦ stateSeq P0 (P + ε • δP) m
      HasDerivAt (fun ε : ℝ ↦ (frobeniusInner (Λ ⟨m + 1, hm⟩) (U ε * Q ε * (U ε)ᴴ)).re)
        ((frobeniusInner (U₀ᴴ * Λ ⟨m + 1, hm⟩ * U₀) (stateSeqDeriv δP m)).re +
          (frobeniusInner
            ((2 * Complex.I * (dt : ℂ)) •
              rightContract (Λ ⟨m + 1, hm⟩ * U₀ * Q 0)
                (conjTensor4 (zetaMinus H0 H0Jac model dt (P ⟨m, hm_lt⟩) θ)) -
             (2 * Complex.I * (dt : ℂ)) •
              rightContract (Q 0 * U₀ᴴ * Λ ⟨m + 1, hm⟩)
                (conjTensor4 (zetaPlus H0 H0Jac model dt (P ⟨m, hm_lt⟩) θ)))
            (δP ⟨m, hm_lt⟩)).re) 0)
    (hcompat : ∀ m : ℕ, (hm : m + 1 < K) → (Λ ⟨m + 1, hm⟩).IsHermitian ∨
      (δP ⟨m, Nat.lt_of_succ_lt hm⟩ = 0 ∧ ∀ j : ℕ, ∀ hj_eq : m = j + 1, δP ⟨j, by omega⟩ = 0)) :
    HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ (P + ε • δP) Λ θ)
      (∑ k : Fin K, (frobeniusInner (lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k)
        (δP k)).re) 0 := by
  simp_rw [lagrangian_eq_sub_sum_residual]
  let dRun : ℕ → ℝ := fun m ↦ if hm : m < K then (frobeniusInner (rightContract
    (externalPotential model (P ⟨m, hm⟩) θ)
    (conjTensor4 (externalPotentialJac model (P ⟨m, hm⟩) θ))) (δP ⟨m, hm⟩)).re else 0
  have hrun_sum : HasDerivAt (fun ε : ℝ ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range K,
        ‖externalPotential model (stateSeq P0 (P + ε • δP) k) θ‖ ^ 2)
      (∑ k : Fin K, if k.1 + 1 < K then dRun k.1 else 0) 0 := by
    simp_rw [Finset.mul_sum]
    refine (HasDerivAt.fun_sum fun k hk ↦ ?_).congr_deriv ((Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ if 0 < j then dRun (j - 1) else 0) (n := K)).symm ▸ sum_shift_one_fin K dRun)
    cases k with
    | zero => simp only [lt_irrefl, ↓reduceIte, stateSeq_zero]; exact hasDerivAt_const 0 _
    | succ m =>
        have hmK : m < K := Nat.lt_of_succ_lt (Finset.mem_range.mp hk)
        simp only [Nat.succ_pos m, ↓reduceIte, Nat.add_sub_cancel, dRun, dite_eq_left hmK]
        exact (hasDerivAt_half_norm_sq_externalPotential model (P ⟨m, hmK⟩) (δP ⟨m, hmK⟩) θ
          (hctrl ⟨m, hmK⟩)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by
            dsimp only; rw [stateSeq_succ_of_lt P0 (P + ε • δP) hmK, Pi.add_apply, Pi.smul_apply])
  have hfid : HasDerivAt (fun ε : ℝ ↦ (ρ / 2) * (fidelity (stateSeq P0 (P + ε • δP) K) PT) ^ 2)
      (∑ k : Fin K, if k.1 + 1 = K then
        (frobeniusInner (fidelityGrad (stateSeq P0 P K) PT ρ) (δP k)).re else 0) 0 := by
    cases K with
    | zero =>
        simp only [stateSeq_zero, Finset.univ_eq_empty, Finset.sum_empty]
        exact hasDerivAt_const 0 _
    | succ K' =>
        let kLast : Fin (K' + 1) := ⟨K', Nat.lt_succ_self K'⟩
        rw [Finset.sum_eq_single kLast (fun k _ hne ↦ ite_eq_right
            (fun h ↦ hne (Fin.ext (by simp [kLast]; omega))))
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ kLast))),
          ite_eq_left (by simp [kLast]), stateSeq_succ_of_lt P0 P (Nat.lt_succ_self K')]
        exact (hasDerivAt_fidelity_sq (hP kLast) hPT ρ (δP kLast)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun ε ↦ by
            dsimp only; rw [stateSeq_succ_of_lt P0 (P + ε • δP) (Nat.lt_succ_self K'),
              Pi.add_apply, Pi.smul_apply])
  have hres_sum : HasDerivAt (fun ε : ℝ ↦ ∑ k : Fin K,
        (frobeniusInner (Λ k) (mmutResidual H0 model dt P0 (P + ε • δP) θ k)).re)
      ((∑ k : Fin K, (frobeniusInner (Λ k) (δP k)).re) -
        ((∑ k : Fin K, if k.1 + 1 < K then mmutDZeta H0 H0Jac model dt P0 P Λ δP θ k.1 else 0) +
         (∑ k : Fin K, if k.1 + 2 < K then mmutDProp H0 model dt P0 P Λ δP θ k.1 else 0))) 0 := by
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_mmutResidual_term_aux H0Jac model dt P0 P Λ δP θ hunit hcompat k).congr_deriv ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_shift_one_fin K (mmutDZeta H0 H0Jac model dt P0 P Λ δP θ),
      sum_shift_two_fin K (mmutDProp H0 model dt P0 P Λ δP θ)]
  refine ((hrun_sum.sub hfid).sub hres_sum).congr_deriv ?_
  simp only [sub_eq_add_neg, neg_add, neg_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨kval, hkval⟩ := k
  rw [lagrangianStateGrad_def]
  dsimp only
  by_cases hk1 : kval + 1 = K
  · rw [ite_eq_left hk1, ite_eq_right (by omega : ¬ (kval + 1 < K)), ite_eq_left hk1,
      ite_eq_right (by omega : ¬ (kval + 1 < K)), ite_eq_right (by omega : ¬ (kval + 2 < K)),
      frobeniusInner_sub_left, frobeniusInner_neg_left, Complex.sub_re, Complex.neg_re]
    ring
  · have hk1_lt : kval + 1 < K := by omega
    rw [ite_eq_right hk1, ite_eq_right hk1, ite_eq_left hk1_lt, ite_eq_left hk1_lt]
    simp only [dRun, mmutDZeta, dite_eq_left hkval, dite_eq_left hk1_lt, adjointStep_def]
    rw [stateSeq_castSucc P0 P ⟨kval, hkval⟩, adjointSeq_succ_of_lt Λ hk1_lt]
    by_cases hk2 : kval + 2 < K
    · rw [ite_eq_left hk2, mmutDProp, dite_eq_left hk2, adjointSeq_succ_of_lt Λ hk2]
      simp only [frobeniusInner_sub_left, frobeniusInner_add_left, Complex.sub_re, Complex.add_re]
      ring
    · rw [ite_eq_right hk2, adjointSeq_def]
      dsimp only
      rw [dite_eq_right hk2]
      simp only [Matrix.mul_zero, Matrix.zero_mul, frobeniusInner_zero_left, Complex.zero_re,
        frobeniusInner_sub_left, frobeniusInner_add_left, Complex.sub_re, Complex.add_re]
      ring

private theorem isHermitian_stateSeq_zero (P0 : Matrix (Fin N) (Fin N) ℂ)
    (P δP : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) {m : ℕ} (hm : m < K) :
    (stateSeq P0 (P + (0 : ℝ) • δP) m).IsHermitian := by
  simpa using isHermitian_stateSeq P0 P hP0 hP hm

/-- First variation of `L(P + ε • δP, Λ, θ)` with respect to `δP` when `Λ` is Hermitian. -/
theorem hasDerivAt_lagrangian_state
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hPT : PT.IsHermitian) (hΛ : ∀ k : Fin K, (Λ k).IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac : ∀ k : Fin K, ∀ A Y : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian →
      (frobeniusInner A (fderiv ℝ H0 (P k) Y)).re =
        (frobeniusInner A (leftContract (H0Jac (P k)) Y)).re)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ (P + ε • δP) Λ θ)
      (∑ k : Fin K, (frobeniusInner (lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k)
        (δP k)).re) 0 :=
  hasDerivAt_lagrangian_state_aux H0Jac model dt P0 PT ρ P Λ δP θ hP hPT hctrl
    (fun m hm hΛm1 ↦ hasDerivAt_re_frobeniusInner_unitary_conj H0Jac model dt θ
      (P ⟨m, Nat.lt_of_succ_lt hm⟩) (δP ⟨m, Nat.lt_of_succ_lt hm⟩) (((m + 1 : ℕ) : ℝ) * dt)
      hΛm1 (isHermitian_stateSeq_zero P0 P δP hP0 hP (Nat.lt_of_succ_lt hm))
      (hasDerivAt_stateSeq P0 P δP (Nat.lt_of_succ_lt hm)) hH0_herm
      (hH0_diff ⟨m, Nat.lt_of_succ_lt hm⟩) (hH0_jac ⟨m, Nat.lt_of_succ_lt hm⟩)
      (hctrl ⟨m, Nat.lt_of_succ_lt hm⟩))
    fun m hm ↦ Or.inl (hΛ ⟨m + 1, hm⟩)

/-- Hermitian-variation first variation of `L(P + ε • δP, Λ, θ)` with respect to Hermitian `δP`
when `Λ` is Hermitian, requiring `H0` to preserve Hermiticity only on Hermitian inputs. -/
theorem hasDerivAt_lagrangian_state_hermitian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ δP : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hPT : PT.IsHermitian) (hΛ : ∀ k : Fin K, (Λ k).IsHermitian)
    (hδP : ∀ k : Fin K, (δP k).IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac : ∀ k : Fin K, ∀ A Y : Matrix (Fin N) (Fin N) ℂ,
      A.IsHermitian → Y.IsHermitian →
      (frobeniusInner A (fderiv ℝ H0 (P k) Y)).re =
        (frobeniusInner A (leftContract (H0Jac (P k)) Y)).re)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ (P + ε • δP) Λ θ)
      (∑ k : Fin K, (frobeniusInner (lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k)
        (δP k)).re) 0 :=
  hasDerivAt_lagrangian_state_aux H0Jac model dt P0 PT ρ P Λ δP θ hP hPT hctrl
    (fun m hm hΛm1 ↦ hasDerivAt_re_frobeniusInner_unitary_conj_hermitian H0Jac model dt θ
      (P ⟨m, Nat.lt_of_succ_lt hm⟩) (δP ⟨m, Nat.lt_of_succ_lt hm⟩) (((m + 1 : ℕ) : ℝ) * dt)
      hΛm1 (isHermitian_stateSeq_zero P0 P δP hP0 hP (Nat.lt_of_succ_lt hm))
      (hasDerivAt_stateSeq P0 P δP (Nat.lt_of_succ_lt hm))
      (hP ⟨m, Nat.lt_of_succ_lt hm⟩) (hδP ⟨m, Nat.lt_of_succ_lt hm⟩)
      hH0_herm (hH0_diff ⟨m, Nat.lt_of_succ_lt hm⟩) (hH0_jac ⟨m, Nat.lt_of_succ_lt hm⟩)
      (hctrl ⟨m, Nat.lt_of_succ_lt hm⟩))
    fun m hm ↦ Or.inl (hΛ ⟨m + 1, hm⟩)

private theorem hasDerivAt_lagrangian_state_single
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (k₀ : Fin K) (Y : Matrix (Fin N) (Fin N) ℂ)
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hΛ : ∀ k : Fin K, k₀.1 < k.1 → (Λ k).IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac : ∀ k : Fin K, ∀ A W : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian →
      (frobeniusInner A (fderiv ℝ H0 (P k) W)).re =
        (frobeniusInner A (leftContract (H0Jac (P k)) W)).re)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ
        (P + ε • (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ)) Λ θ)
      ((frobeniusInner (lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k₀) Y).re) 0 := by
  have hsingle : ∀ j : Fin K, j ≠ k₀ → (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) j = 0 :=
    fun j hj ↦ by simp [Pi.single_eq_of_ne hj]
  refine (hasDerivAt_lagrangian_state_aux H0Jac model dt P0 PT ρ P Λ
    (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) θ hP hPT hctrl
    (fun m hm hΛm1 ↦ hasDerivAt_re_frobeniusInner_unitary_conj H0Jac model dt θ
      (P ⟨m, Nat.lt_of_succ_lt hm⟩)
      ((Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) ⟨m, Nat.lt_of_succ_lt hm⟩)
      (((m + 1 : ℕ) : ℝ) * dt) hΛm1
      (isHermitian_stateSeq_zero P0 P _ hP0 hP (Nat.lt_of_succ_lt hm))
      (hasDerivAt_stateSeq P0 P (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ)
        (Nat.lt_of_succ_lt hm))
      hH0_herm (hH0_diff ⟨m, Nat.lt_of_succ_lt hm⟩) (hH0_jac ⟨m, Nat.lt_of_succ_lt hm⟩)
      (hctrl ⟨m, Nat.lt_of_succ_lt hm⟩))
    fun m hm ↦ by
      by_cases hk0 : k₀.1 < m + 1
      · exact Or.inl (hΛ ⟨m + 1, hm⟩ hk0)
      · exact Or.inr ⟨hsingle ⟨m, Nat.lt_of_succ_lt hm⟩ fun h ↦
            absurd (congrArg Fin.val h) (by dsimp; omega),
          fun j hj_eq ↦ hsingle ⟨j, by omega⟩ fun h ↦
            absurd (congrArg Fin.val h) (by dsimp; omega)⟩).congr_deriv ?_
  rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hsingle k hne])
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ k₀)))]
  simp

private theorem hasDerivAt_lagrangian_state_single_hermitian
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (k₀ : Fin K) (Y : Matrix (Fin N) (Fin N) ℂ)
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian) (hPT : PT.IsHermitian)
    (hΛ : ∀ k : Fin K, k₀.1 < k.1 → (Λ k).IsHermitian) (hY : Y.IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ W : Matrix (Fin N) (Fin N) ℂ,
      W.IsHermitian → fderiv ℝ H0 (P k) W = leftContract (H0Jac (P k)) W)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ
        (P + ε • (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ)) Λ θ)
      ((frobeniusInner (lagrangianStateGrad H0 H0Jac model dt P0 PT ρ P Λ θ k₀) Y).re) 0 := by
  have hsingle : ∀ j : Fin K, j ≠ k₀ → (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) j = 0 :=
    fun j hj ↦ by simp [Pi.single_eq_of_ne hj]
  have hsingle_herm : ∀ j : Fin K,
      ((Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) j).IsHermitian := by
    intro j
    by_cases hj : j = k₀
    · subst hj; simpa using hY
    · simp [hsingle j hj, Matrix.isHermitian_zero]
  refine (hasDerivAt_lagrangian_state_aux H0Jac model dt P0 PT ρ P Λ
    (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) θ hP hPT hctrl
    (fun m hm hΛm1 ↦ hasDerivAt_re_frobeniusInner_unitary_conj_hermitian H0Jac model dt θ
      (P ⟨m, Nat.lt_of_succ_lt hm⟩)
      ((Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ) ⟨m, Nat.lt_of_succ_lt hm⟩)
      (((m + 1 : ℕ) : ℝ) * dt) hΛm1
      (isHermitian_stateSeq_zero P0 P _ hP0 hP (Nat.lt_of_succ_lt hm))
      (hasDerivAt_stateSeq P0 P (Pi.single k₀ Y : Fin K → Matrix (Fin N) (Fin N) ℂ)
        (Nat.lt_of_succ_lt hm))
      (hP ⟨m, Nat.lt_of_succ_lt hm⟩) (hsingle_herm ⟨m, Nat.lt_of_succ_lt hm⟩)
      hH0_herm (hH0_diff ⟨m, Nat.lt_of_succ_lt hm⟩)
      (fun B W _ hW ↦ by rw [hH0_jac_herm ⟨m, Nat.lt_of_succ_lt hm⟩ W hW])
      (hctrl ⟨m, Nat.lt_of_succ_lt hm⟩))
    fun m hm ↦ by
      by_cases hk0 : k₀.1 < m + 1
      · exact Or.inl (hΛ ⟨m + 1, hm⟩ hk0)
      · exact Or.inr ⟨hsingle ⟨m, Nat.lt_of_succ_lt hm⟩ fun h ↦
            absurd (congrArg Fin.val h) (by dsimp; omega),
          fun j hj_eq ↦ hsingle ⟨j, by omega⟩ fun h ↦
            absurd (congrArg Fin.val h) (by dsimp; omega)⟩).congr_deriv ?_
  rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [hsingle k hne])
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ k₀)))]
  simp

/-- Equivalence between state stationarity of the Lagrangian and `Λ = repairedAdjointSeq ...`. -/
theorem state_stationarity_iff_repairedAdjointSeq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hPT : PT.IsHermitian) (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → fderiv ℝ H0 (P k) Y = leftContract (H0Jac (P k)) Y)
    (hH0_jac_re : ∀ k : Fin K, ∀ A Y : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian →
      (frobeniusInner A (fderiv ℝ H0 (P k) Y)).re =
        (frobeniusInner A (leftContract (H0Jac (P k)) Y)).re)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    (∀ δP : Fin K → Matrix (Fin N) (Fin N) ℂ,
        HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ (P + ε • δP) Λ θ) 0 0) ↔
      Λ = repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ := by
  have hrep_herm : ∀ k : Fin K, (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ k).IsHermitian :=
    isHermitian_repairedAdjointSeq_on_seq H0Jac model dt P0 PT ρ P θ hP0 hP hPT
      (fun Q _ ↦ hH0_herm Q) fun k _ Y hY ↦
        hH0_jac_herm k Y hY ▸ isHermitian_fderiv_of_isHermitian hH0_herm (hH0_diff k) Y
  exact ⟨fun hstat ↦ eq_repairedAdjointSeq_of_backward_grad H0 H0Jac model dt P0 PT ρ P Λ θ
      fun m hm hafter ↦ eq_zero_of_forall_re_frobeniusInner_eq_zero fun Y ↦
        (hasDerivAt_lagrangian_state_single H0Jac model dt P0 PT ρ P Λ θ ⟨m, hm⟩ Y hP0 hP hPT
          (fun k hk ↦ by rw [hafter k hk, ← repairedAdjointSeq_def]; exact hrep_herm k)
          hH0_herm hH0_diff hH0_jac_re hctrl).unique
          (hstat (Pi.single ⟨m, hm⟩ Y : Fin K → Matrix (Fin N) (Fin N) ℂ)),
    by rintro rfl δP
       simpa [(lagrangianStateGrad_eq_zero_iff H0 H0Jac model dt P0 PT ρ P
           (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ) θ).mpr rfl] using
         hasDerivAt_lagrangian_state H0Jac model dt P0 PT ρ P
           (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ) δP θ
           hP0 hP hPT hrep_herm hH0_herm hH0_diff hH0_jac_re hctrl⟩

/-- Equivalence between Hermitian state stationarity and `Λ = repairedAdjointSeq ...`, requiring
`H0` to preserve Hermiticity only on Hermitian inputs. -/
theorem hermitian_state_stationarity_iff_repairedAdjointSeq
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (H0Jac : Matrix (Fin N) (Fin N) ℂ → Tensor4 (Fin N)) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hPT : PT.IsHermitian) (hΛ : ∀ k : Fin K, (Λ k).IsHermitian)
    (hH0_herm : ∀ Q : Matrix (Fin N) (Fin N) ℂ, Q.IsHermitian → (H0 Q).IsHermitian)
    (hH0_diff : ∀ k : Fin K, DifferentiableAt ℝ H0 (P k))
    (hH0_jac_herm : ∀ k : Fin K, ∀ Y : Matrix (Fin N) (Fin N) ℂ,
      Y.IsHermitian → fderiv ℝ H0 (P k) Y = leftContract (H0Jac (P k)) Y)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    (∀ δP : Fin K → Matrix (Fin N) (Fin N) ℂ, (∀ k : Fin K, (δP k).IsHermitian) →
        HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ (P + ε • δP) Λ θ) 0 0) ↔
      Λ = repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ := by
  have hrep_herm : ∀ k : Fin K, (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ k).IsHermitian :=
    isHermitian_repairedAdjointSeq_on_seq H0Jac model dt P0 PT ρ P θ hP0 hP hPT hH0_herm
      fun k _ Y hY ↦ hH0_jac_herm k Y hY ▸
        isHermitian_fderiv_of_hermitian_preserving hH0_herm (hP k) (hH0_diff k) hY
  refine ⟨fun hstat ↦ (lagrangianStateGrad_eq_zero_iff H0 H0Jac model dt P0 PT ρ P Λ θ).mp fun k ↦
      eq_zero_of_isHermitian_of_forall_re_frobeniusInner_eq_zero (by
        rw [lagrangianStateGrad_def]
        by_cases hk1 : k.1 + 1 = K
        · rw [ite_eq_left hk1, show stateSeq P0 P K = P ⟨K - 1, by omega⟩ by
            conv_lhs => arg 3; rw [← Nat.sub_add_cancel (by omega : 1 ≤ K)]
            exact stateSeq_succ_of_lt P0 P (by omega)]
          exact (isHermitian_fidelityGrad (hP _) hPT ρ).neg.sub (hΛ k)
        · have hk1_lt : k.1 + 1 < K := by omega
          rw [ite_eq_right hk1]
          refine (isHermitian_adjointStep H0Jac model dt P0 P θ hk1_lt hP0 hP hH0_herm
            (fun Y hY ↦ hH0_jac_herm k Y hY ▸
              isHermitian_fderiv_of_hermitian_preserving hH0_herm (hP k) (hH0_diff k) hY)
            (by rw [adjointSeq_succ_of_lt Λ hk1_lt]; exact hΛ _)
            (by by_cases hk2 : k.1 + 2 < K
                · rw [adjointSeq_succ_of_lt Λ hk2]; exact hΛ _
                · rw [adjointSeq_def]; dsimp only; rw [dite_eq_right hk2]
                  exact Matrix.isHermitian_zero)).sub (hΛ k))
        fun Y hY ↦ (hasDerivAt_lagrangian_state_single_hermitian H0Jac model dt P0 PT ρ P Λ θ
          k Y hP0 hP hPT (fun j _ ↦ hΛ j) hY hH0_herm hH0_diff hH0_jac_herm hctrl).unique
          (hstat (Pi.single k Y : Fin K → Matrix (Fin N) (Fin N) ℂ) fun j ↦ by
            by_cases hj : j = k
            · subst hj; simpa using hY
            · simp [Pi.single_eq_of_ne hj, Matrix.isHermitian_zero]),
    by rintro rfl δP hδP
       simpa [(lagrangianStateGrad_eq_zero_iff H0 H0Jac model dt P0 PT ρ P
           (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ) θ).mpr rfl] using
         hasDerivAt_lagrangian_state_hermitian H0Jac model dt P0 PT ρ P
           (repairedAdjointSeq H0 H0Jac model dt P0 PT ρ P θ) δP θ
           hP0 hP hPT hrep_herm hδP hH0_herm hH0_diff
           (fun k A Y _ hY ↦ by rw [hH0_jac_herm k Y hY]) hctrl⟩

/-- Equivalence between state stationarity and `paperAdjointSeq` for constant `H₀`. -/
theorem state_stationarity_iff_paperAdjointSeq_of_const_H0
    (H0_const : Matrix (Fin N) (Fin N) ℂ) (model : DipoleControlModel N M)
    (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ) (ρ : ℝ)
    (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (θ : EuclideanSpace ℝ (Fin M))
    (hP0 : P0.IsHermitian) (hP : ∀ k : Fin K, (P k).IsHermitian)
    (hPT : PT.IsHermitian) (hH0 : H0_const.IsHermitian)
    (hctrl : ∀ k : Fin K, DifferentiableAt ℝ (fun p ↦ model.control p θ) (unvecEuclidean (P k))) :
    (∀ δP : Fin K → Matrix (Fin N) (Fin N) ℂ, HasDerivAt (fun ε : ℝ ↦ lagrangian
        (fun _ ↦ H0_const) model dt P0 PT K ρ (P + ε • δP) Λ θ) 0 0) ↔
      Λ = paperAdjointSeq (fun _ ↦ H0_const) model dt P0 PT ρ P θ :=
  paperAdjointSeq_def (fun _ ↦ H0_const) model dt P0 PT ρ P θ ▸
    state_stationarity_iff_repairedAdjointSeq 0 model dt P0 PT ρ P Λ θ
      hP0 hP hPT (fun _ ↦ hH0) (fun k ↦ differentiableAt_const H0_const)
      (fun k Y _ ↦ by simp [fderiv_const_apply, leftContract_zero_left])
      (fun k A Y _ ↦ by simp [fderiv_const_apply, leftContract_zero_left]) hctrl

end StateStationarity

section TwoLevelBenchmarkAdjoint

/-- Diagonal two-level field-free Hamiltonian `diag(1, -1)`. -/
def twoLevelH0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

/-- Unfolding lemma for `twoLevelH0`. -/
theorem twoLevelH0_def :
    twoLevelH0 = Matrix.diagonal ![1, -1] := by
  unfold twoLevelH0
  rfl

/-- `twoLevelH0` is Hermitian. -/
theorem isHermitian_twoLevelH0 : twoLevelH0.IsHermitian := by
  rw [twoLevelH0_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

/-- On the two-level benchmark, every entry of `paperAdjointSeq` is Hermitian. -/
theorem twoLevel_isHermitian_paperAdjointSeq (dt ρ : ℝ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ k : Fin 2, (P k).IsHermitian) (θ : EuclideanSpace ℝ (Fin 1)) :
    ∀ k : Fin 2, (paperAdjointSeq (fun _ ↦ twoLevelH0) twoLevelModel dt
        twoLevelP0 twoLevelPT ρ P θ k).IsHermitian :=
  isHermitian_paperAdjointSeq twoLevelModel dt twoLevelP0 twoLevelPT ρ P θ
    isHermitian_twoLevelP0 hP isHermitian_twoLevelPT fun _ _ ↦ isHermitian_twoLevelH0

/-- Joint non-vacuity witness for `state_stationarity_iff_paperAdjointSeq_of_const_H0`. -/
theorem twoLevel_state_stationarity_iff_paperAdjointSeq
    (dt ρ : ℝ) (P Λ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hP : ∀ k : Fin 2, (P k).IsHermitian) (θ : EuclideanSpace ℝ (Fin 1)) :
    (∀ δP : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ, HasDerivAt (fun ε : ℝ ↦
        lagrangian (fun _ ↦ twoLevelH0) twoLevelModel dt twoLevelP0 twoLevelPT 2 ρ (P + ε • δP)
          Λ θ) 0 0) ↔ Λ = paperAdjointSeq (fun _ ↦ twoLevelH0) twoLevelModel dt twoLevelP0
        twoLevelPT ρ P θ :=
  state_stationarity_iff_paperAdjointSeq_of_const_H0 twoLevelH0 twoLevelModel dt twoLevelP0
    twoLevelPT ρ P Λ θ isHermitian_twoLevelP0 hP isHermitian_twoLevelPT isHermitian_twoLevelH0
    fun k ↦ differentiableAt_twoLevelModel_control (unvecEuclidean (P k)) θ

end TwoLevelBenchmarkAdjoint

end Papers.arxiv_2412_03672
