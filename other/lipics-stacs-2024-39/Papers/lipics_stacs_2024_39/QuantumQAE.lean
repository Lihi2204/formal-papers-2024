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
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.lipics_stacs_2024_39.Defs

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.ClassicalSampling

/-!
# Quantum Amplitude Estimation, Coherent Oracle Compilation, and Majority Amplification

This module builds the reusable quantum circuit infrastructure behind **Lemma 21**:

* **Unitary constructors**: permutation, diagonal phase, Householder reflection, real positive
  state preparation (`prepRealUnitary`), controlled block unitaries, and inverse QFT
  (`invQftUnitary`).
* **BHMT Fejér kernel tail bound**: proves that inverse-QFT phase estimation on the 2D invariant
  subspace of `K` Grover iterates estimates `sin θ = √p` within `26 / K` with probability at
  least `13 / 14 ≥ 11 / 12`.
* **Generic unentangled QAE protocol** (`qaeProtocol`, `qaeProtocol_acceptProb`): compiles any
  controlled phase-kickback step sequence into an unentangled `QuantumProtocol`.
* **Reversible classical-protocol oracle** (`protocolToPhaseOracle`) and **sequential product
  majority amplification** (`quantumSeqMajority`, `publicCoinQuantum_seq_amplify`).
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Finset Complex Real

/-! ### Computational Basis and Generic Unitary Constructors -/

/-- Computational basis vector `|a⟩` in `EuclideanSpace ℂ α`. -/
@[expose] noncomputable def ketBasis {α : Type*} [DecidableEq α] (a : α) :
    EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun i ↦ if i = a then (1 : ℂ) else 0

theorem ketBasis_apply {α : Type*} [DecidableEq α] (a i : α) :
    (ketBasis a).ofLp i = if i = a then (1 : ℂ) else 0 := rfl

theorem norm_ketBasis {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    ‖ketBasis a‖ = 1 := by
  have hsq : ‖ketBasis a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [ketBasis_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a) h
  nlinarith [norm_nonneg (ketBasis a)]

theorem inner_ketBasis_left {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (ψ : EuclideanSpace ℂ α) :
    inner ℂ (ketBasis a) ψ = ψ.ofLp a := by
  simp [PiLp.inner_apply, ketBasis]

theorem inner_ketBasis_right {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (ψ : EuclideanSpace ℂ α) :
    inner ℂ ψ (ketBasis a) = star (ψ.ofLp a) := by
  simp [PiLp.inner_apply, ketBasis]

/-- Basis-equivalence linear isometry equivalence `EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β`. -/
@[expose] noncomputable def equivUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun ψ := WithLp.toLp 2 fun b ↦ ψ.ofLp (e.symm b)
  invFun φ := WithLp.toLp 2 fun a ↦ φ.ofLp (e a)
  left_inv ψ := by ext a; simp
  right_inv φ := by ext b; simp
  map_add' ψ₁ ψ₂ := by ext b; rfl
  map_smul' r ψ := by ext b; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun b ↦ ψ.ofLp (e.symm b))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_equiv e.symm (by simp) fun _ _ ↦ rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem equivUnitary_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ α) (b : β) :
    (equivUnitary e ψ).ofLp b = ψ.ofLp (e.symm b) := rfl

/-- Unitary permutation of computational basis states by `e : α ≃ α`. -/
@[expose] noncomputable def permUnitary {α : Type*} [Fintype α] (e : α ≃ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  equivUnitary e

@[simp] theorem permUnitary_apply {α : Type*} [Fintype α] (e : α ≃ α)
    (ψ : EuclideanSpace ℂ α) (a : α) :
    (permUnitary e ψ).ofLp a = ψ.ofLp (e.symm a) := rfl

/-- Diagonal phase unitary multiplying basis state `|i⟩` by `w i` with `‖w i‖ = 1`. -/
@[expose] noncomputable def phaseUnitary {α : Type*} [Fintype α] (w : α → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun ψ := WithLp.toLp 2 fun i ↦ w i * ψ.ofLp i
  invFun ψ := WithLp.toLp 2 fun i ↦ star (w i) * ψ.ofLp i
  left_inv ψ := by
    ext i
    have hmul : star (w i) * w i = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hw i]; norm_num
    change star (w i) * (w i * ψ.ofLp i) = ψ.ofLp i
    rw [← mul_assoc, hmul, one_mul]
  right_inv ψ := by
    ext i
    have hmul : w i * star (w i) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', hw i]; norm_num
    change w i * (star (w i) * ψ.ofLp i) = ψ.ofLp i
    rw [← mul_assoc, hmul, one_mul]
  map_add' ψ₁ ψ₂ := by ext i; simp [mul_add]
  map_smul' r ψ := by ext i; simp [smul_eq_mul]; ring
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ w i * ψ.ofLp i)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, hw i, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem phaseUnitary_apply {α : Type*} [Fintype α] (w : α → ℂ) (hw : ∀ i, ‖w i‖ = 1)
    (ψ : EuclideanSpace ℂ α) (i : α) :
    (phaseUnitary w hw ψ).ofLp i = w i * ψ.ofLp i := rfl

/-- Householder reflection unitary `ψ ↦ 2 ⟪u, ψ⟫ u - ψ` across a unit vector `u`. -/
@[expose] noncomputable def reflectionUnitary {α : Type*} [Fintype α]
    (u : EuclideanSpace ℂ α) (hu : ‖u‖ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun ψ := ((2 : ℂ) * inner ℂ u ψ) • u - ψ
  invFun ψ := ((2 : ℂ) * inner ℂ u ψ) • u - ψ
  left_inv ψ := by
    dsimp only
    have huu : inner ℂ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    have hin : inner ℂ u (((2 : ℂ) * inner ℂ u ψ) • u - ψ) = inner ℂ u ψ := by
      rw [inner_sub_right, inner_smul_right, huu]
      ring
    rw [hin]
    abel
  right_inv ψ := by
    dsimp only
    have huu : inner ℂ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    have hin : inner ℂ u (((2 : ℂ) * inner ℂ u ψ) • u - ψ) = inner ℂ u ψ := by
      rw [inner_sub_right, inner_smul_right, huu]
      ring
    rw [hin]
    abel
  map_add' ψ₁ ψ₂ := by
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' r ψ := by
    rw [inner_smul_right, RingHom.id_apply, mul_left_comm]
    module
  norm_map' ψ := by
    have hsq : ‖((2 : ℂ) * inner ℂ u ψ) • u - ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ) (((2 : ℂ) * inner ℂ u ψ) • u) ψ]
      have hn1 : ‖((2 : ℂ) * inner ℂ u ψ) • u‖ ^ 2 = 4 * ‖inner ℂ u ψ‖ ^ 2 := by
        rw [norm_smul, hu, mul_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow]
        norm_num
      have hin : RCLike.re (inner ℂ (((2 : ℂ) * inner ℂ u ψ) • u) ψ) = 2 * ‖inner ℂ u ψ‖ ^ 2 := by
        rw [inner_smul_left, starRingEnd_apply, star_mul, show star (2 : ℂ) = 2 by norm_num,
          show star (inner ℂ u ψ) * 2 * inner ℂ u ψ =
            2 * (star (inner ℂ u ψ) * inner ℂ u ψ) by ring]
        have hconj : star (inner ℂ u ψ) * inner ℂ u ψ = ((‖inner ℂ u ψ‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
        rw [hconj, show (2 : ℂ) * ((‖inner ℂ u ψ‖ ^ 2 : ℝ) : ℂ) =
          ((2 * ‖inner ℂ u ψ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, RCLike.re_eq_complex_re,
          Complex.ofReal_re]
      rw [hn1, hin]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unitary preparing any real-nonnegative-entry unit vector `u` from `ketBasis i₀`. -/
@[expose] noncomputable def prepRealUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) (u : EuclideanSpace ℂ α) (hu : ‖u‖ = 1)
    (_him : (u.ofLp i₀).im = 0) (hre : 0 ≤ (u.ofLp i₀).re) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  let e₀ := ketBasis i₀
  let w := u + e₀
  let hw_sq : ‖w‖ ^ 2 = 2 * (1 + (u.ofLp i₀).re) := by
    have hin : RCLike.re (inner ℂ u e₀) = (u.ofLp i₀).re := by
      rw [inner_ketBasis_right]; simp [RCLike.star_def]
    rw [norm_add_sq (𝕜 := ℂ) u e₀, hu, norm_ketBasis, hin]
    ring
  let hw_pos : 0 < ‖w‖ := by
    have h2 : 2 ≤ ‖w‖ ^ 2 := by rw [hw_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg w) (fun h ↦ by rw [← h] at h2; norm_num at h2)
  let v : EuclideanSpace ℂ α := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ hw_pos.ne']
  reflectionUnitary v hv

theorem prepRealUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) (u : EuclideanSpace ℂ α) (hu : ‖u‖ = 1)
    (him : (u.ofLp i₀).im = 0) (hre : 0 ≤ (u.ofLp i₀).re) :
    prepRealUnitary i₀ u hu him hre (ketBasis i₀) = u := by
  set e₀ := ketBasis i₀
  set w := u + e₀
  change ((2 : ℂ) * inner ℂ (((‖w‖⁻¹ : ℝ) : ℂ) • w) e₀) • (((‖w‖⁻¹ : ℝ) : ℂ) • w) - e₀ = u
  have hw_sq : ‖w‖ ^ 2 = 2 * (1 + (u.ofLp i₀).re) := by
    have hin : RCLike.re (inner ℂ u e₀) = (u.ofLp i₀).re := by
      rw [inner_ketBasis_right]; simp [RCLike.star_def]
    rw [norm_add_sq (𝕜 := ℂ) u e₀, hu, norm_ketBasis, hin]
    ring
  have hw_ne : ‖w‖ ≠ 0 := by
    have : 2 ≤ ‖w‖ ^ 2 := by rw [hw_sq]; linarith
    intro h0; rw [h0] at this; norm_num at this
  have hin_u : inner ℂ u e₀ = ((u.ofLp i₀).re : ℂ) := by
    rw [inner_ketBasis_right, RCLike.star_def, Complex.ext_iff]
    simp [him]
  have hin_w : inner ℂ w e₀ = ((1 + (u.ofLp i₀).re : ℝ) : ℂ) := by
    dsimp [w]
    rw [inner_add_left, hin_u, inner_self_eq_norm_sq_to_K, norm_ketBasis]
    push_cast; ring
  have hcoef : (2 : ℂ) * inner ℂ (((‖w‖⁻¹ : ℝ) : ℂ) • w) e₀ * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by
    rw [inner_smul_left, Complex.conj_ofReal, hin_w]
    have hcast : ((2 * (1 + (u.ofLp i₀).re) : ℝ) : ℂ) = (‖w‖ : ℂ) ^ 2 := by
      exact_mod_cast hw_sq.symm
    have hne_c : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
    calc (2 : ℂ) * (((‖w‖⁻¹ : ℝ) : ℂ) * ((1 + (u.ofLp i₀).re : ℝ) : ℂ)) * ((‖w‖⁻¹ : ℝ) : ℂ)
        = ((2 * (1 + (u.ofLp i₀).re) : ℝ) : ℂ) * ((‖w‖ : ℂ)⁻¹) ^ 2 := by push_cast; ring
      _ = (‖w‖ : ℂ) ^ 2 * ((‖w‖ : ℂ)⁻¹) ^ 2 := by rw [hcast]
      _ = 1 := by field_simp [hne_c]
  rw [smul_smul, hcoef, one_smul]
  dsimp [w]
  abel

/-- Controlled fiber unitary on `κ × α` applying `U k` on slice `k`. -/
@[expose] noncomputable def controlledFiberUnitary {κ α : Type*} [Fintype κ] [Fintype α]
    (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ (κ × α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ × α) where
  toFun ψ := WithLp.toLp 2 fun p ↦ (U p.1 (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2
  invFun ψ := WithLp.toLp 2 fun p ↦ ((U p.1).symm (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2
  left_inv ψ := by
    ext ⟨k, a⟩
    have h : (WithLp.toLp 2 fun a' ↦
        (U k (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (k, a''))).ofLp a') =
        U k (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (k, a'')) := rfl
    change ((U k).symm _).ofLp a = ψ.ofLp (k, a)
    rw [h, (U k).symm_apply_apply]
  right_inv ψ := by
    ext ⟨k, a⟩
    have h : (WithLp.toLp 2 fun a' ↦
        ((U k).symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (k, a''))).ofLp a') =
        (U k).symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (k, a'')) := rfl
    change (U k _).ofLp a = ψ.ofLp (k, a)
    rw [h, (U k).apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨k, a⟩
    have h : (WithLp.toLp 2 fun a' ↦ (ψ₁ + ψ₂).ofLp (k, a')) =
        (WithLp.toLp 2 fun a' ↦ ψ₁.ofLp (k, a')) + (WithLp.toLp 2 fun a' ↦ ψ₂.ofLp (k, a')) := rfl
    change (U k _).ofLp a = (U k _).ofLp a + (U k _).ofLp a
    rw [h, (U k).map_add]; rfl
  map_smul' r ψ := by
    ext ⟨k, a⟩
    have h : (WithLp.toLp 2 fun a' ↦ (r • ψ).ofLp (k, a')) =
        r • (WithLp.toLp 2 fun a' ↦ ψ.ofLp (k, a')) := rfl
    change (U k _).ofLp a = r * (U k _).ofLp a
    rw [h, (U k).map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : κ × α ↦
        (U p.1 (WithLp.toLp 2 fun a ↦ ψ.ofLp (p.1, a))).ofLp p.2)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have := congrArg (· ^ 2) ((U k).norm_map (WithLp.toLp 2 fun a ↦ ψ.ofLp (k, a)))
      simpa only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem controlledFiberUnitary_apply {κ α : Type*} [Fintype κ] [Fintype α]
    (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (ψ : EuclideanSpace ℂ (κ × α)) (k : κ) (a : α) :
    (controlledFiberUnitary U ψ).ofLp (k, a) =
      (U k (WithLp.toLp 2 fun a' ↦ ψ.ofLp (k, a'))).ofLp a := rfl

/-- Orthogonality of discrete Fourier modes on `Fin K`. -/
theorem sum_fourier_mode {K : ℕ} (hK : 0 < K) (m₁ m₂ : ℕ) (hm1 : m₁ < K) (hm2 : m₂ < K) :
    ∑ y : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (y.val : ℂ) / (K : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m₂ : ℂ) * (y.val : ℂ) / (K : ℂ)) =
      if m₁ = m₂ then (K : ℂ) else 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m₁ : ℂ) - m₂) / (K : ℂ))
  have hterm : ∀ y : Fin K,
      Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * (y.val : ℂ) / (K : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m₂ : ℂ) * (y.val : ℂ) / (K : ℂ)) =
      z ^ y.val := fun y ↦ by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j)]
  by_cases hmeq : m₁ = m₂
  · subst hmeq
    have hz1 : z = 1 := by simp [z]
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp [z] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨n, hn⟩ := hz1
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hre : ((m₁ : ℤ) - m₂ : ℤ) = n * (K : ℤ) := by
        have hc : ((m₁ : ℂ) - m₂) = (n : ℂ) * (K : ℂ) := by
          have hmul : (2 * Real.pi * Complex.I : ℂ) * (((m₁ : ℂ) - m₂) / K) =
              (n : ℂ) * (2 * Real.pi * Complex.I) := by
            calc (2 * Real.pi * Complex.I : ℂ) * (((m₁ : ℂ) - m₂) / K)
                = 2 * Real.pi * Complex.I * ((m₁ : ℂ) - m₂) / K := by ring
              _ = n * (2 * Real.pi * Complex.I) := hn
          have hdiv : ((m₁ : ℂ) - m₂) / K = (n : ℂ) := by
            exact mul_left_cancel₀ h2pi_ne (hmul.trans (by ring))
          exact (div_eq_iff hK_ne).mp hdiv
        have hc_re := congrArg Complex.re hc
        simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
          Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hc_re
        exact_mod_cast hc_re
      have hnat : ((m₁ : ℤ) - m₂).natAbs = n.natAbs * K := by
        have := congrArg Int.natAbs hre
        simpa [Int.natAbs_mul] using this
      have hlt : ((m₁ : ℤ) - m₂).natAbs < K := by
        rcases Int.natAbs_eq ((m₁ : ℤ) - m₂) with hpos | hneg <;> omega
      have hn0 : n.natAbs = 0 := by
        by_contra hnz
        have : K ≤ n.natAbs * K := Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero hnz)
        omega
      rw [hn0, zero_mul] at hnat
      omega
    have hzK : z ^ K = 1 := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have harg : (K : ℂ) * (2 * Real.pi * Complex.I * ((m₁ : ℂ) - m₂) / K) =
          (((m₁ : ℤ) - m₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hK_ne]
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hz_ne, hzK, sub_self, zero_div]
    simp [hmeq]

/-- Inverse Quantum Fourier Transform unitary on `Fin K` (`0 < K`). -/
@[expose] noncomputable def invQftUnitary (K : ℕ) (hK : 0 < K) :
    EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K) where
  toFun ψ := WithLp.toLp 2 fun y : Fin K ↦
    ((Real.sqrt K : ℂ)⁻¹) * ∑ k : Fin K,
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) * ψ.ofLp k
  invFun φ := WithLp.toLp 2 fun k : Fin K ↦
    ((Real.sqrt K : ℂ)⁻¹) * ∑ y : Fin K,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) * φ.ofLp y
  left_inv ψ := by
    ext k₀
    have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsq_K : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
      have : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hK_pos_r.le
      rw [← mul_inv, this]
    change (Real.sqrt K : ℂ)⁻¹ * ∑ y : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (k₀.val : ℂ) * (y.val : ℂ) / K) *
          ((Real.sqrt K : ℂ)⁻¹ * ∑ k : Fin K,
            Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              ψ.ofLp k) = ψ.ofLp k₀
    have hfactor : ∀ y : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (k₀.val : ℂ) * (y.val : ℂ) / K) *
          ((Real.sqrt K : ℂ)⁻¹ * ∑ k : Fin K,
            Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              ψ.ofLp k) =
        (Real.sqrt K : ℂ)⁻¹ * ∑ k : Fin K,
          Complex.exp (2 * Real.pi * Complex.I * (k₀.val : ℂ) * (y.val : ℂ) / K) *
            (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              ψ.ofLp k) := fun y ↦ by
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hfactor]
    rw [← Finset.mul_sum, ← mul_assoc, hsq_K]
    have hswap : (∑ y : Fin K, ∑ k : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (k₀.val : ℂ) * (y.val : ℂ) / K) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
            ψ.ofLp k)) =
        ∑ k : Fin K, if k₀.val = k.val then (K : ℂ) * ψ.ofLp k else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : ∀ y : Fin K,
          Complex.exp (2 * Real.pi * Complex.I * (k₀.val : ℂ) * (y.val : ℂ) / K) *
            (Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              ψ.ofLp k) =
            (Complex.exp (2 * Real.pi * Complex.I * (k₀.val : ℂ) * (y.val : ℂ) / K) *
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K)) *
                ψ.ofLp k := fun y ↦ by ring
      simp_rw [h1, ← Finset.sum_mul, sum_fourier_mode hK k₀.val k.val k₀.isLt k.isLt]
      split_ifs <;> simp
    rw [hswap, Finset.sum_eq_single k₀]
    · have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      simp [hK_ne]
    · intro k _ hne; simp [Fin.val_ne_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  right_inv φ := by
    ext y₀
    have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsq_K : (Real.sqrt K : ℂ)⁻¹ * (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
      have : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hK_pos_r.le
      rw [← mul_inv, this]
    change (Real.sqrt K : ℂ)⁻¹ * ∑ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y₀.val : ℂ) / K) *
          ((Real.sqrt K : ℂ)⁻¹ * ∑ y : Fin K,
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              φ.ofLp y) = φ.ofLp y₀
    have hfactor : ∀ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y₀.val : ℂ) / K) *
          ((Real.sqrt K : ℂ)⁻¹ * ∑ y : Fin K,
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              φ.ofLp y) =
        (Real.sqrt K : ℂ)⁻¹ * ∑ y : Fin K,
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y₀.val : ℂ) / K) *
            (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              φ.ofLp y) := fun k ↦ by
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hfactor]
    rw [← Finset.mul_sum, ← mul_assoc, hsq_K]
    have hswap : (∑ k : Fin K, ∑ y : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y₀.val : ℂ) / K) *
          (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
            φ.ofLp y)) =
        ∑ y : Fin K, if y.val = y₀.val then (K : ℂ) * φ.ofLp y else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have h1 : ∀ k : Fin K,
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y₀.val : ℂ) / K) *
            (Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              φ.ofLp y) =
            (Complex.exp (2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / K) *
              Complex.exp (-2 * Real.pi * Complex.I * (y₀.val : ℂ) * (k.val : ℂ) / K)) *
                φ.ofLp y := fun k ↦ by
        rw [← mul_assoc]; congr 1; rw [mul_comm (Complex.exp _)]
        congr 1 <;> (congr 1; ring)
      simp_rw [h1, ← Finset.sum_mul, sum_fourier_mode hK y.val y₀.val y.isLt y₀.isLt]
      split_ifs <;> simp
    rw [hswap, Finset.sum_eq_single y₀]
    · have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      simp [hK_ne]
    · intro y _ hne; simp [Fin.val_ne_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ y₀) h
  map_add' ψ₁ ψ₂ := by
    ext y
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ψ := by
    ext y
    simp only [RingHom.id_apply, smul_eq_mul, PiLp.smul_apply]
    change (Real.sqrt K : ℂ)⁻¹ * ∑ k : Fin K, _ * (r * ψ.ofLp k) =
      r * ((Real.sqrt K : ℂ)⁻¹ * ∑ k : Fin K, _ * ψ.ofLp k)
    simp_rw [mul_left_comm _ r, ← Finset.mul_sum]
    ring
  norm_map' ψ := by
    have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hnorm_c : ∀ a : ℂ, ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := fun a ↦ by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, RCLike.star_def, mul_comm]
    have hsq : ‖WithLp.toLp 2 (fun y : Fin K ↦ ((Real.sqrt K : ℂ)⁻¹) * ∑ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          ψ.ofLp k)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hc_eq : (∑ y : Fin K,
          ((‖((Real.sqrt K : ℂ)⁻¹) * ∑ k : Fin K,
            Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
              ψ.ofLp k‖ ^ 2 : ℝ) : ℂ)) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        have hsqrt_inv : star ((Real.sqrt K : ℂ)⁻¹) * (Real.sqrt K : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
          rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
          congr 1
          exact_mod_cast Real.mul_self_sqrt hK_pos_r.le
        have hterm : ∀ y : Fin K,
            ((‖((Real.sqrt K : ℂ)⁻¹) * ∑ k : Fin K,
              Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
                ψ.ofLp k‖ ^ 2 : ℝ) : ℂ) =
              (K : ℂ)⁻¹ *
                (star (∑ k₁ : Fin K,
                  Complex.exp (-2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) *
                    ψ.ofLp k₁) *
                  ∑ k₂ : Fin K,
                    Complex.exp (-2 * Real.pi * Complex.I * (k₂.val : ℂ) * (y.val : ℂ) / K) *
                      ψ.ofLp k₂) := fun y ↦ by
          rw [hnorm_c, star_mul]
          calc star (∑ k, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
                  ψ.ofLp k) * star ((Real.sqrt K : ℂ)⁻¹) *
                ((Real.sqrt K : ℂ)⁻¹ * ∑ k,
                  Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
                    ψ.ofLp k)
              = (star ((Real.sqrt K : ℂ)⁻¹) * (Real.sqrt K : ℂ)⁻¹) *
                  (star (∑ k₁,
                    Complex.exp (-2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) *
                      ψ.ofLp k₁) * ∑ k₂,
                    Complex.exp (-2 * Real.pi * Complex.I * (k₂.val : ℂ) * (y.val : ℂ) / K) *
                      ψ.ofLp k₂) := by ring
            _ = _ := by rw [hsqrt_inv]
        simp_rw [hterm, ← Finset.mul_sum]
        have hconj : ∀ (k₁ : Fin K) (y : Fin K),
            star (Complex.exp (-2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K)) =
              Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) :=
          fun k₁ y ↦ by
            rw [RCLike.star_def, ← Complex.exp_conj]
            congr 1
            simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        have hdouble :
            (∑ y : Fin K,
              star (∑ k₁ : Fin K,
                Complex.exp (-2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) *
                  ψ.ofLp k₁) *
                ∑ k₂ : Fin K,
                  Complex.exp (-2 * Real.pi * Complex.I * (k₂.val : ℂ) * (y.val : ℂ) / K) *
                    ψ.ofLp k₂) =
              ∑ k₁ : Fin K, ∑ k₂ : Fin K, star (ψ.ofLp k₁) * ψ.ofLp k₂ *
                ∑ y : Fin K,
                  Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) *
                  Complex.exp (-2 * Real.pi * Complex.I * (k₂.val : ℂ) * (y.val : ℂ) / K) := by
          simp_rw [star_sum, star_mul, hconj, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        rw [hdouble]
        have hmode : ∀ k₁ : Fin K,
            (∑ k₂ : Fin K, star (ψ.ofLp k₁) * ψ.ofLp k₂ *
              ∑ y : Fin K,
                Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) *
                Complex.exp (-2 * Real.pi * Complex.I * (k₂.val : ℂ) * (y.val : ℂ) / K)) =
              (K : ℂ) * ((‖ψ.ofLp k₁‖ ^ 2 : ℝ) : ℂ) := fun k₁ ↦ by
          have hterm' : ∀ k₂ : Fin K,
              star (ψ.ofLp k₁) * ψ.ofLp k₂ *
                ∑ y : Fin K,
                  Complex.exp (2 * Real.pi * Complex.I * (k₁.val : ℂ) * (y.val : ℂ) / K) *
                  Complex.exp (-2 * Real.pi * Complex.I * (k₂.val : ℂ) * (y.val : ℂ) / K) =
                if k₁.val = k₂.val then (K : ℂ) * (star (ψ.ofLp k₁) * ψ.ofLp k₂) else 0 :=
            fun k₂ ↦ by
              rw [sum_fourier_mode hK k₁.val k₂.val k₁.isLt k₂.isLt]
              split_ifs <;> simp [mul_comm]
          simp_rw [hterm']
          rw [Finset.sum_eq_single k₁]
          · simp only [↓reduceIte, ← hnorm_c]
          · intro k₂ _ hne; simp [Fin.val_ne_of_ne hne.symm]
          · intro h; exact absurd (Finset.mem_univ k₁) h
        simp_rw [hmode, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul,
          ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq]
      have hre := congrArg Complex.re hc_eq
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      rw [EuclideanSpace.norm_sq_eq]
      exact hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### BHMT Fejér Kernel and 2D-Subspace Tail Bound -/

theorem norm_exp_I_mul_sub_one (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖Complex.exp (Complex.I * t) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_self, Real.exp_zero, Complex.one_re,
      Complex.one_im, sub_zero, zero_add]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    rw [hcos, mul_pow, sq_abs]
    have hsc : Real.sin t * Real.sin t = 4 * Real.sin (t / 2) ^ 2 * Real.cos (t / 2) ^ 2 := by
      have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2)
        rwa [show 2 * (t / 2) = t by ring] at this
      rw [hsin]; ring
    rw [hsc]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Fejér kernel Fourier probability on `Fin K` centered at `x : ℝ`. -/
@[expose] noncomputable def fejerProb (K : ℕ) (x : ℝ) (y : Fin K) : ℝ :=
  ‖(K : ℂ)⁻¹ * ∑ k : Fin K,
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((x - y.val : ℝ) / K))‖ ^ 2

theorem fejerProb_nonneg (K : ℕ) (x : ℝ) (y : Fin K) : 0 ≤ fejerProb K x y :=
  sq_nonneg _

private noncomputable def etaShift (K : ℕ) (x : ℝ) (y : Fin K) : ℝ :=
  ((y.val : ℝ) - x) - (K : ℝ) * round (((y.val : ℝ) - x) / K)

private theorem abs_etaShift_le (K : ℕ) (hK : 0 < K) (x : ℝ) (y : Fin K) :
    |etaShift K x y| ≤ (K : ℝ) / 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr : |((y.val : ℝ) - x) / K - round (((y.val : ℝ) - x) / K)| ≤ 1 / 2 :=
    abs_sub_round _
  have hmul : |etaShift K x y| =
    (K : ℝ) * |((y.val : ℝ) - x) / K - round (((y.val : ℝ) - x) / K)| := by
    have heq : etaShift K x y =
        (K : ℝ) * (((y.val : ℝ) - x) / K - round (((y.val : ℝ) - x) / K)) := by
      dsimp [etaShift]; field_simp [hK_pos.ne']
    rw [heq, abs_mul, abs_of_pos hK_pos]
  rw [hmul]
  linarith [mul_le_mul_of_nonneg_left hr hK_pos.le]

private theorem fejerProb_le_inv_four_sq (K : ℕ) (hK : 0 < K) (x : ℝ) (y : Fin K)
    (hη : etaShift K x y ≠ 0) :
    fejerProb K x y ≤ 1 / (4 * etaShift K x y ^ 2) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_c : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  set η := etaShift K x y
  set m : ℤ := round (((y.val : ℝ) - x) / K)
  set α : ℝ := -2 * Real.pi * η / K
  have hterm : ∀ k : Fin K,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((x - y.val : ℝ) / K)) =
        (Complex.exp (Complex.I * α)) ^ k.val := fun k ↦ by
    have hxy : x - y.val = -(η + K * (m : ℝ)) := by dsimp [η, etaShift, m]; ring
    have hexp_int : Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ)) = 1 := by
      have : -2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) =
          ((-((k.val : ℤ) * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I _
    calc Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((x - y.val : ℝ) / K))
        = Complex.exp (Complex.I * (k.val : ℂ) * (α : ℂ) +
            (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ))) := by
          congr 1; dsimp [α]; rw [hxy]; push_cast; field_simp [hK_c]; ring
      _ = Complex.exp (Complex.I * (k.val : ℂ) * (α : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ)) := Complex.exp_add _ _
      _ = Complex.exp ((k.val : ℕ) * (Complex.I * α)) := by
          rw [hexp_int, mul_one]; congr 1; ring
      _ = (Complex.exp (Complex.I * α)) ^ k.val := Complex.exp_nat_mul _ _
  have hη_abs_le : |η| ≤ (K : ℝ) / 2 := abs_etaShift_le K hK x y
  have hη_abs_pos : 0 < |η| := abs_pos.mpr hη
  have hsin_lb : 4 * |η| / K ≤ ‖Complex.exp (Complex.I * α) - 1‖ := by
    rw [norm_exp_I_mul_sub_one]
    have hα2 : |α / 2| = Real.pi * |η| / K := by
      dsimp [α]
      rw [show (-2 * Real.pi * η / K) / 2 = -(Real.pi * η / K) by ring, abs_neg,
        abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hK_pos]
    have hle_pi2 : |α / 2| ≤ Real.pi / 2 := by
      rw [hα2, div_le_div_iff₀ hK_pos zero_lt_two]
      linarith [mul_le_mul_of_nonneg_left hη_abs_le Real.pi_pos.le]
    have hmul := Real.mul_le_sin (abs_nonneg (α / 2)) hle_pi2
    have hsin_abs : Real.sin |α / 2| = |Real.sin (α / 2)| := by
      rcases le_or_gt 0 (α / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [Real.pi_pos, abs_of_nonneg h ▸ hle_pi2]))]
      · have hle : -(α / 2) ≤ Real.pi := by linarith [Real.pi_pos, abs_of_neg h ▸ hle_pi2]
        have hs_nn : 0 ≤ -Real.sin (α / 2) := by
          simpa [Real.sin_neg] using Real.sin_nonneg_of_nonneg_of_le_pi (neg_pos.mpr h).le hle
        rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith : Real.sin (α / 2) ≤ 0)]
    rw [hsin_abs, hα2] at hmul
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 4 * |η| / K = 2 * (2 / Real.pi * (Real.pi * |η| / K)) := by
          field_simp [hpi_ne, hK_pos.ne']; ring
      _ ≤ 2 * |Real.sin (α / 2)| := mul_le_mul_of_nonneg_left hmul zero_le_two
  have hden_pos : 0 < ‖Complex.exp (Complex.I * α) - 1‖ := lt_of_lt_of_le (by positivity) hsin_lb
  have hz_ne : Complex.exp (Complex.I * α) ≠ 1 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hden_pos; exact lt_irrefl _ hden_pos
  have hsum_norm : ‖(K : ℂ)⁻¹ * ∑ k : Fin K,
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * ((x - y.val : ℝ) / K))‖ ≤
      1 / (2 * |η|) := by
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ (Complex.exp (Complex.I * α)) ^ j),
      geom_sum_eq hz_ne]
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    have hnum_le : ‖Complex.exp (Complex.I * α) ^ K - 1‖ ≤ 2 := by
      calc ‖Complex.exp (Complex.I * α) ^ K - 1‖
          ≤ ‖Complex.exp (Complex.I * α) ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by
          rw [norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow, norm_one]
        _ = 2 := by norm_num
    have hden_lb : 4 * |η| ≤ (K : ℝ) * ‖Complex.exp (Complex.I * α) - 1‖ := by
      have := mul_le_mul_of_nonneg_left hsin_lb hK_pos.le
      rwa [mul_div_cancel₀ _ hK_pos.ne'] at this
    calc (K : ℝ)⁻¹ * (‖Complex.exp (Complex.I * α) ^ K - 1‖ / ‖Complex.exp (Complex.I * α) - 1‖)
        = ‖Complex.exp (Complex.I * α) ^ K - 1‖ / ((K : ℝ) * ‖Complex.exp (Complex.I * α) -
          1‖) := by
          field_simp [hK_pos.ne', hden_pos.ne']
      _ ≤ 2 / (4 * |η|) := div_le_div₀ zero_le_two hnum_le (by positivity) hden_lb
      _ = 1 / (2 * |η|) := by ring
  dsimp [fejerProb]
  calc ‖_‖ ^ 2 ≤ (1 / (2 * |η|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_norm 2
    _ = 1 / (4 * η ^ 2) := by rw [div_pow, one_pow, mul_pow, sq_abs]; ring

private theorem card_floor_abs_etaShift_le (K : ℕ) (_hK : 0 < K) (x : ℝ) (j : ℕ) :
    #(univ.filter fun y : Fin K ↦ Nat.floor |etaShift K x y| = j) ≤ 2 := by
  let S_pos := univ.filter fun y : Fin K ↦ 0 ≤ etaShift K x y ∧ Nat.floor |etaShift K x y| = j
  let S_neg := univ.filter fun y : Fin K ↦ etaShift K x y < 0 ∧ Nat.floor |etaShift K x y| = j
  have hunion : (univ.filter fun y : Fin K ↦ Nat.floor |etaShift K x y| = j) = S_pos ∪ S_neg := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, S_pos, S_neg]
    exact ⟨fun h ↦ (le_or_gt 0 (etaShift K x y)).imp (fun h0 ↦ ⟨h0, h⟩) (fun h0 ↦ ⟨h0, h⟩),
      fun h ↦ h.elim And.right And.right⟩
  have hpos_le : #S_pos ≤ 1 := by
    refine Finset.card_le_one.mpr fun y₁ hy1 y₂ hy2 ↦ ?_
    simp only [S_pos, mem_filter, mem_univ, true_and] at hy1 hy2
    have hη1 := Nat.floor_eq_iff (abs_nonneg _) |>.mp hy1.2
    have hη2 := Nat.floor_eq_iff (abs_nonneg _) |>.mp hy2.2
    rw [abs_of_nonneg hy1.1] at hη1
    rw [abs_of_nonneg hy2.1] at hη2
    have hdiff_lt : |etaShift K x y₁ - etaShift K x y₂| < 1 := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    have hint : etaShift K x y₁ - etaShift K x y₂ =
        (((y₁.val : ℤ) - y₂.val - (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
          round (((y₂.val : ℝ) - x) / K)) : ℤ) : ℝ) := by
      dsimp [etaShift]; push_cast; ring
    rw [hint] at hdiff_lt
    have hz : ((y₁.val : ℤ) - y₂.val - (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
        round (((y₂.val : ℝ) - x) / K))) = 0 := by
      have hlt1 : |((y₁.val : ℤ) - y₂.val - (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
          round (((y₂.val : ℝ) - x) / K)))| < 1 := by exact_mod_cast hdiff_lt
      rw [abs_lt] at hlt1
      omega
    have hmod : (y₁.val : ℤ) - y₂.val = (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
        round (((y₂.val : ℝ) - x) / K)) := by omega
    have hnat : ((y₁.val : ℤ) - y₂.val).natAbs =
        K * (round (((y₁.val : ℝ) - x) / K) - round (((y₂.val : ℝ) - x) / K)).natAbs := by
      have := congrArg Int.natAbs hmod
      simpa [Int.natAbs_mul] using this
    have hlt_K : ((y₁.val : ℤ) - y₂.val).natAbs < K := by
      have := y₁.isLt; have := y₂.isLt; omega
    have hr0 : (round (((y₁.val : ℝ) - x) / K) - round (((y₂.val : ℝ) - x) / K)).natAbs = 0 := by
      by_contra hnz
      have : K ≤ K * (round (((y₁.val : ℝ) - x) / K) -
          round (((y₂.val : ℝ) - x) / K)).natAbs :=
        Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero hnz)
      omega
    rw [hr0, mul_zero] at hnat
    exact Fin.ext (by omega)
  have hneg_le : #S_neg ≤ 1 := by
    refine Finset.card_le_one.mpr fun y₁ hy1 y₂ hy2 ↦ ?_
    simp only [S_neg, mem_filter, mem_univ, true_and] at hy1 hy2
    have hη1 := Nat.floor_eq_iff (abs_nonneg _) |>.mp hy1.2
    have hη2 := Nat.floor_eq_iff (abs_nonneg _) |>.mp hy2.2
    rw [abs_of_neg hy1.1] at hη1
    rw [abs_of_neg hy2.1] at hη2
    have hdiff_lt : |etaShift K x y₁ - etaShift K x y₂| < 1 := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    have hint : etaShift K x y₁ - etaShift K x y₂ =
        (((y₁.val : ℤ) - y₂.val - (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
          round (((y₂.val : ℝ) - x) / K)) : ℤ) : ℝ) := by
      dsimp [etaShift]; push_cast; ring
    rw [hint] at hdiff_lt
    have hz : ((y₁.val : ℤ) - y₂.val - (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
        round (((y₂.val : ℝ) - x) / K))) = 0 := by
      have hlt1 : |((y₁.val : ℤ) - y₂.val - (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
          round (((y₂.val : ℝ) - x) / K)))| < 1 := by exact_mod_cast hdiff_lt
      rw [abs_lt] at hlt1
      omega
    have hmod : (y₁.val : ℤ) - y₂.val = (K : ℤ) * (round (((y₁.val : ℝ) - x) / K) -
        round (((y₂.val : ℝ) - x) / K)) := by omega
    have hnat : ((y₁.val : ℤ) - y₂.val).natAbs =
        K * (round (((y₁.val : ℝ) - x) / K) - round (((y₂.val : ℝ) - x) / K)).natAbs := by
      have := congrArg Int.natAbs hmod
      simpa [Int.natAbs_mul] using this
    have hlt_K : ((y₁.val : ℤ) - y₂.val).natAbs < K := by
      have := y₁.isLt; have := y₂.isLt; omega
    have hr0 : (round (((y₁.val : ℝ) - x) / K) - round (((y₂.val : ℝ) - x) / K)).natAbs = 0 := by
      by_contra hnz
      have : K ≤ K * (round (((y₁.val : ℝ) - x) / K) -
          round (((y₂.val : ℝ) - x) / K)).natAbs :=
        Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero hnz)
      omega
    rw [hr0, mul_zero] at hnat
    exact Fin.ext (by omega)
  rw [hunion]
  exact (card_union_le S_pos S_neg).trans (by omega)

private theorem sum_fejerProb_tail_le (K : ℕ) (hK : 0 < K) (x : ℝ) :
    ∑ y ∈ univ.filter (fun y : Fin K ↦ (8 : ℝ) ≤ |etaShift K x y|), fejerProb K x y ≤ 1 / 14 := by
  let S_tail := univ.filter fun y : Fin K ↦ (8 : ℝ) ≤ |etaShift K x y|
  have hmem_Ico : ∀ y ∈ S_tail, Nat.floor |etaShift K x y| ∈ Finset.Ico 8 (K + 1) := by
    intro y hy
    have hge8 : (8 : ℝ) ≤ |etaShift K x y| := (mem_filter.mp hy).2
    have hleK : |etaShift K x y| ≤ (K : ℝ) / 2 := abs_etaShift_le K hK x y
    rw [Finset.mem_Ico]
    refine ⟨Nat.le_floor hge8, ?_⟩
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le (by linarith))
  have hpart : S_tail = (Finset.Ico 8 (K + 1)).biUnion
      (fun j ↦ univ.filter fun y : Fin K ↦ Nat.floor |etaShift K x y| = j) := by
    ext y
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, S_tail]
    refine ⟨fun h ↦ ⟨Nat.floor |etaShift K x y|, hmem_Ico y (mem_filter.mpr ⟨mem_univ _, h⟩), rfl⟩,
      ?_⟩
    rintro ⟨j, hj, hfl⟩
    rw [Finset.mem_Ico] at hj
    have hj8 : (8 : ℝ) ≤ j := by exact_mod_cast hj.1
    exact hj8.trans (hfl ▸ Nat.floor_le (abs_nonneg _))
  have hsum_part : ∑ y ∈ S_tail, fejerProb K x y =
      ∑ j ∈ Finset.Ico 8 (K + 1),
        ∑ y ∈ univ.filter (fun y : Fin K ↦ Nat.floor |etaShift K x y| = j), fejerProb K x y := by
    rw [hpart, Finset.sum_biUnion]
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hsum_part]
  have hslice_le : ∀ j ∈ Finset.Ico 8 (K + 1),
      ∑ y ∈ univ.filter (fun y : Fin K ↦ Nat.floor |etaShift K x y| = j), fejerProb K x y ≤
        (1 / 2 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      linarith
    have hterm_le : ∀ y ∈ univ.filter (fun y : Fin K ↦ Nat.floor |etaShift K x y| = j),
        fejerProb K x y ≤ (1 / 4 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
      intro y hy
      have hfl := (mem_filter.mp hy).2
      have hge_j : (j : ℝ) ≤ |etaShift K x y| := hfl ▸ Nat.floor_le (abs_nonneg _)
      have hη_ne : etaShift K x y ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hge_j; linarith
      have hfejer := fejerProb_le_inv_four_sq K hK x y hη_ne
      have hjj : (j : ℝ) * ((j : ℝ) - 1) ≤ etaShift K x y ^ 2 := by
        calc (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) * (j : ℝ) := by nlinarith
          _ ≤ |etaShift K x y| * |etaShift K x y| :=
            mul_le_mul hge_j hge_j (by positivity) (by positivity)
          _ = etaShift K x y ^ 2 := by rw [← sq, sq_abs]
      have hid : (1 / 4 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
        1 / (4 * ((j : ℝ) * ((j : ℝ) - 1))) := by
        field_simp [hj_pos.ne', hj1_pos.ne']; ring
      rw [hid]
      exact hfejer.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    have hcard_le := card_floor_abs_etaShift_le K hK x j
    calc ∑ y ∈ univ.filter (fun y : Fin K ↦ Nat.floor |etaShift K x y| = j), fejerProb K x y
        ≤ ∑ _y ∈ univ.filter (fun y : Fin K ↦ Nat.floor |etaShift K x y| = j),
            (1 / 4 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (#(univ.filter fun y : Fin K ↦ Nat.floor |etaShift K x y| = j) : ℝ) *
            ((1 / 4 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((1 / 4 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ))) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) ?_
          have : 1 / (j : ℝ) ≤ 1 / ((j : ℝ) - 1) :=
            div_le_div_of_nonneg_left zero_le_one hj1_pos (by linarith)
          linarith
      _ = (1 / 2 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by ring
  have htelesc : (∑ j ∈ Finset.Ico 8 (K + 1),
      (1 / ((j : ℝ) - 1) - 1 / (j : ℝ))) ≤ 1 / 7 := by
    by_cases h8 : 8 ≤ K
    · have hsum_tel : ∀ M : ℕ, 8 ≤ M →
          ∑ j ∈ Finset.Ico 8 (M + 1), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) =
            1 / 7 - 1 / (M : ℝ) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          rw [show Finset.Ico 8 (8 + 1) = {8} by decide, Finset.sum_singleton]
          norm_num
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top (by omega : 8 ≤ m + 1), ih]
          push_cast; ring
      rw [hsum_tel K h8]
      have : 0 ≤ 1 / (K : ℝ) := by positivity
      linarith
    · have hem : Finset.Ico 8 (K + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [hem, Finset.sum_empty]
      norm_num
  calc ∑ j ∈ Finset.Ico 8 (K + 1),
        ∑ y ∈ univ.filter (fun y : Fin K ↦ Nat.floor |etaShift K x y| = j), fejerProb K x y
      ≤ ∑ j ∈ Finset.Ico 8 (K + 1), (1 / 2 : ℝ) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) :=
        Finset.sum_le_sum hslice_le
    _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 8 (K + 1), (1 / ((j : ℝ) - 1) - 1 / (j : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * (1 / 7) := by linarith
    _ = 1 / 14 := by norm_num

/-! ### 2D Invariant Subspace Grover Iterate and Generic QAE Protocol -/

/-- Exact 2D-subspace rotation identity for `k` Grover steps starting from
`|ψ₀⟩ = cos θ |u₀⟩ + sin θ |u₁⟩`. -/
theorem grover_pow_2d_subspace {α : Type*} [Fintype α]
    (u₀ u₁ : EuclideanSpace ℂ α) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : inner ℂ u₀ u₁ = 0)
    (θ : ℝ) :
    let ψ₀ := (Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁
    let hψ₀ : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        rw [norm_add_sq (𝕜 := ℂ) _ _, norm_smul, norm_smul, hu₀, hu₁, inner_smul_left,
          inner_smul_right, horth, mul_zero, mul_zero, RCLike.zero_re, mul_zero, add_zero,
          mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
        exact Real.cos_sq_add_sin_sq θ
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    let O : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
      reflectionUnitary u₀ hu₀
    let S₀ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α := reflectionUnitary ψ₀ hψ₀
    ∀ k : ℕ, ((S₀.toLinearMap ∘ₗ O.toLinearMap) ^ k) ψ₀ =
      (Real.cos ((2 * k + 1 : ℕ) * θ) : ℂ) • u₀ + (Real.sin ((2 * k + 1 : ℕ) * θ) : ℂ) • u₁ := by
  intro ψ₀ hψ₀ O S₀ k
  have hu00 : inner ℂ u₀ u₀ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₀]; norm_num
  have hu11 : inner ℂ u₁ u₁ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu₁]; norm_num
  have hu10 : inner ℂ u₁ u₀ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hO0 : O u₀ = u₀ := by
    change ((2 : ℂ) * inner ℂ u₀ u₀) • u₀ - u₀ = u₀; rw [hu00]; module
  have hO1 : O u₁ = -u₁ := by
    change ((2 : ℂ) * inner ℂ u₀ u₁) • u₀ - u₁ = -u₁; rw [horth]; module
  have hS0 : ∀ φ : ℝ, S₀ ((Real.cos φ : ℂ) • u₀ + (Real.sin φ : ℂ) • u₁) =
      (Real.cos (2 * θ - φ) : ℂ) • u₀ + (Real.sin (2 * θ - φ) : ℂ) • u₁ := by
    intro φ
    have hin : inner ℂ ψ₀ ((Real.cos φ : ℂ) • u₀ + (Real.sin φ : ℂ) • u₁) =
        (Real.cos (θ - φ) : ℂ) := by
      change inner ℂ ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁)
        ((Real.cos φ : ℂ) • u₀ + (Real.sin φ : ℂ) • u₁) = _
      rw [inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, hu00,
        inner_smul_left, inner_smul_right, horth,
        inner_smul_left, inner_smul_right, hu10,
        inner_smul_left, inner_smul_right, hu11]
      simp only [Complex.conj_ofReal, Real.cos_sub]
      push_cast; ring
    change ((2 : ℂ) * inner ℂ ψ₀ _) • ψ₀ - ((Real.cos φ : ℂ) • u₀ + (Real.sin φ : ℂ) • u₁) = _
    rw [hin]
    change ((2 : ℂ) * (Real.cos (θ - φ) : ℂ)) •
        ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) -
        ((Real.cos φ : ℂ) • u₀ + (Real.sin φ : ℂ) • u₁) = _
    rw [smul_add, smul_smul, smul_smul, add_sub_add_comm, ← sub_smul, ← sub_smul]
    have hre1 : (2 : ℂ) * (Real.cos (θ - φ) : ℂ) * (Real.cos θ : ℂ) - (Real.cos φ : ℂ) =
        (Real.cos (2 * θ - φ) : ℂ) := by
      have hid : 2 * Real.cos (θ - φ) * Real.cos θ - Real.cos φ = Real.cos (2 * θ - φ) := by
        rw [Real.cos_sub, show 2 * θ - φ = θ + (θ - φ) by ring, Real.cos_add, Real.cos_sub,
          Real.sin_sub]
        have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have hcsf : Real.cos φ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = Real.cos φ := by
          rw [hcs, mul_one]
        linarith
      exact_mod_cast hid
    have hre2 : (2 : ℂ) * (Real.cos (θ - φ) : ℂ) * (Real.sin θ : ℂ) - (Real.sin φ : ℂ) =
        (Real.sin (2 * θ - φ) : ℂ) := by
      have hid : 2 * Real.cos (θ - φ) * Real.sin θ - Real.sin φ = Real.sin (2 * θ - φ) := by
        rw [Real.cos_sub, show 2 * θ - φ = θ + (θ - φ) by ring, Real.sin_add, Real.cos_sub,
          Real.sin_sub]
        have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        have hcsf : Real.sin φ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = Real.sin φ := by
          rw [hcs, mul_one]
        linarith
      exact_mod_cast hid
    rw [hre1, hre2]
  induction k with
  | zero => simp [ψ₀]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.comp_apply]
    change S₀ (O ((Real.cos ((2 * k + 1 : ℕ) * θ) : ℂ) • u₀ +
        (Real.sin ((2 * k + 1 : ℕ) * θ) : ℂ) • u₁)) = _
    rw [LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_smul,
      hO0, hO1, smul_neg, ← neg_smul,
      show -(Real.sin ((2 * k + 1 : ℕ) * θ) : ℂ) = (Real.sin (-((2 * k + 1 : ℕ) * θ)) : ℂ) by
        rw [Real.sin_neg]; push_cast; rfl,
      show (Real.cos ((2 * k + 1 : ℕ) * θ) : ℂ) = (Real.cos (-((2 * k + 1 : ℕ) * θ)) : ℂ) by
        rw [Real.cos_neg],
      hS0]
    rw [show 2 * θ - -((2 * k + 1 : ℕ) * θ) = ((2 * (k + 1) + 1 : ℕ) : ℝ) * θ by
      push_cast; ring]

/-- Two-mode QFT amplitude squared sum equals the average of two shifted Fejér kernels. -/
theorem qae_2d_prob_eq_fejer_avg (K : ℕ) (hK : 0 < K) (θ : ℝ) (y : Fin K) :
    ‖((K : ℂ)⁻¹) * ∑ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ)‖ ^ 2 +
      ‖((K : ℂ)⁻¹) * ∑ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ)‖ ^ 2 =
      (1 / 2 : ℝ) * (fejerProb K (K * θ / Real.pi) y + fejerProb K (-K * θ / Real.pi) y) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_c : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let S_pos : ℂ := ((K : ℂ)⁻¹) * ∑ k : Fin K,
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (((K * θ / Real.pi : ℝ) - y.val) / K))
  let S_neg : ℂ := ((K : ℂ)⁻¹) * ∑ k : Fin K,
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (((-K * θ / Real.pi : ℝ) - y.val) / K))
  let u := Complex.exp (Complex.I * θ)
  let v := Complex.exp (-Complex.I * θ)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hv_norm : ‖v‖ = 1 := by
    have : -Complex.I * θ = Complex.I * (-θ : ℝ) := by push_cast; ring
    rw [show v = Complex.exp (-Complex.I * θ) from rfl, this]
    exact Complex.norm_exp_I_mul_ofReal (-θ)
  have hcos_sum :
      ((K : ℂ)⁻¹) * ∑ k : Fin K,
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
            (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ) =
        (u * S_pos + v * S_neg) / 2 := by
    have hpt : ∀ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ) =
        (u * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((K * θ / Real.pi : ℝ) - y.val) / K)) +
          v * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((-K * θ / Real.pi : ℝ) - y.val) / K))) / 2 := fun k ↦ by
      have hce : (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ) =
          (Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) +
            Complex.exp (-Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ))) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        have h1 : Complex.exp ((((2 * k.val + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) := by congr 1; ring
        have h2 : Complex.exp (-((((2 * k.val + 1 : ℕ) * θ : ℝ) : ℂ)) * Complex.I) =
            Complex.exp (-Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) := by congr 1; ring
        rw [h1, h2]
      rw [hce]
      have e1 : Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) =
          u * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((K * θ / Real.pi : ℝ) - y.val) / K)) := by
        dsimp [u]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hpi_c, hK_c]; ring
      have e2 : Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          Complex.exp (-Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) =
          v * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((-K * θ / Real.pi : ℝ) - y.val) / K)) := by
        dsimp [v]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hpi_c, hK_c]; ring
      rw [mul_div_assoc', mul_add, e1, e2]
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp [S_pos, S_neg]; ring
  have hsin_sum :
      ((K : ℂ)⁻¹) * ∑ k : Fin K,
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
            (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ) =
        (u * S_pos - v * S_neg) / (2 * Complex.I) := by
    have hpt : ∀ k : Fin K,
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ) =
        (u * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((K * θ / Real.pi : ℝ) - y.val) / K)) -
          v * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((-K * θ / Real.pi : ℝ) - y.val) / K))) / (2 * Complex.I) := fun k ↦ by
      have hse : (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ) =
          (Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) -
            Complex.exp (-Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ))) / (2 * Complex.I) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : Complex.exp ((((2 * k.val + 1 : ℕ) * θ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) := by congr 1; ring
        have h2 : Complex.exp (-((((2 * k.val + 1 : ℕ) * θ : ℝ) : ℂ)) * Complex.I) =
            Complex.exp (-Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) := by congr 1; ring
        rw [h1, h2]
        have hI2 : -Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ) =
            -(Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) := by ring
        rw [hI2]
        field_simp [Complex.I_ne_zero]
        linear_combination -(Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) -
          Complex.exp (-(Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)))) * Complex.I_mul_I
      rw [hse]
      have e1 : Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          Complex.exp (Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) =
          u * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((K * θ / Real.pi : ℝ) - y.val) / K)) := by
        dsimp [u]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hpi_c, hK_c]; ring
      have e2 : Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (y.val : ℂ) / K) *
          Complex.exp (-Complex.I * ((2 * k.val + 1 : ℕ) * θ : ℝ)) =
          v * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((-K * θ / Real.pi : ℝ) - y.val) / K)) := by
        dsimp [v]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hpi_c, hK_c]; ring
      rw [mul_div_assoc', mul_sub, e1, e2]
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [S_pos, S_neg]; ring
  rw [hcos_sum, hsin_sum, norm_div, norm_div]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hn2i : ‖(2 * Complex.I : ℂ)‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]; norm_num
  rw [hn2, hn2i, div_pow, div_pow]
  have hpara : ‖u * S_pos + v * S_neg‖ ^ 2 + ‖u * S_pos - v * S_neg‖ ^ 2 =
      2 * (‖S_pos‖ ^ 2 + ‖S_neg‖ ^ 2) := by
    have hpar : ‖u * S_pos + v * S_neg‖ ^ 2 + ‖u * S_pos - v * S_neg‖ ^ 2 =
        2 * ‖u * S_pos‖ ^ 2 + 2 * ‖v * S_neg‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]; ring
    have huS : ‖u * S_pos‖ = ‖S_pos‖ := by rw [norm_mul, hu_norm, one_mul]
    have hvS : ‖v * S_neg‖ = ‖S_neg‖ := by rw [norm_mul, hv_norm, one_mul]
    rw [huS, hvS] at hpar
    linarith
  have hfe1 : fejerProb K (K * θ / Real.pi) y = ‖S_pos‖ ^ 2 := by
    dsimp [fejerProb, S_pos]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
  have hfe2 : fejerProb K (-K * θ / Real.pi) y = ‖S_neg‖ ^ 2 := by
    dsimp [fejerProb, S_neg]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by congr 1; push_cast; ring
  rw [hfe1, hfe2]
  linarith

theorem qae_tail_abs_sin_le (K : ℕ) (hK : 0 < K) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    ∑ y ∈ univ.filter (fun y : Fin K ↦
        32 / (K : ℝ) < abs (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ)),
      (1 / 2 : ℝ) * (fejerProb K (K * θ / Real.pi) y + fejerProb K (-K * θ / Real.pi) y) ≤
      1 / 14 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hsub_bound : ∀ (s : ℝ) (y : Fin K), (s = 1 ∨ s = -1) →
      |etaShift K (s * K * θ / Real.pi) y| < 8 →
      abs (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ) ≤ 32 / (K : ℝ) := by
    intro s y hs hη
    set x : ℝ := s * K * θ / Real.pi
    set m : ℤ := round (((y.val : ℝ) - x) / K)
    set η : ℝ := etaShift K x y
    have hshift : Real.pi * (y.val : ℝ) / K = s * θ + Real.pi * η / K + m * Real.pi := by
      have hη_eq : η = (y.val : ℝ) - s * K * θ / Real.pi - K * m := rfl
      have hdiv : s * K * θ / Real.pi = (y.val : ℝ) - η - K * m := by linarith
      have hmul : s * K * θ = ((y.val : ℝ) - η - K * m) * Real.pi :=
        (div_eq_iff Real.pi_ne_zero).mp hdiv
      calc Real.pi * (y.val : ℝ) / K
          = (((y.val : ℝ) - η - K * m) * Real.pi + Real.pi * η + Real.pi * (K * m)) / K := by
            ring
        _ = (s * K * θ + Real.pi * η + Real.pi * (K * m)) / K := by rw [hmul]
        _ = s * θ + Real.pi * η / K + m * Real.pi := by field_simp [hK_pos.ne']
    have hsin_eq : |Real.sin (Real.pi * (y.val : ℝ) / K)| =
        |Real.sin (s * θ + Real.pi * η / K)| := by
      rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hsin_s : |Real.sin (s * θ)| = Real.sin θ := by
      rcases hs with rfl | rfl
      · simp [abs_of_nonneg hsin_nn]
      · simp [Real.sin_neg, abs_neg, abs_of_nonneg hsin_nn]
    calc abs (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ)
        = abs (|Real.sin (s * θ + Real.pi * η / K)| - |Real.sin (s * θ)|) := by
          rw [hsin_eq, hsin_s]
      _ ≤ |Real.sin (s * θ + Real.pi * η / K) - Real.sin (s * θ)| := abs_abs_sub_abs_le _ _
      _ ≤ |(s * θ + Real.pi * η / K) - s * θ| := Real.abs_sin_sub_sin_le _ _
      _ = Real.pi * |η| / K := by
          rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hK_pos]
      _ ≤ 4 * 8 / K := by
          refine div_le_div_of_nonneg_right ?_ hK_pos.le
          exact mul_le_mul (le_of_lt Real.pi_lt_four) hη.le (abs_nonneg _) zero_le_four
      _ = 32 / (K : ℝ) := by norm_num
  let Sbad := univ.filter fun y : Fin K ↦
    32 / (K : ℝ) < abs (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ)
  have hsub1 : Sbad ⊆ univ.filter fun y : Fin K ↦ (8 : ℝ) ≤ |etaShift K (K * θ / Real.pi) y| := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, Sbad] at hy ⊢
    by_contra hlt
    push Not at hlt
    have hb := hsub_bound 1 y (Or.inl rfl) (by simpa using hlt)
    linarith
  have hsub2 : Sbad ⊆ univ.filter fun y : Fin K ↦ (8 : ℝ) ≤ |etaShift K (-K * θ / Real.pi) y| := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and, Sbad] at hy ⊢
    by_contra hlt
    push Not at hlt
    have hb := hsub_bound (-1) y (Or.inr rfl) (by
      simpa [show (-1 : ℝ) * K * θ / Real.pi = -K * θ / Real.pi by ring] using hlt)
    linarith
  have ht1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun y _ _ ↦ by
    dsimp [fejerProb]; positivity)).trans (sum_fejerProb_tail_le K hK (K * θ / Real.pi))
  have ht2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun y _ _ ↦ by
    dsimp [fejerProb]; positivity)).trans (sum_fejerProb_tail_le K hK (-K * θ / Real.pi))
  calc ∑ y ∈ Sbad, (1 / 2 : ℝ) *
        (fejerProb K (K * θ / Real.pi) y + fejerProb K (-K * θ / Real.pi) y)
      = (1 / 2 : ℝ) * (∑ y ∈ Sbad, fejerProb K (K * θ / Real.pi) y +
          ∑ y ∈ Sbad, fejerProb K (-K * θ / Real.pi) y) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (1 / 2 : ℝ) * (1 / 14 + 1 / 14) := by linarith
    _ = 1 / 14 := by norm_num

theorem qae_tail_sin_sq_le (K : ℕ) (hK : 0 < K) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    ∑ y ∈ univ.filter (fun y : Fin K ↦
        64 / (K : ℝ) < |Real.sin (Real.pi * (y.val : ℝ) / K) ^ 2 - Real.sin θ ^ 2|),
      (1 / 2 : ℝ) * (fejerProb K (K * θ / Real.pi) y + fejerProb K (-K * θ / Real.pi) y) ≤
      1 / 14 := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hsub : (univ.filter fun y : Fin K ↦
        64 / (K : ℝ) < |Real.sin (Real.pi * (y.val : ℝ) / K) ^ 2 - Real.sin θ ^ 2|) ⊆
      univ.filter fun y : Fin K ↦
        32 / (K : ℝ) < abs (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hsum_le : |Real.sin (Real.pi * (y.val : ℝ) / K)| + Real.sin θ ≤ 2 := by
      linarith [Real.abs_sin_le_one (Real.pi * (y.val : ℝ) / K), Real.sin_le_one θ]
    have hpos_sum : 0 ≤ |Real.sin (Real.pi * (y.val : ℝ) / K)| + Real.sin θ :=
      add_nonneg (abs_nonneg _) hsin_nn
    have hsq_eq : Real.sin (Real.pi * (y.val : ℝ) / K) ^ 2 - Real.sin θ ^ 2 =
        (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ) *
          (|Real.sin (Real.pi * (y.val : ℝ) / K)| + Real.sin θ) := by
      rw [← sq_abs (Real.sin (Real.pi * (y.val : ℝ) / K))]; ring
    have hmul : |Real.sin (Real.pi * (y.val : ℝ) / K) ^ 2 - Real.sin θ ^ 2| ≤
        abs (|Real.sin (Real.pi * (y.val : ℝ) / K)| - Real.sin θ) * 2 := by
      rw [hsq_eq, abs_mul, abs_of_nonneg hpos_sum]
      exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    have h64 : (64 : ℝ) / (K : ℝ) = (32 / (K : ℝ)) * 2 := by ring
    linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
    dsimp [fejerProb]; positivity).trans (qae_tail_abs_sin_le K hK θ hθ0 hθpi)

end Papers.lipics_stacs_2024_39
