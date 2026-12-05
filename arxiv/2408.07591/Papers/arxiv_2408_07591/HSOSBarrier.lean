module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Sadegh Soudjani, Paolo
   Zuliani, "Verification of Quantum Circuits through Discrete-Time Barrier Certificates",
   arXiv:2408.07591, https://arxiv.org/abs/2408.07591. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07591.ConjugateFlattening
public import Papers.arxiv_2408_07591.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HSOS Barrier Certificate Constraints (Lemma 1) and SDP Soundness (Algorithm 1)

This module formalizes Section 5.3 (Lemma 1, `lem:hsossafe`, Equations `(2a)`–`(2e)`,
`main.tex:444-482`) and Section 5.4 (soundness of Algorithm 1, `alg:barrier`, `main.tex:484-520`)
of Lewis, Soudjani, and Zuliani (`arXiv:2408.07591`).

## Main definitions

* `Papers.arxiv_2408_07591.IsHSOSBarrierCertificate`: the five HSOS barrier certificate
  constraints `(2a)`–`(2e)` over complex semi-algebraic descriptions `g_I, g_0, g_u`
  (`main.tex:447-465`).

## Main results

* `Papers.arxiv_2408_07591.hsos_barrier_satisfies_timesafe`,
  `Papers.arxiv_2408_07591.hsos_barrier_safe`: Lemma 1 (`lem:hsossafe`, `main.tex:447-475`),
  proving that any solution to the HSOS equations `(2a)`–`(2e)` with `1 ≤ k` satisfies Theorem 1
  and guarantees safety of `S`.
* `Papers.arxiv_2408_07591.hsos_barrier_k_zero_counterexample`: counterexample on the 1-qubit
  Pauli-`X` system showing why `k ≥ 1` (the prose "positive numbers" in `main.tex:450`, correcting
  the literal `k ∈ ℤ_{≥ 0}` notation) is essential for Lemma 1.
* `Papers.arxiv_2408_07591.sdp_barrier_sound`: end-to-end soundness of Algorithm 1
  (`alg:barrier`, `main.tex:485-505`), combining Proposition 2 and Lemma 1 so that PSD matrix
  feasibility guarantees safety.
* `Papers.arxiv_2408_07591.coeffCount_geom_sum`: geometric sum formula for the symbolic
  coefficient count (`main.tex:508`).
-/

public section

namespace Papers.arxiv_2408_07591

open Matrix MvPolynomial
open scoped ComplexOrder

/-! ### Core Positivstellensatz Implication for HSOS Multipliers -/

/-- If `lam_i` are HSOS multipliers and `f(z) - ∑_i lam_i(z) g_i(z)` is HSOS, then `f(z) ≥ 0`
on the semi-algebraic set `{z | ∀ i, g_i(z) ≥ 0}`. -/
theorem nonneg_of_sub_sum_hsos_mul {ι : Type*} {m : ℕ}
    {f : (ι → ℂ) → ℝ} {g : Fin m → (ι → ℂ) → ℝ} {lam : Fin m → (ι → ℂ) → ℂ}
    (hlam : ∀ i : Fin m, IsHSOS (lam i))
    (hExpr : IsHSOS (fun z ↦ (f z : ℂ) - ∑ i : Fin m, lam i z * (g i z : ℂ)))
    {z : ι → ℂ} (hz : z ∈ semialgebraicSet g) :
    0 ≤ f z := by
  have hExprRe : 0 ≤ ((f z : ℂ) - ∑ i : Fin m, lam i z * (g i z : ℂ)).re :=
    (hsos_real_and_nonneg hExpr z).2
  have hsum_re : (∑ i : Fin m, lam i z * (g i z : ℂ)).re = ∑ i : Fin m, (lam i z).re * g i z := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, (lam i z).re * g i z := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hsos_real_and_nonneg (hlam i) z).2 ((mem_semialgebraicSet_iff.mp hz) i)
  rw [Complex.sub_re, Complex.ofReal_re, hsum_re] at hExprRe
  linarith

/-! ### Lemma 1: HSOS Equations for Barrier Certificate Constraints (`lem:hsossafe`) -/

/-- The HSOS barrier certificate conditions `(2a)`–`(2e)` (`lem:hsossafe`, `main.tex:447-465`)
for a discrete-time complex-space system `S` and unsafe set `unsafeSet` described by vectors
`gI, g0, gu` of real-valued functions, with positive induction horizon `k ≥ 1`. -/
@[mk_iff]
structure IsHSOSBarrierCertificate {ι : Type*} {mI m0 mu : ℕ}
    (S : DiscreteTimeComplexSystem ι) (unsafeSet : Set (ι → ℂ))
    (gI : Fin mI → (ι → ℂ) → ℝ) (g0 : Fin m0 → (ι → ℂ) → ℝ) (gu : Fin mu → (ι → ℂ) → ℝ)
    (B : ℕ → (ι → ℂ) → ℝ) (k : ℕ) (ε γ d : ℝ)
    (lamInit : Fin m0 → (ι → ℂ) → ℂ)
    (lamU : ℕ → Fin mu → (ι → ℂ) → ℂ)
    (lamStep : ℕ → Fin mI → (ι → ℂ) → ℂ)
    (lamMode : ℕ → Fin mI → (ι → ℂ) → ℂ)
    (lamInd : ℕ → Fin mI → (ι → ℂ) → ℂ) : Prop where
  /-- `gI` describes the state space `Z`. -/
  stateSpace_eq : S.stateSpace = semialgebraicSet gI
  /-- `g0` describes the initial set `Z₀`. -/
  initSet_eq : S.initSet = semialgebraicSet g0
  /-- `gu` describes the unsafe set `Z_u`. -/
  unsafeSet_eq : unsafeSet = semialgebraicSet gu
  /-- Positivity of the induction horizon `k ≥ 1`. -/
  k_pos : 1 ≤ k
  /-- Nonnegativity of `ε ≥ 0`. -/
  eps_nonneg : 0 ≤ ε
  /-- Nonnegativity of `γ ≥ 0`. -/
  gamma_nonneg : 0 ≤ γ
  /-- Buffer separation `d > k (ε + γ)`. -/
  buffer_gt : (k : ℝ) * (ε + γ) < d
  /-- Multipliers `λ_Init` are HSOS. -/
  hsos_lamInit : ∀ i : Fin m0, IsHSOS (lamInit i)
  /-- Multipliers `λ_{U;t}` are HSOS. -/
  hsos_lamU : ∀ (t : ℕ) (i : Fin mu), IsHSOS (lamU t i)
  /-- Multipliers `λ_t` are HSOS. -/
  hsos_lamStep : ∀ (t : ℕ) (i : Fin mI), IsHSOS (lamStep t i)
  /-- Multipliers `λ_{t,t+1}` are HSOS. -/
  hsos_lamMode : ∀ (t : ℕ) (i : Fin mI), IsHSOS (lamMode t i)
  /-- Multipliers `\hat{λ}_t` are HSOS for `t = r * k`. -/
  hsos_lamInd : ∀ (r : ℕ) (i : Fin mI), IsHSOS (lamInd (r * k) i)
  /-- Equation `(2a)`: `-B_0(z) - λ_Init(z)ᵀ g_0(z)` is HSOS. -/
  hsos_initial :
    IsHSOS (fun z ↦ (-B 0 z : ℂ) - ∑ i : Fin m0, lamInit i z * (g0 i z : ℂ))
  /-- Equation `(2b)`: `B_t(z) - λ_{U;t}(z)ᵀ g_u(z) - d` is HSOS for all `t`. -/
  hsos_unsafe : ∀ t : ℕ,
    IsHSOS (fun z ↦ (B t z : ℂ) - ∑ i : Fin mu, lamU t i z * (gu i z : ℂ) - (d : ℂ))
  /-- Equation `(2c)`: `-B_t(f_t(z)) + B_t(z) - λ_t(z)ᵀ g_I(z) + ε` is HSOS for all `t`. -/
  hsos_diff : ∀ t : ℕ,
    IsHSOS (fun z ↦
      -(B t (S.step t z) : ℂ) + (B t z : ℂ) -
        ∑ i : Fin mI, lamStep t i z * (gI i z : ℂ) + (ε : ℂ))
  /-- Equation `(2d)`: `-B_{t+1}(z) + B_t(z) - λ_{t,t+1}(z)ᵀ g_I(z) + γ` is HSOS for all `t`. -/
  hsos_mode : ∀ t : ℕ,
    IsHSOS (fun z ↦
      -(B (t + 1) z : ℂ) + (B t z : ℂ) -
        ∑ i : Fin mI, lamMode t i z * (gI i z : ℂ) + (γ : ℂ))
  /-- Equation `(2e)`: `-B_{rk+k}(f_{rk+k-1}(...f_{rk}(z))) + B_{rk}(z) - \hat{λ}_{rk}(z)ᵀ g_I(z)`
  is HSOS for all `r ≥ 0`. -/
  hsos_ind : ∀ r : ℕ,
    IsHSOS (fun z ↦
      -(B (r * k + k) (S.traceFrom (r * k) z k) : ℂ) + (B (r * k) z : ℂ) -
        ∑ i : Fin mI, lamInd (r * k) i z * (gI i z : ℂ))

/-- **Lemma 1, part 1** (`lem:hsossafe`, `main.tex:447-475`): Every solution to the HSOS equations
`(2a)`–`(2e)` with `1 ≤ k` satisfies all conditions `(1a)`–`(1e)` of Theorem 1. -/
theorem hsos_barrier_satisfies_timesafe {ι : Type*} {mI m0 mu : ℕ}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {gI : Fin mI → (ι → ℂ) → ℝ} {g0 : Fin m0 → (ι → ℂ) → ℝ} {gu : Fin mu → (ι → ℂ) → ℝ}
    {B : ℕ → (ι → ℂ) → ℝ} {k : ℕ} {ε γ d : ℝ}
    {lamInit : Fin m0 → (ι → ℂ) → ℂ}
    {lamU : ℕ → Fin mu → (ι → ℂ) → ℂ}
    {lamStep : ℕ → Fin mI → (ι → ℂ) → ℂ}
    {lamMode : ℕ → Fin mI → (ι → ℂ) → ℂ}
    {lamInd : ℕ → Fin mI → (ι → ℂ) → ℂ}
    (h : IsHSOSBarrierCertificate S unsafeSet gI g0 gu B k ε γ d
      lamInit lamU lamStep lamMode lamInd) :
    IsKInductiveBarrierCertificate S unsafeSet B k ε γ d where
  k_pos := h.k_pos
  eps_nonneg := h.eps_nonneg
  gamma_nonneg := h.gamma_nonneg
  buffer_gt := h.buffer_gt
  initial := by
    intro z hz
    rw [h.initSet_eq] at hz
    have hnn := nonneg_of_sub_sum_hsos_mul (f := fun z ↦ -B 0 z) h.hsos_lamInit
      (by simpa [Complex.ofReal_neg] using h.hsos_initial) hz
    linarith
  unsafe_ge := by
    intro z hz t
    rw [h.unsafeSet_eq] at hz
    have hEq : (fun z ↦ ((B t z - d : ℝ) : ℂ) - ∑ i : Fin mu, lamU t i z * (gu i z : ℂ)) =
        (fun z ↦ (B t z : ℂ) - ∑ i : Fin mu, lamU t i z * (gu i z : ℂ) - (d : ℂ)) := by
      ext w
      push_cast
      ring
    have hnn := nonneg_of_sub_sum_hsos_mul (f := fun z ↦ B t z - d) (h.hsos_lamU t)
      (hEq ▸ h.hsos_unsafe t) hz
    linarith
  diff := by
    intro z hz t
    rw [h.stateSpace_eq] at hz
    have hEq :
        (fun z ↦ ((-B t (S.step t z) + B t z + ε : ℝ) : ℂ) -
            ∑ i : Fin mI, lamStep t i z * (gI i z : ℂ)) =
        (fun z ↦ -(B t (S.step t z) : ℂ) + (B t z : ℂ) -
            ∑ i : Fin mI, lamStep t i z * (gI i z : ℂ) + (ε : ℂ)) := by
      ext w
      push_cast
      ring
    have hnn := nonneg_of_sub_sum_hsos_mul
      (f := fun z ↦ -B t (S.step t z) + B t z + ε) (h.hsos_lamStep t)
      (hEq ▸ h.hsos_diff t) hz
    linarith
  mode := by
    intro z hz t
    rw [h.stateSpace_eq] at hz
    have hEq :
        (fun z ↦ ((-B (t + 1) z + B t z + γ : ℝ) : ℂ) -
            ∑ i : Fin mI, lamMode t i z * (gI i z : ℂ)) =
        (fun z ↦ -(B (t + 1) z : ℂ) + (B t z : ℂ) -
            ∑ i : Fin mI, lamMode t i z * (gI i z : ℂ) + (γ : ℂ)) := by
      ext w
      push_cast
      ring
    have hnn := nonneg_of_sub_sum_hsos_mul
      (f := fun z ↦ -B (t + 1) z + B t z + γ) (h.hsos_lamMode t)
      (hEq ▸ h.hsos_mode t) hz
    linarith
  ind := by
    intro z hz r
    rw [h.stateSpace_eq] at hz
    have hEq :
        (fun z ↦ ((-B (r * k + k) (S.traceFrom (r * k) z k) + B (r * k) z : ℝ) : ℂ) -
            ∑ i : Fin mI, lamInd (r * k) i z * (gI i z : ℂ)) =
        (fun z ↦ -(B (r * k + k) (S.traceFrom (r * k) z k) : ℂ) + (B (r * k) z : ℂ) -
            ∑ i : Fin mI, lamInd (r * k) i z * (gI i z : ℂ)) := by
      ext w
      push_cast
      ring
    have hnn := nonneg_of_sub_sum_hsos_mul
      (f := fun z ↦ -B (r * k + k) (S.traceFrom (r * k) z k) + B (r * k) z)
      (h.hsos_lamInd r) (hEq ▸ h.hsos_ind r) hz
    linarith

/-- **Lemma 1** (`lem:hsossafe`, `main.tex:447-475`): Any solution to the HSOS barrier
constraints `(2a)`–`(2e)` with `1 ≤ k` guarantees safety of `S` with respect to `unsafeSet`. -/
theorem hsos_barrier_safe {ι : Type*} {mI m0 mu : ℕ}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {gI : Fin mI → (ι → ℂ) → ℝ} {g0 : Fin m0 → (ι → ℂ) → ℝ} {gu : Fin mu → (ι → ℂ) → ℝ}
    {B : ℕ → (ι → ℂ) → ℝ} {k : ℕ} {ε γ d : ℝ}
    {lamInit : Fin m0 → (ι → ℂ) → ℂ}
    {lamU : ℕ → Fin mu → (ι → ℂ) → ℂ}
    {lamStep : ℕ → Fin mI → (ι → ℂ) → ℂ}
    {lamMode : ℕ → Fin mI → (ι → ℂ) → ℂ}
    {lamInd : ℕ → Fin mI → (ι → ℂ) → ℂ}
    (h : IsHSOSBarrierCertificate S unsafeSet gI g0 gu B k ε γ d
      lamInit lamU lamStep lamMode lamInd) :
    S.IsSafe unsafeSet :=
  kInductiveBarrier_safe (hsos_barrier_satisfies_timesafe h)

/-! ### Counterexample Showing `k ≥ 1` Is Essential in Lemma 1 (`main.tex:450`) -/

/-- Counterexample showing why `k ≥ 1` (the prose "positive numbers" of `main.tex:450`) is
essential in Lemma 1 (`lem:hsossafe`): allowing `k = 0` (from the literal notation
`k ∈ ℤ_{≥ 0}` in `main.tex:450`) permits an unsafe 1-qubit Pauli-`X` system (transitioning from
`|0⟩` to `|1⟩` in one step) with genuine conjugate-flattening polynomials `B_t, g_I, g_0, g_u`
and HSOS multipliers satisfying all five constraints `(2a)`–`(2e)` with `ε = 1, γ = 0, d = 1`. -/
theorem hsos_barrier_k_zero_counterexample :
    ∃ (S : DiscreteTimeComplexSystem (Fin 2)) (unsafeSet : Set (Fin 2 → ℂ))
      (gI : Fin 2 → (Fin 2 → ℂ) → ℝ)
      (g0 : Fin 2 → (Fin 2 → ℂ) → ℝ)
      (gu : Fin 1 → (Fin 2 → ℂ) → ℝ)
      (B : ℕ → (Fin 2 → ℂ) → ℝ)
      (ε γ d : ℝ)
      (lamInit : Fin 2 → (Fin 2 → ℂ) → ℂ)
      (lamU : ℕ → Fin 1 → (Fin 2 → ℂ) → ℂ)
      (lamStep : ℕ → Fin 2 → (Fin 2 → ℂ) → ℂ)
      (lamMode : ℕ → Fin 2 → (Fin 2 → ℂ) → ℂ)
      (lamInd : ℕ → Fin 2 → (Fin 2 → ℂ) → ℂ),
      S.stateSpace = semialgebraicSet gI ∧
      S.initSet = semialgebraicSet g0 ∧
      unsafeSet = semialgebraicSet gu ∧
      (∀ i, IsConjugateFlatteningPoly (gI i)) ∧
      (∀ i, IsConjugateFlatteningPoly (g0 i)) ∧
      (∀ i, IsConjugateFlatteningPoly (gu i)) ∧
      (∀ t, IsConjugateFlatteningPoly (B t)) ∧
      0 ≤ ε ∧ 0 ≤ γ ∧ ((0 : ℕ) : ℝ) * (ε + γ) < d ∧
      (∀ i, IsHSOS (lamInit i)) ∧
      (∀ t i, IsHSOS (lamU t i)) ∧
      (∀ t i, IsHSOS (lamStep t i)) ∧
      (∀ t i, IsHSOS (lamMode t i)) ∧
      (∀ r i, IsHSOS (lamInd (r * 0) i)) ∧
      IsHSOS (fun z ↦ (-B 0 z : ℂ) - ∑ i : Fin 2, lamInit i z * (g0 i z : ℂ)) ∧
      (∀ t, IsHSOS (fun z ↦ (B t z : ℂ) - ∑ i : Fin 1, lamU t i z * (gu i z : ℂ) - (d : ℂ))) ∧
      (∀ t, IsHSOS (fun z ↦ -(B t (S.step t z) : ℂ) + (B t z : ℂ) -
        ∑ i : Fin 2, lamStep t i z * (gI i z : ℂ) + (ε : ℂ))) ∧
      (∀ t, IsHSOS (fun z ↦ -(B (t + 1) z : ℂ) + (B t z : ℂ) -
        ∑ i : Fin 2, lamMode t i z * (gI i z : ℂ) + (γ : ℂ))) ∧
      (∀ r, IsHSOS (fun z ↦ -(B (r * 0 + 0) (S.traceFrom (r * 0) z 0) : ℂ) + (B (r * 0) z : ℂ) -
        ∑ i : Fin 2, lamInd (r * 0) i z * (gI i z : ℂ))) ∧
      ¬ S.IsSafe unsafeSet := by
  let Xmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hXunit : Xmat ∈ unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Xmat, Matrix.mul_apply, Fin.sum_univ_two]
  let U : unitaryGroup (Fin 2) ℂ := ⟨Xmat, hXunit⟩
  let gI : Fin 2 → (Fin 2 → ℂ) → ℝ :=
    ![fun z ↦ 1 - (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2), fun z ↦ (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) - 1]
  let g0 : Fin 2 → (Fin 2 → ℂ) → ℝ :=
    ![fun z ↦ ‖z 0‖ ^ 2 - 1, fun z ↦ 1 - (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)]
  let gu : Fin 1 → (Fin 2 → ℂ) → ℝ := ![fun z ↦ ‖z 1‖ ^ 2 - 1]
  have hInitSub : semialgebraicSet g0 ⊆ unitSphere (Fin 2) := by
    intro z hz
    have h0 : 0 ≤ g0 0 z := (mem_semialgebraicSet_iff.mp hz) 0
    have h1 : 0 ≤ g0 1 z := (mem_semialgebraicSet_iff.mp hz) 1
    simp only [g0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hnn : 0 ≤ ‖z 1‖ ^ 2 := sq_nonneg _
    rw [mem_unitSphere_iff, Fin.sum_univ_two]
    linarith
  let S : DiscreteTimeComplexSystem (Fin 2) :=
    DiscreteTimeComplexSystem.ofRepeatedUnitary U (semialgebraicSet g0) hInitSub
  let unsafeSet : Set (Fin 2 → ℂ) := semialgebraicSet gu
  let B : ℕ → (Fin 2 → ℂ) → ℝ := fun _ z ↦ ‖z 1‖ ^ 2
  let oneF : (Fin 2 → ℂ) → ℂ := fun _ ↦ (1 : ℂ)
  let zeroF : (Fin 2 → ℂ) → ℂ := fun _ ↦ (0 : ℂ)
  have hOne : IsHSOS oneF := IsHSOS.of_nonneg_real (show (0 : ℝ) ≤ 1 by norm_num)
  have hZero : IsHSOS zeroF := IsHSOS.zero
  have hXstep : ∀ (t : ℕ) (z : Fin 2 → ℂ), S.step t z 1 = z 0 := by
    intro t z
    simp [S, U, Xmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm_eq : ∀ (z : Fin 2 → ℂ) (i : Fin 2),
      ((‖z i‖ ^ 2 : ℝ) : ℂ) = z i * star (z i) := by
    intro z i
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨S, unsafeSet, gI, g0, gu, B, 1, 0, 1,
    fun _ ↦ oneF, fun _ _ ↦ oneF, fun _ i ↦ if i = 0 then oneF else zeroF,
    fun _ _ ↦ zeroF, fun _ _ ↦ zeroF,
    ?_, DiscreteTimeComplexSystem.ofRepeatedUnitary_initSet U _ hInitSub, rfl,
    ?_, ?_, ?_, ?_, by norm_num, le_rfl, by norm_num,
    fun _ ↦ hOne, fun _ _ ↦ hOne,
    fun _ i ↦ by dsimp only; split_ifs <;> assumption,
    fun _ _ ↦ hZero, fun _ _ ↦ hZero,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [S, DiscreteTimeComplexSystem.ofRepeatedUnitary_stateSpace, mem_unitSphere_iff,
      mem_semialgebraicSet_iff, Fin.forall_fin_two, Fin.sum_univ_two, gI, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      linarith
  · intro i
    fin_cases i
    · exact (isConjugateFlatteningPoly_const 1).sub
        ((isConjugateFlatteningPoly_normSq_coord 0).add (isConjugateFlatteningPoly_normSq_coord 1))
    · exact ((isConjugateFlatteningPoly_normSq_coord 0).add
        (isConjugateFlatteningPoly_normSq_coord 1)).sub (isConjugateFlatteningPoly_const 1)
  · intro i
    fin_cases i
    · exact (isConjugateFlatteningPoly_normSq_coord 0).sub (isConjugateFlatteningPoly_const 1)
    · exact (isConjugateFlatteningPoly_const 1).sub
        ((isConjugateFlatteningPoly_normSq_coord 0).add (isConjugateFlatteningPoly_normSq_coord 1))
  · intro i
    fin_cases i
    exact (isConjugateFlatteningPoly_normSq_coord 1).sub (isConjugateFlatteningPoly_const 1)
  · intro _
    exact isConjugateFlatteningPoly_normSq_coord 1
  · have hEq : (fun z ↦ (-B 0 z : ℂ) - ∑ i : Fin 2, oneF z * (g0 i z : ℂ)) =
        fun _ ↦ (0 : ℂ) := by
      ext z
      simp only [B, oneF, g0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul]
      push_cast
      ring
    rw [hEq]
    exact IsHSOS.zero
  · intro t
    have hEq : (fun z ↦ (B t z : ℂ) - ∑ i : Fin 1, oneF z * (gu i z : ℂ) - ((1 : ℝ) : ℂ)) =
        fun _ ↦ (0 : ℂ) := by
      ext z
      simp only [B, oneF, gu, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
      push_cast
      ring
    dsimp only
    rw [hEq]
    exact IsHSOS.zero
  · intro t
    have hEq : (fun z ↦ -(B t (S.step t z) : ℂ) + (B t z : ℂ) -
        ∑ i : Fin 2, (if i = 0 then oneF else zeroF) z * (gI i z : ℂ) + ((1 : ℝ) : ℂ)) =
        fun z : Fin 2 → ℂ ↦ ((2 : ℝ) : ℂ) * (MvPolynomial.eval z (X (1 : Fin 2)) *
          star (MvPolynomial.eval z (X (1 : Fin 2)))) := by
      ext z
      simp only [B, hXstep t z, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.ofNat_ne_one, oneF, zeroF, gI, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, MvPolynomial.eval_X,
        ← hnorm_eq z 1]
      push_cast
      ring
    dsimp only
    rw [hEq]
    exact (IsHSOS.single (X (1 : Fin 2))).smul_nonneg (by norm_num)
  · intro t
    have hEq : (fun z ↦ -(B (t + 1) z : ℂ) + (B t z : ℂ) -
        ∑ i : Fin 2, zeroF z * (gI i z : ℂ) + ((0 : ℝ) : ℂ)) = fun _ ↦ (0 : ℂ) := by
      ext z
      simp [B, zeroF]
    dsimp only
    rw [hEq]
    exact IsHSOS.zero
  · intro r
    have hEq : (fun z ↦ -(B (r * 0 + 0) (S.traceFrom (r * 0) z 0) : ℂ) + (B (r * 0) z : ℂ) -
        ∑ i : Fin 2, zeroF z * (gI i z : ℂ)) = fun _ ↦ (0 : ℂ) := by
      ext z
      simp [B, zeroF]
    dsimp only
    rw [hEq]
    exact IsHSOS.zero
  · intro hSafe
    let z0 : Fin 2 → ℂ := ![1, 0]
    have hz0 : z0 ∈ S.initSet := by
      rw [DiscreteTimeComplexSystem.ofRepeatedUnitary_initSet, mem_semialgebraicSet_iff]
      intro i
      fin_cases i <;> simp [g0, z0]
    have hnot : S.trace z0 1 ∉ unsafeSet := (S.isSafe_iff unsafeSet).mp hSafe z0 hz0 1
    apply hnot
    rw [mem_semialgebraicSet_iff]
    intro i
    fin_cases i
    simp [gu, hXstep 0 z0, z0]

/-! ### Algorithm 1 Soundness (`alg:barrier`, `main.tex:485-505`) -/

/-- **Soundness of Algorithm 1** (`alg:barrier`, `main.tex:485-505`): if the semidefinite program
constructed from Equations `(2a)`–`(2e)` via Proposition 2 is feasible — i.e., there exist
positive semidefinite Gram matrices realizing all multiplier vectors and all five barrier
expressions `(2a)`–`(2e)` — then the resulting barrier family `B` satisfies Theorem 1 and
guarantees safety of `S` with respect to `unsafeSet`. -/
theorem sdp_barrier_sound {ι : Type*} [Fintype ι] [DecidableEq ι] {mI m0 mu dM : ℕ}
    {S : DiscreteTimeComplexSystem ι} {unsafeSet : Set (ι → ℂ)}
    {gI : Fin mI → (ι → ℂ) → ℝ} {g0 : Fin m0 → (ι → ℂ) → ℝ} {gu : Fin mu → (ι → ℂ) → ℝ}
    {B : ℕ → (ι → ℂ) → ℝ} {k : ℕ} {ε γ d : ℝ}
    (hZ : S.stateSpace = semialgebraicSet gI)
    (hZ0 : S.initSet = semialgebraicSet g0)
    (hZu : unsafeSet = semialgebraicSet gu)
    (hk : 1 ≤ k) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hd : (k : ℝ) * (ε + γ) < d)
    (QInit : Fin m0 → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QU : ℕ → Fin mu → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QStep : ℕ → Fin mI → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QMode : ℕ → Fin mI → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QInd : ℕ → Fin mI → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (hQInit : ∀ i, (QInit i).PosSemidef)
    (hQU : ∀ t i, (QU t i).PosSemidef)
    (hQStep : ∀ t i, (QStep t i).PosSemidef)
    (hQMode : ∀ t i, (QMode t i).PosSemidef)
    (hQInd : ∀ r i, (QInd (r * k) i).PosSemidef)
    (QBInit : Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QBU : ℕ → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QBStep : ℕ → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QBMode : ℕ → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (QBInd : ℕ → Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ)
    (hQBInit : QBInit.PosSemidef)
    (hQBU : ∀ t, (QBU t).PosSemidef)
    (hQBStep : ∀ t, (QBStep t).PosSemidef)
    (hQBMode : ∀ t, (QBMode t).PosSemidef)
    (hQBInd : ∀ r, (QBInd r).PosSemidef)
    (hEqInit : ∀ z : ι → ℂ,
      (-B 0 z : ℂ) - ∑ i : Fin m0,
        (star (monomialVec ι dM z) ⬝ᵥ (QInit i *ᵥ monomialVec ι dM z)) * (g0 i z : ℂ) =
      star (monomialVec ι dM z) ⬝ᵥ (QBInit *ᵥ monomialVec ι dM z))
    (hEqU : ∀ (t : ℕ) (z : ι → ℂ),
      (B t z : ℂ) - ∑ i : Fin mu,
        (star (monomialVec ι dM z) ⬝ᵥ (QU t i *ᵥ monomialVec ι dM z)) * (gu i z : ℂ) - (d : ℂ) =
      star (monomialVec ι dM z) ⬝ᵥ (QBU t *ᵥ monomialVec ι dM z))
    (hEqStep : ∀ (t : ℕ) (z : ι → ℂ),
      -(B t (S.step t z) : ℂ) + (B t z : ℂ) - ∑ i : Fin mI,
        (star (monomialVec ι dM z) ⬝ᵥ (QStep t i *ᵥ monomialVec ι dM z)) * (gI i z : ℂ) +
        (ε : ℂ) =
      star (monomialVec ι dM z) ⬝ᵥ (QBStep t *ᵥ monomialVec ι dM z))
    (hEqMode : ∀ (t : ℕ) (z : ι → ℂ),
      -(B (t + 1) z : ℂ) + (B t z : ℂ) - ∑ i : Fin mI,
        (star (monomialVec ι dM z) ⬝ᵥ (QMode t i *ᵥ monomialVec ι dM z)) * (gI i z : ℂ) +
        (γ : ℂ) =
      star (monomialVec ι dM z) ⬝ᵥ (QBMode t *ᵥ monomialVec ι dM z))
    (hEqInd : ∀ (r : ℕ) (z : ι → ℂ),
      -(B (r * k + k) (S.traceFrom (r * k) z k) : ℂ) + (B (r * k) z : ℂ) - ∑ i : Fin mI,
        (star (monomialVec ι dM z) ⬝ᵥ (QInd (r * k) i *ᵥ monomialVec ι dM z)) * (gI i z : ℂ) =
      star (monomialVec ι dM z) ⬝ᵥ (QBInd r *ᵥ monomialVec ι dM z)) :
    IsKInductiveBarrierCertificate S unsafeSet B k ε γ d ∧ S.IsSafe unsafeSet := by
  let qf := fun (Q : Matrix (monomialsLE ι dM) (monomialsLE ι dM) ℂ) (z : ι → ℂ) ↦
    star (monomialVec ι dM z) ⬝ᵥ (Q *ᵥ monomialVec ι dM z)
  have hCert : IsHSOSBarrierCertificate S unsafeSet gI g0 gu B k ε γ d
      (fun i ↦ qf (QInit i))
      (fun t i ↦ qf (QU t i))
      (fun t i ↦ qf (QStep t i))
      (fun t i ↦ qf (QMode t i))
      (fun t i ↦ qf (QInd t i)) :=
    { stateSpace_eq := hZ
      initSet_eq := hZ0
      unsafeSet_eq := hZu
      k_pos := hk
      eps_nonneg := hε
      gamma_nonneg := hγ
      buffer_gt := hd
      hsos_lamInit := fun i ↦ isHSOS_of_posSemidef_quadForm (hQInit i)
      hsos_lamU := fun t i ↦ isHSOS_of_posSemidef_quadForm (hQU t i)
      hsos_lamStep := fun t i ↦ isHSOS_of_posSemidef_quadForm (hQStep t i)
      hsos_lamMode := fun t i ↦ isHSOS_of_posSemidef_quadForm (hQMode t i)
      hsos_lamInd := fun r i ↦ isHSOS_of_posSemidef_quadForm (hQInd r i)
      hsos_initial := by
        simpa only [qf, funext hEqInit] using isHSOS_of_posSemidef_quadForm hQBInit
      hsos_unsafe := fun t ↦ by
        simpa only [qf, funext (hEqU t)] using isHSOS_of_posSemidef_quadForm (hQBU t)
      hsos_diff := fun t ↦ by
        simpa only [qf, funext (hEqStep t)] using isHSOS_of_posSemidef_quadForm (hQBStep t)
      hsos_mode := fun t ↦ by
        simpa only [qf, funext (hEqMode t)] using isHSOS_of_posSemidef_quadForm (hQBMode t)
      hsos_ind := fun r ↦ by
        simpa only [qf, funext (hEqInd r)] using isHSOS_of_posSemidef_quadForm (hQBInd r) }
  exact ⟨hsos_barrier_satisfies_timesafe hCert, hsos_barrier_safe hCert⟩

/-- Geometric sum identity for the symbolic parameter count estimate in Section 5.4
(`main.tex:508`): `∑_{j=0}^δ (2n)^j = (1 - (2n)^{δ+1}) / (1 - 2n)` for `n ≥ 1`. -/
theorem coeffCount_geom_sum {n : ℕ} (hn : 1 ≤ n) (δ : ℕ) :
    (∑ j ∈ Finset.range (δ + 1), ((2 * n : ℚ) ^ j)) =
      (1 - (2 * n : ℚ) ^ (δ + 1)) / (1 - (2 * n : ℚ)) := by
  have hne : (2 * n : ℚ) ≠ 1 := by
    have : (2 : ℚ) ≤ (2 * n : ℚ) := by exact_mod_cast (show 2 ≤ 2 * n by omega)
    linarith
  have hne' : (1 : ℚ) - (2 * n : ℚ) ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [eq_div_iff hne']
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

end Papers.arxiv_2408_07591
