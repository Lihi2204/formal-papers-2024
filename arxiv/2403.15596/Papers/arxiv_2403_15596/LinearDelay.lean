module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Discrete-Time Linear Time-Delay Propagation of Reduced Observables

This module formalizes the discrete-time linear-systems derivation of closed time-delay propagation
equations for reduced quantities of interest from `mainREVISED.tex`
(Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka, and Christine M. Isborn, *Incorporating Memory
into Propagation of 1-Electron Reduced Density Matrices*, `arXiv:2403.15596v4`), proved under
standard Lean axioms.

Working over arbitrary finite index types `nIdx` and `mIdx` over `ℂ` (supporting both vector index
types `Fin n`, `Fin m` and vectorized matrix index types `Fin N_C × Fin N_C`, `Fin K × Fin K`), we
establish:

1. **Backward state and observable propagation** (`backwardUnitaryProd`, `backwardInvProd`) for
   discrete-time linear evolutions `z (t + 1) = A t *ᵥ z t` and reduced quantities
   `y t = R *ᵥ z t`, under both unitary and general nonsingular propagators `A t`.
2. **Strided delay-coordinate observation equations** (`delayObsVec`, `delaySysMatrix`,
   `delaySysMatrixInv`), block-rank preservation, full-column-rank dimension and memory lower
   bounds, and Moore–Penrose left-inverse identities via `Matrix.pinv`.
3. **Closed linear time-delay propagation** (`delayPropagator`, `delayPropagatorBlock`,
   `delay_propagation_unitary`, `delay_propagation_sum`, `delay_propagation_inv`,
   `delay_propagation_inv_sum`), including the block-sum decomposition matching time-delayed DMD.

## Main declarations

- `Papers.arxiv_2403_15596.reduced_one_step`
- `Papers.arxiv_2403_15596.backwardUnitaryProd`,
  `Papers.arxiv_2403_15596.backwardInvProd`
- `Papers.arxiv_2403_15596.state_sub_eq_backwardUnitaryProd_mulVec`,
  `Papers.arxiv_2403_15596.obs_sub_eq_mul_backwardUnitaryProd_mulVec`
- `Papers.arxiv_2403_15596.delayObsVec`,
  `Papers.arxiv_2403_15596.delaySysMatrix`,
  `Papers.arxiv_2403_15596.delaySysMatrixInv`
- `Papers.arxiv_2403_15596.delayObsVec_eq_delaySysMatrix_mulVec`,
  `Papers.arxiv_2403_15596.pinv_mul_delaySysMatrix_eq_one`
- `Papers.arxiv_2403_15596.delayPropagator`,
  `Papers.arxiv_2403_15596.delayPropagatorBlock`,
  `Papers.arxiv_2403_15596.delay_propagation_unitary`,
  `Papers.arxiv_2403_15596.delay_propagation_sum`

## Source correspondence

- `\label{sect:generalderivs}`, `\label{eqn:motivlinsys}`, `\label{eqn:reduced}`,
  `\label{eqn:motivlinsys2}`: `Papers.arxiv_2403_15596.reduced_one_step`.
- `\label{sect:yprop}`, `\label{eqn:backprop}`:
  `Papers.arxiv_2403_15596.backwardUnitaryProd`,
  `Papers.arxiv_2403_15596.backwardInvProd`,
  `Papers.arxiv_2403_15596.backwardUnitaryProd_eq_backwardInvProd`,
  `Papers.arxiv_2403_15596.state_sub_eq_backwardInvProd_mulVec`,
  `Papers.arxiv_2403_15596.state_sub_eq_backwardUnitaryProd_mulVec`.
- `\label{eqn:usefulfact}`:
  `Papers.arxiv_2403_15596.obs_sub_eq_mul_backwardInvProd_mulVec`,
  `Papers.arxiv_2403_15596.obs_sub_eq_mul_backwardUnitaryProd_mulVec`.
- `\label{eqn:Mdef}`, `\label{eqn:Mdef2}`:
  `Papers.arxiv_2403_15596.delayObsVec`,
  `Papers.arxiv_2403_15596.delaySysMatrix`,
  `Papers.arxiv_2403_15596.delaySysMatrixInv`,
  `Papers.arxiv_2403_15596.delayObsVec_eq_delaySysMatrix_mulVec`,
  `Papers.arxiv_2403_15596.delayObsVec_eq_delaySysMatrixInv_mulVec`,
  `Papers.arxiv_2403_15596.rank_delaySysMatrix_block`,
  `Papers.arxiv_2403_15596.card_le_of_delaySysMatrix_rank_eq_card`,
  `Papers.arxiv_2403_15596.div_sub_one_le_of_delaySysMatrix_rank_eq_card`,
  `Papers.arxiv_2403_15596.pinv_mul_delaySysMatrix_eq_one`.
- `\label{eqn:propy}`, `\label{eqn:motivlinsys3}`:
  `Papers.arxiv_2403_15596.delayPropagator`,
  `Papers.arxiv_2403_15596.delayPropagatorBlock`,
  `Papers.arxiv_2403_15596.delayPropagatorInv`,
  `Papers.arxiv_2403_15596.delayPropagatorInvBlock`,
  `Papers.arxiv_2403_15596.delay_propagation_unitary`,
  `Papers.arxiv_2403_15596.delay_propagation_sum`,
  `Papers.arxiv_2403_15596.delay_propagation_inv`,
  `Papers.arxiv_2403_15596.delay_propagation_inv_sum`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2403_15596

/-! ### Discrete-time backward propagation and strided delay system -/

section OneStep

variable {nIdx mIdx : Type*} [Fintype nIdx]

/-- One-step reduced evolution identity: if `z (t + 1) = A t *ᵥ z t` and
`y (t + 1) = R *ᵥ z (t + 1)`, then `y (t + 1) = (R * A t) *ᵥ z t`. -/
theorem reduced_one_step {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {t : ℕ}
    (hz : z (t + 1) = A t *ᵥ z t) (hy : y (t + 1) = R *ᵥ z (t + 1)) :
    y (t + 1) = (R * A t) *ᵥ z t := by
  rw [hy, hz, Matrix.mulVec_mulVec]

end OneStep

section BackwardProducts

variable {nIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]

/-- Time-ordered backward conjugate-transpose product `(A (t - m))ᴴ * ⋯ * (A (t - 1))ᴴ` mapping
`z t` back to `z (t - m)` when `A` is unitary on `[t - m, t)`. -/
def backwardUnitaryProd (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) : ℕ → Matrix nIdx nIdx ℂ
  | 0 => 1
  | m + 1 => (A (t - (m + 1)))ᴴ * backwardUnitaryProd A t m

@[simp, grind =] theorem backwardUnitaryProd_zero (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) :
    backwardUnitaryProd A t 0 = 1 := by rfl

@[simp, grind =] theorem backwardUnitaryProd_succ (A : ℕ → Matrix nIdx nIdx ℂ) (t m : ℕ) :
    backwardUnitaryProd A t (m + 1) = (A (t - (m + 1)))ᴴ * backwardUnitaryProd A t m := by rfl

/-- Single-step evaluation `backwardUnitaryProd A t 1 = (A (t - 1))ᴴ`. -/
@[grind =] theorem backwardUnitaryProd_one (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) :
    backwardUnitaryProd A t 1 = (A (t - 1))ᴴ := by simp

/-- Two-step evaluation `backwardUnitaryProd A t 2 = (A (t - 2))ᴴ * (A (t - 1))ᴴ`. -/
theorem backwardUnitaryProd_two (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) :
    backwardUnitaryProd A t 2 = (A (t - 2))ᴴ * (A (t - 1))ᴴ := by simp [Nat.reduceAdd]

/-- Ordered list-product representation `∏_{j=0}^{m-1} (A (t - m + j))ᴴ` of
`backwardUnitaryProd A t m` when `m ≤ t`. -/
theorem backwardUnitaryProd_eq_list_prod (A : ℕ → Matrix nIdx nIdx ℂ) {t m : ℕ} (hm : m ≤ t) :
    backwardUnitaryProd A t m = ((List.range m).map fun j ↦ (A (t - m + j))ᴴ).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [backwardUnitaryProd_succ, ih (Nat.le_of_succ_le hm), List.range_succ_eq_map,
      List.map_cons, List.prod_cons, Nat.add_zero, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ ↦ ?_
    congr 2
    omega

/-- Time-ordered backward inverse product `(A (t - m))⁻¹ * ⋯ * (A (t - 1))⁻¹` mapping `z t` back
to `z (t - m)` when `A` is nonsingular on `[t - m, t)`. -/
noncomputable def backwardInvProd (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) : ℕ → Matrix nIdx nIdx ℂ
  | 0 => 1
  | m + 1 => (A (t - (m + 1)))⁻¹ * backwardInvProd A t m

@[simp, grind =] theorem backwardInvProd_zero (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) :
    backwardInvProd A t 0 = 1 := by rfl

@[simp, grind =] theorem backwardInvProd_succ (A : ℕ → Matrix nIdx nIdx ℂ) (t m : ℕ) :
    backwardInvProd A t (m + 1) = (A (t - (m + 1)))⁻¹ * backwardInvProd A t m := by rfl

/-- Single-step evaluation `backwardInvProd A t 1 = (A (t - 1))⁻¹`. -/
@[grind =] theorem backwardInvProd_one (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) :
    backwardInvProd A t 1 = (A (t - 1))⁻¹ := by simp

/-- Two-step evaluation `backwardInvProd A t 2 = (A (t - 2))⁻¹ * (A (t - 1))⁻¹`. -/
theorem backwardInvProd_two (A : ℕ → Matrix nIdx nIdx ℂ) (t : ℕ) :
    backwardInvProd A t 2 = (A (t - 2))⁻¹ * (A (t - 1))⁻¹ := by simp [Nat.reduceAdd]

/-- Ordered list-product representation `∏_{j=0}^{m-1} (A (t - m + j))⁻¹` of
`backwardInvProd A t m` when `m ≤ t`. -/
theorem backwardInvProd_eq_list_prod (A : ℕ → Matrix nIdx nIdx ℂ) {t m : ℕ} (hm : m ≤ t) :
    backwardInvProd A t m = ((List.range m).map fun j ↦ (A (t - m + j))⁻¹).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [backwardInvProd_succ, ih (Nat.le_of_succ_le hm), List.range_succ_eq_map,
      List.map_cons, List.prod_cons, Nat.add_zero, List.map_map]
    congr 2
    refine List.map_congr_left fun j _ ↦ ?_
    congr 2
    omega

private lemma unitary_conjTranspose_eq_inv {U : Matrix nIdx nIdx ℂ}
    (hU : U ∈ Matrix.unitaryGroup nIdx ℂ) : Uᴴ = U⁻¹ := by
  have hmul : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma isUnit_of_mem_unitaryGroup {U : Matrix nIdx nIdx ℂ}
    (hU : U ∈ Matrix.unitaryGroup nIdx ℂ) : IsUnit U := by
  have hmul : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have hmul' : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  exact ⟨⟨U, Uᴴ, hmul, hmul'⟩, rfl⟩

/-- When `A s` is unitary for every `s` in `[t - m, t)` and `m ≤ t`, `backwardUnitaryProd A t m`
coincides with `backwardInvProd A t m`. -/
theorem backwardUnitaryProd_eq_backwardInvProd {A : ℕ → Matrix nIdx nIdx ℂ} {t m : ℕ} (hm : m ≤ t)
    (hA : ∀ s, t - m ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    backwardUnitaryProd A t m = backwardInvProd A t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [backwardUnitaryProd_succ, backwardInvProd_succ,
      unitary_conjTranspose_eq_inv (hA (t - (m + 1)) le_rfl (by omega)),
      ih (Nat.le_of_succ_le hm) (fun s hs hlt ↦ hA s (by omega) hlt)]

/-- If `A s` is nonsingular on `[t - m, t)` and `m ≤ t`, then `backwardInvProd A t m` is a unit. -/
theorem isUnit_backwardInvProd {A : ℕ → Matrix nIdx nIdx ℂ} {t m : ℕ} (hm : m ≤ t)
    (hA : ∀ s, t - m ≤ s → s < t → IsUnit (A s)) : IsUnit (backwardInvProd A t m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [backwardInvProd_succ]
    have hInvUnit : IsUnit (A (t - (m + 1)))⁻¹ :=
      (Matrix.isUnit_nonsing_inv_iff).mpr (hA (t - (m + 1)) le_rfl (by omega))
    exact hInvUnit.mul (ih (Nat.le_of_succ_le hm) (fun s hs hlt ↦ hA s (by omega) hlt))

/-- If `A s` is unitary on `[t - m, t)` and `m ≤ t`, then `backwardUnitaryProd A t m` belongs to
`Matrix.unitaryGroup nIdx ℂ`. -/
theorem backwardUnitaryProd_mem_unitaryGroup {A : ℕ → Matrix nIdx nIdx ℂ} {t m : ℕ} (hm : m ≤ t)
    (hA : ∀ s, t - m ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    backwardUnitaryProd A t m ∈ Matrix.unitaryGroup nIdx ℂ := by
  induction m with
  | zero => exact Submonoid.one_mem _
  | succ m ih =>
    rw [backwardUnitaryProd_succ]
    have hAs : (A (t - (m + 1)))ᴴ ∈ Matrix.unitaryGroup nIdx ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem (hA (t - (m + 1)) le_rfl (by omega))
    exact Submonoid.mul_mem _ hAs (ih (Nat.le_of_succ_le hm) (fun s hs hlt ↦ hA s (by omega) hlt))

/-- Backward state propagation for nonsingular discrete-time linear systems: if `m ≤ t`,
`z (s + 1) = A s *ᵥ z s`, and `IsUnit (A s)` for `t - m ≤ s < t`, then
`z (t - m) = backwardInvProd A t m *ᵥ z t`. -/
theorem state_sub_eq_backwardInvProd_mulVec {A : ℕ → Matrix nIdx nIdx ℂ} {z : ℕ → nIdx → ℂ}
    {t m : ℕ} (hm : m ≤ t) (hz : ∀ s, t - m ≤ s → s < t → z (s + 1) = A s *ᵥ z s)
    (hA : ∀ s, t - m ≤ s → s < t → IsUnit (A s)) :
    z (t - m) = backwardInvProd A t m *ᵥ z t := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ t := Nat.le_of_succ_le hm
    have hlt : t - (m + 1) < t := by omega
    have hstep : z (t - m) = A (t - (m + 1)) *ᵥ z (t - (m + 1)) := by
      have hsub : t - m = t - (m + 1) + 1 := by omega
      exact hsub ▸ hz (t - (m + 1)) le_rfl hlt
    have hdet : IsUnit (A (t - (m + 1))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hA (t - (m + 1)) le_rfl hlt)
    calc z (t - (m + 1))
        = (1 : Matrix nIdx nIdx ℂ) *ᵥ z (t - (m + 1)) := (Matrix.one_mulVec _).symm
      _ = ((A (t - (m + 1)))⁻¹ * A (t - (m + 1))) *ᵥ z (t - (m + 1)) := by
          rw [(A (t - (m + 1))).nonsing_inv_mul hdet]
      _ = (A (t - (m + 1)))⁻¹ *ᵥ z (t - m) := by rw [← Matrix.mulVec_mulVec, ← hstep]
      _ = (A (t - (m + 1)))⁻¹ *ᵥ (backwardInvProd A t m *ᵥ z t) := by
          rw [ih hm' (fun s hs hs' ↦ hz s (by omega) hs') (fun s hs hs' ↦ hA s (by omega) hs')]
      _ = backwardInvProd A t (m + 1) *ᵥ z t := by
          rw [backwardInvProd_succ, Matrix.mulVec_mulVec]

/-- Backward state propagation for unitary discrete-time linear systems: if `m ≤ t`,
`z (s + 1) = A s *ᵥ z s`, and `A s ∈ Matrix.unitaryGroup nIdx ℂ` for `t - m ≤ s < t`, then
`z (t - m) = backwardUnitaryProd A t m *ᵥ z t`. -/
theorem state_sub_eq_backwardUnitaryProd_mulVec {A : ℕ → Matrix nIdx nIdx ℂ} {z : ℕ → nIdx → ℂ}
    {t m : ℕ} (hm : m ≤ t) (hz : ∀ s, t - m ≤ s → s < t → z (s + 1) = A s *ᵥ z s)
    (hA : ∀ s, t - m ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    z (t - m) = backwardUnitaryProd A t m *ᵥ z t := by
  rw [backwardUnitaryProd_eq_backwardInvProd hm hA]
  exact state_sub_eq_backwardInvProd_mulVec hm hz fun s hs hlt ↦
    isUnit_of_mem_unitaryGroup (hA s hs hlt)

end BackwardProducts

section PastObservableAndDelaySystem

variable {nIdx mIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]

/-- Past reduced-observable identity for nonsingular propagators: for `m ≤ t`,
`y (t - m) = (R * backwardInvProd A t m) *ᵥ z t`. -/
theorem obs_sub_eq_mul_backwardInvProd_mulVec {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {t m : ℕ} (hm : m ≤ t)
    (hz : ∀ s, t - m ≤ s → s < t → z (s + 1) = A s *ᵥ z s) (hy : y (t - m) = R *ᵥ z (t - m))
    (hA : ∀ s, t - m ≤ s → s < t → IsUnit (A s)) :
    y (t - m) = (R * backwardInvProd A t m) *ᵥ z t := by
  rw [hy, state_sub_eq_backwardInvProd_mulVec hm hz hA, Matrix.mulVec_mulVec]

/-- Past reduced-observable identity for unitary propagators: for `m ≤ t`,
`y (t - m) = (R * backwardUnitaryProd A t m) *ᵥ z t`. -/
theorem obs_sub_eq_mul_backwardUnitaryProd_mulVec {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {t m : ℕ} (hm : m ≤ t)
    (hz : ∀ s, t - m ≤ s → s < t → z (s + 1) = A s *ᵥ z s) (hy : y (t - m) = R *ᵥ z (t - m))
    (hA : ∀ s, t - m ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    y (t - m) = (R * backwardUnitaryProd A t m) *ᵥ z t := by
  rw [hy, state_sub_eq_backwardUnitaryProd_mulVec hm hz hA, Matrix.mulVec_mulVec]

end PastObservableAndDelaySystem

section DelayObsVec

variable {mIdx : Type*}

/-- Strided stacked delay vector `Y_l(t)` collecting `[y(t), y(t - k), ..., y(t - l * k)]ᵀ`
indexed by `Fin (l + 1) × mIdx`. -/
def delayObsVec (y : ℕ → mIdx → ℂ) (l k t : ℕ) : Fin (l + 1) × mIdx → ℂ :=
  fun ji ↦ y (t - ji.1.val * k) ji.2

theorem delayObsVec_def (y : ℕ → mIdx → ℂ) (l k t : ℕ) :
    delayObsVec y l k t = fun ji ↦ y (t - ji.1.val * k) ji.2 := by rfl

@[simp, grind =] theorem delayObsVec_apply (y : ℕ → mIdx → ℂ) (l k t : ℕ)
    (ji : Fin (l + 1) × mIdx) : delayObsVec y l k t ji = y (t - ji.1.val * k) ji.2 := by rfl

end DelayObsVec

section DelaySysMatrix

variable {nIdx mIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]

/-- Stacked delay system matrix `M(t)` of size `(Fin (l + 1) × mIdx) × nIdx` whose `j`-th block row
is `R * backwardUnitaryProd A t (j * k)`. -/
def delaySysMatrix (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) :
    Matrix (Fin (l + 1) × mIdx) nIdx ℂ :=
  Matrix.of fun ji col ↦ (R * backwardUnitaryProd A t (ji.1.val * k)) ji.2 col

theorem delaySysMatrix_def (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) :
    delaySysMatrix R A l k t =
      Matrix.of fun ji col ↦ (R * backwardUnitaryProd A t (ji.1.val * k)) ji.2 col := by rfl

@[simp, grind =] theorem delaySysMatrix_apply (R : Matrix mIdx nIdx ℂ)
    (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) (ji : Fin (l + 1) × mIdx) (col : nIdx) :
    delaySysMatrix R A l k t ji col =
      (R * backwardUnitaryProd A t (ji.1.val * k)) ji.2 col := by rfl

/-- Nonsingular variant of `delaySysMatrix` whose `j`-th block row is
`R * backwardInvProd A t (j * k)`. -/
noncomputable def delaySysMatrixInv (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) : Matrix (Fin (l + 1) × mIdx) nIdx ℂ :=
  Matrix.of fun ji col ↦ (R * backwardInvProd A t (ji.1.val * k)) ji.2 col

theorem delaySysMatrixInv_def (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) :
    delaySysMatrixInv R A l k t =
      Matrix.of fun ji col ↦ (R * backwardInvProd A t (ji.1.val * k)) ji.2 col := by rfl

@[simp, grind =] theorem delaySysMatrixInv_apply (R : Matrix mIdx nIdx ℂ)
    (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) (ji : Fin (l + 1) × mIdx) (col : nIdx) :
    delaySysMatrixInv R A l k t ji col = (R * backwardInvProd A t (ji.1.val * k)) ji.2 col := by
  rfl

private lemma delay_offset_le {l k : ℕ} (j : Fin (l + 1)) : j.val * k ≤ l * k :=
  Nat.mul_le_mul_right k (Nat.lt_succ_iff.mp j.isLt)

/-- When `A` is unitary on `[t - l * k, t)` and `l * k ≤ t`, `delaySysMatrix` coincides with
`delaySysMatrixInv`. -/
theorem delaySysMatrix_eq_delaySysMatrixInv (R : Matrix mIdx nIdx ℂ)
    {A : ℕ → Matrix nIdx nIdx ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hA : ∀ s, t - l * k ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    delaySysMatrix R A l k t = delaySysMatrixInv R A l k t := by
  ext ji col
  have hjk : ji.1.val * k ≤ l * k := delay_offset_le ji.1
  rw [delaySysMatrix_apply, delaySysMatrixInv_apply,
    backwardUnitaryProd_eq_backwardInvProd (hjk.trans hlk)
      (fun s hs hlt ↦ hA s ((Nat.sub_le_sub_left hjk t).trans hs) hlt)]

/-- Stacked strided observation equation `Y_l(t) = M(t) *ᵥ z(t)` for general nonsingular
propagators `A` on `[t - l * k, t)`. -/
theorem delayObsVec_eq_delaySysMatrixInv_mulVec {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {l k t : ℕ}
    (hlk : l * k ≤ t) (hz : ∀ s, t - l * k ≤ s → s < t → z (s + 1) = A s *ᵥ z s)
    (hy : ∀ s, t - l * k ≤ s → s ≤ t → y s = R *ᵥ z s)
    (hA : ∀ s, t - l * k ≤ s → s < t → IsUnit (A s)) :
    delayObsVec y l k t = delaySysMatrixInv R A l k t *ᵥ z t := by
  ext ji
  have hjk : ji.1.val * k ≤ l * k := delay_offset_le ji.1
  have hsub : t - l * k ≤ t - ji.1.val * k := Nat.sub_le_sub_left hjk t
  have hobs := obs_sub_eq_mul_backwardInvProd_mulVec (m := ji.1.val * k) (hjk.trans hlk)
    (fun s hs hlt ↦ hz s (hsub.trans hs) hlt)
    (hy (t - ji.1.val * k) hsub (Nat.sub_le t _))
    (fun s hs hlt ↦ hA s (hsub.trans hs) hlt)
  simpa only [delayObsVec_apply, Matrix.mulVec, dotProduct, delaySysMatrixInv_apply] using
    congrFun hobs ji.2

/-- Stacked strided observation equation `Y_l(t) = M(t) *ᵥ z(t)` for unitary propagators `A` on
`[t - l * k, t)`. -/
theorem delayObsVec_eq_delaySysMatrix_mulVec {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {l k t : ℕ}
    (hlk : l * k ≤ t) (hz : ∀ s, t - l * k ≤ s → s < t → z (s + 1) = A s *ᵥ z s)
    (hy : ∀ s, t - l * k ≤ s → s ≤ t → y s = R *ᵥ z s)
    (hA : ∀ s, t - l * k ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    delayObsVec y l k t = delaySysMatrix R A l k t *ᵥ z t := by
  rw [delaySysMatrix_eq_delaySysMatrixInv R hlk hA]
  exact delayObsVec_eq_delaySysMatrixInv_mulVec hlk hz hy fun s hs hlt ↦
    isUnit_of_mem_unitaryGroup (hA s hs hlt)

end DelaySysMatrix

section RankAndLeftInverse

private lemma rank_mul_of_isUnit_right {mIdx nIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]
    (R : Matrix mIdx nIdx ℂ) {U : Matrix nIdx nIdx ℂ} (hU : IsUnit U) :
    (R * U).rank = R.rank := by
  have hdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  refine le_antisymm (Matrix.rank_mul_le_left R U) ?_
  calc R.rank = (R * (U * U⁻¹)).rank := by rw [U.mul_nonsing_inv hdet, Matrix.mul_one]
    _ = ((R * U) * U⁻¹).rank := by rw [Matrix.mul_assoc]
    _ ≤ (R * U).rank := Matrix.rank_mul_le_left (R * U) U⁻¹

/-- Moore–Penrose left-inverse identity `M.pinv * M = 1` for any complex matrix `M` achieving full
column rank `Fintype.card nIdx`. -/
theorem pinv_mul_self_of_rank_eq_card {rowIdx nIdx : Type*} [Fintype rowIdx] [Fintype nIdx]
    [DecidableEq nIdx] {M : Matrix rowIdx nIdx ℂ} (hrank : M.rank = Fintype.card nIdx) :
    M.pinv * M = 1 := by
  have hInj : Function.Injective M.mulVec := (Matrix.rank_eq_card_iff_mulVec_injective M).mp hrank
  have hGram : IsUnit (Mᴴ * M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card M).mpr hrank)
  rw [Matrix.pinv_eq_of_mulVec_injective hInj, Matrix.mul_assoc, (Mᴴ * M).nonsing_inv_mul hGram]

variable {nIdx mIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]

/-- Right-multiplying `R` by `backwardInvProd A t m` preserves matrix rank when `A` is nonsingular
on `[t - m, t)` and `m ≤ t`. -/
theorem rank_mul_backwardInvProd (R : Matrix mIdx nIdx ℂ) {A : ℕ → Matrix nIdx nIdx ℂ}
    {t m : ℕ} (hm : m ≤ t) (hA : ∀ s, t - m ≤ s → s < t → IsUnit (A s)) :
    (R * backwardInvProd A t m).rank = R.rank :=
  rank_mul_of_isUnit_right R (isUnit_backwardInvProd hm hA)

/-- Right-multiplying `R` by `backwardUnitaryProd A t m` preserves matrix rank when `A` is unitary
on `[t - m, t)` and `m ≤ t`. -/
theorem rank_mul_backwardUnitaryProd (R : Matrix mIdx nIdx ℂ) {A : ℕ → Matrix nIdx nIdx ℂ}
    {t m : ℕ} (hm : m ≤ t) (hA : ∀ s, t - m ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    (R * backwardUnitaryProd A t m).rank = R.rank :=
  rank_mul_of_isUnit_right R
    (isUnit_of_mem_unitaryGroup (backwardUnitaryProd_mem_unitaryGroup hm hA))

/-- Every `j`-th block `R * backwardUnitaryProd A t (j * k)` of `delaySysMatrix R A l k t` has
rank equal to `R.rank` when `l * k ≤ t` and `A` is unitary on `[t - l * k, t)`. -/
theorem rank_delaySysMatrix_block (R : Matrix mIdx nIdx ℂ) {A : ℕ → Matrix nIdx nIdx ℂ}
    {l k t : ℕ} (hlk : l * k ≤ t)
    (hA : ∀ s, t - l * k ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) (j : Fin (l + 1)) :
    (R * backwardUnitaryProd A t (j.val * k)).rank = R.rank := by
  have hjk : j.val * k ≤ l * k := delay_offset_le j
  exact rank_mul_backwardUnitaryProd R (hjk.trans hlk) fun s hs hlt ↦
    hA s ((Nat.sub_le_sub_left hjk t).trans hs) hlt

variable [Fintype mIdx]

/-- Necessary row-dimension bound `Fintype.card nIdx ≤ (l + 1) * Fintype.card mIdx` whenever
`delaySysMatrix R A l k t` achieves full column rank `Fintype.card nIdx`. -/
theorem card_le_of_delaySysMatrix_rank_eq_card {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {l k t : ℕ}
    (hrank : (delaySysMatrix R A l k t).rank = Fintype.card nIdx) :
    Fintype.card nIdx ≤ (l + 1) * Fintype.card mIdx := by
  calc Fintype.card nIdx = (delaySysMatrix R A l k t).rank := hrank.symm
    _ ≤ Fintype.card (Fin (l + 1) × mIdx) := (delaySysMatrix R A l k t).rank_le_card_height
    _ = (l + 1) * Fintype.card mIdx := by rw [Fintype.card_prod, Fintype.card_fin]

/-- Necessary row-dimension bound `Fintype.card nIdx ≤ (l + 1) * Fintype.card mIdx` whenever
`delaySysMatrixInv R A l k t` achieves full column rank `Fintype.card nIdx`. -/
theorem card_le_of_delaySysMatrixInv_rank_eq_card {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {l k t : ℕ}
    (hrank : (delaySysMatrixInv R A l k t).rank = Fintype.card nIdx) :
    Fintype.card nIdx ≤ (l + 1) * Fintype.card mIdx := by
  calc Fintype.card nIdx = (delaySysMatrixInv R A l k t).rank := hrank.symm
    _ ≤ Fintype.card (Fin (l + 1) × mIdx) := (delaySysMatrixInv R A l k t).rank_le_card_height
    _ = (l + 1) * Fintype.card mIdx := by rw [Fintype.card_prod, Fintype.card_fin]

/-- Memory-length lower bound `Fintype.card nIdx / Fintype.card mIdx - 1 ≤ l` when
`0 < Fintype.card mIdx` and `delaySysMatrix R A l k t` has full column rank `Fintype.card nIdx`. -/
theorem div_sub_one_le_of_delaySysMatrix_rank_eq_card {R : Matrix mIdx nIdx ℂ}
    {A : ℕ → Matrix nIdx nIdx ℂ} {l k t : ℕ} (hm : 0 < Fintype.card mIdx)
    (hrank : (delaySysMatrix R A l k t).rank = Fintype.card nIdx) :
    Fintype.card nIdx / Fintype.card mIdx - 1 ≤ l := by
  have hle : Fintype.card nIdx ≤ (l + 1) * Fintype.card mIdx :=
    card_le_of_delaySysMatrix_rank_eq_card hrank
  have hdiv : Fintype.card nIdx / Fintype.card mIdx ≤ l + 1 := by
    calc Fintype.card nIdx / Fintype.card mIdx
        ≤ ((l + 1) * Fintype.card mIdx) / Fintype.card mIdx := Nat.div_le_div_right hle
      _ = l + 1 := Nat.mul_div_cancel (l + 1) hm
  omega

/-- Moore–Penrose left-inverse identity `M(t).pinv * M(t) = 1` when `delaySysMatrix R A l k t` has
full column rank `Fintype.card nIdx`. -/
theorem pinv_mul_delaySysMatrix_eq_one {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {l k t : ℕ} (hrank : (delaySysMatrix R A l k t).rank = Fintype.card nIdx) :
    (delaySysMatrix R A l k t).pinv * delaySysMatrix R A l k t = 1 :=
  pinv_mul_self_of_rank_eq_card hrank

/-- Moore–Penrose left-inverse identity `M(t).pinv * M(t) = 1` when `delaySysMatrixInv R A l k t`
has full column rank `Fintype.card nIdx`. -/
theorem pinv_mul_delaySysMatrixInv_eq_one {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {l k t : ℕ} (hrank : (delaySysMatrixInv R A l k t).rank = Fintype.card nIdx) :
    (delaySysMatrixInv R A l k t).pinv * delaySysMatrixInv R A l k t = 1 :=
  pinv_mul_self_of_rank_eq_card hrank

end RankAndLeftInverse

section DelayPropagation

variable {nIdx mIdx : Type*} [Fintype nIdx] [DecidableEq nIdx] [Fintype mIdx]

/-- Closed linear time-delay propagator `S(t) = R * A(t) * M(t)⁺` built from `delaySysMatrix`. -/
noncomputable def delayPropagator (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) : Matrix mIdx (Fin (l + 1) × mIdx) ℂ :=
  R * A t * (delaySysMatrix R A l k t).pinv

theorem delayPropagator_def (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) :
    delayPropagator R A l k t = R * A t * (delaySysMatrix R A l k t).pinv := by rfl

/-- `j`-th `mIdx × mIdx` delay block `S_j(t)` of `delayPropagator R A l k t`. -/
noncomputable def delayPropagatorBlock (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) (j : Fin (l + 1)) : Matrix mIdx mIdx ℂ :=
  Matrix.of fun r c ↦ delayPropagator R A l k t r (j, c)

theorem delayPropagatorBlock_def (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) (j : Fin (l + 1)) :
    delayPropagatorBlock R A l k t j =
      Matrix.of fun r c ↦ delayPropagator R A l k t r (j, c) := by rfl

@[simp, grind =] theorem delayPropagatorBlock_apply (R : Matrix mIdx nIdx ℂ)
    (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) (j : Fin (l + 1)) (r c : mIdx) :
    delayPropagatorBlock R A l k t j r c = delayPropagator R A l k t r (j, c) := by rfl

/-- General nonsingular closed linear time-delay propagator `R * A(t) * M_inv(t)⁺`. -/
noncomputable def delayPropagatorInv (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) : Matrix mIdx (Fin (l + 1) × mIdx) ℂ :=
  R * A t * (delaySysMatrixInv R A l k t).pinv

theorem delayPropagatorInv_def (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) :
    delayPropagatorInv R A l k t = R * A t * (delaySysMatrixInv R A l k t).pinv := by rfl

/-- `j`-th `mIdx × mIdx` delay block of `delayPropagatorInv R A l k t`. -/
noncomputable def delayPropagatorInvBlock (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) (j : Fin (l + 1)) : Matrix mIdx mIdx ℂ :=
  Matrix.of fun r c ↦ delayPropagatorInv R A l k t r (j, c)

theorem delayPropagatorInvBlock_def (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ)
    (l k t : ℕ) (j : Fin (l + 1)) :
    delayPropagatorInvBlock R A l k t j =
      Matrix.of fun r c ↦ delayPropagatorInv R A l k t r (j, c) := by rfl

@[simp, grind =] theorem delayPropagatorInvBlock_apply (R : Matrix mIdx nIdx ℂ)
    (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ) (j : Fin (l + 1)) (r c : mIdx) :
    delayPropagatorInvBlock R A l k t j r c = delayPropagatorInv R A l k t r (j, c) := by rfl

/-- When `A` is unitary on `[t - l * k, t)` and `l * k ≤ t`, `delayPropagator` coincides with
`delayPropagatorInv`. -/
theorem delayPropagator_eq_delayPropagatorInv (R : Matrix mIdx nIdx ℂ)
    {A : ℕ → Matrix nIdx nIdx ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hA : ∀ s, t - l * k ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ) :
    delayPropagator R A l k t = delayPropagatorInv R A l k t := by
  rw [delayPropagator_def, delayPropagatorInv_def, delaySysMatrix_eq_delaySysMatrixInv R hlk hA]

/-- DMD block-sum decomposition `S(t) *ᵥ Y_l(t) = ∑_{j=0}^l S_j(t) *ᵥ y(t - j * k)`. -/
theorem delayPropagator_mulVec_delayObsVec (R : Matrix mIdx nIdx ℂ)
    (A : ℕ → Matrix nIdx nIdx ℂ) (y : ℕ → mIdx → ℂ) (l k t : ℕ) :
    delayPropagator R A l k t *ᵥ delayObsVec y l k t =
      ∑ j : Fin (l + 1), delayPropagatorBlock R A l k t j *ᵥ y (t - j.val * k) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, delayObsVec_apply,
    Finset.sum_apply, delayPropagatorBlock_apply]

/-- DMD block-sum decomposition for `delayPropagatorInv`. -/
theorem delayPropagatorInv_mulVec_delayObsVec (R : Matrix mIdx nIdx ℂ)
    (A : ℕ → Matrix nIdx nIdx ℂ) (y : ℕ → mIdx → ℂ) (l k t : ℕ) :
    delayPropagatorInv R A l k t *ᵥ delayObsVec y l k t =
      ∑ j : Fin (l + 1), delayPropagatorInvBlock R A l k t j *ᵥ y (t - j.val * k) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, delayObsVec_apply,
    Finset.sum_apply, delayPropagatorInvBlock_apply]

/-- **Self-contained linear time-delay propagation (nonsingular propagator).** If `l * k ≤ t`,
`z (s + 1) = A s *ᵥ z s` for `s ≤ t`, `y s = R *ᵥ z s` for `s ≤ t + 1`, `A s` is nonsingular on
`[t - l * k, t)`, and `delaySysMatrixInv R A l k t` has full column rank `Fintype.card nIdx`, then
`y (t + 1) = delayPropagatorInv R A l k t *ᵥ delayObsVec y l k t`. -/
theorem delay_propagation_inv {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hz : ∀ s ≤ t, z (s + 1) = A s *ᵥ z s) (hy : ∀ s ≤ t + 1, y s = R *ᵥ z s)
    (hA : ∀ s, t - l * k ≤ s → s < t → IsUnit (A s))
    (hrank : (delaySysMatrixInv R A l k t).rank = Fintype.card nIdx) :
    y (t + 1) = delayPropagatorInv R A l k t *ᵥ delayObsVec y l k t := by
  have hY : delayObsVec y l k t = delaySysMatrixInv R A l k t *ᵥ z t :=
    delayObsVec_eq_delaySysMatrixInv_mulVec hlk (fun s _ hlt ↦ hz s (Nat.le_of_lt hlt))
      (fun s _ hle ↦ hy s (hle.trans (Nat.le_succ t))) hA
  rw [hY, delayPropagatorInv_def, Matrix.mulVec_mulVec, Matrix.mul_assoc (R * A t),
    pinv_mul_delaySysMatrixInv_eq_one hrank, Matrix.mul_one,
    ← reduced_one_step (hz t le_rfl) (hy (t + 1) le_rfl)]

/-- **DMD-form block-sum linear time-delay propagation (nonsingular propagator).** Under the
hypotheses of `delay_propagation_inv`,
`y (t + 1) = ∑ j : Fin (l + 1), delayPropagatorInvBlock R A l k t j *ᵥ y (t - j.val * k)`. -/
theorem delay_propagation_inv_sum {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hz : ∀ s ≤ t, z (s + 1) = A s *ᵥ z s) (hy : ∀ s ≤ t + 1, y s = R *ᵥ z s)
    (hA : ∀ s, t - l * k ≤ s → s < t → IsUnit (A s))
    (hrank : (delaySysMatrixInv R A l k t).rank = Fintype.card nIdx) :
    y (t + 1) = ∑ j : Fin (l + 1), delayPropagatorInvBlock R A l k t j *ᵥ y (t - j.val * k) := by
  rw [delay_propagation_inv hlk hz hy hA hrank, delayPropagatorInv_mulVec_delayObsVec]

/-- **Self-contained linear time-delay propagation (unitary propagator).** If `l * k ≤ t`,
`z (s + 1) = A s *ᵥ z s` for `s ≤ t`, `y s = R *ᵥ z s` for `s ≤ t + 1`, `A s` is unitary on
`[t - l * k, t)`, and `delaySysMatrix R A l k t` has full column rank `Fintype.card nIdx`, then
`y (t + 1) = delayPropagator R A l k t *ᵥ delayObsVec y l k t`. -/
theorem delay_propagation_unitary {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hz : ∀ s ≤ t, z (s + 1) = A s *ᵥ z s) (hy : ∀ s ≤ t + 1, y s = R *ᵥ z s)
    (hA : ∀ s, t - l * k ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ)
    (hrank : (delaySysMatrix R A l k t).rank = Fintype.card nIdx) :
    y (t + 1) = delayPropagator R A l k t *ᵥ delayObsVec y l k t := by
  have hM := delaySysMatrix_eq_delaySysMatrixInv R hlk hA
  rw [delayPropagator_eq_delayPropagatorInv R hlk hA]
  exact delay_propagation_inv hlk hz hy
    (fun s hs hlt ↦ isUnit_of_mem_unitaryGroup (hA s hs hlt)) (hM ▸ hrank)

/-- **DMD-form block-sum linear time-delay propagation (unitary propagator).** Under the hypotheses
of `delay_propagation_unitary`,
`y (t + 1) = ∑ j : Fin (l + 1), delayPropagatorBlock R A l k t j *ᵥ y (t - j.val * k)`. -/
theorem delay_propagation_sum {R : Matrix mIdx nIdx ℂ} {A : ℕ → Matrix nIdx nIdx ℂ}
    {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {l k t : ℕ} (hlk : l * k ≤ t)
    (hz : ∀ s ≤ t, z (s + 1) = A s *ᵥ z s) (hy : ∀ s ≤ t + 1, y s = R *ᵥ z s)
    (hA : ∀ s, t - l * k ≤ s → s < t → A s ∈ Matrix.unitaryGroup nIdx ℂ)
    (hrank : (delaySysMatrix R A l k t).rank = Fintype.card nIdx) :
    y (t + 1) = ∑ j : Fin (l + 1), delayPropagatorBlock R A l k t j *ᵥ y (t - j.val * k) := by
  rw [delay_propagation_unitary hlk hz hy hA hrank, delayPropagator_mulVec_delayObsVec]

end DelayPropagation

end Papers.arxiv_2403_15596
