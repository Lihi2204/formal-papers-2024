module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2412_10667.PMR
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Combination of Unitaries, Oblivious Amplitude Amplification, and `z`-Dependent Extension

This module formalizes Section 3.1 (Fig. 1, Oblivious Amplitude Amplification and density-matrix
trace-out bound), Section 3.3.1 (Eqs. `eq:psi0`–`eq:s`), Section 3.4 (end-to-end simulation
accuracy with near-optimal precision scaling), and Section 3.5 (Eqs. (30)–(31), general
`z`-dependent hopping decomposition and counterexample to halving `Γ Δt`) of Amir Kalev and
Itay Hen, *A simple quantum simulation algorithm with near-optimal precision scaling*
(`arXiv:2412.10667`).

## Main definitions

* `lcuSelectMatrix`: controlled select unitary `U_C = ∑_a |a⟩⟨a| ⊗ V_a`.
* `lcuWalk`: LCU walk operator `W = (B† ⊗ I) U_C (B ⊗ I)` (Fig. 1(a)).
* `ancillaBlock`: post-selected system block `(⟨e0| ⊗ I) W (|e0⟩ ⊗ I)`.
* `ancillaProj`, `ancillaReflect`, `oaaOperator`: projector `P = |0⟩⟨0| ⊗ I`, reflection
  `R = (I - 2 |0⟩⟨0|) ⊗ I`, and OAA unitary `A = -W R W† R W` (Section 3.1, Fig. 1(b)).
* `PMRLcuIndex`, `lcuNormalization`, `pmrLcuState`: ancilla index, normalization `s` (Eq. `eq:s`),
  and prepared state `|\psi_0⟩` (Eq. `eq:psi0`).
* `stepUnitaryZDep`, `selectUnitaryZDep`: Section 3.5 `z`-dependent phase-split unitaries.

## Main results

* `exists_unitary_prep_state`: constructive Householder existence of a state-preparation unitary
  `B ∈ unitaryGroup α ℂ` mapping `|e0⟩` to any unit vector `ψ`.
* `ancillaBlock_lcuWalk`, `pmr_lcu_block_encoding`: exact LCU block-encoding of
  `s⁻¹ • \widetilde{U}`.
* `ancillaBlock_oaaOperator`, `oaa_exact_of_unitary`: exact OAA identity `⟨0|A|0⟩ = 3 M - 4 M M† M`
  and exact recovery when `M = (1/2) U`.
* `l2_opNorm_oaa_sub_unitary_le`, `oaa_density_matrix_bound`: spectral-norm and density-matrix
  partial-trace perturbation bounds for OAA (Section 3.1).
* `pmr_lcu_oaa_single_step_accuracy`, `pmr_lcu_oaa_simulation_accuracy`: end-to-end single-step
  and `r`-step PMR+LCU+OAA accuracy theorems with near-optimal `Q` and `K = 2^κ` scaling.
* `complex_unit_disc_eq_avg_phases`, `zdep_lcu_block_encoding`, `counterexample_zdep_half_gamma`:
  Section 3.5 `z`-dependent extension and disproof of simultaneously halving `Γ Δt` on line 433.
-/

public section

namespace Papers.arxiv_2412_10667

open Complex Finset Matrix Cslib.Quantum
open scoped BigOperators Matrix.Norms.L2Operator Kronecker

/-! ### Constructive state-preparation unitary via Householder reflection -/

/-- For any unit vector `ψ : EuclideanSpace ℂ α` and basis state `e0 : α`, there exists a
unitary matrix `B ∈ Matrix.unitaryGroup α ℂ` whose `e0`-th column is `ψ` (`B |e0⟩ = |ψ⟩`). -/
theorem exists_unitary_prep_state {α : Type*} [Fintype α] [DecidableEq α]
    (e0 : α) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    ∃ B : Matrix α α ℂ, B ∈ Matrix.unitaryGroup α ℂ ∧ ∀ a : α, B a e0 = ψ.ofLp a := by
  have hsum_sq : ∑ a : α, ‖ψ.ofLp a‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow] at h1
    simpa [Real.norm_eq_abs] using h1.symm
  set c : ℂ := ψ.ofLp e0
  set r : ℝ := ‖c‖
  have hr_nonneg : 0 ≤ r := norm_nonneg c
  have hr_le_one : r ≤ 1 := by
    have h := PiLp.norm_apply_le ψ e0
    rwa [hψ] at h
  set φ : ℂ := if c = 0 then 1 else c / (r : ℂ)
  have hφ_norm : ‖φ‖ = 1 := by
    dsimp only [φ]
    split_ifs with hc
    · simp
    · have hrpos : 0 < r := norm_pos_iff.mpr hc
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nonneg, div_self hrpos.ne']
  have hφ_star : star φ * φ = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', hφ_norm]; simp
  have hφ_mul_star : φ * star φ = 1 := by rw [mul_comm, hφ_star]
  have hc_eq : c = φ * (r : ℂ) := by
    dsimp only [φ]
    split_ifs with hc
    · simp [r, hc]
    · have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hc).ne'
      exact (div_mul_cancel₀ c hrc).symm
  by_cases hr1 : r = 1
  · -- `‖ψ e0‖ = 1`: all other coordinates vanish, so `B = φ • 1` works
    have hother : ∀ a : α, a ≠ e0 → ψ.ofLp a = 0 := by
      have hrest : ∑ a ∈ Finset.univ.erase e0, ‖ψ.ofLp a‖ ^ 2 = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun a ↦ ‖ψ.ofLp a‖ ^ 2) (Finset.mem_univ e0)
        rw [hsum_sq] at hadd
        have hce : ‖ψ.ofLp e0‖ ^ 2 = 1 := by change r ^ 2 = 1; rw [hr1, one_pow]
        linarith
      intro a ha
      have hmem : a ∈ Finset.univ.erase e0 := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have hle := Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖ψ.ofLp b‖) hmem
      have hsq0 : ‖ψ.ofLp a‖ ^ 2 = 0 := le_antisymm (hle.trans_eq hrest) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    refine ⟨φ • (1 : Matrix α α ℂ), ?_, fun a ↦ ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        hφ_star, one_smul]
    · rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases ha : a = e0
      · subst ha; simp [show ψ.ofLp a = c from rfl, hc_eq, hr1]
      · simp [ha, hother a ha]
  · -- `r < 1`: Householder reflection `H = 1 - (1 - r)⁻¹ |v⟩⟨v|` with `v = ψ - φ |e0⟩`
    have hr_lt : r < 1 := lt_of_le_of_ne hr_le_one hr1
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    set v : EuclideanSpace ℂ α := WithLp.toLp 2 fun a ↦ ψ.ofLp a - if a = e0 then φ else 0
    have hv_e0 : v.ofLp e0 = φ * (((r - 1 : ℝ) : ℂ)) := by
      change ψ.ofLp e0 - (if e0 = e0 then φ else 0) = _
      simp only [↓reduceIte]
      change c - φ = _
      rw [hc_eq]; push_cast; ring
    have hv_e0_star : star (v.ofLp e0) = ((r - 1 : ℝ) : ℂ) * starRingEnd ℂ φ := by
      rw [hv_e0, star_mul', RCLike.star_def, Complex.conj_ofReal]
      exact mul_comm _ _
    have hv_norm_sq : ∑ a : α, star (v.ofLp a) * v.ofLp a = ((2 * (1 - r) : ℝ) : ℂ) := by
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun a ↦ star (v.ofLp a) * v.ofLp a) (Finset.mem_univ e0)).symm
      rw [hsplit]
      have hterm0 : star (v.ofLp e0) * v.ofLp e0 = (((1 - r) ^ 2 : ℝ) : ℂ) := by
        rw [hv_e0_star, hv_e0]
        have : star φ * φ = 1 := hφ_star
        calc
          ((r - 1 : ℝ) : ℂ) * starRingEnd ℂ φ * (φ * ((r - 1 : ℝ) : ℂ))
            = (star φ * φ) * (((r - 1 : ℝ) : ℂ) * ((r - 1 : ℝ) : ℂ)) := by
                simp only [RCLike.star_def]; ring
          _ = (((1 - r) ^ 2 : ℝ) : ℂ) := by rw [this, one_mul]; push_cast; ring
      have hrest : ∑ a ∈ Finset.univ.erase e0, star (v.ofLp a) * v.ofLp a =
          ((1 - r ^ 2 : ℝ) : ℂ) := by
        have hterm (a : α) (ha : a ∈ Finset.univ.erase e0) :
            star (v.ofLp a) * v.ofLp a = ((‖ψ.ofLp a‖ ^ 2 : ℝ) : ℂ) := by
          have hne : a ≠ e0 := (Finset.mem_erase.mp ha).1
          have hva : v.ofLp a = ψ.ofLp a := by
            change ψ.ofLp a - (if a = e0 then φ else 0) = ψ.ofLp a
            simp [hne]
          rw [hva, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
        congr 1
        have hadd := Finset.add_sum_erase Finset.univ (fun a ↦ ‖ψ.ofLp a‖ ^ 2) (Finset.mem_univ e0)
        rw [hsum_sq] at hadd
        have hce : ‖ψ.ofLp e0‖ ^ 2 = r ^ 2 := rfl
        linarith
      rw [hterm0, hrest]; push_cast; ring
    set Href : Matrix α α ℂ :=
      (1 : Matrix α α ℂ) - (((1 - r)⁻¹ : ℝ) : ℂ) • pureState v
    have hHref_herm : Href.IsHermitian := by
      unfold Matrix.IsHermitian
      dsimp only [Href]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        RCLike.star_def, Complex.conj_ofReal]
      have hp_herm : (pureState v)ᴴ = pureState v := by
        ext i j
        rw [Matrix.conjTranspose_apply, pureState_apply, pureState_apply]
        simp [mul_comm]
      rw [hp_herm]
    have hp_sq : pureState v * pureState v = ((2 * (1 - r) : ℝ) : ℂ) • pureState v := by
      ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul]
      simp_rw [pureState_apply]
      have hfactor : ∑ k : α, v.ofLp i * star (v.ofLp k) * (v.ofLp k * star (v.ofLp j)) =
          (∑ k : α, star (v.ofLp k) * v.ofLp k) * (v.ofLp i * star (v.ofLp j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfactor, hv_norm_sq]
    have hHref_sq : Href * Href = 1 := by
      dsimp only [Href]
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, hp_sq, smul_smul]
      have h1mr : (1 : ℂ) - (r : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr h1mr_pos.ne'
      have h2r : (2 * 1 - 2 * r : ℝ) = 2 * (1 - r) := by ring
      have hcoeff : (((1 - r)⁻¹ : ℝ) : ℂ) * ((((1 - r)⁻¹ : ℝ) : ℂ) * ((2 * (1 - r) : ℝ) : ℂ)) =
          (((1 - r)⁻¹ : ℝ) : ℂ) + (((1 - r)⁻¹ : ℝ) : ℂ) := by
        push_cast; field_simp [h1mr]; ring
      rw [h2r, hcoeff, add_smul]
      abel
    have hHref_u : Href ∈ Matrix.unitaryGroup α ℂ :=
      Matrix.IsHermitian.mem_unitaryGroup_of_mul_self hHref_herm hHref_sq
    have hφ1_u : φ • (1 : Matrix α α ℂ) ∈ Matrix.unitaryGroup α ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        hφ_star, one_smul]
    refine ⟨φ • Href, ?_, fun a ↦ ?_⟩
    · have : φ • Href = (φ • (1 : Matrix α α ℂ)) * Href := by rw [Matrix.smul_mul, Matrix.one_mul]
      rw [this]
      exact Submonoid.mul_mem _ hφ1_u hHref_u
    · dsimp only [Href]
      rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        pureState_apply, smul_eq_mul, smul_eq_mul, hv_e0_star]
      have h1mr : (1 : ℂ) - (r : ℂ) ≠ 0 := by
        simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr h1mr_pos.ne'
      have hcancel : φ * ((((1 - r)⁻¹ : ℝ) : ℂ) *
          (v.ofLp a * (((r - 1 : ℝ) : ℂ) * starRingEnd ℂ φ))) = -v.ofLp a := by
        have hst : φ * starRingEnd ℂ φ = 1 := hφ_mul_star
        calc
          φ * ((((1 - r)⁻¹ : ℝ) : ℂ) * (v.ofLp a * (((r - 1 : ℝ) : ℂ) * starRingEnd ℂ φ)))
            = (φ * starRingEnd ℂ φ) *
                ((((1 - r)⁻¹ : ℝ) : ℂ) * ((r - 1 : ℝ) : ℂ)) * v.ofLp a := by ring
          _ = 1 * (-1) * v.ofLp a := by
              rw [hst]
              congr 2
              push_cast; field_simp [h1mr]; ring
          _ = -v.ofLp a := by ring
      have hva : v.ofLp a = ψ.ofLp a - if a = e0 then φ else 0 := rfl
      rw [mul_sub, hcancel, hva]
      split_ifs <;> ring

/-! ### General LCU framework, block encoding, and Oblivious Amplitude Amplification -/

/-- Controlled select unitary `U_C = ∑_a |a⟩⟨a| ⊗ V_a` acting on ancilla `α` and system `ι`. -/
def lcuSelectMatrix {α ι : Type*} [DecidableEq α]
    (V : α → Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then V p.1 p.2 q.2 else 0

theorem lcuSelectMatrix_apply {α ι : Type*} [DecidableEq α]
    (V : α → Matrix ι ι ℂ) (a a' : α) (y z : ι) :
    lcuSelectMatrix V (a, y) (a', z) = if a = a' then V a y z else 0 := by
  rfl

theorem lcuSelectMatrix_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {V : α → Matrix ι ι ℂ}
    (hV : ∀ a, V a ∈ Matrix.unitaryGroup ι ℂ) :
    lcuSelectMatrix V ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, y⟩ ⟨a', z⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hrow (b : α) :
      ∑ k : ι, (lcuSelectMatrix V)ᴴ (a, y) (b, k) * lcuSelectMatrix V (b, k) (a', z) =
        if b = a ∧ b = a' then ((V a)ᴴ * V a) y z else 0 := by
    by_cases h1 : b = a
    · subst h1
      by_cases h2 : b = a'
      · subst h2
        simp only [and_self, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply,
          lcuSelectMatrix_apply]
      · simp only [h2, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [lcuSelectMatrix_apply, h2]
    · simp only [h1, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Matrix.conjTranspose_apply, lcuSelectMatrix_apply, h1]
  simp_rw [hrow]
  by_cases ha : a = a'
  · subst ha
    rw [Finset.sum_eq_single a]
    · have hVa : (V a)ᴴ * V a = 1 := by
        rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp (hV a)
      simp [hVa, Matrix.one_apply]
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hzero : ∀ b : α, (if b = a ∧ b = a' then ((V a)ᴴ * V a) y z else 0) = 0 := by
      intro b
      split_ifs with h
      · exact (ha (h.1.symm.trans h.2)).elim
      · rfl
    simp_rw [hzero, Finset.sum_const_zero]
    simp [ha]

/-- The LCU operator `W = (B† ⊗ I) U_C (B ⊗ I)` (Section 3.1, Fig. 1(a)). -/
def lcuWalk {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (B : Matrix α α ℂ) (V : α → Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  (Bᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * lcuSelectMatrix V * (B ⊗ₖ (1 : Matrix ι ι ℂ))

theorem lcuWalk_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] {B : Matrix α α ℂ} {V : α → Matrix ι ι ℂ}
    (hB : B ∈ Matrix.unitaryGroup α ℂ) (hV : ∀ a, V a ∈ Matrix.unitaryGroup ι ℂ) :
    lcuWalk B V ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  unfold lcuWalk
  have hB_onFirst : (B ⊗ₖ (1 : Matrix ι ι ℂ)) ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    have h := (Cslib.Quantum.onFirst (κ := ι) ⟨B, hB⟩).2
    rwa [Cslib.Quantum.coe_onFirst] at h
  have hBh_u : Bᴴ ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hB
  have hBh_onFirst : (Bᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    have h := (Cslib.Quantum.onFirst (κ := ι) ⟨Bᴴ, hBh_u⟩).2
    rwa [Cslib.Quantum.coe_onFirst] at h
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hBh_onFirst (lcuSelectMatrix_mem_unitaryGroup hV)) hB_onFirst

/-- The `(e0, e0)` ancilla block `(⟨e0| ⊗ I) M (|e0⟩ ⊗ I)` of a joint operator `M`. -/
def ancillaBlock {α ι : Type*} (e0 : α) (M : Matrix (α × ι) (α × ι) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun y z ↦ M (e0, y) (e0, z)

theorem ancillaBlock_apply {α ι : Type*} (e0 : α) (M : Matrix (α × ι) (α × ι) ℂ) (y z : ι) :
    ancillaBlock e0 M y z = M (e0, y) (e0, z) := by
  rfl

/-- Fundamental LCU block-encoding identity:
`(⟨e0| ⊗ I) (B† ⊗ I) U_C (B ⊗ I) (|e0⟩ ⊗ I) = ∑_a |B a e0|² • V a`. -/
theorem ancillaBlock_lcuWalk {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) (B : Matrix α α ℂ) (V : α → Matrix ι ι ℂ) :
    ancillaBlock e0 (lcuWalk B V) = ∑ a : α, ((‖B a e0‖ ^ 2 : ℝ) : ℂ) • V a := by
  ext y z
  rw [ancillaBlock_apply, Matrix.sum_apply]
  unfold lcuWalk
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner (a : α) :
      ∑ k : ι, ((Bᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * lcuSelectMatrix V) (e0, y) (a, k) *
          (B ⊗ₖ (1 : Matrix ι ι ℂ)) (a, k) (e0, z) =
        ((‖B a e0‖ ^ 2 : ℝ) : ℂ) * V a y z := by
    rw [Finset.sum_eq_single z]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single y]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
            lcuSelectMatrix_apply, ↓reduceIte, Matrix.conjTranspose_apply]
          rw [mul_assoc, mul_comm (V a y z), ← mul_assoc, RCLike.star_def, Complex.conj_mul',
            Complex.ofReal_pow]
        · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hk)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [lcuSelectMatrix_apply, hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-- Ancilla projection `P = |e0⟩⟨e0| ⊗ I` (Section 3.1). -/
def ancillaProj {α ι : Type*} [DecidableEq α] [DecidableEq ι] (e0 : α) :
    Matrix (α × ι) (α × ι) ℂ :=
  Matrix.single e0 e0 (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)

/-- Ancilla reflection `R = (I - 2 |e0⟩⟨e0|) ⊗ I` (Section 3.1, Fig. 1(b)). -/
def ancillaReflect {α ι : Type*} [DecidableEq α] [DecidableEq ι] (e0 : α) :
    Matrix (α × ι) (α × ι) ℂ :=
  (1 : Matrix (α × ι) (α × ι) ℂ) - (2 : ℂ) • ancillaProj e0

/-- Oblivious Amplitude Amplification (OAA) unitary `A = -W R W† R W` (Section 3.1, Fig. 1(b)). -/
def oaaOperator {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (e0 : α) (W : Matrix (α × ι) (α × ι) ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  -(W * ancillaReflect e0 * Wᴴ * ancillaReflect e0 * W)

theorem ancillaProj_apply {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (e0 : α) (a a' : α) (y z : ι) :
    ancillaProj e0 (a, y) (a', z) = if a = e0 ∧ a' = e0 ∧ y = z then 1 else 0 := by
  unfold ancillaProj
  rw [Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
  by_cases ha : a = e0 <;> by_cases ha' : a' = e0 <;> by_cases hyz : y = z <;>
    simp [ha, ha', hyz, Ne.symm]

theorem ancillaProj_isHermitian {α ι : Type*} [DecidableEq α] [DecidableEq ι] (e0 : α) :
    (ancillaProj (ι := ι) e0).IsHermitian := by
  ext ⟨a, y⟩ ⟨a', z⟩
  rw [Matrix.conjTranspose_apply, ancillaProj_apply, ancillaProj_apply]
  by_cases ha : a = e0 <;> by_cases ha' : a' = e0 <;> by_cases hyz : y = z <;>
    simp [ha, ha', hyz, eq_comm]

theorem ancillaProj_mul_self {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) :
    ancillaProj (ι := ι) e0 * ancillaProj e0 = ancillaProj e0 := by
  ext ⟨a, y⟩ ⟨a', z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, ancillaProj_apply]
  by_cases ha : a = e0
  · subst ha
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single y]
      · simp [ancillaProj_apply]
      · intro k _ hk; simp [ancillaProj_apply, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [ancillaProj_apply, hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [ha, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [ancillaProj_apply, ha]

theorem ancillaReflect_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) :
    ancillaReflect (ι := ι) e0 ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  have hherm : (ancillaReflect (ι := ι) e0).IsHermitian := by
    unfold Matrix.IsHermitian ancillaReflect
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      (ancillaProj_isHermitian e0).eq]
    simp
  have hsq : ancillaReflect (ι := ι) e0 * ancillaReflect e0 = 1 := by
    unfold ancillaReflect
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, ancillaProj_mul_self, smul_smul]
    norm_num
    rw [show (4 : ℂ) • ancillaProj (ι := ι) e0 =
        (2 : ℂ) • ancillaProj e0 + (2 : ℂ) • ancillaProj e0 by rw [← add_smul]; norm_num]
    abel
  exact Matrix.IsHermitian.mem_unitaryGroup_of_mul_self hherm hsq

theorem oaaOperator_mem_unitaryGroup {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) {W : Matrix (α × ι) (α × ι) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    oaaOperator e0 W ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  unfold oaaOperator
  have hR := ancillaReflect_mem_unitaryGroup (ι := ι) e0
  have hWh : Wᴴ ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hW
  have hprod : W * ancillaReflect e0 * Wᴴ * ancillaReflect e0 * W ∈
      Matrix.unitaryGroup (α × ι) ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ hW hR) hWh) hR) hW
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
    neg_mul, mul_neg, neg_neg, ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hprod

/-- Contraction bound on the `(e0, e0)` ancilla block of any joint unitary `W`:
`‖ancillaBlock e0 W‖ ≤ 1`. -/
theorem l2_opNorm_ancillaBlock_le {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) {W : Matrix (α × ι) (α × ι) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    ‖ancillaBlock e0 W‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let emb : EuclideanSpace ℂ (α × ι) :=
    WithLp.toLp 2 fun p ↦ if p.1 = e0 then v.ofLp p.2 else 0
  have hemb_norm : ‖emb‖ = ‖v‖ := by
    have hsq : ‖emb‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Finset.sum_eq_single e0]
      · refine Finset.sum_congr rfl fun z _ ↦ by simp [emb]
      · intro a _ ha
        refine Finset.sum_eq_zero fun z _ ↦ by simp [emb, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg emb, norm_nonneg v]
  have hW_iso : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W emb‖ = ‖emb‖ :=
    (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM W).mp hW emb
  have hle_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock e0 W) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W emb‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hcoord (y : ι) :
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock e0 W) v).ofLp y =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) W emb).ofLp (e0, y) := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, Matrix.mulVec,
        dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single e0]
      · refine Finset.sum_congr rfl fun z _ ↦ by simp [ancillaBlock_apply, emb]
      · intro a _ ha
        refine Finset.sum_eq_zero fun z _ ↦ by simp [emb, ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrow_eq :
        ∑ y : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock e0 W) v).ofLp y‖ ^ 2 =
          ∑ y : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) W emb).ofLp (e0, y)‖ ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hcoord y]
    rw [hrow_eq]
    exact Finset.single_le_sum (f := fun a : α ↦
      ∑ y : ι, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) W emb).ofLp (a, y)‖ ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _) (Finset.mem_univ e0)
  rw [hW_iso, hemb_norm] at hle_sq
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (ancillaBlock e0 W) v), norm_nonneg v]

/-- **Exact algebraic OAA block identity** (Section 3.1, Fig. 1(b)):
for any joint unitary `W ∈ Matrix.unitaryGroup (α × ι) ℂ` with `(e0, e0)` block `M`,
`ancillaBlock e0 (-W R W† R W) = 3 M - 4 M M† M`. -/
theorem ancillaBlock_oaaOperator {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) {W : Matrix (α × ι) (α × ι) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (α × ι) ℂ) :
    let M := ancillaBlock e0 W
    ancillaBlock e0 (oaaOperator e0 W) = (3 : ℂ) • M - (4 : ℂ) • (M * Mᴴ * M) := by
  have hWhW : Wᴴ * W = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hW
  have hWWh : W * Wᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hW
  set P : Matrix (α × ι) (α × ι) ℂ := ancillaProj e0
  have hA_expand :
      oaaOperator e0 W =
        (2 : ℂ) • (W * P) + (2 : ℂ) • (P * W) - W - (4 : ℂ) • (W * P * Wᴴ * P * W) := by
    unfold oaaOperator ancillaReflect
    change -(W * (1 - (2 : ℂ) • P) * Wᴴ * (1 - (2 : ℂ) • P) * W) = _
    have h1 : W * (1 - (2 : ℂ) • P) * Wᴴ = 1 - (2 : ℂ) • (W * P * Wᴴ) := by
      rw [mul_sub, sub_mul, Matrix.mul_one, hWWh, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have h2 : W * P * Wᴴ * W = W * P := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hWhW, Matrix.mul_one]
    have h4 : (2 : ℂ) * 2 = 4 := by norm_num
    rw [h2, h4]
    abel
  have hblock_mul_P (A B : Matrix (α × ι) (α × ι) ℂ) :
      ancillaBlock e0 (A * P * B) = ancillaBlock e0 A * ancillaBlock e0 B := by
    ext y z
    rw [ancillaBlock_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hinner (a : α) :
        ∑ k : ι, (A * P) (e0, y) (a, k) * B (a, k) (e0, z) =
          if a = e0 then ∑ k : ι, A (e0, y) (e0, k) * B (e0, k) (e0, z) else 0 := by
      split_ifs with ha
      · subst ha
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single k]
          · simp [P, ancillaProj_apply]
          · intro j _ hj; simp [P, ancillaProj_apply, hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [P, ancillaProj_apply, hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hzero : (A * P) (e0, y) (a, k) = 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          simp [P, ancillaProj_apply, ha]
        rw [hzero, zero_mul]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq']
    rfl
  have hWP : ancillaBlock e0 (W * P) = ancillaBlock e0 W := by
    have := hblock_mul_P W 1
    rw [Matrix.mul_one] at this
    have h1 : ancillaBlock e0 (1 : Matrix (α × ι) (α × ι) ℂ) = 1 := by
      ext y z; simp [ancillaBlock_apply, Matrix.one_apply]
    rwa [h1, Matrix.mul_one] at this
  have hPW : ancillaBlock e0 (P * W) = ancillaBlock e0 W := by
    have := hblock_mul_P 1 W
    rw [Matrix.one_mul] at this
    have h1 : ancillaBlock e0 (1 : Matrix (α × ι) (α × ι) ℂ) = 1 := by
      ext y z; simp [ancillaBlock_apply, Matrix.one_apply]
    rwa [h1, Matrix.one_mul] at this
  have htriple : ancillaBlock e0 (W * P * Wᴴ * P * W) =
      ancillaBlock e0 W * (ancillaBlock e0 W)ᴴ * ancillaBlock e0 W := by
    have hstep1 := hblock_mul_P (W * P * Wᴴ) W
    have hstep2 := hblock_mul_P W Wᴴ
    have hWh_block : ancillaBlock e0 Wᴴ = (ancillaBlock e0 W)ᴴ := by
      ext y z; simp [ancillaBlock_apply, Matrix.conjTranspose_apply]
    rw [hstep1, hstep2, hWh_block]
  have hadd : ∀ A B : Matrix (α × ι) (α × ι) ℂ,
      ancillaBlock e0 (A + B) = ancillaBlock e0 A + ancillaBlock e0 B := fun _ _ ↦ rfl
  have hsub : ∀ A B : Matrix (α × ι) (α × ι) ℂ,
      ancillaBlock e0 (A - B) = ancillaBlock e0 A - ancillaBlock e0 B := fun _ _ ↦ rfl
  have hsmul : ∀ (c : ℂ) (A : Matrix (α × ι) (α × ι) ℂ),
      ancillaBlock e0 (c • A) = c • ancillaBlock e0 A := fun _ _ ↦ rfl
  dsimp only
  rw [hA_expand, hsub, hsub, hadd, hsmul, hsmul, hsmul, hWP, hPW, htriple]
  set M := ancillaBlock e0 W
  rw [show (3 : ℂ) • M = (2 : ℂ) • M + (2 : ℂ) • M - M by
    rw [← add_smul]; norm_num
    rw [show (4 : ℂ) • M - M = (4 : ℂ) • M - (1 : ℂ) • M by simp, ← sub_smul]; norm_num]

/-- Exact OAA recovery: if `ancillaBlock e0 W = (1 / 2) • U` for a unitary `U`, then
`ancillaBlock e0 (oaaOperator e0 W) = U`. -/
theorem oaa_exact_of_unitary {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) {W : Matrix (α × ι) (α × ι) ℂ}
    {U : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup (α × ι) ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hM : ancillaBlock e0 W = ((2 : ℂ)⁻¹) • U) :
    ancillaBlock e0 (oaaOperator e0 W) = U := by
  rw [ancillaBlock_oaaOperator e0 hW, hM]
  have hUhU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Matrix.mul_assoc, hUhU, Matrix.mul_one, ← sub_smul]
  have hcoeff : (3 : ℂ) * (2 : ℂ)⁻¹ - (4 : ℂ) * ((2 : ℂ)⁻¹ * (star (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) = 1 := by
    simp only [RCLike.star_def, map_inv₀, map_ofNat]
    norm_num
  rw [hcoeff, one_smul]

/-- **OAA spectral-norm perturbation bound** (Section 3.1):
if `W ∈ unitaryGroup (α × ι) ℂ`, `U ∈ unitaryGroup ι ℂ`, and `‖2 • ancillaBlock e0 W - U‖ ≤ δ`
with `δ ≤ 1`, then `‖ancillaBlock e0 (oaaOperator e0 W) - U‖ ≤ 3 * δ`. -/
theorem l2_opNorm_oaa_sub_unitary_le {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) {W : Matrix (α × ι) (α × ι) ℂ}
    {U : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup (α × ι) ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) {δ : ℝ}
    (hE : ‖(2 : ℂ) • ancillaBlock e0 W - U‖ ≤ δ) (hδ1 : δ ≤ 1) :
    ‖ancillaBlock e0 (oaaOperator e0 W) - U‖ ≤ 3 * δ := by
  set M := ancillaBlock e0 W
  set E := (2 : ℂ) • M - U
  have hδ0 : 0 ≤ δ := (norm_nonneg E).trans hE
  have hM : M = ((2 : ℂ)⁻¹) • (U + E) := by
    dsimp only [E]
    rw [add_sub_cancel, smul_smul]; norm_num
  have hUhU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hUUh : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  have halg : ancillaBlock e0 (oaaOperator e0 W) - U =
      ((2 : ℂ)⁻¹) • (E - U * Eᴴ * U - (E * Eᴴ * U + U * Eᴴ * E + E * Uᴴ * E + E * Eᴴ * E)) := by
    rw [ancillaBlock_oaaOperator e0 hW]
    change (3 : ℂ) • M - (4 : ℂ) • (M * Mᴴ * M) - U = _
    rw [hM]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h4 : (4 : ℂ) * ((2 : ℂ)⁻¹ * (star (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹)) = (2 : ℂ)⁻¹ := by
      simp only [RCLike.star_def, map_inv₀, map_ofNat]; norm_num
    rw [h4, Matrix.conjTranspose_add]
    have hexp : (U + E) * (Uᴴ + Eᴴ) * (U + E) =
        U + (2 : ℂ) • E + U * Eᴴ * U + E * Eᴴ * U + U * Eᴴ * E + E * Uᴴ * E + E * Eᴴ * E := by
      simp only [add_mul, mul_add]
      rw [hUUh, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc E Uᴴ U, hUhU, Matrix.mul_one,
        two_smul]
      abel
    rw [hexp]
    have h3 : (3 : ℂ) * (2 : ℂ)⁻¹ = 1 + (2 : ℂ)⁻¹ := by norm_num
    rw [h3, add_smul, one_smul, smul_add, smul_add, smul_add, smul_add, smul_add, smul_add,
      smul_add, smul_smul, show (2 : ℂ)⁻¹ * 2 = 1 by norm_num, one_smul]
    simp only [smul_sub, smul_add]
    abel
  rw [halg, norm_smul, norm_inv, Complex.norm_ofNat]
  have hEh : ‖Eᴴ‖ ≤ δ := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hUh : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : ‖U * Eᴴ * U‖ ≤ δ := by
    rw [l2_opNorm_mul_unitary hU, l2_opNorm_unitary_mul hU]; exact hEh
  have h2 : ‖E * Eᴴ * U‖ ≤ δ ^ 2 := by
    rw [l2_opNorm_mul_unitary hU]
    calc ‖E * Eᴴ‖ ≤ ‖E‖ * ‖Eᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ δ * δ := mul_le_mul hE hEh (norm_nonneg _) hδ0
      _ = δ ^ 2 := (sq δ).symm
  have h3 : ‖U * Eᴴ * E‖ ≤ δ ^ 2 := by
    rw [Matrix.mul_assoc, l2_opNorm_unitary_mul hU]
    calc ‖Eᴴ * E‖ ≤ ‖Eᴴ‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ δ * δ := mul_le_mul hEh hE (norm_nonneg _) hδ0
      _ = δ ^ 2 := (sq δ).symm
  have h4 : ‖E * Uᴴ * E‖ ≤ δ ^ 2 := by
    calc ‖E * Uᴴ * E‖ ≤ ‖E * Uᴴ‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖E‖ * ‖E‖ := by rw [l2_opNorm_mul_unitary hUh]
      _ ≤ δ * δ := mul_le_mul hE hE (norm_nonneg _) hδ0
      _ = δ ^ 2 := (sq δ).symm
  have h5 : ‖E * Eᴴ * E‖ ≤ δ ^ 3 := by
    calc ‖E * Eᴴ * E‖ ≤ ‖E * Eᴴ‖ * ‖E‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖E‖ * ‖Eᴴ‖) * ‖E‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (δ * δ) * δ :=
          mul_le_mul (mul_le_mul hE hEh (norm_nonneg _) hδ0) hE (norm_nonneg _) (by positivity)
      _ = δ ^ 3 := by ring
  have htri : ‖E - U * Eᴴ * U - (E * Eᴴ * U + U * Eᴴ * E + E * Uᴴ * E + E * Eᴴ * E)‖ ≤
      2 * δ + 3 * δ ^ 2 + δ ^ 3 := by
    have ha := norm_sub_le (E - U * Eᴴ * U) (E * Eᴴ * U + U * Eᴴ * E + E * Uᴴ * E + E * Eᴴ * E)
    have hb := norm_sub_le E (U * Eᴴ * U)
    have hc := norm_add_le (E * Eᴴ * U + U * Eᴴ * E + E * Uᴴ * E) (E * Eᴴ * E)
    have hd := norm_add_le (E * Eᴴ * U + U * Eᴴ * E) (E * Uᴴ * E)
    have he := norm_add_le (E * Eᴴ * U) (U * Eᴴ * E)
    linarith
  have hsq_le : δ ^ 2 ≤ δ := by nlinarith
  have hcube_le : δ ^ 3 ≤ δ := by nlinarith
  nlinarith

/-- **Density-matrix partial-trace identity and error bound for OAA** (Section 3.1, line 137):
tracing out the ancilla after projecting onto `|e0⟩⟨e0| ⊗ I` yields
`Tr_anc(P A (|e0⟩⟨e0| ⊗ ρ) A† P) = (ancillaBlock e0 A) ρ (ancillaBlock e0 A)†`, whose spectral
distance from `U ρ U†` is at most `2 ‖ancillaBlock e0 A - U‖ ‖ρ‖`. -/
theorem oaa_density_matrix_bound {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (e0 : α) {A : Matrix (α × ι) (α × ι) ℂ}
    {U ρ : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup (α × ι) ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    let e0Vec : EuclideanSpace ℂ α := WithLp.toLp 2 (Pi.single e0 (1 : ℂ))
    let P := ancillaProj (ι := ι) e0
    partialTraceLeft (P * A * (pureState e0Vec ⊗ₖ ρ) * Aᴴ * P) =
        ancillaBlock e0 A * ρ * (ancillaBlock e0 A)ᴴ ∧
      ‖partialTraceLeft (P * A * (pureState e0Vec ⊗ₖ ρ) * Aᴴ * P) - U * ρ * Uᴴ‖ ≤
        2 * ‖ancillaBlock e0 A - U‖ * ‖ρ‖ := by
  dsimp only
  let e0Vec : EuclideanSpace ℂ α := WithLp.toLp 2 (Pi.single e0 (1 : ℂ))
  let P := ancillaProj (ι := ι) e0
  have hpt : partialTraceLeft (P * A * (pureState e0Vec ⊗ₖ ρ) * Aᴴ * P) =
      ancillaBlock e0 A * ρ * (ancillaBlock e0 A)ᴴ := by
    ext y z
    rw [partialTraceLeft_apply]
    have hterm (a : α) :
        (P * A * (pureState e0Vec ⊗ₖ ρ) * Aᴴ * P) (a, y) (a, z) =
          if a = e0 then (ancillaBlock e0 A * ρ * (ancillaBlock e0 A)ᴴ) y z else 0 := by
      have hPA (b : α) (j : ι) :
          (P * A) (a, y) (b, j) = if a = e0 then A (e0, y) (b, j) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        by_cases ha : a = e0
        · subst ha
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single y]
            · simp [P, ancillaProj_apply]
            · intro k _ hk; simp [P, ancillaProj_apply, Ne.symm hk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro c _ hc
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [P, ancillaProj_apply, hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          simp [P, ancillaProj_apply, ha]
      have hAhP (b : α) (j : ι) :
          (Aᴴ * P) (b, j) (a, z) = if a = e0 then Aᴴ (b, j) (e0, z) else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        by_cases ha : a = e0
        · subst ha
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single z]
            · simp [P, ancillaProj_apply]
            · intro k _ hk; simp [P, ancillaProj_apply, hk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro c _ hc
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp [P, ancillaProj_apply, hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
          simp [P, ancillaProj_apply, ha]
      have hassoc : P * A * (pureState e0Vec ⊗ₖ ρ) * Aᴴ * P =
          ((P * A) * (pureState e0Vec ⊗ₖ ρ)) * (Aᴴ * P) := by
        simp [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [hAhP]
      by_cases ha : a = e0
      · subst ha
        simp only [↓reduceIte]
        have hleft (b : α) (j : ι) :
            ((P * A) * (pureState e0Vec ⊗ₖ ρ)) (a, y) (b, j) =
              if b = a then ∑ k : ι, A (a, y) (a, k) * ρ k j else 0 := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp_rw [hPA]
          simp only [↓reduceIte]
          by_cases hb : b = a
          · subst hb
            rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, Matrix.kroneckerMap_apply, pureState_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [e0Vec]
            · intro c _ hc
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              simp [Matrix.kroneckerMap_apply, pureState_apply, e0Vec, hc]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [hb, ↓reduceIte]
            refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
            simp [Matrix.kroneckerMap_apply, pureState_apply, e0Vec, hb]
        simp_rw [hleft]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
          rfl
        · intro b _ hb
          refine Finset.sum_eq_zero fun j _ ↦ by simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [ha, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  refine ⟨hpt, ?_⟩
  rw [hpt]
  set B := ancillaBlock e0 A
  have hB_le : ‖B‖ ≤ 1 := l2_opNorm_ancillaBlock_le e0 hA
  have hsplit : B * ρ * Bᴴ - U * ρ * Uᴴ = (B - U) * ρ * Bᴴ + U * ρ * (B - U)ᴴ := by
    rw [Matrix.conjTranspose_sub]; noncomm_ring
  rw [hsplit]
  have h1 : ‖(B - U) * ρ * Bᴴ‖ ≤ ‖B - U‖ * ‖ρ‖ := by
    calc
      ‖(B - U) * ρ * Bᴴ‖ ≤ ‖(B - U) * ρ‖ * ‖Bᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖B - U‖ * ‖ρ‖) * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul (Matrix.l2_opNorm_mul _ _) hB_le (norm_nonneg _) (by positivity)
      _ = ‖B - U‖ * ‖ρ‖ := mul_one _
  have h2 : ‖U * ρ * (B - U)ᴴ‖ ≤ ‖B - U‖ * ‖ρ‖ := by
    calc
      ‖U * ρ * (B - U)ᴴ‖ ≤ ‖U * ρ‖ * ‖(B - U)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖ρ‖ * ‖B - U‖ := by rw [l2_opNorm_unitary_mul hU, Matrix.l2_opNorm_conjTranspose]
      _ = ‖B - U‖ * ‖ρ‖ := mul_comm _ _
  calc
    ‖(B - U) * ρ * Bᴴ + U * ρ * (B - U)ᴴ‖
      ≤ ‖(B - U) * ρ * Bᴴ‖ + ‖U * ρ * (B - U)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖B - U‖ * ‖ρ‖ + ‖B - U‖ * ‖ρ‖ := add_le_add h1 h2
    _ = 2 * ‖B - U‖ * ‖ρ‖ := by ring

/-! ### PMR LCU ancilla state, normalization `s`, and end-to-end accuracy (Sections 3.3.1 & 3.4) -/

/-- Ancilla index `⟨q, (i, k)⟩` representing `|{\bf 1}_q⟩ |{\bf i}_q⟩ |{\bf k}_q⟩`
for truncation order `Q`, `M` off-diagonal PMR terms, and `K` phase subdivisions. -/
abbrev PMRLcuIndex (M Q K : ℕ) :=
  Σ q : Fin (Q + 1), (Fin q.1 → Fin M) × (Fin q.1 → Fin K)

/-- Distinguished zero ancilla basis state `⟨0, (Fin.elim0, Fin.elim0)⟩`. -/
def pmrLcuZero (M Q K : ℕ) : PMRLcuIndex M Q K :=
  ⟨0, (Fin.elim0, Fin.elim0)⟩

/-- LCU normalization factor `s = ∑_{q=0}^Q (Γ Δt)^q / q!` (Section 3.3.1, Eq. `eq:s`). -/
noncomputable def lcuNormalization (Γ Δt : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (Q + 1), (Γ * Δt) ^ q / (q.factorial : ℝ)

theorem one_le_lcuNormalization {Γ Δt : ℝ} (hΓ : 0 ≤ Γ) (hΔt : 0 ≤ Δt) (Q : ℕ) :
    1 ≤ lcuNormalization Γ Δt Q := by
  unfold lcuNormalization
  have h0 : (0 : ℕ) ∈ Finset.range (Q + 1) := Finset.mem_range.mpr (Nat.succ_pos Q)
  have hle := Finset.single_le_sum
    (f := fun q : ℕ ↦ (Γ * Δt) ^ q / (q.factorial : ℝ))
    (fun q _ ↦ by positivity) h0
  simpa using hle

/-- Ancilla state `|\psi_0⟩` prepared by `B` (Section 3.3.1, Eq. `eq:psi0`). -/
noncomputable def pmrLcuState {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q K : ℕ) (Δt : ℝ) :
    EuclideanSpace ℂ (PMRLcuIndex M Q K) :=
  WithLp.toLp 2 fun p ↦
    ((Real.sqrt (((Δt / (K : ℝ)) ^ p.1.1 / (p.1.1.factorial : ℝ)) * H.gammaProd p.2.1 /
      lcuNormalization H.offDiagNorm Δt Q) : ℝ) : ℂ)

theorem norm_pmrLcuState_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) {K : ℕ} (hK : 0 < K) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ‖pmrLcuState H Q K Δt‖ = 1 := by
  have hs_pos : 0 < lcuNormalization H.offDiagNorm Δt Q :=
    lt_of_lt_of_le zero_lt_one (one_le_lcuNormalization H.offDiagNorm_nonneg hΔt Q)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsq : ‖pmrLcuState H Q K Δt‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (p : PMRLcuIndex M Q K) :
        ‖(pmrLcuState H Q K Δt).ofLp p‖ ^ 2 =
          ((Δt / (K : ℝ)) ^ p.1.1 / (p.1.1.factorial : ℝ)) * H.gammaProd p.2.1 /
            lcuNormalization H.offDiagNorm Δt Q := by
      change ‖((Real.sqrt _ : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by positivity) (H.gammaProd_nonneg _)) hs_pos.le
    simp_rw [hterm]
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.sum_div]
    have hnum :
        (∑ q : Fin (Q + 1), ∑ p : (Fin q.1 → Fin M) × (Fin q.1 → Fin K),
            ((Δt / (K : ℝ)) ^ q.1 / (q.1.factorial : ℝ)) * H.gammaProd p.1) =
        lcuNormalization H.offDiagNorm Δt Q := by
      have hinner (q : Fin (Q + 1)) :
          (∑ p : (Fin q.1 → Fin M) × (Fin q.1 → Fin K),
              ((Δt / (K : ℝ)) ^ q.1 / (q.1.factorial : ℝ)) * H.gammaProd p.1) =
          (H.offDiagNorm * Δt) ^ q.1 / (q.1.factorial : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, H.sum_gammaProd]
        rw [div_pow, mul_pow]
        have hKq : (K : ℝ) ^ q.1 ≠ 0 := pow_ne_zero _ hK_pos.ne'
        push_cast
        field_simp [hKq]
      simp_rw [hinner]
      rw [Fin.sum_univ_eq_sum_range (fun q ↦ (H.offDiagNorm * Δt) ^ q / (q.factorial : ℝ))]
      rfl
    rw [hnum, div_self hs_pos.ne']
  nlinarith [norm_nonneg (pmrLcuState H Q K Δt)]

/-- Select-unitary family `a = ⟨q, (i, k)⟩ ↦ V_{(i, k)}` for PMR LCU (Eq. `eq:selectU`). -/
noncomputable def pmrSelectFamily {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q K : ℕ) (Δt : ℝ) (p : PMRLcuIndex M Q K) : Matrix ι ι ℂ :=
  H.selectUnitary K Δt p.2.1 p.2.2

/-- **Exact PMR LCU block-encoding theorem** (Section 3.3.1, Eqs. `eq:Uod-hat2`, `eq:psi0`, `eq:s`):
when `d_i(z) = Γ_i` is `z`-independent, `0 ≤ Δt`, `0 < K`, and `B` prepares `pmrLcuState`,
`ancillaBlock (pmrLcuZero M Q K) (lcuWalk B (pmrSelectFamily H Q K Δt)) = s⁻¹ • \widetilde{U}`. -/
theorem pmr_lcu_block_encoding {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) {K : ℕ} (hK : 0 < K) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hconst : ∀ (i : Fin M) (z : ι), H.diagOff i z = (H.gamma i : ℂ))
    {B : Matrix (PMRLcuIndex M Q K) (PMRLcuIndex M Q K) ℂ}
    (hprep : ∀ p, B p (pmrLcuZero M Q K) = (pmrLcuState H Q K Δt).ofLp p) :
    ancillaBlock (pmrLcuZero M Q K) (lcuWalk B (pmrSelectFamily H Q K Δt)) =
      ((lcuNormalization H.offDiagNorm Δt Q : ℂ)⁻¹) • H.truncEvolution Q K Δt := by
  have hs_pos : 0 < lcuNormalization H.offDiagNorm Δt Q :=
    lt_of_lt_of_le zero_lt_one (one_le_lcuNormalization H.offDiagNorm_nonneg hΔt Q)
  rw [ancillaBlock_lcuWalk]
  have hterm (p : PMRLcuIndex M Q K) :
      ((‖B p (pmrLcuZero M Q K)‖ ^ 2 : ℝ) : ℂ) =
        ((lcuNormalization H.offDiagNorm Δt Q : ℂ)⁻¹) *
          (((Δt / (K : ℝ) : ℝ) : ℂ) ^ p.1.1 / (p.1.1.factorial : ℂ) * (H.gammaProd p.2.1 : ℂ)) := by
    rw [hprep p]
    change ((‖((Real.sqrt _ : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt
      (div_nonneg (mul_nonneg (by positivity) (H.gammaProd_nonneg _)) hs_pos.le)]
    push_cast; ring
  simp_rw [hterm, ← smul_smul, ← Finset.smul_sum]
  congr 1
  rw [Fintype.sum_sigma, PMRHamiltonian.truncEvolution_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp only [pmrSelectFamily]
  simp_rw [smul_smul]
  rw [← Finset.smul_sum]
  exact (H.approxTerm_eq_sum_selectUnitary K Δt hconst q.1 idx).symm

/-- **Single-step PMR+LCU+OAA accuracy theorem** (Sections 3.1–3.4):
for any Hermitian `z`-independent PMR Hamiltonian `H` at `Γ Δt = ln 2` with single-hop energy
change `≤ ΔE` and target step accuracy `0 < δ ≤ 1`, there exist `Q = O(log(1/δ) / log log(1/δ))`,
`κ` with `K = 2^κ = O(Δt ΔE / √δ)`, and a state-preparation unitary `B` such that the OAA
unitary `A = -W R W† R W` satisfies `‖ancillaBlock e0 A - U(Δt)‖ ≤ δ`. -/
theorem pmr_lcu_oaa_single_step_accuracy {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (hH : H.matrix.IsHermitian)
    (hconst : ∀ (i : Fin M) (z : ι), H.diagOff i z = (H.gamma i : ℂ))
    {Δt ΔE δ : ℝ} (hΔt : 0 ≤ Δt) (hΔE_nn : 0 ≤ ΔE)
    (hstep : H.offDiagNorm * Δt = Real.log 2)
    (hΔE : ∀ (i : Fin M) (z : ι), |H.diag0 (H.perm i z) - H.diag0 z| ≤ ΔE)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (Q κ : ℕ) (B : Matrix (PMRLcuIndex M Q (2 ^ κ)) (PMRLcuIndex M Q (2 ^ κ)) ℂ),
      (Q : ℝ) ≤ 4 * Real.log (48 / δ) / Real.log (Real.log (48 / δ)) + 2 ∧
      ((2 ^ κ : ℕ) : ℝ) ≤ max 1 (2 * (Δt * ΔE / Real.sqrt (δ / 6) + 1)) ∧
      B ∈ Matrix.unitaryGroup (PMRLcuIndex M Q (2 ^ κ)) ℂ ∧
      let W := lcuWalk B (pmrSelectFamily H Q (2 ^ κ) Δt)
      let A := oaaOperator (pmrLcuZero M Q (2 ^ κ)) W
      A ∈ Matrix.unitaryGroup (PMRLcuIndex M Q (2 ^ κ) × ι) ℂ ∧
      ‖ancillaBlock (pmrLcuZero M Q (2 ^ κ)) A - H.timeEvolution Δt‖ ≤ δ := by
  set η : ℝ := δ / 12
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by dsimp only [η]; linarith
  obtain ⟨Q, hQ_bound, hQ_tail⟩ := PMRHamiltonian.exists_Q_truncation_bound hη0 hη1
  obtain ⟨κ, hK_bound, hK_err⟩ := PMRHamiltonian.exists_K_pow_two_approx_bound hΔt hΔE_nn hη0
  set K : ℕ := 2 ^ κ
  have hK_pos : 0 < K := pow_pos (by norm_num) κ
  obtain ⟨B, hB_u, hB_prep⟩ :=
    exists_unitary_prep_state (pmrLcuZero M Q K) (pmrLcuState H Q K Δt)
      (norm_pmrLcuState_eq_one H Q hK_pos hΔt)
  have hV_u : ∀ p : PMRLcuIndex M Q K, pmrSelectFamily H Q K Δt p ∈ Matrix.unitaryGroup ι ℂ :=
    fun p ↦ H.selectUnitary_mem_unitaryGroup K Δt p.2.1 p.2.2
  have hW_u : lcuWalk B (pmrSelectFamily H Q K Δt) ∈ Matrix.unitaryGroup _ ℂ :=
    lcuWalk_mem_unitaryGroup hB_u hV_u
  have hA_u := oaaOperator_mem_unitaryGroup (pmrLcuZero M Q K) hW_u
  have hU_u : H.timeEvolution Δt ∈ Matrix.unitaryGroup ι ℂ :=
    H.timeEvolution_mem_unitaryGroup hH Δt
  refine ⟨Q, κ, B, ?_, ?_, hB_u, hA_u, ?_⟩
  · have h48 : 4 / η = 48 / δ := by dsimp only [η]; ring
    simpa only [h48] using hQ_bound
  · have h6 : 2 * η = δ / 6 := by dsimp only [η]; ring
    simpa only [h6] using hK_bound
  · -- Bound `‖2 • ancillaBlock e0 W - U(Δt)‖ ≤ δ / 3 ≤ 1`
    set s : ℝ := lcuNormalization H.offDiagNorm Δt Q
    have hs_eq : s = ∑ q ∈ Finset.range (Q + 1), (Real.log 2) ^ q / (q.factorial : ℝ) := by
      dsimp only [s, lcuNormalization]; rw [hstep]
    have h2ms : 2 - s ≤ η := by rw [hs_eq]; exact hQ_tail
    have hs_le_2 : s ≤ 2 := by
      rw [hs_eq]
      have htail_nn : 0 ≤ Real.exp (Real.log 2) -
          ∑ q ∈ Finset.range (Q + 1), (Real.log 2) ^ q / (q.factorial : ℝ) := by
        have hsum := Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.log 2)
        have hpart : ∑ q ∈ Finset.range (Q + 1), (Real.log 2) ^ q / (q.factorial : ℝ) ≤
            Real.exp (Real.log 2) := by
          have hs' : HasSum (fun q ↦ (Real.log 2) ^ q / (q.factorial : ℝ))
              (Real.exp (Real.log 2)) :=
            hsum.congr_fun fun q ↦ by simp [smul_eq_mul, div_eq_inv_mul]
          exact hs'.summable.sum_le_tsum (Finset.range (Q + 1))
            (fun q _ ↦ div_nonneg (pow_nonneg (Real.log_nonneg (by norm_num)) q)
              (Nat.cast_nonneg _))
            |>.trans_eq hs'.tsum_eq
        linarith
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at htail_nn
      linarith
    have hs_ge : (3 / 2 : ℝ) ≤ s := by linarith
    have hs_pos : 0 < s := by linarith
    have htrunc : ‖H.truncEvolution Q K Δt - H.timeEvolution Δt‖ ≤ 2 * η := by
      have hcomb := H.l2_opNorm_truncEvolution_sub_timeEvolution_le_ln2 Q hK_pos hΔt hstep hΔE
      linarith
    have hblock := pmr_lcu_block_encoding H Q hK_pos hΔt hconst hB_prep
    have h2M_sub :
        (2 : ℂ) • ancillaBlock (pmrLcuZero M Q K) (lcuWalk B (pmrSelectFamily H Q K Δt)) -
          H.timeEvolution Δt =
        (((2 / s : ℝ) : ℂ)) • (H.truncEvolution Q K Δt - H.timeEvolution Δt) +
          ((((2 - s) / s : ℝ) : ℂ)) • H.timeEvolution Δt := by
      rw [hblock, smul_smul, smul_sub]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have h1 : (2 : ℂ) * (s : ℂ)⁻¹ = ((2 / s : ℝ) : ℂ) := by push_cast; ring
      have h2 : ((2 / s : ℝ) : ℂ) - (((2 - s) / s : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [hsc]; ring
      rw [h1]
      calc
        ((2 / s : ℝ) : ℂ) • H.truncEvolution Q K Δt - H.timeEvolution Δt
          = ((2 / s : ℝ) : ℂ) • H.truncEvolution Q K Δt -
              (((2 / s : ℝ) : ℂ) - (((2 - s) / s : ℝ) : ℂ)) • H.timeEvolution Δt := by
            rw [h2, one_smul]
        _ = ((2 / s : ℝ) : ℂ) • H.truncEvolution Q K Δt -
              ((2 / s : ℝ) : ℂ) • H.timeEvolution Δt +
              (((2 - s) / s : ℝ) : ℂ) • H.timeEvolution Δt := by
            rw [sub_smul]; abel
    have hE_le :
        ‖(2 : ℂ) • ancillaBlock (pmrLcuZero M Q K) (lcuWalk B (pmrSelectFamily H Q K Δt)) -
          H.timeEvolution Δt‖ ≤ δ / 3 := by
      rw [h2M_sub]
      have hnorm1 : ‖(((2 / s : ℝ) : ℂ)) • (H.truncEvolution Q K Δt - H.timeEvolution Δt)‖ ≤
          (4 / 3 : ℝ) * (2 * η) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hdiv : 2 / s ≤ 4 / 3 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
        exact mul_le_mul hdiv htrunc (norm_nonneg _) (by positivity)
      have hnorm2 : ‖((((2 - s) / s : ℝ) : ℂ)) • H.timeEvolution Δt‖ ≤ (2 / 3 : ℝ) * η := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hs_pos.le)]
        have hdiv : (2 - s) / s ≤ (2 / 3) * η := by
          rw [div_le_iff₀ hs_pos]; nlinarith
        exact (mul_le_mul_of_nonneg_left (l2_opNorm_unitary_le hU_u)
          (div_nonneg (by linarith) hs_pos.le)).trans (by linarith)
      have hsum := (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
      dsimp only [η] at hsum
      linarith
    have hoaa := l2_opNorm_oaa_sub_unitary_le (pmrLcuZero M Q K) hW_u hU_u hE_le (by linarith)
    linarith

/-- **End-to-end `r`-step PMR+LCU+OAA simulation accuracy theorem** (Sections 3.1–3.4):
for any Hermitian `z`-independent PMR Hamiltonian `H`, total simulation time `t ≥ 0`, `r ≥ 1`
steps with `Γ (t / r) = ln 2`, single-hop energy change `≤ ΔE`, and target accuracy `0 < ε ≤ 1`,
there exist `Q = O(log(r / ε) / log log(r / ε))`, `κ` with `K = 2^κ = O(μ √(r / ε))`, and a
state-preparation unitary `B` such that repeating the OAA block `r` times achieves
`‖(ancillaBlock e0 A)^r - U(t)‖ ≤ ε`. -/
theorem pmr_lcu_oaa_simulation_accuracy {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (hH : H.matrix.IsHermitian)
    (hconst : ∀ (i : Fin M) (z : ι), H.diagOff i z = (H.gamma i : ℂ))
    {t ΔE ε : ℝ} {r : ℕ} (hr : 0 < r) (ht : 0 ≤ t) (hΔE_nn : 0 ≤ ΔE)
    (hstep : H.offDiagNorm * (t / (r : ℝ)) = Real.log 2)
    (hΔE : ∀ (i : Fin M) (z : ι), |H.diag0 (H.perm i z) - H.diag0 z| ≤ ΔE)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (Q κ : ℕ) (B : Matrix (PMRLcuIndex M Q (2 ^ κ)) (PMRLcuIndex M Q (2 ^ κ)) ℂ),
      (Q : ℝ) ≤ 4 * Real.log (48 * (r : ℝ) / ε) / Real.log (Real.log (48 * (r : ℝ) / ε)) + 2 ∧
      ((2 ^ κ : ℕ) : ℝ) ≤
        max 1 (2 * ((t / (r : ℝ)) * ΔE / Real.sqrt (ε / (6 * (r : ℝ))) + 1)) ∧
      B ∈ Matrix.unitaryGroup (PMRLcuIndex M Q (2 ^ κ)) ℂ ∧
      let W := lcuWalk B (pmrSelectFamily H Q (2 ^ κ) (t / (r : ℝ)))
      let A := oaaOperator (pmrLcuZero M Q (2 ^ κ)) W
      A ∈ Matrix.unitaryGroup (PMRLcuIndex M Q (2 ^ κ) × ι) ℂ ∧
      ‖ancillaBlock (pmrLcuZero M Q (2 ^ κ)) A ^ r - H.timeEvolution t‖ ≤ ε := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set Δt : ℝ := t / (r : ℝ)
  set δ : ℝ := ε / (r : ℝ)
  have hδ0 : 0 < δ := div_pos hε0 hr_pos
  have hδ1 : δ ≤ 1 := by rw [div_le_one hr_pos]; linarith
  obtain ⟨Q, κ, B, hQ, hK, hB_u, hA_u, hstep_err⟩ :=
    pmr_lcu_oaa_single_step_accuracy H hH hconst (div_nonneg ht hr_pos.le) hΔE_nn hstep hΔE hδ0 hδ1
  refine ⟨Q, κ, B, ?_, ?_, hB_u, hA_u, ?_⟩
  · have h48 : 48 / δ = 48 * (r : ℝ) / ε := by dsimp only [δ]; field_simp [hr_pos.ne', hε0.ne']
    simpa only [h48] using hQ
  · have h6 : δ / 6 = ε / (6 * (r : ℝ)) := by dsimp only [δ]; ring
    simpa only [h6] using hK
  · have hsplit : H.timeEvolution t = H.timeEvolution Δt ^ r := by
      have ht_eq : t = (r : ℝ) * Δt := by dsimp only [Δt]; field_simp [hr_pos.ne']
      conv_lhs => rw [ht_eq]
      exact H.timeEvolution_nsmul Δt r
    rw [hsplit]
    have hcontr : ‖ancillaBlock (pmrLcuZero M Q (2 ^ κ))
        (oaaOperator (pmrLcuZero M Q (2 ^ κ))
          (lcuWalk B (pmrSelectFamily H Q (2 ^ κ) Δt)))‖ ≤ 1 :=
      l2_opNorm_ancillaBlock_le _ hA_u
    have hU_u := H.timeEvolution_mem_unitaryGroup hH Δt
    have hpow := l2_opNorm_pow_sub_pow_le hcontr hU_u r
    have hrδ : (r : ℝ) * δ = ε := by dsimp only [δ]; field_simp [hr_pos.ne']
    exact hpow.trans ((mul_le_mul_of_nonneg_left hstep_err hr_pos.le).trans_eq hrδ)

/-! ### General `z`-dependent hopping extension (Section 3.5, Eqs. (30)–(31)) -/

/-- **Two-phase decomposition in the unit disc** (Section 3.5, Eq. (30)):
any complex number `w` with `‖w‖ ≤ 1` is the average of two unit-modulus phases
`w = (e^{i (θ + φ)} + e^{i (θ - φ)}) / 2`. -/
theorem complex_unit_disc_eq_avg_phases {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ θ φ : ℝ,
      w = (Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ))) / 2 := by
  refine ⟨Complex.arg w, Real.arccos ‖w‖, ?_⟩
  have hcos : Real.cos (Real.arccos ‖w‖) = ‖w‖ :=
    Real.cos_arccos (by linarith [norm_nonneg w]) hw
  have hsum : Complex.exp (Complex.I * ((Complex.arg w + Real.arccos ‖w‖ : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((Complex.arg w - Real.arccos ‖w‖ : ℝ) : ℂ)) =
      2 * (Real.cos (Real.arccos ‖w‖) : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    have h1 : Complex.I * ((Complex.arg w + Real.arccos ‖w‖ : ℝ) : ℂ) =
        (Complex.arg w : ℂ) * Complex.I + (Real.arccos ‖w‖ : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * ((Complex.arg w - Real.arccos ‖w‖ : ℝ) : ℂ) =
        (Complex.arg w : ℂ) * Complex.I + -(Real.arccos ‖w‖ : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add, Complex.ofReal_cos, Complex.cos]
    ring
  rw [hsum, hcos]
  have hpolar := Complex.norm_mul_exp_arg_mul_I w
  rw [mul_assoc, hpolar]
  ring

/-- Canonical phase pair `(θ, φ)` for `w = d_i(z) / Γ_i` with `‖w‖ ≤ 1`. -/
noncomputable def hoppingPhasePlus {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (i : Fin M) (b : Bool) (z : ι) : ℂ :=
  let w : ℂ := if H.gamma i = 0 then 0 else H.diagOff i z / (H.gamma i : ℂ)
  let θ : ℝ := Complex.arg w
  let φ : ℝ := Real.arccos ‖w‖
  if b then Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))
  else Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ))

theorem avg_hoppingPhasePlus {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (i : Fin M) (z : ι) :
    ((H.gamma i : ℂ) / 2) * (hoppingPhasePlus H i true z + hoppingPhasePlus H i false z) =
      H.diagOff i z := by
  by_cases hγ : H.gamma i = 0
  · have h0 : H.diagOff i z = 0 :=
      norm_le_zero_iff.mp (by rw [← hγ]; exact H.norm_diagOff_le_gamma i z)
    simp [hγ, h0]
  · have hγ_pos : 0 < H.gamma i := lt_of_le_of_ne (H.gamma_nonneg i) (Ne.symm hγ)
    set w : ℂ := H.diagOff i z / (H.gamma i : ℂ)
    have hw_le : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le, div_le_one hγ_pos]
      exact H.norm_diagOff_le_gamma i z
    have hcos : Real.cos (Real.arccos ‖w‖) = ‖w‖ :=
      Real.cos_arccos (by linarith [norm_nonneg w]) hw_le
    have havg : (hoppingPhasePlus H i true z + hoppingPhasePlus H i false z) / 2 = w := by
      unfold hoppingPhasePlus
      simp only [hγ, ↓reduceIte, Bool.false_eq_true]
      have h1 : Complex.I * ((Complex.arg w + Real.arccos ‖w‖ : ℝ) : ℂ) =
          (Complex.arg w : ℂ) * Complex.I + (Real.arccos ‖w‖ : ℂ) * Complex.I := by push_cast; ring
      have h2 : Complex.I * ((Complex.arg w - Real.arccos ‖w‖ : ℝ) : ℂ) =
          (Complex.arg w : ℂ) * Complex.I + -(Real.arccos ‖w‖ : ℂ) * Complex.I := by push_cast; ring
      change (Complex.exp (Complex.I * ((Complex.arg w + Real.arccos ‖w‖ : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((Complex.arg w - Real.arccos ‖w‖ : ℝ) : ℂ))) / 2 = w
      rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_add]
      have hcos_eq : Complex.exp ((Real.arccos ‖w‖ : ℂ) * Complex.I) +
          Complex.exp (-(Real.arccos ‖w‖ : ℂ) * Complex.I) =
          2 * (Real.cos (Real.arccos ‖w‖) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]; ring
      rw [hcos_eq, hcos]
      have hpolar := Complex.norm_mul_exp_arg_mul_I w
      calc
        Complex.exp ((Complex.arg w : ℂ) * Complex.I) * (2 * (‖w‖ : ℂ)) / 2
          = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by ring
        _ = w := hpolar
    have hγc : (H.gamma i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    calc
      ((H.gamma i : ℂ) / 2) * (hoppingPhasePlus H i true z + hoppingPhasePlus H i false z)
        = (H.gamma i : ℂ) * ((hoppingPhasePlus H i true z + hoppingPhasePlus H i false z) / 2) := by
          ring
      _ = (H.gamma i : ℂ) * w := by rw [havg]
      _ = H.diagOff i z := mul_div_cancel₀ _ hγc

/-- Section 3.5 `z`-dependent step unitary `U_{(i, α, ±)} = -i Φ^{(±)}_i e^{-i δ α D_0} P_i`
(Eq. (31)). -/
noncomputable def stepUnitaryZDep {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (δ : ℝ) (i : Fin M) (α : ℝ) (b : Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (hoppingPhasePlus H i b) * H.stepUnitary δ i α

theorem stepUnitaryZDep_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (δ : ℝ) (i : Fin M) (α : ℝ) (b : Bool) :
    stepUnitaryZDep H δ i α b ∈ Matrix.unitaryGroup ι ℂ := by
  unfold stepUnitaryZDep
  have hdiag : Matrix.diagonal (hoppingPhasePlus H i b) ∈ Matrix.unitaryGroup ι ℂ := by
    let w : ι → ℂ := fun z ↦ if H.gamma i = 0 then 0 else H.diagOff i z / (H.gamma i : ℂ)
    have hfn : hoppingPhasePlus H i b = fun z ↦
        Complex.exp (Complex.I *
          (((if b then Complex.arg (w z) + Real.arccos ‖w z‖
            else Complex.arg (w z) - Real.arccos ‖w z‖) : ℝ) : ℂ)) := by
      ext z; unfold hoppingPhasePlus; dsimp only [w]; split_ifs <;> rfl
    rw [hfn]
    exact diagonal_exp_mem_unitaryGroup _
  exact Submonoid.mul_mem _ hdiag (H.stepUnitary_mem_unitaryGroup δ i α)

/-- `z`-dependent select unitary `V_{(i, k, b)}` incorporating `∏_s Φ^{(b_s)}_{i_s}(z_s)`. -/
noncomputable def selectUnitaryZDep {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ) {q : ℕ}
    (idx : Fin q → Fin M) (k : Fin q → Fin K) (b : Fin q → Bool) : Matrix ι ι ℂ :=
  H.selectUnitary K Δt idx k *
    Matrix.diagonal fun z ↦ ∏ j : Fin q, hoppingPhasePlus H (idx j) (b j) (H.statePath idx z j.succ)

theorem selectUnitaryZDep_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (K : ℕ) (Δt : ℝ) {q : ℕ}
    (idx : Fin q → Fin M) (k : Fin q → Fin K) (b : Fin q → Bool) :
    selectUnitaryZDep H K Δt idx k b ∈ Matrix.unitaryGroup ι ℂ := by
  unfold selectUnitaryZDep
  have hdiag : Matrix.diagonal (fun z ↦
      ∏ j : Fin q, hoppingPhasePlus H (idx j) (b j) (H.statePath idx z j.succ)) ∈
      Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext y z
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      simp only [Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      unfold hoppingPhasePlus
      split_ifs <;>
        simp [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_ofReal,
          map_ofNat]
    · rfl
  exact Submonoid.mul_mem _ (H.selectUnitary_mem_unitaryGroup K Δt idx k) hdiag

/-- Extended ancilla index with `Q` extra `|+⟩` sign qubits `b : Fin Q → Bool` (Section 3.5). -/
abbrev PMRZDepIndex (M Q K : ℕ) := PMRLcuIndex M Q K × (Fin Q → Bool)

/-- State `|\psi_0⟩ ⊗ |+⟩^{⊗ Q}` with **unchanged** `Γ Δt` (repairing Section 3.5 line 433). -/
noncomputable def pmrZDepState {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q K : ℕ) (Δt : ℝ) :
    EuclideanSpace ℂ (PMRZDepIndex M Q K) :=
  WithLp.toLp 2 fun p ↦
    (pmrLcuState H Q K Δt).ofLp p.1 * (((Real.sqrt (2 ^ Q) : ℝ)⁻¹ : ℝ) : ℂ)

theorem norm_pmrZDepState_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) {K : ℕ} (hK : 0 < K) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    ‖pmrZDepState H Q K Δt‖ = 1 := by
  have hsq : ‖pmrZDepState H Q K Δt‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hinner (p : PMRLcuIndex M Q K) :
        ∑ b : Fin Q → Bool, ‖(pmrZDepState H Q K Δt).ofLp (p, b)‖ ^ 2 =
          ‖(pmrLcuState H Q K Δt).ofLp p‖ ^ 2 := by
      have hterm (b : Fin Q → Bool) :
          ‖(pmrZDepState H Q K Δt).ofLp (p, b)‖ ^ 2 =
            ‖(pmrLcuState H Q K Δt).ofLp p‖ ^ 2 / (2 ^ Q : ℝ) := by
        change ‖(pmrLcuState H Q K Δt).ofLp p * (((Real.sqrt (2 ^ Q) : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = _
        rw [norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (by positivity), div_eq_mul_inv]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      have h2Q : (2 : ℝ) ^ Q ≠ 0 := by positivity
      push_cast; field_simp [h2Q]
    simp_rw [hinner]
    rw [← EuclideanSpace.norm_sq_eq, norm_pmrLcuState_eq_one H Q hK hΔt, one_pow]
  nlinarith [norm_nonneg (pmrZDepState H Q K Δt)]

/-- **Exact `z`-dependent PMR LCU block-encoding** (Section 3.5, repaired):
using `Q` extra `|+⟩` qubits with **unchanged** `Γ Δt` (NOT `Γ Δt / 2`), the LCU circuit
block-encodes `s⁻¹ • \widetilde{U}` for arbitrary `z`-dependent hopping coefficients `d_i(z)`. -/
theorem zdep_lcu_block_encoding {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : PMRHamiltonian ι M) (Q : ℕ) {K : ℕ} (hK : 0 < K) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {B : Matrix (PMRZDepIndex M Q K) (PMRZDepIndex M Q K) ℂ}
    (hprep : ∀ p, B p (pmrLcuZero M Q K, fun _ ↦ false) = (pmrZDepState H Q K Δt).ofLp p) :
    let V : PMRZDepIndex M Q K → Matrix ι ι ℂ := fun p ↦
      selectUnitaryZDep H K Δt p.1.2.1 p.1.2.2
        (fun j : Fin p.1.1.1 ↦ p.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ p.1.1.2)⟩)
    ancillaBlock (pmrLcuZero M Q K, fun _ ↦ false) (lcuWalk B V) =
      ((lcuNormalization H.offDiagNorm Δt Q : ℂ)⁻¹) • H.truncEvolution Q K Δt := by
  intro V
  have hs_pos : 0 < lcuNormalization H.offDiagNorm Δt Q :=
    lt_of_lt_of_le zero_lt_one (one_le_lcuNormalization H.offDiagNorm_nonneg hΔt Q)
  rw [ancillaBlock_lcuWalk, Fintype.sum_prod_type]
  have hnorm_p (p : PMRLcuIndex M Q K) (b : Fin Q → Bool) :
      ((‖B (p, b) (pmrLcuZero M Q K, fun _ ↦ false)‖ ^ 2 : ℝ) : ℂ) =
        ((lcuNormalization H.offDiagNorm Δt Q : ℂ)⁻¹) *
          ((((Δt / (K : ℝ) : ℝ) : ℂ) ^ p.1.1 / (p.1.1.factorial : ℂ)) *
            ((H.gammaProd p.2.1 : ℂ) * (((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ))) := by
    rw [hprep (p, b)]
    change ((‖(pmrLcuState H Q K Δt).ofLp p *
        (((Real.sqrt (2 ^ Q) : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) = _
    rw [norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by positivity)]
    have hst : ‖(pmrLcuState H Q K Δt).ofLp p‖ ^ 2 =
        ((Δt / (K : ℝ)) ^ p.1.1 / (p.1.1.factorial : ℝ)) * H.gammaProd p.2.1 /
          lcuNormalization H.offDiagNorm Δt Q := by
      change ‖((Real.sqrt _ : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
      exact div_nonneg (mul_nonneg (by positivity) (H.gammaProd_nonneg _)) hs_pos.le
    rw [hst]; push_cast; ring
  simp_rw [hnorm_p, ← smul_smul, ← Finset.smul_sum]
  congr 1
  -- Average over `b : Fin Q → Bool` for each `p = ⟨q, (idx, k)⟩`
  have havg_bool (q : Fin (Q + 1)) (idx : Fin q.1 → Fin M) (k : Fin q.1 → Fin K) :
      (H.gammaProd idx : ℂ) • (((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ b : Fin Q → Bool,
          selectUnitaryZDep H K Δt idx k
            (fun j : Fin q.1 ↦ b ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ q.2)⟩) =
      H.selectUnitary K Δt idx k * Matrix.diagonal (H.hoppingProd idx) := by
    rw [smul_smul]
    unfold selectUnitaryZDep
    rw [← Finset.mul_sum, ← Matrix.mul_smul]
    congr 1
    ext y z
    rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hyz
    · subst hyz
      simp only [Matrix.diagonal_apply, ↓reduceIte]
      have hq_le : q.1 ≤ Q := Nat.le_of_lt_succ q.2
      let eSplit : (Fin Q → Bool) ≃ (Fin q.1 → Bool) × (Fin (Q - q.1) → Bool) :=
        { toFun := fun b ↦
            (fun j ↦ b ⟨j.1, by omega⟩, fun j ↦ b ⟨q.1 + j.1, by omega⟩)
          invFun := fun p i ↦
            if hi : i.1 < q.1 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - q.1, by omega⟩
          left_inv := fun b ↦ by
            ext i
            by_cases hi : i.1 < q.1
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              congr 1; ext; dsimp; omega
          right_inv := fun ⟨b₁, b₂⟩ ↦ by
            ext i
            · simp [i.2]
            · have hnot : ¬ (q.1 + i.1 < q.1) := by omega
              simp only [hnot, ↓reduceDIte]
              congr 1; ext; dsimp; omega }
      have hsum_split :
          (∑ b : Fin Q → Bool,
              ∏ j : Fin q.1, hoppingPhasePlus H (idx j) (b ⟨j.1, by omega⟩)
                (H.statePath idx y j.succ)) =
          ((2 : ℂ) ^ (Q - q.1)) *
            ∏ j : Fin q.1,
              (hoppingPhasePlus H (idx j) true (H.statePath idx y j.succ) +
                hoppingPhasePlus H (idx j) false (H.statePath idx y j.succ)) := by
        rw [← Equiv.sum_comp eSplit.symm]
        have harg (p : (Fin q.1 → Bool) × (Fin (Q - q.1) → Bool)) :
            (∏ j : Fin q.1, hoppingPhasePlus H (idx j) (eSplit.symm p ⟨j.1, by omega⟩)
              (H.statePath idx y j.succ)) =
            ∏ j : Fin q.1, hoppingPhasePlus H (idx j) (p.1 j) (H.statePath idx y j.succ) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          dsimp [eSplit]
          simp [j.2]
        simp_rw [harg, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        congr 1
        · push_cast; rfl
        · rw [← Fintype.prod_sum (fun j : Fin q.1 ↦ fun b : Bool ↦
              hoppingPhasePlus H (idx j) b (H.statePath idx y j.succ))]
          refine Finset.prod_congr rfl fun j _ ↦ by simp
      rw [hsum_split]
      have hpow_cancel :
          (((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) * ((2 : ℂ) ^ (Q - q.1)) = ((2 : ℂ) ^ q.1)⁻¹ := by
        have hgen : ∀ a b : ℕ, a ≤ b →
            (((2 ^ b : ℝ)⁻¹ : ℝ) : ℂ) * ((2 : ℂ) ^ (b - a)) = ((2 : ℂ) ^ a)⁻¹ := by
          intro a b hab
          have h2a : (2 : ℂ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
          have h2ba : (2 : ℂ) ^ (b - a) ≠ 0 := pow_ne_zero _ two_ne_zero
          have hadd : (2 : ℂ) ^ b = (2 : ℂ) ^ (b - a) * (2 : ℂ) ^ a := by
            rw [← pow_add, Nat.sub_add_cancel hab]
          push_cast
          rw [hadd]
          field_simp [h2a, h2ba]
        exact hgen q.1 Q hq_le
      have hprod_eq :
          (H.gammaProd idx : ℂ) * (((2 : ℂ) ^ q.1)⁻¹) *
            ∏ j : Fin q.1,
              (hoppingPhasePlus H (idx j) true (H.statePath idx y j.succ) +
                hoppingPhasePlus H (idx j) false (H.statePath idx y j.succ)) =
          H.hoppingProd idx y := by
        rw [H.gammaProd_eq_prod, H.hoppingProd_eq_prod, Complex.ofReal_prod]
        have h2inv : ((2 : ℂ) ^ q.1)⁻¹ = ∏ _j : Fin q.1, (2 : ℂ)⁻¹ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
        rw [h2inv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← div_eq_mul_inv]
        exact avg_hoppingPhasePlus H (idx j) (H.statePath idx y j.succ)
      calc
        (H.gammaProd idx : ℂ) * (((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) *
            (((2 : ℂ) ^ (Q - q.1)) *
              ∏ j : Fin q.1,
                (hoppingPhasePlus H (idx j) true (H.statePath idx y j.succ) +
                  hoppingPhasePlus H (idx j) false (H.statePath idx y j.succ)))
          = (H.gammaProd idx : ℂ) * ((((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ (Q - q.1)) *
              ∏ j : Fin q.1,
                (hoppingPhasePlus H (idx j) true (H.statePath idx y j.succ) +
                  hoppingPhasePlus H (idx j) false (H.statePath idx y j.succ)) := by ring
        _ = (H.gammaProd idx : ℂ) * ((2 : ℂ) ^ q.1)⁻¹ *
              ∏ j : Fin q.1,
                (hoppingPhasePlus H (idx j) true (H.statePath idx y j.succ) +
                  hoppingPhasePlus H (idx j) false (H.statePath idx y j.succ)) := by
            rw [hpow_cancel]
        _ = H.hoppingProd idx y := hprod_eq
    · simp [hyz]
  have hinner_p (p : PMRLcuIndex M Q K) :
      (((Δt / (K : ℝ) : ℝ) : ℂ) ^ p.1.1 / (p.1.1.factorial : ℂ)) •
        ((H.gammaProd p.2.1 : ℂ) • ((((2 ^ Q : ℝ)⁻¹ : ℝ) : ℂ) • ∑ b : Fin Q → Bool, V (p, b))) =
      (((Δt / (K : ℝ) : ℝ) : ℂ) ^ p.1.1 / (p.1.1.factorial : ℂ)) •
        (H.selectUnitary K Δt p.2.1 p.2.2 * Matrix.diagonal (H.hoppingProd p.2.1)) := by
    congr 1
    exact havg_bool p.1 p.2.1 p.2.2
  simp_rw [hinner_p]
  rw [Fintype.sum_sigma, PMRHamiltonian.truncEvolution_eq_sum]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp only
  rw [← Finset.smul_sum]
  simp_rw [PMRHamiltonian.selectUnitary_eq_smul, PMRHamiltonian.approxTerm_eq_mul_diagonal]
  simp_rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  rw [← Finset.smul_sum, smul_smul, ← Finset.mul_sum, ← Matrix.mul_smul]
  congr 1
  ext y z
  rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hyz
  · subst hyz
    simp only [Matrix.diagonal_apply, ↓reduceIte, expDividedDiffApprox_eq_phase_sum, mul_pow]
    rw [← Finset.sum_mul]
    ring
  · simp [hyz]

/-- **Counterexample to simultaneously adding `Q` `|+⟩` qubits and replacing `Γ Δt → Γ Δt / 2`**
(Section 3.5, line 433): at `Γ Δt = ln 2`, the `|+⟩` qubits already supply the `(1/2)^q`
averaging weight per term; also halving `Γ Δt` shrinks `s(ln 2 / 2, Q)` strictly below `√2 < 2`
for every `Q : ℕ` (breaking `s ≈ 2` for OAA) and under-weights the `q = 1` term by `1 / 2`. -/
theorem counterexample_zdep_half_gamma :
    (∀ Q : ℕ, lcuNormalization 1 (Real.log 2 / 2) Q ≤ Real.sqrt 2) ∧
      Real.sqrt 2 < 2 := by
  constructor
  · intro Q
    have h1 : lcuNormalization 1 (Real.log 2 / 2) Q ≤ Real.exp (Real.log 2 / 2) := by
      unfold lcuNormalization
      simp only [one_mul]
      have hsum : HasSum (fun q : ℕ ↦ (Real.log 2 / 2) ^ q / (q.factorial : ℝ))
          (Real.exp (Real.log 2 / 2)) :=
        (Real.exp_eq_exp_ℝ ▸ NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.log 2 / 2)).congr_fun
          fun q ↦ by simp [smul_eq_mul, div_eq_inv_mul]
      exact (hsum.summable.sum_le_tsum (Finset.range (Q + 1))
        (fun q _ ↦ div_nonneg (pow_nonneg (div_nonneg (Real.log_nonneg (by norm_num))
          (by norm_num)) q) (Nat.cast_nonneg _))).trans_eq hsum.tsum_eq
    have h2 : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Papers.arxiv_2412_10667
