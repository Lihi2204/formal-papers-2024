module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Code
public import Papers.arxiv_2401_13946.PropertiesAndExpansions
import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit-to-LME Encoding (`Sec. III.B`)

This module formalizes the Verstraete–Wolf–Cirac dissipative circuit encoding in Section III.B
(`Eqs. (de10)`–`(de13)`) of Shang–Chen–Lu–Pan–Chen (`arXiv:2401.13946`):

- **Circuit-to-LME construction (`Eqs. (de10)`–`(de12)`)**: given `T` unitary gates
  `U : Fin T → unitaryGroup (Fin n → Bool) ℂ` acting on `n` qubits from `|0⟩^{⊗ n}`, we construct
  `vwcLindbladian U` with reset jumps `F_i = |0⟩⟨1|_i ⊗ |0⟩⟨0|_a` (`i : Fin n`) and Hermitian
  clock-propagation jumps `F_t = U_t ⊗ |t+1⟩⟨t|_a + U_tᴴ ⊗ |t⟩⟨t+1|_a` (`t : Fin T`), and the
  history density matrix `vwcSteadyState U = (T + 1)⁻¹ ∑_{t=0}^T |ψ_t⟩⟨ψ_t| ⊗ |t⟩⟨t|_a`.
- **Density, purity, steady-state, and uniqueness (`T ≠ 1`)**: we prove `IsDensityMatrix`,
  exact inverse-polynomial purity `Tr(ρ_ss²) = 1 / (T + 1)`, `IsSteadyState`, and strict
  uniqueness among all density matrices whenever `T ≠ 1`.
- **Formalization Note (`T = 1` non-uniqueness)**: at `T = 1`, we exhibit an explicit second
  steady density matrix `ρ' ≠ vwcSteadyState U` (the coherent pure state
  `(|ψ₀⟩|0⟩ + |ψ₁⟩|1⟩) / √2`), showing why `T ≠ 1` is necessary for uniqueness of the Hermitian
  sum jump operators in `Eq. (de11)`.
- **Acceptance probability formula (`Eq. (de13)`)**:
  `p₁ = (1 - (T + 1) ⟨ρ_ss | O | ρ_ss⟩) / 2` for
  `O = (Z₀ ⊗ I_{n-1} ⊗ |T⟩⟨T|_a) ⊗ I_{n+a}`.

The `P ≠ BQP` classical-hardness reduction built on `vwc_acceptProb_eq` lives in
`Papers.arxiv_2401_13946.ClassicalHardness`.

## Main definitions

* `Papers.arxiv_2401_13946.circuitState`: intermediate states `|ψ_t⟩ = U_t ⋯ U_1 |0⟩^{⊗ n}`.
* `Papers.arxiv_2401_13946.vwcLindbladian`, `vwcSteadyState`, `vwcObservable`: the LME
  (`Eqs. (de10)`–`(de11)`), history steady state (`Eq. (de12)`), and readout observable
  (`Eq. (de13)`).

## Main results

* `Papers.arxiv_2401_13946.purity_vwcSteadyState`: `purity (vwcSteadyState U) = (T + 1)⁻¹`.
* `Papers.arxiv_2401_13946.vwcSteadyState_isSteadyState`, `vwcSteadyState_unique`:
  existence and uniqueness (for `T ≠ 1`) of the steady state `Eq. (de12)`.
* `Papers.arxiv_2401_13946.vwcSteadyState_not_unique_of_eq_one`: explicit `T = 1`
  counterexample to uniqueness.
* `Papers.arxiv_2401_13946.vwc_acceptProb_eq`: readout formula `Eq. (de13)`.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Circuit states and Verstraete–Wolf–Cirac Lindbladian (`Eqs. (de10)`–`(de12)`) -/

/-- Cumulative unitary `U_{t-1} ⋯ U_0` after applying the first `k` gates of `U`. -/
noncomputable def circuitPrefixUnitary {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) : (k : ℕ) → k ≤ T →
    unitaryGroup (Fin n → Bool) ℂ
  | 0, _ => 1
  | k + 1, hk => U ⟨k, hk⟩ * circuitPrefixUnitary U k (Nat.le_of_succ_le hk)

/-- Circuit state `|ψ_t⟩ = U_t ⋯ U_1 |0⟩^{⊗ n}` at clock step `t : Fin (T + 1)`. -/
noncomputable def circuitState {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ)
    (t : Fin (T + 1)) : Qubits n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (circuitPrefixUnitary U t.1 (Nat.lt_succ_iff.mp t.2) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (ket (fun _ ↦ false))

/-- Every intermediate circuit state `|ψ_t⟩` is a unit vector. -/
theorem norm_circuitState {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ)
    (t : Fin (T + 1)) : ‖circuitState U t‖ = 1 := by
  set V := circuitPrefixUnitary U t.1 (Nat.lt_succ_iff.mp t.2)
  have hV : (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
      (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.prop
  have hsq : ‖circuitState U t‖ ^ 2 = 1 := by
    have hinner : inner ℂ (circuitState U t) (circuitState U t) = 1 := by
      simp only [circuitState]
      have hadj : (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).adjoint =
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ :=
        (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) _).symm
      have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ)
          (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            (ket fun _ ↦ false)) = ket (fun _ ↦ false) := by
        have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ)
            (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
          rw [← map_mul, hV, map_one]
        exact congrArg (fun f : Qubits n →L[ℂ] Qubits n ↦ f (ket fun _ ↦ false)) h1
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, hcomp, inner_self_eq_norm_sq_to_K,
        norm_ket]
      simp
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (circuitState U t)]

/-- One-step evolution `|ψ_{t+1}⟩ = U_t |ψ_t⟩`. -/
theorem circuitState_succ {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ)
    (t : Fin T) :
    circuitState U t.succ =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U t : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (circuitState U t.castSucc) := by
  simp only [circuitState, Fin.val_succ, Fin.val_castSucc, circuitPrefixUnitary,
    Submonoid.coe_mul, map_mul]
  rfl

/-- Initial state `|ψ₀⟩ = |0⟩^{⊗ n}`. -/
theorem circuitState_zero {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    circuitState U 0 = ket (fun _ ↦ false) := by
  simp [circuitState, circuitPrefixUnitary]

/-- Single-qubit reset operator `|0⟩⟨1|_i` on qubit `i : Fin n` (`Eq. (de10)`). -/
def qubitResetOp {n : ℕ} (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦
    if x i = false ∧ y i = true ∧ ∀ j : Fin n, j ≠ i → x j = y j then 1 else 0

/-- Reset jump operator `F_i = |0⟩⟨1|_i ⊗ |0⟩⟨0|_a` (`Eq. (de10)`). -/
noncomputable def vwcResetJump (n T : ℕ) (i : Fin n) :
    Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ :=
  qubitResetOp i ⊗ₖ pureState (ket (0 : Fin (T + 1)))

/-- Clock-propagation jump operator `F_t = U_t ⊗ |t+1⟩⟨t|_a + U_tᴴ ⊗ |t⟩⟨t+1|_a` (`Eq. (de11)`
with well-typed index `t : Fin T`). -/
def vwcClockJump {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) (t : Fin T) :
    Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ :=
  ((U t : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ
      Matrix.single t.succ t.castSucc (1 : ℂ)) +
    ((U t : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ ⊗ₖ
      Matrix.single t.castSucc t.succ (1 : ℂ))

/-- The Verstraete–Wolf–Cirac circuit-encoding Lindbladian (`Eqs. (de10)`–`(de11)`). -/
noncomputable def vwcLindbladian {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    Lindbladian ((Fin n → Bool) × Fin (T + 1)) (Fin n ⊕ Fin T) where
  hamiltonian := 0
  hamiltonian_isHermitian := Matrix.isHermitian_zero
  jumpOp := Sum.elim (vwcResetJump n T) (vwcClockJump U)
  rate := fun _ ↦ 1
  rate_nonneg := fun _ ↦ zero_le_one

/-- The circuit history steady state `ρ_ss = (T + 1)⁻¹ ∑_{t=0}^T |ψ_t⟩⟨ψ_t| ⊗ |t⟩⟨t|_a`
(`Eq. (de12)`). -/
noncomputable def vwcSteadyState {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ :=
  ((T + 1 : ℂ)⁻¹) • ∑ t : Fin (T + 1), pureState (circuitState U t) ⊗ₖ pureState (ket t)

private theorem kronecker_conjTranspose_c {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.conjTranspose_apply, kroneckerMap_apply, star_mul']

private theorem pureState_ket_mul {α : Type*} [Fintype α] [DecidableEq α] (s t : α) :
    pureState (ket s) * pureState (ket t) = if s = t then pureState (ket s) else 0 := by
  ext a b
  simp only [Matrix.mul_apply, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single s]
  · by_cases hst : s = t <;> simp [hst]
  · intro c _ hcs; simp [hcs]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pureState_mul_self_of_norm_one {α : Type*} [Fintype α]
    {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) : pureState ψ * pureState ψ = pureState ψ := by
  ext x y
  simp only [Matrix.mul_apply, pureState_apply]
  have hnorm : ∑ z : α, star (ψ.ofLp z) * ψ.ofLp z = 1 := by
    have h := trace_pureState ψ
    rw [hψ] at h
    simp only [Matrix.trace, Matrix.diag_apply, pureState_apply, one_pow,
      Complex.ofReal_one] at h
    simpa [mul_comm] using h
  calc ∑ z : α, ψ.ofLp x * star (ψ.ofLp z) * (ψ.ofLp z * star (ψ.ofLp y))
      = ψ.ofLp x * star (ψ.ofLp y) * ∑ z : α, star (ψ.ofLp z) * ψ.ofLp z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
    _ = ψ.ofLp x * star (ψ.ofLp y) := by rw [hnorm, mul_one]

private theorem vwcClockJump_one_conjTranspose {n T : ℕ} (t : Fin T) :
    (vwcClockJump (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t)ᴴ =
      vwcClockJump (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [vwcClockJump, Submonoid.coe_one, Matrix.conjTranspose_one, Matrix.conjTranspose_apply,
    Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.single_apply, star_add,
    star_mul']
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, star_one, one_mul]
    by_cases h1 : t.succ = b ∧ t.castSucc = a <;> by_cases h2 : t.castSucc = b ∧ t.succ = a <;>
      simp [h1, h2, and_comm, eq_comm] <;> ring
  · simp [hxy, Ne.symm hxy]

private theorem isDensityMatrix_kronecker_c {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    IsDensityMatrix (A ⊗ₖ B) :=
  ⟨hA.posSemidef.kronecker hB.posSemidef, by
    rw [Matrix.trace_kronecker, hA.trace_eq_one, hB.trace_eq_one, mul_one]⟩

/-- `vwcSteadyState U` is a valid density matrix. -/
theorem vwcSteadyState_isDensityMatrix {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    IsDensityMatrix (vwcSteadyState U) := by
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℂ) ≤ ((T + 1 : ℝ)⁻¹ : ℂ) := by
      have : (0 : ℝ) ≤ ((T + 1 : ℝ))⁻¹ := by positivity
      exact_mod_cast this
    have hsum :
        (∑ t : Fin (T + 1), pureState (circuitState U t) ⊗ₖ pureState (ket t)).PosSemidef := by
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb)
        Matrix.PosSemidef.zero fun t _ ↦
        (posSemidef_pureState (circuitState U t)).kronecker (posSemidef_pureState (ket t))
    simpa only [vwcSteadyState, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] using hsum.smul hpos
  · simp only [vwcSteadyState, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_kronecker,
      trace_pureState, norm_circuitState, norm_ket, one_pow, Complex.ofReal_one, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hne : (T : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero T
    field_simp [hne]

/-- Exact inverse-polynomial purity of the VWC steady state: `Tr(ρ_ss²) = 1 / (T + 1)`
(`Sec. III.B`). -/
theorem purity_vwcSteadyState {n T : ℕ} (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    purity (vwcSteadyState U) = ((T + 1 : ℝ))⁻¹ := by
  have htr : (vwcSteadyState U * vwcSteadyState U).trace = ((T + 1 : ℂ))⁻¹ := by
    simp only [vwcSteadyState, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul, pureState_ket_mul, Matrix.trace_sum]
    have hinner : ∀ s : Fin (T + 1),
        ∑ t : Fin (T + 1),
          ((pureState (circuitState U s) * pureState (circuitState U t)) ⊗ₖ
            if s = t then pureState (ket s) else 0).trace = 1 := by
      intro s
      rw [Finset.sum_eq_single s]
      · simp [pureState_mul_self_of_norm_one (norm_circuitState U s), Matrix.trace_kronecker,
          trace_pureState, norm_circuitState, norm_ket]
      · intro t _ hts
        simp [hts.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hne : (T : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero T
    field_simp [hne]
  rw [purity_eq_trace_sq_re, htr]
  have hr : (((T + 1 : ℝ)⁻¹ : ℝ) : ℂ) = ((T + 1 : ℂ))⁻¹ := by push_cast; rfl
  rw [← hr, Complex.ofReal_re]

/-! ### Unitary rotation into the trivial-circuit frame -/

/-- Unitary clock-frame rotation `W = ∑_t (U_t ⋯ U_1) ⊗ |t⟩⟨t|_a`. -/
noncomputable def vwcFrameUnitary {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ :=
  ∑ t : Fin (T + 1),
    (circuitPrefixUnitary U t.1 (Nat.lt_succ_iff.mp t.2)).1 ⊗ₖ pureState (ket t)

private theorem vwcFrameUnitary_conjTranspose {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    (vwcFrameUnitary U)ᴴ = ∑ t : Fin (T + 1),
      (circuitPrefixUnitary U t.1 (Nat.lt_succ_iff.mp t.2)).1ᴴ ⊗ₖ pureState (ket t) := by
  have hpure_H : ∀ t : Fin (T + 1), (pureState (ket t))ᴴ = pureState (ket t) := fun t ↦
    (posSemidef_pureState (ket t)).isHermitian.eq
  rw [vwcFrameUnitary, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by rw [kronecker_conjTranspose_c, hpure_H]

private theorem vwcFrameUnitary_mem_unitaryGroup {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    vwcFrameUnitary U ∈ unitaryGroup ((Fin n → Bool) × Fin (T + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, vwcFrameUnitary_conjTranspose,
    vwcFrameUnitary, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul, pureState_ket_mul]
  have hrow : ∀ s : Fin (T + 1),
      ∑ t : Fin (T + 1),
        ((circuitPrefixUnitary U s.1 (Nat.lt_succ_iff.mp s.2)).1ᴴ *
          (circuitPrefixUnitary U t.1 (Nat.lt_succ_iff.mp t.2)).1) ⊗ₖ
          (if s = t then pureState (ket s) else 0) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ pureState (ket s) := by
    intro s
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte]
      have hU : (circuitPrefixUnitary U s.1 (Nat.lt_succ_iff.mp s.2)).1ᴴ *
          (circuitPrefixUnitary U s.1 (Nat.lt_succ_iff.mp s.2)).1 = 1 := by
        simpa [star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (circuitPrefixUnitary U s.1 (Nat.lt_succ_iff.mp s.2)).prop
      rw [hU]
    · intro t _ hts; simp [hts.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.one_apply, pureState_apply, ket_apply,
    Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · by_cases hxy : x = y <;> by_cases hab : a = b <;> simp [hxy, hab, Ne.symm]
  · intro t _ hta; simp [hta.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem vwcFrameUnitary_conj_steady {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    vwcFrameUnitary U * vwcSteadyState (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) *
      (vwcFrameUnitary U)ᴴ = vwcSteadyState U := by
  have htriv : ∀ t : Fin (T + 1),
      circuitState (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t =
        ket (fun _ ↦ false) := by
    intro t
    have hpref : ∀ (k : ℕ) (hk : k ≤ T),
        circuitPrefixUnitary (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) k hk = 1 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => simp [circuitPrefixUnitary, ih]
    simp [circuitState, hpref]
  have hpure_conj : ∀ (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n),
      V * pureState ψ * Vᴴ = pureState (Matrix.toEuclideanCLM (𝕜 := ℂ) V ψ) := by
    intro V ψ
    ext x y
    simp only [Matrix.mul_apply, pureState_apply, Matrix.conjTranspose_apply,
      toEuclideanCLM_apply_ofLp, mulVec, dotProduct, star_sum, star_mul']
    calc ∑ z, (∑ w, V x w * (ψ.ofLp w * star (ψ.ofLp z))) * star (V y z)
        = (∑ w, V x w * ψ.ofLp w) * ∑ z, star (ψ.ofLp z) * star (V y z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = (∑ w, V x w * ψ.ofLp w) * ∑ z, star (V y z) * star (ψ.ofLp z) := by
          congr 1
          refine Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
  have hleft : vwcFrameUnitary U *
      (∑ t : Fin (T + 1), pureState (ket (fun _ : Fin n ↦ false)) ⊗ₖ pureState (ket t)) =
      ∑ s : Fin (T + 1),
        ((circuitPrefixUnitary U s.1 (Nat.lt_succ_iff.mp s.2)).1 *
          pureState (ket (fun _ : Fin n ↦ false))) ⊗ₖ pureState (ket s) := by
    rw [vwcFrameUnitary, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    simp_rw [← Matrix.mul_kronecker_mul, pureState_ket_mul]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [vwcSteadyState, htriv, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [hleft, vwcFrameUnitary_conjTranspose, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  simp_rw [← Matrix.mul_kronecker_mul, pureState_ket_mul]
  rw [Finset.sum_eq_single s]
  · simp only [↓reduceIte, hpure_conj]; rfl
  · intro r _ hrs; simp [hrs.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem vwcFrameUnitary_conj_resetJump {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) (i : Fin n) :
    (vwcFrameUnitary U)ᴴ * vwcResetJump n T i * vwcFrameUnitary U = vwcResetJump n T i := by
  rw [vwcFrameUnitary_conjTranspose, vwcResetJump, Finset.sum_mul]
  simp_rw [← Matrix.mul_kronecker_mul, pureState_ket_mul]
  rw [Finset.sum_eq_single (0 : Fin (T + 1))]
  · simp only [↓reduceIte, Fin.val_zero, circuitPrefixUnitary, Submonoid.coe_one,
      Matrix.conjTranspose_one, Matrix.one_mul]
    rw [vwcFrameUnitary, Finset.mul_sum]
    simp_rw [← Matrix.mul_kronecker_mul, pureState_ket_mul]
    rw [Finset.sum_eq_single (0 : Fin (T + 1))]
    · simp only [↓reduceIte, Fin.val_zero, circuitPrefixUnitary, Submonoid.coe_one, Matrix.mul_one]
    · intro t _ ht0; simp [ht0.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s _ hs0; simp [hs0]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem vwcFrameUnitary_conj_clockJump {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) (t : Fin T) :
    (vwcFrameUnitary U)ᴴ * vwcClockJump U t * vwcFrameUnitary U =
      vwcClockJump (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t := by
  have hWH := vwcFrameUnitary_conjTranspose U
  have hps_single : ∀ (a b c : Fin (T + 1)),
      pureState (ket a) * Matrix.single b c (1 : ℂ) =
        if a = b then Matrix.single b c (1 : ℂ) else 0 := by
    intro a b c
    ext r s
    simp only [Matrix.mul_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        by_cases har : a = r <;> by_cases hcs : c = s <;>
          simp [har, hcs, eq_comm]
      · rw [ite_eq_right hab]
        simp [Ne.symm hab]
    · intro k _ hka; simp [hka]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsingle_ps : ∀ (a b c : Fin (T + 1)),
      Matrix.single a b (1 : ℂ) * pureState (ket c) =
        if b = c then Matrix.single a b (1 : ℂ) else 0 := by
    intro a b c
    ext r s
    simp only [Matrix.mul_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single c]
    · by_cases hbc : b = c
      · subst hbc
        by_cases har : a = r <;> by_cases hcs : b = s <;>
          simp [har, hcs, eq_comm]
      · rw [ite_eq_right hbc]
        simp [hbc]
    · intro k _ hkc; simp [hkc]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV_step :
      (circuitPrefixUnitary U t.succ.1 (Nat.lt_succ_iff.mp t.succ.2)).1ᴴ *
        (U t).1 *
        (circuitPrefixUnitary U t.castSucc.1 (Nat.lt_succ_iff.mp t.castSucc.2)).1 = 1 := by
    set P := circuitPrefixUnitary U t.1 (Nat.le_of_succ_le t.2)
    have hsucc : (circuitPrefixUnitary U t.succ.1 (Nat.lt_succ_iff.mp t.succ.2)).1 =
        (U t).1 * P.1 := rfl
    have hcast : (circuitPrefixUnitary U t.castSucc.1 (Nat.lt_succ_iff.mp t.castSucc.2)).1 =
        P.1 := rfl
    rw [hsucc, hcast, Matrix.conjTranspose_mul]
    have hU : (U t).1ᴴ * (U t).1 = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U t).prop
    have hP : P.1ᴴ * P.1 = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp P.prop
    calc P.1ᴴ * (U t).1ᴴ * (U t).1 * P.1
        = P.1ᴴ * ((U t).1ᴴ * (U t).1) * P.1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hP]
  have hV_step_adj :
      (circuitPrefixUnitary U t.castSucc.1 (Nat.lt_succ_iff.mp t.castSucc.2)).1ᴴ *
        (U t).1ᴴ *
        (circuitPrefixUnitary U t.succ.1 (Nat.lt_succ_iff.mp t.succ.2)).1 = 1 := by
    have h := congrArg Matrix.conjTranspose hV_step
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  simp only [vwcClockJump, mul_add, add_mul]
  congr 1
  · rw [hWH, Finset.sum_mul]
    simp_rw [← Matrix.mul_kronecker_mul, hps_single]
    rw [Finset.sum_eq_single t.succ]
    · simp only [↓reduceIte]
      rw [vwcFrameUnitary, Finset.mul_sum]
      simp_rw [← Matrix.mul_kronecker_mul, hsingle_ps]
      rw [Finset.sum_eq_single t.castSucc]
      · simp only [↓reduceIte, hV_step, Submonoid.coe_one]
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hWH, Finset.sum_mul]
    simp_rw [← Matrix.mul_kronecker_mul, hps_single]
    rw [Finset.sum_eq_single t.castSucc]
    · simp only [↓reduceIte]
      rw [vwcFrameUnitary, Finset.mul_sum]
      simp_rw [← Matrix.mul_kronecker_mul, hsingle_ps]
      rw [Finset.sum_eq_single t.succ]
      · simp only [↓reduceIte, hV_step_adj, Submonoid.coe_one, Matrix.conjTranspose_one]
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem vwc_dissipator_conj {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) (F σ : Matrix ((Fin n → Bool) × Fin (T + 1))
      ((Fin n → Bool) × Fin (T + 1)) ℂ) :
    let W := vwcFrameUnitary U
    Lindbladian.dissipator F (W * σ * Wᴴ) =
      W * Lindbladian.dissipator (Wᴴ * F * W) σ * Wᴴ := by
  intro W
  have hW2 : W * Wᴴ = 1 := by
    simpa [W, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (vwcFrameUnitary_mem_unitaryGroup U)
  rw [Lindbladian.dissipator_eq, Lindbladian.dissipator_eq]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  have h1 : W * (Wᴴ * (F * (W * (σ * (Wᴴ * (Fᴴ * (W * Wᴴ))))))) = F * (W * (σ * (Wᴴ * Fᴴ))) := by
    rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]
  have h2 : W * (σ * (Wᴴ * (Fᴴ * (W * (Wᴴ * (F * (W * Wᴴ))))))) = W * (σ * (Wᴴ * (Fᴴ * F))) := by
    rw [hW2, Matrix.mul_one, ← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]
  have h3 : W * (Wᴴ * (Fᴴ * (W * (Wᴴ * (F * (W * (σ * Wᴴ))))))) = Fᴴ * (F * (W * (σ * Wᴴ))) := by
    rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul, ← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul]
  rw [h1, h2, h3]

private theorem vwc_apply_conj {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ)
    (σ : Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ) :
    let W := vwcFrameUnitary U
    (vwcLindbladian U).apply (W * σ * Wᴴ) =
      W * (vwcLindbladian (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ))).apply σ * Wᴴ := by
  intro W
  simp only [Lindbladian.apply_eq, vwcLindbladian, Matrix.zero_mul, Matrix.mul_zero, sub_self,
    smul_zero, zero_add, Complex.ofReal_one, one_smul, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Finset.mul_sum, Finset.sum_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vwc_dissipator_conj U, vwcFrameUnitary_conj_resetJump U i]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [vwc_dissipator_conj U, vwcFrameUnitary_conj_clockJump U t]

/-- **Steady-state theorem (`Sec. III.B Eq. (de12)`)**:
`vwcSteadyState U` is a steady state of `vwcLindbladian U`. -/
theorem vwcSteadyState_isSteadyState {n T : ℕ}
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    (vwcLindbladian U).IsSteadyState (vwcSteadyState U) := by
  rw [Lindbladian.isSteadyState_iff, ← vwcFrameUnitary_conj_steady U, vwc_apply_conj]
  set σ₀ := vwcSteadyState (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ))
  have hσ₀ : σ₀ = ((T + 1 : ℂ)⁻¹) • (pureState (ket (fun _ : Fin n ↦ false)) ⊗ₖ
      (1 : Matrix (Fin (T + 1)) (Fin (T + 1)) ℂ)) := by
    have htriv : ∀ t : Fin (T + 1),
        circuitState (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t =
          ket (fun _ ↦ false) := by
      intro t
      have hpref : ∀ (k : ℕ) (hk : k ≤ T),
          circuitPrefixUnitary (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) k hk = 1 := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ih => simp [circuitPrefixUnitary, ih]
      simp [circuitState, hpref]
    simp only [σ₀, vwcSteadyState, htriv]
    congr 1
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, pureState_apply, ket_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    · intro t _ hta; simp [hta.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hzero : (vwcLindbladian (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ))).apply σ₀ =
      0 := by
    simp only [Lindbladian.apply_eq, vwcLindbladian, Matrix.zero_mul, Matrix.mul_zero, sub_self,
      smul_zero, zero_add, Complex.ofReal_one, one_smul, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    have h1 : ∀ i : Fin n, Lindbladian.dissipator (vwcResetJump n T i) σ₀ = 0 := by
      intro i
      have hFiσ : vwcResetJump n T i * σ₀ = 0 := by
        rw [hσ₀, Matrix.mul_smul, vwcResetJump, ← Matrix.mul_kronecker_mul]
        have hq : qubitResetOp i * pureState (ket (fun _ : Fin n ↦ false)) = 0 := by
          ext x y
          simp only [Matrix.mul_apply, qubitResetOp, Matrix.of_apply, pureState_apply, ket_apply,
            Matrix.zero_apply]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : z = (fun _ ↦ false)
          · subst hz; simp
          · simp [hz]
        rw [hq, Matrix.zero_kronecker, smul_zero]
      have hFHF : (vwcResetJump n T i)ᴴ * vwcResetJump n T i * σ₀ = 0 := by
        rw [Matrix.mul_assoc, hFiσ, Matrix.mul_zero]
      have hσFHF : σ₀ * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i) = 0 := by
        have h := congrArg Matrix.conjTranspose hFHF
        have hσH : σ₀ᴴ = σ₀ :=
          (vwcSteadyState_isDensityMatrix (fun _ : Fin T ↦ 1)).posSemidef.isHermitian.eq
        simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hσH] using h
      simp [Lindbladian.dissipator_eq, hFiσ, hFHF, hσFHF]
    have h2 : ∀ t : Fin T,
        Lindbladian.dissipator
          (vwcClockJump (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t) σ₀ = 0 := by
      intro t
      set F := vwcClockJump (fun _ : Fin T ↦ (1 : unitaryGroup (Fin n → Bool) ℂ)) t
      have hFH : Fᴴ = F := vwcClockJump_one_conjTranspose t
      have hcomm : F * σ₀ = σ₀ * F := by
        rw [hσ₀, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [F, vwcClockJump, Submonoid.coe_one, Matrix.conjTranspose_one, add_mul, mul_add,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hm1 : F * σ₀ * F = σ₀ * F * F := by rw [hcomm]
      have hm2 : σ₀ * (F * F) = σ₀ * F * F := (Matrix.mul_assoc σ₀ F F).symm
      have hm3 : (F * F) * σ₀ = σ₀ * F * F := by
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm]
      rw [Lindbladian.dissipator_eq, hFH, hm1, hm2, hm3]
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]; ring
    simp [h1, h2]
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul]

/-! ### Uniqueness for `T ≠ 1` and explicit counterexample at `T = 1` -/

private theorem psd_entry_zero_of_diag_zero {α : Type*} [Finite α]
    {M : Matrix α α ℂ} (hM : M.PosSemidef) {p : α} (hp : M p p = 0) (q : α) :
    M p q = 0 ∧ M q p = 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hH := hM.isHermitian
  have hqp : M q p = star (M p q) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq q) p).symm
  suffices h0 : M p q = 0 from ⟨h0, by rw [hqp, h0, star_zero]⟩
  by_contra hne
  have hqq_re : 0 ≤ (M q q).re := by
    have hx := hM.re_dotProduct_nonneg (fun a ↦ if a = q then (1 : ℂ) else 0)
    have heq : (star (fun a ↦ if a = q then (1 : ℂ) else 0) ⬝ᵥ
        (M *ᵥ fun a ↦ if a = q then (1 : ℂ) else 0)) = M q q := by
      simp [dotProduct, mulVec]
    simpa [heq] using hx
  set t : ℝ := Complex.normSq (M p q) / ((M q q).re + 1)
  have ht_pos : 0 < t := div_pos (Complex.normSq_pos.mpr hne) (by linarith)
  set x : α → ℂ := fun a ↦
    (if a = p then -M p q else 0) + (if a = q then (t : ℂ) else 0)
  have hquad : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := hM.re_dotProduct_nonneg x
  have hval : (star x ⬝ᵥ (M *ᵥ x)).re =
      -2 * t * Complex.normSq (M p q) + t ^ 2 * (M q q).re := by
    have hdot : star x ⬝ᵥ (M *ᵥ x) =
        (-star (M p q)) * (M p p * (-M p q) + M p q * (t : ℂ)) +
          (t : ℂ) * (M q p * (-M p q) + M q q * (t : ℂ)) := by
      have hMx : ∀ a : α, (M *ᵥ x) a = M a p * (-M p q) + M a q * (t : ℂ) := fun a ↦ by
        simp [mulVec, dotProduct, x, mul_add, Finset.sum_add_distrib]
      have hstar : ∀ a : α, star (x a) =
          (if a = p then -star (M p q) else 0) + (if a = q then (t : ℂ) else 0) := fun a ↦ by
        simp only [x, star_add]
        congr 1
        · by_cases hap : a = p <;> simp [hap]
        · by_cases haq : a = q <;> simp [haq]
      simp only [dotProduct, Pi.star_apply, hMx, hstar, add_mul, Finset.sum_add_distrib]
      simp
    rw [hdot, hp, hqp]
    have halg : (-star (M p q)) * (0 * (-M p q) + M p q * (t : ℂ)) +
        (t : ℂ) * (star (M p q) * (-M p q) + M q q * (t : ℂ)) =
        ((-2 * t * Complex.normSq (M p q) : ℝ) : ℂ) + (((t ^ 2 : ℝ) : ℂ) * M q q) := by
      have hns : star (M p q) * M p q = (Complex.normSq (M p q) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      push_cast
      linear_combination -(2 : ℂ) * (t : ℂ) * hns
    rw [halg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hlt : t * (M q q).re < Complex.normSq (M p q) := by
    have hmul : t * ((M q q).re + 1) = Complex.normSq (M p q) :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hneg : -2 * t * Complex.normSq (M p q) + t ^ 2 * (M q q).re < 0 := by
    nlinarith [Complex.normSq_pos.mpr hne]
  linarith

private theorem trace_mul_dissipator_eq_zero_of_comm {α : Type*} [Fintype α]
    {P F σ : Matrix α α ℂ} (hPF : P * F = F * P) (hPFH : P * Fᴴ = Fᴴ * P) :
    (P * Lindbladian.dissipator F σ).trace = 0 := by
  simp only [Lindbladian.dissipator_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul]
  have h1 : (P * (F * σ * Fᴴ)).trace = (Fᴴ * F * P * σ).trace := by
    calc (P * (F * σ * Fᴴ)).trace
        = (P * F * σ * Fᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Fᴴ * (P * F * σ)).trace := Matrix.trace_mul_comm _ _
      _ = (Fᴴ * F * P * σ).trace := by rw [hPF]; simp only [Matrix.mul_assoc]
  have h2 : (P * (Fᴴ * F * σ)).trace = (Fᴴ * F * P * σ).trace := by
    calc (P * (Fᴴ * F * σ)).trace
        = (P * Fᴴ * F * σ).trace := by simp only [Matrix.mul_assoc]
      _ = (Fᴴ * P * F * σ).trace := by rw [hPFH]
      _ = (Fᴴ * (P * F) * σ).trace := by simp only [Matrix.mul_assoc]
      _ = (Fᴴ * F * P * σ).trace := by rw [hPF]; simp only [Matrix.mul_assoc]
  have h3 : (P * (σ * (Fᴴ * F))).trace = (Fᴴ * F * P * σ).trace := by
    calc (P * (σ * (Fᴴ * F))).trace
        = ((P * σ) * (Fᴴ * F)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Fᴴ * F) * (P * σ)).trace := Matrix.trace_mul_comm _ _
      _ = (Fᴴ * F * P * σ).trace := by simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]
  simp only [smul_eq_mul]
  ring

private theorem trace_hermitian_dissipator_re {α : Type*} [Fintype α]
    {F σ : Matrix α α ℂ} (hFH : Fᴴ = F) (hσH : σᴴ = σ) :
    ((σᴴ * Lindbladian.dissipator F σ).trace).re =
      -(1 / 2 : ℝ) * ∑ p : α, ∑ q : α, ‖(F * σ - σ * F) p q‖ ^ 2 := by
  set C := F * σ - σ * F
  have hCH : Cᴴ = σ * F - F * σ := by
    simp only [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hFH, hσH]
  have htrC : (Cᴴ * C).trace = -(2 : ℂ) * (σᴴ * Lindbladian.dissipator F σ).trace := by
    have hA : (F * σ * (F * σ)).trace = (σ * (F * σ * F)).trace := by
      calc (F * σ * (F * σ)).trace
          = ((F * σ * F) * σ).trace := by simp only [Matrix.mul_assoc]
        _ = (σ * (F * σ * F)).trace := Matrix.trace_mul_comm _ _
    have hB : (F * σ * (σ * F)).trace = (σ * (σ * (F * F))).trace := by
      calc (F * σ * (σ * F)).trace
          = ((F * σ * σ) * F).trace := by simp only [Matrix.mul_assoc]
        _ = (F * (F * σ * σ)).trace := Matrix.trace_mul_comm _ _
        _ = ((F * F) * (σ * σ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((σ * σ) * (F * F)).trace := Matrix.trace_mul_comm _ _
        _ = (σ * (σ * (F * F))).trace := by simp only [Matrix.mul_assoc]
    have hD : (σ * F * (F * σ)).trace = (σ * (F * F * σ)).trace := by
      simp only [Matrix.mul_assoc]
    have hE : (σ * F * (σ * F)).trace = (σ * (F * σ * F)).trace := by
      simp only [Matrix.mul_assoc]
    rw [hCH]
    simp only [C, Lindbladian.dissipator_eq, hFH, hσH, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hA, hB, hD, hE]
    ring
  have hsum : ((Cᴴ * C).trace).re = ∑ p : α, ∑ q : α, ‖C p q‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hre := congrArg Complex.re htrC
  rw [hsum, Complex.mul_re] at hre
  have hneg2 : (-(2 : ℂ)).re = -2 ∧ (-(2 : ℂ)).im = 0 := by norm_num
  rw [hneg2.1, hneg2.2, zero_mul, sub_zero] at hre
  linarith

private theorem commutant_adjacentSwap {T : ℕ} (hT : T ≠ 1)
    {A : Matrix (Fin (T + 1)) (Fin (T + 1)) ℂ}
    (hcomm : ∀ s : Fin T,
      (Matrix.single s.succ s.castSucc (1 : ℂ) + Matrix.single s.castSucc s.succ (1 : ℂ)) * A =
        A * (Matrix.single s.succ s.castSucc (1 : ℂ) + Matrix.single s.castSucc s.succ (1 : ℂ))) :
    ∀ a b : Fin (T + 1), A a b = if a = b then A 0 0 else 0 := by
  have hmulL : ∀ (s : Fin T) (a b : Fin (T + 1)),
      ((Matrix.single s.succ s.castSucc (1 : ℂ) +
        Matrix.single s.castSucc s.succ (1 : ℂ)) * A) a b =
        (if a = s.succ then A s.castSucc b else 0) +
          (if a = s.castSucc then A s.succ b else 0) := by
    intro s a b
    rw [Matrix.add_mul]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
    congr 1
    · rw [Finset.sum_eq_single s.castSucc]
      · by_cases ha : a = s.succ <;> simp [ha, eq_comm]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single s.succ]
      · by_cases ha : a = s.castSucc <;> simp [ha, eq_comm]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hmulR : ∀ (s : Fin T) (a b : Fin (T + 1)),
      (A * (Matrix.single s.succ s.castSucc (1 : ℂ) +
        Matrix.single s.castSucc s.succ (1 : ℂ))) a b =
        (if b = s.castSucc then A a s.succ else 0) +
          (if b = s.succ then A a s.castSucc else 0) := by
    intro s a b
    rw [Matrix.mul_add]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
    congr 1
    · rw [Finset.sum_eq_single s.succ]
      · by_cases hb : b = s.castSucc <;> simp [hb, eq_comm]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single s.castSucc]
      · by_cases hb : b = s.succ <;> simp [hb, eq_comm]
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hentry : ∀ (s : Fin T) (a b : Fin (T + 1)),
      (if a = s.succ then A s.castSucc b else 0) +
        (if a = s.castSucc then A s.succ b else 0) =
      (if b = s.castSucc then A a s.succ else 0) +
        (if b = s.succ then A a s.castSucc else 0) := fun s a b ↦ by
    have h := congrFun (congrFun (hcomm s) a) b
    rwa [hmulL, hmulR] at h
  have hne_pair : ∀ s : Fin T, s.succ ≠ s.castSucc := fun s h ↦ by
    have := congrArg Fin.val h; simp at this
  have hdiag : ∀ a : Fin (T + 1), A a a = A 0 0 := by
    intro a
    obtain ⟨k, hk⟩ := a
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_lt_succ hk
      set s : Fin T := ⟨k, hkT⟩
      have hstep := hentry s s.succ s.castSucc
      simp only [↓reduceIte, hne_pair s, (hne_pair s).symm, add_zero] at hstep
      have h0 : s.succ = ⟨k + 1, hk⟩ := rfl
      have h1 : s.castSucc = ⟨k, Nat.lt_of_succ_lt hk⟩ := rfl
      rw [← h0, ← hstep, h1]
      exact ih (Nat.lt_of_succ_lt hk)
  have hcol0 : ∀ (s : Fin T) (b : Fin (T + 1)),
      b ≠ s.castSucc → b ≠ s.succ → A s.castSucc b = 0 ∧ A s.succ b = 0 := by
    intro s b hb1 hb2
    have h1 := hentry s s.succ b
    have h2 := hentry s s.castSucc b
    simp only [↓reduceIte, hne_pair s, (hne_pair s).symm, hb1, hb2, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hrow0 : ∀ (s : Fin T) (a : Fin (T + 1)),
      a ≠ s.castSucc → a ≠ s.succ → A a s.castSucc = 0 ∧ A a s.succ = 0 := by
    intro s a ha1 ha2
    have h1 := hentry s a s.succ
    have h2 := hentry s a s.castSucc
    simp only [↓reduceIte, hne_pair s, (hne_pair s).symm, ha1, ha2, add_zero, zero_add] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  intro a b
  by_cases hab : a = b
  · subst hab; simp [hdiag a]
  · rw [ite_eq_right hab]
    have hT2 : 2 ≤ T := by
      by_contra hlt
      have hT0 : T = 0 := by omega
      subst hT0
      exact hab (Fin.ext (by omega))
    have hval_ne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · by_cases ha0 : 0 < a.1
      · set s : Fin T := ⟨a.1 - 1, by omega⟩
        have ha : a = s.succ := Fin.ext (by simp [s]; omega)
        have hb1 : b ≠ s.castSucc := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
        have hb2 : b ≠ s.succ := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
        rw [ha]; exact (hcol0 s b hb1 hb2).2
      · by_cases hbT : b.1 < T
        · set s : Fin T := ⟨b.1, hbT⟩
          have hb : b = s.castSucc := Fin.ext (by simp [s])
          have ha1 : a ≠ s.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp [s] at this; omega
          have ha2 : a ≠ s.succ := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
          rw [hb]; exact (hrow0 s a ha1 ha2).1
        · set s : Fin T := ⟨0, by omega⟩
          have ha : a = s.castSucc := Fin.ext (show a.1 = 0 by omega)
          have hb1 : b ≠ s.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp [s] at this; omega
          have hb2 : b ≠ s.succ := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
          rw [ha]; exact (hcol0 s b hb1 hb2).1
    · by_cases hb0 : 0 < b.1
      · set s : Fin T := ⟨b.1 - 1, by omega⟩
        have hb : b = s.succ := Fin.ext (by simp [s]; omega)
        have ha1 : a ≠ s.castSucc := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
        have ha2 : a ≠ s.succ := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
        rw [hb]; exact (hrow0 s a ha1 ha2).2
      · by_cases haT : a.1 < T
        · set s : Fin T := ⟨a.1, haT⟩
          have ha : a = s.castSucc := Fin.ext (by simp [s])
          have hb1 : b ≠ s.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp [s] at this; omega
          have hb2 : b ≠ s.succ := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
          rw [ha]; exact (hcol0 s b hb1 hb2).1
        · set s : Fin T := ⟨0, by omega⟩
          have hb : b = s.castSucc := Fin.ext (show b.1 = 0 by omega)
          have ha1 : a ≠ s.castSucc := fun h ↦ by
            have := congrArg Fin.val h; simp [s] at this; omega
          have ha2 : a ≠ s.succ := fun h ↦ by have := congrArg Fin.val h; simp [s] at this; omega
          rw [hb]; exact (hrow0 s a ha1 ha2).1

/-- **Strict uniqueness of the circuit-encoded steady state (`Sec. III.B`, for all `T ≠ 1`)**:
whenever `T ≠ 1`, `vwcSteadyState U` is the *unique* density matrix in the kernel of
`vwcLindbladian U`. (At `T = 1`, uniqueness fails; see `vwcSteadyState_not_unique_of_eq_one`.) -/
theorem vwcSteadyState_unique {n T : ℕ} (hT : T ≠ 1)
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ)
    {ρ : Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ}
    (hρ : IsDensityMatrix ρ) (hss : (vwcLindbladian U).IsSteadyState ρ) :
    ρ = vwcSteadyState U := by
  set W := vwcFrameUnitary U
  set U₁ : Fin T → unitaryGroup (Fin n → Bool) ℂ := fun _ ↦ 1
  set σ := Wᴴ * ρ * W
  have hW1 : Wᴴ * W = 1 := by
    simpa [W, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (vwcFrameUnitary_mem_unitaryGroup U)
  have hW2 : W * Wᴴ = 1 := by
    simpa [W, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (vwcFrameUnitary_mem_unitaryGroup U)
  have hρ_eq : ρ = W * σ * Wᴴ := by
    simp only [σ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW2, Matrix.one_mul, Matrix.mul_one]
  have hσ_dm : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · simpa [σ, Matrix.mul_assoc] using hρ.posSemidef.conjTranspose_mul_mul_same W
    · calc (Wᴴ * ρ * W).trace = (W * (Wᴴ * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = (W * Wᴴ * ρ).trace := by simp only [Matrix.mul_assoc]
        _ = ρ.trace := by rw [hW2, Matrix.one_mul]
        _ = 1 := hρ.trace_eq_one
  have hσ_ss : (vwcLindbladian U₁).apply σ = 0 := by
    have h0 : W * (vwcLindbladian U₁).apply σ * Wᴴ = 0 := by
      rw [← vwc_apply_conj U σ, ← hρ_eq]
      exact (Lindbladian.isSteadyState_iff _ _).mp hss
    calc (vwcLindbladian U₁).apply σ
        = Wᴴ * (W * (vwcLindbladian U₁).apply σ * Wᴴ) * W := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul, Matrix.mul_one]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  -- Step A: σ (x, 0) (x, 0) = 0 for all x ≠ 0^n via single-qubit number projectors P_i.
  have hzero_at0 : ∀ x : Fin n → Bool, x ≠ (fun _ ↦ false) →
      ∀ q : (Fin n → Bool) × Fin (T + 1), σ (x, 0) q = 0 ∧ σ q (x, 0) = 0 := by
    have hdiag0 : ∀ (i : Fin n) (x : Fin n → Bool), x i = true → σ (x, 0) (x, 0) = 0 := by
      intro i
      let P : Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ :=
        Matrix.diagonal fun p ↦ if p.1 i = true then 1 else 0
      have hPH : Pᴴ = P := by
        ext p q
        by_cases hpq : p = q
        · subst hpq
          simp only [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
          split_ifs <;> simp
        · simp [P, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hpq,
            Matrix.diagonal_apply_ne _ (Ne.symm hpq)]
      have hcomm_clock : ∀ t : Fin T,
          P * vwcClockJump U₁ t = vwcClockJump U₁ t * P := fun t ↦ by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal, vwcClockJump, U₁, Submonoid.coe_one,
          Matrix.conjTranspose_one, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply,
          Matrix.single_apply]
        by_cases hxy : x = y
        · subst hxy; ring
        · simp [hxy]
      have hcomm_other : ∀ j : Fin n, j ≠ i →
          P * vwcResetJump n T j = vwcResetJump n T j * P := fun j hji ↦ by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal, vwcResetJump, kroneckerMap_apply,
          qubitResetOp, Matrix.of_apply]
        by_cases hcond : x j = false ∧ y j = true ∧ ∀ k, k ≠ j → x k = y k
        · have hxi : x i = y i := hcond.2.2 i hji.symm
          simp only [hxi]; ring
        · simp [hcond]
      have hcomm_otherH : ∀ j : Fin n, j ≠ i →
          P * (vwcResetJump n T j)ᴴ = (vwcResetJump n T j)ᴴ * P := fun j hji ↦ by
        have h := congrArg Matrix.conjTranspose (hcomm_other j hji)
        simpa [Matrix.conjTranspose_mul, hPH] using h.symm
      have hPF_i : P * vwcResetJump n T i = 0 := by
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [P, Matrix.diagonal_mul, vwcResetJump, kroneckerMap_apply, qubitResetOp,
          Matrix.of_apply, Matrix.zero_apply]
        by_cases hxi : x i = true <;> simp [hxi]
      have hFHF_i : (vwcResetJump n T i)ᴴ * vwcResetJump n T i =
          Matrix.diagonal fun p ↦ if p.1 i = true ∧ p.2 = 0 then 1 else 0 := by
        have hqH : (qubitResetOp i)ᴴ * qubitResetOp i =
            Matrix.diagonal fun x : Fin n → Bool ↦ if x i = true then 1 else 0 := by
          ext x y
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qubitResetOp, Matrix.of_apply]
          by_cases hxy : x = y
          · subst hxy
            simp only [Matrix.diagonal_apply_eq]
            by_cases hxi : x i = true
            · rw [ite_eq_left hxi]
              rw [Finset.sum_eq_single (Function.update x i false)]
              · have hcond_u : Function.update x i false i = false ∧ x i = true ∧
                    ∀ j, j ≠ i → Function.update x i false j = x j :=
                  ⟨Function.update_self _ _ _, hxi, fun j hj ↦ Function.update_of_ne hj _ _⟩
                rw [ite_eq_left hcond_u, star_one, mul_one]
              · intro z _ hz
                by_cases hcond : z i = false ∧ x i = true ∧ ∀ j, j ≠ i → z j = x j
                · exfalso; apply hz; funext k
                  by_cases hki : k = i
                  · subst hki; simp [hcond.1]
                  · rw [Function.update_of_ne hki]; exact hcond.2.2 k hki
                · rw [ite_eq_right hcond, star_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_right hxi]
              refine Finset.sum_eq_zero fun z _ ↦ by simp [hxi]
          · rw [Matrix.diagonal_apply_ne _ hxy]
            refine Finset.sum_eq_zero fun z _ ↦ ?_
            by_cases h1 : z i = false ∧ x i = true ∧ ∀ j, j ≠ i → z j = x j
            · by_cases h2 : z i = false ∧ y i = true ∧ ∀ j, j ≠ i → z j = y j
              · exfalso; apply hxy; funext k
                by_cases hki : k = i
                · subst hki; rw [h1.2.1, h2.2.1]
                · rw [← h1.2.2 k hki, h2.2.2 k hki]
              · rw [ite_eq_right h2, mul_zero]
            · rw [ite_eq_right h1, star_zero, zero_mul]
        have hp0H : (pureState (ket (0 : Fin (T + 1))))ᴴ = pureState (ket 0) :=
          (posSemidef_pureState (ket 0)).isHermitian.eq
        rw [vwcResetJump, kronecker_conjTranspose_c, hp0H, ← Matrix.mul_kronecker_mul, hqH,
          pureState_mul_self_of_norm_one (norm_ket _)]
        ext ⟨x, a⟩ ⟨y, b⟩
        simp only [kroneckerMap_apply, pureState_apply, ket_apply]
        by_cases hxy : x = y
        · subst hxy
          by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq]
            by_cases hxi : x i = true <;> by_cases ha0 : a = 0 <;> simp [hxi, ha0]
          · have hne : (x, a) ≠ (x, b) := fun h ↦ hab (congrArg Prod.snd h)
            rw [Matrix.diagonal_apply_ne _ hne]
            by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all
        · have hne : (x, a) ≠ (y, b) := fun h ↦ hxy (congrArg Prod.fst h)
          rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hxy, zero_mul]
      have hPFHF_i : P * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i) =
          (vwcResetJump n T i)ᴴ * vwcResetJump n T i := by
        rw [hFHF_i]; ext ⟨x, a⟩ ⟨y, b⟩
        simp only [P, Matrix.diagonal_mul]
        by_cases hxy : (x, a) = (y, b)
        · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
          simp only [Matrix.diagonal_apply_eq]
          by_cases hxi : x i = true <;> by_cases ha0 : a = 0 <;> simp [hxi, ha0]
        · simp [Matrix.diagonal_apply_ne _ hxy]
      have hFHF_iP : ((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * P =
          (vwcResetJump n T i)ᴴ * vwcResetJump n T i := by
        have h := congrArg Matrix.conjTranspose hPFHF_i
        have hFH : ((vwcResetJump n T i)ᴴ * vwcResetJump n T i)ᴴ =
            (vwcResetJump n T i)ᴴ * vwcResetJump n T i := by
          simp [Matrix.conjTranspose_mul]
        simpa [Matrix.conjTranspose_mul, hPH, hFH] using h
      have htr_i : (P * Lindbladian.dissipator (vwcResetJump n T i) σ).trace =
          -(((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace := by
        simp only [Lindbladian.dissipator_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        have h1 : (P * (vwcResetJump n T i * σ * (vwcResetJump n T i)ᴴ)).trace = 0 := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPF_i, Matrix.zero_mul, Matrix.zero_mul,
            Matrix.trace_zero]
        have h2 : (P * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i * σ)).trace =
            (((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace := by
          rw [← Matrix.mul_assoc, hPFHF_i]
        have h3 : (P * (σ * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i))).trace =
            (((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace := by
          calc (P * (σ * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i))).trace
              = ((P * σ) * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i)).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * (P * σ)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = (((vwcResetJump n T i)ᴴ * vwcResetJump n T i * P) * σ).trace := by
                  simp only [Matrix.mul_assoc]
            _ = (((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace := by rw [hFHF_iP]
        rw [h1, h2, h3]; ring
      have htr_zero : (P * (vwcLindbladian U₁).apply σ).trace = 0 := by
        rw [hσ_ss, Matrix.mul_zero, Matrix.trace_zero]
      have htr_eq : (P * (vwcLindbladian U₁).apply σ).trace =
          -(((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace := by
        simp only [Lindbladian.apply_eq, vwcLindbladian, Matrix.zero_mul, Matrix.mul_zero, sub_self,
          smul_zero, zero_add, Complex.ofReal_one, one_smul, Fintype.sum_sum_type, Sum.elim_inl,
          Sum.elim_inr, Matrix.mul_add, Matrix.trace_add, Finset.mul_sum, Matrix.trace_sum]
        have hclk : ∑ t : Fin T, (P * Lindbladian.dissipator (vwcClockJump U₁ t) σ).trace = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hH : (vwcClockJump U₁ t)ᴴ = vwcClockJump U₁ t := vwcClockJump_one_conjTranspose t
          exact trace_mul_dissipator_eq_zero_of_comm (hcomm_clock t)
            (by rw [hH]; exact hcomm_clock t)
        rw [hclk, add_zero, Finset.sum_eq_single i]
        · exact htr_i
        · intro j _ hji
          exact trace_mul_dissipator_eq_zero_of_comm (hcomm_other j hji) (hcomm_otherH j hji)
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_zero :
          ∑ x : Fin n → Bool, (if x i = true then (σ (x, 0) (x, 0)).re else 0) = 0 := by
        have htr0 : (((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace = 0 := by
          have : -(((vwcResetJump n T i)ᴴ * vwcResetJump n T i) * σ).trace = 0 :=
            htr_eq.symm.trans htr_zero
          exact neg_eq_zero.mp this
        have hre := congrArg Complex.re htr0
        simp only [hFHF_i, Matrix.trace, Matrix.diag_apply, Complex.zero_re, Complex.re_sum,
          Fintype.sum_prod_type] at hre
        have hsimp : ∑ x : Fin n → Bool, ∑ a : Fin (T + 1),
            ((Matrix.diagonal (fun p : (Fin n → Bool) × Fin (T + 1) ↦
              if p.1 i = true ∧ p.2 = 0 then (1 : ℂ) else 0) * σ) (x, a) (x, a)).re =
            ∑ x : Fin n → Bool, if x i = true then (σ (x, 0) (x, 0)).re else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single (0 : Fin (T + 1))]
          · simp only [Matrix.diagonal_mul]
            by_cases hxi : x i = true <;> simp [hxi]
          · intro a _ ha; simp [Matrix.diagonal_mul, ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [hsimp] at hre
      have hnonneg : ∀ x : Fin n → Bool,
          0 ≤ (if x i = true then (σ (x, 0) (x, 0)).re else 0) := fun x ↦ by
        split_ifs
        · have hx := hσ_dm.posSemidef.re_dotProduct_nonneg
            (fun p ↦ if p = (x, (0 : Fin (T + 1))) then (1 : ℂ) else 0)
          have heq : (star (fun p ↦ if p = (x, (0 : Fin (T + 1))) then (1 : ℂ) else 0) ⬝ᵥ
              (σ *ᵥ fun p ↦ if p = (x, (0 : Fin (T + 1))) then (1 : ℂ) else 0)) =
              σ (x, 0) (x, 0) := by simp [dotProduct, mulVec]
          simpa [heq] using hx
        · exact le_refl 0
      intro x hxi
      have hre0 : (σ (x, 0) (x, 0)).re = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnonneg y).mp hsum_zero x
          (Finset.mem_univ x)
        simpa [hxi] using h
      have him0 : (σ (x, 0) (x, 0)).im = 0 := by
        have hH := congrFun (congrFun hσ_dm.posSemidef.isHermitian.eq (x, 0)) (x, 0)
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
        have him := congrArg Complex.im hH
        simp only [Complex.conj_im] at him
        linarith
      exact Complex.ext hre0 him0
    intro x hx q
    have hex : ∃ i : Fin n, x i = true := by
      by_contra hall
      push Not at hall
      apply hx; funext i
      cases h : x i
      · rfl
      · exact absurd h (hall i)
    obtain ⟨i, hxi⟩ := hex
    exact psd_entry_zero_of_diag_zero hσ_dm.posSemidef (hdiag0 i x hxi) q
  -- Step B: every reset dissipator vanishes on σ.
  have hreset_zero : ∀ i : Fin n, Lindbladian.dissipator (vwcResetJump n T i) σ = 0 := by
    intro i
    have hFσ : vwcResetJump n T i * σ = 0 := by
      ext ⟨x, a⟩ q
      simp only [Matrix.mul_apply, vwcResetJump, kroneckerMap_apply, qubitResetOp, Matrix.of_apply,
        pureState_apply, ket_apply, Matrix.zero_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hb0 : b = 0
      · subst hb0
        by_cases hyi : y i = true
        · have hyne : y ≠ (fun _ ↦ false) := fun h ↦ by
            have := congrFun h i; simp [hyi] at this
          rw [(hzero_at0 y hyne q).1, mul_zero]
        · simp [hyi]
      · simp [hb0]
    have hFHF : (vwcResetJump n T i)ᴴ * vwcResetJump n T i * σ = 0 := by
      rw [Matrix.mul_assoc, hFσ, Matrix.mul_zero]
    have hσFHF : σ * ((vwcResetJump n T i)ᴴ * vwcResetJump n T i) = 0 := by
      have h := congrArg Matrix.conjTranspose hFHF
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hσ_dm.posSemidef.isHermitian.eq] using h
    simp [Lindbladian.dissipator_eq, hFσ, hFHF, hσFHF]
  -- Step C & D: clock dissipators sum to 0, hence σ commutes with every clock jump.
  have hclock_sum : ∑ t : Fin T, Lindbladian.dissipator (vwcClockJump U₁ t) σ = 0 := by
    have h := hσ_ss
    simp only [Lindbladian.apply_eq, vwcLindbladian, Matrix.zero_mul, Matrix.mul_zero, sub_self,
      smul_zero, zero_add, Complex.ofReal_one, one_smul, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, hreset_zero, Finset.sum_const_zero, zero_add] at h
    exact h
  have hclock_comm : ∀ t : Fin T, vwcClockJump U₁ t * σ = σ * vwcClockJump U₁ t := by
    have htr0 :
        ((σᴴ * ∑ t : Fin T, Lindbladian.dissipator (vwcClockJump U₁ t) σ).trace).re = 0 := by
      rw [hclock_sum, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum] at htr0
    have hterm : ∀ t : Fin T,
        ((σᴴ * Lindbladian.dissipator (vwcClockJump U₁ t) σ).trace).re =
          -(1 / 2 : ℝ) * ∑ p, ∑ q, ‖(vwcClockJump U₁ t * σ - σ * vwcClockJump U₁ t) p q‖ ^ 2 := by
      intro t
      have hFH : (vwcClockJump U₁ t)ᴴ = vwcClockJump U₁ t := vwcClockJump_one_conjTranspose t
      exact trace_hermitian_dissipator_re hFH hσ_dm.posSemidef.isHermitian.eq
    simp_rw [hterm, ← Finset.mul_sum] at htr0
    have hsum0 : ∑ t : Fin T,
        ∑ p, ∑ q, ‖(vwcClockJump U₁ t * σ - σ * vwcClockJump U₁ t) p q‖ ^ 2 = 0 := by linarith
    intro t
    have ht0 : ∑ p, ∑ q, ‖(vwcClockJump U₁ t * σ - σ * vwcClockJump U₁ t) p q‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _).mp hsum0 t
        (Finset.mem_univ t)
    ext p q
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
      Finset.sum_nonneg fun q' _ ↦ sq_nonneg _).mp ht0 p (Finset.mem_univ p)
    have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ sq_nonneg _).mp hp0 q
      (Finset.mem_univ q)
    have hdiff : (vwcClockJump U₁ t * σ - σ * vwcClockJump U₁ t) p q = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hq0)
    exact sub_eq_zero.mp hdiff
  -- Step E & F: apply commutant_adjacentSwap to each system block (x, y).
  have hσ_block : ∀ (x y : Fin n → Bool) (a b : Fin (T + 1)),
      σ (x, a) (y, b) = if a = b then σ (x, 0) (y, 0) else 0 := by
    intro x y
    let A : Matrix (Fin (T + 1)) (Fin (T + 1)) ℂ := fun a b ↦ σ (x, a) (y, b)
    refine commutant_adjacentSwap hT (A := A) (fun s ↦ ?_)
    ext a b
    have hc := congrFun (congrFun (hclock_comm s) (x, a)) (y, b)
    have hL : (vwcClockJump U₁ s * σ) (x, a) (y, b) =
        ((Matrix.single s.succ s.castSucc (1 : ℂ) +
          Matrix.single s.castSucc s.succ (1 : ℂ)) * A) a b := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, vwcClockJump, U₁, Submonoid.coe_one,
        Matrix.conjTranspose_one, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single x]
      · simp [A]
      · intro z _ hzx; simp [hzx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (σ * vwcClockJump U₁ s) (x, a) (y, b) =
        (A * (Matrix.single s.succ s.castSucc (1 : ℂ) +
          Matrix.single s.castSucc s.succ (1 : ℂ))) a b := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, vwcClockJump, U₁, Submonoid.coe_one,
        Matrix.conjTranspose_one, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single y]
      · simp [A]
      · intro z _ hzy; simp [hzy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hL, hR] at hc
  have hσ_entry : ∀ (x y : Fin n → Bool) (a b : Fin (T + 1)),
      σ (x, a) (y, b) = if x = (fun _ ↦ false) ∧ y = (fun _ ↦ false) ∧ a = b then
        σ ((fun _ ↦ false), 0) ((fun _ ↦ false), 0) else 0 := by
    intro x y a b
    rw [hσ_block x y a b]
    by_cases hx : x = (fun _ ↦ false)
    · subst hx
      by_cases hy : y = (fun _ ↦ false)
      · subst hy; simp
      · have h0 := (hzero_at0 y hy ((fun _ ↦ false), 0)).2
        simp [hy, h0]
    · have h0 := (hzero_at0 x hx (y, 0)).1
      simp [hx, h0]
  have hval0 : σ ((fun _ ↦ false), 0) ((fun _ ↦ false), 0) = ((T + 1 : ℂ)⁻¹) := by
    have htr := hσ_dm.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] at htr
    have hsum : ∑ x : Fin n → Bool, ∑ a : Fin (T + 1), σ (x, a) (x, a) =
        ((T + 1 : ℂ)) * σ ((fun _ ↦ false), 0) ((fun _ ↦ false), 0) := by
      rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
      · trans ∑ _a : Fin (T + 1), σ ((fun _ ↦ false), 0) ((fun _ ↦ false), 0)
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hσ_entry]
          simp
        · simp [Nat.cast_add, Nat.cast_one]
      · intro x _ hx
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [hσ_entry]; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at htr
    have hTne : (T + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero T
    exact mul_left_cancel₀ hTne (htr.trans (mul_inv_cancel₀ hTne).symm)
  have hσ_eq : σ = vwcSteadyState U₁ := by
    have htriv : ∀ t : Fin (T + 1), circuitState U₁ t = ket (fun _ ↦ false) := by
      intro t
      have hpref : ∀ (k : ℕ) (hk : k ≤ T), circuitPrefixUnitary U₁ k hk = 1 := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ih => simp [circuitPrefixUnitary, U₁, ih]
      simp [circuitState, hpref]
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [hσ_entry, hval0]
    simp only [vwcSteadyState, htriv, Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply,
      pureState_apply, ket_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · by_cases hx : x = (fun _ ↦ false) <;> by_cases hy : y = (fun _ ↦ false) <;>
        by_cases hab : a = b
      all_goals simp [hx, hy, hab, Ne.symm]
    · intro t _ hta; simp [hta.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hρ_eq, hσ_eq, vwcFrameUnitary_conj_steady U]

/-- **Formalization Note (`T = 1` non-uniqueness of `Eq. (de11)`–`(de12)`)**:
at `T = 1`, the single Hermitian clock-jump operator `F_0 = U_0 ⊗ |1⟩⟨0| + U_0ᴴ ⊗ |0⟩⟨1|` in
`Eq. (de11)` admits a second distinct steady density matrix: the coherent pure state
`(|ψ_0⟩|0⟩ + |ψ_1⟩|1⟩) / √2`, which has purity `1 ≠ 1/2 = purity (vwcSteadyState U)`. -/
theorem vwcSteadyState_not_unique_of_eq_one {n : ℕ}
    (U : Fin 1 → unitaryGroup (Fin n → Bool) ℂ) :
    ∃ ρ' : Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℂ,
      IsDensityMatrix ρ' ∧ (vwcLindbladian U).IsSteadyState ρ' ∧ ρ' ≠ vwcSteadyState U := by
  set U₁ : Fin 1 → unitaryGroup (Fin n → Bool) ℂ := fun _ ↦ 1
  let plus : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun _ : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
  have hplus_norm : ‖plus‖ = 1 := by
    have hsq : ‖plus‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [plus, Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg plus]
  set σ' : Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℂ :=
    pureState (ket (fun _ : Fin n ↦ false)) ⊗ₖ pureState plus
  have hσ'_dm : IsDensityMatrix σ' :=
    isDensityMatrix_kronecker_c (isDensityMatrix_pureState (norm_ket _))
      (isDensityMatrix_pureState hplus_norm)
  have hσ'_ss : (vwcLindbladian U₁).IsSteadyState σ' := by
    simp only [Lindbladian.isSteadyState_iff, Lindbladian.apply_eq, vwcLindbladian,
      Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add, Complex.ofReal_one,
      one_smul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have h1 : ∀ i : Fin n, Lindbladian.dissipator (vwcResetJump n 1 i) σ' = 0 := by
      intro i
      have hFσ : vwcResetJump n 1 i * σ' = 0 := by
        rw [vwcResetJump, ← Matrix.mul_kronecker_mul]
        have hq : qubitResetOp i * pureState (ket (fun _ : Fin n ↦ false)) = 0 := by
          ext x y
          simp only [Matrix.mul_apply, qubitResetOp, Matrix.of_apply, pureState_apply, ket_apply,
            Matrix.zero_apply]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : z = (fun _ ↦ false)
          · subst hz; simp
          · simp [hz]
        rw [hq, Matrix.zero_kronecker]
      have hFHF : (vwcResetJump n 1 i)ᴴ * vwcResetJump n 1 i * σ' = 0 := by
        rw [Matrix.mul_assoc, hFσ, Matrix.mul_zero]
      have hσFHF : σ' * ((vwcResetJump n 1 i)ᴴ * vwcResetJump n 1 i) = 0 := by
        have h := congrArg Matrix.conjTranspose hFHF
        simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hσ'_dm.posSemidef.isHermitian.eq] using h
      simp [Lindbladian.dissipator_eq, hFσ, hFHF, hσFHF]
    have h2 : ∀ t : Fin 1, Lindbladian.dissipator (vwcClockJump U₁ t) σ' = 0 := by
      intro t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      set F := vwcClockJump U₁ 0
      have hFH : Fᴴ = F := vwcClockJump_one_conjTranspose 0
      have hXplus : (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ) +
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) * pureState plus = pureState plus := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Matrix.single_apply, pureState_apply, plus]
      have hFσ : F * σ' = σ' := by
        simp only [F, vwcClockJump, U₁, Submonoid.coe_one, Matrix.conjTranspose_one, σ',
          ← Matrix.kronecker_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        have h01 : (0 : Fin 1).succ = (1 : Fin 2) ∧ (0 : Fin 1).castSucc = (0 : Fin 2) := ⟨rfl, rfl⟩
        rw [h01.1, h01.2, hXplus]
      have hσF : σ' * F = σ' := by
        have h := congrArg Matrix.conjTranspose hFσ
        simpa [Matrix.conjTranspose_mul, hFH, hσ'_dm.posSemidef.isHermitian.eq] using h
      have hF2σ : F * F * σ' = σ' := by rw [Matrix.mul_assoc, hFσ, hFσ]
      have hσF2 : σ' * (F * F) = σ' := by rw [← Matrix.mul_assoc, hσF, hσF]
      rw [Lindbladian.dissipator_eq, hFH, hFσ, hσF, hF2σ, hσF2]
      ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]; ring
    simp [h1, h2]
  set W := vwcFrameUnitary U
  set ρ' := W * σ' * Wᴴ
  have hW1 : Wᴴ * W = 1 := by
    simpa [W, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (vwcFrameUnitary_mem_unitaryGroup U)
  have hW2 : W * Wᴴ = 1 := by
    simpa [W, star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (vwcFrameUnitary_mem_unitaryGroup U)
  have hρ'_dm : IsDensityMatrix ρ' := by
    refine ⟨?_, ?_⟩
    · have h := hσ'_dm.posSemidef.conjTranspose_mul_mul_same Wᴴ
      simpa [ρ', Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using h
    · calc (W * σ' * Wᴴ).trace = (Wᴴ * (W * σ')).trace := Matrix.trace_mul_comm _ _
        _ = (Wᴴ * W * σ').trace := by simp only [Matrix.mul_assoc]
        _ = σ'.trace := by rw [hW1, Matrix.one_mul]
        _ = 1 := hσ'_dm.trace_eq_one
  have hρ'_ss : (vwcLindbladian U).IsSteadyState ρ' := by
    rw [Lindbladian.isSteadyState_iff, vwc_apply_conj U σ',
      (Lindbladian.isSteadyState_iff _ _).mp hσ'_ss, Matrix.mul_zero, Matrix.zero_mul]
  have hpur_ρ' : purity ρ' = 1 := by
    rw [purity_eq_trace_sq_re]
    have hsq : ρ' * ρ' = W * (σ' * σ') * Wᴴ := by
      simp only [ρ', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wᴴ W, hW1, Matrix.one_mul]
    have hσ'sq : σ' * σ' = σ' := by
      simp only [σ', ← Matrix.mul_kronecker_mul, pureState_mul_self_of_norm_one (norm_ket _),
        pureState_mul_self_of_norm_one hplus_norm]
    rw [hsq, hσ'sq]
    have htr : (W * σ' * Wᴴ).trace = 1 := hρ'_dm.trace_eq_one
    rw [htr, Complex.one_re]
  have hne : ρ' ≠ vwcSteadyState U := by
    intro heq
    have h1 := congrArg purity heq
    rw [hpur_ρ', purity_vwcSteadyState] at h1
    norm_num at h1
  exact ⟨ρ', hρ'_dm, hρ'_ss, hne⟩

/-! ### Acceptance probability readout (`Eq. (de13)`) -/

/-- The single-copy readout observable `Z₀ ⊗ I_{n-1} ⊗ |T⟩⟨T|_a` measuring qubit `0` in the `Z`
basis conditioned on the clock register being in the final state `|T⟩`. -/
def vwcReadoutOp (n T : ℕ) (hn : 0 < n) :
    Matrix ((Fin n → Bool) × Fin (T + 1)) ((Fin n → Bool) × Fin (T + 1)) ℂ :=
  Matrix.diagonal fun p ↦
    if p.2 = Fin.last T then (if p.1 ⟨0, hn⟩ then -1 else 1) else 0

/-- The doubled-register observable `O = (Z₀ ⊗ I_{n-1} ⊗ |T⟩⟨T|_a) ⊗ I_{n+a}` of `Eq. (de13)`. -/
def vwcObservable (n T : ℕ) (hn : 0 < n) :
    Matrix (((Fin n → Bool) × Fin (T + 1)) × ((Fin n → Bool) × Fin (T + 1)))
      (((Fin n → Bool) × Fin (T + 1)) × ((Fin n → Bool) × Fin (T + 1))) ℂ :=
  vwcReadoutOp n T hn ⊗ₖ 1

/-- **Acceptance-probability formula (`Sec. III.B Eq. (de13)`)**:
for any `T`-gate circuit `U` on `n > 0` qubits, the probability `p₁` of measuring qubit `0` in
state `|1⟩` on the final state `|ψ_T⟩` satisfies
`p₁ = (1 - (T + 1) ⟨ρ_ss | O | ρ_ss⟩) / 2`. -/
theorem vwc_acceptProb_eq {n T : ℕ} (hn : 0 < n)
    (U : Fin T → unitaryGroup (Fin n → Bool) ℂ) :
    measureProb (circuitState U (Fin.last T)) (accepting n) =
      (1 - ((T : ℝ) + 1) *
        (inner ℂ (dmState (vwcSteadyState U))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (vwcObservable n T hn)
            (dmState (vwcSteadyState U)))).re) / 2 := by
  set ρ := vwcSteadyState U
  set A := vwcReadoutOp n T hn
  set ψ := circuitState U (Fin.last T)
  have hρ_dm := vwcSteadyState_isDensityMatrix U
  have hpur : purity ρ = ((T : ℝ) + 1)⁻¹ := purity_vwcSteadyState U
  have hpur_pos : 0 < purity ρ := purity_pos_of_isDensityMatrix hρ_dm
  have hnρ : ‖vecRow ρ‖ = Real.sqrt (purity ρ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_vecRow_sq_of_isHermitian hρ_dm.posSemidef.isHermitian]
  have hO_act : Matrix.toEuclideanCLM (𝕜 := ℂ) (vwcObservable n T hn) (vecRow ρ) =
      vecRow (A * ρ) := by
    ext p
    rw [toEuclideanCLM_apply_ofLp, vwcObservable]
    have h := congrFun (kronecker_mulVec_vecRow A (1 : Matrix _ _ ℂ) ρ) p
    simpa [Matrix.transpose_one, Matrix.mul_one] using h
  have hexpect : inner ℂ (dmState ρ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (vwcObservable n T hn) (dmState ρ)) =
      (((T : ℝ) + 1 : ℝ) : ℂ) * (ρᴴ * (A * ρ)).trace := by
    rw [dmState_eq_smul_vecRow, map_smul, inner_smul_left,
      inner_smul_right, hO_act, inner_vecRow, hnρ, Complex.conj_ofReal]
    have hinv : (((Real.sqrt (purity ρ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (purity ρ))⁻¹ : ℝ) : ℂ) =
        (((T : ℝ) + 1 : ℝ) : ℂ) := by
      have hr : (Real.sqrt (purity ρ))⁻¹ * (Real.sqrt (purity ρ))⁻¹ = (T : ℝ) + 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpur_pos), hpur, inv_inv]
      simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal hr
    rw [← mul_assoc, hinv]
  have htr : (ρᴴ * (A * ρ)).trace =
      ((T + 1 : ℂ)⁻¹) ^ 2 *
        ∑ x : Fin n → Bool, (if x ⟨0, hn⟩ then (-1 : ℂ) else 1) *
          ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hρ_dm.posSemidef.isHermitian.eq]
    have hAρ : A * ρ = ((T + 1 : ℂ)⁻¹) •
        ((Matrix.diagonal (fun x : Fin n → Bool ↦ if x ⟨0, hn⟩ then (-1 : ℂ) else 1) *
          pureState ψ) ⊗ₖ pureState (ket (Fin.last T))) := by
      ext ⟨x, a⟩ ⟨y, b⟩
      simp only [A, vwcReadoutOp, ρ, vwcSteadyState, Matrix.diagonal_mul, Matrix.smul_apply,
        Matrix.sum_apply, kroneckerMap_apply, pureState_apply, ket_apply, smul_eq_mul]
      by_cases ha : a = Fin.last T
      · subst ha
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (Fin.last T)]
        · by_cases hb : Fin.last T = b
          · subst hb; simp [ψ]
          · simp [Ne.symm hb, ψ]
        · intro t _ ht; simp [ht.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [ha]
    rw [hAρ, Matrix.mul_smul, Matrix.trace_smul]
    simp only [vwcSteadyState, Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul,
      Matrix.trace_sum, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, smul_eq_mul]
    rw [Finset.sum_eq_single (Fin.last T)]
    · have hket : (pureState (ket (Fin.last T)) * pureState (ket (Fin.last T))).trace = 1 := by
        rw [pureState_mul_self_of_norm_one (norm_ket _),
          (isDensityMatrix_pureState (norm_ket _)).trace_eq_one]
      rw [hket, mul_one, ← mul_assoc, sq]
      congr 1
      set D := Matrix.diagonal (fun z : Fin n → Bool ↦ if z ⟨0, hn⟩ then (-1 : ℂ) else 1)
      have hcyc : (pureState ψ * (D * pureState ψ)).trace = (D * pureState ψ).trace := by
        calc (pureState ψ * (D * pureState ψ)).trace
            = ((pureState ψ * D) * pureState ψ).trace := by simp only [Matrix.mul_assoc]
          _ = (pureState ψ * (pureState ψ * D)).trace := Matrix.trace_mul_comm _ _
          _ = ((pureState ψ * pureState ψ) * D).trace := by simp only [Matrix.mul_assoc]
          _ = (pureState ψ * D).trace := by
              rw [pureState_mul_self_of_norm_one (norm_circuitState U _)]
          _ = (D * pureState ψ).trace := Matrix.trace_mul_comm _ _
      rw [hcyc, Matrix.trace]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Matrix.diag_apply, D, Matrix.diagonal_mul, pureState_apply]
      congr 1
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro t _ ht
      have h0 : pureState (ket t) * pureState (ket (Fin.last T)) = 0 := by
        ext r s
        simp only [Matrix.mul_apply, pureState_apply, ket_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = t
        · subst hk; simp [ht]
        · simp [hk]
      rw [h0, Matrix.trace_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexpect_re : ((T : ℝ) + 1) *
      (inner ℂ (dmState ρ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (vwcObservable n T hn) (dmState ρ))).re =
      ∑ x : Fin n → Bool, if x ⟨0, hn⟩ then -(‖ψ.ofLp x‖ ^ 2) else ‖ψ.ofLp x‖ ^ 2 := by
    rw [hexpect, htr]
    have hTne : (((T : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero T
    have hcancel : (((T : ℝ) + 1 : ℝ) : ℂ) * (((T + 1 : ℂ)⁻¹) ^ 2 *
        ∑ x : Fin n → Bool, (if x ⟨0, hn⟩ then (-1 : ℂ) else 1) *
          ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ)) =
        (((T : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
          ∑ x : Fin n → Bool, (if x ⟨0, hn⟩ then (-1 : ℂ) else 1) *
            ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      have hcast : (T + 1 : ℂ) = (((T : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, sq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hTne, one_mul]
    rw [hcancel]
    have hsum_cast :
        ∑ x : Fin n → Bool, (if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ x : Fin n → Bool,
          if x ⟨0, hn⟩ then -(‖ψ.ofLp x‖ ^ 2) else ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> push_cast <;> ring
    rw [hsum_cast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hTpos), one_mul]
  rw [hexpect_re]
  have hnorm1 : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    have h := norm_circuitState U (Fin.last T)
    rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
  have hprob : measureProb ψ (accepting n) =
      ∑ x : Fin n → Bool, if x ⟨0, hn⟩ then ‖ψ.ofLp x‖ ^ 2 else 0 := by
    rw [measureProb, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun x _ ↦ rfl
    ext x
    simp [mem_accepting hn]
  have hcomb : (∑ x : Fin n → Bool, if x ⟨0, hn⟩ then -(‖ψ.ofLp x‖ ^ 2) else ‖ψ.ofLp x‖ ^ 2) +
      2 * (∑ x : Fin n → Bool, if x ⟨0, hn⟩ then ‖ψ.ofLp x‖ ^ 2 else 0) =
      ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  rw [hprob]
  linarith

end Papers.arxiv_2401_13946
