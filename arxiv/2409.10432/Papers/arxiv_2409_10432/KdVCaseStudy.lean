module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Süleyman Yıldız, Pawan Goyal, Peter Benner,
   "Structure-preserving learning for multi-symplectic PDEs", arXiv:2409.10432 (v1),
   https://arxiv.org/abs/2409.10432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10432.Defs
import Papers.arxiv_2409_10432.FullOrderModel
import Papers.arxiv_2409_10432.KahanHelpers

/-!
# Case Study II: Korteweg--de Vries (KdV) Equation

This module formalizes Section 4.2 (`subsec:kdv`) of Yıldız, Goyal, and Benner
(`arXiv:2409.10432v1`), establishing the multi-symplectic formulation of the 1D Korteweg--de Vries
equation, elimination of the auxiliary variables `(φ, v, w)` in the full-order LIGEP scheme,
exact conservation of the repaired discrete polarized energy for both the full-order and
Galerkin-projected reduced-order LIGEP / Kahan schemes, and the KdV Operator Inference objective.

## Main declarations

- `kdvKMat`, `kdvLMat`, `kdvHamiltonian`, `kdvGradS`, `kdvKMat_isSkewSymm`,
  `kdvLMat_isSkewSymm`, `kdv_multisymplectic_equiv`:
  multi-symplectic representation of `u_t + η u u_x + γ² u_{xxx} = 0` (`eqn:KdV-var`).
- `kdv_ligep_eliminate_aux`, `kdv_ligep_eliminate_aux_null_mode_counterexample`:
  elimination of `(φ, v, w)` in the full-order LIGEP KdV scheme (`eqn:KdV-fom-elem` to
  `eqn:KdV_LIGEP`), together with a counterexample showing why an initial-step potential guard
  is needed to rule out alternating `(-1)^n` null modes.
- `kdvPolarizedEnergy`, `kdv_polarized_energy_conserved`, `kdvRomPolarizedEnergy`,
  `kdv_rom_polarized_energy_conserved`, `kdvPreprintPolarizedEnergy`:
  repaired full-order and Galerkin-projected reduced-order polarized discrete energy functionals
  and exact conservation theorems (`eqn:KdV-fom-pol-ener`, `eqn:KdV-LIGEP-ROM`,
  `eqn:KdV-rom-pol-ener`).
- `kdvOpInfObjective`:
  Operator Inference residual objective (`eqn:KdV-OpInf-opt`).

## Source correspondence

- `num.tex` (Section 4.2, lines 169–245).

## Formalization Notes

- In `num.tex`, Eq. (4.12) (line 212) states the time-averaged potential identity
  `δₓ^{1/2} μₜ φⱼⁿ = μₜ uⱼⁿ` rather than `δₓ^{1/2} φⱼⁿ = uⱼⁿ`. Alone, this permits
  alternating `(-1)^n` null modes in `δₓ^{1/2} φ - u` (witnessed by
  `kdv_ligep_eliminate_aux_null_mode_counterexample`). Theorem `kdv_ligep_eliminate_aux`
  therefore assumes the exact fourth equation of Eq. (4.12) together with the
  initial-step discrete potential relation `δₓ^{1/2} φⱼ⁰ = uⱼ⁰` (`φ_x = u` at `t₀`).
- In `num.tex`, Eq. (4.14) (line 222) and Eq. (4.16)
  (line 238) omit the factor `-γ²` on the cross term `2 (D uⁿ)_j (D u^{n+1})_j`. See
  `KdVEnergyCounterexample.lean` for an explicit counterexample to `kdvPreprintPolarizedEnergy`.
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix

noncomputable section

section KortewegDeVriesEquation

/-- Temporal structure matrix `K` for the multi-symplectic Korteweg--de Vries equation. -/
@[expose] def kdvKMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (![![0, 1 / 2, 0, 0], ![-(1 / 2), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
    Fin 4 → Fin 4 → ℝ)

theorem kdvKMat_def :
    kdvKMat = Matrix.of (![![0, 1 / 2, 0, 0], ![-(1 / 2), 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) := rfl

@[simp]
theorem kdvKMat_apply (i j : Fin 4) :
    kdvKMat i j = (![![0, 1 / 2, 0, 0], ![-(1 / 2), 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] :
      Fin 4 → Fin 4 → ℝ) i j := rfl

/-- Spatial structure matrix `L(γ)` for the multi-symplectic Korteweg--de Vries equation. -/
@[expose] def kdvLMat (γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (![![0, 0, 0, 1], ![0, 0, -γ, 0], ![0, γ, 0, 0], ![-1, 0, 0, 0]] :
    Fin 4 → Fin 4 → ℝ)

theorem kdvLMat_def (γ : ℝ) :
    kdvLMat γ = Matrix.of (![![0, 0, 0, 1], ![0, 0, -γ, 0], ![0, γ, 0, 0], ![-1, 0, 0, 0]] :
      Fin 4 → Fin 4 → ℝ) := rfl

@[simp]
theorem kdvLMat_apply (γ : ℝ) (i j : Fin 4) :
    kdvLMat γ i j = (![![0, 0, 0, 1], ![0, 0, -γ, 0], ![0, γ, 0, 0], ![-1, 0, 0, 0]] :
      Fin 4 → Fin 4 → ℝ) i j := rfl

/-- Hamiltonian `S(φ, u, v, w) = v² / 2 - u w + η u³ / 6` for the KdV equation. -/
@[expose] def kdvHamiltonian (η : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (z 2) ^ 2 / 2 - z 1 * z 3 + η * (z 1) ^ 3 / 6

theorem kdvHamiltonian_def (η : ℝ) :
    kdvHamiltonian η = fun z ↦ (z 2) ^ 2 / 2 - z 1 * z 3 + η * (z 1) ^ 3 / 6 := rfl

@[simp]
theorem kdvHamiltonian_apply (η : ℝ) (z : Fin 4 → ℝ) :
    kdvHamiltonian η z = (z 2) ^ 2 / 2 - z 1 * z 3 + η * (z 1) ^ 3 / 6 := rfl

/-- Gradient `∇_z S(φ, u, v, w) = (0, -w + (η / 2) u², v, -u)ᵀ` of the KdV Hamiltonian. -/
@[expose] def kdvGradS (η : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, -z 3 + (η / 2) * (z 1) ^ 2, z 2, -z 1]

theorem kdvGradS_def (η : ℝ) :
    kdvGradS η = fun z ↦ (![0, -z 3 + (η / 2) * (z 1) ^ 2, z 2, -z 1] : Fin 4 → ℝ) := rfl

@[simp]
theorem kdvGradS_apply (η : ℝ) (z : Fin 4 → ℝ) (i : Fin 4) :
    kdvGradS η z i = (![0, -z 3 + (η / 2) * (z 1) ^ 2, z 2, -z 1] : Fin 4 → ℝ) i := rfl

/-- Skew-symmetry of the KdV temporal structure matrix `K`. -/
theorem kdvKMat_isSkewSymm : IsSkewSymm kdvKMat := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry of the KdV spatial structure matrix `L(γ)` for every `γ ∈ ℝ`. -/
theorem kdvLMat_isSkewSymm (γ : ℝ) : IsSkewSymm (kdvLMat γ) := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Componentwise equivalence between `K zₜ + L(γ) zₓ = ∇ S(z)` and the first-order KdV system
(`num.tex`). -/
theorem kdv_multisymplectic_equiv (η γ : ℝ) (z zt zx : ℝ → ℝ → Fin 4 → ℝ) :
    IsMultiSymplecticPDE kdvKMat (kdvLMat γ) (kdvGradS η) z zt zx ↔
      ∀ x t,
        (1 / 2 : ℝ) * zt x t 1 + zx x t 3 = 0 ∧
        -(1 / 2 : ℝ) * zt x t 0 - γ * zx x t 2 = -z x t 3 + (η / 2) * (z x t 1) ^ 2 ∧
        γ * zx x t 1 = z x t 2 ∧
        -(zx x t 0) = -z x t 1 := by
  rw [isMultiSymplecticPDE_iff]
  refine ⟨fun ⟨_, _, h⟩ x t ↦ ?_,
    fun h ↦ ⟨kdvKMat_isSkewSymm, kdvLMat_isSkewSymm γ, fun x t ↦ ?_⟩⟩
  · have h0 := congrFun (h x t) 0
    have h1 := congrFun (h x t) 1
    have h2 := congrFun (h x t) 2
    have h3 := congrFun (h x t) 3
    simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_four, kdvKMat_apply, kdvLMat_apply,
      kdvGradS_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, zero_mul, neg_mul, one_mul,
      zero_add, add_zero] at h0 h1 h2 h3
    exact ⟨h0, by linarith, h2, h3⟩
  · rcases h x t with ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, h2, h3] <;> linarith

/-- Elimination of auxiliary variables `(φ, v, w)` in the full-order LIGEP KdV scheme
(`num.tex`, Eq. (4.12) to Eq. (4.13)), using the exact
time-averaged potential equation `δₓ^{1/2} μₜ φⱼⁿ = μₜ uⱼⁿ` together with the initial-step
potential condition `δₓ^{1/2} φⱼ⁰ = uⱼ⁰` (`φ_x = u` at `t₀`) needed to exclude alternating
`(-1)^n` null modes. -/
theorem kdv_ligep_eliminate_aux (dt dx η γ : ℝ) (φ u v w : ℤ → ℤ → ℝ)
    (h1 : ∀ j n, (1 / 2 : ℝ) * deltaT dt u j n + deltaXHalf dx (muT w) j n = 0)
    (h2 : ∀ j n,
      -(1 / 2 : ℝ) * deltaT dt φ j n - γ * deltaXHalf dx (muT v) j n =
        -muT w j n + (η / 2) * (u j n * u j (n + 1)))
    (h3 : ∀ j n, γ * deltaXHalf dx (muT u) j n = muT v j n)
    (h4 : ∀ j n, deltaXHalf dx (muT φ) j n = muT u j n)
    (hφ0 : ∀ j, deltaXHalf dx φ j 0 = u j 0)
    (j n : ℤ) :
    deltaT dt u j n + (η / 2) * deltaXHalf dx (fun j' n' ↦ u j' n' * u j' (n' + 1)) j n +
      γ ^ 2 * muT (deltaXHalf dx (deltaXHalf dx (deltaXHalf dx u))) j n = 0 := by
  have hstep : ∀ k m,
      deltaXHalf dx φ k (m + 1) - u k (m + 1) = -(deltaXHalf dx φ k m - u k m) := by
    intro k m
    have hm := h4 k m
    rw [← muT_deltaXHalf_comm] at hm
    simp only [muT_apply] at hm
    linarith
  have hφ : ∀ k m, deltaXHalf dx φ k m = u k m := by
    intro k m
    have hdiff : deltaXHalf dx φ k m - u k m = 0 := by
      induction m using Int.induction_on with
      | zero => exact sub_eq_zero.mpr (hφ0 k)
      | succ m ih => rw [hstep k m, ih, neg_zero]
      | pred m ih =>
        have hpred := hstep k (-↑m - 1)
        have hidx : (-↑m - 1 : ℤ) + 1 = -↑m := by ring
        rw [hidx] at hpred
        linarith
    exact sub_eq_zero.mp hdiff
  have hmutw : ∀ k m, muT w k m = (1 / 2 : ℝ) * deltaT dt φ k m + γ * deltaXHalf dx (muT v) k m +
      (η / 2) * (u k m * u k (m + 1)) := fun k m ↦ by linarith [h2 k m]
  have hdx_mutw : deltaXHalf dx (muT w) j n = (1 / 2 : ℝ) * deltaXHalf dx (deltaT dt φ) j n +
      γ * deltaXHalf dx (deltaXHalf dx (muT v)) j n +
      (η / 2) * deltaXHalf dx (fun j' n' ↦ u j' n' * u j' (n' + 1)) j n := by
    simp only [deltaXHalf_apply, hmutw]
    ring
  have hterm1 : deltaXHalf dx (deltaT dt φ) j n = deltaT dt u j n := by
    rw [← deltaT_deltaXHalf_comm dt dx φ j n]
    exact congrFun (congrFun (congrArg (deltaT dt) (funext fun a ↦ funext fun b ↦ hφ a b)) j) n
  have hcomm1 : ∀ (f : ℤ → ℤ → ℝ) (a b : ℤ),
      deltaXHalf dx (muT f) a b = muT (deltaXHalf dx f) a b :=
    fun f a b ↦ (muT_deltaXHalf_comm dx f a b).symm
  have hterm2 : deltaXHalf dx (deltaXHalf dx (muT v)) j n =
      γ * muT (deltaXHalf dx (deltaXHalf dx (deltaXHalf dx u))) j n := by
    have hmutv : ∀ k m, muT v k m = γ * muT (deltaXHalf dx u) k m := fun k m ↦ by
      rw [← h3 k m, muT_deltaXHalf_comm]
    have ha : deltaXHalf dx (deltaXHalf dx (muT v)) j n =
        γ * deltaXHalf dx (deltaXHalf dx (muT (deltaXHalf dx u))) j n := by
      simp only [deltaXHalf_apply, hmutv]
      ring
    have hstep1 : ∀ a b,
        deltaXHalf dx (muT (deltaXHalf dx u)) a b = muT (deltaXHalf dx (deltaXHalf dx u)) a b :=
      fun a b ↦ hcomm1 (deltaXHalf dx u) a b
    have hb : deltaXHalf dx (deltaXHalf dx (muT (deltaXHalf dx u))) j n =
        deltaXHalf dx (muT (deltaXHalf dx (deltaXHalf dx u))) j n :=
      congrFun (congrFun (congrArg (deltaXHalf dx) (funext fun a ↦ funext fun b ↦ hstep1 a b)) j) n
    rw [ha, hb, hcomm1 (deltaXHalf dx (deltaXHalf dx u)) j n]
  have hmain := h1 j n
  rw [hdx_mutw, hterm1, hterm2] at hmain
  linarith

/-- Without the initial-step potential condition `δₓ^{1/2} φⱼ⁰ = uⱼ⁰`, the four time-averaged
relations of Eq. (4.12) admit an alternating `(-1)^n` null mode on which
Eq. (4.13) fails. -/
theorem kdv_ligep_eliminate_aux_null_mode_counterexample :
    ∃ (dt dx η γ : ℝ) (φ u v w : ℤ → ℤ → ℝ),
      dt ≠ 0 ∧ dx ≠ 0 ∧
      (∀ j n, (1 / 2 : ℝ) * deltaT dt u j n + deltaXHalf dx (muT w) j n = 0) ∧
      (∀ j n,
        -(1 / 2 : ℝ) * deltaT dt φ j n - γ * deltaXHalf dx (muT v) j n =
          -muT w j n + (η / 2) * (u j n * u j (n + 1))) ∧
      (∀ j n, γ * deltaXHalf dx (muT u) j n = muT v j n) ∧
      (∀ j n, deltaXHalf dx (muT φ) j n = muT u j n) ∧
      ∃ j n,
        deltaT dt u j n + (η / 2) * deltaXHalf dx (fun j' n' ↦ u j' n' * u j' (n' + 1)) j n +
          γ ^ 2 * muT (deltaXHalf dx (deltaXHalf dx (deltaXHalf dx u))) j n ≠ 0 := by
  let sgn : ℤ → ℝ := fun n ↦ if n % 2 = 0 then 1 else -1
  have hsgn : ∀ n, sgn (n + 1) = -sgn n := fun n ↦ by
    simp only [sgn]
    split_ifs with h1 h2 <;> first | omega | ring
  let u : ℤ → ℤ → ℝ := fun _ n ↦ sgn n
  let φ : ℤ → ℤ → ℝ := fun j n ↦ -sgn n * (j : ℝ)
  let v : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  let w : ℤ → ℤ → ℝ := fun j n ↦ -sgn n * (2 * (n : ℝ)) * (j : ℝ)
  refine ⟨1, 1, 0, 1, φ, u, v, w, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_, 0, 0, ?_⟩
  · intro j n
    simp only [deltaT_apply, deltaXHalf_apply, muT_apply, u, w, hsgn n]
    push_cast
    ring
  · intro j n
    simp only [deltaT_apply, deltaXHalf_apply, muT_apply, φ, u, v, w, hsgn n]
    push_cast
    ring
  · intro j n
    simp only [deltaXHalf_apply, muT_apply, u, v, hsgn n]
    ring
  · intro j n
    simp only [deltaXHalf_apply, muT_apply, φ, u, hsgn n]
    ring
  · simp only [deltaT_apply, deltaXHalf_apply, muT_apply, u, sgn]
    norm_num

/-- Repaired exact discrete polarized energy functional for the full-order LIGEP / Kahan KdV
scheme (`num.tex`). -/
@[expose] def kdvPolarizedEnergy {m : ℕ} (dx η γ : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) : ℝ :=
  (dx / 6) *
    (-γ ^ 2 * ∑ j, (D *ᵥ u n) j ^ 2 - 2 * γ ^ 2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
      η * ∑ j, (u n j) ^ 2 * u (n + 1) j)

theorem kdvPolarizedEnergy_def {m : ℕ} (dx η γ : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) :
    kdvPolarizedEnergy dx η γ D u = fun n ↦
      (dx / 6) *
        (-γ ^ 2 * ∑ j, (D *ᵥ u n) j ^ 2 - 2 * γ ^ 2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
          η * ∑ j, (u n j) ^ 2 * u (n + 1) j) := rfl

@[simp]
theorem kdvPolarizedEnergy_apply {m : ℕ} (dx η γ : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) :
    kdvPolarizedEnergy dx η γ D u n =
      (dx / 6) *
        (-γ ^ 2 * ∑ j, (D *ᵥ u n) j ^ 2 - 2 * γ ^ 2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
          η * ∑ j, (u n j) ^ 2 * u (n + 1) j) := rfl

/-- Exact conservation of `kdvPolarizedEnergy` along any solution of the full-order LIGEP / Kahan
KdV scheme for any skew-symmetric `D`. -/
theorem kdv_polarized_energy_conserved {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) {dt dx η γ : ℝ} (hdt : dt ≠ 0) {u : ℕ → Fin m → ℝ}
    (hu : ∀ k,
      seqDeltaT dt u k + (η / 2) • (D *ᵥ fun j ↦ u k j * u (k + 1) j) +
        γ ^ 2 • ((D * D * D) *ᵥ seqMuT u k) = 0)
    (n : ℕ) :
    kdvPolarizedEnergy dx η γ D u (n + 1) = kdvPolarizedEnergy dx η γ D u n := by
  let M : Matrix (Fin m) (Fin m) ℝ := γ ^ 2 • -(D * D)
  have hM : M.IsSymm := (isSymm_neg_mul_self_of_isSkewSymm hD).smul (γ ^ 2)
  have hu' : ∀ k,
      seqDeltaT dt u k + (η / 2) • (D *ᵥ fun j ↦ u k j * u (k + 1) j) -
        (D *ᵥ (M *ᵥ seqMuT u k)) = 0 := fun k ↦ by
    ext j
    have hj := congrFun (hu k) j
    have hD3 : (D *ᵥ (M *ᵥ seqMuT u k)) j = -γ ^ 2 * ((D * D * D) *ᵥ seqMuT u k) j := by
      have hmul3 : D *ᵥ ((D * D) *ᵥ seqMuT u k) = (D * D * D) *ᵥ seqMuT u k := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [show M = γ ^ 2 • -(D * D) from rfl, Matrix.smul_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hmul3]
      ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    rw [hD3]
    linarith
  have hcons := kahan_polarized_bracket_conserved hD hM hdt (hu' n) (hu' (n + 1))
  have hform : ∀ a b : Fin m → ℝ,
      symplecticForm M a b = γ ^ 2 * ∑ j, (D *ᵥ a) j * (D *ᵥ b) j := fun a b ↦ by
    have h1 : symplecticForm M a b = γ ^ 2 * symplecticForm (-(D * D)) a b := by
      simp only [M, symplecticForm_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : symplecticForm (-(D * D)) a b = ∑ j, (D *ᵥ a) j * (D *ᵥ b) j := by
      have ha := dot_mulVec_skewSymm_add hD a (D *ᵥ b)
      have hb : D *ᵥ (D *ᵥ b) = (D * D) *ᵥ b := Matrix.mulVec_mulVec b D D
      have hcomm : ∑ j, (D *ᵥ b) j * (D *ᵥ a) j = ∑ j, (D *ᵥ a) j * (D *ᵥ b) j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      simp only [symplecticForm_apply, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib]
      have hsum_eq : ∑ x, a x * ((D * D) *ᵥ b) x = ∑ j, a j * (D *ᵥ (D *ᵥ b)) j := by
        rw [← hb]
      rw [hsum_eq]
      linarith
    rw [h1, h2]
  simp only [kahanPolarizedBracket_apply, hform, sq] at hcons
  simp only [kdvPolarizedEnergy_apply, sq]
  change (dx / 6) *
      (-(γ * γ) * ∑ j, (D *ᵥ u (n + 1)) j * (D *ᵥ u (n + 1)) j -
        2 * (γ * γ) * ∑ j, (D *ᵥ u (n + 1)) j * (D *ᵥ u (n + 2)) j +
        η * ∑ j, u (n + 1) j * u (n + 1) j * u (n + 2) j) =
    (dx / 6) *
      (-(γ * γ) * ∑ j, (D *ᵥ u n) j * (D *ᵥ u n) j -
        2 * (γ * γ) * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
        η * ∑ j, u n j * u n j * u (n + 1) j)
  congr 1
  linarith

/-- Repaired exact discrete polarized energy functional for the Galerkin-projected reduced-order
KdV scheme (`num.tex`). -/
@[expose] def kdvRomPolarizedEnergy {N r : ℕ} (dx η γ : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (uTilde : ℕ → Fin r → ℝ) (n : ℕ) : ℝ :=
  (dx / 6) *
    (-γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j ^ 2 -
      2 * γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j +
      η * ∑ j, (V *ᵥ uTilde n) j ^ 2 * (V *ᵥ uTilde (n + 1)) j)

theorem kdvRomPolarizedEnergy_def {N r : ℕ} (dx η γ : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (uTilde : ℕ → Fin r → ℝ) :
    kdvRomPolarizedEnergy dx η γ V Dtilde uTilde = fun n ↦
      (dx / 6) *
        (-γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j ^ 2 -
          2 * γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j +
          η * ∑ j, (V *ᵥ uTilde n) j ^ 2 * (V *ᵥ uTilde (n + 1)) j) := rfl

@[simp]
theorem kdvRomPolarizedEnergy_apply {N r : ℕ} (dx η γ : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (uTilde : ℕ → Fin r → ℝ) (n : ℕ) :
    kdvRomPolarizedEnergy dx η γ V Dtilde uTilde n =
      (dx / 6) *
        (-γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j ^ 2 -
          2 * γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j +
          η * ∑ j, (V *ᵥ uTilde n) j ^ 2 * (V *ᵥ uTilde (n + 1)) j) := rfl

/-- Exact conservation of `kdvRomPolarizedEnergy` along any solution of the Galerkin-projected
reduced-order KdV scheme when `Vᵀ V = I` and `D̃ₓ` is
skew-symmetric. -/
theorem kdv_rom_polarized_energy_conserved {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    {dt dx η γ : ℝ} (hdt : dt ≠ 0) {uTilde : ℕ → Fin r → ℝ}
    (hu : ∀ k,
      seqDeltaT dt uTilde k +
        (η / 2) • (Dtilde *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ uTilde k) j * (V *ᵥ uTilde (k + 1)) j)) +
        γ ^ 2 • ((Dtilde * Dtilde * Dtilde) *ᵥ seqMuT uTilde k) = 0)
    (n : ℕ) :
    kdvRomPolarizedEnergy dx η γ V Dtilde uTilde (n + 1) =
      kdvRomPolarizedEnergy dx η γ V Dtilde uTilde n := by
  let M : Matrix (Fin r) (Fin r) ℝ := γ ^ 2 • -(Dtilde * Dtilde)
  have hM : M.IsSymm := (isSymm_neg_mul_self_of_isSkewSymm hD).smul (γ ^ 2)
  have hu' : ∀ k,
      seqDeltaT dt uTilde k +
        (η / 2) • (Dtilde *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ uTilde k) j * (V *ᵥ uTilde (k + 1)) j)) -
        (Dtilde *ᵥ (M *ᵥ seqMuT uTilde k)) = 0 := fun k ↦ by
    ext j
    have hj := congrFun (hu k) j
    have hD3 : (Dtilde *ᵥ (M *ᵥ seqMuT uTilde k)) j =
        -γ ^ 2 * ((Dtilde * Dtilde * Dtilde) *ᵥ seqMuT uTilde k) j := by
      have hmul3 : Dtilde *ᵥ ((Dtilde * Dtilde) *ᵥ seqMuT uTilde k) =
          (Dtilde * Dtilde * Dtilde) *ᵥ seqMuT uTilde k := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [show M = γ ^ 2 • -(Dtilde * Dtilde) from rfl, Matrix.smul_mulVec, Matrix.neg_mulVec,
        Matrix.mulVec_smul, Matrix.mulVec_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hmul3]
      ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    rw [hD3]
    linarith
  have hcons := kahan_projected_polarized_bracket_conserved hD hM V hdt (hu' n) (hu' (n + 1))
  have horth : ∀ x y : Fin r → ℝ, ∑ j, (V *ᵥ x) j * (V *ᵥ y) j = ∑ i, x i * y i := fun x y ↦ by
    have hadj : ∑ j, (V *ᵥ x) j * (V *ᵥ y) j = ∑ i, (Vᵀ *ᵥ (V *ᵥ x)) i * y i := by
      simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ ?_
      ring
    rw [hadj, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hform : ∀ a b : Fin r → ℝ,
      symplecticForm M a b = γ ^ 2 * ∑ j, (V *ᵥ (Dtilde *ᵥ a)) j * (V *ᵥ (Dtilde *ᵥ b)) j :=
    fun a b ↦ by
      rw [horth]
      have h1 : symplecticForm M a b = γ ^ 2 * symplecticForm (-(Dtilde * Dtilde)) a b := by
        simp only [M, symplecticForm_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : symplecticForm (-(Dtilde * Dtilde)) a b =
          ∑ i, (Dtilde *ᵥ a) i * (Dtilde *ᵥ b) i := by
        have ha := dot_mulVec_skewSymm_add hD a (Dtilde *ᵥ b)
        have hb : Dtilde *ᵥ (Dtilde *ᵥ b) = (Dtilde * Dtilde) *ᵥ b :=
          Matrix.mulVec_mulVec b Dtilde Dtilde
        have hcomm : ∑ j, (Dtilde *ᵥ b) j * (Dtilde *ᵥ a) j =
            ∑ j, (Dtilde *ᵥ a) j * (Dtilde *ᵥ b) j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        simp only [symplecticForm_apply, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]
        have hsum_eq : ∑ x, a x * ((Dtilde * Dtilde) *ᵥ b) x =
            ∑ j, a j * (Dtilde *ᵥ (Dtilde *ᵥ b)) j := by
          rw [← hb]
        rw [hsum_eq]
        linarith
      rw [h1, h2]
  simp only [kahanProjectedPolarizedBracket_apply, hform, sq] at hcons
  simp only [kdvRomPolarizedEnergy_apply, sq]
  change (dx / 6) *
      (-(γ * γ) * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j -
        2 * (γ * γ) *
          ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 2))) j +
        η * ∑ j, (V *ᵥ uTilde (n + 1)) j * (V *ᵥ uTilde (n + 1)) j * (V *ᵥ uTilde (n + 2)) j) =
    (dx / 6) *
      (-(γ * γ) * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j * (V *ᵥ (Dtilde *ᵥ uTilde n)) j -
        2 * (γ * γ) * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde n)) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j +
        η * ∑ j, (V *ᵥ uTilde n) j * (V *ᵥ uTilde n) j * (V *ᵥ uTilde (n + 1)) j)
  congr 1
  linarith

/-- Un-repaired preprint formula for the KdV discrete polarized energy (missing `-γ²` on the
cross-term `2 (D uⁿ)_j (D u^{n+1})_j`, `num.tex`). -/
@[expose] def kdvPreprintPolarizedEnergy {m : ℕ} (dx η γ : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) : ℝ :=
  (dx / 6) *
    (-γ ^ 2 * ∑ j, (D *ᵥ u n) j ^ 2 + 2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
      η * ∑ j, (u n j) ^ 2 * u (n + 1) j)

theorem kdvPreprintPolarizedEnergy_def {m : ℕ} (dx η γ : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) :
    kdvPreprintPolarizedEnergy dx η γ D u = fun n ↦
      (dx / 6) *
        (-γ ^ 2 * ∑ j, (D *ᵥ u n) j ^ 2 + 2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
          η * ∑ j, (u n j) ^ 2 * u (n + 1) j) := rfl

@[simp]
theorem kdvPreprintPolarizedEnergy_apply {m : ℕ} (dx η γ : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) :
    kdvPreprintPolarizedEnergy dx η γ D u n =
      (dx / 6) *
        (-γ ^ 2 * ∑ j, (D *ᵥ u n) j ^ 2 + 2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
          η * ∑ j, (u n j) ^ 2 * u (n + 1) j) := rfl

/-- Squared Frobenius residual objective for the KdV Operator Inference problem
(`num.tex`). -/
@[expose] def kdvOpInfObjective {N r Nt : ℕ} (dt η γ : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (uFull : ℕ → Fin N → ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ n : Fin Nt, ∑ i : Fin r,
    (seqDeltaT dt uTilde n.val i +
      (η / 2) * (Dtilde *ᵥ (Vᵀ *ᵥ fun j ↦ uFull n.val j * uFull n.val j)) i +
      γ ^ 2 * ((Dtilde * Dtilde * Dtilde) *ᵥ seqMuT uTilde n.val) i) ^ 2

theorem kdvOpInfObjective_def {N r Nt : ℕ} (dt η γ : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (uFull : ℕ → Fin N → ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    kdvOpInfObjective (Nt := Nt) dt η γ V uFull uTilde Dtilde =
      ∑ n : Fin Nt, ∑ i : Fin r,
        (seqDeltaT dt uTilde n.val i +
          (η / 2) * (Dtilde *ᵥ (Vᵀ *ᵥ fun j ↦ uFull n.val j * uFull n.val j)) i +
          γ ^ 2 * ((Dtilde * Dtilde * Dtilde) *ᵥ seqMuT uTilde n.val) i) ^ 2 :=
  rfl

@[simp]
theorem kdvOpInfObjective_apply {N r Nt : ℕ} (dt η γ : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (uFull : ℕ → Fin N → ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    kdvOpInfObjective (Nt := Nt) dt η γ V uFull uTilde Dtilde =
      ∑ n : Fin Nt, ∑ i : Fin r,
        (seqDeltaT dt uTilde n.val i +
          (η / 2) * (Dtilde *ᵥ (Vᵀ *ᵥ fun j ↦ uFull n.val j * uFull n.val j)) i +
          γ ^ 2 * ((Dtilde * Dtilde * Dtilde) *ᵥ seqMuT uTilde n.val) i) ^ 2 :=
  rfl

end KortewegDeVriesEquation

end

end Papers.arxiv_2409_10432

end
