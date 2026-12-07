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
# Case Study I: Linear Wave Equation

This module formalizes Section 4.1 (`subsec:wave`) of Yıldız, Goyal, and Benner
(`arXiv:2409.10432v1`), establishing the multi-symplectic formulation of the 1D linear wave
equation (`c = 1`), auxiliary-variable elimination in both the full-order and reduced-order LIGEP
schemes, exact conservation of the polarized discrete energy (`eqn:wave-fom-pol-ener` and
`eqn:wave-rom-pol-ener`), and the wave Operator Inference objective (`eqn:wave-OpInf-opt`).

## Main declarations

- `waveKMat`, `waveLMat`, `waveHamiltonian`, `waveGradS`, `waveKMat_isSkewSymm`,
  `waveLMat_isSkewSymm`, `wave_multisymplectic_equiv`, `wave_second_order_of_multisymplectic`:
  multi-symplectic representation of `u_{tt} = u_{xx}`.
- `wave_ligep_eliminate_aux`, `wave_rom_eliminate_aux`:
  elimination of auxiliary velocity and strain variables `(v, w)` in the full-order and
  reduced-order LIGEP schemes (`eqn:wave-LIGEP-couple`, `eqn:wave_LIGEP`,
  `eqn:wave_LIGEP_ROM_el`, `eqn:wave_LIGEP_ROM`).
- `waveAuxVel`, `wavePolarizedEnergy`, `wave_polarized_energy_conserved`,
  `wave_rom_lifted_polarized_energy_conserved`:
  exact conservation of the full-order and lifted reduced-order polarized discrete energies.
- `waveOpInfObjective`, `waveOpInfObjective_eq_zero_of_rom`:
  Operator Inference objective (`eqn:wave-OpInf-opt`) and zero-residual characterization.

## Source correspondence

- `num.tex` (Section 4.1, lines 14–97).

## Formalization Notes

- In `num.tex` (line 91), the auxiliary lifted velocity for Eq. (4.8) is
  printed as `δ_t ûⁿ - (Δt / 2) μ_t ((V D̃ₓ)² ũⁿ)`, where `(V D̃ₓ)²` is non-square for `N ≠ r`;
  `wave_rom_lifted_polarized_energy_conserved` uses the well-typed lifted velocity
  `V (δ_t ũⁿ - (Δt / 2) μ_t (D̃ₓ² ũⁿ))`.
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix

noncomputable section

section LinearWaveEquation

/-- Temporal structure matrix `K` for the multi-symplectic linear wave equation. -/
@[expose] def waveKMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ)

theorem waveKMat_def :
    waveKMat = Matrix.of (![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) := rfl

@[simp]
theorem waveKMat_apply (i j : Fin 3) :
    waveKMat i j = (![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] : Fin 3 → Fin 3 → ℝ) i j := rfl

/-- Spatial structure matrix `L` for the multi-symplectic linear wave equation. -/
@[expose] def waveLMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]] : Fin 3 → Fin 3 → ℝ)

theorem waveLMat_def :
    waveLMat = Matrix.of (![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]] : Fin 3 → Fin 3 → ℝ) := rfl

@[simp]
theorem waveLMat_apply (i j : Fin 3) :
    waveLMat i j = (![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]] : Fin 3 → Fin 3 → ℝ) i j := rfl

/-- Hamiltonian `S(u, v, w) = (1 / 2)(v² - w²)` for the multi-symplectic wave equation. -/
@[expose] def waveHamiltonian (z : Fin 3 → ℝ) : ℝ := (1 / 2 : ℝ) * ((z 1) ^ 2 - (z 2) ^ 2)

theorem waveHamiltonian_def :
    waveHamiltonian = fun z ↦ (1 / 2 : ℝ) * ((z 1) ^ 2 - (z 2) ^ 2) := rfl

@[simp]
theorem waveHamiltonian_apply (z : Fin 3 → ℝ) :
    waveHamiltonian z = (1 / 2 : ℝ) * ((z 1) ^ 2 - (z 2) ^ 2) := rfl

/-- Gradient `∇_z S(u, v, w) = (0, v, -w)ᵀ` of the wave Hamiltonian. -/
@[expose] def waveGradS (z : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, z 1, -z 2]

theorem waveGradS_def : waveGradS = fun z ↦ (![0, z 1, -z 2] : Fin 3 → ℝ) := rfl

@[simp]
theorem waveGradS_apply (z : Fin 3 → ℝ) (i : Fin 3) :
    waveGradS z i = (![0, z 1, -z 2] : Fin 3 → ℝ) i := rfl

/-- Skew-symmetry of the wave temporal matrix `K`. -/
theorem waveKMat_isSkewSymm : IsSkewSymm waveKMat := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry of the wave spatial matrix `L`. -/
theorem waveLMat_isSkewSymm : IsSkewSymm waveLMat := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Componentwise characterization of the multi-symplectic wave PDE `K zₜ + L zₓ = ∇ S(z)`. -/
theorem wave_multisymplectic_equiv (z zt zx : ℝ → ℝ → Fin 3 → ℝ) :
    IsMultiSymplecticPDE waveKMat waveLMat waveGradS z zt zx ↔
      ∀ x t, -(zt x t 1) + zx x t 2 = 0 ∧ zt x t 0 = z x t 1 ∧ -(zx x t 0) = -z x t 2 := by
  rw [isMultiSymplecticPDE_iff]
  refine ⟨fun ⟨_, _, h⟩ x t ↦ ?_,
    fun h ↦ ⟨waveKMat_isSkewSymm, waveLMat_isSkewSymm, fun x t ↦ ?_⟩⟩
  · have h0 := congrFun (h x t) 0
    have h1 := congrFun (h x t) 1
    have h2 := congrFun (h x t) 2
    simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, waveKMat_apply,
      waveLMat_apply, waveGradS_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul, neg_mul, one_mul,
      zero_add, add_zero] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rcases h x t with ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]

/-- Any multi-symplectic wave solution satisfies the second-order wave equation `uₜₜ = uₓₓ`. -/
theorem wave_second_order_of_multisymplectic {z zt zx : ℝ → ℝ → Fin 3 → ℝ}
    (hpde : IsMultiSymplecticPDE waveKMat waveLMat waveGradS z zt zx)
    {x t utt uxx : ℝ} (hvt : zt x t 1 = utt) (hwx : zx x t 2 = uxx) :
    utt = uxx := by
  rcases ((wave_multisymplectic_equiv z zt zx).mp hpde) x t with ⟨h0, _, _⟩
  linarith

/-- Elimination of auxiliary variables `(v, w)` in the full-order LIGEP wave scheme
(`num.tex`, Eq. (4.3) to Eq. (4.4)). -/
theorem wave_ligep_eliminate_aux (dt dx : ℝ) (u v w : ℤ → ℤ → ℝ)
    (h1 : ∀ j n, -deltaT dt v j n + deltaXHalf dx (muT w) j n = 0)
    (h2 : ∀ j n, deltaT dt u j n = muT v j n)
    (h3 : ∀ j n, -deltaXHalf dx (muT u) j n = -muT w j n)
    (j n : ℤ) :
    deltaT dt (deltaT dt u) j n - muT (muT (deltaXHalf dx (deltaXHalf dx u))) j n = 0 := by
  have hd2u : deltaT dt (deltaT dt u) j n = deltaT dt (muT v) j n :=
    congrFun (congrFun (congrArg (deltaT dt) (funext fun a ↦ funext fun b ↦ h2 a b)) j) n
  have hdt_mut : deltaT dt (muT v) j n = muT (deltaT dt v) j n := by
    simp only [deltaT_apply, muT_apply]
    ring
  have hdtv : ∀ k m, deltaT dt v k m = deltaXHalf dx (muT w) k m := fun k m ↦ by linarith [h1 k m]
  have hmutw : ∀ k m, muT w k m = deltaXHalf dx (muT u) k m := fun k m ↦ by linarith [h3 k m]
  have hmut_dtv : muT (deltaT dt v) j n = muT (deltaXHalf dx (muT w)) j n :=
    congrFun (congrFun (congrArg muT (funext fun a ↦ funext fun b ↦ hdtv a b)) j) n
  have hcomm1 : ∀ (f : ℤ → ℤ → ℝ) (a b : ℤ),
      deltaXHalf dx (muT f) a b = muT (deltaXHalf dx f) a b :=
    fun f a b ↦ (muT_deltaXHalf_comm dx f a b).symm
  have hmut2w : ∀ k m, muT (muT w) k m = deltaXHalf dx (muT (muT u)) k m := fun k m ↦ by
    have ha : muT (muT w) k m = muT (deltaXHalf dx (muT u)) k m :=
      congrFun (congrFun (congrArg muT (funext fun a ↦ funext fun b ↦ hmutw a b)) k) m
    rw [ha, muT_deltaXHalf_comm]
  have hdx_mut2 :
      deltaXHalf dx (muT (muT w)) j n = deltaXHalf dx (deltaXHalf dx (muT (muT u))) j n :=
    congrFun (congrFun (congrArg (deltaXHalf dx) (funext fun a ↦ funext fun b ↦ hmut2w a b)) j) n
  have hstep1 : ∀ a b, deltaXHalf dx (muT (muT u)) a b = muT (muT (deltaXHalf dx u)) a b :=
    fun a b ↦ by
      rw [hcomm1 (muT u) a b]
      exact congrFun (congrFun (congrArg muT (funext fun r ↦ funext fun s ↦ hcomm1 u r s)) a) b
  have hcomm2 : deltaXHalf dx (deltaXHalf dx (muT (muT u))) j n =
      muT (muT (deltaXHalf dx (deltaXHalf dx u))) j n := by
    have ha : deltaXHalf dx (deltaXHalf dx (muT (muT u))) j n =
        deltaXHalf dx (muT (muT (deltaXHalf dx u))) j n :=
      congrFun (congrFun (congrArg (deltaXHalf dx) (funext fun a ↦ funext fun b ↦ hstep1 a b)) j) n
    rw [ha, hcomm1 (muT (deltaXHalf dx u)) j n]
    exact congrFun (congrFun (congrArg muT (funext fun a ↦ funext fun b ↦
      hcomm1 (deltaXHalf dx u) a b)) j) n
  linarith [hd2u, hdt_mut, hmut_dtv, muT_deltaXHalf_comm dx (muT w) j n, hdx_mut2, hcomm2]

/-- Elimination of auxiliary variables `(ṽ, w̃)` in the reduced-order LIGEP wave model
(`num.tex`, Eq. (4.6) to Eq. (4.7)). -/
theorem wave_rom_eliminate_aux {r : ℕ} (dt : ℝ) (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (u v w : ℕ → Fin r → ℝ)
    (h1 : ∀ n, -seqDeltaT dt v n + seqMuT (fun k ↦ Dtilde *ᵥ w k) n = 0)
    (h2 : ∀ n, seqDeltaT dt u n = seqMuT v n)
    (h3 : ∀ n, -(Dtilde *ᵥ seqMuT u n) = -seqMuT w n)
    (n : ℕ) :
    seqDeltaT2 dt u n - (Dtilde * Dtilde) *ᵥ seqMuT2 u n = 0 := by
  have hd2u : seqDeltaT2 dt u n = seqDeltaT dt (seqMuT v) n := by
    rw [seqDeltaT2_def]
    exact congrFun (congrArg (seqDeltaT dt) (funext h2)) n
  have hcomm : seqDeltaT dt (seqMuT v) n = seqMuT (seqDeltaT dt v) n := by
    ext i
    exact seqDeltaT_seqMuT_comm dt v n i
  have hdtv : ∀ k, seqDeltaT dt v k = Dtilde *ᵥ seqMuT w k := fun k ↦ by
    have hk : seqDeltaT dt v k = seqMuT (fun m ↦ Dtilde *ᵥ w m) k := by
      ext i
      have hi := congrFun (h1 k) i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
      linarith
    rw [hk, seqMuT_mulVec]
  have hmutw : ∀ k, seqMuT w k = Dtilde *ᵥ seqMuT u k := fun k ↦ by
    ext i
    have hi := congrFun (h3 k) i
    simp only [Pi.neg_apply] at hi
    linarith
  have hstep : seqMuT (seqDeltaT dt v) n = (Dtilde * Dtilde) *ᵥ seqMuT2 u n := by
    have hmut_dtv : seqMuT (seqDeltaT dt v) n = seqMuT (fun k ↦ Dtilde *ᵥ seqMuT w k) n :=
      congrFun (congrArg seqMuT (funext hdtv)) n
    rw [hmut_dtv, seqMuT_mulVec]
    have hmut2w : seqMuT (seqMuT w) n = Dtilde *ᵥ seqMuT2 u n := by
      have ha : seqMuT (seqMuT w) n = seqMuT (fun k ↦ Dtilde *ᵥ seqMuT u k) n :=
        congrFun (congrArg seqMuT (funext hmutw)) n
      rw [ha, seqMuT_mulVec, seqMuT2_def]
    rw [hmut2w, Matrix.mulVec_mulVec]
  rw [hd2u, hcomm, hstep, sub_self]

/-- Reconstructed discrete velocity `vⁿ = δₜ uⁿ - (Δt / 2) D² μₜ uⁿ` for the wave scheme. -/
@[expose] def waveAuxVel {m : ℕ} (dt : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) : Fin m → ℝ :=
  seqDeltaT dt u n - (dt / 2) • ((D * D) *ᵥ seqMuT u n)

theorem waveAuxVel_def {m : ℕ} (dt : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) :
    waveAuxVel dt D u = fun n ↦ seqDeltaT dt u n - (dt / 2) • ((D * D) *ᵥ seqMuT u n) := rfl

@[simp]
theorem waveAuxVel_apply {m : ℕ} (dt : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) (i : Fin m) :
    waveAuxVel dt D u n i = seqDeltaT dt u n i - (dt / 2) * ((D * D) *ᵥ seqMuT u n) i := rfl

/-- Discrete polarized energy functional for the wave equation. -/
@[expose] def wavePolarizedEnergy {m : ℕ} (dt dx : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) : ℝ :=
  (dx / 6) *
    (2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j + ∑ j, (D *ᵥ u n) j ^ 2 +
      2 * ∑ j, waveAuxVel dt D u n j * waveAuxVel dt D u (n + 1) j +
      ∑ j, (waveAuxVel dt D u n j) ^ 2)

theorem wavePolarizedEnergy_def {m : ℕ} (dt dx : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) :
    wavePolarizedEnergy dt dx D u = fun n ↦
      (dx / 6) *
        (2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j + ∑ j, (D *ᵥ u n) j ^ 2 +
          2 * ∑ j, waveAuxVel dt D u n j * waveAuxVel dt D u (n + 1) j +
          ∑ j, (waveAuxVel dt D u n j) ^ 2) := rfl

@[simp]
theorem wavePolarizedEnergy_apply {m : ℕ} (dt dx : ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) :
    wavePolarizedEnergy dt dx D u n =
      (dx / 6) *
        (2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j + ∑ j, (D *ᵥ u n) j ^ 2 +
          2 * ∑ j, waveAuxVel dt D u n j * waveAuxVel dt D u (n + 1) j +
          ∑ j, (waveAuxVel dt D u n j) ^ 2) := rfl

/-- Exact conservation of both quadratic energy `‖D uⁿ‖₂² + ‖vⁿ‖₂²` and polarized discrete energy
`wavePolarizedEnergy` for any skew-symmetric spatial operator `D` (covering both FOM and ROM). -/
theorem wave_polarized_energy_conserved {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) {dt dx : ℝ} (hdt : dt ≠ 0) {u : ℕ → Fin m → ℝ}
    (hu : ∀ k, seqDeltaT2 dt u k - (D * D) *ᵥ seqMuT2 u k = 0) (n : ℕ) :
    (∑ j, ((D *ᵥ u (n + 1)) j ^ 2 + waveAuxVel dt D u (n + 1) j ^ 2) =
      ∑ j, ((D *ᵥ u n) j ^ 2 + waveAuxVel dt D u n j ^ 2)) ∧
    wavePolarizedEnergy dt dx D u (n + 1) = wavePolarizedEnergy dt dx D u n := by
  have hpde : ∀ k j, seqDeltaT2 dt u k j = ((D * D) *ᵥ seqMuT2 u k) j := fun k j ↦ by
    have hk := congrFun (hu k) j
    simp only [Pi.sub_apply, Pi.zero_apply] at hk
    linarith
  have hmut2_D2 :
      ∀ k, (D * D) *ᵥ seqMuT2 u k = seqMuT (fun r ↦ (D * D) *ᵥ seqMuT u r) k := fun k ↦ by
    rw [seqMuT2_def, seqMuT_mulVec]
  have hmut_v : ∀ k, seqMuT (waveAuxVel dt D u) k = seqDeltaT dt u k := fun k ↦ by
    ext j
    have hp := hpde k j
    rw [hmut2_D2] at hp
    simp only [seqMuT_apply, waveAuxVel_apply, seqDeltaT2_apply, seqDeltaT_apply] at hp ⊢
    have hmul := congrArg (dt * ·) hp
    field_simp [hdt] at hmul ⊢
    linarith
  have hdt_v : ∀ k, seqDeltaT dt (waveAuxVel dt D u) k = (D * D) *ᵥ seqMuT u k := fun k ↦ by
    ext j
    have hp := hpde k j
    rw [hmut2_D2] at hp
    simp only [seqDeltaT_apply, seqMuT_apply, waveAuxVel_apply, seqDeltaT2_apply] at hp ⊢
    field_simp [hdt] at hp ⊢
    linarith
  let w : ℕ → Fin m → ℝ := fun k ↦ D *ᵥ u k
  let v : ℕ → Fin m → ℝ := waveAuxVel dt D u
  have hw_step : ∀ k, w (k + 1) - w k = dt • (D *ᵥ ((1 / 2 : ℝ) • (v (k + 1) + v k))) := fun k ↦ by
    ext j
    have hDdt := (congrFun (seqDeltaT_mulVec D dt u k) j).symm
    have hhalf : ((1 / 2 : ℝ) • (v (k + 1) + v k)) = seqMuT v k := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, seqMuT_apply]
      ring
    rw [hhalf, hmut_v k]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hDdt]
    simp only [seqDeltaT_apply, w]
    field_simp [hdt]
  have hv_step : ∀ k, v (k + 1) - v k = dt • (D *ᵥ ((1 / 2 : ℝ) • (w (k + 1) + w k))) := fun k ↦ by
    ext j
    have hdv := congrFun (hdt_v k) j
    have hhalf : ((1 / 2 : ℝ) • (w (k + 1) + w k)) = seqMuT w k := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, seqMuT_apply]
      ring
    rw [hhalf]
    have hD_mu : D *ᵥ seqMuT w k = (D * D) *ᵥ seqMuT u k := by
      have hw_mu : seqMuT w k = D *ᵥ seqMuT u k := seqMuT_mulVec D u k
      rw [hw_mu, Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hD_mu]
    simp only [seqDeltaT_apply] at hdv
    field_simp [hdt] at hdv ⊢
    exact hdv
  have hdiff_step : ∀ (a b : ℕ → Fin m → ℝ),
      (∀ k, a (k + 1) - a k = dt • (D *ᵥ ((1 / 2 : ℝ) • (b (k + 1) + b k)))) →
      (a (n + 2) - a (n + 1)) - (a (n + 1) - a n) =
        dt • (D *ᵥ ((1 / 2 : ℝ) • ((b (n + 2) - b (n + 1)) + (b (n + 1) - b n)))) := by
    intro a b hab
    ext j
    have ha := congrFun (hab (n + 1)) j
    have hb := congrFun (hab n) j
    have hlin : (D *ᵥ ((1 / 2 : ℝ) • ((b (n + 2) - b (n + 1)) + (b (n + 1) - b n)))) j =
        (D *ᵥ ((1 / 2 : ℝ) • (b (n + 2) + b (n + 1)))) j -
          (D *ᵥ ((1 / 2 : ℝ) • (b (n + 1) + b n))) j := by
      simp only [mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb, hlin]
    ring
  have hnorm0 := crank_nicolson_pair_norm_sq hD (hw_step n) (hv_step n)
  have hnorm1 : ∑ j, (w (n + 2) j ^ 2 + v (n + 2) j ^ 2) =
      ∑ j, (w (n + 1) j ^ 2 + v (n + 1) j ^ 2) :=
    crank_nicolson_pair_norm_sq hD (hw_step (n + 1)) (hv_step (n + 1))
  have hdnorm := crank_nicolson_pair_norm_sq hD (hdiff_step w v hw_step) (hdiff_step v w hv_step)
  simp only [Pi.sub_apply] at hdnorm
  have hinner :
      2 * ∑ j, w (n + 1) j * w (n + 2) j + 2 * ∑ j, v (n + 1) j * v (n + 2) j =
        2 * ∑ j, w n j * w (n + 1) j + 2 * ∑ j, v n j * v (n + 1) j := by
    have hid : ∀ k, 2 * ∑ j, w k j * w (k + 1) j + 2 * ∑ j, v k j * v (k + 1) j =
        ∑ j, (w k j ^ 2 + v k j ^ 2) + ∑ j, (w (k + 1) j ^ 2 + v (k + 1) j ^ 2) -
          ∑ j, ((w (k + 1) j - w k j) ^ 2 + (v (k + 1) j - v k j) ^ 2) := fun k ↦ by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hid1 : 2 * ∑ j, w (n + 1) j * w (n + 2) j + 2 * ∑ j, v (n + 1) j * v (n + 2) j =
        ∑ j, (w (n + 1) j ^ 2 + v (n + 1) j ^ 2) + ∑ j, (w (n + 2) j ^ 2 + v (n + 2) j ^ 2) -
          ∑ j, ((w (n + 2) j - w (n + 1) j) ^ 2 + (v (n + 2) j - v (n + 1) j) ^ 2) :=
      hid (n + 1)
    linarith [hid1, hid n, hnorm0, hnorm1, hdnorm]
  refine ⟨hnorm0, ?_⟩
  simp only [wavePolarizedEnergy_apply]
  have hw_sq : ∑ j, (D *ᵥ u (n + 1)) j ^ 2 + ∑ j, waveAuxVel dt D u (n + 1) j ^ 2 =
      ∑ j, (D *ᵥ u n) j ^ 2 + ∑ j, waveAuxVel dt D u n j ^ 2 := by
    simpa only [Finset.sum_add_distrib] using hnorm0
  have hinner' : 2 * ∑ j, (D *ᵥ u (n + 1)) j * (D *ᵥ u (n + 2)) j +
      2 * ∑ j, waveAuxVel dt D u (n + 1) j * waveAuxVel dt D u (n + 2) j =
    2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j +
      2 * ∑ j, waveAuxVel dt D u n j * waveAuxVel dt D u (n + 1) j := hinner
  change (dx / 6) *
      (2 * ∑ j, (D *ᵥ u (n + 1)) j * (D *ᵥ u (n + 2)) j + ∑ j, (D *ᵥ u (n + 1)) j ^ 2 +
        2 * ∑ j, waveAuxVel dt D u (n + 1) j * waveAuxVel dt D u (n + 2) j +
        ∑ j, (waveAuxVel dt D u (n + 1)) j ^ 2) =
    (dx / 6) *
      (2 * ∑ j, (D *ᵥ u n) j * (D *ᵥ u (n + 1)) j + ∑ j, (D *ᵥ u n) j ^ 2 +
        2 * ∑ j, waveAuxVel dt D u n j * waveAuxVel dt D u (n + 1) j +
        ∑ j, (waveAuxVel dt D u n j) ^ 2)
  congr 1
  linarith [hw_sq, hinner']

/-- Lifted full-space ROM wave polarized energy equals
`wavePolarizedEnergy` when `Vᵀ V = I` and is conserved along any reduced-order LIGEP trajectory. -/
theorem wave_rom_lifted_polarized_energy_conserved {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    {Dtilde : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm Dtilde)
    {dt dx : ℝ} (hdt : dt ≠ 0) {uTilde : ℕ → Fin r → ℝ}
    (hu : ∀ k, seqDeltaT2 dt uTilde k - (Dtilde * Dtilde) *ᵥ seqMuT2 uTilde k = 0)
    (n : ℕ) :
    (dx / 6) *
        (2 * ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (Dtilde *ᵥ uTilde (n + 2))) j +
          ∑ j, (V *ᵥ (Dtilde *ᵥ uTilde (n + 1))) j ^ 2 +
          2 * ∑ j, (V *ᵥ waveAuxVel dt Dtilde uTilde (n + 1)) j *
            (V *ᵥ waveAuxVel dt Dtilde uTilde (n + 2)) j +
          ∑ j, (V *ᵥ waveAuxVel dt Dtilde uTilde (n + 1)) j ^ 2) =
      wavePolarizedEnergy dt dx Dtilde uTilde n := by
  have horth : ∀ x y : Fin r → ℝ, ∑ j, (V *ᵥ x) j * (V *ᵥ y) j = ∑ i, x i * y i := fun x y ↦ by
    have hadj : ∑ j, (V *ᵥ x) j * (V *ᵥ y) j = ∑ i, (Vᵀ *ᵥ (V *ᵥ x)) i * y i := by
      simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ ?_
      ring
    rw [hadj, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  simp only [wavePolarizedEnergy_apply, sq, horth]
  simpa only [wavePolarizedEnergy_apply, sq] using (wave_polarized_energy_conserved hD hdt hu n).2

/-- Squared Frobenius residual objective `‖δₜ² Ũⁿ - μₜ² D̃ₓ² Ũⁿ‖_F²` for the wave Operator
Inference problem (`num.tex`). -/
@[expose] def waveOpInfObjective {r Nt : ℕ} (dt : ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ n : Fin Nt, ∑ i : Fin r,
    (seqDeltaT2 dt uTilde n.val i - ((Dtilde * Dtilde) *ᵥ seqMuT2 uTilde n.val) i) ^ 2

theorem waveOpInfObjective_def {r Nt : ℕ} (dt : ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    waveOpInfObjective (Nt := Nt) dt uTilde Dtilde =
      ∑ n : Fin Nt, ∑ i : Fin r,
        (seqDeltaT2 dt uTilde n.val i - ((Dtilde * Dtilde) *ᵥ seqMuT2 uTilde n.val) i) ^ 2 :=
  rfl

@[simp]
theorem waveOpInfObjective_apply {r Nt : ℕ} (dt : ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ) :
    waveOpInfObjective (Nt := Nt) dt uTilde Dtilde =
      ∑ n : Fin Nt, ∑ i : Fin r,
        (seqDeltaT2 dt uTilde n.val i - ((Dtilde * Dtilde) *ᵥ seqMuT2 uTilde n.val) i) ^ 2 :=
  rfl

/-- Exact reduced-order wave trajectories attain the global minimum `0` of `waveOpInfObjective`. -/
theorem waveOpInfObjective_eq_zero_of_rom {r Nt : ℕ} (dt : ℝ) (uTilde : ℕ → Fin r → ℝ)
    (Dtilde : Matrix (Fin r) (Fin r) ℝ)
    (hu : ∀ n : Fin Nt,
      seqDeltaT2 dt uTilde n.val - (Dtilde * Dtilde) *ᵥ seqMuT2 uTilde n.val = 0) :
    waveOpInfObjective (Nt := Nt) dt uTilde Dtilde = 0 := by
  simp only [waveOpInfObjective_apply]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := congrFun (hu n) i
  simp only [Pi.sub_apply, Pi.zero_apply] at hi
  rw [hi, sq, mul_zero]

end LinearWaveEquation

end

end Papers.arxiv_2409_10432

end
