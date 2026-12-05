module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bosso, Marco Borghesi, Andrea
   Iannelli, Giuseppe Notarstefano, Andrew R. Teel, "Derivative-Free Data-Driven Control of
   Continuous-Time Linear Time-Invariant Systems", arXiv:2410.24167,
   https://arxiv.org/abs/2410.24167. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24167.Preliminaries

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Derivative-Free Data-Driven Control from Input-State Data

This module formalizes Section 3 of Alessandro Bosso, Marco
Borghesi, Andrea Iannelli, Giuseppe Notarstefano, and Andrew R. Teel, *Derivative-Free
Data-Driven Control of Continuous-Time Linear Time-Invariant Systems* (`arXiv:2410.24167`),
proved under standard Lean axioms on top of `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Non-minimal filter realization (`\eqref{eq:filter_state_compact}`,
   `\eqref{eq:filter_state}`)**:
   the augmented filter matrices `stateFilterF`, `stateFilterG`, `stateFilterC`, and
   `stateFilterD`, together with the exact algebraic equivalence `stateFilter_compact_iff`
   between the compact state-space realization and the low-pass filter form.
2. **Input-output trajectory equivalence (Lemma 1)**:
   intertwining identities `stateFilterC_mul_stateFilterF` and `stateFilterC_mul_stateFilterG`,
   surjectivity of the readout `stateFilterC` under controllability via the Popov–Belevitch–Hautus
   criterion (`stateFilterC_surjective_of_isControllable`), and bidirectional trajectory
   correspondence (`lemma_i_o_equivalence_state`, `lemma_i_o_equivalence_state_on`).
3. **Augmented controllability (Lemma 2)**:
   controllability of `(stateFilterF A B lam, stateFilterG gam)` under controllability of `(A, B)`
   and `gam ≠ 0` (`lemma_ctrb_state`).
4. **Algorithm 1, mismatch error, and Theorem 1**:
   exponential decay of the filter mismatch error (`stateMismatchError`,
   `stateMismatchError_hasDerivWithinAt`, `stateMismatchError_eq_exp`), exact sampled data batch
   identity (`stateErrorBatch`, `stateBatch_dot_sub_eq`), the modified De Persis–Tesi LMI
   (`isStateDataLMISol`) and controller gain (`stateDataGain`), closed-loop Hurwitz stability
   via triangularizing coordinate change (`stateClosedLoopMatrix`,
   `stateClosedLoopMatrix_isHurwitzStable`), LMI feasibility (`thm_state_feasible`), and global
   exponential stability of the closed-loop interconnection (`thm_state_hurwitz`,
   `thm_state_globallyExpStable`).

## Formalization Notes

- In `\eqref{eq:open_loop_state}` (Section 3.2), the intermediate display computation for
  `\dot{\epsilon}` prints `[A + I_n  B]` twice instead of `[A + \lambda I_n  B]`; this is a
  harmless typographical omission of `\lambda` in the display step, as the defining formula
  `\eqref{eq:epsilon_state}` and the resulting differential equation `\dot{\epsilon} = -\lambda
  \epsilon` both use `A + \lambda I_n`.
-/

@[expose] public section

namespace Papers.arxiv_2410_24167

open Matrix

/-! ### 1. Non-Minimal System Realization -/

section NonMinimalRealization

/-- Augmented state matrix `F` of the non-minimal state-feedback filter realization
`\eqref{eq:filter_state_compact}`: `fromBlocks A B 0 (-lam • 1)`. -/
def stateFilterF {n m : Type*} [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks A B 0 (-lam • (1 : Matrix m m ℝ))

/-- Definitional unfolding of `stateFilterF`. -/
theorem stateFilterF_def {n m : Type*} [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ) :
    stateFilterF A B lam = Matrix.fromBlocks A B 0 (-lam • (1 : Matrix m m ℝ)) :=
  rfl

/-- Entrywise evaluation of `stateFilterF`. -/
@[simp, grind =]
theorem stateFilterF_apply {n m : Type*} [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ) (i j : n ⊕ m) :
    stateFilterF A B lam i j = Matrix.fromBlocks A B 0 (-lam • (1 : Matrix m m ℝ)) i j :=
  rfl

/-- Augmented input matrix `G` of the non-minimal state-feedback filter realization
`\eqref{eq:filter_state_compact}`: `fromRows 0 (gam • 1)`. -/
def stateFilterG {n m : Type*} [DecidableEq m]
    (gam : ℝ) : Matrix (n ⊕ m) m ℝ :=
  Matrix.fromRows 0 (gam • (1 : Matrix m m ℝ))

/-- Definitional unfolding of `stateFilterG`. -/
theorem stateFilterG_def {n m : Type*} [DecidableEq m]
    (gam : ℝ) :
    stateFilterG (n := n) gam = Matrix.fromRows 0 (gam • (1 : Matrix m m ℝ)) :=
  rfl

/-- Entrywise evaluation of `stateFilterG`. -/
@[simp, grind =]
theorem stateFilterG_apply {n m : Type*} [DecidableEq m]
    (gam : ℝ) (i : n ⊕ m) (j : m) :
    stateFilterG (n := n) gam i j = Matrix.fromRows 0 (gam • (1 : Matrix m m ℝ)) i j :=
  rfl

/-- Output readout matrix `C` of the non-minimal state-feedback filter realization
`\eqref{eq:filter_state_compact}`: `gam⁻¹ • fromCols (A + lam • 1) B`. -/
noncomputable def stateFilterC {n m : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ) : Matrix n (n ⊕ m) ℝ :=
  gam⁻¹ • Matrix.fromCols (A + lam • (1 : Matrix n n ℝ)) B

/-- Definitional unfolding of `stateFilterC`. -/
theorem stateFilterC_def {n m : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ) :
    stateFilterC A B lam gam = gam⁻¹ • Matrix.fromCols (A + lam • (1 : Matrix n n ℝ)) B :=
  rfl

/-- Entrywise evaluation of `stateFilterC`. -/
@[simp, grind =]
theorem stateFilterC_apply {n m : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ) (i : n) (j : n ⊕ m) :
    stateFilterC A B lam gam i j =
      (gam⁻¹ • Matrix.fromCols (A + lam • (1 : Matrix n n ℝ)) B) i j :=
  rfl

/-- Mismatch injection matrix `D` in `\eqref{eq:open_loop_state}`: `fromRows (gam • 1) 0`. -/
def stateFilterD {n m : Type*} [DecidableEq n]
    (gam : ℝ) : Matrix (n ⊕ m) n ℝ :=
  Matrix.fromRows (gam • (1 : Matrix n n ℝ)) 0

/-- Definitional unfolding of `stateFilterD`. -/
theorem stateFilterD_def {n m : Type*} [DecidableEq n]
    (gam : ℝ) :
    stateFilterD (m := m) gam = Matrix.fromRows (gam • (1 : Matrix n n ℝ)) 0 :=
  rfl

/-- Entrywise evaluation of `stateFilterD`. -/
@[simp, grind =]
theorem stateFilterD_apply {n m : Type*} [DecidableEq n]
    (gam : ℝ) (i : n ⊕ m) (j : n) :
    stateFilterD (m := m) gam i j = Matrix.fromRows (gam • (1 : Matrix n n ℝ)) 0 i j :=
  rfl

/-- **Equivalence between `\eqref{eq:filter_state_compact}` and `\eqref{eq:filter_state}`**:
when `gam ≠ 0`, `F *ᵥ ζ + G *ᵥ u = -lam • ζ + gam • Sum.elim (C *ᵥ ζ) u`. -/
theorem stateFilter_compact_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ) (hgam : gam ≠ 0)
    (ζ : n ⊕ m → ℝ) (u : m → ℝ) :
    stateFilterF A B lam *ᵥ ζ + stateFilterG gam *ᵥ u =
      -lam • ζ + gam • Sum.elim (stateFilterC A B lam gam *ᵥ ζ) u := by
  ext (i | j)
  · have hmul : gam * gam⁻¹ = 1 := mul_inv_cancel₀ hgam
    simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, stateFilterF, stateFilterG,
      stateFilterC, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec, Matrix.smul_mulVec,
      Matrix.fromCols_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, Pi.zero_apply, add_zero]
    calc
      (A *ᵥ (ζ ∘ Sum.inl)) i + (B *ᵥ (ζ ∘ Sum.inr)) i
          = -lam * ζ (Sum.inl i) +
              (gam * gam⁻¹) * ((A *ᵥ (ζ ∘ Sum.inl)) i + lam * ζ (Sum.inl i) +
                (B *ᵥ (ζ ∘ Sum.inr)) i) := by
            rw [hmul, one_mul]; ring
      _ = -lam * ζ (Sum.inl i) +
            gam * (gam⁻¹ * ((A *ᵥ (ζ ∘ Sum.inl)) i + lam * ζ (Sum.inl i) +
              (B *ᵥ (ζ ∘ Sum.inr)) i)) := by ring
  · simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Function.comp_apply, smul_eq_mul,
      stateFilterF, stateFilterG, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec,
      Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, zero_add]

end NonMinimalRealization

/-! ### 2. Input-Output Trajectory Equivalence (Lemma 1) -/

section Lemma1

/-- Intertwining identity `C * F = A * C` for the non-minimal realization
`\eqref{eq:filter_state_compact}`. -/
theorem stateFilterC_mul_stateFilterF {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ) :
    stateFilterC A B lam gam * stateFilterF A B lam = A * stateFilterC A B lam gam := by
  ext i (j | k)
  · simp only [stateFilterC, stateFilterF, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.fromCols_apply_inl, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  · simp only [stateFilterC, stateFilterF, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_one,
      Matrix.fromCols_apply_inr, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

/-- Input-channel identity `C * G = B` for the non-minimal realization
`\eqref{eq:filter_state_compact}` when `gam ≠ 0`. -/
theorem stateFilterC_mul_stateFilterG {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0) :
    stateFilterC A B lam gam * stateFilterG gam = B := by
  ext i j
  simp only [stateFilterC, stateFilterG, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add,
    Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hgam, one_mul]

/-- Under controllability of `(A, B)` and `gam ≠ 0`, the readout matrix `stateFilterC A B lam gam`
has surjective `mulVec`. -/
theorem stateFilterC_surjective_of_isControllable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B)
    (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0) :
    Function.Surjective (stateFilterC A B lam gam).mulVec := by
  classical
  let M : Matrix n (n ⊕ m) ℝ := Matrix.fromCols (A + lam • (1 : Matrix n n ℝ)) B
  have hker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hv1 : (Aᵀ + lam • (1 : Matrix n n ℝ)) *ᵥ v = 0 := by
      ext i
      have hi := congrFun hv (Sum.inl i)
      simpa [M, Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one] using hi
    have hv2 : Bᵀ *ᵥ v = 0 := by
      ext j
      have hj := congrFun hv (Sum.inr j)
      simpa [M, Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using hj
    let vℂ : n → ℂ := fun i ↦ algebraMap ℝ ℂ (v i)
    have hv1ℂ : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ vℂ = (algebraMap ℝ ℂ (-lam)) • vℂ := by
      ext i
      have hi := congrFun hv1 i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
      have hiℂ : algebraMap ℝ ℂ ((Aᵀ *ᵥ v) i + lam * v i) = 0 := by rw [hi, map_zero]
      simp only [map_add, map_mul, map_neg, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Pi.smul_apply, smul_eq_mul, vℂ, map_sum] at hiℂ ⊢
      linear_combination hiℂ
    have hv2ℂ : (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ vℂ = 0 := by
      ext j
      have hj := congrFun hv2 j
      rw [Pi.zero_apply] at hj
      have hjℂ : algebraMap ℝ ℂ ((Bᵀ *ᵥ v) j) = 0 := by rw [hj, map_zero]
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, vℂ, map_sum, map_mul] using hjℂ
    have hvℂ_zero : vℂ = 0 := by
      by_contra hne
      exact Matrix.isControllable_real_iff_pbh.mp hctrl (algebraMap ℝ ℂ (-lam)) vℂ hne hv1ℂ hv2ℂ
    ext i
    exact (algebraMap ℝ ℂ).injective (by simpa [vℂ] using congrFun hvℂ_zero i)
  have hfinrank :
      Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) +
        Module.finrank ℝ (LinearMap.ker Mᵀ.mulVecLin) = Fintype.card n := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [hker, finrank_bot, add_zero] at hfinrank
  have hrankMT : Mᵀ.rank = Fintype.card n := by
    rw [Matrix.rank_eq_finrank_range_toLin Mᵀ (Pi.basisFun ℝ (n ⊕ m))
      (Pi.basisFun ℝ n), Matrix.toLin_eq_toLin']
    exact hfinrank
  have hsurjM : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, ← Matrix.rank_transpose]
    exact hrankMT
  intro y
  obtain ⟨z, hz⟩ := hsurjM y
  refine ⟨gam • z, ?_⟩
  simp only [stateFilterC, M, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    mul_inv_cancel₀ hgam, one_smul, hz]

/-- **Lemma 1 (`\label{lemma:i_o_equivalence_state}`, global)**:
under Assumption `\ref{hyp:ctrb}` (`A.IsControllable B`) and `gam ≠ 0`, a state curve `x` is a
global input-state trajectory of `(A, B)` under continuous input `u` if and only if `x` is a
global input-output trajectory of the non-minimal realization `(stateFilterF A B lam,
stateFilterG gam, stateFilterC A B lam gam)` under `u`. -/
theorem lemma_i_o_equivalence_state {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B)
    (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0)
    {u : ℝ → m → ℝ} (hu : Continuous u) (x : ℝ → n → ℝ) :
    IsInputStateTrajectory A B u x ↔
      IsInputOutputTrajectory (stateFilterF A B lam) (stateFilterG gam)
        (stateFilterC A B lam gam) u x := by
  have hCF := stateFilterC_mul_stateFilterF A B lam gam
  have hCG := stateFilterC_mul_stateFilterG A B lam hgam
  constructor
  · intro hx
    have hx' :
        IsInputStateTrajectory A (stateFilterC A B lam gam * stateFilterG gam) u x := by
      rwa [hCG]
    obtain ⟨ζ, hζ, hCζ⟩ :=
      exists_kalmanObservable_lift (stateFilterC_surjective_of_isControllable hctrl lam hgam)
        hCF hu hx'
    exact ⟨ζ, hζ, fun t ↦ (hCζ t).symm⟩
  · rintro ⟨ζ, hζ, hx⟩
    have hio := kalmanObservable_isInputOutputTrajectory hCF (Matrix.one_mul _).symm hζ
    rw [hCG] at hio
    obtain ⟨ξ, hξ, hξ_eq⟩ := hio
    have hx_eq : x = ξ := by
      ext t i
      have hti := congrFun (hξ_eq t) i
      simpa [hx t, Matrix.one_mulVec] using hti
    rwa [hx_eq]

/-- **Lemma 1 (`\label{lemma:i_o_equivalence_state}`, finite horizon `[0, T]`)**:
under Assumption `\ref{hyp:ctrb}` (`A.IsControllable B`) and `gam ≠ 0`, for `0 ≤ T` and `u`
continuous on `[0, T]`, a state curve `x` is an input-state trajectory of `(A, B)` on `[0, T]` if
and only if `x` is an input-output trajectory of `(stateFilterF A B lam, stateFilterG gam,
stateFilterC A B lam gam)` on `[0, T]`. -/
theorem lemma_i_o_equivalence_state_on {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {T : ℝ} (hT : 0 ≤ T)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B)
    (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0)
    {u : ℝ → m → ℝ} (hu : ContinuousOn u (Set.Icc 0 T)) (x : ℝ → n → ℝ) :
    IsInputStateTrajectoryOn T A B u x ↔
      IsInputOutputTrajectoryOn T (stateFilterF A B lam) (stateFilterG gam)
        (stateFilterC A B lam gam) u x := by
  have hCF := stateFilterC_mul_stateFilterF A B lam gam
  have hCG := stateFilterC_mul_stateFilterG A B lam hgam
  constructor
  · intro hx
    have hx' :
        IsInputStateTrajectoryOn T A (stateFilterC A B lam gam * stateFilterG gam) u x := by
      rwa [hCG]
    obtain ⟨ζ, hζ, hCζ⟩ :=
      exists_kalmanObservable_lift_on hT
        (stateFilterC_surjective_of_isControllable hctrl lam hgam) hCF hu hx'
    exact ⟨ζ, hζ, fun t ht ↦ (hCζ t ht).symm⟩
  · rintro ⟨ζ, hζ, hx⟩
    have hproj := kalmanObservable_isInputStateTrajectoryOn hCF hζ
    rw [hCG] at hproj
    intro t ht
    refine ((hproj t ht).congr hx (hx t ht)).congr_deriv ?_
    rw [hx t ht]

end Lemma1

/-! ### 3. Augmented Controllability (Lemma 2) -/

section Lemma2

/-- **Lemma 2**:
under Assumption `\ref{hyp:ctrb}` (`A.IsControllable B`), for all `lam : ℝ` and all `gam ≠ 0`,
the augmented pair `(stateFilterF A B lam, stateFilterG gam)` is controllable. -/
theorem lemma_ctrb_state {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B)
    (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0) :
    (stateFilterF A B lam).IsControllable (stateFilterG gam) := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro s v hv_ne hvF hvG
  let v₁ : n → ℂ := fun i ↦ v (Sum.inl i)
  let v₂ : m → ℂ := fun j ↦ v (Sum.inr j)
  have hv₂ : v₂ = 0 := by
    ext j
    have hj := congrFun hvG j
    simp only [stateFilterG, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      apply_ite (algebraMap ℝ ℂ), ite_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.zero_apply] at hj
    have hgamℂ : (algebraMap ℝ ℂ gam) ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℝ ℂ) (RingHom.injective _)
        (mem_nonZeroDivisors_of_ne_zero hgam)
    exact (mul_eq_zero.mp hj).resolve_left hgamℂ
  have hv₁_eig : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v₁ = s • v₁ := by
    ext i
    have hi := congrFun hvF (Sum.inl i)
    simp only [stateFilterF, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Pi.smul_apply, smul_eq_mul, v₁] at hi ⊢
    exact hi
  have hv₁_ker : (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v₁ = 0 := by
    ext j
    have hj := congrFun hvF (Sum.inr j)
    have hv₂_entry : ∀ l : m, v (Sum.inr l) = 0 := fun l ↦ congrFun hv₂ l
    simp only [stateFilterF, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      hv₂_entry, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, v₁] at hj ⊢
    exact hj
  have hv₁ : v₁ = 0 := by
    by_contra hv₁_ne
    exact Matrix.isControllable_real_iff_pbh.mp hctrl s v₁ hv₁_ne hv₁_eig hv₁_ker
  apply hv_ne
  ext (i | j)
  · exact congrFun hv₁ i
  · exact congrFun hv₂ j

end Lemma2

/-! ### 4. Algorithm 1, Filter Mismatch Error, and Theorem 1 -/

section Algorithm1AndTheorem1

/-- Filtered trajectory predicate `\eqref{eq:filter_state_obs}` on `[0, T]` with zero initial
condition `\hat{\zeta}(0) = 0`. -/
def IsStateFilterTrajectoryOn {n m : Type*}
    (T lam gam : ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (ζhat : ℝ → n ⊕ m → ℝ) : Prop :=
  ζhat 0 = 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt ζhat (-lam • ζhat t + gam • Sum.elim (x t) (u t)) (Set.Icc 0 T) t

/-- Definitional unfolding of `IsStateFilterTrajectoryOn`. -/
theorem isStateFilterTrajectoryOn_def {n m : Type*}
    (T lam gam : ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) (ζhat : ℝ → n ⊕ m → ℝ) :
    IsStateFilterTrajectoryOn T lam gam u x ζhat =
      (ζhat 0 = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivWithinAt ζhat (-lam • ζhat t + gam • Sum.elim (x t) (u t)) (Set.Icc 0 T) t) :=
  rfl

/-- Characterization of `IsStateFilterTrajectoryOn`. -/
@[grind =]
theorem isStateFilterTrajectoryOn_iff {n m : Type*}
    {T lam gam : ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {ζhat : ℝ → n ⊕ m → ℝ} :
    IsStateFilterTrajectoryOn T lam gam u x ζhat ↔
      ζhat 0 = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivWithinAt ζhat (-lam • ζhat t + gam • Sum.elim (x t) (u t)) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Filter mismatch error `\epsilon` defined in `\eqref{eq:epsilon_state}`:
`\epsilon(t) := x(t) - \gamma^{-1} [A + \lambda I_n  B] \hat{\zeta}(t)`. -/
noncomputable def stateMismatchError {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ)
    (x : ℝ → n → ℝ) (ζhat : ℝ → n ⊕ m → ℝ) (t : ℝ) : n → ℝ :=
  x t - stateFilterC A B lam gam *ᵥ ζhat t

/-- Definitional unfolding of `stateMismatchError`. -/
theorem stateMismatchError_def {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ)
    (x : ℝ → n → ℝ) (ζhat : ℝ → n ⊕ m → ℝ) (t : ℝ) :
    stateMismatchError A B lam gam x ζhat t = x t - stateFilterC A B lam gam *ᵥ ζhat t :=
  rfl

/-- Pointwise evaluation of `stateMismatchError`. -/
@[simp, grind =]
theorem stateMismatchError_apply {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ)
    (x : ℝ → n → ℝ) (ζhat : ℝ → n ⊕ m → ℝ) (t : ℝ) :
    stateMismatchError A B lam gam x ζhat t = x t - stateFilterC A B lam gam *ᵥ ζhat t :=
  rfl

/-- **Filter mismatch error differential equation (`\eqref{eq:open_loop_state}`, first line)**:
along any trajectory of plant `\eqref{eq:plant_state}` and filter `\eqref{eq:filter_state_obs}`
with `gam ≠ 0`, `\dot{\epsilon}(t) = -\lambda \epsilon(t)`.
(Note: lines 332 and 337 of the TeX display `A + I_n` as a typographical omission of `\lambda` in
`A + \lambda I_n`; the definition `\eqref{eq:epsilon_state}` and conclusion `\dot{\epsilon} =
-\lambda \epsilon` both use `A + \lambda I_n`.) -/
theorem stateMismatchError_hasDerivWithinAt {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {lam gam : ℝ} (hgam : gam ≠ 0)
    {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} {ζhat : ℝ → n ⊕ m → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) s t)
    (hζ : HasDerivWithinAt ζhat (-lam • ζhat t + gam • Sum.elim (x t) (u t)) s t) :
    HasDerivWithinAt (stateMismatchError A B lam gam x ζhat)
      (-lam • stateMismatchError A B lam gam x ζhat t) s t := by
  have hd := hx.sub (hasDerivWithinAt_mulVec (stateFilterC A B lam gam) hζ)
  refine hd.congr_deriv ?_
  have hC_elim :
      gam • (stateFilterC A B lam gam *ᵥ Sum.elim (x t) (u t)) =
        A *ᵥ x t + lam • x t + B *ᵥ u t := by
    ext i
    simp only [stateFilterC, Matrix.smul_mulVec, Matrix.fromCols_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hgam, one_mul]
  ext i
  have hlin :
      stateFilterC A B lam gam *ᵥ (-lam • ζhat t + gam • Sum.elim (x t) (u t)) =
        -lam • (stateFilterC A B lam gam *ᵥ ζhat t) +
          gam • (stateFilterC A B lam gam *ᵥ Sum.elim (x t) (u t)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [stateMismatchError, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin, hC_elim]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Closed-form exponential decay of the mismatch error**:
when `0 ≤ T`, `gam ≠ 0`, and `\hat{\zeta}(0) = 0`, `\epsilon(t) = e^{-\lambda t} x(0)` for all
`t ∈ Set.Icc 0 T`. -/
theorem stateMismatchError_eq_exp {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    {T lam gam : ℝ} (hT : 0 ≤ T) (hgam : gam ≠ 0)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ}
    {x : ℝ → n → ℝ} {ζhat : ℝ → n ⊕ m → ℝ}
    (hx : IsInputStateTrajectoryOn T A B u x)
    (hζ : IsStateFilterTrajectoryOn T lam gam u x ζhat)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    stateMismatchError A B lam gam x ζhat t = Real.exp (-lam * t) • x 0 := by
  have herr_deriv :
      ∀ τ ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (stateMismatchError A B lam gam x ζhat)
          (-lam • stateMismatchError A B lam gam x ζhat τ) (Set.Icc 0 T) τ :=
    fun τ hτ ↦ stateMismatchError_hasDerivWithinAt hgam (hx τ hτ) (hζ.2 τ hτ)
  have heq := hasDerivWithinAt_exp_smul_eq hT herr_deriv ht
  have herr0 : stateMismatchError A B lam gam x ζhat 0 = x 0 := by
    simp [stateMismatchError, hζ.1]
  rwa [herr0] at heq

/-- **Open-loop augmented filter identity (`\eqref{eq:open_loop_state}`, second line)**:
for `gam ≠ 0`, `-lam • ζhat + gam • Sum.elim x u = F *ᵥ ζhat + G *ᵥ u + D *ᵥ \epsilon`. -/
theorem stateFilter_openLoop_rhs {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ) (hgam : gam ≠ 0)
    (x : n → ℝ) (u : m → ℝ) (ζhat : n ⊕ m → ℝ) :
    -lam • ζhat + gam • Sum.elim x u =
      stateFilterF A B lam *ᵥ ζhat + stateFilterG gam *ᵥ u +
        stateFilterD gam *ᵥ (x - stateFilterC A B lam gam *ᵥ ζhat) := by
  rw [stateFilter_compact_iff A B lam gam hgam ζhat u]
  ext (i | j)
  · simp [stateFilterD, Matrix.fromRows_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ring
  · simp [stateFilterD, Matrix.fromRows_mulVec]

/-- Mismatch error batch `E := [x(0), e^{-\lambda T_s} x(0), …, e^{-\lambda (N - 1) T_s} x(0)]`
in `\eqref{eq:batches_state}`. -/
noncomputable def stateErrorBatch {n : Type*} (lam T_s : ℝ) (N : ℕ) (x₀ : n → ℝ) :
    Matrix n (Fin N) ℝ :=
  sampleBatch T_s N (fun t ↦ Real.exp (-lam * t) • x₀)

/-- Definitional unfolding of `stateErrorBatch`. -/
theorem stateErrorBatch_def {n : Type*} (lam T_s : ℝ) (N : ℕ) (x₀ : n → ℝ) :
    stateErrorBatch lam T_s N x₀ = sampleBatch T_s N (fun t ↦ Real.exp (-lam * t) • x₀) :=
  rfl

/-- Entrywise evaluation of `stateErrorBatch`. -/
@[simp, grind =]
theorem stateErrorBatch_apply {n : Type*} (lam T_s : ℝ) (N : ℕ) (x₀ : n → ℝ) (i : n) (k : Fin N) :
    stateErrorBatch lam T_s N x₀ i k = Real.exp (-lam * ((k : ℝ) * T_s)) * x₀ i :=
  rfl

/-- **Exact algebraic batch equation for the filtered state data**:
`\dot{Z} - D E = F Z + G U` whenever `0 < T_s`, `(N : ℝ) * T_s ≤ T`, `gam ≠ 0`, `x` is an
input-state trajectory on `[0, T]`, `\hat{\zeta}` solves `\eqref{eq:filter_state_obs}` with
`\hat{\zeta}(0) = 0`, and `\dot{Z}` samples the derivative of `\hat{\zeta}`. -/
theorem stateBatch_dot_sub_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {T T_s lam gam : ℝ} {N : ℕ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T) (hgam : gam ≠ 0)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ}
    {x : ℝ → n → ℝ} {ζhat ζhat_dot : ℝ → n ⊕ m → ℝ}
    (hx : IsInputStateTrajectoryOn T A B u x)
    (hζ : IsStateFilterTrajectoryOn T lam gam u x ζhat)
    (hζ' : ∀ k : Fin N,
      HasDerivWithinAt ζhat (ζhat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s)) :
    sampleBatch T_s N ζhat_dot - stateFilterD gam * stateErrorBatch lam T_s N (x 0) =
      stateFilterF A B lam * sampleBatch T_s N ζhat + stateFilterG gam * sampleBatch T_s N u := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext i k; exact Fin.elim0 k
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hN_pos hTs) hNT
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT_pos
    have hcol : ∀ k : Fin N,
        ζhat_dot ((k : ℝ) * T_s) =
          stateFilterF A B lam *ᵥ ζhat ((k : ℝ) * T_s) +
            stateFilterG gam *ᵥ u ((k : ℝ) * T_s) +
            stateFilterD gam *ᵥ (Real.exp (-lam * ((k : ℝ) * T_s)) • x 0) := by
      intro k
      have hkmem := sampleTime_mem_Icc hTs.le hNT k
      have hd_eq :
          ζhat_dot ((k : ℝ) * T_s) =
            -lam • ζhat ((k : ℝ) * T_s) + gam • Sum.elim (x ((k : ℝ) * T_s)) (u ((k : ℝ) * T_s)) :=
        ((hζ' k).derivWithin (hud _ hkmem)).symm.trans ((hζ.2 _ hkmem).derivWithin (hud _ hkmem))
      rw [hd_eq, stateFilter_openLoop_rhs A B lam gam hgam,
        ← stateMismatchError_def, stateMismatchError_eq_exp hT_pos.le hgam hx hζ hkmem]
    ext i k
    simp only [Matrix.sub_apply, Matrix.add_apply, sampleBatch_apply, mul_sampleBatch,
      stateErrorBatch_def]
    have hki := congrFun (hcol k) i
    simp only [Pi.add_apply] at hki
    linarith

/-- LMI feasibility predicate `\eqref{eq:LMI_state}` for the state-feedback filter batches
`(Z, \dot{Z}, E)`:
`-((\dot{Z} - D E) Q + Qᵀ (\dot{Z} - D E)ᵀ) \succ 0` and `Z Q \succ 0`. -/
def isStateDataLMISol {n m N : ℕ} (gam : ℝ)
    (Z Z_dot : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ)
    (E : Matrix (Fin n) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ) : Prop :=
  let Z_tilde : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ := Z_dot - stateFilterD gam * E
  (-(Z_tilde * Q + Qᵀ * Z_tildeᵀ)).PosDef ∧ (Z * Q).PosDef

/-- Definitional unfolding of `isStateDataLMISol`. -/
theorem isStateDataLMISol_def {n m N : ℕ} (gam : ℝ)
    (Z Z_dot : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ)
    (E : Matrix (Fin n) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ) :
    isStateDataLMISol gam Z Z_dot E Q =
      (let Z_tilde : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ := Z_dot - stateFilterD gam * E
       (-(Z_tilde * Q + Qᵀ * Z_tildeᵀ)).PosDef ∧ (Z * Q).PosDef) :=
  rfl

/-- Characterization of `isStateDataLMISol`. -/
@[grind =]
theorem isStateDataLMISol_iff {n m N : ℕ} {gam : ℝ}
    {Z Z_dot : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ}
    {E : Matrix (Fin n) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ} :
    isStateDataLMISol gam Z Z_dot E Q ↔
      (-((Z_dot - stateFilterD gam * E) * Q + Qᵀ * (Z_dot - stateFilterD gam * E)ᵀ)).PosDef ∧
        (Z * Q).PosDef :=
  Iff.rfl

/-- Data-driven controller gain `K := U Q (Z Q)⁻¹` defined in `\eqref{eq:K_state}`. -/
noncomputable def stateDataGain {n m N : ℕ}
    (U : Matrix (Fin m) (Fin N) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ) :
    Matrix (Fin m) (Fin n ⊕ Fin m) ℝ :=
  U * Q * (Z * Q)⁻¹

/-- Definitional unfolding of `stateDataGain`. -/
theorem stateDataGain_def {n m N : ℕ}
    (U : Matrix (Fin m) (Fin N) ℝ)
    (Z : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ) :
    stateDataGain U Z Q = U * Q * (Z * Q)⁻¹ :=
  rfl

/-- Closed-loop system matrix on `(x, \hat{\zeta}_c) \in \mathbb{R}^n \times \mathbb{R}^{n+m}`
for the interconnection of plant `\eqref{eq:plant_state}` (`\dot{x} = A x + B u`) and dynamic
controller `\eqref{eq:controller_state}` (`\dot{\hat{\zeta}}_c = -\lambda \hat{\zeta}_c +
\gamma [x; u]`, `u = K \hat{\zeta}_c`). -/
def stateClosedLoopMatrix {n m : Type*} [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ)
    (K : Matrix m (n ⊕ m) ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  Matrix.fromBlocks A (B * K) (stateFilterD gam)
    (-lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + stateFilterG gam * K)

/-- Definitional unfolding of `stateClosedLoopMatrix`. -/
theorem stateClosedLoopMatrix_def {n m : Type*} [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ)
    (K : Matrix m (n ⊕ m) ℝ) :
    stateClosedLoopMatrix A B lam gam K =
      Matrix.fromBlocks A (B * K) (stateFilterD gam)
        (-lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + stateFilterG gam * K) :=
  rfl

/-- Matrix-vector action of `stateClosedLoopMatrix` matches the closed-loop interconnection of
`\eqref{eq:plant_state}` and `\eqref{eq:controller_state}`. -/
theorem stateClosedLoopMatrix_mulVec_elim {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam gam : ℝ)
    (K : Matrix m (n ⊕ m) ℝ) (x : n → ℝ) (ζc : n ⊕ m → ℝ) :
    stateClosedLoopMatrix A B lam gam K *ᵥ Sum.elim x ζc =
      Sum.elim (A *ᵥ x + B *ᵥ (K *ᵥ ζc)) (-lam • ζc + gam • Sum.elim x (K *ᵥ ζc)) := by
  ext (i | j)
  · simp [stateClosedLoopMatrix, Matrix.fromBlocks_mulVec, Matrix.mulVec_mulVec]
  · cases j with
    | inl i =>
      simp [stateClosedLoopMatrix, stateFilterD, stateFilterG, Matrix.fromBlocks_mulVec,
        Matrix.fromRows_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_mulVec]
      ring
    | inr k =>
      simp [stateClosedLoopMatrix, stateFilterD, stateFilterG, Matrix.fromBlocks_mulVec,
        Matrix.fromRows_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_mulVec]

private lemma stateFilterC_mul_stateFilterD {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0) :
    stateFilterC A B lam gam * stateFilterD (m := m) gam = A + lam • (1 : Matrix n n ℝ) := by
  classical
  ext i j
  simp only [stateFilterC, stateFilterD, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_one,
    Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hgam, one_mul]

private lemma stateFilterD_mul_stateFilterC_sub {n m : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (lam : ℝ) {gam : ℝ} (hgam : gam ≠ 0) :
    stateFilterD (m := m) gam * stateFilterC A B lam gam -
      lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) =
      stateFilterF A B lam := by
  ext (i | k) (j | l)
  · simp only [stateFilterD, stateFilterC, stateFilterF, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply, Sum.inl.injEq, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hgam, one_mul]
    ring
  · simp only [stateFilterD, stateFilterC, stateFilterF, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne Sum.inl_ne_inr, mul_zero, sub_zero,
      smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hgam, one_mul]
  · simp [stateFilterD, stateFilterC, stateFilterF]
  · simp [stateFilterD, stateFilterC, stateFilterF, Matrix.one_apply]

/-- **Closed-loop Hurwitz stability under triangularizing similarity transformation**:
for `lam > 0` and `gam ≠ 0`, if `F + G * K` is Hurwitz stable, then the closed-loop system matrix
`stateClosedLoopMatrix A B lam gam K` on `(x, \hat{\zeta}_c)` is Hurwitz stable (and hence
globally exponentially stable regardless of initial filter state `\hat{\zeta}_c(0)`). -/
theorem stateClosedLoopMatrix_isHurwitzStable {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {lam gam : ℝ} (hlam : 0 < lam) (hgam : gam ≠ 0)
    {K : Matrix m (n ⊕ m) ℝ}
    (hK : (stateFilterF A B lam + stateFilterG gam * K).IsHurwitzStable) :
    (stateClosedLoopMatrix A B lam gam K).IsHurwitzStable := by
  let C : Matrix n (n ⊕ m) ℝ := stateFilterC A B lam gam
  let D : Matrix (n ⊕ m) n ℝ := stateFilterD gam
  let F : Matrix (n ⊕ m) (n ⊕ m) ℝ := stateFilterF A B lam
  let G : Matrix (n ⊕ m) m ℝ := stateFilterG gam
  let P : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    Matrix.fromBlocks (1 : Matrix n n ℝ) (-C) 0 (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
  let Pinv : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    Matrix.fromBlocks (1 : Matrix n n ℝ) C 0 (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)
  have hPinv_mul : Pinv * P = 1 := by
    simp only [Pinv, P, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    ext (i | j) (k | l) <;> simp [Matrix.one_apply]
  have hP_unit : IsUnit P.det := Matrix.isUnit_det_of_left_inverse hPinv_mul
  have hPinv_eq : P⁻¹ = Pinv := by
    calc
      P⁻¹ = P⁻¹ * (P * Pinv) := by
        have hPPinv : P * Pinv = 1 := by
          simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
            Matrix.zero_mul, Matrix.mul_zero, add_zero]
          ext (i | j) (k | l) <;> simp [Matrix.one_apply]
        rw [hPPinv, Matrix.mul_one]
      _ = (P⁻¹ * P) * Pinv := by rw [Matrix.mul_assoc]
      _ = Pinv := by rw [Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul]
  have hCD : C * D = A + lam • (1 : Matrix n n ℝ) :=
    stateFilterC_mul_stateFilterD A B lam hgam
  have hCG : C * G = B := stateFilterC_mul_stateFilterG A B lam hgam
  have hDC : D * C - lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) = F :=
    stateFilterD_mul_stateFilterC_sub A B lam hgam
  have hb11_pre : (1 : Matrix n n ℝ) * A + -C * D = -lam • (1 : Matrix n n ℝ) := by
    rw [Matrix.one_mul, Matrix.neg_mul, hCD]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hb11 :
      ((1 : Matrix n n ℝ) * A + -C * D) * (1 : Matrix n n ℝ) +
        ((1 : Matrix n n ℝ) * (B * K) +
          -C * (-lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + G * K)) *
          (0 : Matrix (n ⊕ m) n ℝ) =
        -lam • (1 : Matrix n n ℝ) := by
    rw [hb11_pre, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hb12 :
      ((1 : Matrix n n ℝ) * A + -C * D) * C +
        ((1 : Matrix n n ℝ) * (B * K) +
          -C * (-lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + G * K)) *
          (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) = 0 := by
    rw [hb11_pre, Matrix.mul_one, Matrix.one_mul]
    have hCGK : C * (G * K) = B * K := by rw [← Matrix.mul_assoc, hCG]
    ext i j
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, hCGK, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hb21 :
      ((0 : Matrix (n ⊕ m) n ℝ) * A + (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * D) *
          (1 : Matrix n n ℝ) +
        ((0 : Matrix (n ⊕ m) n ℝ) * (B * K) +
          (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) *
            (-lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + G * K)) *
          (0 : Matrix (n ⊕ m) n ℝ) = D := by
    simp
  have hb22 :
      ((0 : Matrix (n ⊕ m) n ℝ) * A + (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) * D) * C +
        ((0 : Matrix (n ⊕ m) n ℝ) * (B * K) +
          (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) *
            (-lam • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + G * K)) *
          (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) = F + G * K := by
    simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, zero_add]
    rw [← add_assoc, neg_smul, ← sub_eq_add_neg, hDC]
  have hconj :
      P * stateClosedLoopMatrix A B lam gam K * P⁻¹ =
        Matrix.fromBlocks (-lam • (1 : Matrix n n ℝ)) 0 D (F + G * K) := by
    rw [hPinv_eq]
    dsimp only [P, Pinv, D, stateClosedLoopMatrix]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hb11, hb12, hb21, hb22]
  rw [← isHurwitzStable_conj_iff hP_unit, hconj, Matrix.isHurwitzStable_iff,
    Matrix.charpoly_fromBlocks_zero₁₂]
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with hz₁ | hz₂
  · have hlam_stable : (-lam • (1 : Matrix n n ℝ)).IsHurwitzStable := by
      have hneg1 : (-1 : Matrix n n ℝ).IsHurwitzStable := Matrix.isHurwitzStable_neg_one
      have hsmul : (lam • (-1 : Matrix n n ℝ)).IsHurwitzStable :=
        (Matrix.isHurwitzStable_smul_iff hlam (-1 : Matrix n n ℝ)).mpr hneg1
      convert hsmul using 1
      ext i j
      simp
    exact (Matrix.isHurwitzStable_iff.mp hlam_stable) z hz₁
  · exact (Matrix.isHurwitzStable_iff.mp hK) z hz₂

private lemma posDef_submatrix_of_injective {ι κ : Type*} (M : Matrix ι ι ℝ)
    (hM : M.PosDef) {f : κ → ι} (hf : Function.Injective f) :
    (M.submatrix f f).PosDef := by
  classical
  refine ⟨hM.1.submatrix _, fun x hx ↦ ?_⟩
  have hmap : x.mapDomain f ≠ 0 := by
    intro h0
    apply hx
    have hinv := congrArg (Finsupp.comapDomain f · hf.injOn) h0
    simpa [Finsupp.comapDomain_mapDomain _ hf] using hinv
  simpa [Finsupp.sum_mapDomain_index, add_mul, mul_add] using hM.2 hmap

private lemma posDef_reindex_iff {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℝ) :
    (M.reindex e e).PosDef ↔ M.PosDef := by
  constructor
  · intro hM
    have h := posDef_submatrix_of_injective (M.reindex e e) hM e.injective
    convert h using 1
    ext i j
    simp
  · intro hM
    exact posDef_submatrix_of_injective M hM e.symm.injective

private lemma rank_fromRows_reindex_left {ι₁ ι₂ κ ρ : Type*} [Fintype ρ] (e : ι₁ ≃ ι₂)
    (M₁ : Matrix ι₁ ρ ℝ) (M₂ : Matrix κ ρ ℝ) :
    (Matrix.fromRows (M₁.reindex e (Equiv.refl ρ)) M₂).rank = (Matrix.fromRows M₁ M₂).rank := by
  have hmul :
      Matrix.fromRows (M₁.reindex e (Equiv.refl ρ)) M₂ =
        (Matrix.fromRows M₁ M₂).reindex (Equiv.sumCongr e (Equiv.refl κ)) (Equiv.refl ρ) := by
    ext (i | j) k <;> simp
  rw [hmul, Matrix.rank_reindex]

private lemma reindex_add {ι₁ ι₂ κ₁ κ₂ : Type*}
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (M N : Matrix ι₁ κ₁ ℝ) :
    (M + N).reindex e₁ e₂ = M.reindex e₁ e₂ + N.reindex e₁ e₂ := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma reindex_mul_reindex_mid {ι₁ ι₂ κ₁ κ₂ ρ₁ ρ₂ : Type*}
    [Fintype κ₁] [Fintype κ₂]
    (e₁ : ι₁ ≃ ι₂) (e₂ : κ₁ ≃ κ₂) (e₃ : ρ₁ ≃ ρ₂)
    (M : Matrix ι₁ κ₁ ℝ) (N : Matrix κ₁ ρ₁ ℝ) :
    (M.reindex e₁ e₂) * (N.reindex e₂ e₃) = (M * N).reindex e₁ e₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e₂.symm.sum_comp fun a ↦ M (e₁.symm i) a * N a (e₃.symm j)

private lemma isStateDataLMISol_iff_reindex {n m N : ℕ} (gam : ℝ)
    (Z Z_dot : Matrix (Fin n ⊕ Fin m) (Fin N) ℝ)
    (E : Matrix (Fin n) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ) :
    isStateDataLMISol gam Z Z_dot E Q ↔
      IsDePersisTesiLMISol
        (Z.reindex finSumFinEquiv (Equiv.refl (Fin N)))
        ((Z_dot - stateFilterD gam * E).reindex finSumFinEquiv (Equiv.refl (Fin N)))
        (Q.reindex (Equiv.refl (Fin N)) finSumFinEquiv) := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let idN : Fin N ≃ Fin N := Equiv.refl (Fin N)
  have hZQ : (Matrix.reindex e idN Z) * (Matrix.reindex idN e Q) = (Z * Q).reindex e e :=
    reindex_mul_reindex_mid e idN e Z Q
  have hZtQ :
      (Matrix.reindex e idN (Z_dot - stateFilterD gam * E)) * (Matrix.reindex idN e Q) =
        ((Z_dot - stateFilterD gam * E) * Q).reindex e e :=
    reindex_mul_reindex_mid e idN e (Z_dot - stateFilterD gam * E) Q
  rw [isStateDataLMISol_iff, isDePersisTesiLMISol_iff, hZQ, posDef_reindex_iff e]
  refine and_congr ?_ Iff.rfl
  rw [← posDef_reindex_iff e]
  have hneg :
      (-((Z_dot - stateFilterD gam * E) * Q +
          Qᵀ * (Z_dot - stateFilterD gam * E)ᵀ)).reindex e e =
        -(Matrix.reindex e idN (Z_dot - stateFilterD gam * E) * Matrix.reindex idN e Q +
          (Matrix.reindex idN e Q)ᵀ * (Matrix.reindex e idN (Z_dot - stateFilterD gam * E))ᵀ) := by
    rw [hZtQ]
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hneg]

private lemma isControllable_reindex {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ρ]
    (e : ι ≃ κ) {A : Matrix ι ι ℝ} {B : Matrix ι ρ ℝ} (hctrl : A.IsControllable B) :
    (A.reindex e e).IsControllable (B.reindex e (Equiv.refl ρ)) := by
  let idρ : ρ ≃ ρ := Equiv.refl ρ
  have hpow : ∀ k : ℕ,
      ((A.reindex e e) ^ k) * (B.reindex e idρ) = (A ^ k * B).reindex e idρ := by
    intro k
    induction k with
    | zero => simp [idρ]
    | succ k ih =>
      calc
        ((A.reindex e e) ^ (k + 1)) * (B.reindex e idρ)
            = (A.reindex e e) * (((A.reindex e e) ^ k) * (B.reindex e idρ)) := by
              rw [pow_succ', Matrix.mul_assoc]
        _ = (A.reindex e e) * ((A ^ k * B).reindex e idρ) := by rw [ih]
        _ = (A ^ (k + 1) * B).reindex e idρ := by
          rw [reindex_mul_reindex_mid e e idρ A (A ^ k * B), ← Matrix.mul_assoc, ← pow_succ']
  let φ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap
  have hle :
      Matrix.reachableSubmodule A B ≤
        (Matrix.reachableSubmodule (A.reindex e e) (B.reindex e idρ)).comap φ := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u₀, rfl⟩
    rw [Submodule.mem_comap, Matrix.reachableSubmodule_def]
    refine Submodule.mem_iSup_of_mem k ⟨u₀, ?_⟩
    ext i
    rw [hpow k]
    simp [φ, Matrix.mulVec, dotProduct, Matrix.reindex_apply, idρ]
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff'] at hctrl ⊢
  intro v'
  have hv : v' ∘ e ∈ Matrix.reachableSubmodule A B := hctrl (v' ∘ e)
  have hmem := hle hv
  rw [Submodule.mem_comap] at hmem
  have hφ : φ (v' ∘ e) = v' := by
    ext i
    simp [φ]
  rwa [hφ] at hmem

/-- **Theorem 1, part 1 (`\label{thm:state}`, LMI feasibility)**:
under Assumption `\ref{hyp:ctrb}` (`A.IsControllable B`), `gam ≠ 0`, `0 < T_s`, `(N : ℝ) * T_s ≤ T`,
and the stacked rank excitation condition `\eqref{eq:ZU_rank}` (`rank [Z; U] = n + 2m`), the
state-feedback data LMI `\eqref{eq:LMI_state}` is feasible. -/
theorem thm_state_feasible {n m N : ℕ}
    {T T_s lam gam : ℝ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T) (hgam : gam ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : A.IsControllable B)
    {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ζhat ζhat_dot : ℝ → Fin n ⊕ Fin m → ℝ}
    (hx : IsInputStateTrajectoryOn T A B u x)
    (hζ : IsStateFilterTrajectoryOn T lam gam u x ζhat)
    (hζ' : ∀ k : Fin N,
      HasDerivWithinAt ζhat (ζhat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    (hexc :
      (Matrix.fromRows (sampleBatch T_s N ζhat) (sampleBatch T_s N u)).rank = n + 2 * m) :
    ∃ Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ,
      isStateDataLMISol gam (sampleBatch T_s N ζhat) (sampleBatch T_s N ζhat_dot)
        (stateErrorBatch lam T_s N (x 0)) Q := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let idN : Fin N ≃ Fin N := Equiv.refl (Fin N)
  let idm : Fin m ≃ Fin m := Equiv.refl (Fin m)
  let Z := sampleBatch T_s N ζhat
  let Z_dot := sampleBatch T_s N ζhat_dot
  let U := sampleBatch T_s N u
  let E := stateErrorBatch lam T_s N (x 0)
  let F' : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := (stateFilterF A B lam).reindex e e
  let G' : Matrix (Fin (n + m)) (Fin m) ℝ := (stateFilterG gam).reindex e idm
  let Z' : Matrix (Fin (n + m)) (Fin N) ℝ := Z.reindex e idN
  let Z_tilde' : Matrix (Fin (n + m)) (Fin N) ℝ := (Z_dot - stateFilterD gam * E).reindex e idN
  have hstab : Matrix.IsContinuousStabilizable F' G' :=
    (isControllable_reindex e (lemma_ctrb_state hctrl lam hgam)).isContinuousStabilizable
  have hbatch_eq : Z_tilde' = F' * Z' + G' * U := by
    have hU : U = U.reindex idm idN := by
      ext i k
      simp [idm, idN]
    rw [hU, reindex_mul_reindex_mid e e idN, reindex_mul_reindex_mid e idm idN,
      ← reindex_add, ← stateBatch_dot_sub_eq hTs hNT hgam hx hζ hζ']
  have hexc' : IsExcitingBatch Z' U := by
    rw [isExcitingBatch_iff, rank_fromRows_reindex_left e Z U, hexc]
    ring
  obtain ⟨Q', hQ'⟩ := dePersisTesi_lmi_feasible hstab hbatch_eq hexc'
  refine ⟨Q'.reindex idN e.symm, (isStateDataLMISol_iff_reindex gam Z Z_dot E _).mpr ?_⟩
  have hQ'_id : (Q'.reindex idN e.symm).reindex idN e = Q' := by
    ext i j
    simp [idN]
  rw [hQ'_id]
  exact hQ'

/-- **Theorem 1, part 2a (`\label{thm:state}`, Hurwitz stability)**:
for any solution `Q` of the state-feedback data LMI `\eqref{eq:LMI_state}`, the controller gain
`K := stateDataGain U Z Q` renders `F + G * K` Hurwitz stable; moreover, when `0 < lam`, the
closed-loop interconnection `stateClosedLoopMatrix A B lam gam K` is Hurwitz stable. -/
theorem thm_state_hurwitz {n m N : ℕ}
    {T T_s lam gam : ℝ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T) (hgam : gam ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ζhat ζhat_dot : ℝ → Fin n ⊕ Fin m → ℝ}
    (hx : IsInputStateTrajectoryOn T A B u x)
    (hζ : IsStateFilterTrajectoryOn T lam gam u x ζhat)
    (hζ' : ∀ k : Fin N,
      HasDerivWithinAt ζhat (ζhat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    {Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ}
    (hQ : isStateDataLMISol gam (sampleBatch T_s N ζhat) (sampleBatch T_s N ζhat_dot)
      (stateErrorBatch lam T_s N (x 0)) Q) :
    (stateFilterF A B lam +
      stateFilterG gam *
        stateDataGain (sampleBatch T_s N u) (sampleBatch T_s N ζhat) Q).IsHurwitzStable ∧
      (0 < lam →
        (stateClosedLoopMatrix A B lam gam
          (stateDataGain (sampleBatch T_s N u) (sampleBatch T_s N ζhat) Q)).IsHurwitzStable) := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let idN : Fin N ≃ Fin N := Equiv.refl (Fin N)
  let idm : Fin m ≃ Fin m := Equiv.refl (Fin m)
  let Z := sampleBatch T_s N ζhat
  let Z_dot := sampleBatch T_s N ζhat_dot
  let U := sampleBatch T_s N u
  let E := stateErrorBatch lam T_s N (x 0)
  let F' : Matrix (Fin (n + m)) (Fin (n + m)) ℝ := (stateFilterF A B lam).reindex e e
  let G' : Matrix (Fin (n + m)) (Fin m) ℝ := (stateFilterG gam).reindex e idm
  let Z' : Matrix (Fin (n + m)) (Fin N) ℝ := Z.reindex e idN
  let Z_tilde' : Matrix (Fin (n + m)) (Fin N) ℝ := (Z_dot - stateFilterD gam * E).reindex e idN
  let Q' : Matrix (Fin N) (Fin (n + m)) ℝ := Q.reindex idN e
  have hbatch_eq : Z_tilde' = F' * Z' + G' * U := by
    have hU : U = U.reindex idm idN := by
      ext i k
      simp [idm, idN]
    rw [hU, reindex_mul_reindex_mid e e idN, reindex_mul_reindex_mid e idm idN,
      ← reindex_add, ← stateBatch_dot_sub_eq hTs hNT hgam hx hζ hζ']
  have hQ' : IsDePersisTesiLMISol Z' Z_tilde' Q' :=
    (isStateDataLMISol_iff_reindex gam Z Z_dot E Q).mp hQ
  obtain ⟨_, hFGK'_stable⟩ := dePersisTesi_lmi_sound hbatch_eq hQ'
  have hZQ_eq : Z' * Q' = (Z * Q).reindex e e :=
    reindex_mul_reindex_mid e idN e Z Q
  have hinv_eq : (Z' * Q')⁻¹ = ((Z * Q)⁻¹).reindex e e := by
    rw [hZQ_eq]
    have hZQ_unit : IsUnit (Z * Q).det := (Matrix.isUnit_iff_isUnit_det (Z * Q)).mp hQ.2.isUnit
    have hmul : ((Z * Q)⁻¹).reindex e e * (Z * Q).reindex e e = 1 := by
      rw [reindex_mul_reindex_mid e e e, Matrix.nonsing_inv_mul (Z * Q) hZQ_unit]
      ext i j
      simp [Matrix.one_apply]
    have hre_unit : IsUnit ((Z * Q).reindex e e).det :=
      Matrix.isUnit_det_of_left_inverse hmul
    calc
      ((Z * Q).reindex e e)⁻¹
          = 1 * ((Z * Q).reindex e e)⁻¹ := (Matrix.one_mul _).symm
      _ = (((Z * Q)⁻¹).reindex e e * (Z * Q).reindex e e) * ((Z * Q).reindex e e)⁻¹ := by
        rw [hmul]
      _ = ((Z * Q)⁻¹).reindex e e * ((Z * Q).reindex e e * ((Z * Q).reindex e e)⁻¹) := by
        rw [Matrix.mul_assoc]
      _ = ((Z * Q)⁻¹).reindex e e := by
        rw [Matrix.mul_nonsing_inv _ hre_unit, Matrix.mul_one]
  have hcl_eq :
      F' + G' * (U * Q' * (Z' * Q')⁻¹) =
        (stateFilterF A B lam + stateFilterG gam * stateDataGain U Z Q).reindex e e := by
    have hU : U = U.reindex idm idN := by
      ext i k
      simp [idm, idN]
    rw [hinv_eq, hU, reindex_mul_reindex_mid idm idN e U Q,
      reindex_mul_reindex_mid idm e e (U * Q) (Z * Q)⁻¹,
      reindex_mul_reindex_mid e idm e (stateFilterG gam) (U * Q * (Z * Q)⁻¹),
      ← reindex_add]
    rfl
  have hFGK_stable :
      (stateFilterF A B lam + stateFilterG gam * stateDataGain U Z Q).IsHurwitzStable := by
    rw [← Matrix.isHurwitzStable_reindex_iff e, ← hcl_eq]
    exact hFGK'_stable
  exact ⟨hFGK_stable, fun hlam ↦ stateClosedLoopMatrix_isHurwitzStable hlam hgam hFGK_stable⟩

/-- **Theorem 1, part 2b (`\label{thm:state}`, global exponential stability)**:
when `0 < lam` and `gam ≠ 0`, for any solution `Q` of `\eqref{eq:LMI_state}`, the origin
`(x, \hat{\zeta}_c) = 0` of the closed-loop interconnection of plant `\eqref{eq:plant_state}` and
dynamic controller `\eqref{eq:controller_state}` with `K = U Q (Z Q)⁻¹` is globally exponentially
stable regardless of the initial controller filter state `\hat{\zeta}_c(0)`. -/
theorem thm_state_globallyExpStable {n m N : ℕ}
    {T T_s lam gam : ℝ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T) (hlam : 0 < lam) (hgam : gam ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} {ζhat ζhat_dot : ℝ → Fin n ⊕ Fin m → ℝ}
    (hx : IsInputStateTrajectoryOn T A B u x)
    (hζ : IsStateFilterTrajectoryOn T lam gam u x ζhat)
    (hζ' : ∀ k : Fin N,
      HasDerivWithinAt ζhat (ζhat_dot ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s))
    {Q : Matrix (Fin N) (Fin n ⊕ Fin m) ℝ}
    (hQ : isStateDataLMISol gam (sampleBatch T_s N ζhat) (sampleBatch T_s N ζhat_dot)
      (stateErrorBatch lam T_s N (x 0)) Q) :
    IsGloballyExpStable
      (stateClosedLoopMatrix A B lam gam
        (stateDataGain (sampleBatch T_s N u) (sampleBatch T_s N ζhat) Q)) :=
  isGloballyExpStable_of_isHurwitzStable
    ((thm_state_hurwitz hTs hNT hgam hx hζ hζ' hQ).2 hlam)

end Algorithm1AndTheorem1

end Papers.arxiv_2410_24167
