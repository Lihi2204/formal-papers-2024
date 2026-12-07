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

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2409_10432.Defs
import Papers.arxiv_2409_10432.FullOrderModel

/-!
# Linear Algebra and Kahan Polarized-Energy Helpers

This module provides reusable skew-symmetric bilinear identities, Crank--Nicolson quadratic norm
preservation, and Kahan linearly implicit polarized energy conservation lemmas (for both full-order
and Galerkin-projected reduced-order discretizations) used across the Wave, Korteweg--de Vries,
and Zakharov--Kuznetsov case studies in Section 4 (`sec:num`) of Yıldız, Goyal, and Benner
(`arXiv:2409.10432v1`).

## Main declarations

- `dot_mulVec_skewSymm_add`, `dot_mulVec_skewSymm_self`, `isSymm_neg_mul_self_of_isSkewSymm`,
  `symplecticForm_sub_add`, `symplecticForm_sub_self`:
  skew-symmetric and symmetric bilinear form identities.
- `crank_nicolson_pair_norm_sq`:
  quadratic energy preservation for skew-symmetric Crank--Nicolson / implicit midpoint pairs.
- `kahanCubicEnergy`, `kahanPolarizedBracket`, `kahanProjectedPolarizedBracket`,
  `kahan_polarized_bracket_conserved`, `kahan_projected_polarized_bracket_conserved`:
  exact conservation of the Kahan polarized energy bracket for full-order and Galerkin-projected
  cubic-Hamiltonian systems.

## Source correspondence

- `num.tex` (Section 4, linearly implicit global energy-preserving
  Kahan schemes, Eq. (4.4)).
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix

noncomputable section

section BilinearAndMidpointHelpers

/-- Skew-symmetry of `D` implies `⟨x, D y⟩ + ⟨y, D x⟩ = 0`. -/
theorem dot_mulVec_skewSymm_add {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) (x y : Fin m → ℝ) :
    (∑ j, x j * (D *ᵥ y) j) + (∑ j, y j * (D *ᵥ x) j) = 0 := by
  have h1 := symplecticForm_neg_of_isSkewSymm hD x y
  simp only [symplecticForm_apply] at h1
  linarith

/-- Skew-symmetry of `D` implies `⟨x, D x⟩ = 0`. -/
theorem dot_mulVec_skewSymm_self {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) (x : Fin m → ℝ) :
    ∑ j, x j * (D *ᵥ x) j = 0 := by
  simpa only [symplecticForm_apply] using symplecticForm_self_eq_zero_of_isSkewSymm hD x

/-- Temporal midpoint averaging commutes with left matrix-vector multiplication. -/
theorem seqMuT_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin m → ℝ) (n : ℕ) :
    seqMuT (fun k ↦ M *ᵥ x k) n = M *ᵥ seqMuT x n := by
  ext i
  simp only [seqMuT_apply, mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Forward temporal difference commutes with left matrix-vector multiplication. -/
theorem seqDeltaT_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (dt : ℝ)
    (x : ℕ → Fin m → ℝ) (n : ℕ) :
    seqDeltaT dt (fun k ↦ M *ᵥ x k) n = M *ᵥ seqDeltaT dt x n := by
  ext i
  simp only [seqDeltaT_apply, mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Forward temporal difference `δₜ` and midpoint average `μₜ` commute on vector sequences. -/
theorem seqDeltaT_seqMuT_comm {m : Type*} (dt : ℝ) (x : ℕ → m → ℝ) (n : ℕ) (i : m) :
    seqDeltaT dt (seqMuT x) n i = seqMuT (seqDeltaT dt x) n i := by
  simp only [seqDeltaT_apply, seqMuT_apply]
  ring

/-- Quadratic norm conservation `‖w¹‖₂² + ‖v¹‖₂² = ‖w⁰‖₂² + ‖v⁰‖₂²` for a coupled
skew-symmetric midpoint step `w¹ - w⁰ = Δt D μ(v)`, `v¹ - v⁰ = Δt D μ(w)`. -/
theorem crank_nicolson_pair_norm_sq {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) {dt : ℝ} {w0 w1 v0 v1 : Fin m → ℝ}
    (hw : w1 - w0 = dt • (D *ᵥ ((1 / 2 : ℝ) • (v1 + v0))))
    (hv : v1 - v0 = dt • (D *ᵥ ((1 / 2 : ℝ) • (w1 + w0)))) :
    ∑ j, (w1 j ^ 2 + v1 j ^ 2) = ∑ j, (w0 j ^ 2 + v0 j ^ 2) := by
  let mw : Fin m → ℝ := (1 / 2 : ℝ) • (w1 + w0)
  let mv : Fin m → ℝ := (1 / 2 : ℝ) • (v1 + v0)
  have horth := dot_mulVec_skewSymm_add hD mw mv
  have hw_j : ∀ j, w1 j - w0 j = dt * (D *ᵥ mv) j := fun j ↦ by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw j
  have hv_j : ∀ j, v1 j - v0 j = dt * (D *ᵥ mw) j := fun j ↦ by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hv j
  have hdiff : ∑ j, ((w1 j ^ 2 + v1 j ^ 2) - (w0 j ^ 2 + v0 j ^ 2)) =
      2 * dt * ((∑ j, mw j * (D *ᵥ mv) j) + (∑ j, mv j * (D *ᵥ mw) j)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := hw_j j
    have h2 := hv_j j
    have hmw : mw j = (1 / 2 : ℝ) * (w1 j + w0 j) := rfl
    have hmv : mv j = (1 / 2 : ℝ) * (v1 j + v0 j) := rfl
    calc (w1 j ^ 2 + v1 j ^ 2) - (w0 j ^ 2 + v0 j ^ 2)
        = 2 * ((1 / 2 : ℝ) * (w1 j + w0 j)) * (w1 j - w0 j) +
            2 * ((1 / 2 : ℝ) * (v1 j + v0 j)) * (v1 j - v0 j) := by ring
      _ = 2 * dt * (mw j * (D *ᵥ mv) j + mv j * (D *ᵥ mw) j) := by
            rw [h1, h2, ← hmw, ← hmv]
            ring
  rw [horth, mul_zero, Finset.sum_sub_distrib] at hdiff
  linarith

/-- For any skew-symmetric matrix `D`, `-(D * D)` is symmetric. -/
theorem isSymm_neg_mul_self_of_isSkewSymm {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) : (-(D * D)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply]
  symm
  have hDT : ∀ a b, D b a = -D a b := fun a b ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun ((isSkewSymm_iff D).mp hD) a) b
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hDT j k, hDT k i]
  ring

/-- Difference-of-squares identity `(b - a)ᵀ M (b + a) = bᵀ M b - aᵀ M a` for symmetric `M`. -/
theorem symplecticForm_sub_add {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (a b : Fin m → ℝ) :
    symplecticForm M (b - a) (b + a) = symplecticForm M b b - symplecticForm M a a := by
  have hba := symplecticForm_eq_of_isSymm hM b a
  have hexp : symplecticForm M (b - a) (b + a) =
      symplecticForm M b b + symplecticForm M b a -
        symplecticForm M a b - symplecticForm M a a := by
    simp only [symplecticForm_apply, mulVec, dotProduct, Pi.sub_apply, Pi.add_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Expansion `(b - a)ᵀ M (b - a) = bᵀ M b - 2 aᵀ M b + aᵀ M a` for symmetric `M`. -/
theorem symplecticForm_sub_self {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsSymm) (a b : Fin m → ℝ) :
    symplecticForm M (b - a) (b - a) =
      symplecticForm M b b - 2 * symplecticForm M a b + symplecticForm M a a := by
  have hba := symplecticForm_eq_of_isSymm hM b a
  have hexp : symplecticForm M (b - a) (b - a) =
      symplecticForm M b b - symplecticForm M b a -
        symplecticForm M a b + symplecticForm M a a := by
    simp only [symplecticForm_apply, mulVec, dotProduct, Pi.sub_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

end BilinearAndMidpointHelpers

section KahanPolarizedConservation

/-- Cubic Hamiltonian `H(w) = (1 / 2) wᵀ M w - (η / 6) ∑_j w_j³` associated to Kahan's method. -/
@[expose] def kahanCubicEnergy {m : ℕ} (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * symplecticForm M w w - (η / 6) * ∑ j, w j ^ 3

theorem kahanCubicEnergy_def {m : ℕ} (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    kahanCubicEnergy η M = fun w ↦
      (1 / 2 : ℝ) * symplecticForm M w w - (η / 6) * ∑ j, w j ^ 3 :=
  rfl

@[simp]
theorem kahanCubicEnergy_apply {m : ℕ} (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) :
    kahanCubicEnergy η M w =
      (1 / 2 : ℝ) * symplecticForm M w w - (η / 6) * ∑ j, w j ^ 3 :=
  rfl

/-- Polarized two-step Kahan energy bracket `aᵀ M a + 2 aᵀ M b - η ∑_j a_j² b_j`. -/
@[expose] def kahanPolarizedBracket {m : ℕ} (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Fin m → ℝ) : ℝ :=
  symplecticForm M a a + 2 * symplecticForm M a b - η * ∑ j, a j ^ 2 * b j

theorem kahanPolarizedBracket_def {m : ℕ} (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    kahanPolarizedBracket η M = fun a b ↦
      symplecticForm M a a + 2 * symplecticForm M a b - η * ∑ j, a j ^ 2 * b j :=
  rfl

@[simp]
theorem kahanPolarizedBracket_apply {m : ℕ} (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : Fin m → ℝ) :
    kahanPolarizedBracket η M a b =
      symplecticForm M a a + 2 * symplecticForm M a b - η * ∑ j, a j ^ 2 * b j :=
  rfl

/-- Galerkin-projected polarized two-step Kahan energy bracket
`aᵀ M a + 2 aᵀ M b - η ∑_j (V a)_j² (V b)_j`. -/
@[expose] def kahanProjectedPolarizedBracket {N r : ℕ} (η : ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (a b : Fin r → ℝ) : ℝ :=
  symplecticForm M a a + 2 * symplecticForm M a b -
    η * ∑ j, (V *ᵥ a) j ^ 2 * (V *ᵥ b) j

theorem kahanProjectedPolarizedBracket_def {N r : ℕ} (η : ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) :
    kahanProjectedPolarizedBracket η M V = fun a b ↦
      symplecticForm M a a + 2 * symplecticForm M a b -
        η * ∑ j, (V *ᵥ a) j ^ 2 * (V *ᵥ b) j :=
  rfl

@[simp]
theorem kahanProjectedPolarizedBracket_apply {N r : ℕ} (η : ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (a b : Fin r → ℝ) :
    kahanProjectedPolarizedBracket η M V a b =
      symplecticForm M a a + 2 * symplecticForm M a b -
        η * ∑ j, (V *ᵥ a) j ^ 2 * (V *ᵥ b) j :=
  rfl

private theorem transpose_mulVec_dot {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ)
    (w : Fin N → ℝ) (v : Fin r → ℝ) :
    ∑ i, (Vᵀ *ᵥ w) i * v i = ∑ j, w j * (V *ᵥ v) j := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem kahan_proj_step_eq {N r : ℕ} {D M : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin N) (Fin r) ℝ} {dt η : ℝ} (hdt : dt ≠ 0) {a b : Fin r → ℝ}
    (hstep : seqDeltaT dt (fun k ↦ if k = 0 then a else b) 0 +
      (η / 2) • (D *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ a) j * (V *ᵥ b) j)) -
      (D *ᵥ (M *ᵥ seqMuT (fun k ↦ if k = 0 then a else b) 0)) = 0) :
    b - a = (dt / 2) •
      (D *ᵥ (M *ᵥ (b + a) - η • (Vᵀ *ᵥ fun j ↦ (V *ᵥ a) j * (V *ᵥ b) j))) := by
  ext j
  have hj := congrFun hstep j
  simp only [seqDeltaT_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj
  have hM : M *ᵥ seqMuT (fun k ↦ if k = 0 then a else b) 0 = (1 / 2 : ℝ) • (M *ᵥ (b + a)) := by
    ext i
    simp only [seqMuT_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, mulVec,
      dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hD : (D *ᵥ (M *ᵥ (b + a) - η • (Vᵀ *ᵥ fun i ↦ (V *ᵥ a) i * (V *ᵥ b) i))) j =
      (D *ᵥ (M *ᵥ (b + a))) j - η * (D *ᵥ (Vᵀ *ᵥ fun i ↦ (V *ᵥ a) i * (V *ᵥ b) i)) j := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    rfl
  rw [hM, Matrix.mulVec_smul] at hj
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hD]
  field_simp [hdt] at hj ⊢
  linarith

private theorem kahan_proj_step_orth {N r : ℕ} {D M : Matrix (Fin r) (Fin r) ℝ}
    (hD : IsSkewSymm D) (hM : M.IsSymm) (V : Matrix (Fin N) (Fin r) ℝ)
    {dt η : ℝ} (hdt : dt ≠ 0) {a b : Fin r → ℝ}
    (hstep : seqDeltaT dt (fun k ↦ if k = 0 then a else b) 0 +
      (η / 2) • (D *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ a) j * (V *ᵥ b) j)) -
      (D *ᵥ (M *ᵥ seqMuT (fun k ↦ if k = 0 then a else b) 0)) = 0) :
    symplecticForm M b b - symplecticForm M a a =
      η * ∑ j, (V *ᵥ a) j * (V *ᵥ b) j * ((V *ᵥ b) j - (V *ᵥ a) j) := by
  have hd := kahan_proj_step_eq hdt hstep
  let Q : Fin r → ℝ := M *ᵥ (b + a) - η • (Vᵀ *ᵥ fun j ↦ (V *ᵥ a) j * (V *ᵥ b) j)
  have horth : ∑ i, Q i * (b - a) i = 0 := by
    have hmul : ∑ i, Q i * (b - a) i = (dt / 2) * ∑ i, Q i * (D *ᵥ Q) i := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : (b - a) i = (dt / 2) * (D *ᵥ Q) i := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hd i
      rw [hdi]
      ring
    rw [hmul, dot_mulVec_skewSymm_self hD Q, mul_zero]
  have hadj := transpose_mulVec_dot V (fun j ↦ (V *ᵥ a) j * (V *ᵥ b) j) (b - a)
  have hVsub : ∀ j, (V *ᵥ (b - a)) j = (V *ᵥ b) j - (V *ᵥ a) j := fun j ↦
    congrFun (Matrix.mulVec_sub V b a) j
  have hQ : ∑ i, Q i * (b - a) i =
      symplecticForm M (b - a) (b + a) -
        η * ∑ j, (V *ᵥ a) j * (V *ᵥ b) j * ((V *ᵥ b) j - (V *ᵥ a) j) := by
    have hlin : ∑ i, Q i * (b - a) i =
        symplecticForm M (b - a) (b + a) -
          η * ∑ i, (Vᵀ *ᵥ fun j ↦ (V *ᵥ a) j * (V *ᵥ b) j) i * (b - a) i := by
      simp only [Q, symplecticForm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlin, hadj]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hVsub j]
  rw [symplecticForm_sub_add hM a b] at hQ
  linarith

/-- Conservation of the Galerkin-projected polarized Kahan bracket across consecutive time steps
for any skew-symmetric `D`, symmetric `M`, and projection matrix `V`. -/
theorem kahan_projected_polarized_bracket_conserved {N r : ℕ}
    {D M : Matrix (Fin r) (Fin r) ℝ} (hD : IsSkewSymm D) (hM : M.IsSymm)
    (V : Matrix (Fin N) (Fin r) ℝ) {dt η : ℝ} (hdt : dt ≠ 0) {u : ℕ → Fin r → ℝ} {n : ℕ}
    (hu0 : seqDeltaT dt u n +
      (η / 2) • (D *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ u n) j * (V *ᵥ u (n + 1)) j)) -
      (D *ᵥ (M *ᵥ seqMuT u n)) = 0)
    (hu1 : seqDeltaT dt u (n + 1) +
      (η / 2) • (D *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ u (n + 1)) j * (V *ᵥ u (n + 2)) j)) -
      (D *ᵥ (M *ᵥ seqMuT u (n + 1))) = 0) :
    kahanProjectedPolarizedBracket η M V (u (n + 1)) (u (n + 2)) =
      kahanProjectedPolarizedBracket η M V (u n) (u (n + 1)) := by
  have hstep_if : ∀ {k},
      seqDeltaT dt u k +
        (η / 2) • (D *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ u k) j * (V *ᵥ u (k + 1)) j)) -
        (D *ᵥ (M *ᵥ seqMuT u k)) = 0 →
      seqDeltaT dt (fun m ↦ if m = 0 then u k else u (k + 1)) 0 +
        (η / 2) • (D *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ u k) j * (V *ᵥ u (k + 1)) j)) -
        (D *ᵥ (M *ᵥ seqMuT (fun m ↦ if m = 0 then u k else u (k + 1)) 0)) = 0 := by
    intro k hk
    have hmu_eq : seqMuT (fun m ↦ if m = 0 then u k else u (k + 1)) 0 = seqMuT u k := by
      ext j
      simp [seqMuT_apply]
    rw [hmu_eq]
    ext i
    simpa only [seqDeltaT_apply, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using congrFun hk i
  have horth0 := kahan_proj_step_orth hD hM V hdt (hstep_if hu0)
  have horth1 := kahan_proj_step_orth hD hM V hdt (hstep_if hu1)
  have horth0_sixth :
      (1 / 6 : ℝ) * (symplecticForm M (u (n + 1)) (u (n + 1)) - symplecticForm M (u n) (u n)) =
        (η / 6) * ∑ j, (V *ᵥ u n) j * (V *ᵥ u (n + 1)) j * ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) := by
    calc (1 / 6 : ℝ) * (symplecticForm M (u (n + 1)) (u (n + 1)) - symplecticForm M (u n) (u n))
        = (1 / 6 : ℝ) * (η * ∑ j, (V *ᵥ u n) j * (V *ᵥ u (n + 1)) j *
            ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j)) := by rw [horth0]
      _ = (η / 6) * ∑ j, (V *ᵥ u n) j * (V *ᵥ u (n + 1)) j *
            ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) := by ring
  have hsymm : kahanProjectedPolarizedBracket η M V (u (n + 1)) (u n) =
      kahanProjectedPolarizedBracket η M V (u n) (u (n + 1)) := by
    simp only [kahanProjectedPolarizedBracket_apply,
      symplecticForm_eq_of_isSymm hM (u (n + 1)) (u n)]
    have hcub : ∑ j, (V *ᵥ u (n + 1)) j ^ 2 * (V *ᵥ u n) j -
        ∑ j, (V *ᵥ u n) j ^ 2 * (V *ᵥ u (n + 1)) j =
        ∑ j, (V *ᵥ u n) j * (V *ᵥ u (n + 1)) j *
          ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith [horth0, congrArg (η * ·) hcub]
  have hexp : ∀ k (horth : symplecticForm M (u (k + 1)) (u (k + 1)) -
        symplecticForm M (u k) (u k) =
          η * ∑ j, (V *ᵥ u k) j * (V *ᵥ u (k + 1)) j *
            ((V *ᵥ u (k + 1)) j - (V *ᵥ u k) j)),
      (1 / 6 : ℝ) * kahanProjectedPolarizedBracket η M V (u k) (u (k + 1)) =
        ((1 / 2 : ℝ) * symplecticForm M (u k) (u k) - (η / 6) * ∑ j, (V *ᵥ u k) j ^ 3) -
          (1 / 6 : ℝ) * symplecticForm M (u (k + 1) - u k) (u (k + 1) - u k) +
          (η / 6) * ∑ j, (V *ᵥ u k) j * ((V *ᵥ u (k + 1)) j - (V *ᵥ u k) j) ^ 2 := by
    intro k horth
    have hsub := symplecticForm_sub_self hM (u k) (u (k + 1))
    have hcub : ∑ j, (V *ᵥ u k) j ^ 2 * (V *ᵥ u (k + 1)) j +
        ∑ j, (V *ᵥ u k) j * ((V *ᵥ u (k + 1)) j - (V *ᵥ u k) j) ^ 2 =
        ∑ j, (V *ᵥ u k) j ^ 3 +
          ∑ j, (V *ᵥ u k) j * (V *ᵥ u (k + 1)) j * ((V *ᵥ u (k + 1)) j - (V *ᵥ u k) j) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp only [kahanProjectedPolarizedBracket_apply]
    linarith [hsub, horth, congrArg ((η / 6) * ·) hcub]
  have hexp0 := hexp n horth0
  have hexp1 :
      (1 / 6 : ℝ) * kahanProjectedPolarizedBracket η M V (u (n + 1)) (u (n + 2)) =
        ((1 / 2 : ℝ) * symplecticForm M (u (n + 1)) (u (n + 1)) -
            (η / 6) * ∑ j, (V *ᵥ u (n + 1)) j ^ 3) -
          (1 / 6 : ℝ) * symplecticForm M (u (n + 2) - u (n + 1)) (u (n + 2) - u (n + 1)) +
          (η / 6) * ∑ j, (V *ᵥ u (n + 1)) j * ((V *ᵥ u (n + 2)) j - (V *ᵥ u (n + 1)) j) ^ 2 :=
    hexp (n + 1) horth1
  have hdiff_H :
      ((1 / 2 : ℝ) * symplecticForm M (u (n + 1)) (u (n + 1)) -
          (η / 6) * ∑ j, (V *ᵥ u (n + 1)) j ^ 3) -
        ((1 / 2 : ℝ) * symplecticForm M (u n) (u n) - (η / 6) * ∑ j, (V *ᵥ u n) j ^ 3) =
      -(η / 6) * ∑ j, ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) ^ 3 := by
    have hcub : ∑ j, ((V *ᵥ u (n + 1)) j ^ 3 - (V *ᵥ u n) j ^ 3) =
        3 * ∑ j, (V *ᵥ u n) j * (V *ᵥ u (n + 1)) j * ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) +
          ∑ j, ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) ^ 3 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc ((1 / 2 : ℝ) * symplecticForm M (u (n + 1)) (u (n + 1)) -
            (η / 6) * ∑ j, (V *ᵥ u (n + 1)) j ^ 3) -
          ((1 / 2 : ℝ) * symplecticForm M (u n) (u n) - (η / 6) * ∑ j, (V *ᵥ u n) j ^ 3)
        = 3 * ((1 / 6 : ℝ) * (symplecticForm M (u (n + 1)) (u (n + 1)) -
            symplecticForm M (u n) (u n))) -
          (η / 6) * ∑ j, ((V *ᵥ u (n + 1)) j ^ 3 - (V *ᵥ u n) j ^ 3) := by
          rw [Finset.sum_sub_distrib]
          ring
      _ = -(η / 6) * ∑ j, ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) ^ 3 := by
          rw [horth0_sixth, hcub]
          ring
  let d1 : Fin r → ℝ := u (n + 2) - u (n + 1)
  let d0 : Fin r → ℝ := u (n + 1) - u n
  have hd0 := kahan_proj_step_eq hdt (hstep_if hu0)
  have hd1 := kahan_proj_step_eq hdt (hstep_if hu1)
  let R : Fin r → ℝ := M *ᵥ (d1 + d0) -
    η • (Vᵀ *ᵥ fun j ↦ (V *ᵥ u (n + 1)) j * ((V *ᵥ d1) j + (V *ᵥ d0) j))
  have hd2 : d1 - d0 = (dt / 2) • (D *ᵥ R) := by
    have hsum_vec : d1 + d0 = (u (n + 2) + u (n + 1)) - (u (n + 1) + u n) := by
      ext i
      simp only [d1, d0, Pi.add_apply, Pi.sub_apply]
      ring
    have hVsum : ∀ k, (V *ᵥ u (n + 2)) k - (V *ᵥ u n) k = (V *ᵥ d1) k + (V *ᵥ d0) k := fun k ↦ by
      have h1 := congrFun (Matrix.mulVec_sub V (u (n + 2)) (u (n + 1))) k
      have h0 := congrFun (Matrix.mulVec_sub V (u (n + 1)) (u n)) k
      simp only [d1, d0, Pi.sub_apply] at h1 h0 ⊢
      linarith
    have hquad_vec :
        (fun k ↦ (V *ᵥ u (n + 1)) k * ((V *ᵥ d1) k + (V *ᵥ d0) k)) =
          (fun k ↦ (V *ᵥ u (n + 1)) k * (V *ᵥ u (n + 2)) k) -
            (fun k ↦ (V *ᵥ u n) k * (V *ᵥ u (n + 1)) k) := by
      ext k
      simp only [Pi.sub_apply]
      rw [← hVsum k]
      ring
    have hR_vec : R =
        (M *ᵥ (u (n + 2) + u (n + 1)) -
          η • (Vᵀ *ᵥ fun k ↦ (V *ᵥ u (n + 1)) k * (V *ᵥ u (n + 2)) k)) -
        (M *ᵥ (u (n + 1) + u n) -
          η • (Vᵀ *ᵥ fun k ↦ (V *ᵥ u n) k * (V *ᵥ u (n + 1)) k)) := by
      simp only [R, hsum_vec, hquad_vec, Matrix.mulVec_sub, smul_sub]
      abel
    ext j
    have ha := congrFun hd1 j
    have hb := congrFun hd0 j
    have hR : (D *ᵥ R) j =
        (D *ᵥ (M *ᵥ (u (n + 2) + u (n + 1)) -
          η • (Vᵀ *ᵥ fun i ↦ (V *ᵥ u (n + 1)) i * (V *ᵥ u (n + 2)) i))) j -
          (D *ᵥ (M *ᵥ (u (n + 1) + u n) -
            η • (Vᵀ *ᵥ fun i ↦ (V *ᵥ u n) i * (V *ᵥ u (n + 1)) i))) j := by
      rw [hR_vec, Matrix.mulVec_sub]
      rfl
    simp only [d1, d0, Nat.add_assoc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb, hR]
    ring
  have horthR : ∑ i, R i * (d1 - d0) i = 0 := by
    have hmul : ∑ i, R i * (d1 - d0) i = (dt / 2) * ∑ i, R i * (D *ᵥ R) i := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdi : (d1 - d0) i = (dt / 2) * (D *ᵥ R) i := by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hd2 i
      rw [hdi]
      ring
    rw [hmul, dot_mulVec_skewSymm_self hD R, mul_zero]
  have hadjR := transpose_mulVec_dot V
    (fun j ↦ (V *ᵥ u (n + 1)) j * ((V *ᵥ d1) j + (V *ᵥ d0) j)) (d1 - d0)
  have hVd_sub : ∀ j, (V *ᵥ (d1 - d0)) j = (V *ᵥ d1) j - (V *ᵥ d0) j := fun j ↦
    congrFun (Matrix.mulVec_sub V d1 d0) j
  have hR_exp : ∑ i, R i * (d1 - d0) i =
      symplecticForm M d1 d1 - symplecticForm M d0 d0 -
        η * ((∑ j, (V *ᵥ u (n + 1)) j * (V *ᵥ d1) j ^ 2) -
          (∑ j, (V *ᵥ u (n + 1)) j * (V *ᵥ d0) j ^ 2)) := by
    have hlin : ∑ i, R i * (d1 - d0) i =
        symplecticForm M (d1 - d0) (d1 + d0) -
          η * ∑ i, (Vᵀ *ᵥ fun j ↦ (V *ᵥ u (n + 1)) j * ((V *ᵥ d1) j + (V *ᵥ d0) j)) i *
            (d1 - d0) i := by
      simp only [R, symplecticForm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum_quad :
        (∑ j, (V *ᵥ u (n + 1)) j * ((V *ᵥ d1) j + (V *ᵥ d0) j) * (V *ᵥ (d1 - d0)) j) =
          (∑ j, (V *ᵥ u (n + 1)) j * (V *ᵥ d1) j ^ 2) -
            (∑ j, (V *ᵥ u (n + 1)) j * (V *ᵥ d0) j ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hVd_sub j]
      ring
    rw [hlin, hadjR, hsum_quad, symplecticForm_sub_add hM d0 d1]
  have hVd0 : ∀ j, (V *ᵥ d0) j = (V *ᵥ u (n + 1)) j - (V *ᵥ u n) j := fun j ↦
    congrFun (Matrix.mulVec_sub V (u (n + 1)) (u n)) j
  have hVd1 : ∀ j, (V *ᵥ d1) j = (V *ᵥ u (n + 2)) j - (V *ᵥ u (n + 1)) j := fun j ↦
    congrFun (Matrix.mulVec_sub V (u (n + 2)) (u (n + 1))) j
  have hshift_cub : (η / 6) * ∑ j, (V *ᵥ u (n + 1)) j * (V *ᵥ d0) j ^ 2 =
      (η / 6) * ∑ j, (V *ᵥ u n) j * (V *ᵥ d0) j ^ 2 + (η / 6) * ∑ j, (V *ᵥ d0) j ^ 3 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hVd0 j]
    ring
  have hsymp_d0 : symplecticForm M (u (n + 1) - u n) (u (n + 1) - u n) =
      symplecticForm M d0 d0 := rfl
  have hsymp_d1 : symplecticForm M (u (n + 2) - u (n + 1)) (u (n + 2) - u (n + 1)) =
      symplecticForm M d1 d1 := rfl
  have hsum_d0_sq : (∑ j, (V *ᵥ u n) j * ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) ^ 2) =
      ∑ j, (V *ᵥ u n) j * (V *ᵥ d0) j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hVd0 j]
  have hsum_d1_sq : (∑ j, (V *ᵥ u (n + 1)) j * ((V *ᵥ u (n + 2)) j - (V *ᵥ u (n + 1)) j) ^ 2) =
      ∑ j, (V *ᵥ u (n + 1)) j * (V *ᵥ d1) j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hVd1 j]
  have hsum_d0_cub : (∑ j, ((V *ᵥ u (n + 1)) j - (V *ᵥ u n) j) ^ 3) =
      ∑ j, (V *ᵥ d0) j ^ 3 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hVd0 j]
  rw [hsymp_d0, hsum_d0_sq] at hexp0
  rw [hsymp_d1, hsum_d1_sq] at hexp1
  rw [hsum_d0_cub] at hdiff_H
  linarith [hsymm, hexp0, hexp1, hdiff_H, horthR, hR_exp, hshift_cub]

/-- Conservation of the full-order polarized Kahan bracket across consecutive time steps
for any skew-symmetric `D` and symmetric `M`. -/
theorem kahan_polarized_bracket_conserved {m : ℕ} {D M : Matrix (Fin m) (Fin m) ℝ}
    (hD : IsSkewSymm D) (hM : M.IsSymm) {dt η : ℝ} (hdt : dt ≠ 0) {u : ℕ → Fin m → ℝ}
    {n : ℕ}
    (hu0 : seqDeltaT dt u n + (η / 2) • (D *ᵥ fun j ↦ u n j * u (n + 1) j) -
      (D *ᵥ (M *ᵥ seqMuT u n)) = 0)
    (hu1 : seqDeltaT dt u (n + 1) + (η / 2) • (D *ᵥ fun j ↦ u (n + 1) j * u (n + 2) j) -
      (D *ᵥ (M *ᵥ seqMuT u (n + 1))) = 0) :
    kahanPolarizedBracket η M (u (n + 1)) (u (n + 2)) =
      kahanPolarizedBracket η M (u n) (u (n + 1)) := by
  have hproj := kahan_projected_polarized_bracket_conserved hD hM
    (1 : Matrix (Fin m) (Fin m) ℝ) hdt
    (by simpa only [Matrix.transpose_one, Matrix.one_mulVec] using hu0)
    (by simpa only [Matrix.transpose_one, Matrix.one_mulVec] using hu1)
  simpa only [kahanProjectedPolarizedBracket_apply, kahanPolarizedBracket_apply,
    Matrix.one_mulVec] using hproj

end KahanPolarizedConservation

end

end Papers.arxiv_2409_10432

end
