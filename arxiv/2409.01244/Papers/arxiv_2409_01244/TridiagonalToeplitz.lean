module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Bakrani, Narcicegi Kiran, Deniz
   Eroglu, Tiago Pereira, "Cycle-Star Motifs: Network Response to Link Modifications",
   arXiv:2409.01244 (v1), https://arxiv.org/abs/2409.01244, DOI:
   https://doi.org/10.1007/s00332-024-10034-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2409_01244.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Symmetric Tridiagonal Toeplitz Matrices and Secular Auxiliary Functions

Determinants, explicit inverses, invertibility criteria, and boundary-entry combinations for the
symmetric tridiagonal Toeplitz matrix `Q_k(λ)` and the auxiliary functions `ξ(δ, λ)` and `ψ(w̄, λ)`
from `arXiv:2409.01244v1` (`main.tex`, Sections 5.1 and 5.2.1),
under standard Lean axioms.

## Main declarations
- `tridiagQ`, `tridiagQ_apply`, `isSymm_tridiagQ`, `cycleLaplacian_sub_smul_one_succ_apply`,
  `cycleLaplacian_sub_smul_one_zero_zero`, `cycleLaplacian_sub_smul_one_zero_succ`,
  `cycleLaplacian_sub_smul_one_succ_zero`.
- `thetaTrig`, `thetaTrig_pos`, `thetaTrig_lt_pi`, `sin_thetaTrig_pos`, `cos_thetaTrig`,
  `two_mul_one_sub_cos_thetaTrig`, `thetaTrig_alpha`, `lam_eq_alpha_iff_thetaTrig_eq`, `thetaHyp`,
  `thetaHyp_four`, `thetaHyp_nonneg`, `cosh_thetaHyp`, `two_mul_one_add_cosh_thetaHyp`,
  `thetaHyp_pos`, `sinh_thetaHyp_pos`.
- `det_tridiagQ_zero`, `det_tridiagQ_one`, `det_tridiagQ_add_two`, `det_tridiagQ_of_lt_four`,
  `tridiagRTrig`, `inv_tridiagQ_of_lt_four`, `det_tridiagQ_of_four_lt`, `det_tridiagQ_four`,
  `tridiagRHyp`, `tridiagRFour`, `isUnit_tridiagQ_of_four_le`, `inv_tridiagQ_of_four_lt`,
  `inv_tridiagQ_four`, `isUnit_tridiagQ_of_nonpos`, `isUnit_tridiagQ_iff`,
  `isUnit_tridiagQ_pred_iff`.
- `xiFn`, `psiFn`, `psiFn_unitCutset`, `cos_mul_thetaTrig_div_two_ne_zero`, `xiFn_of_lt_four`,
  `xiFn_four`, `xiFn_of_four_lt`, `psiFn_of_lt_four`, `psiFn_four_of_even`, `psiFn_four_of_odd`,
  `psiFn_of_four_lt_of_even`, `psiFn_of_four_lt_of_odd`.

## Source correspondence
- §5.1 (Definition 7(ii), Eq. 5.3, Lemmas 8–10, Eqs. 5.5–5.6): `tridiagQ`, `thetaTrig`, `thetaHyp`,
  `tridiagRTrig`, `tridiagRHyp`, `tridiagRFour`, and invertibility characterization against `alpha`.
- §5.2.1 & §5.2.2 (Eqs. 5.10–5.12, Eq. 5.17, Lemma 15): block relation between `cycleLaplacian` and
  `-tridiagQ`, definitions of `xiFn` and `psiFn`, closed-form evaluations, and `psiFn_unitCutset`.

## Source notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01244

open Finset Matrix

/-! ### 1. Tridiagonal Toeplitz Matrix `Q_k(λ)` and Angle Parametrizations (Definition 7(ii)) -/
section TridiagAndAngles

/-- Symmetric `k × k` tridiagonal Toeplitz matrix with diagonal `λ - 2` and off-diagonal `1`. -/
def tridiagQ (k : ℕ) (lam : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then lam - 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
lemma tridiagQ_def (k : ℕ) (lam : ℝ) : tridiagQ k lam = Matrix.of fun i j ↦
    if i = j then lam - 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := rfl
@[simp, grind =] theorem tridiagQ_apply (k : ℕ) (lam : ℝ) (i j : Fin k) : tridiagQ k lam i j =
    if i = j then lam - 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := rfl
theorem isSymm_tridiagQ (k : ℕ) (lam : ℝ) : (tridiagQ k lam).IsSymm := by
  ext i j; simp only [transpose_apply, tridiagQ_apply, eq_comm, or_comm]

theorem cycleLaplacian_sub_smul_one_zero_zero {n : ℕ} (hn : 3 ≤ n) (lam : ℝ) :
    (cycleLaplacian n - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      2 - lam := by simp [cycleLaplacian_diag hn]
private lemma eq_one_add_mod {n a x : ℕ} (hx : x < n) :
    a = (1 + x) % n ↔ (x + 1 = n ∧ a = 0) ∨ (x + 1 ≠ n ∧ a = x + 1) := by
  by_cases h : x + 1 = n
  · rw [add_comm 1 x, h, Nat.mod_self]; simp
  · rw [add_comm 1 x, Nat.mod_eq_of_lt (by omega)]; simp [h]

theorem cycleLaplacian_sub_smul_one_zero_succ {n : ℕ} (hn : 3 ≤ n) (lam : ℝ) (i : Fin (n - 1)) :
    (cycleLaplacian n - lam • (1 : Matrix (Fin n) (Fin n) ℝ))
      ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ = if i.1 = 0 ∨ i.1 = n - 2 then -1 else 0 := by
  match n, hn with
  | m + 3, _ =>
    have hne : (⟨0, by omega⟩ : Fin (m + 3)) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦
      Nat.succ_ne_zero i.1 (congrArg Fin.val h).symm
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, sub_zero,
      cycleLaplacian_apply_of_ne hne]
    have hi : i.1 < m + 2 := i.isLt
    have hadj : ((⟨0, by omega⟩ : Fin (m + 3)) - ⟨i.1 + 1, by omega⟩ = 1 ∨
        (⟨i.1 + 1, by omega⟩ : Fin (m + 3)) - ⟨0, by omega⟩ = 1) ↔
        i.1 = 0 ∨ i.1 = m + 3 - 2 := by
      simp only [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one',
        Nat.mod_eq_of_lt (by omega : 1 < m + 3), eq_one_add_mod (by omega : i.1 + 1 < m + 3)]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ .inr (by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
          (fun h2 ↦ .inl (by omega)),
        fun h ↦ h.elim (fun h0 ↦ .inr (by omega)) (fun hm ↦ .inl (.inl ⟨by omega, trivial⟩))⟩
    simp only [SimpleGraph.cycleGraph_adj, hadj]

theorem cycleLaplacian_sub_smul_one_succ_zero {n : ℕ} (hn : 3 ≤ n) (lam : ℝ) (i : Fin (n - 1)) :
    (cycleLaplacian n - lam • (1 : Matrix (Fin n) (Fin n) ℝ))
      ⟨i.1 + 1, by omega⟩ ⟨0, by omega⟩ = if i.1 = 0 ∨ i.1 = n - 2 then -1 else 0 := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦
    Nat.succ_ne_zero i.1 (congrArg Fin.val h).symm
  rw [← cycleLaplacian_sub_smul_one_zero_succ hn lam i, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, Matrix.one_apply_ne hne.symm,
    cycleLaplacian_apply_of_ne hne, cycleLaplacian_apply_of_ne hne.symm]
  simp only [SimpleGraph.adj_comm]

/-- Principal `(n - 1) × (n - 1)` submatrix of `cycleLaplacian n - λ I` on `1, …, n - 1`. -/
theorem cycleLaplacian_sub_smul_one_succ_apply {n : ℕ} (hn : 3 ≤ n) (lam : ℝ) (i j : Fin (n - 1)) :
    (cycleLaplacian n - lam • (1 : Matrix (Fin n) (Fin n) ℝ))
      ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = -tridiagQ (n - 1) lam i j := by
  match n, hn with
  | m + 3, _ =>
    by_cases hij : i = j
    · subst hij; simp [cycleLaplacian_diag (by omega : 3 ≤ m + 3)]
    · have hne : (⟨i.1 + 1, by omega⟩ : Fin (m + 3)) ≠ ⟨j.1 + 1, by omega⟩ := fun h ↦
        hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero, sub_zero,
        cycleLaplacian_apply_of_ne hne, tridiagQ_apply]
      have hi := i.isLt; have hj := j.isLt
      have hadj : ((⟨i.1 + 1, by omega⟩ : Fin (m + 3)) - ⟨j.1 + 1, by omega⟩ = 1 ∨
          (⟨j.1 + 1, by omega⟩ : Fin (m + 3)) - ⟨i.1 + 1, by omega⟩ = 1) ↔
          i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
        simp only [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
        rw [eq_one_add_mod (by omega), eq_one_add_mod (by omega)]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ .inr (by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega))
            (fun h2 ↦ .inl (by rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)),
          fun h ↦ h.elim (fun h1 ↦ .inr (.inr ⟨by omega, by omega⟩))
            (fun h2 ↦ .inl (.inr ⟨by omega, by omega⟩))⟩
      simp only [SimpleGraph.cycleGraph_adj, hadj, hij, ↓reduceIte]; split_ifs <;> ring

/-- Trigonometric angle map `θ(λ) = π - arccos((λ - 2) / 2)` and hyperbolic map `arcosh`. -/
noncomputable def thetaTrig (lam : ℝ) : ℝ := Real.pi - Real.arccos ((lam - 2) / 2)
lemma thetaTrig_def (lam : ℝ) : thetaTrig lam = Real.pi - Real.arccos ((lam - 2) / 2) := rfl
theorem thetaTrig_eq_arccos (lam : ℝ) : thetaTrig lam = Real.arccos (1 - lam / 2) := by
  rw [thetaTrig_def, ← Real.arccos_neg]; congr 1; ring
theorem thetaTrig_nonneg (lam : ℝ) : 0 ≤ thetaTrig lam :=
  thetaTrig_eq_arccos lam ▸ Real.arccos_nonneg _
theorem thetaTrig_le_pi (lam : ℝ) : thetaTrig lam ≤ Real.pi :=
  thetaTrig_eq_arccos lam ▸ Real.arccos_le_pi _
theorem thetaTrig_pos {lam : ℝ} (h0 : 0 < lam) : 0 < thetaTrig lam :=
  thetaTrig_eq_arccos lam ▸ Real.arccos_pos.mpr (by linarith)
theorem thetaTrig_lt_pi {lam : ℝ} (h4 : lam < 4) : thetaTrig lam < Real.pi :=
  thetaTrig_eq_arccos lam ▸ Real.arccos_lt_pi.mpr (by linarith)
theorem sin_thetaTrig_pos {lam : ℝ} (h0 : 0 < lam) (h4 : lam < 4) : 0 < Real.sin (thetaTrig lam) :=
  Real.sin_pos_of_pos_of_lt_pi (thetaTrig_pos h0) (thetaTrig_lt_pi h4)
theorem cos_thetaTrig {lam : ℝ} (h0 : 0 ≤ lam) (h4 : lam ≤ 4) :
    Real.cos (thetaTrig lam) = 1 - lam / 2 :=
  thetaTrig_eq_arccos lam ▸ Real.cos_arccos (by linarith) (by linarith)
theorem two_mul_one_sub_cos_thetaTrig {lam : ℝ} (h0 : 0 ≤ lam) (h4 : lam ≤ 4) :
    2 * (1 - Real.cos (thetaTrig lam)) = lam := by rw [cos_thetaTrig h0 h4]; ring
theorem thetaTrig_alpha {n l : ℕ} (hn : n ≠ 0) (hl : l ≤ n) :
    thetaTrig (alpha n l) = (l : ℝ) * Real.pi / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [thetaTrig_eq_arccos, alpha_def, show 1 - 2 * (1 - Real.cos ((l : ℝ) * Real.pi / (n : ℝ))) / 2
      = Real.cos ((l : ℝ) * Real.pi / (n : ℝ)) by ring]
  exact Real.arccos_cos (by positivity)
    ((div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos, (Nat.cast_le (α := ℝ)).mpr hl]))
theorem lam_eq_alpha_iff_thetaTrig_eq {n l : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h4 : lam ≤ 4)
    (hn : n ≠ 0) (hl : l ≤ n) : lam = alpha n l ↔ thetaTrig lam = (l : ℝ) * Real.pi / (n : ℝ) :=
  ⟨fun h ↦ h ▸ thetaTrig_alpha hn hl,
    fun h ↦ by rw [← two_mul_one_sub_cos_thetaTrig h0 h4, h, alpha_def]⟩
/-- Hyperbolic angle parametrization `θ(λ) = arcosh((λ - 2) / 2)` for `λ ≥ 4`. -/
noncomputable def thetaHyp (lam : ℝ) : ℝ := Real.arcosh ((lam - 2) / 2)
lemma thetaHyp_def (lam : ℝ) : thetaHyp lam = Real.arcosh ((lam - 2) / 2) := rfl
@[simp] theorem thetaHyp_four : thetaHyp 4 = 0 := by
  rw [thetaHyp_def, show (4 - 2 : ℝ) / 2 = 1 by norm_num, Real.arcosh_zero]
theorem thetaHyp_nonneg {lam : ℝ} (h4 : 4 ≤ lam) : 0 ≤ thetaHyp lam :=
  Real.arcosh_nonneg (by linarith)
theorem cosh_thetaHyp {lam : ℝ} (h4 : 4 ≤ lam) : Real.cosh (thetaHyp lam) = (lam - 2) / 2 :=
  Real.cosh_arcosh (by linarith)
theorem two_mul_one_add_cosh_thetaHyp {lam : ℝ} (h4 : 4 ≤ lam) :
    2 * (1 + Real.cosh (thetaHyp lam)) = lam := by rw [cosh_thetaHyp h4]; ring
theorem thetaHyp_pos {lam : ℝ} (h4 : 4 < lam) : 0 < thetaHyp lam := Real.arcosh_pos (by linarith)
theorem sinh_thetaHyp_pos {lam : ℝ} (h4 : 4 < lam) : 0 < Real.sinh (thetaHyp lam) :=
  Real.sinh_pos_iff.mpr (thetaHyp_pos h4)
end TridiagAndAngles

/-! ### 2. Determinant Recurrence, Explicit Inverses, and Invertibility (Lemmas 8, 9, and 10) -/
section DetAndInverse

theorem det_tridiagQ_zero (lam : ℝ) : (tridiagQ 0 lam).det = 1 := Matrix.det_isEmpty
theorem det_tridiagQ_one (lam : ℝ) : (tridiagQ 1 lam).det = lam - 2 := by
  rw [Matrix.det_unique]; simp
private lemma succAbove_one_succ {k : ℕ} (j : Fin k) :
    (Fin.succ (0 : Fin (k + 1))).succAbove j.succ = j.succ.succ := by
  ext; simp [Fin.succAbove, Fin.lt_def]

/-- Three-term determinant recurrence for `tridiagQ`. -/
theorem det_tridiagQ_add_two (k : ℕ) (lam : ℝ) :
    (tridiagQ (k + 2) lam).det =
      (lam - 2) * (tridiagQ (k + 1) lam).det - (tridiagQ k lam).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsub0 : (tridiagQ (k + 2) lam).submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
      tridiagQ (k + 1) lam := by
    ext i j; simp only [submatrix_apply, Fin.succAbove_zero, tridiagQ_apply, Fin.succ_inj,
      Fin.val_succ]; split_ifs <;> first | rfl | exact False.elim (by omega)
  let M1 := (tridiagQ (k + 2) lam).submatrix Fin.succ (Fin.succ (0 : Fin (k + 1))).succAbove
  have hM1_det : M1.det = (tridiagQ k lam).det := by
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h00 : M1 0 0 = 1 := by simp [M1, Fin.succAbove, tridiagQ_apply]
    have h0s : ∀ i : Fin k, M1 i.succ 0 = 0 := fun i ↦ by
      simp [M1, Fin.succAbove, tridiagQ_apply, Fin.ext_iff]
    have hM1_sub : M1ᵀ.submatrix Fin.succ Fin.succ = (tridiagQ k lam)ᵀ := by
      ext i j; simp only [M1, submatrix_apply, transpose_apply, succAbove_one_succ, tridiagQ_apply,
        Fin.succ_inj, Fin.val_succ]; split_ifs <;> first | rfl | exact False.elim (by omega)
    simp only [transpose_apply, Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero, hM1_sub,
      Matrix.det_transpose, h0s, mul_zero, zero_mul, sum_const_zero, add_zero]
  have hrest : ∀ j : Fin k, tridiagQ (k + 2) lam 0 j.succ.succ = 0 := fun j ↦ by
    simp [tridiagQ_apply, Fin.ext_iff]
  simp only [Fin.val_zero, pow_zero, one_mul, show tridiagQ (k + 2) lam 0 0 = lam - 2 by simp,
    hsub0, Fin.val_succ, zero_add, pow_one,
    show tridiagQ (k + 2) lam 0 (Fin.succ 0) = 1 by simp [tridiagQ_apply], mul_one,
    show (tridiagQ (k + 2) lam).submatrix Fin.succ (Fin.succ 0).succAbove = M1 from rfl,
    hM1_det, hrest, mul_zero, zero_mul, sum_const_zero, add_zero]; ring

/-- Determinant formula for `tridiagQ k λ` in the oscillatory regime `0 < λ < 4`. -/
theorem det_tridiagQ_of_lt_four : ∀ (k : ℕ) {lam : ℝ}, 0 < lam → lam < 4 →
    (tridiagQ k lam).det =
      (-1 : ℝ) ^ k * Real.sin (((k + 1 : ℕ) : ℝ) * thetaTrig lam) / Real.sin (thetaTrig lam)
  | 0, _, h0, h4 => by simp [(sin_thetaTrig_pos h0 h4).ne']
  | 1, lam, h0, h4 => by
    have hsin : Real.sin (thetaTrig lam) ≠ 0 := (sin_thetaTrig_pos h0 h4).ne'
    rw [det_tridiagQ_one, Nat.cast_add, Nat.cast_one,
      show (1 + 1 : ℝ) * thetaTrig lam = 2 * thetaTrig lam by ring, Real.sin_two_mul]
    field_simp [hsin]; linarith [cos_thetaTrig h0.le h4.le]
  | k + 2, lam, h0, h4 => by
    rw [det_tridiagQ_add_two, det_tridiagQ_of_lt_four (k + 1) h0 h4,
      det_tridiagQ_of_lt_four k h0 h4]
    set θ := thetaTrig lam; have hsin : Real.sin θ ≠ 0 := (sin_thetaTrig_pos h0 h4).ne'
    have hlam : lam - 2 = -2 * Real.cos θ := by linarith [cos_thetaTrig h0.le h4.le]
    have htrig : Real.sin (((k + 2 + 1 : ℕ) : ℝ) * θ) =
        2 * Real.cos θ * Real.sin (((k + 1 + 1 : ℕ) : ℝ) * θ) -
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
      rw [show (((k + 2 + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
        show (((k + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring
    rw [hlam, htrig, pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]; field_simp [hsin]

private lemma tridiagQ_mul_eq_one {k : ℕ} {lam D : ℝ} {R : Matrix (Fin k) (Fin k) ℝ} (hD : D ≠ 0)
    (N : ℤ → Fin k → ℝ) (hR : ∀ i j : Fin k, R i j = N (i.1 : ℤ) j / D)
    (h_left : ∀ j : Fin k, N (-1) j = 0) (h_right : ∀ j : Fin k, N (k : ℤ) j = 0)
    (h_rec : ∀ i j : Fin k, (lam - 2) * N (i.1 : ℤ) j + N ((i.1 : ℤ) - 1) j +
      N ((i.1 : ℤ) + 1) j = if i = j then D else 0) : tridiagQ k lam * R = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsplit : ∀ l : Fin k, tridiagQ k lam i l * R l j =
      (if l = i then (lam - 2) * R l j else 0) + (if l.1 + 1 = i.1 then R l j else 0) +
        (if i.1 + 1 = l.1 then R l j else 0) := fun l ↦ by
    simp only [tridiagQ_apply, Fin.ext_iff]; split_ifs <;> first | exact False.elim (by omega) |
      ring
  simp_rw [hsplit, sum_add_distrib]
  have hs0 : (∑ l : Fin k, if l = i then (lam - 2) * R l j else 0) =
      (lam - 2) * (N (i.1 : ℤ) j / D) := by simp [hR]
  have hsL : (∑ l : Fin k, if l.1 + 1 = i.1 then R l j else 0) = N ((i.1 : ℤ) - 1) j / D := by
    by_cases hi0 : i.1 = 0
    · simp [hi0, h_left]
    · let p : Fin k := ⟨i.1 - 1, by omega⟩
      rw [sum_eq_single p (fun l _ hlp ↦ ite_eq_right_iff.mpr fun h ↦
        (hlp (Fin.ext (by dsimp [p]; omega))).elim) (fun h ↦ (h (mem_univ p)).elim)]
      simp [show p.1 + 1 = i.1 by dsimp [p]; omega, hR,
        show (p.1 : ℤ) = (i.1 : ℤ) - 1 by dsimp [p]; omega]
  have hsR : (∑ l : Fin k, if i.1 + 1 = l.1 then R l j else 0) = N ((i.1 : ℤ) + 1) j / D := by
    by_cases hik : i.1 + 1 < k
    · let r : Fin k := ⟨i.1 + 1, hik⟩
      rw [sum_eq_single r (fun l _ hlr ↦ ite_eq_right_iff.mpr fun h ↦
        (hlr (Fin.ext h.symm)).elim) (fun h ↦ (h (mem_univ r)).elim)]; simp [r, hR]
    · rw [show (i.1 : ℤ) + 1 = (k : ℤ) by omega, h_right, zero_div]
      exact sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun h ↦ by have := l.isLt; omega
  rw [hs0, hsL, hsR, show (lam - 2) * (N (i.1 : ℤ) j / D) + N ((i.1 : ℤ) - 1) j / D +
      N ((i.1 : ℤ) + 1) j / D =
    ((lam - 2) * N (i.1 : ℤ) j + N ((i.1 : ℤ) - 1) j + N ((i.1 : ℤ) + 1) j) / D by ring, h_rec i j]
  split_ifs <;> simp [hD]
private lemma isUnit_and_inv_of_mul_eq_one {k : ℕ} {A R : Matrix (Fin k) (Fin k) ℝ}
    (h : A * R = 1) : IsUnit A ∧ A⁻¹ = R :=
  ⟨(isUnit_iff_isUnit_det A).mpr (isUnit_iff_exists_inv.mpr ⟨R.det, by rw [← det_mul, h, det_one]⟩),
    Matrix.inv_eq_right_inv h⟩
private lemma abs_sub_pm_one_add (g : ℝ → ℝ) (a : ℝ) {x : ℝ} (hx : 1 ≤ x ∨ x ≤ -1) :
    g (a - |x - 1|) + g (a - |x + 1|) = g (a - |x| - 1) + g (a - |x| + 1) := by
  rcases hx with h | h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      show a - (x - 1) = a - x + 1 by ring, show a - (x + 1) = a - x - 1 by ring, add_comm]
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      show a - -(x - 1) = a - -x - 1 by ring, show a - -(x + 1) = a - -x + 1 by ring]
private lemma even_kernel_three_term {k : ℕ} {g : ℝ → ℝ} {c sgn : ℝ}
    (heven : ∀ x, g (-x) = g x) (h3 : ∀ A, c * g A + sgn * (g (A - 1) + g (A + 1)) = 0) :
    let K : ℤ → Fin k → ℝ := fun r j ↦
      g ((k + 1 : ℝ) - |(r : ℝ) - (j.1 : ℝ)|) - g ((k : ℝ) - 1 - (r : ℝ) - (j.1 : ℝ))
    (∀ j : Fin k, K (-1) j = 0) ∧ (∀ j : Fin k, K (k : ℤ) j = 0) ∧
      (∀ i j : Fin k, c * K (i.1 : ℤ) j + sgn * (K ((i.1 : ℤ) - 1) j + K ((i.1 : ℤ) + 1) j) =
        if i = j then c * g (k + 1 : ℝ) + 2 * sgn * g (k : ℝ) else 0) := by
  intro K; refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have habs : |((-1 : ℝ) - (j.1 : ℝ))| = (j.1 : ℝ) + 1 := by
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j.1])]; ring
    dsimp only [K]; rw [Int.cast_neg, Int.cast_one, habs,
      show (k + 1 : ℝ) - ((j.1 : ℝ) + 1) = (k : ℝ) - 1 - -1 - (j.1 : ℝ) by ring, sub_self]
  · have habs : |((k : ℝ) - (j.1 : ℝ))| = (k : ℝ) - (j.1 : ℝ) :=
      abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr j.isLt.le])
    dsimp only [K]; rw [Int.cast_natCast, habs,
      show (k : ℝ) - 1 - (k : ℝ) - (j.1 : ℝ) = -((k + 1 : ℝ) - ((k : ℝ) - (j.1 : ℝ))) by ring,
      heven, sub_self]
  · dsimp only [K]; simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hB : c * g ((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) +
        sgn * (g ((k : ℝ) - 1 - ((i.1 : ℝ) - 1) - (j.1 : ℝ)) +
          g ((k : ℝ) - 1 - ((i.1 : ℝ) + 1) - (j.1 : ℝ))) = 0 := by
      rw [show (k : ℝ) - 1 - ((i.1 : ℝ) - 1) - (j.1 : ℝ) =
            ((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) + 1 by ring,
        show (k : ℝ) - 1 - ((i.1 : ℝ) + 1) - (j.1 : ℝ) =
            ((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) - 1 by ring]
      linear_combination h3 ((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ))
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [sub_self, abs_zero, sub_zero, show (i.1 : ℝ) - 1 - (i.1 : ℝ) = -1 by ring,
        show (i.1 : ℝ) + 1 - (i.1 : ℝ) = 1 by ring, abs_neg, abs_one,
        show (k + 1 : ℝ) - 1 = (k : ℝ) by ring]; linear_combination -hB
    · simp only [hij, ↓reduceIte]
      have hx : 1 ≤ (i.1 : ℝ) - (j.1 : ℝ) ∨ (i.1 : ℝ) - (j.1 : ℝ) ≤ -1 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact .inr (by linarith [show (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) from mod_cast h])
        · exact .inl (by linarith [show (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) from mod_cast h])
      have hpm := abs_sub_pm_one_add g (k + 1 : ℝ) hx
      rw [show (i.1 : ℝ) - (j.1 : ℝ) - 1 = (i.1 : ℝ) - 1 - (j.1 : ℝ) by ring,
        show (i.1 : ℝ) - (j.1 : ℝ) + 1 = (i.1 : ℝ) + 1 - (j.1 : ℝ) by ring] at hpm
      linear_combination sgn * hpm + h3 ((k + 1 : ℝ) - |(i.1 : ℝ) - (j.1 : ℝ)|) - hB

/-- Explicit inverse matrix formula `tridiagRTrig k θ` and invertibility for `0 < λ < 4`. -/
noncomputable def tridiagRTrig (k : ℕ) (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (Real.cos (((k + 1 : ℝ) - |(i.1 : ℝ) - (j.1 : ℝ)|) * θ) -
    Real.cos (((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) * θ)) /
    (2 * Real.sin θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ))
@[simp, grind =] theorem tridiagRTrig_apply (k : ℕ) (θ : ℝ) (i j : Fin k) :
    tridiagRTrig k θ i j = (Real.cos (((k + 1 : ℝ) - |(i.1 : ℝ) - (j.1 : ℝ)|) * θ) -
      Real.cos (((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) * θ)) /
      (2 * Real.sin θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := rfl
private lemma sin_succ_mul_ne_zero_of_ne_div {k : ℕ} {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi)
    (hne : ∀ l, 1 ≤ l → l ≤ k → θ ≠ (l : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)) :
    Real.sin (((k + 1 : ℕ) : ℝ) * θ) ≠ 0 := fun hsin ↦ by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi_pos := Real.pi_pos; have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℤ) < m := by
    exact_mod_cast (mul_pos_iff_of_pos_right hpi_pos).mp (by nlinarith : 0 < (m : ℝ) * Real.pi)
  have hm_lt : m < (k : ℤ) + 1 := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by nlinarith : (m : ℝ) * Real.pi < ((k + 1 : ℕ) : ℝ) * Real.pi) hpi_pos.le
  refine hne m.toNat (by omega) (by omega) ?_
  rw [eq_div_iff hk_pos.ne', show ((m.toNat : ℕ) : ℝ) = (m : ℝ) from
    mod_cast Int.toNat_of_nonneg (by omega)]; linarith
theorem inv_tridiagQ_of_lt_four (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h4 : lam < 4)
    (hθ : ∀ l, 1 ≤ l → l ≤ k → thetaTrig lam ≠ (l : ℝ) * Real.pi / ((k + 1 : ℕ) : ℝ)) :
    IsUnit (tridiagQ k lam) ∧ (tridiagQ k lam)⁻¹ = tridiagRTrig k (thetaTrig lam) := by
  set θ := thetaTrig lam
  have hden : 2 * Real.sin θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (sin_thetaTrig_pos h0 h4).ne')
      (sin_succ_mul_ne_zero_of_ne_div (thetaTrig_pos h0) (thetaTrig_lt_pi h4) hθ)
  have hlam : lam - 2 = -2 * Real.cos θ := by linarith [cos_thetaTrig h0.le h4.le]
  obtain ⟨hL, hR', hrec⟩ := even_kernel_three_term (k := k) (g := fun t ↦ Real.cos (t * θ))
    (c := -2 * Real.cos θ) (sgn := 1) (fun x ↦ by rw [neg_mul, Real.cos_neg]) (fun A ↦ by
      rw [show (A - 1) * θ = A * θ - θ by ring, show (A + 1) * θ = A * θ + θ by ring,
        Real.cos_sub, Real.cos_add]; ring)
  set K : ℤ → Fin k → ℝ := fun r j ↦ Real.cos (((k + 1 : ℝ) - |(r : ℝ) - (j.1 : ℝ)|) * θ) -
    Real.cos (((k : ℝ) - 1 - (r : ℝ) - (j.1 : ℝ)) * θ)
  have hD_eq : -2 * Real.cos θ * Real.cos ((k + 1 : ℝ) * θ) + 2 * 1 * Real.cos ((k : ℝ) * θ) =
      2 * Real.sin θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
    rw [show (k : ℝ) * θ = (((k + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
      show (k + 1 : ℝ) * θ = (((k + 1 : ℕ) : ℝ) * θ) by push_cast; ring]
    linarith [Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ, Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ]
  refine isUnit_and_inv_of_mul_eq_one (tridiagQ_mul_eq_one hden K (fun i j ↦ by simp [K]) hL hR'
    fun i j ↦ ?_); rw [hlam, ← hD_eq]; linear_combination hrec i j

/-- Determinant formulas for `tridiagQ k λ` when `λ > 4` and at `λ = 4`. -/
theorem det_tridiagQ_of_four_lt : ∀ (k : ℕ) {lam : ℝ}, 4 < lam →
    (tridiagQ k lam).det =
      Real.sinh (((k + 1 : ℕ) : ℝ) * thetaHyp lam) / Real.sinh (thetaHyp lam)
  | 0, _, h4 => by simp [(sinh_thetaHyp_pos h4).ne']
  | 1, lam, h4 => by
    have hsinh : Real.sinh (thetaHyp lam) ≠ 0 := (sinh_thetaHyp_pos h4).ne'
    rw [det_tridiagQ_one, Nat.cast_add, Nat.cast_one,
      show (1 + 1 : ℝ) * thetaHyp lam = thetaHyp lam + thetaHyp lam by ring, Real.sinh_add]
    field_simp [hsinh]; linarith [cosh_thetaHyp h4.le]
  | k + 2, lam, h4 => by
    rw [det_tridiagQ_add_two, det_tridiagQ_of_four_lt (k + 1) h4, det_tridiagQ_of_four_lt k h4]
    set θ := thetaHyp lam; have hsinh : Real.sinh θ ≠ 0 := (sinh_thetaHyp_pos h4).ne'
    have hlam : lam - 2 = 2 * Real.cosh θ := by linarith [cosh_thetaHyp h4.le]
    have hhyp : Real.sinh (((k + 2 + 1 : ℕ) : ℝ) * θ) =
        2 * Real.cosh θ * Real.sinh (((k + 1 + 1 : ℕ) : ℝ) * θ) -
          Real.sinh (((k + 1 : ℕ) : ℝ) * θ) := by
      rw [show (((k + 2 + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
        show (((k + 1 : ℕ) : ℝ) * θ) = (((k + 1 + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
        Real.sinh_add, Real.sinh_sub]; ring
    rw [hlam, hhyp]; field_simp [hsinh]
theorem det_tridiagQ_four : ∀ k : ℕ, (tridiagQ k 4).det = (k + 1 : ℝ)
  | 0 => by simp
  | 1 => by simp; norm_num
  | k + 2 => by
    rw [det_tridiagQ_add_two, det_tridiagQ_four (k + 1), det_tridiagQ_four k]; push_cast; ring

/-- Explicit inverse matrix formulas `tridiagRHyp k θ` (`λ > 4`) and `tridiagRFour k` (`λ = 4`). -/
noncomputable def tridiagRHyp (k : ℕ) (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1) *
    (Real.cosh (((k + 1 : ℝ) - |(i.1 : ℝ) - (j.1 : ℝ)|) * θ) -
      Real.cosh (((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) * θ)) /
    (2 * Real.sinh θ * Real.sinh (((k + 1 : ℕ) : ℝ) * θ))
@[simp, grind =] theorem tridiagRHyp_apply (k : ℕ) (θ : ℝ) (i j : Fin k) :
    tridiagRHyp k θ i j = (-1 : ℝ) ^ (i.1 + j.1) *
      (Real.cosh (((k + 1 : ℝ) - |(i.1 : ℝ) - (j.1 : ℝ)|) * θ) -
        Real.cosh (((k : ℝ) - 1 - (i.1 : ℝ) - (j.1 : ℝ)) * θ)) /
      (2 * Real.sinh θ * Real.sinh (((k + 1 : ℕ) : ℝ) * θ)) := rfl
/-- Explicit inverse matrix `R = Q_k(4)⁻¹` at the threshold `λ = 4`. -/
noncomputable def tridiagRFour (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (-1 : ℝ) ^ (i.1 + j.1) *
    ((min (i.1 + 1) (j.1 + 1) : ℝ) * ((k + 1 - max (i.1 + 1) (j.1 + 1) : ℕ) : ℝ)) / (k + 1 : ℝ)
@[simp, grind =] theorem tridiagRFour_apply (k : ℕ) (i j : Fin k) :
    tridiagRFour k i j = (-1 : ℝ) ^ (i.1 + j.1) *
      ((min (i.1 + 1) (j.1 + 1) : ℝ) * ((k + 1 - max (i.1 + 1) (j.1 + 1) : ℕ) : ℝ)) /
      (k + 1 : ℝ) := rfl
private lemma zpow_neg_one_shift (a b : ℕ) :
    ((-1 : ℝ) ^ ((a : ℤ) - 1 + (b : ℤ)) = -((-1 : ℝ) ^ ((a : ℤ) + (b : ℤ)))) ∧
      ((-1 : ℝ) ^ ((a : ℤ) + 1 + (b : ℤ)) = -((-1 : ℝ) ^ ((a : ℤ) + (b : ℤ)))) ∧
      ((-1 : ℝ) ^ ((a : ℤ) + (a : ℤ)) = 1) := by
  have h1 : (-1 : ℝ) ^ ((a : ℤ) - 1 + (b : ℤ)) * (-1 : ℝ) = (-1 : ℝ) ^ ((a : ℤ) + (b : ℤ)) := by
    rw [← zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), show (a : ℤ) - 1 + b + 1 = a + b by ring]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [show (a : ℤ) + 1 + b = (a + b) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  · rw [show (a : ℤ) + a = ((2 * a : ℕ) : ℤ) by omega, zpow_natCast, pow_mul, neg_one_sq, one_pow]
theorem inv_tridiagQ_of_four_lt (k : ℕ) {lam : ℝ} (h4 : 4 < lam) :
    (tridiagQ k lam)⁻¹ = tridiagRHyp k (thetaHyp lam) := by
  set θ := thetaHyp lam; have hθ : 0 < θ := thetaHyp_pos h4
  have hden : 2 * Real.sinh θ * Real.sinh (((k + 1 : ℕ) : ℝ) * θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (sinh_thetaHyp_pos h4).ne')
      (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hlam : lam - 2 = 2 * Real.cosh θ := by linarith [cosh_thetaHyp h4.le]
  obtain ⟨hL, hR', hrec⟩ := even_kernel_three_term (k := k) (g := fun t ↦ Real.cosh (t * θ))
    (c := 2 * Real.cosh θ) (sgn := -1) (fun x ↦ by rw [neg_mul, Real.cosh_neg]) (fun A ↦ by
      rw [show (A - 1) * θ = A * θ - θ by ring, show (A + 1) * θ = A * θ + θ by ring,
        Real.cosh_sub, Real.cosh_add]; ring)
  set K : ℤ → Fin k → ℝ := fun r j ↦ Real.cosh (((k + 1 : ℝ) - |(r : ℝ) - (j.1 : ℝ)|) * θ) -
    Real.cosh (((k : ℝ) - 1 - (r : ℝ) - (j.1 : ℝ)) * θ)
  have hD_eq : 2 * Real.cosh θ * Real.cosh ((k + 1 : ℝ) * θ) + 2 * -1 * Real.cosh ((k : ℝ) * θ) =
      2 * Real.sinh θ * Real.sinh (((k + 1 : ℕ) : ℝ) * θ) := by
    rw [show (k : ℝ) * θ = (((k + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
      show (k + 1 : ℝ) * θ = (((k + 1 : ℕ) : ℝ) * θ) by push_cast; ring]
    linarith [Real.cosh_add (((k + 1 : ℕ) : ℝ) * θ) θ, Real.cosh_sub (((k + 1 : ℕ) : ℝ) * θ) θ]
  refine (isUnit_and_inv_of_mul_eq_one (tridiagQ_mul_eq_one hden
    (fun r j ↦ (-1 : ℝ) ^ (r + (j.1 : ℤ)) * K r j)
    (fun i j ↦ by
      simp only [tridiagRHyp_apply, K, Int.cast_natCast]
      rw [show ((i.1 : ℤ) + (j.1 : ℤ)) = ((i.1 + j.1 : ℕ) : ℤ) by omega, zpow_natCast])
    (fun j ↦ by simp [K, hL j]) (fun j ↦ by simp [K, hR' j]) (fun i j ↦ ?_))).2
  obtain ⟨hs1, hs2, _⟩ := zpow_neg_one_shift i.1 j.1
  rw [hlam, hs1, hs2]; have hrec_ij := hrec i j
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte] at hrec_ij ⊢
    rw [(zpow_neg_one_shift i.1 i.1).2.2, ← hD_eq]; linear_combination hrec_ij
  · simp only [hij, ↓reduceIte] at hrec_ij ⊢
    linear_combination ((-1 : ℝ) ^ ((i.1 : ℤ) + (j.1 : ℤ))) * hrec_ij
theorem inv_tridiagQ_four (k : ℕ) : (tridiagQ k 4)⁻¹ = tridiagRFour k := by
  have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  let N : ℤ → Fin k → ℝ := fun r j ↦ (-1 : ℝ) ^ (r + (j.1 : ℤ)) *
    (((min (r + 1) ((j.1 : ℤ) + 1) : ℤ) : ℝ) *
      (((k : ℤ) + 1 - max (r + 1) ((j.1 : ℤ) + 1) : ℤ) : ℝ))
  refine (isUnit_and_inv_of_mul_eq_one (tridiagQ_mul_eq_one hk_ne N
    (fun i j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (fun i j ↦ ?_))).2
  · simp only [N, tridiagRFour_apply]
    have hmin : ((min ((i.1 : ℤ) + 1) ((j.1 : ℤ) + 1) : ℤ) : ℝ) =
        (min (i.1 + 1) (j.1 + 1) : ℝ) := by exact_mod_cast rfl
    have hmax : (((k : ℤ) + 1 - max ((i.1 : ℤ) + 1) ((j.1 : ℤ) + 1) : ℤ) : ℝ) =
        ((k + 1 - max (i.1 + 1) (j.1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show ((k : ℤ) + 1 - max ((i.1 : ℤ) + 1) ((j.1 : ℤ) + 1)) =
        ((k + 1 - max (i.1 + 1) (j.1 + 1) : ℕ) : ℤ) by have := i.isLt; have := j.isLt; omega)
    rw [show ((i.1 : ℤ) + (j.1 : ℤ)) = ((i.1 + j.1 : ℕ) : ℤ) by omega, zpow_natCast, hmin, hmax]
  · dsimp only [N]; rw [min_eq_left (by omega : (-1 : ℤ) + 1 ≤ (j.1 : ℤ) + 1)]; simp
  · dsimp only [N]; rw [max_eq_left (by have := j.isLt; omega : (j.1 : ℤ) + 1 ≤ (k : ℤ) + 1)]; simp
  · simp only [N, show (4 : ℝ) - 2 = 2 by norm_num]
    obtain ⟨hs1, hs2, _⟩ := zpow_neg_one_shift i.1 j.1
    rw [hs1, hs2, show (i.1 : ℤ) - 1 + 1 = (i.1 : ℤ) by ring,
      show (i.1 : ℤ) + 1 + 1 = (i.1 : ℤ) + 2 by ring]
    set I : ℤ := (i.1 : ℤ); set J : ℤ := (j.1 : ℤ)
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · have hIJ : I + 2 ≤ J + 1 := by dsimp [I, J]; omega
      simp only [show i ≠ j from fun h ↦ hij.ne (congrArg Fin.val h), ↓reduceIte,
        min_eq_left (by omega : I + 1 ≤ J + 1), max_eq_right (by omega : I + 1 ≤ J + 1),
        min_eq_left (by omega : I ≤ J + 1), max_eq_right (by omega : I ≤ J + 1),
        min_eq_left hIJ, max_eq_right hIJ]; push_cast; ring
    · obtain rfl := Fin.ext hij; dsimp only [I, J]
      simp only [↓reduceIte, (zpow_neg_one_shift i.1 i.1).2.2, min_self, max_self,
        min_eq_left (by omega : (i.1 : ℤ) ≤ (i.1 : ℤ) + 1),
        max_eq_right (by omega : (i.1 : ℤ) ≤ (i.1 : ℤ) + 1),
        min_eq_right (by omega : (i.1 : ℤ) + 1 ≤ (i.1 : ℤ) + 2),
        max_eq_left (by omega : (i.1 : ℤ) + 1 ≤ (i.1 : ℤ) + 2)]; push_cast; ring
    · have hJI : J + 1 ≤ I := by dsimp [I, J]; omega
      simp only [show i ≠ j from fun h ↦ hij.ne' (congrArg Fin.val h), ↓reduceIte,
        min_eq_right (by omega : J + 1 ≤ I + 1), max_eq_left (by omega : J + 1 ≤ I + 1),
        min_eq_right hJI, max_eq_left hJI,
        min_eq_right (by omega : J + 1 ≤ I + 2), max_eq_left (by omega : J + 1 ≤ I + 2)]
      push_cast; ring

/-- `tridiagQ k λ` is invertible for all `λ ≥ 4` and all `λ ≤ 0`, and iff `λ ≠ α_l` globally. -/
theorem isUnit_tridiagQ_of_four_le (k : ℕ) {lam : ℝ} (h4 : 4 ≤ lam) : IsUnit (tridiagQ k lam) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rcases eq_or_lt_of_le h4 with rfl | hlt
  · rw [det_tridiagQ_four]; positivity
  · rw [det_tridiagQ_of_four_lt k hlt]
    exact div_ne_zero (Real.sinh_pos_iff.mpr (by have := thetaHyp_pos hlt; positivity)).ne'
      (sinh_thetaHyp_pos hlt).ne'
private lemma neg_one_pow_mul_det_tridiagQ_ge {lam : ℝ} (hlam : lam ≤ 0) :
    ∀ k : ℕ, (k + 1 : ℝ) ≤ (-1 : ℝ) ^ k * (tridiagQ k lam).det ∧
      (-1 : ℝ) ^ k * (tridiagQ k lam).det + 1 ≤ (-1 : ℝ) ^ (k + 1) * (tridiagQ (k + 1) lam).det
  | 0 => by simp; linarith
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := neg_one_pow_mul_det_tridiagQ_ge hlam k
    refine ⟨by push_cast; linarith, ?_⟩
    rw [show (-1 : ℝ) ^ (k + 2) * (tridiagQ (k + 2) lam).det =
        (2 - lam) * ((-1 : ℝ) ^ (k + 1) * (tridiagQ (k + 1) lam).det) -
          (-1 : ℝ) ^ k * (tridiagQ k lam).det by
      rw [det_tridiagQ_add_two, pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]; ring]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
theorem isUnit_tridiagQ_of_nonpos (k : ℕ) {lam : ℝ} (hlam : lam ≤ 0) : IsUnit (tridiagQ k lam) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro h0
  have hge := (neg_one_pow_mul_det_tridiagQ_ge hlam k).1
  rw [h0, mul_zero] at hge; linarith [show (0 : ℝ) < (k + 1 : ℝ) by positivity]
theorem isUnit_tridiagQ_iff (k : ℕ) (lam : ℝ) :
    IsUnit (tridiagQ k lam) ↔ ∀ l, 1 ≤ l → l ≤ k → lam ≠ alpha (k + 1) l := by
  rcases le_or_gt lam 0 with hle0 | hgt0
  · exact ⟨fun _ l hl1 hlk ↦ by linarith [alpha_pos (by omega : 0 < l) (by omega : l ≤ k + 1)],
      fun _ ↦ isUnit_tridiagQ_of_nonpos k hle0⟩
  rcases le_or_gt 4 lam with hge4 | hlt4
  · refine ⟨fun _ l _ hlk ↦ ?_, fun _ ↦ isUnit_tridiagQ_of_four_le k hge4⟩
    linarith [alpha_lt_four (by omega : 0 < k + 1) (by omega : l < k + 1)]
  refine ⟨fun hu l hl1 hlk heq ↦ ?_, fun hall ↦ ?_⟩
  · have hdet : (tridiagQ k lam).det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu)
    rw [det_tridiagQ_of_lt_four k hgt0 hlt4, heq, thetaTrig_alpha (by omega) (by omega),
      mul_div_cancel₀ _ (by positivity)] at hdet; simp [Real.sin_nat_mul_pi] at hdet
  · refine (inv_tridiagQ_of_lt_four k hgt0 hlt4 fun l hl1 hlk hθ ↦ hall l hl1 hlk ?_).1
    exact (lam_eq_alpha_iff_thetaTrig_eq hgt0.le hlt4.le (by omega) (by omega)).mpr hθ
theorem isUnit_tridiagQ_pred_iff {n : ℕ} (hn : 3 ≤ n) (lam : ℝ) :
    IsUnit (tridiagQ (n - 1) lam) ↔ ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l := by
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using isUnit_tridiagQ_iff (n - 1) lam

end DetAndInverse

/-! ### 3. Auxiliary Functions `ξ(δ, λ)` and `ψ(w̄, λ)` and Closed Forms (Lemma 15) -/
section XiAndPsi

/-- Boundary-corner secular function `ξ(δ, λ)` and cutset-weighted secular function `ψ(w̄, λ)`. -/
noncomputable def xiFn (n : ℕ) (delta lam : ℝ) : ℝ :=
  if h : 2 ≤ n then
    let R := (tridiagQ (n - 1) lam)⁻¹; let first : Fin (n - 1) := ⟨0, by omega⟩
    let last : Fin (n - 1) := ⟨n - 2, by omega⟩
    2 - lam + delta + (R first first + R first last + R last first + R last last) else 0
lemma xiFn_def (n : ℕ) (delta lam : ℝ) :
    xiFn n delta lam = if h : 2 ≤ n then
      let R := (tridiagQ (n - 1) lam)⁻¹; let first : Fin (n - 1) := ⟨0, by omega⟩
      let last : Fin (n - 1) := ⟨n - 2, by omega⟩
      2 - lam + delta + (R first first + R first last + R last first + R last last) else 0 := rfl
private lemma xiFn_of_two_le {n : ℕ} (hn : 2 ≤ n) (delta lam : ℝ) :
    xiFn n delta lam = 2 - lam + delta +
      (((tridiagQ (n - 1) lam)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ +
          (tridiagQ (n - 1) lam)⁻¹ ⟨0, by omega⟩ ⟨n - 2, by omega⟩) +
        ((tridiagQ (n - 1) lam)⁻¹ ⟨n - 2, by omega⟩ ⟨0, by omega⟩ +
          (tridiagQ (n - 1) lam)⁻¹ ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩)) := by
  simp only [xiFn_def, hn, ↓reduceDIte]; ring

/-- Cutset-weighted boundary resolvent combination `ψ(w̄, λ)`. -/
noncomputable def psiFn {n : ℕ} (wVec : Fin n → ℝ) (lam : ℝ) : ℝ :=
  if h : 2 ≤ n then
    let R := (tridiagQ (n - 1) lam)⁻¹; let first : Fin (n - 1) := ⟨0, by omega⟩
    let last : Fin (n - 1) := ⟨n - 2, by omega⟩
    wVec ⟨0, by omega⟩ - ∑ i : Fin (n - 1), wVec ⟨i.1 + 1, by omega⟩ * (R i first + R i last)
  else 0
lemma psiFn_def {n : ℕ} (wVec : Fin n → ℝ) (lam : ℝ) :
    psiFn wVec lam = if h : 2 ≤ n then
      let R := (tridiagQ (n - 1) lam)⁻¹; let first : Fin (n - 1) := ⟨0, by omega⟩
      let last : Fin (n - 1) := ⟨n - 2, by omega⟩
      wVec ⟨0, by omega⟩ - ∑ i : Fin (n - 1), wVec ⟨i.1 + 1, by omega⟩ * (R i first + R i last)
    else 0 := rfl
@[simp] theorem psiFn_unitCutset {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    psiFn (unitCutset n) lam = 1 := by simp [psiFn_def, hn]

private lemma psiFn_eq_sum_of_row_ends {n : ℕ} (hn : 3 ≤ n) (wVec : Fin n → ℝ) (lam : ℝ)
    (f : ℕ → ℝ) (hf0 : f 0 = 1) (hrow : ∀ i : Fin (n - 1),
      (tridiagQ (n - 1) lam)⁻¹ i ⟨0, by omega⟩ +
        (tridiagQ (n - 1) lam)⁻¹ i ⟨n - 2, by omega⟩ = -f (i.1 + 1)) :
    psiFn wVec lam = ∑ i : Fin n, wVec i * f i.1 := by
  match n, hn with
  | m + 3, _ =>
    simp only [psiFn_def, show 2 ≤ m + 3 by omega, ↓reduceDIte]
    have hsum : ∑ i : Fin (m + 2), wVec ⟨i.1 + 1, by omega⟩ *
        ((tridiagQ (m + 2) lam)⁻¹ i ⟨0, by omega⟩ + (tridiagQ (m + 2) lam)⁻¹ i ⟨m + 1, by omega⟩) =
        ∑ i : Fin (m + 2), -(wVec i.succ * f i.succ.1) := sum_congr rfl fun i _ ↦
      (congrArg (wVec ⟨i.1 + 1, by omega⟩ * ·) (hrow i)).trans (by simp [Fin.succ])
    rw [Fin.sum_univ_succ (f := fun i : Fin (m + 3) ↦ wVec i * f i.1), Fin.val_zero, hf0, mul_one]
    exact (congrArg (wVec 0 - ·) hsum).trans (by rw [sum_neg_distrib, sub_neg_eq_add])

private lemma neg_one_pow_sub_two {n : ℕ} (hn : 2 ≤ n) : (-1 : ℝ) ^ (n - 2) = (-1 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; simp [pow_add]
private lemma neg_one_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; simp [pow_add]
private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; norm_num
private lemma pred_casts_and_abs {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 1)) :
    (((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ)) ∧ (((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ)) ∧
      (((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2) ∧ (((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2) ∧
      (|(i.1 : ℝ) - ((0 : ℕ) : ℝ)| = (i.1 : ℝ)) ∧
      (|(i.1 : ℝ) - ((n - 2 : ℕ) : ℝ)| = (n : ℝ) - 2 - (i.1 : ℝ)) := by
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  refine ⟨by exact_mod_cast Nat.sub_add_cancel (by omega),
    by exact_mod_cast Nat.sub_add_cancel (by omega),
    by rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring, hn2,
    by rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)], ?_⟩
  have hi_le : (i.1 : ℝ) ≤ (n : ℝ) - 2 := by
    linarith [Nat.cast_le (α := ℝ).mpr (show i.1 ≤ n - 2 by omega), hn2]
  rw [hn2, abs_of_nonpos (by linarith)]; ring

/-- Nonvanishing of `cos(n θ / 2)` when `0 < λ < 4` avoids odd-index cycle eigenvalues `α_l`. -/
theorem cos_mul_thetaTrig_div_two_ne_zero {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h4 : lam < 4)
    (hodd : ∀ l, 1 ≤ l → l ≤ n - 1 → Odd l → lam ≠ alpha n l) :
    Real.cos ((n : ℝ) * thetaTrig lam / 2) ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  intro hcos
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp (show
    Real.sin ((n : ℝ) * thetaTrig lam / 2 + Real.pi / 2) = 0 by
      rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; linarith)
  have hpi_pos := Real.pi_pos; have hθ0 := thetaTrig_pos h0; have hθpi := thetaTrig_lt_pi h4
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have h2m_pos : (0 : ℤ) < 2 * m - 1 := by
    exact_mod_cast (mul_pos_iff_of_pos_right hpi_pos).mp
      (by nlinarith : 0 < (2 * (m : ℝ) - 1) * Real.pi)
  have h2m_lt : 2 * m - 1 < (n : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_right
      (by nlinarith : (2 * (m : ℝ) - 1) * Real.pi < (n : ℝ) * Real.pi) hpi_pos.le
  let k : ℕ := (m - 1).toNat; let l : ℕ := 2 * k + 1
  have hk_cast : (k : ℝ) = (m : ℝ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m - 1)
  have hl_le : l ≤ n - 1 := by have := Int.toNat_of_nonneg (by omega : 0 ≤ m - 1); omega
  refine hodd l (by omega) hl_le ⟨k, rfl⟩
    ((lam_eq_alpha_iff_thetaTrig_eq h0.le h4.le hn0 (by omega)).mpr ?_)
  rw [eq_div_iff hn_pos.ne', show (l : ℝ) = 2 * (m : ℝ) - 1 by push_cast [l]; linarith]; linarith

private lemma tridiagRTrig_row_ends {n : ℕ} (hn : 3 ≤ n) {lam : ℝ} (h0 : 0 < lam) (h4 : lam < 4)
    (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) (i : Fin (n - 1)) :
    (tridiagQ (n - 1) lam)⁻¹ i ⟨0, by omega⟩ + (tridiagQ (n - 1) lam)⁻¹ i ⟨n - 2, by omega⟩ =
      -Real.cos (((n : ℝ) / 2 - ((i.1 : ℝ) + 1)) * thetaTrig lam) /
        Real.cos ((n : ℝ) * thetaTrig lam / 2) := by
  have hθ_ne : ∀ l, 1 ≤ l → l ≤ n - 1 →
      thetaTrig lam ≠ (l : ℝ) * Real.pi / (((n - 1 + 1 : ℕ) : ℝ)) := fun l hl1 hlk hθ ↦ by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hθ
    exact hQ l hl1 hlk ((lam_eq_alpha_iff_thetaTrig_eq h0.le h4.le (by omega) (by omega)).mpr hθ)
  rw [(inv_tridiagQ_of_lt_four (n - 1) h0 h4 hθ_ne).2, tridiagRTrig_apply, tridiagRTrig_apply]
  dsimp only; set θ := thetaTrig lam; have hsin : Real.sin θ ≠ 0 := (sin_thetaTrig_pos h0 h4).ne'
  have hsin_n : Real.sin ((n : ℝ) * θ) ≠ 0 := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      sin_succ_mul_ne_zero_of_ne_div (thetaTrig_pos h0) (thetaTrig_lt_pi h4) hθ_ne
  have hcos_half : Real.cos ((n : ℝ) * θ / 2) ≠ 0 :=
    cos_mul_thetaTrig_div_two_ne_zero h0 h4 fun l hl1 hlk _ ↦ hQ l hl1 hlk
  have hden_two : Real.sin ((n : ℝ) * θ) =
      2 * Real.sin ((n : ℝ) * θ / 2) * Real.cos ((n : ℝ) * θ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hsin_half : Real.sin ((n : ℝ) * θ / 2) ≠ 0 := fun h0' ↦ by
    rw [hden_two, h0'] at hsin_n; simp at hsin_n
  obtain ⟨hk1, hk1', hk_sub, hn2, habs0, habsL⟩ := pred_casts_and_abs hn i
  rw [habs0, habsL, Nat.cast_zero, hk1, hk1', hk_sub, hn2]
  set u := ((n : ℝ) / 2 - ((i.1 : ℝ) + 1)) * θ; set v := (n : ℝ) * θ / 2
  have hnum : (Real.cos (((n : ℝ) - (i.1 : ℝ)) * θ) -
        Real.cos (((n : ℝ) - 2 - (i.1 : ℝ) - 0) * θ)) +
      (Real.cos (((n : ℝ) - ((n : ℝ) - 2 - (i.1 : ℝ))) * θ) -
        Real.cos (((n : ℝ) - 2 - (i.1 : ℝ) - ((n : ℝ) - 2)) * θ)) =
      -4 * Real.sin θ * Real.sin v * Real.cos u := by
    rw [show ((n : ℝ) - (i.1 : ℝ)) * θ = (v + u) + θ by dsimp [u, v]; ring,
      show ((n : ℝ) - 2 - (i.1 : ℝ) - 0) * θ = (v + u) - θ by dsimp [u, v]; ring,
      show ((n : ℝ) - ((n : ℝ) - 2 - (i.1 : ℝ))) * θ = (v - u) + θ by dsimp [u, v]; ring,
      show ((n : ℝ) - 2 - (i.1 : ℝ) - ((n : ℝ) - 2)) * θ = -((v - u) - θ) by dsimp [u, v]; ring]
    simp only [Real.cos_neg, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
  rw [← add_div, hnum, hden_two]; field_simp [hsin, hsin_half, hcos_half]; ring

/-- Closed forms of `xiFn` and `psiFn` for `0 < λ < 4`. -/
theorem xiFn_of_lt_four {n : ℕ} (hn : 3 ≤ n) (delta : ℝ) {lam : ℝ} (h0 : 0 < lam) (h4 : lam < 4)
    (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) :
    xiFn n delta lam = delta - 2 * Real.sin (thetaTrig lam) *
      Real.tan ((n : ℝ) * thetaTrig lam / 2) := by
  rw [xiFn_of_two_le (by omega) delta lam, tridiagRTrig_row_ends hn h0 h4 hQ ⟨0, by omega⟩,
    tridiagRTrig_row_ends hn h0 h4 hQ ⟨n - 2, by omega⟩]
  set θ := thetaTrig lam
  have hcos_half : Real.cos ((n : ℝ) * θ / 2) ≠ 0 :=
    cos_mul_thetaTrig_div_two_ne_zero h0 h4 fun l hl1 hlk _ ↦ hQ l hl1 hlk
  have h2lam : 2 - lam = 2 * Real.cos θ := by linarith [cos_thetaTrig h0.le h4.le]
  have hsym : Real.cos (((n : ℝ) / 2 - (((n - 2 : ℕ) : ℝ) + 1)) * θ) =
      Real.cos ((n : ℝ) * θ / 2 - θ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n),
      show ((n : ℝ) / 2 - ((n : ℝ) - (2 : ℕ) + 1)) * θ = -((n : ℝ) * θ / 2 - θ) by push_cast; ring,
      Real.cos_neg]
  rw [h2lam, hsym, show (((n : ℝ) / 2 - (((0 : ℕ) : ℝ) + 1)) * θ) = (n : ℝ) * θ / 2 - θ by
      push_cast; ring, Real.tan_eq_sin_div_cos, Real.cos_sub]; field_simp [hcos_half]; ring
theorem psiFn_of_lt_four {n : ℕ} (hn : 3 ≤ n) (wVec : Fin n → ℝ) {lam : ℝ} (h0 : 0 < lam)
    (h4 : lam < 4) (hQ : ∀ l, 1 ≤ l → l ≤ n - 1 → lam ≠ alpha n l) :
    psiFn wVec lam = (1 / Real.cos ((n : ℝ) * thetaTrig lam / 2)) *
      ∑ i : Fin n, wVec i * Real.cos (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaTrig lam) := by
  set θ := thetaTrig lam
  have hcos_half : Real.cos ((n : ℝ) * θ / 2) ≠ 0 :=
    cos_mul_thetaTrig_div_two_ne_zero h0 h4 fun l hl1 hlk _ ↦ hQ l hl1 hlk
  rw [psiFn_eq_sum_of_row_ends hn wVec lam
    (fun j ↦ Real.cos (((n : ℝ) / 2 - (j : ℝ)) * θ) / Real.cos ((n : ℝ) * θ / 2))
    (by simp [show ((n : ℝ) / 2) * θ = (n : ℝ) * θ / 2 by ring, div_self hcos_half])
    (fun i ↦ by simpa [Nat.cast_add, Nat.cast_one, neg_div] using
      tridiagRTrig_row_ends hn h0 h4 hQ i), mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

private lemma tridiagRFour_row_ends {n : ℕ} (hn : 3 ≤ n) (i : Fin (n - 1)) :
    (tridiagQ (n - 1) 4)⁻¹ i ⟨0, by omega⟩ + (tridiagQ (n - 1) 4)⁻¹ i ⟨n - 2, by omega⟩ =
      -(-1 : ℝ) ^ (i.1 + 1) *
        (((n : ℝ) - ((i.1 : ℝ) + 1)) + (-1 : ℝ) ^ n * ((i.1 : ℝ) + 1)) / (n : ℝ) := by
  rw [inv_tridiagQ_four, tridiagRFour_apply, tridiagRFour_apply]; dsimp only
  have hk1 : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hm0 : min ((i.1 : ℝ) + 1) (((0 : ℕ) : ℝ) + 1) = 1 := by
    rw [Nat.cast_zero, zero_add]; exact min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) i.1])
  have hsub0 : ((n - 1 + 1 - max (i.1 + 1) (0 + 1) : ℕ) : ℝ) = (n : ℝ) - ((i.1 : ℝ) + 1) := by
    rw [show n - 1 + 1 - max (i.1 + 1) (0 + 1) = n - (i.1 + 1) by omega,
      Nat.cast_sub (by omega : i.1 + 1 ≤ n), Nat.cast_add, Nat.cast_one]
  have hmL : min ((i.1 : ℝ) + 1) (((n - 2 : ℕ) : ℝ) + 1) = (i.1 : ℝ) + 1 :=
    min_eq_left (by linarith [Nat.cast_le (α := ℝ).mpr (show i.1 ≤ n - 2 by omega)])
  have hsubL : ((n - 1 + 1 - max (i.1 + 1) (n - 2 + 1) : ℕ) : ℝ) = 1 := by
    exact_mod_cast (show n - 1 + 1 - max (i.1 + 1) (n - 2 + 1) = 1 by omega)
  rw [add_zero, hm0, hsub0, hmL, hsubL, pow_add (-1 : ℝ) i.1 (n - 2),
    neg_one_pow_sub_two (by omega), show (-1 : ℝ) ^ (i.1 + 1) = -((-1 : ℝ) ^ i.1) by
      rw [pow_succ]; ring, hk1]; ring

/-- Closed forms of `xiFn` and `psiFn` at the threshold `λ = 4`. -/
theorem xiFn_four {n : ℕ} (hn : 3 ≤ n) (delta : ℝ) :
    xiFn n delta 4 = delta + (2 / (n : ℝ)) * ((-1 : ℝ) ^ n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [xiFn_of_two_le (by omega) delta 4, tridiagRFour_row_ends hn ⟨0, by omega⟩,
    tridiagRFour_row_ends hn ⟨n - 2, by omega⟩]
  have hpowL : (-1 : ℝ) ^ (n - 2 + 1) = -((-1 : ℝ) ^ n) := by
    rw [show n - 2 + 1 = n - 1 by omega, neg_one_pow_sub_one (by omega)]
  have hn2_cast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; ring
  simp only [zero_add, pow_one, Nat.cast_zero, hpowL, hn2_cast, ← add_div]
  rw [show - -1 * ((n : ℝ) - 1 + (-1 : ℝ) ^ n * 1) +
        - -((-1 : ℝ) ^ n) * ((n : ℝ) - ((n : ℝ) - 1) + (-1 : ℝ) ^ n * ((n : ℝ) - 1)) =
      ((n : ℝ) - 1) * (1 + (-1 : ℝ) ^ n * (-1 : ℝ) ^ n) + 2 * (-1 : ℝ) ^ n by ring,
    neg_one_pow_mul_self]; field_simp [hn0]; ring
theorem psiFn_four_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (wVec : Fin n → ℝ) :
    psiFn wVec 4 = ∑ i : Fin n, (-1 : ℝ) ^ i.1 * wVec i := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [psiFn_eq_sum_of_row_ends hn wVec 4 (fun j ↦ (-1 : ℝ) ^ j) (by simp) fun i ↦ by
    rw [tridiagRFour_row_ends hn i, heven.neg_one_pow]; field_simp [hn0]; ring]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _
theorem psiFn_four_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (wVec : Fin n → ℝ) :
    psiFn wVec 4 = ∑ i : Fin n, (-1 : ℝ) ^ i.1 * wVec i * (1 - 2 * (i.1 : ℝ) / (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [psiFn_eq_sum_of_row_ends hn wVec 4 (fun j ↦ (-1 : ℝ) ^ j * (1 - 2 * (j : ℝ) / (n : ℝ)))
    (by simp) fun i ↦ by
      rw [tridiagRFour_row_ends hn i, hodd.neg_one_pow, Nat.cast_add, Nat.cast_one]
      field_simp [hn0]; ring]
  exact sum_congr rfl fun i _ ↦ by ring
private lemma tridiagRHyp_row_ends {n : ℕ} (hn : 3 ≤ n) {lam : ℝ} (h4 : 4 < lam)
    (i : Fin (n - 1)) :
    (tridiagQ (n - 1) lam)⁻¹ i ⟨0, by omega⟩ + (tridiagQ (n - 1) lam)⁻¹ i ⟨n - 2, by omega⟩ =
      -(-1 : ℝ) ^ (i.1 + 1) * (Real.sinh (((n : ℝ) - ((i.1 : ℝ) + 1)) * thetaHyp lam) +
        (-1 : ℝ) ^ n * Real.sinh (((i.1 : ℝ) + 1) * thetaHyp lam)) /
      Real.sinh ((n : ℝ) * thetaHyp lam) := by
  rw [inv_tridiagQ_of_four_lt (n - 1) h4, tridiagRHyp_apply, tridiagRHyp_apply]; dsimp only
  set θ := thetaHyp lam; have hsinh : Real.sinh θ ≠ 0 := (sinh_thetaHyp_pos h4).ne'
  have hsinh_n : Real.sinh ((n : ℝ) * θ) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by have := thetaHyp_pos h4; positivity)).ne'
  obtain ⟨hk1, hk1', hk_sub, hn2, habs0, habsL⟩ := pred_casts_and_abs hn i
  rw [add_zero, habs0, habsL, Nat.cast_zero, hk1, hk1', hk_sub, hn2, pow_add (-1 : ℝ) i.1 (n - 2),
    neg_one_pow_sub_two (by omega), show (-1 : ℝ) ^ (i.1 + 1) = -((-1 : ℝ) ^ i.1) by
      rw [pow_succ]; ring]
  have hd1 : Real.cosh (((n : ℝ) - (i.1 : ℝ)) * θ) -
      Real.cosh (((n : ℝ) - 2 - (i.1 : ℝ) - 0) * θ) =
      2 * Real.sinh θ * Real.sinh (((n : ℝ) - ((i.1 : ℝ) + 1)) * θ) := by
    rw [show ((n : ℝ) - (i.1 : ℝ)) * θ = (((n : ℝ) - ((i.1 : ℝ) + 1)) * θ) + θ by ring,
      show ((n : ℝ) - 2 - (i.1 : ℝ) - 0) * θ = (((n : ℝ) - ((i.1 : ℝ) + 1)) * θ) - θ by ring,
      Real.cosh_add, Real.cosh_sub]; ring
  have hd2 : Real.cosh (((n : ℝ) - ((n : ℝ) - 2 - (i.1 : ℝ))) * θ) -
      Real.cosh (((n : ℝ) - 2 - (i.1 : ℝ) - ((n : ℝ) - 2)) * θ) =
      2 * Real.sinh θ * Real.sinh (((i.1 : ℝ) + 1) * θ) := by
    rw [show ((n : ℝ) - ((n : ℝ) - 2 - (i.1 : ℝ))) * θ = (((i.1 : ℝ) + 1) * θ) + θ by ring,
      show ((n : ℝ) - 2 - (i.1 : ℝ) - ((n : ℝ) - 2)) * θ = -((((i.1 : ℝ) + 1) * θ) - θ) by ring,
      Real.cosh_neg, Real.cosh_add, Real.cosh_sub]; ring
  rw [hd1, hd2, ← add_div]; field_simp [hsinh, hsinh_n]

/-- Closed forms of `xiFn` and `psiFn` for `λ > 4`. -/
theorem xiFn_of_four_lt {n : ℕ} (hn : 3 ≤ n) (delta : ℝ) {lam : ℝ} (h4 : 4 < lam) :
    xiFn n delta lam = delta + (2 * Real.sinh (thetaHyp lam) / Real.sinh ((n : ℝ) * thetaHyp lam)) *
      ((-1 : ℝ) ^ n - Real.cosh ((n : ℝ) * thetaHyp lam)) := by
  rw [xiFn_of_two_le (by omega) delta lam, tridiagRHyp_row_ends hn h4 ⟨0, by omega⟩,
    tridiagRHyp_row_ends hn h4 ⟨n - 2, by omega⟩]; set θ := thetaHyp lam
  have hsinh_n : Real.sinh ((n : ℝ) * θ) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by have := thetaHyp_pos h4; positivity)).ne'
  have h2lam : 2 - lam = -2 * Real.cosh θ := by linarith [cosh_thetaHyp h4.le]
  have hpowL : (-1 : ℝ) ^ (n - 2 + 1) = -((-1 : ℝ) ^ n) := by
    rw [show n - 2 + 1 = n - 1 by omega, neg_one_pow_sub_one (by omega)]
  have hn2_cast : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; ring
  set S1 := Real.sinh (((n : ℝ) - 1) * θ)
  have hsub1 : S1 =
      Real.sinh ((n : ℝ) * θ) * Real.cosh θ - Real.cosh ((n : ℝ) * θ) * Real.sinh θ := by
    dsimp [S1]; rw [show ((n : ℝ) - 1) * θ = (n : ℝ) * θ - θ by ring, Real.sinh_sub]
  simp only [zero_add, pow_one, Nat.cast_zero, hpowL, hn2_cast,
    show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, one_mul, ← add_div]
  rw [show - -1 * (S1 + (-1 : ℝ) ^ n * Real.sinh θ) +
        - -((-1 : ℝ) ^ n) * (Real.sinh θ + (-1 : ℝ) ^ n * S1) =
      S1 * (1 + (-1 : ℝ) ^ n * (-1 : ℝ) ^ n) + 2 * (-1 : ℝ) ^ n * Real.sinh θ by ring,
    neg_one_pow_mul_self, hsub1, h2lam]; field_simp [hsinh_n]; ring
private lemma sinh_double_and_sum (n : ℝ) (u θ : ℝ) :
    Real.sinh (n * θ) = 2 * Real.sinh (n * θ / 2) * Real.cosh (n * θ / 2) ∧
      Real.sinh ((n - u) * θ) + 1 * Real.sinh (u * θ) =
        2 * Real.sinh (n * θ / 2) * Real.cosh ((n / 2 - u) * θ) ∧
      Real.sinh ((n - u) * θ) + -1 * Real.sinh (u * θ) =
        2 * Real.cosh (n * θ / 2) * Real.sinh ((n / 2 - u) * θ) := by
  refine ⟨by conv_lhs => rw [show n * θ = (n * θ / 2) + (n * θ / 2) by ring]
             rw [Real.sinh_add]; ring, ?_, ?_⟩ <;>
  · rw [show (n - u) * θ = (n * θ / 2) + ((n / 2 - u) * θ) by ring,
      show u * θ = (n * θ / 2) - ((n / 2 - u) * θ) by ring, Real.sinh_add, Real.sinh_sub]; ring
theorem psiFn_of_four_lt_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (wVec : Fin n → ℝ)
    {lam : ℝ} (h4 : 4 < lam) : psiFn wVec lam = (1 / Real.cosh ((n : ℝ) * thetaHyp lam / 2)) *
      ∑ i : Fin n, (-1 : ℝ) ^ i.1 * wVec i *
        Real.cosh (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaHyp lam) := by
  set θ := thetaHyp lam; have hθ : 0 < θ := thetaHyp_pos h4
  have hcosh_half : Real.cosh ((n : ℝ) * θ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_half : Real.sinh ((n : ℝ) * θ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [psiFn_eq_sum_of_row_ends hn wVec lam
    (fun j ↦ (-1 : ℝ) ^ j * Real.cosh (((n : ℝ) / 2 - (j : ℝ)) * θ) / Real.cosh ((n : ℝ) * θ / 2))
    (by simp [show ((n : ℝ) / 2) * θ = (n : ℝ) * θ / 2 by ring, div_self hcosh_half])
    (fun i ↦ ?_), mul_sum]
  · exact sum_congr rfl fun i _ ↦ by ring
  · obtain ⟨hdbl, hsum, _⟩ := sinh_double_and_sum (n : ℝ) ((i.1 : ℝ) + 1) θ
    rw [tridiagRHyp_row_ends hn h4 i, heven.neg_one_pow, hdbl, hsum, Nat.cast_add, Nat.cast_one]
    field_simp [hsinh_half, hcosh_half]
theorem psiFn_of_four_lt_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (wVec : Fin n → ℝ)
    {lam : ℝ} (h4 : 4 < lam) : psiFn wVec lam = (1 / Real.sinh ((n : ℝ) * thetaHyp lam / 2)) *
      ∑ i : Fin n, (-1 : ℝ) ^ i.1 * wVec i *
        Real.sinh (((n : ℝ) / 2 - (i.1 : ℝ)) * thetaHyp lam) := by
  set θ := thetaHyp lam; have hθ : 0 < θ := thetaHyp_pos h4
  have hcosh_half : Real.cosh ((n : ℝ) * θ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hsinh_half : Real.sinh ((n : ℝ) * θ / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [psiFn_eq_sum_of_row_ends hn wVec lam
    (fun j ↦ (-1 : ℝ) ^ j * Real.sinh (((n : ℝ) / 2 - (j : ℝ)) * θ) / Real.sinh ((n : ℝ) * θ / 2))
    (by simp [show ((n : ℝ) / 2) * θ = (n : ℝ) * θ / 2 by ring, div_self hsinh_half])
    (fun i ↦ ?_), mul_sum]
  · exact sum_congr rfl fun i _ ↦ by ring
  · obtain ⟨hdbl, _, hsum⟩ := sinh_double_and_sum (n : ℝ) ((i.1 : ℝ) + 1) θ
    rw [tridiagRHyp_row_ends hn h4 i, hodd.neg_one_pow, hdbl, hsum, Nat.cast_add, Nat.cast_one]
    field_simp [hsinh_half, hcosh_half]
end XiAndPsi
end Papers.arxiv_2409_01244
