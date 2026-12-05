module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2407_06717.DiscriminantAndAdjoint
public import Papers.arxiv_2407_06717.MinimalPolyAndNorris

import PaperLib.Analysis.Real.CardanoCubic
import PaperLib.Geometry.Euclidean.Rodrigues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Polarization Vector Representation, Rodrigues Solution, and Master Equivalence Diagram

This module formalizes the orthogonal-involution / polarization-vector solution to the minimal
polynomial equation (Section 5), the direct discriminant-to-minimal-polynomial equivalence
(Section 6.1), the complete logical flow diagram of acoustic-axis conditions (Section 6.2,
Figure 2), and the second-order computational identities (Section 6.3) from Yakov Itin,
*Acoustic axes conditions revised* (`arXiv:2407.06717v1`), under standard Lean axioms.

## Main declarations

- `minpoly_eq_iff_sq_add_half`, `involutory_transform_iff`: completing the square and affine
  reduction to the involutory matrix equation $\mathbf{Z}^2 = \mathbf{I}$ with
  $\mathrm{tr}\,\mathbf{Z} = 1$.
- `involutory_isSymm_trace_one_iff` (Proposition 6): general solution
  $\mathbf{Z} = \mathbf{I} - 2 q \otimes q$ via Rodrigues' rotation formula.
- `isAcousticAxis_iff_polarization` (Proposition 7), `polarization_is_single_eigenvector`,
  `polarization_unique_of_ne_zero`: polarization vector characterization
  $\mathbf{Y} = \sigma(\mathbf{I} - 3 q \otimes q)$, eigenvector interpretation, and uniqueness
  of $\sigma$ and $\pm q$.
- `discriminant_iff_minpoly` (Proposition 8): direct algebraic equivalence between the
  12th-order discriminant condition and the 4th-order minimal polynomial condition.
- `acousticAxis_tfae` and `khatkevich_of_alshitsLothe`: complete Figure 2 equivalence diagram
  linking all seven invariant/polynomial acoustic-axis criteria plus the one-way implication to
  Khatkevich's two-equation system.
- `polarization_diag_offDiag_prod`, `polarization_axis_offDiag_zero`,
  `polarization_plane_offDiag_zero`: second-order computational identities (`min1-13`–`min1-14`)
  for coordinate-axis, coordinate-plane, and oblique polarizations.

## Source correspondence

Sections 5.1–5.3 (Propositions 6 and 7, `min1-6a`–`min1-12`, `sol-Z`, `min1-6aa`), Section 6.1
(Proposition 8, `eq1`–`eq5`), Section 6.2 (Figure 2 `equivalence-New1.jpg`), and Section 6.3
(`min1-13`, `min1-14`, items (1)–(3)) of `arXiv:2407.06717v1`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### 1. Orthogonal Involution and Rodrigues Solution (Sections 5.1–5.2) -/

/-- Completing the square in the minimal polynomial equation:
$\mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I} = 0 \iff
(\mathbf{Y} + \frac{\sigma}{2}\mathbf{I})^2 = \frac{9\sigma^2}{4}\mathbf{I}$. -/
theorem minpoly_eq_iff_sq_add_half (Y : Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ) :
    Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ↔
      (Y + (σ / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
        (9 * σ ^ 2 / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hexp : (Y + (σ / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
      Y ^ 2 + σ • Y + (σ ^ 2 / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij ⊢
    linarith
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij ⊢
    linarith

/-- For $\sigma \ne 0$, the affine rescaling $\mathbf{Z} = \frac{2}{3\sigma}\mathbf{Y} +
\frac{1}{3}\mathbf{I}$ of a symmetric traceless matrix $\mathbf{Y}$ is symmetric with trace $1$
and satisfies $\mathbf{Z}^2 = \mathbf{I}$ iff $\mathbf{Y}^2 + \sigma \mathbf{Y} -
2\sigma^2 \mathbf{I} = 0$. -/
theorem involutory_transform_iff {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    let Z : Matrix (Fin 3) (Fin 3) ℝ :=
      (2 / (3 * σ)) • Y + (1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    Z.IsSymm ∧ Z.trace = 1 ∧
      (Z ^ 2 = 1 ↔ Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) := by
  intro Z
  have hZsymm : Z.IsSymm := (hY.smul _).add (Matrix.isSymm_one.smul _)
  have hZtr : Z.trace = 1 := by
    simp only [Z, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr, mul_zero, zero_add,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  have hZfac : Z = (2 / (3 * σ)) • (Y + (σ / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    ext i j
    simp only [Z, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
  have hiff : Z ^ 2 = 1 ↔ Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    rw [minpoly_eq_iff_sq_add_half, hZfac, smul_pow]
    have hprod1 : (9 * σ ^ 2 / 4) * (2 / (3 * σ)) ^ 2 = 1 := by
      field_simp
      ring
    have hprod2 : (2 / (3 * σ)) ^ 2 * (9 * σ ^ 2 / 4) = 1 := by
      field_simp
      ring
    constructor
    · intro h
      have hscaled := congrArg (fun M ↦ (9 * σ ^ 2 / 4) • M) h
      rw [smul_smul, hprod1, one_smul] at hscaled
      exact hscaled
    · intro h
      rw [h, smul_smul, hprod2, one_smul]
  exact ⟨hZsymm, hZtr, hiff⟩

/-- For any unit vector $q \in \mathbb{R}^3$, the outer product $q \otimes q$ is idempotent. -/
private lemma vecMulVec_sq_of_unit {q : Fin 3 → ℝ} (hq : dotProduct q q = 1) :
    Matrix.vecMulVec q q ^ 2 = Matrix.vecMulVec q q := by
  ext i j
  simp only [sq, Matrix.mul_apply, Matrix.vecMulVec_apply]
  calc
    ∑ k : Fin 3, q i * q k * (q k * q j) = q i * q j * ∑ k : Fin 3, q k * q k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = q i * q j := by
      change q i * q j * dotProduct q q = q i * q j
      rw [hq, mul_one]

/-- Squaring $\mathbf{I} - c\, q \otimes q$ for a unit vector $q \in \mathbb{R}^3$. -/
private lemma one_sub_smul_vecMulVec_sq (c : ℝ) {q : Fin 3 → ℝ} (hq : dotProduct q q = 1) :
    (1 - c • Matrix.vecMulVec q q) ^ 2 = 1 + (c ^ 2 - 2 * c) • Matrix.vecMulVec q q := by
  have hP2 : Matrix.vecMulVec q q * Matrix.vecMulVec q q = Matrix.vecMulVec q q := by
    simpa [sq] using vecMulVec_sq_of_unit hq
  rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP2]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- A symmetric $3 \times 3$ matrix with trace $1$ is involutory ($\mathbf{Z}^2 = \mathbf{I}$)
if and only if $\mathbf{Z} = \mathbf{I} - 2\, q \otimes q$ for some unit vector $q$
(Proposition 6, Eq. `sol-Z`). -/
theorem involutory_isSymm_trace_one_iff {Z : Matrix (Fin 3) (Fin 3) ℝ}
    (hZ : Z.IsSymm) (htr : Z.trace = 1) :
    Z ^ 2 = 1 ↔ ∃ q : Fin 3 → ℝ, dotProduct q q = 1 ∧
      Z = 1 - (2 : ℝ) • Matrix.vecMulVec q q := by
  constructor
  · intro hZ2
    have hZorth : Z ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, hZ.eq, ← sq]
      exact hZ2
    have hZZt : Z * Zᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hZorth
    have hdet_sq : Z.det ^ 2 = 1 := by
      have h := congrArg Matrix.det hZZt
      simpa [Matrix.det_mul, Matrix.det_transpose, sq] using h
    let ε : ℝ := Z.det
    have hε2 : ε ^ 2 = 1 := hdet_sq
    have hε : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε2
    let R : Matrix (Fin 3) (Fin 3) ℝ := ε • Z
    have hRsymm : R.IsSymm := hZ.smul ε
    have hRso : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_orthogonalGroup_iff]
        simp only [R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
          hε2, one_smul]
        exact hZZt
      · simp only [R, Matrix.det_smul, Fintype.card_fin]
        rcases hε with h1 | h1
        · change ε ^ 3 * ε = 1; rw [h1]; norm_num
        · change ε ^ 3 * ε = 1; rw [h1]; norm_num
    obtain ⟨q, θ, hq, _, _, hexp⟩ :=
      Matrix.exists_exp_crossProductMatrix_eq_of_mem_specialOrthogonalGroup hRso
    rw [Matrix.exp_smul_crossProductMatrix_of_unit hq θ] at hexp
    let K : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ q
    have hKt : Kᵀ = -K := TauCeti.transpose_crossProductMatrix q
    have hK2t : (K ^ 2)ᵀ = K ^ 2 := by
      rw [sq, Matrix.transpose_mul, hKt, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have hRsub : R - Rᵀ = (2 * Real.sin θ) • K := by
      rw [← hexp]
      simp only [K, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hKt, hK2t,
        smul_neg]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    have hsin0 : Real.sin θ = 0 := by
      have h0 : (2 * Real.sin θ) • K = 0 := by
        rw [← hRsub, hRsymm.eq, sub_self]
      have hmul : K * ((2 * Real.sin θ) • K) = 0 := by rw [h0, Matrix.mul_zero]
      rw [Matrix.mul_smul, ← sq] at hmul
      have htrK := congrArg Matrix.trace hmul
      simp only [Matrix.trace_smul, smul_eq_mul, K, Matrix.trace_crossProductMatrix_sq, hq,
        Matrix.trace_zero] at htrK
      linarith
    have hcos_sq : Real.cos θ ^ 2 = 1 := by
      have hpyth := Real.sin_sq_add_cos_sq θ
      rw [hsin0] at hpyth
      linarith
    rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcos_neg1
    · have hR1 : R = 1 := by
        rw [← hexp, hsin0, hcos1]
        simp
      have hZtr_bad : Z.trace = 3 * ε := by
        have hZeq : Z = ε • R := by
          simp only [R, smul_smul, ← sq, hε2, one_smul]
        rw [hZeq, hR1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp [smul_eq_mul, mul_comm]
      rcases hε with h1 | h1 <;> linarith
    · have hRform : R = (2 : ℝ) • Matrix.vecMulVec q q - 1 := by
        rw [← hexp, hsin0, hcos_neg1, Matrix.crossProductMatrix_sq, hq]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        ring
      have hRtr : R.trace = -1 := by
        rw [hRform, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        have htrq : (Matrix.vecMulVec q q).trace = 1 := by
          simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hq
        rw [htrq]
        norm_num
      have hε_neg : ε = -1 := by
        have ht : R.trace = ε * Z.trace := by simp [R, Matrix.trace_smul, smul_eq_mul]
        rw [hRtr, htr] at ht
        linarith
      refine ⟨q, hq, ?_⟩
      have hZeq : Z = -R := by
        have : R = -Z := by simp [R, hε_neg]
        rw [this, neg_neg]
      rw [hZeq, hRform, neg_sub]
  · rintro ⟨q, hq, rfl⟩
    rw [one_sub_smul_vecMulVec_sq 2 hq]
    norm_num

/-! ### 2. Polarization Vector Representation (Section 5.3) -/

/-- Polarization vector characterization of acoustic axes (Proposition 7, Eq. `min1-6aa`):
a symmetric traceless $3 \times 3$ matrix represents an acoustic axis if and only if
$\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$ for some scalar $\sigma \in \mathbb{R}$ and
unit vector $q \in \mathbb{R}^3$. -/
theorem isAcousticAxis_iff_polarization {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔
      ∃ (σ : ℝ) (q : Fin 3 → ℝ),
        dotProduct q q = 1 ∧ Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) := by
  rw [isAcousticAxis_iff_minpoly_eq hY htr]
  constructor
  · rintro ⟨σ, hmin⟩
    by_cases hσ : σ = 0
    · subst hσ
      simp only [zero_smul, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hmin
      have hY0 : Y = 0 := (sq_eq_zero_iff_of_isSymm hY).mp hmin
      refine ⟨0, ![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      simp [hY0]
    · obtain ⟨hZsymm, hZtr, hZiff⟩ := involutory_transform_iff hY htr hσ
      have hZ2 := hZiff.mpr hmin
      obtain ⟨q, hq, hZq⟩ := (involutory_isSymm_trace_one_iff hZsymm hZtr).mp hZ2
      refine ⟨σ, q, hq, ?_⟩
      ext i j
      have hij := congrFun (congrFun hZq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      have h1 : (2 / (3 * σ)) * Y i j = (2 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
          2 * Matrix.vecMulVec q q i j := by linarith
      have h2 := congrArg (fun x ↦ (3 * σ / 2) * x) h1
      have hc : (3 * σ / 2) * (2 / (3 * σ)) = 1 := by field_simp
      calc
        Y i j = (3 * σ / 2) * (2 / (3 * σ)) * Y i j := by rw [hc, one_mul]
        _ = (3 * σ / 2) * ((2 / (3 * σ)) * Y i j) := by ring
        _ = (3 * σ / 2) * ((2 / 3 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j -
              2 * Matrix.vecMulVec q q i j) := h2
        _ = σ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - 3 * Matrix.vecMulVec q q i j) := by ring
  · rintro ⟨σ, q, hq, rfl⟩
    refine ⟨σ, ?_⟩
    rw [smul_pow, one_sub_smul_vecMulVec_sq 3 hq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring

/-- Action of the polarization form $\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$:
$q$ is an eigenvector for the single eigenvalue $-2\sigma$, and every vector orthogonal to $q$
is an eigenvector for the double eigenvalue $\sigma$. -/
theorem polarization_is_single_eigenvector {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ} {q : Fin 3 → ℝ}
    (hq : dotProduct q q = 1) (hY : Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) :
    Y *ᵥ q = (-2 * σ) • q ∧ ∀ v : Fin 3 → ℝ, dotProduct q v = 0 → Y *ᵥ v = σ • v := by
  have hmul : ∀ v : Fin 3 → ℝ, Matrix.vecMulVec q q *ᵥ v = (dotProduct q v) • q := by
    intro v
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  subst hY
  constructor
  · rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmul, hq,
      one_smul]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · intro v hv
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmul, hv,
      zero_smul, smul_zero, sub_zero]

/-- For a nonzero reduced tensor $\mathbf{Y} \ne 0$, the speed parameter $\sigma$ is uniquely
determined and the unit polarization vector $q$ is unique up to sign. -/
theorem polarization_unique_of_ne_zero {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY0 : Y ≠ 0)
    {σ₁ σ₂ : ℝ} {q₁ q₂ : Fin 3 → ℝ}
    (hq₁ : dotProduct q₁ q₁ = 1) (hq₂ : dotProduct q₂ q₂ = 1)
    (h₁ : Y = σ₁ • (1 - (3 : ℝ) • Matrix.vecMulVec q₁ q₁))
    (h₂ : Y = σ₂ • (1 - (3 : ℝ) • Matrix.vecMulVec q₂ q₂)) :
    σ₁ = σ₂ ∧ (q₁ = q₂ ∨ q₁ = -q₂) := by
  have hσ₁ : σ₁ ≠ 0 := by
    rintro rfl
    exact hY0 (by simpa using h₁)
  have hYsymm : Y.IsSymm := by
    rw [h₁]
    refine (Matrix.isSymm_one.sub ?_).smul σ₁
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have hYtr : Y.trace = 0 := by
    rw [h₁, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul,
      Fintype.card_fin]
    have htrq : (Matrix.vecMulVec q₁ q₁).trace = 1 := by
      simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hq₁
    rw [htrq]
    simp [smul_eq_mul]
  have hmin : ∀ (σ : ℝ) (q : Fin 3 → ℝ), dotProduct q q = 1 →
      Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) →
      Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    intro σ q hq hYeq
    rw [hYeq, smul_pow, one_sub_smul_vecMulVec_sq 3 hq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hσeq : σ₁ = σ₂ :=
    (eq_speedParam_of_minpoly_eq hYsymm hYtr hY0 (hmin σ₁ q₁ hq₁ h₁)).trans
      (eq_speedParam_of_minpoly_eq hYsymm hYtr hY0 (hmin σ₂ q₂ hq₂ h₂)).symm
  refine ⟨hσeq, ?_⟩
  have hPeq : Matrix.vecMulVec q₁ q₁ = Matrix.vecMulVec q₂ q₂ := by
    have h12 : σ₁ • (1 - (3 : ℝ) • Matrix.vecMulVec q₁ q₁) =
        σ₁ • (1 - (3 : ℝ) • Matrix.vecMulVec q₂ q₂) := by
      rw [← h₁, h₂, hσeq]
    ext i j
    have hij := congrFun (congrFun h12 i) j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hij
    have hsub := mul_left_cancel₀ hσ₁ hij
    linarith
  have hq1_eq : q₁ = (dotProduct q₂ q₁) • q₂ := by
    have hmul := congrArg (fun M ↦ M *ᵥ q₁) hPeq
    have hv : ∀ u : Fin 3 → ℝ, Matrix.vecMulVec u u *ᵥ q₁ = (dotProduct u q₁) • u := by
      intro u
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hv q₁, hv q₂, hq₁, one_smul] at hmul
    exact hmul
  have hdot_sq : (dotProduct q₂ q₁) ^ 2 = 1 := by
    have hd := congrArg (dotProduct q₁) hq1_eq
    rw [hq₁, dotProduct_smul, smul_eq_mul, dotProduct_comm q₁ q₂] at hd
    linarith
  rcases sq_eq_one_iff.mp hdot_sq with hd1 | hdm1
  · left; simpa [hd1] using hq1_eq
  · right; simpa [hdm1] using hq1_eq

/-! ### 3. Direct Equivalence of Discriminant and Minimal Polynomial (Section 6.1) -/

/-- Direct equivalence between the reduced discriminant condition
$2(\det \mathbf{Y})^2 = (\frac{1}{3}\,\mathrm{tr}\,\mathbf{Y}^2)^3$ and the minimal polynomial
condition $\exists \sigma,\, \mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I} = 0$
(Proposition 8, Eqs. `eq1`–`eq5`). -/
theorem discriminant_iff_minpoly {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) :
    2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 ↔
      ∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  constructor
  · intro hdisc
    let τ : ℝ := Real.signedCbrt ((1 / 2 : ℝ) * Y.det)
    have hdet : Y.det = 2 * τ ^ 3 := by
      have h3 : τ ^ 3 = (1 / 2 : ℝ) * Y.det := Real.signedCbrt_pow_three _
      linarith
    have htr2 : (Y ^ 2).trace = 6 * τ ^ 2 := by
      have hcube : ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3 = (2 * τ ^ 2) ^ 3 := by
        rw [← hdisc, hdet]
        ring
      have hlin : (1 / 3 : ℝ) * (Y ^ 2).trace = 2 * τ ^ 2 := by
        have := congrArg Real.signedCbrt hcube
        simpa only [Real.signedCbrt_cube] using this
      linarith
    have hchar : Y.charpoly = (X - C (-τ)) ^ 2 * (X + C (2 * (-τ))) := by
      rw [charpoly_traceless_fin_three htr, htr2, hdet]
      rw [show -(1 / 2 : ℝ) * (6 * τ ^ 2) = -3 * τ ^ 2 by ring]
      simp only [map_neg, map_mul, map_pow, map_ofNat]
      ring
    obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diag_acousticAxis hY hchar
    have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
    have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
    refine ⟨-τ, ?_⟩
    let D := Matrix.diagonal ![-τ, -τ, -2 * (-τ)]
    have hD : D ^ 2 + (-τ) • D - (2 * (-τ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, sq, Matrix.diagonal_mul_diagonal] <;> ring
    have hY2 : Y ^ 2 = Q * D ^ 2 * Qᵀ := by
      rw [hdiag, sq, sq]
      calc
        Q * D * Qᵀ * (Q * D * Qᵀ) = Q * D * (Qᵀ * Q) * D * Qᵀ := by
          simp only [Matrix.mul_assoc]
        _ = Q * (D * D) * Qᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hconj : Y ^ 2 + (-τ) • Y - (2 * (-τ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Q * (D ^ 2 + (-τ) • D - (2 * (-τ) ^ 2) • 1) * Qᵀ := by
      rw [hY2, hdiag]
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
    rw [hconj, hD, Matrix.mul_zero, Matrix.zero_mul]
  · rintro ⟨σ, hmin⟩
    have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by
      linarith [sq_eq_sixth_trace_sq_of_minpoly_eq htr hmin]
    have hmul : Y * (Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
      rw [hmin, Matrix.mul_zero]
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      ← sq, ← pow_succ'] at hmul
    have htr3 := congrArg Matrix.trace hmul
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr, mul_zero,
      sub_zero, Matrix.trace_zero, trace_cube_eq_three_mul_det htr, htr2] at htr3
    have hdet : Y.det = -2 * σ ^ 3 := by linarith
    rw [hdet, htr2]
    ring

/-! ### 4. Master Equivalence Flow Diagram (Section 6.2, Figure 2) -/

/-- Complete logical equivalence of all seven acoustic-axis conditions for a real symmetric
traceless $3 \times 3$ matrix $\mathbf{Y}$ (Figure 2, `equivalence-New1.jpg`):
1. `IsAcousticAxis Y` (repeated eigenvalue)
2. Discriminant condition $2 (\det \mathbf{Y})^2 = (\frac{1}{3}\,\mathrm{tr}\,\mathbf{Y}^2)^3$
3. Trace-cube discriminant $6 (\mathrm{tr}\,\mathbf{Y}^3)^2 = (\mathrm{tr}\,\mathbf{Y}^2)^3$
4. Minimal polynomial: $\exists \sigma,\, \mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I}
   = 0$
5. Adjoint condition: $\exists \sigma,\, \sigma^2 \mathbf{I} + \sigma \mathbf{Y} +
   \mathrm{adj}\,\mathbf{Y} = 0$
6. Norris tensor condition $\phi^{ijk}(\mathbf{Y}) = 0$
7. Polarization condition $\exists \sigma, q,\, q \cdot q = 1 \land
   \mathbf{Y} = \sigma(\mathbf{I} - 3 q \otimes q)$
8. Alshits–Lothe seven-equation system `SatisfiesAlshitsLothe Y`. -/
theorem acousticAxis_tfae {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) (htr : Y.trace = 0) :
    List.TFAE [
      IsAcousticAxis Y,
      2 * Y.det ^ 2 = ((1 / 3 : ℝ) * (Y ^ 2).trace) ^ 3,
      6 * (Y ^ 3).trace ^ 2 = (Y ^ 2).trace ^ 3,
      ∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0,
      ∃ σ : ℝ, σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate = 0,
      norrisTensor Y = 0,
      ∃ (σ : ℝ) (q : Fin 3 → ℝ),
        dotProduct q q = 1 ∧ Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q),
      SatisfiesAlshitsLothe Y
    ] := by
  tfae_have 1 ↔ 2 := isAcousticAxis_iff_discriminant hY htr
  tfae_have 2 ↔ 3 := discriminant_iff_trace_cube htr
  tfae_have 2 ↔ 4 := discriminant_iff_minpoly hY htr
  tfae_have 4 ↔ 5 := by
    refine exists_congr fun σ ↦ ?_
    rw [minpoly_eq_iff_adjoint_eq htr σ]
    have hcomm : Y.adjugate + σ • Y + (σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        σ ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y + Y.adjugate := by abel
    rw [hcomm]
  tfae_have 6 ↔ 4 := norrisTensor_eq_zero_iff_minpoly hY htr
  tfae_have 1 ↔ 7 := isAcousticAxis_iff_polarization hY htr
  tfae_have 1 ↔ 8 := isAcousticAxis_iff_alshitsLothe hY
  tfae_finish

/-- The one-way implication in Figure 2 from the seven-equation Alshits–Lothe system to the
two-equation Khatkevich system (whose converse fails on exceptional matrices with a zero
off-diagonal entry, see `exists_khatkevich_zero_not_isAcousticAxis`). -/
theorem khatkevich_of_alshitsLothe {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hAL : SatisfiesAlshitsLothe Y) :
    khatkevichR1 Y = 0 ∧ khatkevichR2 Y = 0 :=
  ⟨hAL.1, hAL.2.1⟩

/-! ### 5. Second-Order Computational Identities (Section 6.3) -/

/-- Entrywise form of the polarization equation $\mathbf{Y} = \sigma(\mathbf{I} - 3 q \otimes q)$
(Eq. `min1-13`). -/
theorem polarization_iff_entries {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) (σ : ℝ)
    (q : Fin 3 → ℝ) :
    Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q) ↔
      (Y 0 0 = -3 * σ * (q 0 ^ 2 - 1 / 3) ∧
        Y 1 1 = -3 * σ * (q 1 ^ 2 - 1 / 3) ∧
        Y 2 2 = -3 * σ * (q 2 ^ 2 - 1 / 3)) ∧
      (Y 0 1 = -3 * σ * (q 0 * q 1) ∧
        Y 0 2 = -3 * σ * (q 0 * q 2) ∧
        Y 1 2 = -3 * σ * (q 1 * q 2)) := by
  have h10 : Y 1 0 = Y 0 1 := congrFun (congrFun hY.eq 0) 1
  have h20 : Y 2 0 = Y 0 2 := congrFun (congrFun hY.eq 0) 2
  have h21 : Y 2 1 = Y 1 2 := congrFun (congrFun hY.eq 1) 2
  constructor
  · rintro rfl
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, ↓reduceIte, Fin.reduceEq]
    exact ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩
  · rintro ⟨⟨hd0, hd1, hd2⟩, ⟨ho01, ho02, ho12⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, h10, h20, h21, hd0, hd1, hd2, ho01, ho02, ho12] <;>
      ring

/-- Identity relating diagonal and off-diagonal entries of the polarization form
$\mathbf{Y} = \sigma(\mathbf{I} - 3\, q \otimes q)$ (Eq. `min1-14`). -/
theorem polarization_diag_offDiag_prod {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ} {q : Fin 3 → ℝ}
    (hY : Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) :
    (Y 0 0 - σ) * (Y 1 1 - σ) * (Y 2 2 - σ) = Y 0 1 * Y 0 2 * Y 1 2 ∧
      Y 0 1 * Y 0 2 * Y 1 2 = -27 * σ ^ 3 * (q 0 * q 1 * q 2) ^ 2 := by
  subst hY
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, ↓reduceIte, Fin.reduceEq]
  constructor <;> ring

/-- Computational Step (1): when the polarization vector lies along a coordinate axis (e.g.
$q = (1, 0, 0)$), all three off-diagonal entries of $\mathbf{Y}$ vanish. -/
theorem polarization_axis_offDiag_zero {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ}
    (hY : Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0])) :
    Y 0 1 = 0 ∧ Y 0 2 = 0 ∧ Y 1 2 = 0 ∧ Y 0 0 = -2 * σ ∧ Y 1 1 = σ ∧ Y 2 2 = σ := by
  subst hY
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Computational Step (2): when the polarization vector lies in the $xy$-coordinate plane
($q_2 = 0$), the entries $Y_{02}$ and $Y_{12}$ vanish and $Y_{22} = \sigma$. -/
theorem polarization_plane_offDiag_zero {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ} {q : Fin 3 → ℝ}
    (hq2 : q 2 = 0) (hY : Y = σ • (1 - (3 : ℝ) • Matrix.vecMulVec q q)) :
    Y 0 2 = 0 ∧ Y 1 2 = 0 ∧ Y 2 2 = σ ∧ Y 0 1 = -3 * σ * q 0 * q 1 := by
  subst hY
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, ↓reduceIte, Fin.reduceEq, hq2]
  exact ⟨by ring, by ring, by ring, by ring⟩

end Papers.arxiv_2407_06717
