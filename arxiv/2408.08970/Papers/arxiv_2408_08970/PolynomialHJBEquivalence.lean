module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08970.PolynomialHJBExpansion

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial HJB Degree-by-Degree Decomposition and Linear-System Equivalence

This module assembles the componentwise Kronecker expansions from
`Papers.arxiv-2408.08970.PolynomialHJBExpansion` into the complete degree-by-degree decompositions
of the past and future $\mathcal{H}_\infty$ Hamilton–Jacobi–Bellman (HJB) operators on degree-$d$
polynomial energy approximations (`arXiv:2408.08970v1`, Section III.A) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08970.posSemidef_quadEnergyMat_of_eventually_nonneg`: local nonnegativity of
  `polyEnergy d v` near `0` implies positive semidefiniteness of the quadratic matrix
  `quadEnergyMat (v 2)`.
* `Papers.arxiv_2408_08970.pastHJBOp_polyEnergy_expansion`,
  `Papers.arxiv_2408_08970.futureHJBOp_polyEnergy_expansion`: exact finite-degree decompositions
  of `pastHJBOp` and `futureHJBOp` on `polyEnergy d coeff` into the degree-`2` ARE quadratic form,
  the degree-`3..d` Kronecker linear systems, and a remainder supported strictly on degrees `> d`.
* `Papers.arxiv_2408_08970.pastHJBOp_isLittleO_two_iff_pastAREResidual`,
  `Papers.arxiv_2408_08970.futureHJBOp_isLittleO_two_iff_futureAREResidual`: **Lemma 1** — the
  degree-`2` HJB condition `=o[𝓝 0] (‖x‖ ^ 2)` is equivalent to the algebraic Riccati equation and
  is independent of all higher-order coefficients and nonlinear dynamics `(F, G, H)`.
* `Papers.arxiv_2408_08970.pastLinearSys_iff_pastHJBOp_isLittleO`,
  `Papers.arxiv_2408_08970.futureLinearSys_iff_futureHJBOp_isLittleO`: **Theorems 1–2 &
  Lemmas 1–3** — `pastHJBOp` / `futureHJBOp` vanishes to `o(‖x‖ ^ d)` as `x → 0` if and only if the
  degree-`2` ARE holds and every degree-`k` (`3 ≤ k ≤ d`) Kronecker linear system holds up to
  contraction against `x^{[k]}`.

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section III.A:
  - Lemma 1: `pastHJBOp_isLittleO_two_iff_pastAREResidual`,
    `futureHJBOp_isLittleO_two_iff_futureAREResidual`.
  - Lemma 2, Lemma 3, Corollary 1, Corollary 2, Eqs. (16) & (31):
    `pastHJBOp_polyEnergy_expansion`, `futureHJBOp_polyEnergy_expansion`.
  - Theorems 1–2:
    `pastLinearSys_iff_pastHJBOp_isLittleO`, `futureLinearSys_iff_futureHJBOp_isLittleO`,
    `posSemidef_quadEnergyMat_of_eventually_nonneg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix Filter
open scoped Kronecker Topology Asymptotics

/-! ### 1. Symmetric quadratic-form polarization and local nonnegativity -/

private lemma symm_quadForm_eq_zero_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) :
    (∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) = 0) ↔ Q = 0 := by
  constructor
  · intro h
    ext i j
    let ei : Fin n → ℝ := Pi.single i 1
    let ej : Fin n → ℝ := Pi.single j 1
    have h1 := h (ei + ej)
    have h2 := h ei
    have h3 := h ej
    have hsym : ei ⬝ᵥ (Q *ᵥ ej) = ej ⬝ᵥ (Q *ᵥ ei) := by
      rw [dotProduct_mulVec, ← hQ.eq, vecMul_transpose, dotProduct_comm, hQ.eq]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h2, h3, hsym] at h1
    have hij : ei ⬝ᵥ (Q *ᵥ ej) = Q i j := by
      simp only [ei, ej, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hsym, hij] at h1
    change Q i j = 0
    linarith
  · intro hQ0 x; simp [hQ0]

private lemma isSymm_pastAREResidual {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    {V₂ : Matrix (Fin n) (Fin n) ℝ} (hV₂ : V₂.IsSymm) :
    (pastAREResidual A B C η V₂).IsSymm := by
  change (pastAREResidual A B C η V₂)ᵀ = pastAREResidual A B C η V₂
  rw [pastAREResidual_def, transpose_add, transpose_sub, transpose_add, transpose_mul,
    transpose_transpose, transpose_smul, transpose_mul, transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, transpose_mul, transpose_transpose, hV₂.eq]
  simp only [Matrix.mul_assoc, add_comm (V₂ * A) (Aᵀ * V₂)]

private lemma isSymm_futureAREResidual {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : W₂.IsSymm) :
    (futureAREResidual A B C η W₂).IsSymm := by
  change (futureAREResidual A B C η W₂)ᵀ = futureAREResidual A B C η W₂
  rw [futureAREResidual_def, transpose_sub, transpose_add, transpose_add, transpose_mul,
    transpose_transpose, transpose_mul, transpose_smul, transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, transpose_mul, transpose_transpose, hW₂.eq]
  simp only [Matrix.mul_assoc, add_comm (W₂ * A) (Aᵀ * W₂)]

private lemma finset_Icc_split_two {d : ℕ} (hd : 2 ≤ d) :
    Finset.Icc 2 d = insert 2 (Finset.Icc 3 d) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Local nonnegativity of a symmetric degree-`2..d` energy polynomial `polyEnergy d v` near the
origin implies that the quadratic degree-`2` matrix `quadEnergyMat (v 2)` is positive semidefinite.
-/
theorem posSemidef_quadEnergyMat_of_eventually_nonneg {n : ℕ} {d : ℕ} (hd : 2 ≤ d)
    {v : ∀ i : ℕ, Fin (n ^ i) → ℝ} (hv₂ : IsSymmetricCoeff (v 2))
    (hnn : ∀ᶠ x in 𝓝 (0 : Fin n → ℝ), 0 ≤ polyEnergy d v x) :
    (quadEnergyMat (v 2)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hv₂.isSymm_quadEnergyMat.eq, fun x ↦ ?_⟩
  rw [star_trivial]
  have htend_smul : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ) • x = 0 := zero_smul ℝ x
    rw [← h0]
    exact ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ polyEnergy d v (t • x) := htend_smul.eventually hnn
  have hscaled : ∀ t : ℝ, 0 < t →
      polyEnergy d v (t • x) / ((1 / 2 : ℝ) * t ^ 2) =
        x ⬝ᵥ (quadEnergyMat (v 2) *ᵥ x) +
          ∑ i ∈ Finset.Icc 3 d, t ^ (i - 2) * (v i ⬝ᵥ kronPow x i) := by
    intro t ht
    have ht2 : (1 / 2 : ℝ) * t ^ 2 ≠ 0 := by positivity
    rw [div_eq_iff ht2, polyEnergy_def, finset_Icc_split_two hd,
      Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 d), kronPow_smul, dotProduct_smul,
      smul_eq_mul, dotProduct_kronPow_two_eq_quadEnergyMat]
    have htail : (∑ i ∈ Finset.Icc 3 d, v i ⬝ᵥ kronPow (t • x) i) =
        t ^ 2 * ∑ i ∈ Finset.Icc 3 d, t ^ (i - 2) * (v i ⬝ᵥ kronPow x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi3 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
      rw [kronPow_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hi3]
    rw [htail]
    ring
  have hev_div : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ x ⬝ᵥ (quadEnergyMat (v 2) *ᵥ x) +
        ∑ i ∈ Finset.Icc 3 d, t ^ (i - 2) * (v i ⬝ᵥ kronPow x i) := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht_nn ht_pos
    have ht0 : 0 < t := Set.mem_Ioi.mp ht_pos
    rw [← hscaled t ht0]
    exact div_nonneg ht_nn (by positivity)
  have hlim_tail : Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.Icc 3 d, t ^ (i - 2) * (v i ⬝ᵥ kronPow x i))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (∑ i ∈ Finset.Icc 3 d, (0 : ℝ) ^ (i - 2) * (v i ⬝ᵥ kronPow x i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hpos : 0 < i - 2 := by have := (Finset.mem_Icc.mp hi).1; omega
        simp [zero_pow hpos.ne']
    have hsum_tend : ∀ s : Finset ℕ, Tendsto (fun t : ℝ ↦
        ∑ i ∈ s, t ^ (i - 2) * (v i ⬝ᵥ kronPow x i)) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ i ∈ s, (0 : ℝ) ^ (i - 2) * (v i ⬝ᵥ kronPow x i))) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((((continuous_id.pow (i - 2)).mul continuous_const).tendsto 0).mono_left
          nhdsWithin_le_nhds).add ih
    have ht := hsum_tend (Finset.Icc 3 d)
    rwa [h0] at ht
  have hlim : Tendsto (fun t : ℝ ↦ x ⬝ᵥ (quadEnergyMat (v 2) *ᵥ x) +
        ∑ i ∈ Finset.Icc 3 d, t ^ (i - 2) * (v i ⬝ᵥ kronPow x i))
      (𝓝[>] (0 : ℝ)) (𝓝 (x ⬝ᵥ (quadEnergyMat (v 2) *ᵥ x))) := by
    simpa using tendsto_const_nhds.add hlim_tail
  exact ge_of_tendsto hlim hev_div

/-! ### 2. Exact degree-by-degree HJB polynomial decompositions -/

/-- **Exact degree-by-degree past HJB polynomial decomposition (Lemmas 1–3, Corollaries 1–2,
Theorem 1)**: when `2 ≤ d` and `v 2, ..., v d` are symmetric, `pastHJBOp` evaluated on
`polyEnergy d v` splits into the quadratic `pastAREResidual` form at degree `2`, the degree-`k`
linear systems `(pastLinearSysLHS *ᵥ v k - pastLinearSysRHS) ⬝ᵥ x^{[k]}` for `3 ≤ k ≤ d`, and an
explicit polynomial remainder supported strictly on degrees `k ∈ [d + 1, hjbMaxDeg]`. -/
theorem pastHJBOp_polyEnergy_expansion {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {v : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hv : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (v i)) :
    ∃ r : ∀ k : ℕ, Fin (n ^ k) → ℝ, ∀ x : Fin n → ℝ,
      pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) x =
        (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ x)) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
            (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ kronPow x k +
          ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
  let rF : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 2 : ℝ) • ∑ ip ∈ fIndexSet k with ip.1 ≤ d ∧ ip.2 ≤ sys.deg,
      fCouplingTerm sys v k ip.1 ip.2
  let rB : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 8 : ℝ) • ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
      if (j - 1) + (i - 1) = k then bCouplingTerm sys v k i j else 0
  let rG : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 8 : ℝ) • ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
      ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
        if i + j + o = k + 2 then gCouplingTerm sys v k pq.1 pq.2 i j else 0
  let rH : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 2 : ℝ) • ∑ pq ∈ hIndexSet k with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
      hCouplingTerm sys k pq.1 pq.2
  refine ⟨fun k ↦ rF k + rB k + rG k - η • rH k, fun x ↦ ?_⟩
  rw [pastHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
    PolyControlAffineSystem.toControlAffineSystem_inputMap,
    PolyControlAffineSystem.toControlAffineSystem_outputMap,
    coordGrad_polyEnergy_of_isSymmetricCoeff d hv x, PolyControlAffineSystem.polyDrift_def,
    dotProduct_add, polyDrift_linear_dot_polyEnergyGrad sys d hd hv x,
    kronPow_dot_polyEnergyGrad_f_split sys d hd hv x,
    polyInput_dot_polyEnergyGrad_sq sys d hd hv x]
  have hout := polyOutput_sq_eq sys d hd x
  have h2_eq :
      (1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (v 2) +
          quadEnergyMat (v 2) * sys.A) *ᵥ x)) +
        (1 / 2 : ℝ) * (x ⬝ᵥ ((quadEnergyMat (v 2) * sys.B * sys.Bᵀ *
          quadEnergyMat (v 2)) *ᵥ x)) -
        η * ((1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x))) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ x)) := by
    simp only [pastAREResidual_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  have hk_eq : ∀ k ∈ Finset.Icc 3 d,
      ((kWayLyapunov k sys.A)ᵀ *ᵥ v k) ⬝ᵥ kronPow x k +
        ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (v 2)))ᵀ *ᵥ v k +
          (1 / 4 : ℝ) • (rhsBSum sys v k + rhsGSum sys v k)) ⬝ᵥ kronPow x k +
        rhsFSum sys v k ⬝ᵥ kronPow x k -
        η * (rhsHSum sys k ⬝ᵥ kronPow x k) =
      (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ kronPow x k := by
    intro k _
    simp only [pastLinearSysLHS_def, kWayLyapunov_add, transpose_add, add_mulVec,
      pastLinearSysRHS_def, sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_add]
    ring
  have hrem_eq : ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        (rF k + rB k + rG k - η • rH k) ⬝ᵥ kronPow x k =
      ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rF k ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), (rB k + rG k) ⬝ᵥ kronPow x k -
        η * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rH k ⬝ᵥ kronPow x k := by
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  rw [hrem_eq]
  have hsum_k : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k sys.A)ᵀ *ᵥ v k) ⬝ᵥ kronPow x k +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (v 2)))ᵀ *ᵥ v k +
          (1 / 4 : ℝ) • (rhsBSum sys v k + rhsGSum sys v k)) ⬝ᵥ kronPow x k +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsFSum sys v k ⬝ᵥ kronPow x k -
      η * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ kronPow x k := by
    rw [show η * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, η * (rhsHSum sys k ⬝ᵥ kronPow x k) by
          rw [← Finset.mul_sum]; ring]
    rw [← mul_add, ← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl hk_eq
  calc _ = ((1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (v 2) +
          quadEnergyMat (v 2) * sys.A) *ᵥ x)) +
        (1 / 2 : ℝ) * (x ⬝ᵥ ((quadEnergyMat (v 2) * sys.B * sys.Bᵀ *
          quadEnergyMat (v 2)) *ᵥ x)) -
        η * ((1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x)))) +
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, ((kWayLyapunov k sys.A)ᵀ *ᵥ v k) ⬝ᵥ kronPow x k +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
          ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (v 2)))ᵀ *ᵥ v k +
            (1 / 4 : ℝ) • (rhsBSum sys v k + rhsGSum sys v k)) ⬝ᵥ kronPow x k +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsFSum sys v k ⬝ᵥ kronPow x k -
        η * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k)) +
      (∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rF k ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), (rB k + rG k) ⬝ᵥ kronPow x k -
        η * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rH k ⬝ᵥ kronPow x k) := by
          rw [show (η / 2 : ℝ) * (sys.polyOutput x ⬝ᵥ sys.polyOutput x) =
              η * ((1 / 2 : ℝ) * (sys.polyOutput x ⬝ᵥ sys.polyOutput x)) by ring, hout]
          dsimp [rF, rB, rG, rH] at *
          ring
    _ = _ := by rw [h2_eq, hsum_k]

/-- **Exact degree-by-degree future HJB polynomial decomposition (Theorem 2)**: when `2 ≤ d` and
`w 2, ..., w d` are symmetric, `futureHJBOp` evaluated on `polyEnergy d w` splits into the
quadratic `futureAREResidual` form at degree `2`, the degree-`k` linear systems
`(futureLinearSysLHS *ᵥ w k - futureLinearSysRHS) ⬝ᵥ x^{[k]}` for `3 ≤ k ≤ d`, and an explicit
polynomial remainder supported strictly on degrees `k ∈ [d + 1, hjbMaxDeg]`. -/
theorem futureHJBOp_polyEnergy_expansion {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {w : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hw : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (w i)) :
    ∃ r : ∀ k : ℕ, Fin (n ^ k) → ℝ, ∀ x : Fin n → ℝ,
      futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) x =
        (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ x)) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
            (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
              kronPow x k +
          ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
  let rF : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 2 : ℝ) • ∑ ip ∈ fIndexSet k with ip.1 ≤ d ∧ ip.2 ≤ sys.deg,
      fCouplingTerm sys w k ip.1 ip.2
  let rB : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 8 : ℝ) • ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
      if (j - 1) + (i - 1) = k then bCouplingTerm sys w k i j else 0
  let rG : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 8 : ℝ) • ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
      ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
        if i + j + o = k + 2 then gCouplingTerm sys w k pq.1 pq.2 i j else 0
  let rH : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    (1 / 2 : ℝ) • ∑ pq ∈ hIndexSet k with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
      hCouplingTerm sys k pq.1 pq.2
  refine ⟨fun k ↦ rF k - η • (rB k + rG k) + rH k, fun x ↦ ?_⟩
  rw [futureHJBOp_def, PolyControlAffineSystem.toControlAffineSystem_drift,
    PolyControlAffineSystem.toControlAffineSystem_inputMap,
    PolyControlAffineSystem.toControlAffineSystem_outputMap,
    coordGrad_polyEnergy_of_isSymmetricCoeff d hw x, PolyControlAffineSystem.polyDrift_def,
    dotProduct_add, polyDrift_linear_dot_polyEnergyGrad sys d hd hw x,
    kronPow_dot_polyEnergyGrad_f_split sys d hd hw x,
    polyOutput_sq_eq sys d hd x]
  have hin := polyInput_dot_polyEnergyGrad_sq sys d hd hw x
  have h2_eq :
      (1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (w 2) +
          quadEnergyMat (w 2) * sys.A) *ᵥ x)) -
        η * ((1 / 2 : ℝ) * (x ⬝ᵥ ((quadEnergyMat (w 2) * sys.B * sys.Bᵀ *
          quadEnergyMat (w 2)) *ᵥ x))) +
        (1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ x)) := by
    simp only [futureAREResidual_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hk_eq : ∀ k ∈ Finset.Icc 3 d,
      ((kWayLyapunov k sys.A)ᵀ *ᵥ w k) ⬝ᵥ kronPow x k -
        η * (((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (w 2)))ᵀ *ᵥ w k +
          (1 / 4 : ℝ) • (rhsBSum sys w k + rhsGSum sys w k)) ⬝ᵥ kronPow x k) +
        rhsFSum sys w k ⬝ᵥ kronPow x k +
        rhsHSum sys k ⬝ᵥ kronPow x k =
      (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ kronPow x k := by
    intro k _
    rw [futureLinearSysLHS_def,
      show sys.A - η • (sys.B * sys.Bᵀ * quadEnergyMat (w 2)) =
        sys.A + (-η) • (sys.B * sys.Bᵀ * quadEnergyMat (w 2)) by rw [sub_eq_add_neg, neg_smul],
      kWayLyapunov_add, kWayLyapunov_smul]
    simp only [transpose_add, transpose_smul, add_mulVec, smul_mulVec, futureLinearSysRHS_def,
      sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul, smul_add]
    ring
  have hrem_eq : ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        (rF k - η • (rB k + rG k) + rH k) ⬝ᵥ kronPow x k =
      ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rF k ⬝ᵥ kronPow x k -
        η * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), (rB k + rG k) ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rH k ⬝ᵥ kronPow x k := by
    simp only [smul_add, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hrem_eq]
  have hsum_k : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k sys.A)ᵀ *ᵥ w k) ⬝ᵥ kronPow x k -
      η * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (w 2)))ᵀ *ᵥ w k +
          (1 / 4 : ℝ) • (rhsBSum sys w k + rhsGSum sys w k)) ⬝ᵥ kronPow x k) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsFSum sys w k ⬝ᵥ kronPow x k +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
          kronPow x k := by
    rw [show η * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
          ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (w 2)))ᵀ *ᵥ w k +
            (1 / 4 : ℝ) • (rhsBSum sys w k + rhsGSum sys w k)) ⬝ᵥ kronPow x k) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, η *
          (((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (w 2)))ᵀ *ᵥ w k +
            (1 / 4 : ℝ) • (rhsBSum sys w k + rhsGSum sys w k)) ⬝ᵥ kronPow x k) by
          rw [← Finset.mul_sum]; ring]
    rw [← mul_sub, ← mul_add, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl hk_eq
  calc _ = ((1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (w 2) +
          quadEnergyMat (w 2) * sys.A) *ᵥ x)) -
        η * ((1 / 2 : ℝ) * (x ⬝ᵥ ((quadEnergyMat (w 2) * sys.B * sys.Bᵀ *
          quadEnergyMat (w 2)) *ᵥ x))) +
        (1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x))) +
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, ((kWayLyapunov k sys.A)ᵀ *ᵥ w k) ⬝ᵥ kronPow x k -
        η * ((1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
          ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (w 2)))ᵀ *ᵥ w k +
            (1 / 4 : ℝ) • (rhsBSum sys w k + rhsGSum sys w k)) ⬝ᵥ kronPow x k) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsFSum sys w k ⬝ᵥ kronPow x k +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k) +
      (∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rF k ⬝ᵥ kronPow x k -
        η * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), (rB k + rG k) ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), rH k ⬝ᵥ kronPow x k) := by
          rw [show (η / 2 : ℝ) * (((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d w x) ⬝ᵥ
              ((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d w x)) =
              η * ((1 / 2 : ℝ) * (((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d w x) ⬝ᵥ
                ((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d w x))) by ring, hin]
          dsimp [rF, rB, rG, rH] at *
          ring
    _ = _ := by rw [h2_eq, hsum_k]

/-! ### 3. Equivalence of HJB `o(‖x‖ ^ d)` vanishing and algebraic systems (Lemmas 1–3, Thms 1–2) -/

private lemma vecFlat_dotProduct_kronPow_two {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    reindexVec (sq n).symm (vecFlat Q) ⬝ᵥ kronPow x 2 = x ⬝ᵥ (Q *ᵥ x) := by
  have hx2 : kronPow x 2 = reindexVec (sq n).symm (kronVec x x) := by
    rw [kronPow_succ x 1]
    ext idx
    simp only [reindexVec_apply]
    obtain ⟨⟨a, b⟩, hab⟩ := finProdFinEquiv.surjective (Fin.cast (by ring : n ^ 2 = n ^ 1 * n) idx)
    have hb : Fin.cast (sq n) idx = finProdFinEquiv (Fin.cast (pow_one n) a, b) := by
      ext; simpa [finProdFinEquiv_apply_val, pow_one, sq] using (congr_arg Fin.val hab).symm
    rw [← hab, hb, kronVec_apply_finProdFinEquiv, kronVec_apply_finProdFinEquiv]
    have ha := congr_fun (kronPow_one x) (Fin.cast (pow_one n) a)
    rw [reindexVec_apply] at ha
    simpa using congr_arg (· * x b) ha
  rw [hx2, reindexVec_dotProduct, ← dotProduct_mulVec_eq_vecFlat_kronVec, dotProduct_comm]

/-- **Theorem 1 & Lemmas 1–3 (Past energy polynomial HJB equivalence)**: for symmetric coefficients
`v 2, ..., v d` (`2 ≤ d`), the past HJB PDE holds up to `o(‖x‖ ^ d)` as `x → 0` if and only if
`quadEnergyMat (v 2)` solves `pastAREResidual sys.A sys.B sys.C η V₂ = 0` and, for every degree
`k ∈ [3, d]`, `pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k` contracts to `0`
against every `x^{[k]}`. -/
theorem pastLinearSys_iff_pastHJBOp_isLittleO {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {v : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hv : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (v i)) :
    (pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d) ↔
      pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) = 0 ∧
        ∀ k ∈ Finset.Icc 3 d, ∀ x : Fin n → ℝ,
          (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ
            kronPow x k = 0 := by
  obtain ⟨r, hr⟩ := pastHJBOp_polyEnergy_expansion sys η d hd hv
  have h2_symm : (quadEnergyMat (v 2)).IsSymm :=
    (hv 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)).isSymm_quadEnergyMat
  have hres_symm : (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2))).IsSymm :=
    isSymm_pastAREResidual sys.A sys.B sys.C η h2_symm
  have hremO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
      r k ⬝ᵥ kronPow x k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ d :=
    sum_kronPow_isLittleO_of_gt (Nat.lt_succ_self d) r
  let c : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    if hk2 : k = 2 then
      reindexVec (congr_arg (n ^ ·) hk2.symm)
        ((1 / 2 : ℝ) • reindexVec (sq n).symm
          (vecFlat (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)))))
    else if k ∈ Finset.Icc 3 d then
      (1 / 2 : ℝ) • (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k)
    else 0
  have hc2_eq : ∀ x : Fin n → ℝ, c 2 ⬝ᵥ kronPow x 2 =
      (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ x)) := by
    intro x
    dsimp [c]
    rw [reindexVec_rfl, smul_dotProduct, smul_eq_mul, vecFlat_dotProduct_kronPow_two]
  have hc_sum : ∀ x : Fin n → ℝ,
      (∑ k ∈ Finset.Icc 2 d, c k ⬝ᵥ kronPow x k) =
        (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ x)) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
            (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ
              kronPow x k := by
    intro x
    rw [finset_Icc_split_two hd, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 d),
      hc2_eq x]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : k ≠ 2 := by have := (Finset.mem_Icc.mp hk).1; omega
    dsimp [c]
    rw [dite_eq_right hk3, ite_eq_left hk, smul_dotProduct, smul_eq_mul]
  constructor
  · intro hO
    have hlowO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 2 d, c k ⬝ᵥ kronPow x k) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
      have heq : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 2 d, c k ⬝ᵥ kronPow x k) =
          fun x ↦ pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) x -
            ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
        funext x; rw [hc_sum x, hr x]; ring
      rw [heq]; exact hO.sub hremO
    have hzero := forall_eq_zero_of_sum_kronPow_isLittleO (by decide : 1 ≤ 2) hlowO
    refine ⟨?_, ?_⟩
    · rw [← symm_quadForm_eq_zero_iff hres_symm]
      intro x
      have h2z := hzero 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_min hd hd⟩) x
      rw [hc2_eq x] at h2z
      linarith
    · intro k hk x
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hkz := hzero k (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hk).1; omega, le_min hkd hkd⟩) x
      have hk3 : k ≠ 2 := by have := (Finset.mem_Icc.mp hk).1; omega
      dsimp [c] at hkz
      rw [dite_eq_right hk3, ite_eq_left hk, smul_dotProduct, smul_eq_mul] at hkz
      linarith
  · rintro ⟨hare, hlin⟩
    have heq : pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =
        fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
      funext x
      rw [hr x, hare, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
      have h0 : (∑ k ∈ Finset.Icc 3 d,
          (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ
            kronPow x k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hlin k hk x
      rw [h0, mul_zero, zero_add]
    rw [heq]; exact hremO

/-- **Theorem 2 (Future energy polynomial HJB equivalence)**: for symmetric coefficients
`w 2, ..., w d` (`2 ≤ d`), the future HJB PDE holds up to `o(‖x‖ ^ d)` as `x → 0` if and only if
`quadEnergyMat (w 2)` solves `futureAREResidual sys.A sys.B sys.C η W₂ = 0` and, for every degree
`k ∈ [3, d]`, `futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k` contracts
to `0` against every `x^{[k]}`. -/
theorem futureLinearSys_iff_futureHJBOp_isLittleO {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {w : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hw : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (w i)) :
    (futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d) ↔
      futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) = 0 ∧
        ∀ k ∈ Finset.Icc 3 d, ∀ x : Fin n → ℝ,
          (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
            kronPow x k = 0 := by
  obtain ⟨r, hr⟩ := futureHJBOp_polyEnergy_expansion sys η d hd hw
  have h2_symm : (quadEnergyMat (w 2)).IsSymm :=
    (hw 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)).isSymm_quadEnergyMat
  have hres_symm : (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2))).IsSymm :=
    isSymm_futureAREResidual sys.A sys.B sys.C η h2_symm
  have hremO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
      r k ⬝ᵥ kronPow x k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ d :=
    sum_kronPow_isLittleO_of_gt (Nat.lt_succ_self d) r
  let c : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
    if hk2 : k = 2 then
      reindexVec (congr_arg (n ^ ·) hk2.symm)
        ((1 / 2 : ℝ) • reindexVec (sq n).symm
          (vecFlat (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)))))
    else if k ∈ Finset.Icc 3 d then
      (1 / 2 : ℝ) • (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k)
    else 0
  have hc2_eq : ∀ x : Fin n → ℝ, c 2 ⬝ᵥ kronPow x 2 =
      (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ x)) := by
    intro x
    dsimp [c]
    rw [reindexVec_rfl, smul_dotProduct, smul_eq_mul, vecFlat_dotProduct_kronPow_two]
  have hc_sum : ∀ x : Fin n → ℝ,
      (∑ k ∈ Finset.Icc 2 d, c k ⬝ᵥ kronPow x k) =
        (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ x)) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
            (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
              kronPow x k := by
    intro x
    rw [finset_Icc_split_two hd, Finset.sum_insert (by simp : (2 : ℕ) ∉ Finset.Icc 3 d),
      hc2_eq x]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : k ≠ 2 := by have := (Finset.mem_Icc.mp hk).1; omega
    dsimp [c]
    rw [dite_eq_right hk3, ite_eq_left hk, smul_dotProduct, smul_eq_mul]
  constructor
  · intro hO
    have hlowO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 2 d, c k ⬝ᵥ kronPow x k) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
      have heq : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 2 d, c k ⬝ᵥ kronPow x k) =
          fun x ↦ futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) x -
            ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
        funext x; rw [hc_sum x, hr x]; ring
      rw [heq]; exact hO.sub hremO
    have hzero := forall_eq_zero_of_sum_kronPow_isLittleO (by decide : 1 ≤ 2) hlowO
    refine ⟨?_, ?_⟩
    · rw [← symm_quadForm_eq_zero_iff hres_symm]
      intro x
      have h2z := hzero 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_min hd hd⟩) x
      rw [hc2_eq x] at h2z
      linarith
    · intro k hk x
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hkz := hzero k (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hk).1; omega, le_min hkd hkd⟩) x
      have hk3 : k ≠ 2 := by have := (Finset.mem_Icc.mp hk).1; omega
      dsimp [c] at hkz
      rw [dite_eq_right hk3, ite_eq_left hk, smul_dotProduct, smul_eq_mul] at hkz
      linarith
  · rintro ⟨hare, hlin⟩
    have heq : futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =
        fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
      funext x
      rw [hr x, hare, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
      have h0 : (∑ k ∈ Finset.Icc 3 d,
          (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
            kronPow x k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hlin k hk x
      rw [h0, mul_zero, zero_add]
    rw [heq]; exact hremO

/-- **Lemma 1 (Al'brekht degree-`2` quadratic equation, past energy)**: for any `d ≥ 2` and
symmetric coefficients `v 2, ..., v d`, the degree-`2` HJB condition
`pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =o[𝓝 0] (‖·‖ ^ 2)` holds if and only if
`quadEnergyMat (v 2)` solves the past $\mathcal{H}_\infty$ ARE
`pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) = 0` (independent of `v 3, ..., v d`
and of the nonlinear coefficients `F`, `G`, `H`). -/
theorem pastHJBOp_isLittleO_two_iff_pastAREResidual {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {v : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hv : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (v i)) :
    (pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ 2) ↔
      pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) = 0 := by
  obtain ⟨r, hr⟩ := pastHJBOp_polyEnergy_expansion sys η d hd hv
  have h2_symm : (quadEnergyMat (v 2)).IsSymm :=
    (hv 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)).isSymm_quadEnergyMat
  have hres_symm : (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2))).IsSymm :=
    isSymm_pastAREResidual sys.A sys.B sys.C η h2_symm
  have hmidO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 3 d,
      ((1 / 2 : ℝ) • (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k)) ⬝ᵥ
        kronPow x k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 :=
    sum_kronPow_isLittleO_of_gt (by decide : 2 < 3) _
  have hremO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
      r k ⬝ᵥ kronPow x k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 :=
    sum_kronPow_isLittleO_of_gt (by omega : 2 < d + 1) r
  have htailO : (fun x : Fin n → ℝ ↦
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 3 d,
        (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ kronPow x k) +
      ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 := by
    refine (hmidO.add hremO).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_dotProduct, smul_eq_mul]
  constructor
  · intro hO
    have hqO : (fun x : Fin n → ℝ ↦
        (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ x)))
        =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 := by
      have heq : (fun x : Fin n → ℝ ↦
          (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ x))) =
          fun x ↦ pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) x -
            ((1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 3 d,
              (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ kronPow x k) +
            ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k) := by
        funext x; rw [hr x]; ring
      rw [heq]; exact hO.sub htailO
    rw [← symm_quadForm_eq_zero_iff hres_symm]
    intro x
    let c : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
      if hk2 : k = 2 then
        reindexVec (congr_arg (n ^ ·) hk2.symm)
          ((1 / 2 : ℝ) • reindexVec (sq n).symm
            (vecFlat (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)))))
      else 0
    have hc_eq : (fun z : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 2 2, c k ⬝ᵥ kronPow z k) =
        fun z ↦ (1 / 2 : ℝ) *
          (z ⬝ᵥ (pastAREResidual sys.A sys.B sys.C η (quadEnergyMat (v 2)) *ᵥ z)) := by
      funext z
      rw [Finset.Icc_self, Finset.sum_singleton]
      dsimp [c]
      rw [reindexVec_rfl, smul_dotProduct, smul_eq_mul, vecFlat_dotProduct_kronPow_two]
    have hzero := forall_eq_zero_of_sum_kronPow_isLittleO (by decide : 1 ≤ 2) (hc_eq.symm ▸ hqO)
    have h2z := hzero 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) x
    have hval := congr_fun hc_eq x
    rw [Finset.Icc_self, Finset.sum_singleton] at hval
    rw [hval] at h2z
    linarith
  · intro hare
    have heq : pastHJBOp sys.toControlAffineSystem η (polyEnergy d v) =
        fun x : Fin n → ℝ ↦
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 3 d,
            (pastLinearSysLHS sys (v 2) k *ᵥ v k - pastLinearSysRHS sys η v k) ⬝ᵥ kronPow x k) +
          ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
      funext x
      rw [hr x, hare, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
    rw [heq]; exact htailO

/-- **Lemma 1 (Al'brekht degree-`2` quadratic equation, future energy)**: for any `d ≥ 2` and
symmetric coefficients `w 2, ..., w d`, the degree-`2` HJB condition
`futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =o[𝓝 0] (‖·‖ ^ 2)` holds if and only if
`quadEnergyMat (w 2)` solves `futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) = 0`. -/
theorem futureHJBOp_isLittleO_two_iff_futureAREResidual {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (η : ℝ) (d : ℕ) (hd : 2 ≤ d)
    {w : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hw : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (w i)) :
    (futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ 2) ↔
      futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) = 0 := by
  obtain ⟨r, hr⟩ := futureHJBOp_polyEnergy_expansion sys η d hd hw
  have h2_symm : (quadEnergyMat (w 2)).IsSymm :=
    (hw 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)).isSymm_quadEnergyMat
  have hres_symm : (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2))).IsSymm :=
    isSymm_futureAREResidual sys.A sys.B sys.C η h2_symm
  have hmidO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 3 d,
      ((1 / 2 : ℝ) • (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k)) ⬝ᵥ
        kronPow x k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 :=
    sum_kronPow_isLittleO_of_gt (by decide : 2 < 3) _
  have hremO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
      r k ⬝ᵥ kronPow x k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 :=
    sum_kronPow_isLittleO_of_gt (by omega : 2 < d + 1) r
  have htailO : (fun x : Fin n → ℝ ↦
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 3 d,
        (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ kronPow x k) +
      ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k) =o[𝓝 0]
        fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 := by
    refine (hmidO.add hremO).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_dotProduct, smul_eq_mul]
  constructor
  · intro hO
    have hqO : (fun x : Fin n → ℝ ↦
        (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ x)))
        =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ 2 := by
      have heq : (fun x : Fin n → ℝ ↦
          (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ x))) =
          fun x ↦ futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) x -
            ((1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 3 d,
              (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
                kronPow x k) +
            ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k) := by
        funext x; rw [hr x]; ring
      rw [heq]; exact hO.sub htailO
    rw [← symm_quadForm_eq_zero_iff hres_symm]
    intro x
    let c : ∀ k : ℕ, Fin (n ^ k) → ℝ := fun k ↦
      if hk2 : k = 2 then
        reindexVec (congr_arg (n ^ ·) hk2.symm)
          ((1 / 2 : ℝ) • reindexVec (sq n).symm
            (vecFlat (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)))))
      else 0
    have hc_eq : (fun z : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc 2 2, c k ⬝ᵥ kronPow z k) =
        fun z ↦ (1 / 2 : ℝ) *
          (z ⬝ᵥ (futureAREResidual sys.A sys.B sys.C η (quadEnergyMat (w 2)) *ᵥ z)) := by
      funext z
      rw [Finset.Icc_self, Finset.sum_singleton]
      dsimp [c]
      rw [reindexVec_rfl, smul_dotProduct, smul_eq_mul, vecFlat_dotProduct_kronPow_two]
    have hzero := forall_eq_zero_of_sum_kronPow_isLittleO (by decide : 1 ≤ 2) (hc_eq.symm ▸ hqO)
    have h2z := hzero 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) x
    have hval := congr_fun hc_eq x
    rw [Finset.Icc_self, Finset.sum_singleton] at hval
    rw [hval] at h2z
    linarith
  · intro hare
    have heq : futureHJBOp sys.toControlAffineSystem η (polyEnergy d w) =
        fun x : Fin n → ℝ ↦
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 3 d,
            (futureLinearSysLHS sys η (w 2) k *ᵥ w k - futureLinearSysRHS sys η w k) ⬝ᵥ
              kronPow x k) +
          ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d), r k ⬝ᵥ kronPow x k := by
      funext x
      rw [hr x, hare, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add]
    rw [heq]; exact htailO

end Papers.arxiv_2408_08970
