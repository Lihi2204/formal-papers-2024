module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Applications.SpatialSearch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spatial Search State-Preparation Circuits and Subspace Unitary Fidelity

Formalizes the quantum state-preparation circuits (`algo:unary_state_prep`,
`algo:one_hot_state_prep`, `appendix.tex:1250-1277`) and subspace unitary fidelity
(`appendix.tex:1330-1334`):

1. **Elementary unitary gates**: single-qubit `R_y(θ)` (`ryGateAt`), controlled-`R_y`
   (`ctrlRyGateAt`), and `CNOT` (`cnotGateAt`), proved unitary in `Matrix.unitaryGroup`.
2. **Repaired `algo:unary_state_prep` and `algo:one_hot_state_prep`**: sequential circuits
   preparing `∑ k, (a k : ℂ) • |code k⟩` from `|0..0⟩` (unary) and `|10..0⟩` (one-hot) for real
   unit vectors `∑ k, (a k)^2 = 1` (`0 ≤ a (Fin.last _)`), together with formal counterexamples
   for the printed denominator (`∑_{j=k}^{n+1}`), loop-bound (`k = 1..n` / `n + 1` output), and
   amplitude-index (`a'_{k+1}` vs. `a'_k`) errata.
3. **Subspace unitary fidelity (`appendix.tex:1332`)**: `subspaceUnitaryFidelity` with repaired
   normalization `1 / Fintype.card ι` (`1 / N^d`), proved `= 1` for exact embeddings, `≤ 1` for all
   isometries and unitaries, and exceeding `1` (`4/3 > 1` at `N = 2, d = 3`) under the printed
   `1 / (N * d)` normalization.

## Main declarations

- `Papers.arxiv_2401_08550.ryGateAt`, `ctrlRyGateAt`, `cnotGateAt`.
- `Papers.arxiv_2401_08550.unaryPrepCircuit`, `unaryPrepCircuit_spec`,
  `unaryPrep_printed_denominator_erratum`, `unaryPrep_loop_bounds_erratum`.
- `Papers.arxiv_2401_08550.oneHotPrepCircuit`, `oneHotPrepCircuit_spec`,
  `oneHotPrep_printed_erratum`.
- `Papers.arxiv_2401_08550.subspaceUnitaryFidelity`, `subspaceUnitaryFidelity_eq_one`,
  `subspaceUnitaryFidelity_le_one`, `subspaceFidelity_printed_denom_erratum`.

## Source correspondence

Corresponds to `arXiv:2401.08550v2`, `appendix.tex:1240-1279, 1330-1335`.

## Formalization notes

1. In `appendix.tex:1254` (`algo:unary_state_prep`), the printed loop `k = 1..n` accesses
   nonexistent qubit `n + 1` for `n` qubits (`n + 1` states) (`unaryPrep_loop_bounds_erratum`;
   `unaryPrep_printed_denominator_erratum` also records why the `∑_{j=k+1}^{n+1}` denominator is
   required).
2. In `appendix.tex:1272` (`algo:one_hot_state_prep`), the loop writes `a'_{k+1}` instead of `a'_k`
   (`oneHotPrep_printed_erratum`).
3. In `appendix.tex:1332`, the normalization factor is printed as `1 / (N * d)` instead of
   `1 / N^d`, giving `4 / 3 > 1` for exact identity evolution at `N = 2, d = 3`
   (`subspaceFidelity_printed_denom_erratum`).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. Elementary Unitary Gates (`R_y`, Controlled-`R_y`, `CNOT`) -/

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma commute_pauliZAt_pauliXAt {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    Commute (pauliZAt i) (pauliXAt j) := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (τ + Pi.single j (1 : ZMod 2))
      (fun ρ _ hρ ↦ by simp [pauliXAt_apply, hρ]) (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [pauliZAt_apply, hρ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [pauliZAt_apply, pauliXAt_apply, Pi.add_apply, Pi.single_eq_of_ne hij]
  by_cases h : σ = τ + Pi.single j (1 : ZMod 2)
  · subst h; simp
  · simp [h]

private lemma commute_pauliZAt_pauliYAt {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    Commute (pauliZAt i) (pauliYAt j) := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single (τ + Pi.single j (1 : ZMod 2))
      (fun ρ _ hρ ↦ by simp [pauliYAt_apply, hρ]) (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [pauliZAt_apply, hρ]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [pauliZAt_apply, pauliYAt_apply, Pi.add_apply, Pi.single_eq_of_ne hij]
  by_cases h : σ = τ + Pi.single j (1 : ZMod 2)
  · subst h; simp; ring
  · simp [h]

private lemma commute_numberOpAt_pauliXAt {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    Commute (numberOpAt i) (pauliXAt j) := by
  rw [numberOpAt_def]
  exact ((Commute.one_left _).sub_left (commute_pauliZAt_pauliXAt hij)).smul_left _

private lemma commute_numberOpAt_pauliYAt {q : ℕ} {i j : Fin q} (hij : i ≠ j) :
    Commute (numberOpAt i) (pauliYAt j) := by
  rw [numberOpAt_def]
  exact ((Commute.one_left _).sub_left (commute_pauliZAt_pauliYAt hij)).smul_left _

/-- Single-qubit rotation `R_y(θ) = cos(θ/2) I - i sin(θ/2) Y_j` on qubit `j : Fin q`. -/
def ryGateAt {q : ℕ} (j : Fin q) (θ : ℝ) : QubitOp q :=
  (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYAt j

theorem ryGateAt_def {q : ℕ} (j : Fin q) (θ : ℝ) :
    ryGateAt j θ =
      (Real.cos (θ / 2) : ℂ) • 1 - (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYAt j := by
  unfold ryGateAt; rfl

theorem ryGateAt_mem_unitaryGroup {q : ℕ} (j : Fin q) (θ : ℝ) :
    ryGateAt j θ ∈ Matrix.unitaryGroup (QubitBasis q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ryGateAt_def]
  have hdag : ((Real.cos (θ / 2) : ℂ) • (1 : QubitOp q) -
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYAt j)ᴴ =
      (Real.cos (θ / 2) : ℂ) • 1 + (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYAt j := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      (isHermitian_pauliYAt j).eq, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, neg_smul, sub_neg_eq_add]
  rw [hdag]
  calc ((Real.cos (θ / 2) : ℂ) • (1 : QubitOp q) -
          (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYAt j) *
        ((Real.cos (θ / 2) : ℂ) • 1 + (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYAt j)
      = ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) • (1 : QubitOp q) := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          pauliYAt_mul_self, smul_smul]
        ext σ τ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_add, Complex.ofReal_pow]
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; simp

theorem ryGateAt_mulVec_single {q : ℕ} (j : Fin q) (θ : ℝ) (σ : QubitBasis q) :
    ryGateAt j θ *ᵥ Pi.single σ (1 : ℂ) =
      if σ j = 0 then
        (Real.cos (θ / 2) : ℂ) • Pi.single σ 1 +
          (Real.sin (θ / 2) : ℂ) • Pi.single (σ + Pi.single j 1) 1
      else
        -(Real.sin (θ / 2) : ℂ) • Pi.single (σ + Pi.single j 1) 1 +
          (Real.cos (θ / 2) : ℂ) • Pi.single σ 1 := by
  ext τ
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, ryGateAt_def,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, pauliYAt_apply,
    smul_eq_mul, smul_eq_mul]
  have hne : σ ≠ σ + Pi.single j (1 : ZMod 2) := fun h ↦ by
    have hbit := congrFun h j; simp [Pi.single_eq_same] at hbit
  rcases zmod2_cases' (σ j) with h0 | h1
  · simp only [h0, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_one,
      ZMod.val_zero, pow_zero]
    by_cases h1 : τ = σ <;> by_cases h2 : τ = σ + Pi.single j 1
    · exact absurd (h1.symm.trans h2) hne
    · subst h1; simp [hne]
    · subst h2
      simp only [hne.symm, ↓reduceIte, mul_zero, zero_sub, zero_add, mul_one]
      calc -(Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.I) =
            -(Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) := by ring
        _ = (Real.sin (θ / 2) : ℂ) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    · simp [h1, h2]
  · simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, show (1 : ZMod 2).val = 1 by rfl, pow_one, neg_smul,
      Pi.neg_apply]
    by_cases h1 : τ = σ <;> by_cases h2 : τ = σ + Pi.single j 1
    · exact absurd (h1.symm.trans h2) hne
    · subst h1; simp [hne]
    · subst h2
      simp only [hne.symm, ↓reduceIte, mul_zero, zero_sub, add_zero, mul_one]
      calc -(Complex.I * (Real.sin (θ / 2) : ℂ) * (Complex.I * -1)) =
            (Complex.I * Complex.I) * (Real.sin (θ / 2) : ℂ) := by ring
        _ = -(Real.sin (θ / 2) : ℂ) := by rw [Complex.I_mul_I, neg_one_mul]
    · simp [h1, h2]

/-- Controlled `R_y(θ)` gate on target qubit `t` controlled on control qubit `c` (`c ≠ t`). -/
def ctrlRyGateAt {q : ℕ} (c t : Fin q) (θ : ℝ) : QubitOp q :=
  (1 - numberOpAt c) + numberOpAt c * ryGateAt t θ

theorem ctrlRyGateAt_def {q : ℕ} (c t : Fin q) (θ : ℝ) :
    ctrlRyGateAt c t θ = (1 - numberOpAt c) + numberOpAt c * ryGateAt t θ := by
  unfold ctrlRyGateAt; rfl

theorem ctrlRyGateAt_mem_unitaryGroup {q : ℕ} {c t : Fin q} (hct : c ≠ t) (θ : ℝ) :
    ctrlRyGateAt c t θ ∈ Matrix.unitaryGroup (QubitBasis q) ℂ := by
  have hcomm : Commute (numberOpAt c) (ryGateAt t θ) := by
    rw [ryGateAt_def]
    exact ((Commute.one_right (numberOpAt c)).smul_right _).sub_right
      ((commute_numberOpAt_pauliYAt hct).smul_right _)
  have hcomm_dag : Commute (numberOpAt c) (ryGateAt t θ)ᴴ := by
    rw [commute_iff_eq]
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simpa only [Matrix.conjTranspose_mul, (isHermitian_numberOpAt c).eq] using h.symm
  have hunit := Matrix.mem_unitaryGroup_iff.mp (ryGateAt_mem_unitaryGroup t θ)
  simp only [Matrix.star_eq_conjTranspose] at hunit
  have hnc : (1 - numberOpAt c) * numberOpAt c = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, numberOpAt_mul_self, sub_self]
  have hcn : numberOpAt c * (1 - numberOpAt c) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, numberOpAt_mul_self, sub_self]
  have h1c : (1 - numberOpAt c) * (1 - numberOpAt c) = 1 - numberOpAt c := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, numberOpAt_mul_self]
    abel
  have ht1 : (1 - numberOpAt c) * (numberOpAt c * ryGateAt t θ)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, (isHermitian_numberOpAt c).eq, ← hcomm_dag.eq,
      ← Matrix.mul_assoc, hnc, Matrix.zero_mul]
  have ht2 : (numberOpAt c * ryGateAt t θ) * (1 - numberOpAt c) = 0 := by
    rw [hcomm.eq, Matrix.mul_assoc, hcn, Matrix.mul_zero]
  have ht3 : (numberOpAt c * ryGateAt t θ) * (numberOpAt c * ryGateAt t θ)ᴴ = numberOpAt c := by
    rw [Matrix.conjTranspose_mul, (isHermitian_numberOpAt c).eq,
      Matrix.mul_assoc (numberOpAt c) (ryGateAt t θ),
      ← Matrix.mul_assoc (ryGateAt t θ) ((ryGateAt t θ)ᴴ) (numberOpAt c),
      hunit, Matrix.one_mul, numberOpAt_mul_self]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrlRyGateAt_def,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (isHermitian_numberOpAt c).eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1c, ht1, ht2,
    ht3]
  abel

theorem ctrlRyGateAt_mulVec_single {q : ℕ} {c t : Fin q} (hct : c ≠ t) (θ : ℝ)
    (σ : QubitBasis q) :
    ctrlRyGateAt c t θ *ᵥ Pi.single σ (1 : ℂ) =
      if σ c = 1 then ryGateAt t θ *ᵥ Pi.single σ 1 else Pi.single σ 1 := by
  have hcomm : Commute (numberOpAt c) (ryGateAt t θ) := by
    rw [ryGateAt_def]
    exact ((Commute.one_right (numberOpAt c)).smul_right _).sub_right
      ((commute_numberOpAt_pauliYAt hct).smul_right _)
  rw [ctrlRyGateAt_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    hcomm.eq, ← Matrix.mulVec_mulVec]
  have hns : numberOpAt c *ᵥ Pi.single σ (1 : ℂ) = if σ c = 1 then Pi.single σ 1 else 0 := by
    ext τ; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      numberOpAt_apply]
    by_cases hst : τ = σ <;> by_cases hc : σ c = 1 <;> simp [hst, hc]
  rw [hns]
  by_cases hc : σ c = 1
  · simp [hc]
  · simp [hc, Matrix.mulVec_zero]

/-- `CNOT` gate flipping target qubit `t` controlled on control qubit `c` (`c ≠ t`). -/
def cnotGateAt {q : ℕ} (c t : Fin q) : QubitOp q :=
  (1 - numberOpAt c) + numberOpAt c * pauliXAt t

theorem cnotGateAt_def {q : ℕ} (c t : Fin q) :
    cnotGateAt c t = (1 - numberOpAt c) + numberOpAt c * pauliXAt t := by
  unfold cnotGateAt; rfl

theorem cnotGateAt_mem_unitaryGroup {q : ℕ} {c t : Fin q} (hct : c ≠ t) :
    cnotGateAt c t ∈ Matrix.unitaryGroup (QubitBasis q) ℂ := by
  have hcomm := commute_numberOpAt_pauliXAt hct
  have hnc : (1 - numberOpAt c) * numberOpAt c = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, numberOpAt_mul_self, sub_self]
  have hcn : numberOpAt c * (1 - numberOpAt c) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, numberOpAt_mul_self, sub_self]
  have h1c : (1 - numberOpAt c) * (1 - numberOpAt c) = 1 - numberOpAt c := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, numberOpAt_mul_self]
    abel
  have ht1 : (1 - numberOpAt c) * (numberOpAt c * pauliXAt t)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, (isHermitian_numberOpAt c).eq, (isHermitian_pauliXAt t).eq,
      ← hcomm.eq, ← Matrix.mul_assoc, hnc, Matrix.zero_mul]
  have ht2 : (numberOpAt c * pauliXAt t) * (1 - numberOpAt c) = 0 := by
    rw [hcomm.eq, Matrix.mul_assoc, hcn, Matrix.mul_zero]
  have ht3 : (numberOpAt c * pauliXAt t) * (numberOpAt c * pauliXAt t)ᴴ = numberOpAt c := by
    rw [Matrix.conjTranspose_mul, (isHermitian_numberOpAt c).eq, (isHermitian_pauliXAt t).eq,
      Matrix.mul_assoc (numberOpAt c) (pauliXAt t),
      ← Matrix.mul_assoc (pauliXAt t) (pauliXAt t) (numberOpAt c),
      pauliXAt_mul_self, Matrix.one_mul, numberOpAt_mul_self]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnotGateAt_def,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (isHermitian_numberOpAt c).eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1c, ht1, ht2,
    ht3]
  abel

theorem cnotGateAt_mulVec_single {q : ℕ} {c t : Fin q} (hct : c ≠ t) (σ : QubitBasis q) :
    cnotGateAt c t *ᵥ Pi.single σ (1 : ℂ) =
      if σ c = 1 then Pi.single (σ + Pi.single t 1) 1 else Pi.single σ 1 := by
  rw [cnotGateAt_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    (commute_numberOpAt_pauliXAt hct).eq, ← Matrix.mulVec_mulVec]
  have hns : numberOpAt c *ᵥ Pi.single σ (1 : ℂ) = if σ c = 1 then Pi.single σ 1 else 0 := by
    ext τ; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      numberOpAt_apply]
    by_cases hst : τ = σ <;> by_cases hc : σ c = 1 <;> simp [hst, hc]
  rw [hns]
  by_cases hc : σ c = 1
  · simp only [hc, ↓reduceIte, sub_self, zero_add]
    ext τ; rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, pauliXAt_apply,
      Pi.single_apply, eq_comm]
  · simp [hc, Matrix.mulVec_zero]

/-! ### 2. Repaired `algo:unary_state_prep` and Errata (`appendix.tex:1250-1258`) -/

private lemma arccos_cos_sin {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.cos ((2 * Real.arccos x) / 2) = x ∧
      Real.sin ((2 * Real.arccos x) / 2) = Real.sqrt (1 - x ^ 2) := by
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact ⟨Real.cos_arccos hx.1 hx.2, Real.sin_arccos x⟩

/-- Repaired rotation parameter `a'_k = a_k / √(∑_{j ≥ k} a_j^2)` (with `0 ↦ 1` guard when the
tail norm vanishes). -/
def tailNormRatio {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  let tail : ℝ := ∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0
  if hk : k < n then if tail = 0 then 1 else a ⟨k, hk⟩ / Real.sqrt tail else 1

private lemma tailNormRatio_mem_Icc {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :
    tailNormRatio a k ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold tailNormRatio
  dsimp only
  split_ifs with hk ht
  · exact ⟨by norm_num, by norm_num⟩
  · have hsum_nonneg : 0 ≤ ∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0 :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
    have hsum_pos : 0 < ∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0 :=
      lt_of_le_of_ne hsum_nonneg (Ne.symm ht)
    have hle : a ⟨k, hk⟩ ^ 2 ≤ ∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0 := by
      have hterm : a ⟨k, hk⟩ ^ 2 = (if k ≤ (⟨k, hk⟩ : Fin n).1 then a ⟨k, hk⟩ ^ 2 else 0) := by
        simp
      rw [hterm]
      exact Finset.single_le_sum (f := fun j : Fin n ↦ if k ≤ j.1 then a j ^ 2 else 0)
        (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ _)
    have hsqrt_pos : 0 < Real.sqrt (∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0) :=
      Real.sqrt_pos.mpr hsum_pos
    have hsq : |a ⟨k, hk⟩| ≤ Real.sqrt (∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
    exact abs_le.mp (by rw [abs_div, abs_of_pos hsqrt_pos]; exact (div_le_one hsqrt_pos).mpr hsq)
  · exact ⟨by norm_num, by norm_num⟩

/-- Repaired sequential unary state-preparation circuit (`algo:unary_state_prep`,
`appendix.tex:1250-1258`) on `n` qubits for `n + 1` amplitudes `a : Fin (n + 1) → ℝ`:
for `n = 0` it is `1`; for `n ≥ 1`, applies `R_y(2 arccos a_0)` to qubit `0`, followed by
controlled `R_y(2 arccos (a'_k))` on qubit `k` controlled on qubit `k - 1` for `k = 1 .. n - 1`
(stored left-to-right via matrix multiplication). -/
def unaryPrepStep {n : ℕ} (a : Fin (n + 1) → ℝ) : (m : ℕ) → m ≤ n → QubitOp n
  | 0, _ => 1
  | 1, hn => ryGateAt ⟨0, by omega⟩ (2 * Real.arccos (tailNormRatio a 0))
  | m + 2, hn =>
      ctrlRyGateAt ⟨m, by omega⟩ ⟨m + 1, by omega⟩
          (2 * Real.arccos (tailNormRatio a (m + 1))) *
        unaryPrepStep a (m + 1) (by omega)

/-- Full unary state-preparation unitary circuit `U_unary` on `n` qubits. -/
def unaryPrepCircuit {n : ℕ} (a : Fin (n + 1) → ℝ) : QubitOp n :=
  unaryPrepStep a n le_rfl

theorem unaryPrepCircuit_mem_unitaryGroup {n : ℕ} (a : Fin (n + 1) → ℝ) :
    unaryPrepCircuit a ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ n),
      unaryPrepStep a m hm ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := fun m hm ↦ by
    induction m with
    | zero => exact one_mem _
    | succ k ih =>
      cases k with
      | zero => exact ryGateAt_mem_unitaryGroup _ _
      | succ r =>
        exact mul_mem
          (ctrlRyGateAt_mem_unitaryGroup (by simp [Fin.ext_iff]) _) (ih (by omega))
  exact hstep n le_rfl

private lemma unaryCode_step_add {n : ℕ} {m : ℕ} (hm : m < n) :
    unaryCode (n + 1) ⟨m, by omega⟩ + Pi.single ⟨m, hm⟩ (1 : ZMod 2) =
      unaryCode (n + 1) ⟨m + 1, by omega⟩ := by
  ext i
  simp only [Pi.add_apply, unaryCode_apply, Pi.single_apply, Fin.ext_iff]
  by_cases hi : i.1 = m
  · subst hi; simp [show i.1 < i.1 + 1 by omega]
  · simp [hi, show i.1 < m ↔ i.1 < m + 1 by omega]

private lemma unaryTail_decomp {n : ℕ} (a : Fin (n + 1) → ℝ) {k : ℕ} (hk : k < n) :
    (∑ j : Fin (n + 1), if k ≤ j.1 then a j ^ 2 else 0) =
      a ⟨k, by omega⟩ ^ 2 + ∑ j : Fin (n + 1), if k + 1 ≤ j.1 then a j ^ 2 else 0 := by
  have hpart : ∀ j : Fin (n + 1), (if k ≤ j.1 then a j ^ 2 else 0) =
      (if j = ⟨k, by omega⟩ then a j ^ 2 else 0) + (if k + 1 ≤ j.1 then a j ^ 2 else 0) :=
    fun j ↦ by
      by_cases h1 : j = ⟨k, by omega⟩
      · subst h1; simp
      · have hne : j.1 ≠ k := fun h ↦ h1 (Fin.ext h)
        by_cases hk1 : k + 1 ≤ j.1 <;> simp [h1, show k ≤ j.1 ↔ k + 1 ≤ j.1 by omega, hk1]
  rw [Finset.sum_congr rfl fun j _ ↦ hpart j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Repaired exactness theorem for `algo:unary_state_prep` (`appendix.tex:1250-1258`):
for any real unit vector `a : Fin (n + 1) → ℝ` with `∑ k, a k ^ 2 = 1` and `0 ≤ a (Fin.last n)`,
`unaryPrepCircuit a` maps `|0...0⟩` (`unaryCode (n + 1) 0`) to `∑ k, (a k : ℂ) • |u_k⟩`. -/
theorem unaryPrepCircuit_spec {n : ℕ} (a : Fin (n + 1) → ℝ)
    (hunit : ∑ k : Fin (n + 1), a k ^ 2 = 1) (hlast : 0 ≤ a (Fin.last n)) :
    unaryPrepCircuit a *ᵥ Pi.single (unaryCode (n + 1) 0) (1 : ℂ) =
      ∑ k : Fin (n + 1), (a k : ℂ) • Pi.single (unaryCode (n + 1) k) 1 := by
  have hinv : ∀ (m : ℕ) (hm : m ≤ n),
      unaryPrepStep a m hm *ᵥ Pi.single (unaryCode (n + 1) 0) (1 : ℂ) =
        (∑ j : Fin m, (a ⟨j.1, by omega⟩ : ℂ) • Pi.single (unaryCode (n + 1) ⟨j.1, by omega⟩) 1) +
          (Real.sqrt (∑ j : Fin (n + 1), if m ≤ j.1 then a j ^ 2 else 0) : ℂ) •
            Pi.single (unaryCode (n + 1) ⟨m, by omega⟩) 1 := fun m hm ↦ by
    induction m with
    | zero =>
      rw [unaryPrepStep, Matrix.one_mulVec, Fin.sum_univ_zero, zero_add]
      have hsum : (∑ j : Fin (n + 1), if 0 ≤ j.1 then a j ^ 2 else 0) = 1 := by
        simpa using hunit
      rw [hsum, Real.sqrt_one, Complex.ofReal_one, one_smul]
      rfl
    | succ k ih =>
      cases k with
      | zero =>
        have hn0 : 0 < n := hm
        rw [unaryPrepStep, ryGateAt_mulVec_single]
        have h0 : unaryCode (n + 1) 0 ⟨0, hn0⟩ = 0 := by simp [unaryCode_apply]
        have hcs := arccos_cos_sin (tailNormRatio_mem_Icc a 0)
        rw [hcs.1, hcs.2]
        have ht0 : (∑ j : Fin (n + 1), if 0 ≤ j.1 then a j ^ 2 else 0) = 1 := by
          simpa using hunit
        have hrat0 : tailNormRatio a 0 = a 0 := by
          unfold tailNormRatio
          simp only [ht0, Nat.zero_lt_succ, ↓reduceDIte, one_ne_zero, ↓reduceIte,
            Real.sqrt_one, div_one]
          rfl
        rw [hrat0, h0]
        simp only [↓reduceIte]
        have hsum_0 : (∑ j : Fin (0 + 1), (a ⟨j.1, by omega⟩ : ℂ) •
            Pi.single (unaryCode (n + 1) ⟨j.1, by omega⟩) 1) =
            (a 0 : ℂ) • Pi.single (unaryCode (n + 1) 0) 1 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
        have hsum0 : a 0 ^ 2 +
            (∑ j : Fin (n + 1), if 1 ≤ j.1 then a j ^ 2 else 0) = 1 := by
          have htd := unaryTail_decomp a hn0
          change (∑ j : Fin (n + 1), if 0 ≤ j.1 then a j ^ 2 else 0) =
            a 0 ^ 2 + (∑ j : Fin (n + 1), if 1 ≤ j.1 then a j ^ 2 else 0) at htd
          linarith [hunit, ht0, htd]
        have h1sub : 1 - a 0 ^ 2 = (∑ j : Fin (n + 1), if 1 ≤ j.1 then a j ^ 2 else 0) := by
          linarith [hsum0]
        rw [hsum_0, h1sub, show unaryCode (n + 1) 0 + Pi.single ⟨0, hn0⟩ (1 : ZMod 2) =
            unaryCode (n + 1) ⟨0 + 1, by omega⟩ from unaryCode_step_add (m := 0) hn0]
      | succ r =>
        let tail : ℝ := ∑ j : Fin (n + 1), if r + 1 ≤ j.1 then a j ^ 2 else 0
        have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
        have hih := ih (by omega)
        rw [unaryPrepStep, ← Matrix.mulVec_mulVec, hih, Matrix.mulVec_add, Matrix.mulVec_sum,
          Matrix.mulVec_smul]
        simp_rw [Matrix.mulVec_smul]
        have hleft : (∑ j : Fin (r + 1), (a ⟨j.1, by omega⟩ : ℂ) •
            (ctrlRyGateAt ⟨r, by omega⟩ ⟨r + 1, by omega⟩
              (2 * Real.arccos (tailNormRatio a (r + 1))) *ᵥ
              Pi.single (unaryCode (n + 1) ⟨j.1, by omega⟩) 1)) =
            ∑ j : Fin (r + 1), (a ⟨j.1, by omega⟩ : ℂ) •
              Pi.single (unaryCode (n + 1) ⟨j.1, by omega⟩) 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [ctrlRyGateAt_mulVec_single (by simp [Fin.ext_iff])]
          have hjc : unaryCode (n + 1) ⟨j.1, by omega⟩ ⟨r, by omega⟩ = 0 := by
            have := j.isLt
            simp [unaryCode_apply, show ¬ r < j.1 by omega]
          simp only [hjc, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
        rw [hleft, ctrlRyGateAt_mulVec_single (by simp [Fin.ext_iff])]
        have hrc : unaryCode (n + 1) ⟨r + 1, by omega⟩ ⟨r, by omega⟩ = 1 := by
          simp [unaryCode_apply]
        have hrt : unaryCode (n + 1) ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ = 0 := by
          simp [unaryCode_apply]
        rw [hrc]; simp only [↓reduceIte]; rw [ryGateAt_mulVec_single, hrt]; simp only [↓reduceIte]
        have hcs := arccos_cos_sin (tailNormRatio_mem_Icc a (r + 1))
        rw [hcs.1, hcs.2]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        rw [add_assoc]
        congr 1
        rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          unaryCode_step_add (m := r + 1) (by omega)]
        have h1 : Real.sqrt tail * tailNormRatio a (r + 1) = a ⟨r + 1, by omega⟩ := by
          unfold tailNormRatio
          dsimp only
          simp only [show r + 1 < n + 1 by omega, ↓reduceDIte]
          by_cases ht0 : tail = 0
          · have ha0 : a ⟨r + 1, by omega⟩ = 0 := by
              have hle : a ⟨r + 1, by omega⟩ ^ 2 ≤ tail := by
                have hterm : a ⟨r + 1, by omega⟩ ^ 2 =
                    (if r + 1 ≤ (⟨r + 1, by omega⟩ : Fin (n + 1)).1 then
                      a ⟨r + 1, by omega⟩ ^ 2 else 0) := by simp
                rw [hterm]
                exact Finset.single_le_sum
                  (f := fun j : Fin (n + 1) ↦ if r + 1 ≤ j.1 then a j ^ 2 else 0)
                  (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ _)
              have hsq0 : a ⟨r + 1, by omega⟩ ^ 2 = 0 := le_antisymm (ht0 ▸ hle) (sq_nonneg _)
              exact sq_eq_zero_iff.mp hsq0
            simp [ht0, ha0]
          · simp only [show (∑ j : Fin (n + 1), if r + 1 ≤ j.1 then a j ^ 2 else 0) = tail
              from rfl, ht0, ↓reduceIte]
            have hsp : 0 < Real.sqrt tail :=
              Real.sqrt_pos.mpr (lt_of_le_of_ne htail_nn (Ne.symm ht0))
            field_simp [hsp.ne']
        have h2 : Real.sqrt tail * Real.sqrt (1 - tailNormRatio a (r + 1) ^ 2) =
            Real.sqrt (∑ j : Fin (n + 1), if r + 1 + 1 ≤ j.1 then a j ^ 2 else 0) := by
          have h1m : 0 ≤ 1 - tailNormRatio a (r + 1) ^ 2 := by
            have hb := tailNormRatio_mem_Icc a (r + 1)
            nlinarith [hb.1, hb.2]
          have hmul : 0 ≤ Real.sqrt tail * Real.sqrt (1 - tailNormRatio a (r + 1) ^ 2) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hmul, mul_pow, Real.sq_sqrt htail_nn, Real.sq_sqrt h1m]
          have h1sq : tail * (1 - tailNormRatio a (r + 1) ^ 2) =
              tail - (Real.sqrt tail * tailNormRatio a (r + 1)) ^ 2 := by
            rw [mul_sub, mul_one, mul_pow, Real.sq_sqrt htail_nn]
          rw [h1sq, h1]
          have htail_eq : tail = a ⟨r + 1, by omega⟩ ^ 2 +
              ∑ j : Fin (n + 1), if r + 1 + 1 ≤ j.1 then a j ^ 2 else 0 :=
            unaryTail_decomp a (by omega)
          rw [htail_eq, add_sub_cancel_left]
        have htail_def : (∑ j : Fin (n + 1), if r + 1 ≤ j.1 then a j ^ 2 else 0) = tail := rfl
        rw [htail_def, h1, h2]; rfl
  have hfin := hinv n le_rfl
  unfold unaryPrepCircuit
  have htail_last : (∑ j : Fin (n + 1), if n ≤ j.1 then a j ^ 2 else 0) = a (Fin.last n) ^ 2 := by
    rw [Finset.sum_eq_single (Fin.last n) (fun j _ hj ↦ by
      have : j.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hj (Fin.ext h))
      simp [show ¬ n ≤ j.1 by omega]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hfin, htail_last, Real.sqrt_sq hlast, Fin.sum_univ_castSucc]
  congr 1

/-- Erratum witness 1 for `algo:unary_state_prep` (`appendix.tex:1255`): using the printed
denominator `∑_{j=k}^{n+1} |a_j|^2` instead of `∑_{j=k+1}^{n+1} |a_j|^2` for the `n = 2` (`3`-state)
uniform superposition `a = (1/√3, 1/√3, 1/√3)` fails to prepare `|u₁⟩` with amplitude `1/√3`,
producing `√2 / 3 ≠ 1/√3`. -/
theorem unaryPrep_printed_denominator_erratum :
    let a : Fin 3 → ℝ := fun _ ↦ 1 / Real.sqrt 3
    let a2_printed : ℝ := a 1 / Real.sqrt (∑ j : Fin 3, a j ^ 2)
    let U_printed : QubitOp 2 :=
      ctrlRyGateAt 0 1 (2 * Real.arccos a2_printed) * ryGateAt 0 (2 * Real.arccos (a 0))
    (∑ j : Fin 3, a j ^ 2 = 1) ∧
    (U_printed *ᵥ Pi.single (unaryCode 3 0) 1) (unaryCode 3 1) = (Real.sqrt 2 / 3 : ℂ) ∧
    (U_printed *ᵥ Pi.single (unaryCode 3 0) 1) (unaryCode 3 1) ≠ (a 1 : ℂ) := by
  intro a a2_printed U_printed
  have hsum : ∑ j : Fin 3, a j ^ 2 = 1 := by simp [a]
  have ha0 : a 0 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h0 : 0 ≤ a 0 := by dsimp [a]; positivity
    exact ⟨by linarith, div_le_one_of_le₀ h1 (by positivity)⟩
  have ha2p : a2_printed = 1 / Real.sqrt 3 := by
    simp [a2_printed, a]
  have h0_eq : ryGateAt 0 (2 * Real.arccos (a 0)) *ᵥ Pi.single (unaryCode 3 0) (1 : ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) • Pi.single (unaryCode 3 0) 1 +
        ((Real.sqrt (2 / 3) : ℝ) : ℂ) • Pi.single (unaryCode 3 1) 1 := by
    rw [ryGateAt_mulVec_single]
    have hc : unaryCode 3 0 0 = 0 := by simp [unaryCode_apply]
    have hcs := arccos_cos_sin ha0
    rw [hc, hcs.1, hcs.2]
    simp only [↓reduceIte]
    have hsqrt : Real.sqrt (1 - a 0 ^ 2) = Real.sqrt (2 / 3) := by
      congr 1; simp [a]; norm_num
    have hadd : unaryCode 3 0 + Pi.single (0 : Fin 2) (1 : ZMod 2) = unaryCode 3 1 :=
      unaryCode_step_add (n := 2) (m := 0) (by omega)
    rw [hsqrt, hadd]
  have hfull : U_printed *ᵥ Pi.single (unaryCode 3 0) (1 : ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) • Pi.single (unaryCode 3 0) 1 +
        ((Real.sqrt 2 / 3 : ℝ) : ℂ) • Pi.single (unaryCode 3 1) 1 +
        ((Real.sqrt (2 / 3) * Real.sqrt (2 / 3) : ℝ) : ℂ) • Pi.single (unaryCode 3 2) 1 := by
    dsimp only [U_printed]
    rw [← Matrix.mulVec_mulVec, h0_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ctrlRyGateAt_mulVec_single (by decide), ctrlRyGateAt_mulVec_single (by decide)]
    have hc0 : unaryCode 3 0 (0 : Fin 2) = 0 := by simp [unaryCode_apply]
    have hc1 : unaryCode 3 1 (0 : Fin 2) = 1 := by simp [unaryCode_apply]
    have hc1' : unaryCode 3 1 (1 : Fin 2) = 0 := by simp [unaryCode_apply]
    rw [hc0, hc1]; simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
      ryGateAt_mulVec_single, hc1']
    have ha2m : a2_printed ∈ Set.Icc (-1 : ℝ) 1 := by rwa [ha2p]
    have hcs := arccos_cos_sin ha2m
    rw [hcs.1, hcs.2, ha2p]
    have hsqrt : Real.sqrt (1 - (1 / Real.sqrt 3) ^ 2) = Real.sqrt (2 / 3) := by
      congr 1; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hprod : Real.sqrt (2 / 3) * (1 / Real.sqrt 3) = Real.sqrt 2 / 3 := by
      rw [Real.sqrt_div (by norm_num), div_mul_div_comm, mul_one,
        Real.mul_self_sqrt (by norm_num)]
    have hadd2 : unaryCode 3 1 + Pi.single (1 : Fin 2) (1 : ZMod 2) = unaryCode 3 2 :=
      unaryCode_step_add (n := 2) (m := 1) (by omega)
    rw [hsqrt, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hprod,
      hadd2, ← add_assoc]
  have hval : (U_printed *ᵥ Pi.single (unaryCode 3 0) 1) (unaryCode 3 1) =
      ((Real.sqrt 2 / 3 : ℝ) : ℂ) := by
    rw [hfull]
    have h01 : unaryCode 3 1 ≠ unaryCode 3 0 := fun h ↦ by
      have := (unaryCode_injective 3 h); contradiction
    have h21 : unaryCode 3 1 ≠ unaryCode 3 2 := fun h ↦ by
      have := (unaryCode_injective 3 h); contradiction
    simp [h01, h21]
  refine ⟨hsum, by simpa using hval, fun hne ↦ ?_⟩
  rw [hval] at hne
  have hre := congrArg Complex.re hne
  simp only [a, Complex.ofReal_re] at hre
  have hsq : (Real.sqrt 2 / 3) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by rw [hre]
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Erratum witness 2 for `algo:unary_state_prep` (`appendix.tex:1254`): a `(n + 1)`-state unary
code uses `n` qubits (`Fin n`, `0 .. n - 1`), so the printed loop upper bound `k = 1 .. n` attempts
to access qubit `k + 1 = n + 1` beyond `Fin n` (`¬ n < n`); at `n = 2` (`3` states), stopping at
`k = 1` (`unaryPrepStep a 2 le_rfl`) already prepares the full superposition exactly. -/
theorem unaryPrep_loop_bounds_erratum (a : Fin 3 → ℝ)
    (hunit : ∑ k : Fin 3, a k ^ 2 = 1) (hlast : 0 ≤ a 2) :
    (∀ n : ℕ, Fintype.card (Fin n) = n ∧ ¬ n < n) ∧
    unaryPrepStep a 2 le_rfl =
      ctrlRyGateAt 0 1 (2 * Real.arccos (tailNormRatio a 1)) *
        ryGateAt 0 (2 * Real.arccos (tailNormRatio a 0)) ∧
    unaryPrepStep a 2 le_rfl *ᵥ Pi.single (unaryCode 3 0) (1 : ℂ) =
      ∑ k : Fin 3, (a k : ℂ) • Pi.single (unaryCode 3 k) 1 := by
  exact ⟨fun n ↦ ⟨Fintype.card_fin n, Nat.lt_irrefl n⟩, rfl,
    unaryPrepCircuit_spec a hunit hlast⟩

/-! ### 3. Repaired `algo:one_hot_state_prep` and Errata (`appendix.tex:1267-1277`) -/

/-- Repaired sequential one-hot state-preparation circuit (`algo:one_hot_state_prep`,
`appendix.tex:1267-1277`) on `n` qubits (`1 ≤ n` basis states `h_0 .. h_{n-1}`):
for `n = 1` it is `1`; for `n ≥ 2`, applies `R_y(2 arccos a_0)` to qubit `1` and `CNOT(1 → 0)`,
then for `k = 1 .. n - 2` applies `R_y(2 arccos (a'_k))` to qubit `k + 1` controlled on `k`
followed by `CNOT(k + 1 → k)`. -/
def oneHotPrepStep {n : ℕ} (a : Fin n → ℝ) : (m : ℕ) → m + 1 ≤ n → QubitOp n
  | 0, _ => 1
  | 1, hm => cnotGateAt ⟨1, by omega⟩ ⟨0, by omega⟩ *
      ryGateAt ⟨1, by omega⟩ (2 * Real.arccos (tailNormRatio a 0))
  | m + 2, hm =>
      cnotGateAt ⟨m + 2, by omega⟩ ⟨m + 1, by omega⟩ *
        ctrlRyGateAt ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩
          (2 * Real.arccos (tailNormRatio a (m + 1))) *
        oneHotPrepStep a (m + 1) (by omega)

/-- Full one-hot state-preparation unitary circuit `U_onehot` on `n` qubits. -/
def oneHotPrepCircuit {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) : QubitOp n :=
  oneHotPrepStep a (n - 1) (by omega)

theorem oneHotPrepCircuit_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    oneHotPrepCircuit hn a ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := by
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ n),
      oneHotPrepStep a m hm ∈ Matrix.unitaryGroup (QubitBasis n) ℂ := fun m hm ↦ by
    induction m with
    | zero => exact one_mem _
    | succ k ih =>
      cases k with
      | zero =>
        exact mul_mem (cnotGateAt_mem_unitaryGroup (by simp [Fin.ext_iff]))
          (ryGateAt_mem_unitaryGroup _ _)
      | succ r =>
        exact mul_mem (mul_mem
          (cnotGateAt_mem_unitaryGroup (by simp [Fin.ext_iff]))
          (ctrlRyGateAt_mem_unitaryGroup (by simp [Fin.ext_iff]) _)) (ih (by omega))
  exact hstep (n - 1) (by omega)

private lemma oneHotCode_pair_cnot {n : ℕ} {k : ℕ} (hk : k + 1 < n) :
    (oneHotCode n ⟨k, by omega⟩ + Pi.single ⟨k + 1, hk⟩ (1 : ZMod 2)) +
        Pi.single ⟨k, by omega⟩ (1 : ZMod 2) =
      oneHotCode n ⟨k + 1, hk⟩ := by
  ext i
  simp only [Pi.add_apply, oneHotCode_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | omega | decide

private lemma fin_add_single_same {n : ℕ} (σ : QubitBasis n) (j : Fin n) :
    ((σ + (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) : QubitBasis n) : Fin n → ZMod 2) j =
      σ j + 1 := by
  change σ j + (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) j = σ j + 1
  rw [Pi.single_eq_same]

private lemma oneHotTail_decomp {n : ℕ} (a : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    (∑ j : Fin n, if k ≤ j.1 then a j ^ 2 else 0) =
      a ⟨k, hk⟩ ^ 2 + ∑ j : Fin n, if k + 1 ≤ j.1 then a j ^ 2 else 0 := by
  have hpart : ∀ j : Fin n, (if k ≤ j.1 then a j ^ 2 else 0) =
      (if j = ⟨k, hk⟩ then a j ^ 2 else 0) + (if k + 1 ≤ j.1 then a j ^ 2 else 0) := fun j ↦ by
    by_cases h1 : j = ⟨k, hk⟩
    · subst h1; simp
    · have hne : j.1 ≠ k := fun h ↦ h1 (Fin.ext h)
      by_cases hk1 : k + 1 ≤ j.1 <;> simp [h1, show k ≤ j.1 ↔ k + 1 ≤ j.1 by omega, hk1]
  rw [Finset.sum_congr rfl fun j _ ↦ hpart j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Repaired exactness theorem for `algo:one_hot_state_prep` (`appendix.tex:1267-1277`):
for `1 ≤ n` and any real unit vector `a : Fin n → ℝ` with `∑ k, a k ^ 2 = 1` and
`0 ≤ a ⟨n - 1, _⟩`, `oneHotPrepCircuit hn a` maps `|10...0⟩` (`oneHotCode n ⟨0, hn⟩`) to
`∑ k, (a k : ℂ) • |h_k⟩`. -/
theorem oneHotPrepCircuit_spec {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ)
    (hunit : ∑ k : Fin n, a k ^ 2 = 1) (hlast : 0 ≤ a ⟨n - 1, by omega⟩) :
    oneHotPrepCircuit hn a *ᵥ Pi.single (oneHotCode n ⟨0, hn⟩) (1 : ℂ) =
      ∑ k : Fin n, (a k : ℂ) • Pi.single (oneHotCode n k) 1 := by
  have hinv : ∀ (m : ℕ) (hm : m + 1 ≤ n),
      oneHotPrepStep a m hm *ᵥ Pi.single (oneHotCode n ⟨0, hn⟩) (1 : ℂ) =
        (∑ j : Fin m, (a ⟨j.1, by omega⟩ : ℂ) • Pi.single (oneHotCode n ⟨j.1, by omega⟩) 1) +
          (Real.sqrt (∑ j : Fin n, if m ≤ j.1 then a j ^ 2 else 0) : ℂ) •
            Pi.single (oneHotCode n ⟨m, by omega⟩) 1 := fun m hm ↦ by
    induction m with
    | zero =>
      rw [oneHotPrepStep, Matrix.one_mulVec, Fin.sum_univ_zero, zero_add]
      have hsum : (∑ j : Fin n, if 0 ≤ j.1 then a j ^ 2 else 0) = 1 := by simpa using hunit
      rw [hsum, Real.sqrt_one, Complex.ofReal_one, one_smul]
    | succ k ih =>
      cases k with
      | zero =>
        rw [oneHotPrepStep, ← Matrix.mulVec_mulVec, ryGateAt_mulVec_single]
        have h01 : oneHotCode n ⟨0, hn⟩ ⟨1, hm⟩ = 0 := by simp [oneHotCode_apply, Fin.ext_iff]
        have hcs := arccos_cos_sin (tailNormRatio_mem_Icc a 0)
        rw [hcs.1, hcs.2]
        have ht0 : (∑ j : Fin n, if 0 ≤ j.1 then a j ^ 2 else 0) = 1 := by simpa using hunit
        have hrat0 : tailNormRatio a 0 = a ⟨0, hn⟩ := by
          unfold tailNormRatio
          simp only [ht0, show 0 < n from hn, ↓reduceDIte, one_ne_zero, ↓reduceIte,
            Real.sqrt_one, div_one]
        rw [hrat0, h01]; simp only [↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
          cnotGateAt_mulVec_single (show (⟨1, hm⟩ : Fin n) ≠ ⟨0, hn⟩ by simp [Fin.ext_iff])]
        rw [fin_add_single_same]
        simp only [h01, zero_add, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
        have hsum0 : a ⟨0, hn⟩ ^ 2 +
            (∑ j : Fin n, if 1 ≤ j.1 then a j ^ 2 else 0) = 1 := by
          have htd := oneHotTail_decomp a hn
          change (∑ j : Fin n, if 0 ≤ j.1 then a j ^ 2 else 0) =
            a ⟨0, hn⟩ ^ 2 + (∑ j : Fin n, if 1 ≤ j.1 then a j ^ 2 else 0) at htd
          linarith [hunit, ht0, htd]
        have h1sub : 1 - a ⟨0, hn⟩ ^ 2 = (∑ j : Fin n, if 1 ≤ j.1 then a j ^ 2 else 0) := by
          linarith [hsum0]
        rw [h1sub, Fin.sum_univ_one, oneHotCode_pair_cnot hm]; rfl
      | succ r =>
        let tail : ℝ := ∑ j : Fin n, if r + 1 ≤ j.1 then a j ^ 2 else 0
        have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
        have hih := ih (by omega)
        rw [oneHotPrepStep, ← Matrix.mulVec_mulVec,
          hih, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul]
        simp_rw [Matrix.mulVec_smul]
        have hleft : (∑ j : Fin (r + 1), (a ⟨j.1, by omega⟩ : ℂ) •
            ((cnotGateAt ⟨r + 2, hm⟩ ⟨r + 1, by omega⟩ *
              ctrlRyGateAt ⟨r + 1, by omega⟩ ⟨r + 2, hm⟩
                (2 * Real.arccos (tailNormRatio a (r + 1)))) *ᵥ
              Pi.single (oneHotCode n ⟨j.1, by omega⟩) 1)) =
            ∑ j : Fin (r + 1), (a ⟨j.1, by omega⟩ : ℂ) •
              Pi.single (oneHotCode n ⟨j.1, by omega⟩) 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Matrix.mulVec_mulVec,
            ctrlRyGateAt_mulVec_single
              (show (⟨r + 1, by omega⟩ : Fin n) ≠ ⟨r + 2, hm⟩ by simp [Fin.ext_iff])]
          have hj1 : oneHotCode n ⟨j.1, by omega⟩ ⟨r + 1, by omega⟩ = 0 := by
            have := j.isLt; simp [oneHotCode_apply, Fin.ext_iff]; omega
          have hj2 : oneHotCode n ⟨j.1, by omega⟩ ⟨r + 2, hm⟩ = 0 := by
            have := j.isLt; simp [oneHotCode_apply, Fin.ext_iff]; omega
          rw [hj1]; simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide]
          rw [cnotGateAt_mulVec_single
              (show (⟨r + 2, hm⟩ : Fin n) ≠ ⟨r + 1, by omega⟩ by simp [Fin.ext_iff]), hj2]
          simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide]
        rw [hleft, ← Matrix.mulVec_mulVec,
          ctrlRyGateAt_mulVec_single
            (show (⟨r + 1, by omega⟩ : Fin n) ≠ ⟨r + 2, hm⟩ by simp [Fin.ext_iff])]
        have hrc : oneHotCode n ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩ = 1 := by
          simp [oneHotCode_apply]
        have hrt : oneHotCode n ⟨r + 1, by omega⟩ ⟨r + 2, hm⟩ = 0 := by
          simp [oneHotCode_apply, Fin.ext_iff]
        rw [hrc]; simp only [↓reduceIte]; rw [ryGateAt_mulVec_single, hrt]
        simp only [↓reduceIte, Matrix.mulVec_add, Matrix.mulVec_smul,
          cnotGateAt_mulVec_single
            (show (⟨r + 2, hm⟩ : Fin n) ≠ ⟨r + 1, by omega⟩ by simp [Fin.ext_iff])]
        rw [fin_add_single_same]
        simp only [hrt, zero_add, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
        have hcs := arccos_cos_sin (tailNormRatio_mem_Icc a (r + 1))
        rw [hcs.1, hcs.2]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hassoc : ∀ x y z : QubitBasis n → ℂ, (x + y) + z = x + (y + z) := add_assoc
        rw [hassoc]
        congr 1
        rw [smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          oneHotCode_pair_cnot hm]
        have h1 : Real.sqrt tail * tailNormRatio a (r + 1) = a ⟨r + 1, by omega⟩ := by
          unfold tailNormRatio
          dsimp only
          simp only [show r + 1 < n by omega, ↓reduceDIte]
          by_cases ht0 : tail = 0
          · have ha0 : a ⟨r + 1, by omega⟩ = 0 := by
              have hle : a ⟨r + 1, by omega⟩ ^ 2 ≤ tail := by
                have hterm : a ⟨r + 1, by omega⟩ ^ 2 =
                    (if r + 1 ≤ (⟨r + 1, by omega⟩ : Fin n).1 then
                      a ⟨r + 1, by omega⟩ ^ 2 else 0) := by simp
                rw [hterm]
                exact Finset.single_le_sum
                  (f := fun j : Fin n ↦ if r + 1 ≤ j.1 then a j ^ 2 else 0)
                  (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ _)
              exact sq_eq_zero_iff.mp (le_antisymm (ht0 ▸ hle) (sq_nonneg _))
            simp [ht0, ha0]
          · simp only [show (∑ j : Fin n, if r + 1 ≤ j.1 then a j ^ 2 else 0) = tail from rfl,
              ht0, ↓reduceIte]
            have hsp : 0 < Real.sqrt tail :=
              Real.sqrt_pos.mpr (lt_of_le_of_ne htail_nn (Ne.symm ht0))
            field_simp [hsp.ne']
        have h2 : Real.sqrt tail * Real.sqrt (1 - tailNormRatio a (r + 1) ^ 2) =
            Real.sqrt (∑ j : Fin n, if r + 1 + 1 ≤ j.1 then a j ^ 2 else 0) := by
          have h1m : 0 ≤ 1 - tailNormRatio a (r + 1) ^ 2 := by
            have hb := tailNormRatio_mem_Icc a (r + 1)
            nlinarith [hb.1, hb.2]
          have hmul : 0 ≤ Real.sqrt tail * Real.sqrt (1 - tailNormRatio a (r + 1) ^ 2) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hmul, mul_pow, Real.sq_sqrt htail_nn, Real.sq_sqrt h1m]
          have h1sq : tail * (1 - tailNormRatio a (r + 1) ^ 2) =
              tail - (Real.sqrt tail * tailNormRatio a (r + 1)) ^ 2 := by
            rw [mul_sub, mul_one, mul_pow, Real.sq_sqrt htail_nn]
          rw [h1sq, h1]
          have htail_eq : tail = a ⟨r + 1, by omega⟩ ^ 2 +
              ∑ j : Fin n, if r + 1 + 1 ≤ j.1 then a j ^ 2 else 0 :=
            oneHotTail_decomp a (by omega)
          rw [htail_eq, add_sub_cancel_left]
        have htail_def : (∑ j : Fin n, if r + 1 ≤ j.1 then a j ^ 2 else 0) = tail := rfl
        rw [htail_def, h1, h2]; rfl
  have hfin := hinv (n - 1) (by omega)
  unfold oneHotPrepCircuit
  rw [hfin]
  have htail_last : (∑ j : Fin n, if n - 1 ≤ j.1 then a j ^ 2 else 0) =
      a ⟨n - 1, by omega⟩ ^ 2 := by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun j _ hj ↦ by
      have : j.1 < n - 1 := by
        have := j.2; have : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h); omega
      simp [show ¬ n - 1 ≤ j.1 by omega]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [htail_last, Real.sqrt_sq hlast]
  let e : Fin n ≃ Fin ((n - 1) + 1) := finCongr (by omega)
  rw [Fintype.sum_equiv e _ (fun j ↦ (a ⟨j.1, by omega⟩ : ℂ) •
      Pi.single (oneHotCode n ⟨j.1, by omega⟩) 1) (fun j ↦ by simp [e]),
    Fin.sum_univ_castSucc]
  congr 1

/-- Erratum witness for `algo:one_hot_state_prep` (`appendix.tex:1268-1274`):
at `n = 3` (`a = (0, 1, 0)`), the printed loop `k = 2` uses `a'_3 = a_3 / √(a_2^2 + a_3^2) = 0`
instead of `a'_2 = a_2 / √(a_2^2 + a_3^2) = 1`, preparing `|h_2⟩ = |001⟩` with `|h_1⟩` amplitude
`0 ≠ 1`. Also the output prints `n + 1 ≠ n` terms. -/
theorem oneHotPrep_printed_erratum :
    let a : Fin 3 → ℝ := ![0, 1, 0]
    let a'_printed : ℝ := a 2 / Real.sqrt (a 1 ^ 2 + a 2 ^ 2)
    let U_printed : QubitOp 3 :=
      (cnotGateAt 2 1 * ctrlRyGateAt 1 2 (2 * Real.arccos a'_printed)) *
      (cnotGateAt 1 0 * ryGateAt 1 (2 * Real.arccos (a 0)))
    (∑ j : Fin 3, a j ^ 2 = 1) ∧
    (U_printed *ᵥ Pi.single (oneHotCode 3 0) 1) (oneHotCode 3 1) = 0 ∧
    (U_printed *ᵥ Pi.single (oneHotCode 3 0) 1) (oneHotCode 3 1) ≠ (a 1 : ℂ) ∧
    (3 + 1 : ℕ) ≠ 3 := by
  intro a a'_printed U_printed
  have hsum : ∑ j : Fin 3, a j ^ 2 = 1 := by simp [a, Fin.sum_univ_three]
  have hap : a'_printed = 0 := by simp [a, a'_printed]
  have ha0 : a 0 = 0 := rfl
  have hstep1 : (cnotGateAt 1 0 * ryGateAt 1 (2 * Real.arccos (a 0))) *ᵥ
      Pi.single (oneHotCode 3 0) (1 : ℂ) = Pi.single (oneHotCode 3 1) 1 := by
    rw [← Matrix.mulVec_mulVec, ryGateAt_mulVec_single, ha0]
    have h01 : oneHotCode 3 0 (1 : Fin 3) = 0 := by simp [oneHotCode_apply]
    have hcs := arccos_cos_sin (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    rw [h01, hcs.1, hcs.2]
    simp only [↓reduceIte, zero_pow (by omega : 2 ≠ 0), sub_zero, Real.sqrt_one,
      Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, zero_add,
      cnotGateAt_mulVec_single (show (1 : Fin 3) ≠ 0 by decide)]
    rw [fin_add_single_same]
    simp only [h01, zero_add, ↓reduceIte]
    congr 1; exact oneHotCode_pair_cnot (n := 3) (k := 0) (by omega)
  have hstep2 : U_printed *ᵥ Pi.single (oneHotCode 3 0) (1 : ℂ) =
      Pi.single (oneHotCode 3 2) 1 := by
    dsimp only [U_printed]
    rw [← Matrix.mulVec_mulVec, hstep1, ← Matrix.mulVec_mulVec,
      ctrlRyGateAt_mulVec_single (show (1 : Fin 3) ≠ 2 by decide), hap]
    have hc1 : oneHotCode 3 1 (1 : Fin 3) = 1 := by simp [oneHotCode_apply]
    have ht2 : oneHotCode 3 1 (2 : Fin 3) = 0 := by simp [oneHotCode_apply]
    have hcs := arccos_cos_sin (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
    rw [hc1]; simp only [↓reduceIte]; rw [ryGateAt_mulVec_single, ht2]
    simp only [↓reduceIte, hcs.1, hcs.2, zero_pow (by omega : 2 ≠ 0), sub_zero, Real.sqrt_one,
      Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, zero_add,
      cnotGateAt_mulVec_single (show (2 : Fin 3) ≠ 1 by decide)]
    rw [fin_add_single_same]
    simp only [ht2, zero_add, ↓reduceIte]
    congr 1; exact oneHotCode_pair_cnot (n := 3) (k := 1) (by omega)
  have hval : (U_printed *ᵥ Pi.single (oneHotCode 3 0) 1) (oneHotCode 3 1) = 0 := by
    rw [hstep2, Pi.single_apply]
    exact ite_eq_right (fun h ↦ by have := oneHotCode_injective 3 h; contradiction)
  refine ⟨hsum, hval, ?_, by omega⟩
  rw [hval]; simp [a]

/-! ### 4. Subspace Unitary Fidelity and `1 / N^d` Erratum (`appendix.tex:1332`) -/

/-- Repaired subspace unitary fidelity (`appendix.tex:1332`, dividing by `Fintype.card ι = N^d`
instead of `N * d`): `‖tr (U_tgtᴴ * (Vᴴ * U_ebd * V))‖ / Fintype.card ι`. -/
def subspaceUnitaryFidelity {q : ℕ} {ι : Type*} [Fintype ι]
    (V : Matrix (QubitBasis q) ι ℂ) (U_tgt : TargetOp ι) (U_ebd : QubitOp q) : ℝ :=
  ‖(U_tgtᴴ * (Vᴴ * U_ebd * V)).trace‖ / (Fintype.card ι : ℝ)

theorem subspaceUnitaryFidelity_def {q : ℕ} {ι : Type*} [Fintype ι]
    (V : Matrix (QubitBasis q) ι ℂ) (U_tgt : TargetOp ι) (U_ebd : QubitOp q) :
    subspaceUnitaryFidelity V U_tgt U_ebd =
      ‖(U_tgtᴴ * (Vᴴ * U_ebd * V)).trace‖ / (Fintype.card ι : ℝ) := by
  unfold subspaceUnitaryFidelity; rfl

/-- Exact compression `Vᴴ * U_ebd * V = U_tgt` of a target unitary gives subspace fidelity `1`. -/
theorem subspaceUnitaryFidelity_eq_one {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : Matrix (QubitBasis q) ι ℂ) {U_tgt : TargetOp ι} (hUtgt : U_tgt ∈ Matrix.unitaryGroup ι ℂ)
    {U_ebd : QubitOp q} (hcomp : Vᴴ * U_ebd * V = U_tgt) :
    subspaceUnitaryFidelity V U_tgt U_ebd = 1 := by
  have hU1 : U_tgtᴴ * U_tgt = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUtgt
  rw [subspaceUnitaryFidelity_def, hcomp, hU1, Matrix.trace_one, norm_natCast]
  have hpos : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hpos

/-- For any isometry `V` and unitaries `U_tgt, U_ebd`,
`subspaceUnitaryFidelity V U_tgt U_ebd ≤ 1`. -/
theorem subspaceUnitaryFidelity_le_one {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V)
    {U_tgt : TargetOp ι} (hUtgt : U_tgt ∈ Matrix.unitaryGroup ι ℂ)
    {U_ebd : QubitOp q} (hUebd : U_ebd ∈ Matrix.unitaryGroup (QubitBasis q) ℂ) :
    subspaceUnitaryFidelity V U_tgt U_ebd ≤ 1 := by
  let A : Matrix (QubitBasis q) ι ℂ := V * U_tgt
  let B : Matrix (QubitBasis q) ι ℂ := U_ebd * V
  have hUt1 : U_tgtᴴ * U_tgt = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUtgt
  have hUe1 : U_ebdᴴ * U_ebd = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUebd
  have hAA : Aᴴ * A = 1 := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V U_tgt, hV.eq,
      Matrix.one_mul, hUt1]
  have hBB : Bᴴ * B = 1 := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_ebdᴴ U_ebd V, hUe1,
      Matrix.one_mul, hV.eq]
  have htr : (U_tgtᴴ * (Vᴴ * U_ebd * V)).trace = ∑ j : ι, ∑ σ : QubitBasis q,
      star (A σ j) * B σ j := by
    have heq : U_tgtᴴ * (Vᴴ * U_ebd * V) = Aᴴ * B := by
      simp only [A, B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hcol : ∀ j : ι, ‖∑ σ : QubitBasis q, star (A σ j) * B σ j‖ ≤ 1 := fun j ↦ by
    have hAcol : ∑ σ : QubitBasis q, ‖A σ j‖ ^ 2 = 1 := by
      have hj := congr_fun₂ hAA j j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hj
      have hre := congrArg Complex.re hj
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.one_re] at hre
      have hnsq : ∀ σ : QubitBasis q,
          ‖A σ j‖ ^ 2 = (A σ j).re * (A σ j).re + (A σ j).im * (A σ j).im := fun σ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [hnsq] using hre
    have hBcol : ∑ σ : QubitBasis q, ‖B σ j‖ ^ 2 = 1 := by
      have hj := congr_fun₂ hBB j j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hj
      have hre := congrArg Complex.re hj
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.one_re] at hre
      have hnsq : ∀ σ : QubitBasis q,
          ‖B σ j‖ ^ 2 = (B σ j).re * (B σ j).re + (B σ j).im * (B σ j).im := fun σ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [hnsq] using hre
    calc ‖∑ σ : QubitBasis q, star (A σ j) * B σ j‖
        ≤ ∑ σ : QubitBasis q, ‖star (A σ j) * B σ j‖ := norm_sum_le _ _
      _ = ∑ σ : QubitBasis q, ‖A σ j‖ * ‖B σ j‖ := Finset.sum_congr rfl fun σ _ ↦ by
          rw [norm_mul, norm_star]
      _ ≤ ∑ σ : QubitBasis q, (‖A σ j‖ ^ 2 + ‖B σ j‖ ^ 2) / 2 := Finset.sum_le_sum fun σ _ ↦ by
          nlinarith [sq_nonneg (‖A σ j‖ - ‖B σ j‖)]
      _ = ((∑ σ : QubitBasis q, ‖A σ j‖ ^ 2) + ∑ σ : QubitBasis q, ‖B σ j‖ ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_div]
      _ = 1 := by rw [hAcol, hBcol]; norm_num
  have hbound : ‖(U_tgtᴴ * (Vᴴ * U_ebd * V)).trace‖ ≤ (Fintype.card ι : ℝ) := by
    rw [htr]
    calc ‖∑ j : ι, ∑ σ : QubitBasis q, star (A σ j) * B σ j‖
        ≤ ∑ j : ι, ‖∑ σ : QubitBasis q, star (A σ j) * B σ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (Fintype.card ι : ℝ) := by simp
  rw [subspaceUnitaryFidelity_def]
  exact div_le_one_of_le₀ hbound (Nat.cast_nonneg _)

/-- Erratum witness for `appendix.tex:1332`: dividing by `N * d` instead of `N ^ d` produces
fidelity `4 / 3 > 1` at `N = 2, d = 3` (`q = 3` unary qubits) for the identity unitaries. -/
theorem subspaceFidelity_printed_denom_erratum :
    let V := kronIsometryPow 3 (unaryIsometry 2)
    let U_tgt : TargetOp (Fin 3 → Fin 2) := 1
    let U_ebd : QubitOp 3 := 1
    let P := V * Vᴴ
    (‖((V * U_tgt * Vᴴ)ᴴ * (P * U_ebd * P)).trace‖ / ((2 * 3 : ℕ) : ℝ) > 1) ∧
    (‖((V * U_tgt * Vᴴ)ᴴ * (P * U_ebd * P)).trace‖ / ((2 * 3 : ℕ) : ℝ) = (4 : ℝ) / 3) ∧
    (‖(U_tgtᴴ * (Vᴴ * U_ebd * V)).trace‖ / ((2 * 3 : ℕ) : ℝ) = (4 : ℝ) / 3) ∧
    subspaceUnitaryFidelity V U_tgt U_ebd = 1 := by
  intro V U_tgt U_ebd P
  have hV : IsIsometry V := by
    have hV_eq : V = basisLift (kronCodePow 3 (unaryCode 2)) := by
      dsimp only [V]; rw [unaryIsometry_def, kronIsometryPow_basisLift]
    rw [hV_eq]
    exact isIsometry_basisLift (kronCodePow_injective (unaryCode_injective 2) 3)
  have hUtgt : U_tgt ∈ Matrix.unitaryGroup (Fin 3 → Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simp [U_tgt])
  have hcomp : Vᴴ * U_ebd * V = U_tgt := by
    dsimp only [U_ebd, U_tgt]; rw [Matrix.mul_one, hV.eq]
  have hcard : Fintype.card (Fin 3 → Fin 2) = 8 := by simp
  have htr : (U_tgtᴴ * (Vᴴ * U_ebd * V)).trace = (8 : ℂ) := by
    rw [hcomp]; simp [U_tgt, Matrix.trace_one, hcard]
  have hnorm : ‖(U_tgtᴴ * (Vᴴ * U_ebd * V)).trace‖ = 8 := by rw [htr]; norm_num
  have htr_amb : ((V * U_tgt * Vᴴ)ᴴ * (P * U_ebd * P)).trace =
      (U_tgtᴴ * (Vᴴ * U_ebd * V)).trace := by
    have hP : P * P = P := by
      dsimp only [P]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V Vᴴ, hV.eq, Matrix.one_mul]
    have heq : (V * U_tgt * Vᴴ)ᴴ * (P * U_ebd * P) =
        V * (U_tgtᴴ * (Vᴴ * U_ebd * V)) * Vᴴ := by
      have hl : (V * U_tgt * Vᴴ)ᴴ * (P * U_ebd * P) = V * Vᴴ := by
        dsimp only [U_tgt, U_ebd]
        rw [Matrix.mul_one, Matrix.mul_one, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, show V * Vᴴ = P from rfl, hP, hP]
      have hr : V * (U_tgtᴴ * (Vᴴ * U_ebd * V)) * Vᴴ = V * Vᴴ := by
        dsimp only [U_tgt, U_ebd]
        simp only [Matrix.conjTranspose_one, Matrix.mul_one, hV.eq]
      exact hl.trans hr.symm
    rw [heq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV.eq, Matrix.one_mul]
  have hnorm_amb : ‖((V * U_tgt * Vᴴ)ᴴ * (P * U_ebd * P)).trace‖ = 8 := by
    rw [htr_amb, hnorm]
  refine ⟨?_, ?_, ?_, subspaceUnitaryFidelity_eq_one V hUtgt hcomp⟩
  · rw [hnorm_amb]; norm_num
  · rw [hnorm_amb]; norm_num
  · rw [hnorm]; norm_num

end

end Papers.arxiv_2401_08550
