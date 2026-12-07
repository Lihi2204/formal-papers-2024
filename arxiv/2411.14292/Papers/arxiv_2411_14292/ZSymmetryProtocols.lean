module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v2), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_14292.BoundsAndOptimality
public import Papers.arxiv_2411_14292.SU2Integration
public import Papers.arxiv_2411_14292.Setup

/-!
# Explicit Z-Symmetry Testing Protocols and Naive Repetitions

Formalizes the qubit Z-symmetry (diagonal unitary torus $U(1)^2 \subset U(2)$) parallel testing
protocols and naive repetition protocols from `arXiv:2411.14292v2`:

1. **Constant Hamming-weight criterion and $S^3$ matrix-element machinery**: computational basis
   states `basisState`, exact eigenstate action of `diagonalToUnitaryHom` on constant
   Hamming-weight states (`unitaryTensorPow_diagonal_mulVec_of_hammingWeight`), resulting
   `IsCommonEigenstate` and zero Type-I error, exact `SU(2)` Pauli-sphere matrix element
   `unitaryTensorPow_su2OfSphere_eq_of_hammingWeight`, and the $S^3$-to-$[0, 1]$ / $S^1$
   performance-operator trace bridge.
2. **Optimal Z-symmetry testing protocols ($m = 1, \dots, 5$)**: `zSymState1` through `zSymState5`,
   each with unit norm, `IsCommonEigenstate`, zero Type-I error, exact $S^3$ amplitude and squared
   modulus, exact $S^1$ reduction for $m = 5$ (Eq. (S35)), and exact Haar performance-operator
   trace and Type-II error ($1/2, 1/4, 1/6, 1/9, 1/12$).
3. **Naive repetition protocols**: general $k$-slot repetition `zSymRepState`
   ($|0\rangle^{\otimes k}$) achieving Type-II error $1/(k + 1)$ (specializing to $1/3$ for $k = 2$
   and $1/4$ for $k = 3$), and mixed repetition states `zSymRep12State` ($3/16$), `zSymRep13State`
   ($2/15$), and `zSymRep22State` ($11/80$), each with explicit pointwise tensor factorization.

## Main declarations

* **Basis states, Hamming weight, and $S^3$ bridge**: `basisState`, `basisState_def`,
  `basisState_apply`, `norm_basisState`, `inner_basisState_unitaryTensorPow`,
  `unitaryTensorPow_diagonal_mulVec_of_hammingWeight`,
  `isCommonEigenstate_haarDiagonal_of_hammingWeight`,
  `typeIError_haarDiagonal_of_hammingWeight`,
  `unitaryTensorPow_su2OfSphere_eq_of_hammingWeight`,
  `trace_performanceOp_haarUnitary_eq_uniformSphere`,
  `trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03`,
  `trace_performanceOp_haarUnitary_eq_uniformSphere2_of_pair_03`,
  `typeIIError_parallelProtocolComb_eq_intervalIntegral_of_pair_03`.
* **Optimal Z-symmetry protocols ($m = 1, \dots, 5$)**: `zSymState1`, `zSymState2`, `zSymState3`,
  `zSymState4`, `zSymState5` (with `_def`, `norm_*`, `isCommonEigenstate_*`, `*_typeIError`,
  `*_amplitude`, `*_norm_sq_amplitude`, `*_trace_performanceOp`, `*_typeIIError`, and
  `zSymState5_trace_eq_uniformSphere2`).
* **Naive repetition protocols**: `zSymRepState`, `zSymRepState_typeIIError`,
  `zSymRep00_typeIIError`, `zSymRep000_typeIIError`, `zSymRep12State`, `zSymRep12State_apply`,
  `zSymRep12State_typeIIError`, `zSymRep13State`, `zSymRep13State_apply`,
  `zSymRep13State_typeIIError`, `zSymRep22State`, `zSymRep22State_apply`,
  `zSymRep22State_typeIIError`.

## Source correspondence

From `arXiv:2411.14292v2` (`PRA_v2.tex`):
* Main text (§Explicit Protocols, Z-symmetry, L649 & Table 2 `\label{table:diagonal}`, L652–665):
  `zSymState1`–`zSymState5` and `zSymRepState`.
* Appendix Example `\label{exmp:diag}` (L1650–1675): `zSymState1_trace_performanceOp` through
  `zSymState5_trace_performanceOp` and corresponding `*_typeIIError` theorems.
* Appendix Proof for Example `\label{exmp:diag}` (Eqs. (S34)–(S35), L1741–1753):
  `zSymState5_norm_sq_amplitude`, `zSymState5_trace_eq_uniformSphere2`,
  `zSymState5_trace_performanceOp`, `zSymState5_typeIIError`.
* Appendix naive repetition example for Z-symmetry (L1821–1842): `zSymRepState`,
  `zSymRep00_typeIIError`, `zSymRep000_typeIIError`, `zSymRep12State`, `zSymRep13State`,
  `zSymRep22State`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14292

open MeasureTheory Metric Real
open scoped InnerProductSpace Matrix

/-! ### 1. Computational Basis States, Hamming Weight, and `S³` Amplitude Machinery -/

section ZSymmetryMachinery

/-- Computational basis state $|b\rangle \in (\mathbb{C}^2)^{\otimes m}$ for `b : Fin m → Fin 2`. -/
def basisState {m : ℕ} (b : Fin m → Fin 2) : EuclideanSpace ℂ (Fin m → Fin 2) :=
  WithLp.toLp 2 fun x ↦ if x = b then 1 else 0

/-- Definitional unfolding of `basisState`. -/
theorem basisState_def {m : ℕ} (b : Fin m → Fin 2) :
    basisState b = WithLp.toLp 2 fun x ↦ if x = b then 1 else 0 := by rfl

/-- Coordinate evaluation of `basisState`. -/
@[simp, grind =] theorem basisState_apply {m : ℕ} (b x : Fin m → Fin 2) :
    basisState b x = if x = b then 1 else 0 := by rfl

/-- Every computational basis state `basisState b` has unit norm. -/
theorem norm_basisState {m : ℕ} (b : Fin m → Fin 2) : ‖basisState b‖ = 1 := by
  have hsq : ‖basisState b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single b]
    · simp
    · intro x _ hxb; simp [hxb]
    · intro h; exact (h (Finset.mem_univ b)).elim
  nlinarith [norm_nonneg (basisState b)]

/-- Matrix element $\langle b | U^{\otimes m} | c \rangle$ equals `unitaryTensorPow m U b c`. -/
theorem inner_basisState_unitaryTensorPow {m : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (b c : Fin m → Fin 2) :
    ⟪basisState b, WithLp.toLp 2 (unitaryTensorPow m U *ᵥ (basisState c).ofLp)⟫_ℂ =
      unitaryTensorPow m U b c := by
  rw [PiLp.inner_apply, Finset.sum_eq_single b]
  · simp only [RCLike.inner_apply, basisState_apply, ↓reduceIte, map_one, mul_one,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single c]
    · simp
    · intro y _ hyc; simp [hyc]
    · intro h; exact (h (Finset.mem_univ c)).elim
  · intro x _ hxb; simp [RCLike.inner_apply, basisState_apply, hxb]
  · intro h; exact (h (Finset.mem_univ b)).elim

private lemma fin2_ne_one_iff (x : Fin 2) : x ≠ 1 ↔ x = 0 := by fin_cases x <;> decide
private lemma fin2_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by fin_cases x <;> decide

/-- **Constant Hamming-weight criterion:** any state supported solely on bitstrings of Hamming
weight `w` is an eigenstate of every diagonal tensor power `D^⊗m` with eigenvalue
`z 0 ^ (m - w) * z 1 ^ w`. -/
theorem unitaryTensorPow_diagonal_mulVec_of_hammingWeight {m w : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (hwt : ∀ b : Fin m → Fin 2, ψ b ≠ 0 →
      (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w)
    (z : Fin 2 → Circle) :
    unitaryTensorPow m
        ((diagonalToUnitaryHom (Fin 2) z : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp =
      ((z 0 : ℂ) ^ (m - w) * (z 1 : ℂ) ^ w) • ψ.ofLp := by
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    ((diagonalToUnitaryHom (Fin 2) z : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  funext b
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · by_cases hψ : ψ b = 0
    · change unitaryTensorPow m D b b * ψ b = _; rw [hψ, mul_zero, mul_zero]
    · have hw : (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w := hwt b hψ
      have hcard : (Finset.univ.filter fun i : Fin m ↦ b i = 0).card = m - w := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m ↦ b i = 1)
        simp only [Finset.card_univ, Fintype.card_fin, fin2_ne_one_iff] at h
        omega
      have hprod : unitaryTensorPow m D b b = (z 0 : ℂ) ^ (m - w) * (z 1 : ℂ) ^ w := by
        rw [unitaryTensorPow_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin m ↦ b i = 1)]
        simp only [fin2_ne_one_iff]
        have h1 : (∏ i ∈ Finset.univ.filter fun i : Fin m ↦ b i = 1, D (b i) (b i)) =
            (z 1 : ℂ) ^ w := by
          calc (∏ i ∈ Finset.univ.filter fun i : Fin m ↦ b i = 1, D (b i) (b i))
              = ∏ _i ∈ Finset.univ.filter fun i : Fin m ↦ b i = 1, (z 1 : ℂ) :=
                Finset.prod_congr rfl fun i hi ↦ by
                  rw [(Finset.mem_filter.mp hi).2]; simp [D, diagonalToUnitaryHom_apply]
            _ = (z 1 : ℂ) ^ w := by rw [Finset.prod_const, hw]
        have h0 : (∏ i ∈ Finset.univ.filter fun i : Fin m ↦ b i = 0, D (b i) (b i)) =
            (z 0 : ℂ) ^ (m - w) := by
          calc (∏ i ∈ Finset.univ.filter fun i : Fin m ↦ b i = 0, D (b i) (b i))
              = ∏ _i ∈ Finset.univ.filter fun i : Fin m ↦ b i = 0, (z 0 : ℂ) :=
                Finset.prod_congr rfl fun i hi ↦ by
                  rw [(Finset.mem_filter.mp hi).2]; simp [D, diagonalToUnitaryHom_apply]
            _ = (z 0 : ℂ) ^ (m - w) := by rw [Finset.prod_const, hcard]
        rw [h1, h0, mul_comm]
      rw [hprod]
  · intro c _ hcb
    obtain ⟨i, hi⟩ : ∃ i : Fin m, b i ≠ c i := by
      by_contra hall; push Not at hall; exact hcb (funext hall).symm
    have h0 : unitaryTensorPow m D b c = 0 := by
      rw [unitaryTensorPow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [D, diagonalToUnitaryHom_apply, hi])
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ b)).elim

/-- Every constant Hamming-weight state is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_haarDiagonal_of_hammingWeight {m w : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (hwt : ∀ b : Fin m → Fin 2, ψ b ≠ 0 →
      (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w) :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) m ψ := by
  rw [isCommonEigenstate_iff]
  refine Filter.Eventually.mono (ae_isZSymmetric_haarDiagonalMeasure (Fin 2)) fun U hU ↦ ?_
  obtain ⟨z, hz⟩ := (isZSymmetric_iff_exists_circle U).mp hU
  refine ⟨(z 0 : ℂ) ^ (m - w) * (z 1 : ℂ) ^ w, ?_⟩
  have hmat : (U : Matrix (Fin 2) (Fin 2) ℂ) =
      ((diagonalToUnitaryHom (Fin 2) z : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; rw [hz, Matrix.diagonal_apply, diagonalToUnitaryHom_apply]
  rw [hmat]; exact unitaryTensorPow_diagonal_mulVec_of_hammingWeight hwt z

/-- Every normalized constant Hamming-weight state gives a zero Type-I error Z-symmetry parallel
protocol. -/
theorem typeIError_haarDiagonal_of_hammingWeight {m w : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → Fin 2)} (hψ : ‖ψ‖ = 1)
    (hwt : ∀ b : Fin m → Fin 2, ψ b ≠ 0 →
      (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w) :
    typeIError (haarDiagonalMeasure (Fin 2)) m (parallelProtocolComb ψ) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) hψ
    (isCommonEigenstate_haarDiagonal_of_hammingWeight hwt)

/-- Exact `S³` matrix element of `(su2OfSphere p)^⊗m` between two bitstrings `b, c : Fin m → Fin 2`
of equal Hamming weight `w` with `2 * w ≤ m`. -/
theorem unitaryTensorPow_su2OfSphere_eq_of_hammingWeight {m w : ℕ} (hwm : 2 * w ≤ m)
    {b c : Fin m → Fin 2}
    (hb : (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w)
    (hc : (Finset.univ.filter fun i : Fin m ↦ c i = 1).card = w)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
    let u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    let k : ℕ := (Finset.univ.filter fun i : Fin m ↦ b i = 0 ∧ c i = 1).card
    unitaryTensorPow m U b c = u₀₀ ^ (m - 2 * w) * (r : ℂ) ^ (w - k) * (-(s : ℂ)) ^ k := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  set u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
  set r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
  set s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
  let s00 := Finset.univ.filter fun i : Fin m ↦ b i = 0 ∧ c i = 0
  let s01 := Finset.univ.filter fun i : Fin m ↦ b i = 0 ∧ c i = 1
  let s10 := Finset.univ.filter fun i : Fin m ↦ b i = 1 ∧ c i = 0
  let s11 := Finset.univ.filter fun i : Fin m ↦ b i = 1 ∧ c i = 1
  have hU00 : U 0 0 = u₀₀ := by simp [U, u₀₀]
  have hU00_11 : U 0 0 * U 1 1 = (r : ℂ) := by
    simp only [U, r, coe_su2OfSphere_apply, pauliExpansionMat_apply_zero_zero,
      pauliExpansionMat_apply_one_one]
    push_cast; linear_combination -(p.1 3 : ℂ) ^ 2 * Complex.I_sq
  have hU01_10 : U 0 1 * U 1 0 = -(s : ℂ) := by
    simp only [U, s, coe_su2OfSphere_apply, pauliExpansionMat_apply_zero_one,
      pauliExpansionMat_apply_one_zero]
    push_cast; linear_combination (p.1 1 : ℂ) ^ 2 * Complex.I_sq
  have hcard_b1 : s10.card + s11.card = w := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin m ↦ b i = 1) (p := fun i : Fin m ↦ c i = 0)
    simp only [Finset.filter_filter, fin2_ne_zero_iff, hb] at h; exact h
  have hcard_c1 : s01.card + s11.card = w := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin m ↦ c i = 1) (p := fun i : Fin m ↦ b i = 0)
    simp only [Finset.filter_filter, fin2_ne_zero_iff, hc] at h
    have h01 : (Finset.univ.filter fun i : Fin m ↦ c i = 1 ∧ b i = 0) = s01 := by
      ext i; simp [s01, and_comm]
    have h11 : (Finset.univ.filter fun i : Fin m ↦ c i = 1 ∧ b i = 1) = s11 := by
      ext i; simp [s11, and_comm]
    rwa [h01, h11] at h
  have hcard_b0 : s00.card + s01.card = m - w := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ b i = 0)
    simp only [Finset.card_univ, Fintype.card_fin, fin2_ne_zero_iff, hb] at htot
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : Fin m ↦ b i = 0) (p := fun i : Fin m ↦ c i = 0)
    simp only [Finset.filter_filter, fin2_ne_zero_iff] at hsplit
    change s00.card + s01.card = (Finset.univ.filter fun i : Fin m ↦ b i = 0).card at hsplit
    omega
  have hs10 : s10.card = s01.card := by omega
  have hs11 : s11.card = w - s01.card := by omega
  have hs00 : s00.card = (m - 2 * w) + (w - s01.card) := by omega
  have hprod : unitaryTensorPow m U b c =
      U 0 0 ^ s00.card * U 0 1 ^ s01.card * U 1 0 ^ s10.card * U 1 1 ^ s11.card := by
    rw [unitaryTensorPow_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ b i = 0)]
    simp only [fin2_ne_zero_iff]
    rw [← Finset.prod_filter_mul_prod_filter_not
        (Finset.univ.filter fun i : Fin m ↦ b i = 0) (fun i : Fin m ↦ c i = 0),
      ← Finset.prod_filter_mul_prod_filter_not
        (Finset.univ.filter fun i : Fin m ↦ b i = 1) (fun i : Fin m ↦ c i = 0)]
    simp only [Finset.filter_filter, fin2_ne_zero_iff]
    have hp (x y : Fin 2) :
        (∏ i ∈ Finset.univ.filter fun i : Fin m ↦ b i = x ∧ c i = y, U (b i) (c i)) =
          U x y ^ (Finset.univ.filter fun i : Fin m ↦ b i = x ∧ c i = y).card := by
      calc _ = ∏ _i ∈ Finset.univ.filter fun i : Fin m ↦ b i = x ∧ c i = y, U x y :=
              Finset.prod_congr rfl fun i hi ↦ by
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; rw [h1, h2]
        _ = _ := Finset.prod_const _
    rw [hp 0 0, hp 0 1, hp 1 0, hp 1 1]; ring
  rw [hprod, hs00, hs10, hs11, pow_add]
  calc U 0 0 ^ (m - 2 * w) * U 0 0 ^ (w - s01.card) * U 0 1 ^ s01.card * U 1 0 ^ s01.card *
        U 1 1 ^ (w - s01.card)
      = U 0 0 ^ (m - 2 * w) * (U 0 0 ^ (w - s01.card) * U 1 1 ^ (w - s01.card)) *
          (U 0 1 ^ s01.card * U 1 0 ^ s01.card) := by ring
    _ = u₀₀ ^ (m - 2 * w) * (r : ℂ) ^ (w - s01.card) * (-(s : ℂ)) ^ s01.card := by
      rw [← mul_pow, ← mul_pow, hU00_11, hU01_10, hU00]

/-- Reduction of the Haar-unitary performance-operator trace against `stateChoiTest ψ` to the
uniform `S³` expectation of `‖⟪ψ, U^⊗m ψ⟫‖²`. -/
theorem trace_performanceOp_haarUnitary_eq_uniformSphere {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m * stateChoiTest ψ).trace =
      ((∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
            (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) : ℝ) : ℂ) := by
  rw [← expectation_abs_sq_eq_trace_performanceOp (haarUnitaryMeasure (Fin 2)) ψ]
  congr 1
  simpa only [haarUnitaryMeasure_def, unitaryTensorPow_def, mul_one] using
    integral_haarProb_u2_abs_sq_pow_eq_uniformSphere m 1 ψ

/-- Reduction of the Haar-unitary performance-operator trace to an interval integral on `[0, 1]`
when `‖⟪ψ, (su2OfSphere p)^⊗m ψ⟫‖²` depends only on `(p₀² + p₃², p₁² + p₂²)`. -/
theorem trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) (g : ℝ → ℝ → ℝ)
    (hg : Continuous fun x : ℝ ↦ g x (1 - x))
    (hmod : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 =
        g (p.1 0 ^ 2 + p.1 3 ^ 2) (p.1 1 ^ 2 + p.1 2 ^ 2)) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m * stateChoiTest ψ).trace =
      ((∫ x in (0 : ℝ)..1, g x (1 - x) : ℝ) : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_uniformSphere]; congr 1; simp_rw [hmod]
  exact integral_uniformSphere4_pair_03_eq_intervalIntegral g hg

/-- Reduction of the Haar-unitary performance-operator trace to a weighted `S¹` integral when
`‖⟪ψ, (su2OfSphere p)^⊗m ψ⟫‖²` depends only on `(p₀² + p₃², p₁² + p₂²)`. -/
theorem trace_performanceOp_haarUnitary_eq_uniformSphere2_of_pair_03 {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) (g : ℝ → ℝ → ℝ)
    (hg : Continuous fun x : ℝ ↦ g x (1 - x))
    (hmod : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 =
        g (p.1 0 ^ 2 + p.1 3 ^ 2) (p.1 1 ^ 2 + p.1 2 ^ 2)) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m * stateChoiTest ψ).trace =
      ((∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (Real.pi * |q.1 0 * q.1 1|) * g (q.1 0 ^ 2) (q.1 1 ^ 2)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) : ℝ) : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_uniformSphere]; congr 1; simp_rw [hmod]
  simpa only [smul_eq_mul] using integral_uniformSphere4_pair_03_eq_uniformSphere2 g hg

/-- Reduction of the real Type-II error of `parallelProtocolComb ψ` to an interval integral on
`[0, 1]` when `‖⟪ψ, (su2OfSphere p)^⊗m ψ⟫‖²` depends only on `(p₀² + p₃², p₁² + p₂²)`. -/
theorem typeIIError_parallelProtocolComb_eq_intervalIntegral_of_pair_03 {m : ℕ}
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) (g : ℝ → ℝ → ℝ)
    (hg : Continuous fun x : ℝ ↦ g x (1 - x))
    (hmod : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2 =
        g (p.1 0 ^ 2 + p.1 3 ^ 2) (p.1 1 ^ 2 + p.1 2 ^ 2)) :
    typeIIError (haarUnitaryMeasure (Fin 2)) m (parallelProtocolComb ψ) =
      ∫ x in (0 : ℝ)..1, g x (1 - x) := by
  rw [typeIIError_parallelProtocolComb,
    trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 ψ g hg hmod, Complex.ofReal_re]

end ZSymmetryMachinery

/-! ### Private Algebraic, Integral, and Tensor-Factorization Helpers -/

section PrivateHelpers

private def flipCount {m : ℕ} (b c : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ b i = 0 ∧ c i = 1).card

private def betaCombo : List (ℝ × ℕ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | (c, a, b) :: tl, x => c * (x ^ a * (1 - x) ^ b) + betaCombo tl x

private lemma continuous_betaCombo (l : List (ℝ × ℕ × ℕ)) : Continuous (betaCombo l) := by
  induction l with
  | nil => exact continuous_const
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    exact (by fun_prop : Continuous fun x : ℝ ↦ c * (x ^ a * (1 - x) ^ b)).add ih

private lemma integral_betaCombo (l : List (ℝ × ℕ × ℕ)) :
    ∫ x in (0 : ℝ)..1, betaCombo l x =
      (l.map fun t ↦ t.1 * ((t.2.1.factorial * t.2.2.factorial : ℝ) /
        ((t.2.1 + t.2.2 + 1).factorial : ℝ))).sum := by
  induction l with
  | nil => simp [betaCombo]
  | cons hd tl ih =>
    rcases hd with ⟨c, a, b⟩
    simp only [betaCombo, List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ c * (x ^ a * (1 - x) ^ b)).intervalIntegrable 0 1)
      ((continuous_betaCombo tl).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_one_sub_pow, ih]

private lemma norm_sq_u00_pow_mul_ofReal (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (d : ℕ) (c : ℝ) :
    ‖((p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)) ^ d * (c : ℂ)‖ ^ 2 =
      (p.1 0 ^ 2 + p.1 3 ^ 2) ^ d * c ^ 2 := by
  have hu : ‖(p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)‖ ^ 2 = p.1 0 ^ 2 + p.1 3 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, hu,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma hammingWeight_basisState {m w : ℕ} {b₀ : Fin m → Fin 2}
    (hw : (Finset.univ.filter fun i : Fin m ↦ b₀ i = 1).card = w) :
    ∀ b : Fin m → Fin 2, basisState b₀ b ≠ 0 →
      (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w := by
  intro b hb
  simp only [basisState_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hb
  subst hb; exact hw

private lemma hammingWeight_add {m w : ℕ} {ψ₁ ψ₂ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (h₁ : ∀ b, ψ₁ b ≠ 0 → (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w)
    (h₂ : ∀ b, ψ₂ b ≠ 0 → (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w) :
    ∀ b, (ψ₁ + ψ₂) b ≠ 0 → (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w := by
  intro b hb; by_contra hne
  have h1 : ψ₁ b = 0 := not_not.mp fun h ↦ hne (h₁ b h)
  have h2 : ψ₂ b = 0 := not_not.mp fun h ↦ hne (h₂ b h)
  exact hb (by rw [PiLp.add_apply, h1, h2, add_zero])

private lemma hammingWeight_smul {m w : ℕ} {ψ : EuclideanSpace ℂ (Fin m → Fin 2)} (c : ℂ)
    (h : ∀ b, ψ b ≠ 0 → (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w) :
    ∀ b, (c • ψ) b ≠ 0 → (Finset.univ.filter fun i : Fin m ↦ b i = 1).card = w :=
  fun b hb ↦ h b fun h0 ↦ hb (by simp [h0])

private lemma inner_su2_of_basisSum {m n w : ℕ} (hwm : 2 * w ≤ m)
    (coeff : Fin n → ℝ) (bs : Fin n → Fin m → Fin 2)
    (hwt : ∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ bs j i = 1).card = w)
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2))
    (hψ : ψ = ∑ j : Fin n, (coeff j : ℂ) • basisState (bs j))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ =
      u₀₀ ^ (m - 2 * w) * ∑ i : Fin n, ∑ j : Fin n,
        ((coeff i : ℂ) * (coeff j : ℂ)) *
          (r : ℂ) ^ (w - flipCount (bs i) (bs j)) * (-(s : ℂ)) ^ flipCount (bs i) (bs j) := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  have hmv : WithLp.toLp 2 (unitaryTensorPow m U *ᵥ ψ.ofLp) =
      ∑ j : Fin n, (coeff j : ℂ) •
        WithLp.toLp 2 (unitaryTensorPow m U *ᵥ (basisState (bs j)).ofLp) := by
    rw [hψ]; ext b
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hmv, hψ, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_basisState_unitaryTensorPow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitaryTensorPow_su2OfSphere_eq_of_hammingWeight hwm (hwt i) (hwt j) p]
  dsimp only [flipCount]; ring

private def sphereUnitPointZ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_four]⟩

private lemma coe_su2OfSphere_sphereUnitPointZ :
    (su2OfSphere sphereUnitPointZ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sphereUnitPointZ]

private lemma norm_eq_one_of_su2_amplitudeZ {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (h : ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
      (su2OfSphere sphereUnitPointZ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ = 1) :
    ‖ψ‖ = 1 := by
  rw [coe_su2OfSphere_sphereUnitPointZ, unitaryTensorPow_one, Matrix.one_mulVec,
    WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h
    change ((‖ψ‖ : ℂ) ^ 2).re = (1 : ℂ).re at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg ψ]

private def splitBitEquiv {m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m) :
    (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2) ≃ (Fin m → Fin 2) where
  toFun p k := if hk : k.1 < m₁ then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - m₁, by omega⟩
  invFun b := (fun i ↦ b ⟨i.1, by omega⟩, fun j ↦ b ⟨m₁ + j.1, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.2]
    · have hnot : ¬ (m₁ + i.1 < m₁) := by omega
      simp [hnot]
  right_inv b := by
    funext k
    by_cases hk : k.1 < m₁
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp only; omega))

private def splitFinEquiv {m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m) :
    Fin m₁ ⊕ Fin m₂ ≃ Fin m where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨m₁ + j.1, by omega⟩
  invFun k := if hk : k.1 < m₁ then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - m₁, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j =>
      have hnot : ¬ (m₁ + j.1 < m₁) := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : k.1 < m₁
    · simp [hk]
    · simp only [hk, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)

private lemma inner_unitaryTensorPow_of_factor {m₁ m₂ m : ℕ} (hm : m₁ + m₂ = m)
    (ψ₁ : EuclideanSpace ℂ (Fin m₁ → Fin 2)) (ψ₂ : EuclideanSpace ℂ (Fin m₂ → Fin 2))
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2))
    (hfac : ∀ b : Fin m → Fin 2,
      ψ b = ψ₁ (fun i : Fin m₁ ↦ b ⟨i.1, by omega⟩) *
        ψ₂ (fun j : Fin m₂ ↦ b ⟨m₁ + j.1, by omega⟩))
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m U *ᵥ ψ.ofLp)⟫_ℂ =
      ⟪ψ₁, WithLp.toLp 2 (unitaryTensorPow m₁ U *ᵥ ψ₁.ofLp)⟫_ℂ *
        ⟪ψ₂, WithLp.toLp 2 (unitaryTensorPow m₂ U *ᵥ ψ₂.ofLp)⟫_ℂ := by
  let e := splitBitEquiv hm
  have hψe (p : (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) : ψ (e p) = ψ₁ p.1 * ψ₂ p.2 := by
    rw [hfac]
    have h1 : (fun i : Fin m₁ ↦ e p ⟨i.1, by omega⟩) = p.1 := funext fun i ↦ by
      simp [e, splitBitEquiv, i.2]
    have h2 : (fun j : Fin m₂ ↦ e p ⟨m₁ + j.1, by omega⟩) = p.2 := funext fun j ↦ by
      have hnot : ¬ (m₁ + j.1 < m₁) := by omega
      simp [e, splitBitEquiv, hnot]
    rw [h1, h2]
  have hUe (p q : (Fin m₁ → Fin 2) × (Fin m₂ → Fin 2)) :
      unitaryTensorPow m U (e p) (e q) =
        unitaryTensorPow m₁ U p.1 q.1 * unitaryTensorPow m₂ U p.2 q.2 := by
    rw [unitaryTensorPow_apply, unitaryTensorPow_apply, unitaryTensorPow_apply,
      ← Equiv.prod_comp (splitFinEquiv hm), Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [e, splitBitEquiv, splitFinEquiv, i.2]
    · exact Finset.prod_congr rfl fun j _ ↦ by
        have hnot : ¬ (m₁ + j.1 < m₁) := by omega
        simp [e, splitBitEquiv, splitFinEquiv, hnot]
  have hinner (n : ℕ) (φ : EuclideanSpace ℂ (Fin n → Fin 2)) :
      ⟪φ, WithLp.toLp 2 (unitaryTensorPow n U *ᵥ φ.ofLp)⟫_ℂ =
        ∑ b : Fin n → Fin 2, ∑ c : Fin n → Fin 2,
          (starRingEnd ℂ) (φ b) * unitaryTensorPow n U b c * φ c := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hinner m ψ, hinner m₁ ψ₁, hinner m₂ ψ₂, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp e, Fintype.sum_prod_type, hψe, hUe, map_mul]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ by ring

private lemma hammingWeight_of_factor {m₁ m₂ m w₁ w₂ : ℕ} (hm : m₁ + m₂ = m)
    {ψ₁ : EuclideanSpace ℂ (Fin m₁ → Fin 2)} {ψ₂ : EuclideanSpace ℂ (Fin m₂ → Fin 2)}
    {ψ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (hfac : ∀ b : Fin m → Fin 2,
      ψ b = ψ₁ (fun i : Fin m₁ ↦ b ⟨i.1, by omega⟩) *
        ψ₂ (fun j : Fin m₂ ↦ b ⟨m₁ + j.1, by omega⟩))
    (h₁ : ∀ b, ψ₁ b ≠ 0 → (Finset.univ.filter fun i : Fin m₁ ↦ b i = 1).card = w₁)
    (h₂ : ∀ b, ψ₂ b ≠ 0 → (Finset.univ.filter fun j : Fin m₂ ↦ b j = 1).card = w₂) :
    ∀ b : Fin m → Fin 2, ψ b ≠ 0 →
      (Finset.univ.filter fun k : Fin m ↦ b k = 1).card = w₁ + w₂ := by
  intro b hb; rw [hfac b] at hb
  have hw₁ := h₁ (fun i : Fin m₁ ↦ b ⟨i.1, by omega⟩) (left_ne_zero_of_mul hb)
  have hw₂ := h₂ (fun j : Fin m₂ ↦ b ⟨m₁ + j.1, by omega⟩) (right_ne_zero_of_mul hb)
  have hcard : (Finset.univ.filter fun k : Fin m ↦ b k = 1).card =
      (Finset.univ.filter fun i : Fin m₁ ↦ b ⟨i.1, by omega⟩ = 1).card +
        (Finset.univ.filter fun j : Fin m₂ ↦ b ⟨m₁ + j.1, by omega⟩ = 1).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp (splitFinEquiv hm), Fintype.sum_sum_type]; rfl
  rw [hcard, hw₁, hw₂]

end PrivateHelpers

/-! ### 2. Optimal Z-Symmetry Testing Protocols (`m = 1, 2, 3, 4, 5`) -/

section OptimalZSymmetryProtocols

/-! #### 1-slot optimal Z-symmetry protocol (`|0⟩`, Type-II error `1 / 2`) -/

/-- Optimal 1-slot Z-symmetry testing input state $|0\rangle$ (Table 2 & Example `exmp:diag`). -/
def zSymState1 : EuclideanSpace ℂ (Fin 1 → Fin 2) := basisState ![0]

/-- Definitional unfolding of `zSymState1`. -/
theorem zSymState1_def : zSymState1 = basisState ![0] := by rfl

/-- `zSymState1` has unit norm. -/
theorem norm_zSymState1 : ‖zSymState1‖ = 1 := norm_basisState ![0]

/-- `zSymState1` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymState1 :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 1 zSymState1 :=
  isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 0) (hammingWeight_basisState (by decide))

/-- The 1-slot Z-symmetry parallel protocol has zero Type-I error. -/
theorem zSymState1_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 1 (parallelProtocolComb zSymState1) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymState1
    isCommonEigenstate_zSymState1

/-- Exact `S³` transition amplitude of `zSymState1`: `p₀ + i p₃`. -/
theorem zSymState1_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪zSymState1, WithLp.toLp 2 (unitaryTensorPow 1
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState1.ofLp)⟫_ℂ =
      (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ) := by
  rw [zSymState1_def, inner_basisState_unitaryTensorPow,
    unitaryTensorPow_su2OfSphere_eq_of_hammingWeight (w := 0) (by decide) (by decide) (by decide) p]
  simp

/-- Squared modulus of the `S³` transition amplitude of `zSymState1`: `p₀² + p₃²`. -/
theorem zSymState1_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖⟪zSymState1, WithLp.toLp 2 (unitaryTensorPow 1
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState1.ofLp)⟫_ℂ‖ ^ 2 =
      p.1 0 ^ 2 + p.1 3 ^ 2 := by
  rw [zSymState1_amplitude p]
  simpa only [pow_one, Complex.ofReal_one, mul_one, one_pow] using norm_sq_u00_pow_mul_ofReal p 1 1

/-- Exact 1-slot Haar performance-operator trace for `zSymState1`: `1 / 2`. -/
theorem zSymState1_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 1 * stateChoiTest zSymState1).trace =
      (1 / 2 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymState1 (fun r _ ↦ r)
    (by fun_prop) zSymState1_norm_sq_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, x = (1 / 2 : ℝ) := by simp
  rw [hint]; norm_num

/-- Real Type-II error of the 1-slot Z-symmetry parallel protocol: `1 / 2`. -/
theorem zSymState1_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 1 (parallelProtocolComb zSymState1) = 1 / 2 := by
  rw [typeIIError_parallelProtocolComb, zSymState1_trace_performanceOp]; norm_num

/-! #### 2-slot optimal Z-symmetry protocol (`sin(π/12)|01⟩ + cos(π/12)|10⟩`, error `1/4`) -/

/-- Optimal 2-slot Z-symmetry testing input state
$\sin(\pi/12)|01\rangle + \cos(\pi/12)|10\rangle$ (Table 2 & Example `exmp:diag`). -/
def zSymState2 : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  ((Real.sin (Real.pi / 12) : ℝ) : ℂ) • basisState ![0, 1] +
    ((Real.cos (Real.pi / 12) : ℝ) : ℂ) • basisState ![1, 0]

/-- Definitional unfolding of `zSymState2`. -/
theorem zSymState2_def :
    zSymState2 =
      ((Real.sin (Real.pi / 12) : ℝ) : ℂ) • basisState ![0, 1] +
        ((Real.cos (Real.pi / 12) : ℝ) : ℂ) • basisState ![1, 0] := by rfl

private lemma zSymState2_hammingWeight :
    ∀ b : Fin 2 → Fin 2, zSymState2 b ≠ 0 →
      (Finset.univ.filter fun i : Fin 2 ↦ b i = 1).card = 1 := by
  rw [zSymState2_def]
  exact hammingWeight_add (hammingWeight_smul _ (hammingWeight_basisState (by decide)))
    (hammingWeight_smul _ (hammingWeight_basisState (by decide)))

/-- `zSymState2` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymState2 :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 2 zSymState2 :=
  isCommonEigenstate_haarDiagonal_of_hammingWeight zSymState2_hammingWeight

/-- Exact `S³` transition amplitude of `zSymState2`: `r - s / 2`. -/
theorem zSymState2_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymState2, WithLp.toLp 2 (unitaryTensorPow 2
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState2.ofLp)⟫_ℂ =
      ((r - s / 2 : ℝ) : ℂ) := by
  dsimp only
  let coeff : Fin 2 → ℝ | 0 => Real.sin (Real.pi / 12) | 1 => Real.cos (Real.pi / 12)
  let bs : Fin 2 → Fin 2 → Fin 2 | 0 => ![0, 1] | 1 => ![1, 0]
  have hsum : zSymState2 = ∑ j : Fin 2, (coeff j : ℂ) • basisState (bs j) := by
    rw [Fin.sum_univ_two, zSymState2_def]
  have hwt : ∀ j : Fin 2, (Finset.univ.filter fun i : Fin 2 ↦ bs j i = 1).card = 1 := by
    intro j; fin_cases j <;> decide
  have hk : ∀ i j : Fin 2, flipCount (bs i) (bs j) = if i = j then 0 else 1 := by decide
  rw [inner_su2_of_basisSum (w := 1) (by decide) coeff bs hwt zSymState2 hsum p]
  simp_rw [hk]
  simp only [Fin.sum_univ_two, coeff, ↓reduceIte, zero_ne_one, one_ne_zero, Nat.sub_self, pow_zero,
    one_mul, Nat.sub_zero, pow_one, mul_one, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  have hsqC : (Real.sin (Real.pi / 12) : ℂ) ^ 2 + (Real.cos (Real.pi / 12) : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.sin_sq_add_cos_sq (Real.pi / 12))
  have hprod : 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) = 1 / 2 := by
    rw [← Real.sin_two_mul, show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hprodC : (2 : ℂ) * (Real.sin (Real.pi / 12) : ℂ) * (Real.cos (Real.pi / 12) : ℂ) =
      1 / 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hprod
  linear_combination ((p.1 0 ^ 2 + p.1 3 ^ 2 : ℝ) : ℂ) * hsqC -
    ((p.1 1 ^ 2 + p.1 2 ^ 2 : ℝ) : ℂ) * hprodC

/-- `zSymState2` has unit norm. -/
theorem norm_zSymState2 : ‖zSymState2‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymState2_amplitude]; simp [sphereUnitPointZ])

/-- The 2-slot Z-symmetry parallel protocol has zero Type-I error. -/
theorem zSymState2_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 2 (parallelProtocolComb zSymState2) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymState2
    isCommonEigenstate_zSymState2

/-- Squared modulus of the `S³` transition amplitude of `zSymState2`: `(r - s / 2)²`. -/
theorem zSymState2_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymState2, WithLp.toLp 2 (unitaryTensorPow 2
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState2.ofLp)⟫_ℂ‖ ^ 2 =
      (r - s / 2) ^ 2 := by
  dsimp only; rw [zSymState2_amplitude p, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact 2-slot Haar performance-operator trace for `zSymState2`: `1 / 4`. -/
theorem zSymState2_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 2 * stateChoiTest zSymState2).trace =
      (1 / 4 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymState2
    (fun r s ↦ (r - s / 2) ^ 2) (by fun_prop) zSymState2_norm_sq_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, (x - (1 - x) / 2) ^ 2 = (1 / 4 : ℝ) := by
    have hpt (x : ℝ) :
        (x - (1 - x) / 2) ^ 2 = betaCombo [(1, 2, 0), (-1, 1, 1), (1 / 4, 0, 2)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 2-slot Z-symmetry parallel protocol: `1 / 4`. -/
theorem zSymState2_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 2 (parallelProtocolComb zSymState2) = 1 / 4 := by
  rw [typeIIError_parallelProtocolComb, zSymState2_trace_performanceOp]; norm_num

/-! #### 3-slot optimal Z-symmetry protocol (`(|001⟩ + |010⟩)/√2`, Type-II error `1 / 6`) -/

/-- Optimal 3-slot Z-symmetry testing input state $\frac{1}{\sqrt{2}}(|001\rangle + |010\rangle)$
(Table 2 & Example `exmp:diag`). -/
def zSymState3 : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisState ![0, 0, 1] + basisState ![0, 1, 0])

/-- Definitional unfolding of `zSymState3`. -/
theorem zSymState3_def :
    zSymState3 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisState ![0, 0, 1] + basisState ![0, 1, 0]) := by rfl

/-- `zSymState3` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymState3 :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 3 zSymState3 := by
  refine isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 1) ?_
  rw [zSymState3_def]
  exact hammingWeight_smul _ (hammingWeight_add (hammingWeight_basisState (by decide))
    (hammingWeight_basisState (by decide)))

/-- Exact `S³` transition amplitude of `zSymState3`: `(p₀ + i p₃) * (r - s)`. -/
theorem zSymState3_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymState3, WithLp.toLp 2 (unitaryTensorPow 3
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState3.ofLp)⟫_ℂ =
      u₀₀ * ((r - s : ℝ) : ℂ) := by
  dsimp only
  let coeff : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt 2
  let bs : Fin 2 → Fin 3 → Fin 2 | 0 => ![0, 0, 1] | 1 => ![0, 1, 0]
  have hsum : zSymState3 = ∑ j : Fin 2, (coeff j : ℂ) • basisState (bs j) := by
    rw [Fin.sum_univ_two, zSymState3_def, smul_add]
  have hwt : ∀ j : Fin 2, (Finset.univ.filter fun i : Fin 3 ↦ bs j i = 1).card = 1 := by
    intro j; fin_cases j <;> decide
  have hk : ∀ i j : Fin 2, flipCount (bs i) (bs j) = if i = j then 0 else 1 := by decide
  rw [inner_su2_of_basisSum (w := 1) (by decide) coeff bs hwt zSymState3 hsum p]
  simp_rw [hk]
  simp only [Fin.sum_univ_two, coeff, ↓reduceIte, zero_ne_one, one_ne_zero, Nat.sub_self, pow_zero,
    Nat.sub_zero, pow_one, mul_one, Complex.ofReal_sub]
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2C : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal h2
  rw [h2C]; ring

/-- `zSymState3` has unit norm. -/
theorem norm_zSymState3 : ‖zSymState3‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymState3_amplitude]; simp [sphereUnitPointZ])

/-- The 3-slot Z-symmetry parallel protocol has zero Type-I error. -/
theorem zSymState3_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 3 (parallelProtocolComb zSymState3) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymState3
    isCommonEigenstate_zSymState3

/-- Squared modulus of the `S³` transition amplitude of `zSymState3`: `r * (r - s)²`. -/
theorem zSymState3_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymState3, WithLp.toLp 2 (unitaryTensorPow 3
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState3.ofLp)⟫_ℂ‖ ^ 2 =
      r * (r - s) ^ 2 := by
  dsimp only; rw [zSymState3_amplitude p]
  simpa only [pow_one] using
    norm_sq_u00_pow_mul_ofReal p 1 ((p.1 0 ^ 2 + p.1 3 ^ 2) - (p.1 1 ^ 2 + p.1 2 ^ 2))

/-- Exact 3-slot Haar performance-operator trace for `zSymState3`: `1 / 6`. -/
theorem zSymState3_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 3 * stateChoiTest zSymState3).trace =
      (1 / 6 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymState3
    (fun r s ↦ r * (r - s) ^ 2) (by fun_prop) zSymState3_norm_sq_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, x * (x - (1 - x)) ^ 2 = (1 / 6 : ℝ) := by
    have hpt (x : ℝ) :
        x * (x - (1 - x)) ^ 2 = betaCombo [(1, 3, 0), (-2, 2, 1), (1, 1, 2)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 3-slot Z-symmetry parallel protocol: `1 / 6`. -/
theorem zSymState3_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 3 (parallelProtocolComb zSymState3) = 1 / 6 := by
  rw [typeIIError_parallelProtocolComb, zSymState3_trace_performanceOp]; norm_num

/-! #### 4-slot optimal Z-symmetry protocol (Type-II error `1 / 9`) -/

/-- Optimal 4-slot Z-symmetry testing input state
$\frac{\sqrt{5}+1}{2\sqrt{6}}(|0011\rangle + |0110\rangle) +
\frac{\sqrt{5}-1}{2\sqrt{6}}(|0101\rangle + |1001\rangle)$
(Table 2 & Example `exmp:diag`). -/
def zSymState4 : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  (((Real.sqrt 5 + 1) / (2 * Real.sqrt 6) : ℝ) : ℂ) •
      (basisState ![0, 0, 1, 1] + basisState ![0, 1, 1, 0]) +
    (((Real.sqrt 5 - 1) / (2 * Real.sqrt 6) : ℝ) : ℂ) •
      (basisState ![0, 1, 0, 1] + basisState ![1, 0, 0, 1])

/-- Definitional unfolding of `zSymState4`. -/
theorem zSymState4_def :
    zSymState4 =
      (((Real.sqrt 5 + 1) / (2 * Real.sqrt 6) : ℝ) : ℂ) •
          (basisState ![0, 0, 1, 1] + basisState ![0, 1, 1, 0]) +
        (((Real.sqrt 5 - 1) / (2 * Real.sqrt 6) : ℝ) : ℂ) •
          (basisState ![0, 1, 0, 1] + basisState ![1, 0, 0, 1]) := by rfl

/-- `zSymState4` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymState4 :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 4 zSymState4 := by
  refine isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 2) ?_
  rw [zSymState4_def]
  exact hammingWeight_add
    (hammingWeight_smul _ (hammingWeight_add
      (hammingWeight_basisState (by decide)) (hammingWeight_basisState (by decide))))
    (hammingWeight_smul _ (hammingWeight_add
      (hammingWeight_basisState (by decide)) (hammingWeight_basisState (by decide))))

private def zSym4Flip : Fin 4 → Fin 4 → ℕ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 0
  | 1, 3 | 3, 1 => 2
  | _, _ => 1

/-- Exact `S³` transition amplitude of `zSymState4`: `r² - 2 r s + (1 / 3) s²`. -/
theorem zSymState4_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymState4, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState4.ofLp)⟫_ℂ =
      ((r ^ 2 - 2 * r * s + (1 / 3 : ℝ) * s ^ 2 : ℝ) : ℂ) := by
  dsimp only
  set a : ℝ := (Real.sqrt 5 + 1) / (2 * Real.sqrt 6)
  set b : ℝ := (Real.sqrt 5 - 1) / (2 * Real.sqrt 6)
  let coeff : Fin 4 → ℝ | 0 | 1 => a | 2 | 3 => b
  let bs : Fin 4 → Fin 4 → Fin 2
    | 0 => ![0, 0, 1, 1] | 1 => ![0, 1, 1, 0] | 2 => ![0, 1, 0, 1] | 3 => ![1, 0, 0, 1]
  have hsum : zSymState4 = ∑ j : Fin 4, (coeff j : ℂ) • basisState (bs j) := by
    rw [Fin.sum_univ_four, zSymState4_def, smul_add, smul_add]; dsimp only [coeff, bs]; abel
  have hwt : ∀ j : Fin 4, (Finset.univ.filter fun i : Fin 4 ↦ bs j i = 1).card = 2 := by
    intro j; fin_cases j <;> decide
  have hk : ∀ i j : Fin 4, flipCount (bs i) (bs j) = zSym4Flip i j := by decide
  rw [inner_su2_of_basisSum (w := 2) (by decide) coeff bs hwt zSymState4 hsum p]
  simp_rw [hk]
  set R : ℂ := ((p.1 0 ^ 2 + p.1 3 ^ 2 : ℝ) : ℂ)
  set S : ℂ := ((p.1 1 ^ 2 + p.1 2 ^ 2 : ℝ) : ℂ)
  rw [show (((p.1 0 ^ 2 + p.1 3 ^ 2) ^ 2 - 2 * (p.1 0 ^ 2 + p.1 3 ^ 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) +
      (1 / 3 : ℝ) * (p.1 1 ^ 2 + p.1 2 ^ 2) ^ 2 : ℝ) : ℂ) =
      R ^ 2 - 2 * R * S + (1 / 3 : ℂ) * S ^ 2 by
    simp only [R, S, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]]
  simp only [Fin.sum_univ_four, coeff, zSym4Flip, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero,
    pow_one, mul_one]
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hab : a * b = 1 / 6 := by dsimp only [a, b]; field_simp [h6ne]; nlinarith [hsq5, hsq6]
  have hnorm : 2 * a ^ 2 + 2 * b ^ 2 = 1 := by
    dsimp only [a, b]; field_simp [h6ne]; nlinarith [hsq5, hsq6]
  have habC : (a : ℂ) * (b : ℂ) = 1 / 6 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hab
  have hnormC : (2 : ℂ) * (a : ℂ) ^ 2 + 2 * (b : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hnorm
  linear_combination (R ^ 2 - R * S) * hnormC + (2 * S ^ 2 - 6 * R * S) * habC

/-- `zSymState4` has unit norm. -/
theorem norm_zSymState4 : ‖zSymState4‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymState4_amplitude]; simp [sphereUnitPointZ])

/-- The 4-slot Z-symmetry parallel protocol has zero Type-I error. -/
theorem zSymState4_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 4 (parallelProtocolComb zSymState4) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymState4
    isCommonEigenstate_zSymState4

/-- Squared modulus of the `S³` transition amplitude of `zSymState4`:
`(r² - 2 r s + (1 / 3) s²)²`. -/
theorem zSymState4_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymState4, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState4.ofLp)⟫_ℂ‖ ^ 2 =
      (r ^ 2 - 2 * r * s + (1 / 3 : ℝ) * s ^ 2) ^ 2 := by
  dsimp only; rw [zSymState4_amplitude p, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact 4-slot Haar performance-operator trace for `zSymState4`: `1 / 9`. -/
theorem zSymState4_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 4 * stateChoiTest zSymState4).trace =
      (1 / 9 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymState4
    (fun r s ↦ (r ^ 2 - 2 * r * s + (1 / 3 : ℝ) * s ^ 2) ^ 2) (by fun_prop)
    zSymState4_norm_sq_amplitude]
  have hint :
      ∫ x in (0 : ℝ)..1, (x ^ 2 - 2 * x * (1 - x) + (1 / 3 : ℝ) * (1 - x) ^ 2) ^ 2 =
        (1 / 9 : ℝ) := by
    have hpt (x : ℝ) : (x ^ 2 - 2 * x * (1 - x) + (1 / 3 : ℝ) * (1 - x) ^ 2) ^ 2 =
        betaCombo [(1, 4, 0), (-4, 3, 1), (14 / 3, 2, 2), (-4 / 3, 1, 3), (1 / 9, 0, 4)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 4-slot Z-symmetry parallel protocol: `1 / 9`. -/
theorem zSymState4_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb zSymState4) = 1 / 9 := by
  rw [typeIIError_parallelProtocolComb, zSymState4_trace_performanceOp]; norm_num

/-! #### 5-slot optimal Z-symmetry protocol (Eqs. (S34)–(S35), Type-II error `1 / 12`) -/

/-- Optimal 5-slot Z-symmetry testing input state
$\frac{\sqrt{5}+1}{8}(|00011\rangle + |10100\rangle) +
\frac{\sqrt{5}-1}{8}(|00101\rangle + |10010\rangle) +
\frac{\sqrt{5}}{4}(|00110\rangle + |10001\rangle)$
(Table 2, Example `exmp:diag`, and Proof Eqs. (S34)–(S35)). -/
def zSymState5 : EuclideanSpace ℂ (Fin 5 → Fin 2) :=
  (((Real.sqrt 5 + 1) / 8 : ℝ) : ℂ) •
      (basisState ![0, 0, 0, 1, 1] + basisState ![1, 0, 1, 0, 0]) +
    (((Real.sqrt 5 - 1) / 8 : ℝ) : ℂ) •
      (basisState ![0, 0, 1, 0, 1] + basisState ![1, 0, 0, 1, 0]) +
    ((Real.sqrt 5 / 4 : ℝ) : ℂ) •
      (basisState ![0, 0, 1, 1, 0] + basisState ![1, 0, 0, 0, 1])

/-- Definitional unfolding of `zSymState5`. -/
theorem zSymState5_def :
    zSymState5 =
      (((Real.sqrt 5 + 1) / 8 : ℝ) : ℂ) •
          (basisState ![0, 0, 0, 1, 1] + basisState ![1, 0, 1, 0, 0]) +
        (((Real.sqrt 5 - 1) / 8 : ℝ) : ℂ) •
          (basisState ![0, 0, 1, 0, 1] + basisState ![1, 0, 0, 1, 0]) +
        ((Real.sqrt 5 / 4 : ℝ) : ℂ) •
          (basisState ![0, 0, 1, 1, 0] + basisState ![1, 0, 0, 0, 1]) := by rfl

/-- `zSymState5` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymState5 :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 5 zSymState5 := by
  refine isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 2) ?_
  rw [zSymState5_def]
  exact hammingWeight_add
    (hammingWeight_add
      (hammingWeight_smul _ (hammingWeight_add
        (hammingWeight_basisState (by decide)) (hammingWeight_basisState (by decide))))
      (hammingWeight_smul _ (hammingWeight_add
        (hammingWeight_basisState (by decide)) (hammingWeight_basisState (by decide)))))
    (hammingWeight_smul _ (hammingWeight_add
      (hammingWeight_basisState (by decide)) (hammingWeight_basisState (by decide))))

private def zSym5Flip : Fin 6 → Fin 6 → ℕ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 0
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 | 4, 5 | 5, 4 => 2
  | _, _ => 1

/-- Exact `S³` transition amplitude of `zSymState5`: `(p₀ + i p₃) * (r² - 3 r s + s²)`. -/
theorem zSymState5_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymState5, WithLp.toLp 2 (unitaryTensorPow 5
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState5.ofLp)⟫_ℂ =
      u₀₀ * ((r ^ 2 - 3 * r * s + s ^ 2 : ℝ) : ℂ) := by
  dsimp only
  set u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
  set a : ℝ := (Real.sqrt 5 + 1) / 8
  set b : ℝ := (Real.sqrt 5 - 1) / 8
  set c : ℝ := Real.sqrt 5 / 4
  let coeff : Fin 6 → ℝ | 0 | 1 => a | 2 | 3 => b | 4 | 5 => c
  let bs : Fin 6 → Fin 5 → Fin 2
    | 0 => ![0, 0, 0, 1, 1] | 1 => ![1, 0, 1, 0, 0] | 2 => ![0, 0, 1, 0, 1]
    | 3 => ![1, 0, 0, 1, 0] | 4 => ![0, 0, 1, 1, 0] | 5 => ![1, 0, 0, 0, 1]
  have hsum : zSymState5 = ∑ j : Fin 6, (coeff j : ℂ) • basisState (bs j) := by
    rw [Fin.sum_univ_six, zSymState5_def, smul_add, smul_add, smul_add]
    dsimp only [coeff, bs]; abel
  have hwt : ∀ j : Fin 6, (Finset.univ.filter fun i : Fin 5 ↦ bs j i = 1).card = 2 := by
    intro j; fin_cases j <;> decide
  have hk : ∀ i j : Fin 6, flipCount (bs i) (bs j) = zSym5Flip i j := by decide
  rw [inner_su2_of_basisSum (w := 2) (by decide) coeff bs hwt zSymState5 hsum p]
  simp_rw [hk]
  set R : ℂ := ((p.1 0 ^ 2 + p.1 3 ^ 2 : ℝ) : ℂ)
  set S : ℂ := ((p.1 1 ^ 2 + p.1 2 ^ 2 : ℝ) : ℂ)
  rw [show (((p.1 0 ^ 2 + p.1 3 ^ 2) ^ 2 - 3 * (p.1 0 ^ 2 + p.1 3 ^ 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) +
      (p.1 1 ^ 2 + p.1 2 ^ 2) ^ 2 : ℝ) : ℂ) = R ^ 2 - 3 * R * S + S ^ 2 by
    simp only [R, S, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]]
  simp only [Fin.sum_univ_six, coeff, zSym5Flip, Nat.sub_self, pow_zero, Nat.sub_zero, pow_one,
    mul_one]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hnorm : 2 * a ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 = 1 := by dsimp only [a, b, c]; nlinarith [hsq5]
  have hcross : 8 * a * b + 8 * a * c + 8 * b * c = 3 := by dsimp only [a, b, c]; nlinarith [hsq5]
  have hnormC : (2 : ℂ) * (a : ℂ) ^ 2 + 2 * (b : ℂ) ^ 2 + 2 * (c : ℂ) ^ 2 = 1 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal hnorm
  have hcrossC : (8 : ℂ) * (a : ℂ) * (b : ℂ) + 8 * (a : ℂ) * (c : ℂ) +
      8 * (b : ℂ) * (c : ℂ) = 3 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal hcross
  linear_combination u₀₀ * ((R ^ 2 + S ^ 2) * hnormC - R * S * hcrossC)

/-- `zSymState5` has unit norm. -/
theorem norm_zSymState5 : ‖zSymState5‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymState5_amplitude]; simp [sphereUnitPointZ])

/-- The 5-slot Z-symmetry parallel protocol has zero Type-I error. -/
theorem zSymState5_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 5 (parallelProtocolComb zSymState5) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymState5
    isCommonEigenstate_zSymState5

/-- **Eq. (S34):** squared modulus of the `S³` transition amplitude of `zSymState5` equals
$r (r^2 - 3 r s + s^2)^2$ where $r = p_0^2 + p_3^2$ and $s = p_1^2 + p_2^2$. -/
theorem zSymState5_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymState5, WithLp.toLp 2 (unitaryTensorPow 5
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymState5.ofLp)⟫_ℂ‖ ^ 2 =
      r * (r ^ 2 - 3 * r * s + s ^ 2) ^ 2 := by
  dsimp only; rw [zSymState5_amplitude p]
  simpa only [pow_one] using norm_sq_u00_pow_mul_ofReal p 1
    ((p.1 0 ^ 2 + p.1 3 ^ 2) ^ 2 - 3 * (p.1 0 ^ 2 + p.1 3 ^ 2) * (p.1 1 ^ 2 + p.1 2 ^ 2) +
      (p.1 1 ^ 2 + p.1 2 ^ 2) ^ 2)

/-- **Eq. (S35):** weighted $S^1$ integral reduction of the 5-slot Z-symmetry performance-operator
trace: $\mathbb{E}_{(q_0, q_1) \sim \mathrm{Uni}(S^1)}[q_0^2 (q_0^4 - 3 q_1^2 q_0^2 + q_1^4)^2
\cdot \pi |q_0 q_1|]$. -/
theorem zSymState5_trace_eq_uniformSphere2 :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 5 * stateChoiTest zSymState5).trace =
      ((∫ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          q.1 0 ^ 2 * (q.1 0 ^ 4 - 3 * q.1 1 ^ 2 * q.1 0 ^ 2 + q.1 1 ^ 4) ^ 2 *
            (Real.pi * |q.1 0 * q.1 1|)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) : ℝ) : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_uniformSphere2_of_pair_03 zSymState5
    (fun r s ↦ r * (r ^ 2 - 3 * r * s + s ^ 2) ^ 2) (by fun_prop) zSymState5_norm_sq_amplitude]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by ring)

/-- Exact 5-slot Haar performance-operator trace for `zSymState5`: `1 / 12`. -/
theorem zSymState5_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 5 * stateChoiTest zSymState5).trace =
      (1 / 12 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymState5
    (fun r s ↦ r * (r ^ 2 - 3 * r * s + s ^ 2) ^ 2) (by fun_prop) zSymState5_norm_sq_amplitude]
  have hint :
      ∫ x in (0 : ℝ)..1, x * (x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) ^ 2 = (1 / 12 : ℝ) := by
    have hpt (x : ℝ) : x * (x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) ^ 2 =
        betaCombo [(1, 5, 0), (-6, 4, 1), (11, 3, 2), (-6, 2, 3), (1, 1, 4)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 5-slot Z-symmetry parallel protocol: `1 / 12`. -/
theorem zSymState5_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 5 (parallelProtocolComb zSymState5) = 1 / 12 := by
  rw [typeIIError_parallelProtocolComb, zSymState5_trace_performanceOp]; norm_num

end OptimalZSymmetryProtocols

/-! ### 3. Z-Symmetry Naive Repetition Protocols (`|0⟩^⊗k`, `1+2`, `1+3`, `2+2`) -/

section ZSymmetryNaiveRepetition

/-! #### General `k`-fold repetition of `|0⟩` (Type-II error `1 / (k + 1)`) -/

/-- The `k`-slot naive repetition state $|0\rangle^{\otimes k}$ repeating the 1-slot Z-symmetry
protocol `k` times in parallel (`PRA_v2.tex:649`, Example `PRA_v2.tex:1821–1829`). -/
def zSymRepState (k : ℕ) : EuclideanSpace ℂ (Fin k → Fin 2) :=
  basisState (fun _ : Fin k ↦ (0 : Fin 2))

/-- Definitional unfolding of `zSymRepState`. -/
theorem zSymRepState_def (k : ℕ) :
    zSymRepState k = basisState (fun _ : Fin k ↦ (0 : Fin 2)) := by rfl

/-- `zSymRepState k` factors pointwise as the `k`-fold tensor power of `zSymState1`. -/
theorem zSymRepState_apply (k : ℕ) (b : Fin k → Fin 2) :
    zSymRepState k b = ∏ i : Fin k, zSymState1 ![b i] := by
  rw [zSymRepState_def, basisState_apply]
  by_cases hb : b = fun _ : Fin k ↦ (0 : Fin 2)
  · subst hb; simp [zSymState1_def]
  · simp only [hb, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin k, b i ≠ 0 := by
      by_contra hall; push Not at hall; exact hb (funext hall)
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : (![b i] : Fin 1 → Fin 2) ≠ ![0] := fun h ↦ hi (congrFun h 0)
    simp [zSymState1_def, hne]

/-- `zSymRepState k` has unit norm for every `k : ℕ`. -/
theorem norm_zSymRepState (k : ℕ) : ‖zSymRepState k‖ = 1 := norm_basisState _

/-- `zSymRepState k` is a common eigenstate of `haarDiagonalMeasure (Fin 2)` for every `k : ℕ`. -/
theorem isCommonEigenstate_zSymRepState (k : ℕ) :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) k (zSymRepState k) :=
  isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 0) (hammingWeight_basisState (by simp))

/-- The `k`-slot naive repetition protocol `zSymRepState k` has zero Type-I error. -/
theorem zSymRepState_typeIError (k : ℕ) :
    typeIError (haarDiagonalMeasure (Fin 2)) k (parallelProtocolComb (zSymRepState k)) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) (norm_zSymRepState k)
    (isCommonEigenstate_zSymRepState k)

/-- Exact `S³` transition amplitude of `zSymRepState k`: `(p₀ + i p₃)^k`. -/
theorem zSymRepState_amplitude (k : ℕ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪zSymRepState k, WithLp.toLp 2 (unitaryTensorPow k
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (zSymRepState k).ofLp)⟫_ℂ =
      ((p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)) ^ k := by
  rw [zSymRepState_def, inner_basisState_unitaryTensorPow, unitaryTensorPow_apply]
  simp [coe_su2OfSphere_apply]

/-- Squared modulus of the `S³` transition amplitude of `zSymRepState k`: `(p₀² + p₃²)^k`. -/
theorem zSymRepState_norm_sq_amplitude (k : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖⟪zSymRepState k, WithLp.toLp 2 (unitaryTensorPow k
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (zSymRepState k).ofLp)⟫_ℂ‖ ^ 2 =
      (p.1 0 ^ 2 + p.1 3 ^ 2) ^ k := by
  rw [zSymRepState_amplitude k p]
  simpa only [Complex.ofReal_one, mul_one, one_pow] using norm_sq_u00_pow_mul_ofReal p k 1

/-- Exact Haar performance-operator trace for the `k`-fold repetition state `zSymRepState k`:
$1 / (k + 1)$. -/
theorem zSymRepState_trace_performanceOp (k : ℕ) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) k * stateChoiTest (zSymRepState k)).trace =
      1 / ((k + 1 : ℕ) : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 (zSymRepState k)
    (fun r _ ↦ r ^ k) (by fun_prop) (zSymRepState_norm_sq_amplitude k)]
  have hint : ∫ x in (0 : ℝ)..1, x ^ k = 1 / ((k + 1 : ℕ) : ℝ) := by
    have h := intervalIntegral_pow_mul_one_sub_pow k 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero,
      Nat.factorial_succ, Nat.cast_mul] at h
    rw [h]
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfk]
  rw [hint]; push_cast; rfl

/-- Real Type-II error of the `k`-fold naive repetition Z-symmetry protocol: $1 / (k + 1)$. -/
theorem zSymRepState_typeIIError (k : ℕ) :
    typeIIError (haarUnitaryMeasure (Fin 2)) k (parallelProtocolComb (zSymRepState k)) =
      1 / ((k + 1 : ℕ) : ℝ) := by
  rw [typeIIError_parallelProtocolComb, zSymRepState_trace_performanceOp,
    ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Naive `1 + 1` repetition (`|00⟩`, `zSymRepState 2`) has performance-operator trace `1 / 3`. -/
theorem zSymRep00_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 2 * stateChoiTest (zSymRepState 2)).trace =
      (1 / 3 : ℂ) := by simpa using zSymRepState_trace_performanceOp 2

/-- Naive `1 + 1` repetition (`|00⟩`, `zSymRepState 2`) achieves Type-II error `1 / 3`. -/
theorem zSymRep00_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 2 (parallelProtocolComb (zSymRepState 2)) = 1 / 3 := by
  simpa using zSymRepState_typeIIError 2

/-- Naive `1 + 1 + 1` repetition (`|000⟩`, `zSymRepState 3`) has trace `1 / 4`. -/
theorem zSymRep000_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 3 * stateChoiTest (zSymRepState 3)).trace =
      (1 / 4 : ℂ) := by simpa using zSymRepState_trace_performanceOp 3

/-- Naive `1 + 1 + 1` repetition (`|000⟩`, `zSymRepState 3`) achieves Type-II error `1 / 4`. -/
theorem zSymRep000_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 3 (parallelProtocolComb (zSymRepState 3)) = 1 / 4 := by
  simpa using zSymRepState_typeIIError 3

/-! #### 3-slot `1 + 2` naive repetition protocol (`|0⟩ ⊗ zSymState2`, Type-II error `3 / 16`) -/

/-- The 3-slot `1 + 2` naive repetition state
$\sin(\pi/12)|001\rangle + \cos(\pi/12)|010\rangle = |0\rangle \otimes \psi_2$. -/
def zSymRep12State : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
  ((Real.sin (Real.pi / 12) : ℝ) : ℂ) • basisState ![0, 0, 1] +
    ((Real.cos (Real.pi / 12) : ℝ) : ℂ) • basisState ![0, 1, 0]

/-- Definitional unfolding of `zSymRep12State`. -/
theorem zSymRep12State_def :
    zSymRep12State =
      ((Real.sin (Real.pi / 12) : ℝ) : ℂ) • basisState ![0, 0, 1] +
        ((Real.cos (Real.pi / 12) : ℝ) : ℂ) • basisState ![0, 1, 0] := by rfl

/-- `zSymRep12State` factors pointwise as `zSymState1 ⊗ zSymState2`. -/
theorem zSymRep12State_apply (b : Fin 3 → Fin 2) :
    zSymRep12State b =
      zSymState1 (fun i : Fin 1 ↦ b ⟨i.1, by omega⟩) *
        zSymState2 (fun j : Fin 2 ↦ b ⟨1 + j.1, by omega⟩) := by
  rw [zSymRep12State_def, zSymState1_def, zSymState2_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisState_apply]
  have hb0 : (fun i : Fin 1 ↦ b ⟨i.1, by omega⟩) = ![b 0] := by funext i; fin_cases i; rfl
  have hb12 : (fun j : Fin 2 ↦ b ⟨1 + j.1, by omega⟩) = ![b 1, b 2] := by
    funext j; fin_cases j <;> rfl
  have hbf : b = ![b 0, b 1, b 2] := by funext k; fin_cases k <;> rfl
  rw [hb0, hb12]; conv_lhs => rw [hbf]
  generalize b 0 = x0; generalize b 1 = x1; generalize b 2 = x2
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> simp

/-- `zSymRep12State` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymRep12State :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 3 zSymRep12State := by
  refine isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 1) ?_
  rw [zSymRep12State_def]
  exact hammingWeight_add (hammingWeight_smul _ (hammingWeight_basisState (by decide)))
    (hammingWeight_smul _ (hammingWeight_basisState (by decide)))

/-- Exact `S³` transition amplitude of `zSymRep12State`: `(p₀ + i p₃) * (r - s / 2)`. -/
theorem zSymRep12State_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymRep12State, WithLp.toLp 2 (unitaryTensorPow 3
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymRep12State.ofLp)⟫_ℂ =
      u₀₀ * ((r - s / 2 : ℝ) : ℂ) := by
  dsimp only
  rw [inner_unitaryTensorPow_of_factor (m₁ := 1) (m₂ := 2) rfl zSymState1 zSymState2
    zSymRep12State zSymRep12State_apply, zSymState1_amplitude p, zSymState2_amplitude p]

/-- `zSymRep12State` has unit norm. -/
theorem norm_zSymRep12State : ‖zSymRep12State‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymRep12State_amplitude]; simp [sphereUnitPointZ])

/-- The 3-slot `1 + 2` naive repetition protocol has zero Type-I error. -/
theorem zSymRep12State_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 3 (parallelProtocolComb zSymRep12State) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymRep12State
    isCommonEigenstate_zSymRep12State

/-- Squared modulus of the `S³` transition amplitude of `zSymRep12State`: `r * (r - s / 2)²`. -/
theorem zSymRep12State_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymRep12State, WithLp.toLp 2 (unitaryTensorPow 3
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymRep12State.ofLp)⟫_ℂ‖ ^ 2 =
      r * (r - s / 2) ^ 2 := by
  dsimp only; rw [zSymRep12State_amplitude p]
  simpa only [pow_one] using norm_sq_u00_pow_mul_ofReal p 1
    ((p.1 0 ^ 2 + p.1 3 ^ 2) - (p.1 1 ^ 2 + p.1 2 ^ 2) / 2)

/-- Exact 3-slot Haar performance-operator trace for `zSymRep12State`: `3 / 16`. -/
theorem zSymRep12State_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 3 * stateChoiTest zSymRep12State).trace =
      (3 / 16 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymRep12State
    (fun r s ↦ r * (r - s / 2) ^ 2) (by fun_prop) zSymRep12State_norm_sq_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, x * (x - (1 - x) / 2) ^ 2 = (3 / 16 : ℝ) := by
    have hpt (x : ℝ) :
        x * (x - (1 - x) / 2) ^ 2 = betaCombo [(1, 3, 0), (-1, 2, 1), (1 / 4, 1, 2)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 3-slot `1 + 2` naive repetition protocol: `3 / 16`. -/
theorem zSymRep12State_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 3 (parallelProtocolComb zSymRep12State) = 3 / 16 := by
  rw [typeIIError_parallelProtocolComb, zSymRep12State_trace_performanceOp]; norm_num

/-! #### 4-slot `1 + 3` naive repetition protocol (`|0⟩ ⊗ zSymState3`, Type-II error `2 / 15`) -/

/-- The 4-slot `1 + 3` naive repetition state
$\frac{1}{\sqrt{2}}(|0001\rangle + |0010\rangle) = |0\rangle \otimes \psi_3$. -/
def zSymRep13State : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisState ![0, 0, 0, 1] + basisState ![0, 0, 1, 0])

/-- Definitional unfolding of `zSymRep13State`. -/
theorem zSymRep13State_def :
    zSymRep13State =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (basisState ![0, 0, 0, 1] + basisState ![0, 0, 1, 0]) := by rfl

/-- `zSymRep13State` factors pointwise as `zSymState1 ⊗ zSymState3`. -/
theorem zSymRep13State_apply (b : Fin 4 → Fin 2) :
    zSymRep13State b =
      zSymState1 (fun i : Fin 1 ↦ b ⟨i.1, by omega⟩) *
        zSymState3 (fun j : Fin 3 ↦ b ⟨1 + j.1, by omega⟩) := by
  rw [zSymRep13State_def, zSymState1_def, zSymState3_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisState_apply]
  have hb0 : (fun i : Fin 1 ↦ b ⟨i.1, by omega⟩) = ![b 0] := by funext i; fin_cases i; rfl
  have hb123 : (fun j : Fin 3 ↦ b ⟨1 + j.1, by omega⟩) = ![b 1, b 2, b 3] := by
    funext j; fin_cases j <;> rfl
  have hbf : b = ![b 0, b 1, b 2, b 3] := by funext k; fin_cases k <;> rfl
  rw [hb0, hb123]; conv_lhs => rw [hbf]
  generalize b 0 = x0; generalize b 1 = x1; generalize b 2 = x2; generalize b 3 = x3
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> simp

/-- `zSymRep13State` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymRep13State :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 4 zSymRep13State := by
  refine isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 1) ?_
  rw [zSymRep13State_def]
  exact hammingWeight_smul _ (hammingWeight_add
    (hammingWeight_basisState (by decide)) (hammingWeight_basisState (by decide)))

/-- Exact `S³` transition amplitude of `zSymRep13State`: `(p₀ + i p₃)² * (r - s)`. -/
theorem zSymRep13State_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let u₀₀ : ℂ := (p.1 0 : ℂ) + Complex.I * (p.1 3 : ℂ)
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymRep13State, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymRep13State.ofLp)⟫_ℂ =
      u₀₀ ^ 2 * ((r - s : ℝ) : ℂ) := by
  dsimp only
  rw [inner_unitaryTensorPow_of_factor (m₁ := 1) (m₂ := 3) rfl zSymState1 zSymState3
    zSymRep13State zSymRep13State_apply, zSymState1_amplitude p, zSymState3_amplitude p]; ring

/-- `zSymRep13State` has unit norm. -/
theorem norm_zSymRep13State : ‖zSymRep13State‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymRep13State_amplitude]; simp [sphereUnitPointZ])

/-- The 4-slot `1 + 3` naive repetition protocol has zero Type-I error. -/
theorem zSymRep13State_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 4 (parallelProtocolComb zSymRep13State) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymRep13State
    isCommonEigenstate_zSymRep13State

/-- Squared modulus of the `S³` transition amplitude of `zSymRep13State`: `r² * (r - s)²`. -/
theorem zSymRep13State_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymRep13State, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymRep13State.ofLp)⟫_ℂ‖ ^ 2 =
      r ^ 2 * (r - s) ^ 2 := by
  dsimp only; rw [zSymRep13State_amplitude p]
  exact norm_sq_u00_pow_mul_ofReal p 2 ((p.1 0 ^ 2 + p.1 3 ^ 2) - (p.1 1 ^ 2 + p.1 2 ^ 2))

/-- Exact 4-slot Haar performance-operator trace for `zSymRep13State`: `2 / 15`. -/
theorem zSymRep13State_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 4 * stateChoiTest zSymRep13State).trace =
      (2 / 15 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymRep13State
    (fun r s ↦ r ^ 2 * (r - s) ^ 2) (by fun_prop) zSymRep13State_norm_sq_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, x ^ 2 * (x - (1 - x)) ^ 2 = (2 / 15 : ℝ) := by
    have hpt (x : ℝ) :
        x ^ 2 * (x - (1 - x)) ^ 2 = betaCombo [(1, 4, 0), (-2, 3, 1), (1, 2, 2)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 4-slot `1 + 3` naive repetition protocol: `2 / 15`. -/
theorem zSymRep13State_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb zSymRep13State) = 2 / 15 := by
  rw [typeIIError_parallelProtocolComb, zSymRep13State_trace_performanceOp]; norm_num

/-! #### 4-slot `2 + 2` naive repetition protocol (`zSymState2 ⊗ zSymState2`, error `11 / 80`) -/

/-- The 4-slot `2 + 2` naive repetition state
$(\sin(\pi/12)|01\rangle + \cos(\pi/12)|10\rangle)^{\otimes 2}$. -/
def zSymRep22State : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  WithLp.toLp 2 fun b : Fin 4 → Fin 2 ↦
    zSymState2 (fun i : Fin 2 ↦ b ⟨i.1, by omega⟩) *
      zSymState2 (fun j : Fin 2 ↦ b ⟨2 + j.1, by omega⟩)

/-- Definitional unfolding of `zSymRep22State`. -/
theorem zSymRep22State_def :
    zSymRep22State =
      WithLp.toLp 2 fun b : Fin 4 → Fin 2 ↦
        zSymState2 (fun i : Fin 2 ↦ b ⟨i.1, by omega⟩) *
          zSymState2 (fun j : Fin 2 ↦ b ⟨2 + j.1, by omega⟩) := by rfl

/-- `zSymRep22State` factors pointwise as `zSymState2 ⊗ zSymState2`. -/
theorem zSymRep22State_apply (b : Fin 4 → Fin 2) :
    zSymRep22State b =
      zSymState2 (fun i : Fin 2 ↦ b ⟨i.1, by omega⟩) *
        zSymState2 (fun j : Fin 2 ↦ b ⟨2 + j.1, by omega⟩) := by rfl

/-- `zSymRep22State` is a common eigenstate of `haarDiagonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_zSymRep22State :
    IsCommonEigenstate (haarDiagonalMeasure (Fin 2)) 4 zSymRep22State :=
  isCommonEigenstate_haarDiagonal_of_hammingWeight (w := 2)
    (hammingWeight_of_factor (m₁ := 2) (m₂ := 2) rfl zSymRep22State_apply
      zSymState2_hammingWeight zSymState2_hammingWeight)

/-- Exact `S³` transition amplitude of `zSymRep22State`: `(r - s / 2)²`. -/
theorem zSymRep22State_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ⟪zSymRep22State, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymRep22State.ofLp)⟫_ℂ =
      (((r - s / 2) ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [inner_unitaryTensorPow_of_factor (m₁ := 2) (m₂ := 2) rfl zSymState2 zSymState2
    zSymRep22State zSymRep22State_apply, zSymState2_amplitude p, Complex.ofReal_pow]; ring

/-- `zSymRep22State` has unit norm. -/
theorem norm_zSymRep22State : ‖zSymRep22State‖ = 1 :=
  norm_eq_one_of_su2_amplitudeZ (by rw [zSymRep22State_amplitude]; simp [sphereUnitPointZ])

/-- The 4-slot `2 + 2` naive repetition protocol has zero Type-I error. -/
theorem zSymRep22State_typeIError :
    typeIError (haarDiagonalMeasure (Fin 2)) 4 (parallelProtocolComb zSymRep22State) = 0 :=
  typeIError_parallelProtocolComb (haarDiagonalMeasure (Fin 2)) norm_zSymRep22State
    isCommonEigenstate_zSymRep22State

/-- Squared modulus of the `S³` transition amplitude of `zSymRep22State`: `(r - s / 2)⁴`. -/
theorem zSymRep22State_norm_sq_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let r : ℝ := p.1 0 ^ 2 + p.1 3 ^ 2
    let s : ℝ := p.1 1 ^ 2 + p.1 2 ^ 2
    ‖⟪zSymRep22State, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ zSymRep22State.ofLp)⟫_ℂ‖ ^ 2 =
      (r - s / 2) ^ 4 := by
  dsimp only; rw [zSymRep22State_amplitude p, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Exact 4-slot Haar performance-operator trace for `zSymRep22State`: `11 / 80`. -/
theorem zSymRep22State_trace_performanceOp :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 4 * stateChoiTest zSymRep22State).trace =
      (11 / 80 : ℂ) := by
  rw [trace_performanceOp_haarUnitary_eq_intervalIntegral_of_pair_03 zSymRep22State
    (fun r s ↦ (r - s / 2) ^ 4) (by fun_prop) zSymRep22State_norm_sq_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, (x - (1 - x) / 2) ^ 4 = (11 / 80 : ℝ) := by
    have hpt (x : ℝ) : (x - (1 - x) / 2) ^ 4 =
        betaCombo [(1, 4, 0), (-2, 3, 1), (3 / 2, 2, 2), (-1 / 2, 1, 3), (1 / 16, 0, 4)] x := by
      simp only [betaCombo]; ring
    simp_rw [hpt]; rw [integral_betaCombo]; norm_num [Nat.factorial]
  rw [hint]; norm_num

/-- Real Type-II error of the 4-slot `2 + 2` naive repetition protocol: `11 / 80`. -/
theorem zSymRep22State_typeIIError :
    typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb zSymRep22State) = 11 / 80 := by
  rw [typeIIError_parallelProtocolComb, zSymRep22State_trace_performanceOp]; norm_num

end ZSymmetryNaiveRepetition

end Papers.arxiv_2411_14292
