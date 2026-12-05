module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.CalibrationProbability
public import Papers.arxiv_2402_17911.ShallowWalkBridge

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sample Complexity of Direct Calibration for Robust Shallow Shadows

Formalizes the $k$-local Pauli-weight counting and Cauchy--Schwarz trace inequality
(`main.tex:532-534`, Eq. (25)), and simultaneous calibration sample-complexity guarantees
(`theorem:calibration1` in Section 3.2 at `main.tex:252-260`, Eq. (7); `theorem:calibration1_formal`
in Appendix B.1 at `main.tex:508-538`, Eqs. (22)--(26)) under standard Lean axioms for
`arXiv:2402.17911v2`.

## Main declarations

- `card_nonempty_subsets_le_pow`: cardinality bound $\le N^k$ on non-empty $k$-local subsets of
  `Fin N`.
- `sum_norm_trace_pauli_mul_le`: $k$-local Cauchy--Schwarz Pauli trace bound
  $2^{-N} \sum_P |\mathrm{Tr}(P O)| \le 2^k \|O\|_\infty$.
- `calibration_sample_complexity`, `calibration_sample_complexity_64`,
  `calibration_sample_complexity_informal`: simultaneous direct-calibration sample-complexity
  guarantees (`theorem:calibration1_formal` and `theorem:calibration1`).
- `calibration_sample_complexity_witness`: concrete $N = 2$ unconditional non-vacuity witness
  instantiating `calibration_sample_complexity_64`.

## Source correspondence

- Section 3.2 (`\label{sec:noise}`, `main.tex:252-260`, Theorem 2 / `theorem:calibration1`,
  Eq. (7)): `calibration_sample_complexity_informal`.
- Appendix B.1 (`main.tex:508-538`, Theorem 4 / `theorem:calibration1_formal`, Eqs. (22)--(26)):
  `card_nonempty_subsets_le_pow`, `sum_norm_trace_pauli_mul_le` (`main.tex:533`, Eq. (25)),
  `calibration_sample_complexity`, `calibration_sample_complexity_64` (`main.tex:536`, Eq. (26)),
  and `calibration_sample_complexity_witness`.

## Formalization notes

- `main.tex:257, 513` state strict error `< \varepsilon 2^k \|O\|_\infty`, which fails at $O = 0$;
  the formalized statements prove `≤ \varepsilon 2^k \|O\|_\infty` unconditionally and strict `<`
  when `O ≠ 0`.
- Appendix B.1 (`main.tex:524`) mentions $n \le 34 \gamma^{-2} \ln(\delta^{-1})$ when citing a
  concentration bound (`main.tex:521-523`), and `main.tex:535` sets $\gamma = \varepsilon
  |\omega_\lambda(P_\alpha)|$ for $|\widetilde{\omega}_\lambda(P)\omega_\lambda(P)^{-1}-1| \le
  \varepsilon$ whereas `main.tex:527` bounds $|\widetilde{\omega}_\lambda(P)^{-1}\omega_\lambda(P)
  - 1|$. Here `calibration_sample_complexity` uses the exact two-sided Hoeffding bound
  $2\exp(-R\gamma^2/2)$ with $\gamma = \frac{\varepsilon}{1+\varepsilon}|\omega_\lambda(P_\alpha)|$
  (giving $|\widetilde{\omega}_\lambda(P)^{-1}\omega_\lambda(P) - 1| < \varepsilon$ directly) and
  recovers the constant $64$ in `calibration_sample_complexity_64` (`main.tex:536`, Eq. (26)) for
  $0 < \varepsilon \le 1$ since $2((1+\varepsilon)/\varepsilon)^2 \le 8\varepsilon^{-2} \le
  64\varepsilon^{-2}$.
- `main.tex:536` equates $|\omega_\lambda(P_\alpha)^{-1}|^2$ with $\|P_\alpha\|_{\mathrm{sh}}^4$
  (valid in the noiseless regime); the formalized bounds take `maxInvSq` directly as an upper
  bound on $|\omega_\lambda(P)|^{-2}$.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator NNReal

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-! ### 4. Subset Counting and $k$-Local Cauchy--Schwarz Trace Bound -/

/-- Number of non-empty subsets of `Fin N` of cardinality at most `k` is at most $N^k$. -/
theorem card_nonempty_subsets_le_pow (N k : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin N) ↦ S.Nonempty ∧ S.card ≤ k).card ≤ N ^ k := by
  have hpart : Finset.univ.filter (fun S : Finset (Fin N) ↦ S.Nonempty ∧ S.card ≤ k) =
      (Finset.Icc 1 k).biUnion (fun j ↦ (Finset.univ : Finset (Fin N)).powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ, Finset.nonempty_iff_ne_empty, ne_eq]
    constructor
    · rintro ⟨hne, hle⟩
      exact ⟨S.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), hle⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
      exact ⟨fun h ↦ by simp [h] at hj1, hjk⟩
  rw [hpart, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    clear hpart
    cases k with
    | zero => simp
    | succ k =>
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        rcases le_or_gt N 1 with hN1 | hN2
        · have hch : N.choose (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hch, zero_add]
          rcases Nat.eq_zero_or_pos N with rfl | hpos
          · have h0a : 0 ^ (k + 1) = 0 := zero_pow (by omega)
            have h0b : 0 ^ (k + 2) = 0 := zero_pow (by omega)
            simpa [h0a, h0b] using ih
          · exact le_trans ih (Nat.pow_le_pow_right hpos (by omega))
        · have hfact : 2 ≤ (k + 2).factorial := by
            simpa using Nat.factorial_le (by omega : 2 ≤ k + 2)
          have hdesc : N.choose (k + 2) * (k + 2).factorial ≤ N ^ (k + 2) := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow N (k + 2)
          have h1 : 2 * N.choose (k + 2) ≤ N ^ (k + 2) := by
            have h1' : N.choose (k + 2) * 2 ≤ N.choose (k + 2) * (k + 2).factorial :=
              Nat.mul_le_mul_left _ hfact
            linarith
          have h2 : 2 * N ^ (k + 1) ≤ N ^ (k + 2) := by
            calc 2 * N ^ (k + 1) ≤ N * N ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
              _ = N ^ (k + 2) := (pow_succ' N (k + 1)).symm
          change N.choose (k + 2) + ∑ j ∈ Finset.Icc 1 (k + 1), N.choose j ≤ N ^ (k + 2)
          omega
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun s hi hj ↦
      hij (by rw [← (Finset.mem_powersetCard.mp hi).2, ← (Finset.mem_powersetCard.mp hj).2])

/-- Hilbert--Schmidt Parseval identity for $N$-qubit matrices in the Pauli basis. -/
private lemma re_trace_conjTranspose_mul_self_eq_sum_pauli {N : ℕ} (O : QMat N) :
    ((Oᴴ * O).trace).re =
      ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖ ^ 2 := by
  have hexp : O = ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
      (O * pauliStringOp P).trace • pauliStringOp P := pauli_basis_expansion O
  have hexpH : Oᴴ = ((2 : ℂ) ^ N)⁻¹ • ∑ Q : PauliString N,
      star ((O * pauliStringOp Q).trace) • pauliStringOp Q := by
    conv_lhs => rw [hexp]
    rw [Matrix.conjTranspose_smul, star_inv₀, show star ((2 : ℂ) ^ N) = (2 : ℂ) ^ N by
      norm_cast]
    congr 1; rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Q _ ↦ by
      rw [Matrix.conjTranspose_smul, pauliStringOp_conjTranspose]
  have htr : (Oᴴ * O).trace =
      ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N,
        star ((O * pauliStringOp P).trace) * (O * pauliStringOp P).trace := by
    conv_lhs => arg 1; arg 1; rw [hexpH]
    conv_lhs => arg 1; arg 2; rw [hexp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.trace_sum]
    have hinner (Q : PauliString N) :
        ((star ((O * pauliStringOp Q).trace) • pauliStringOp Q) *
          ∑ P : PauliString N, (O * pauliStringOp P).trace • pauliStringOp P).trace =
          (2 : ℂ) ^ N * (star ((O * pauliStringOp Q).trace) * (O * pauliStringOp Q).trace) := by
      rw [Matrix.smul_mul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul, smul_eq_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [mul_assoc (((2 : ℂ) ^ N)⁻¹), ← mul_assoc (((2 : ℂ) ^ N)⁻¹) ((2 : ℂ) ^ N),
      inv_mul_cancel₀ h2N, one_mul]
  rw [htr]
  have h2 : (((2 : ℂ) ^ N)⁻¹) = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Matrix.trace_mul_comm O (pauliStringOp P), RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Frobenius operator-norm bound $\mathrm{Tr}(O^\dagger O) \le 2^N \|O\|_\infty^2$. -/
private lemma re_trace_conjTranspose_mul_self_le {N : ℕ} (O : QMat N) :
    ((Oᴴ * O).trace).re ≤ (2 : ℝ) ^ N * ‖O‖ ^ 2 := by
  have htr : ((Oᴴ * O).trace).re =
      ∑ y : Fin N → Fin 2, ∑ x : Fin N → Fin 2, ‖O x y‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hcol (y : Fin N → Fin 2) : ∑ x : Fin N → Fin 2, ‖O x y‖ ^ 2 ≤ ‖O‖ ^ 2 := by
    let e_y : EuclideanSpace ℂ (Fin N → Fin 2) :=
      (EuclideanSpace.equiv (Fin N → Fin 2) ℂ).symm (Pi.single y 1)
    have he_norm : ‖e_y‖ = 1 := by
      have hsq : ‖e_y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e_y, apply_ite norm]
      nlinarith [norm_nonneg e_y]
    have hmul : ‖(EuclideanSpace.equiv (Fin N → Fin 2) ℂ).symm (O *ᵥ e_y)‖ ≤ ‖O‖ := by
      simpa [he_norm] using Matrix.l2_opNorm_mulVec O e_y
    have hsq_vec : ‖(EuclideanSpace.equiv (Fin N → Fin 2) ℂ).symm (O *ᵥ e_y)‖ ^ 2 =
        ∑ x : Fin N → Fin 2, ‖O x y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxy : (O *ᵥ e_y) x = O x y := by
        simp [Matrix.mulVec, dotProduct, e_y]
      simp [hxy]
    rw [← hsq_vec]
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin N → Fin 2) ℂ).symm (O *ᵥ e_y)),
      norm_nonneg O]
  rw [htr]
  calc ∑ y : Fin N → Fin 2, ∑ x : Fin N → Fin 2, ‖O x y‖ ^ 2
      ≤ ∑ _ : Fin N → Fin 2, ‖O‖ ^ 2 := Finset.sum_le_sum fun y _ ↦ hcol y
    _ = (2 : ℝ) ^ N * ‖O‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl

/-- $k$-local Cauchy--Schwarz trace inequality (`main.tex:533`): for any observable `O`
supported on `S` with `S.card ≤ k`,
$2^{-N} \sum_P |\mathrm{Tr}(P O)| \le 2^k \|O\|_\infty$. -/
theorem sum_norm_trace_pauli_mul_le {N k : ℕ} (S : Finset (Fin N)) (hS : S.card ≤ k)
    (O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (hsupp : ∀ P : PauliString N, ¬pauliSupport P ⊆ S → (pauliStringOp P * O).trace = 0) :
    ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖ ≤
      (2 : ℝ) ^ k * ‖O‖ := by
  let T : Finset (PauliString N) := Finset.univ.filter fun P ↦ pauliSupport P ⊆ S
  have hT_card : T.card ≤ 4 ^ k := by
    let e : {P : PauliString N // pauliSupport P ⊆ S} ≃ (S → PauliOp) :=
      { toFun P j := P.1 j.1
        invFun f := ⟨fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else .I, by
          intro j hj; by_contra hjS
          exact mem_pauliSupport.mp hj (by simp [hjS])⟩
        left_inv P := by
          ext j; dsimp; split_ifs with hj
          · rfl
          · by_contra hne
            exact hj (P.2 (mem_pauliSupport.mpr (Ne.symm hne)))
        right_inv f := by ext ⟨j, hj⟩; simp [hj] }
    have hcard : T.card = Fintype.card {P : PauliString N // pauliSupport P ⊆ S} := by
      rw [Fintype.card_subtype]
    rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, card_pauliOp]
    exact Nat.pow_le_pow_right (by norm_num) hS
  have hsum_T : ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖ =
      ∑ P ∈ T, ‖(pauliStringOp P * O).trace‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun P : PauliString N ↦ pauliSupport P ⊆ S)]
    have hzero : ∑ P ∈ Finset.univ.filter (fun P : PauliString N ↦ ¬pauliSupport P ⊆ S),
        ‖(pauliStringOp P * O).trace‖ = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        rw [hsupp P (Finset.mem_filter.mp hP).2, norm_zero]
    rw [hzero, add_zero]
  have hparseval : ∑ P ∈ T, ‖(pauliStringOp P * O).trace‖ ^ 2 ≤ ((2 : ℝ) ^ N * ‖O‖) ^ 2 := by
    have hsub : ∑ P ∈ T, ‖(pauliStringOp P * O).trace‖ ^ 2 ≤
        ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun P ↦ sq_nonneg _
    have h1 := re_trace_conjTranspose_mul_self_eq_sum_pauli O
    have h2 := re_trace_conjTranspose_mul_self_le O
    have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h3 : ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖ ^ 2 ≤
        (2 : ℝ) ^ N * ‖O‖ ^ 2 := h1 ▸ h2
    have h4 := mul_le_mul_of_nonneg_left h3 hpow.le
    rw [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] at h4
    refine le_trans hsub ?_
    nlinarith [h4]
  have hcs := sq_sum_le_card_mul_sum_sq (s := T) (f := fun P ↦ ‖(pauliStringOp P * O).trace‖)
  have hsq : (∑ P ∈ T, ‖(pauliStringOp P * O).trace‖) ^ 2 ≤
      ((2 : ℝ) ^ k * (2 : ℝ) ^ N * ‖O‖) ^ 2 := by
    have hcardR : (T.card : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hT_card
    calc (∑ P ∈ T, ‖(pauliStringOp P * O).trace‖) ^ 2
        ≤ (T.card : ℝ) * ∑ P ∈ T, ‖(pauliStringOp P * O).trace‖ ^ 2 := hcs
      _ ≤ (4 : ℝ) ^ k * ((2 : ℝ) ^ N * ‖O‖) ^ 2 :=
          mul_le_mul hcardR hparseval (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ k * (2 : ℝ) ^ N * ‖O‖) ^ 2 := by
          rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          ring
  have hsum_le : ∑ P ∈ T, ‖(pauliStringOp P * O).trace‖ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ N * ‖O‖ := by
    have hnonneg2 : 0 ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ N * ‖O‖ := by positivity
    exact (abs_le_of_sq_le_sq' hsq hnonneg2).2
  rw [hsum_T]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  calc ((2 : ℝ) ^ N)⁻¹ * ∑ P ∈ T, ‖(pauliStringOp P * O).trace‖
      ≤ ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ k * (2 : ℝ) ^ N * ‖O‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ k * ‖O‖ := by field_simp [hpow_pos.ne']

/-! ### 5. Main Calibration Theorems (`theorem:calibration1` & `theorem:calibration1_formal`) -/

/-- **Main calibration sample-complexity theorem** (`theorem:calibration1_formal`,
`main.tex:508-538`, Eqs. (22)--(26)): with probability at least $1 - \delta$ over `R ≥ 1` i.i.d.
calibration shots prepared in $|0\rangle\langle 0|^{\otimes N}$, direct calibration
simultaneously approximates every $k$-local observable $O$ on every density matrix $\rho$ to
precision $\varepsilon 2^k \|O\|_\infty$ (with strict inequality whenever $O \neq 0$), where
`maxInvSq` upper bounds $|\omega_\lambda(P)|^{-2}$ for `pauliWeightCount P ≤ k`. -/
theorem calibration_sample_complexity {N k R : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    {ε δ maxInvSq : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hscr : E.IsLocallyCliffordScrambled)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (hω_real : ∀ P : PauliString N, pauliWeightCount P ≤ k → (E.pauliWeight P).im = 0)
    (hω_ne : ∀ P : PauliString N, pauliWeightCount P ≤ k → E.pauliWeight P ≠ 0)
    (hmax : ∀ P : PauliString N, pauliWeightCount P ≤ k → ‖E.pauliWeight P‖⁻¹ ^ 2 ≤ maxInvSq)
    (hR1 : 1 ≤ R)
    (hR : 2 * ((1 + ε) / ε) ^ 2 * maxInvSq * (k * Real.log N + Real.log (2 / δ)) ≤ (R : ℝ)) :
    1 - δ ≤ calibEventProb E R
      {shots | ∀ (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ), Matrix.IsDensityMatrix ρ →
        ∀ (S : Finset (Fin N)) (O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
          S.card ≤ k →
          (∀ P : PauliString N, ¬pauliSupport P ⊆ S → (pauliStringOp P * O).trace = 0) →
          ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ - ρ) *
              O).trace‖ ≤ ε * (2 : ℝ) ^ k * ‖O‖ ∧
          (O ≠ 0 →
            ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ - ρ) *
                O).trace‖ < ε * (2 : ℝ) ^ k * ‖O‖)} := by
  classical
  let F : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun S₀ : Finset (Fin N) ↦ S₀.Nonempty ∧ S₀.card ≤ k
  let rep (S₀ : Finset (Fin N)) : PauliString N := fun j ↦ if j ∈ S₀ then .Z else .I
  have hrep_supp (S₀ : Finset (Fin N)) : pauliSupport (rep S₀) = S₀ := by
    ext j; simp [rep]
  have hrep_wt {S₀ : Finset (Fin N)} (hS₀ : S₀ ∈ F) : pauliWeightCount (rep S₀) ≤ k := by
    rw [pauliWeightCount_def, hrep_supp]
    exact (Finset.mem_filter.mp hS₀).2.2
  let α : ℝ := ε / (1 + ε)
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by
    dsimp [α]; rw [div_lt_one (by positivity)]; linarith
  let bad (S₀ : Finset (Fin N)) : Set (Fin R → ι × (Fin N → Fin 2)) :=
    {shots | α * ‖E.pauliWeight (rep S₀)‖ ≤
      |empiricalPauliWeight E shots (rep S₀) - (E.pauliWeight (rep S₀)).re|}
  have hlog_nonneg : 0 ≤ (k : ℝ) * Real.log N + Real.log (2 / δ) := by
    have h1 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have h2 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by
      rw [one_le_div hδ0]; linarith)
    positivity
  have hbad_le {S₀ : Finset (Fin N)} (hS₀ : S₀ ∈ F) :
      calibEventProb E R (bad S₀) ≤ ((N : ℝ) ^ k)⁻¹ * δ := by
    have hwt := hrep_wt hS₀
    have hne : E.pauliWeight (rep S₀) ≠ 0 := hω_ne _ hwt
    have hnorm_pos : 0 < ‖E.pauliWeight (rep S₀)‖ := norm_pos_iff.mpr hne
    have hγ_nonneg : 0 ≤ α * ‖E.pauliWeight (rep S₀)‖ := mul_nonneg hα_pos.le hnorm_pos.le
    have hhoeff := calibEventProb_abs_diff_ge_le E hscr hpost hprob_nonneg hprob_sum hR1
      (rep S₀) hγ_nonneg
    have hmax_le : 1 ≤ maxInvSq * ‖E.pauliWeight (rep S₀)‖ ^ 2 := by
      have hinv := hmax (rep S₀) hwt
      rw [inv_pow] at hinv
      exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hnorm_pos)).mp hinv
    have hexp_arg : (k : ℝ) * Real.log N + Real.log (2 / δ) ≤
        (R : ℝ) * (α * ‖E.pauliWeight (rep S₀)‖) ^ 2 / 2 := by
      have hcoeff_pos : 0 ≤ α ^ 2 * ‖E.pauliWeight (rep S₀)‖ ^ 2 / 2 := by positivity
      have hR_mul := mul_le_mul_of_nonneg_right hR hcoeff_pos
      have hcancel : (2 * ((1 + ε) / ε) ^ 2 * maxInvSq *
          ((k : ℝ) * Real.log N + Real.log (2 / δ))) *
          (α ^ 2 * ‖E.pauliWeight (rep S₀)‖ ^ 2 / 2) =
          (maxInvSq * ‖E.pauliWeight (rep S₀)‖ ^ 2) *
            ((k : ℝ) * Real.log N + Real.log (2 / δ)) := by
        dsimp [α]; field_simp [hε.ne', (by positivity : 1 + ε ≠ 0)]
      rw [hcancel] at hR_mul
      have h1 : (k : ℝ) * Real.log N + Real.log (2 / δ) ≤
          (maxInvSq * ‖E.pauliWeight (rep S₀)‖ ^ 2) *
            ((k : ℝ) * Real.log N + Real.log (2 / δ)) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hmax_le hlog_nonneg
      rw [mul_pow]
      linarith
    have hexp_le : Real.exp (-(R : ℝ) * (α * ‖E.pauliWeight (rep S₀)‖) ^ 2 / 2) ≤
        ((N : ℝ) ^ k)⁻¹ * (δ / 2) := by
      have hneg : -(R : ℝ) * (α * ‖E.pauliWeight (rep S₀)‖) ^ 2 / 2 ≤
          -((k : ℝ) * Real.log N + Real.log (2 / δ)) := by
        linarith
      have hexp1 := Real.exp_le_exp.mpr hneg
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) hkN
      have hrhs : Real.exp (-((k : ℝ) * Real.log N + Real.log (2 / δ))) =
          ((N : ℝ) ^ k)⁻¹ * (δ / 2) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log hNpos, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
      exact hexp1.trans_eq hrhs
    refine le_trans hhoeff ?_
    calc 2 * Real.exp (-(R : ℝ) * (α * ‖E.pauliWeight (rep S₀)‖) ^ 2 / 2)
        ≤ 2 * (((N : ℝ) ^ k)⁻¹ * (δ / 2)) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ = ((N : ℝ) ^ k)⁻¹ * δ := by ring
  let unionBad : Set (Fin R → ι × (Fin N → Fin 2)) := ⋃ S₀ ∈ F, bad S₀
  have hunion_le : calibEventProb E R unionBad ≤ δ := by
    have h1 := calibEventProb_biUnion_le E hprob_nonneg R F bad
    have h2 : ∑ S₀ ∈ F, calibEventProb E R (bad S₀) ≤
        ∑ _ ∈ F, ((N : ℝ) ^ k)⁻¹ * δ := Finset.sum_le_sum fun S₀ hS₀ ↦ hbad_le hS₀
    have hF_card : (F.card : ℝ) ≤ (N : ℝ) ^ k := by
      exact_mod_cast card_nonempty_subsets_le_pow N k
    have hNpow : (N : ℝ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast (by omega : N ≠ 0))
    calc calibEventProb E R unionBad
        ≤ ∑ S₀ ∈ F, calibEventProb E R (bad S₀) := h1
      _ ≤ (F.card : ℝ) * (((N : ℝ) ^ k)⁻¹ * δ) := by simpa using h2
      _ ≤ (N : ℝ) ^ k * (((N : ℝ) ^ k)⁻¹ * δ) :=
          mul_le_mul_of_nonneg_right hF_card (by positivity)
      _ = δ := by rw [← mul_assoc, mul_inv_cancel₀ hNpow, one_mul]
  have hgood_ge : 1 - δ ≤ calibEventProb E R unionBadᶜ := by
    rw [calibEventProb_compl E hprob_sum R unionBad]; linarith
  refine le_trans hgood_ge (calibEventProb_mono E hprob_nonneg R fun shots hshots ↦ ?_)
  have hgood_mem : ∀ S₀ ∈ F, |empiricalPauliWeight E shots (rep S₀) -
      (E.pauliWeight (rep S₀)).re| < α * ‖E.pauliWeight (rep S₀)‖ := by
    intro S₀ hS₀
    by_contra hge
    apply hshots
    exact Set.mem_iUnion₂.mpr ⟨S₀, hS₀, not_lt.mp hge⟩
  have hid_wt : E.pauliWeight (fun _ ↦ .I) = 1 := by
    have him0 : (E.pauliWeight (fun _ ↦ .I)).im = 0 :=
      hω_real (fun _ ↦ .I) (by simp [pauliWeightCount_def, pauliSupport_def])
    have hre1 := re_pauliWeight_id_eq_one E hscr hpost hprob_sum
    exact Complex.ext (by simp [hre1]) (by simp [him0])
  intro ρ hρ S O hSk hsupp
  let ωHat : PauliString N → ℂ := fun P ↦ (empiricalPauliWeight E shots P : ℂ)
  have hrel {P : PauliString N} (hPS : pauliSupport P ⊆ S) (hPne : P ≠ fun _ ↦ .I) :
      ‖(ωHat P)⁻¹ * E.pauliWeight P - 1‖ < ε := by
    let S₀ := pauliSupport P
    have hS₀_ne : S₀.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem; apply hPne; funext j
      by_contra hj
      have : j ∈ S₀ := mem_pauliSupport.mpr hj
      rw [hem] at this; exact Finset.notMem_empty j this
    have hS₀_le : S₀.card ≤ k := le_trans (Finset.card_le_card hPS) hSk
    have hS₀_F : S₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀_ne, hS₀_le⟩
    have hsupp_eq : pauliSupport P = pauliSupport (rep S₀) := (hrep_supp S₀).symm
    have hemp_eq : empiricalPauliWeight E shots P = empiricalPauliWeight E shots (rep S₀) :=
      empiricalPauliWeight_eq_of_support_eq E shots hsupp_eq
    have hω_eq : E.pauliWeight P = E.pauliWeight (rep S₀) :=
      E.pauliWeight_eq_of_support_eq hscr hsupp_eq
    have him : (E.pauliWeight P).im = 0 := hω_real P (by rwa [pauliWeightCount_def])
    have hωne : E.pauliWeight P ≠ 0 := hω_ne P (by rwa [pauliWeightCount_def])
    have hω_re : E.pauliWeight P = ((E.pauliWeight P).re : ℂ) := Complex.ext rfl (by simp [him])
    have hdiff_lt : ‖ωHat P - E.pauliWeight P‖ < α * ‖E.pauliWeight P‖ := by
      have hdiff : ωHat P - E.pauliWeight P =
          ((empiricalPauliWeight E shots P - (E.pauliWeight P).re : ℝ) : ℂ) := by
        conv_lhs => dsimp [ωHat]; rw [hω_re, ← Complex.ofReal_sub]
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, hemp_eq, hω_eq]
      exact hgood_mem S₀ hS₀_F
    have hnorm_pos : 0 < ‖E.pauliWeight P‖ := norm_pos_iff.mpr hωne
    have hωHat_gt : (1 - α) * ‖E.pauliWeight P‖ < ‖ωHat P‖ := by
      have htri : ‖E.pauliWeight P‖ - ‖ωHat P‖ ≤ ‖ωHat P - E.pauliWeight P‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (E.pauliWeight P) (ωHat P)
      linarith
    have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt
    have hωHat_pos : 0 < ‖ωHat P‖ := lt_trans (mul_pos h1mα_pos hnorm_pos) hωHat_gt
    have hratio : (ωHat P)⁻¹ * E.pauliWeight P - 1 = (ωHat P)⁻¹ * (E.pauliWeight P - ωHat P) := by
      have hne0 : ωHat P ≠ 0 := norm_pos_iff.mp hωHat_pos
      field_simp [hne0]
    rw [hratio, norm_mul, norm_inv, norm_sub_rev]
    calc ‖ωHat P‖⁻¹ * ‖ωHat P - E.pauliWeight P‖
        < ((1 - α) * ‖E.pauliWeight P‖)⁻¹ * (α * ‖E.pauliWeight P‖) := by
          refine mul_lt_mul'' ?_ hdiff_lt (inv_nonneg.mpr hωHat_pos.le) (norm_nonneg _)
          exact inv_strictAnti₀ (mul_pos h1mα_pos hnorm_pos) hωHat_gt
      _ = α / (1 - α) := by field_simp [hnorm_pos.ne', h1mα_pos.ne']
      _ = ε := by dsimp [α]; field_simp [(by positivity : 1 + ε ≠ 0)]; ring
  have hexp_err := trace_calibratedShadowState_sub_mul E hscr.isPauliScrambled ωHat ρ O
  have hterm_le (P : PauliString N) :
      ‖((ωHat P)⁻¹ * E.pauliWeight P - 1) * (ρ * pauliStringOp P).trace *
          (pauliStringOp P * O).trace‖ ≤
        ε * ‖(pauliStringOp P * O).trace‖ := by
    by_cases hP_id : P = fun _ ↦ .I
    · subst hP_id
      have h0 : (ωHat (fun _ ↦ .I))⁻¹ * E.pauliWeight (fun _ ↦ .I) - 1 = 0 := by
        simp [ωHat, hid_wt]
      rw [h0, zero_mul, zero_mul, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg _)
    · by_cases hPS : pauliSupport P ⊆ S
      · rw [norm_mul, norm_mul]
        have h1 : ‖(ωHat P)⁻¹ * E.pauliWeight P - 1‖ ≤ ε := (hrel hPS hP_id).le
        have h2 : ‖(ρ * pauliStringOp P).trace‖ ≤ 1 :=
          norm_trace_isDensityMatrix_mul_pauli_le_one hρ P
        have h12 : ‖(ωHat P)⁻¹ * E.pauliWeight P - 1‖ * ‖(ρ * pauliStringOp P).trace‖ ≤ ε := by
          calc ‖(ωHat P)⁻¹ * E.pauliWeight P - 1‖ * ‖(ρ * pauliStringOp P).trace‖
              ≤ ‖(ωHat P)⁻¹ * E.pauliWeight P - 1‖ * 1 :=
                mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
            _ = ‖(ωHat P)⁻¹ * E.pauliWeight P - 1‖ := mul_one _
            _ ≤ ε := h1
        exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      · rw [hsupp P hPS, mul_zero, norm_zero, mul_zero]
  have hle_bound : ‖((calibratedShadowState E ωHat ρ - ρ) * O).trace‖ ≤
      ε * (2 : ℝ) ^ k * ‖O‖ := by
    rw [hexp_err, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    calc ((2 : ℝ) ^ N)⁻¹ * ‖∑ P : PauliString N, _‖
        ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N,
            ‖((ωHat P)⁻¹ * E.pauliWeight P - 1) * (ρ * pauliStringOp P).trace *
              (pauliStringOp P * O).trace‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ε * ‖(pauliStringOp P * O).trace‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ ↦ hterm_le P) (by positivity)
      _ = ε * (((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ε * ((2 : ℝ) ^ k * ‖O‖) :=
          mul_le_mul_of_nonneg_left (sum_norm_trace_pauli_mul_le S hSk O hsupp) hε.le
      _ = ε * (2 : ℝ) ^ k * ‖O‖ := by ring
  refine ⟨hle_bound, fun hOne ↦ ?_⟩
  by_cases hex : ∃ P : PauliString N, P ≠ (fun _ ↦ .I) ∧ (pauliStringOp P * O).trace ≠ 0
  · obtain ⟨P₀, hP₀_ne, hP₀_tr⟩ := hex
    have hP₀_supp : pauliSupport P₀ ⊆ S := by
      by_contra hnot; exact hP₀_tr (hsupp P₀ hnot)
    have hstrict_term :
        ‖((ωHat P₀)⁻¹ * E.pauliWeight P₀ - 1) * (ρ * pauliStringOp P₀).trace *
            (pauliStringOp P₀ * O).trace‖ <
          ε * ‖(pauliStringOp P₀ * O).trace‖ := by
      rw [norm_mul, norm_mul]
      have h1 : ‖(ωHat P₀)⁻¹ * E.pauliWeight P₀ - 1‖ < ε := hrel hP₀_supp hP₀_ne
      have h2 : ‖(ρ * pauliStringOp P₀).trace‖ ≤ 1 :=
        norm_trace_isDensityMatrix_mul_pauli_le_one hρ P₀
      have h12 : ‖(ωHat P₀)⁻¹ * E.pauliWeight P₀ - 1‖ * ‖(ρ * pauliStringOp P₀).trace‖ < ε :=
        lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) h1
      exact mul_lt_mul_of_pos_right h12 (norm_pos_iff.mpr hP₀_tr)
    have hsum_lt : ∑ P : PauliString N,
        ‖((ωHat P)⁻¹ * E.pauliWeight P - 1) * (ρ * pauliStringOp P).trace *
          (pauliStringOp P * O).trace‖ <
        ∑ P : PauliString N, ε * ‖(pauliStringOp P * O).trace‖ :=
      Finset.sum_lt_sum (fun P _ ↦ hterm_le P) ⟨P₀, Finset.mem_univ P₀, hstrict_term⟩
    rw [hexp_err, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have h2N : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
    calc ((2 : ℝ) ^ N)⁻¹ * ‖∑ P : PauliString N, _‖
        ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N,
            ‖((ωHat P)⁻¹ * E.pauliWeight P - 1) * (ρ * pauliStringOp P).trace *
              (pauliStringOp P * O).trace‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) h2N.le
      _ < ((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ε * ‖(pauliStringOp P * O).trace‖ :=
          mul_lt_mul_of_pos_left hsum_lt h2N
      _ = ε * (((2 : ℝ) ^ N)⁻¹ * ∑ P : PauliString N, ‖(pauliStringOp P * O).trace‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ ε * ((2 : ℝ) ^ k * ‖O‖) :=
          mul_le_mul_of_nonneg_left (sum_norm_trace_pauli_mul_le S hSk O hsupp) hε.le
      _ = ε * (2 : ℝ) ^ k * ‖O‖ := by ring
  · push Not at hex
    have hzero_sum : ((calibratedShadowState E ωHat ρ - ρ) * O).trace = 0 := by
      rw [hexp_err]
      have hterm0 (P : PauliString N) :
          ((ωHat P)⁻¹ * E.pauliWeight P - 1) * (ρ * pauliStringOp P).trace *
            (pauliStringOp P * O).trace = 0 := by
        by_cases hP_id : P = fun _ ↦ .I
        · subst hP_id; simp [ωHat, hid_wt]
        · rw [hex P hP_id, mul_zero]
      simp [hterm0]
    rw [hzero_sum, norm_zero]
    exact mul_pos (mul_pos hε (by positivity)) (norm_pos_iff.mpr hOne)

/-- Specialization of `calibration_sample_complexity` for $0 < \varepsilon \le 1$ with the
explicit constant $64$ (`main.tex:536`, Eq. (26)). -/
theorem calibration_sample_complexity_64 {N k R : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    {ε δ maxInvSq : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hscr : E.IsLocallyCliffordScrambled)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (hω_real : ∀ P : PauliString N, pauliWeightCount P ≤ k → (E.pauliWeight P).im = 0)
    (hω_ne : ∀ P : PauliString N, pauliWeightCount P ≤ k → E.pauliWeight P ≠ 0)
    (hmax : ∀ P : PauliString N, pauliWeightCount P ≤ k → ‖E.pauliWeight P‖⁻¹ ^ 2 ≤ maxInvSq)
    (hR : Nat.ceil (64 * ε⁻¹ ^ 2 * maxInvSq * (k * Real.log N + Real.log (2 / δ))) ≤ R) :
    1 - δ ≤ calibEventProb E R
      {shots | ∀ (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ), Matrix.IsDensityMatrix ρ →
        ∀ (S : Finset (Fin N)) (O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
          S.card ≤ k →
          (∀ P : PauliString N, ¬pauliSupport P ⊆ S → (pauliStringOp P * O).trace = 0) →
          ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ - ρ) *
              O).trace‖ ≤ ε * (2 : ℝ) ^ k * ‖O‖ ∧
          (O ≠ 0 →
            ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ - ρ) *
                O).trace‖ < ε * (2 : ℝ) ^ k * ‖O‖)} := by
  have him_id : E.pauliWeight (fun _ ↦ .I) = 1 := by
    have him0 := hω_real (fun _ ↦ .I) (by simp [pauliWeightCount_def, pauliSupport_def])
    have hre1 := re_pauliWeight_id_eq_one E hscr hpost hprob_sum
    exact Complex.ext (by simp [hre1]) (by simp [him0])
  have hmax1 : 1 ≤ maxInvSq := by
    have := hmax (fun _ ↦ .I) (by simp [pauliWeightCount_def, pauliSupport_def])
    simpa [him_id] using this
  have hlogN : 0 ≤ (k : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by exact_mod_cast hN))
  have hlogδ : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hbound_pos : 0 < 64 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ)) := by
    have hlog_pos : 0 < (k : ℝ) * Real.log N + Real.log (2 / δ) := by linarith
    positivity
  have hceil_pos : 0 < Nat.ceil
      (64 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ))) :=
    Nat.ceil_pos.mpr hbound_pos
  have hR1 : 1 ≤ R := le_trans hceil_pos hR
  have hR_real : 64 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ)) ≤ (R : ℝ) :=
    Nat.ceil_le.mp hR
  have hcoeff : 2 * ((1 + ε) / ε) ^ 2 ≤ 64 * ε⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, mul_pow]
    have hsq : (1 + ε) ^ 2 ≤ 32 := by nlinarith
    nlinarith [sq_nonneg ε⁻¹]
  have hR' : 2 * ((1 + ε) / ε) ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ)) ≤
      (R : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (by linarith : 0 ≤ maxInvSq))
      (by linarith : 0 ≤ (k : ℝ) * Real.log N + Real.log (2 / δ))
    exact le_trans h1 hR_real
  exact calibration_sample_complexity E hN hk hkN hε0 hδ0 hδ1 hscr hpost hprob_nonneg hprob_sum
    hω_real hω_ne hmax hR1 hR'

/-- Informal calibration sample-complexity statement (`theorem:calibration1`, `main.tex:252-260`,
Eq. (7), and `theorem:calibration1_formal`, `main.tex:508-516`) with $\ln(\delta^{-1})$ for
$N \ge 2$ and $0 < \delta \le 1 / 2$. -/
theorem calibration_sample_complexity_informal {N k R : ℕ} {ι : Type*}
    (E : ClassicalShadowEnsemble N ι)
    (hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    {ε δ maxInvSq : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hscr : E.IsLocallyCliffordScrambled)
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re)
    (hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin N → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1)
    (hω_real : ∀ P : PauliString N, pauliWeightCount P ≤ k → (E.pauliWeight P).im = 0)
    (hω_ne : ∀ P : PauliString N, pauliWeightCount P ≤ k → E.pauliWeight P ≠ 0)
    (hmax : ∀ P : PauliString N, pauliWeightCount P ≤ k → ‖E.pauliWeight P‖⁻¹ ^ 2 ≤ maxInvSq)
    (hR : Nat.ceil (128 * ε⁻¹ ^ 2 * maxInvSq * (k * Real.log N + Real.log δ⁻¹)) ≤ R) :
    1 - δ ≤ calibEventProb E R
      {shots | ∀ (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ), Matrix.IsDensityMatrix ρ →
        ∀ (S : Finset (Fin N)) (O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
          S.card ≤ k →
          (∀ P : PauliString N, ¬pauliSupport P ⊆ S → (pauliStringOp P * O).trace = 0) →
          ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ - ρ) *
              O).trace‖ ≤ ε * (2 : ℝ) ^ k * ‖O‖ ∧
          (O ≠ 0 →
            ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ - ρ) *
                O).trace‖ < ε * (2 : ℝ) ^ k * ‖O‖)} := by
  have him_id : E.pauliWeight (fun _ ↦ .I) = 1 := by
    have him0 := hω_real (fun _ ↦ .I) (by simp [pauliWeightCount_def, pauliSupport_def])
    have hre1 := re_pauliWeight_id_eq_one E hscr hpost hprob_sum
    exact Complex.ext (by simp [hre1]) (by simp [him0])
  have hmax1 : 1 ≤ maxInvSq := by
    have := hmax (fun _ ↦ .I) (by simp [pauliWeightCount_def, pauliSupport_def])
    simpa [him_id] using this
  have h2_le_inv : 2 ≤ δ⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log δ⁻¹ :=
    Real.log_le_log (by norm_num) h2_le_inv
  have hlog2_div : Real.log (2 / δ) ≤ 2 * Real.log δ⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul (by norm_num) (inv_ne_zero hδ0.ne')]
    linarith
  have hlogN : 0 ≤ (k : ℝ) * Real.log N :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hlog_le : (k : ℝ) * Real.log N + Real.log (2 / δ) ≤
      2 * ((k : ℝ) * Real.log N + Real.log δ⁻¹) := by linarith
  have hR_real : 64 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ)) ≤ (R : ℝ) := by
    have h1 := Nat.ceil_le.mp hR
    have h2 : 64 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ)) ≤
        128 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log δ⁻¹) := by
      have hc : 0 ≤ 64 * ε⁻¹ ^ 2 * maxInvSq := by positivity
      calc 64 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log (2 / δ))
          ≤ 64 * ε⁻¹ ^ 2 * maxInvSq * (2 * ((k : ℝ) * Real.log N + Real.log δ⁻¹)) :=
            mul_le_mul_of_nonneg_left hlog_le hc
        _ = 128 * ε⁻¹ ^ 2 * maxInvSq * ((k : ℝ) * Real.log N + Real.log δ⁻¹) := by ring
    exact le_trans h2 h1
  exact calibration_sample_complexity_64 E (by omega) hk hkN hε0 hε1 hδ0 (by linarith)
    hscr hpost hprob_nonneg hprob_sum hω_real hω_ne hmax (Nat.ceil_le.mpr hR_real)

/-- Concrete unconditional non-vacuity witness instantiating `calibration_sample_complexity_64` on
the 2-qubit noisy random-Pauli ensemble
`randomPauliNoisyEnsemble 2 (depolarizingNoiseTerms 2 (1 / 4))` with `k = 1`, `ε = 1 / 2`,
`δ = 1 / 4`, and explicit shot count `R = 20000`. -/
theorem calibration_sample_complexity_witness :
    let E := randomPauliNoisyEnsemble 2 (depolarizingNoiseTerms 2 (1 / 4))
    let R : ℕ := 20000
    let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := basisProj (fun _ ↦ 0)
    let S : Finset (Fin 2) := {0}
    let O : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
      pauliStringOp (fun j ↦ if j = 0 then .Z else .I)
    Matrix.IsDensityMatrix ρ ∧ S.card ≤ 1 ∧ O ≠ 0 ∧
      (∀ P : PauliString 2, ¬pauliSupport P ⊆ S → (pauliStringOp P * O).trace = 0) ∧
      3 / 4 ≤ calibEventProb E R
        {shots | ∀ (ρ' : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
          Matrix.IsDensityMatrix ρ' →
          ∀ (S' : Finset (Fin 2)) (O' : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
            S'.card ≤ 1 →
            (∀ P : PauliString 2, ¬pauliSupport P ⊆ S' → (pauliStringOp P * O').trace = 0) →
            ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ' - ρ') *
                O').trace‖ ≤ (1 / 2 : ℝ) * 2 ^ 1 * ‖O'‖ ∧
            (O' ≠ 0 →
              ‖((calibratedShadowState E (fun P ↦ (empiricalPauliWeight E shots P : ℂ)) ρ' - ρ') *
                  O').trace‖ < (1 / 2 : ℝ) * 2 ^ 1 * ‖O'‖)} := by
  intro E R ρ S O
  let maxInvSq : ℝ := 9 * Real.exp (1 / 2)
  have hscr : E.IsLocallyCliffordScrambled :=
    isLocallyCliffordScrambled_randomPauliNoisyEnsemble 2 _
  have hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ := fun c _ ↦
    ⟨cliffordStringOp c, cliffordStringOp_mem_unitaryGroup c, fun _ ↦ by
      dsimp [E]; exact randomPauliNoisyEnsemble_postChannel _ _ _ _⟩
  have hterms : ∀ t ∈ depolarizingNoiseTerms 2 (1 / 4), 0 ≤ t.1 :=
    depolarizingNoiseTerms_nonneg 2 (by norm_num)
  have hdm (c : Fin 2 → Clifford1) :
      Matrix.IsDensityMatrix (E.physChannel c (basisProj (fun _ ↦ 0))) := by
    rw [randomPauliNoisyEnsemble_physChannel]
    refine isDensityMatrix_exp_pauliLindblad _ hterms ?_
    have hU := cliffordStringOp_mem_unitaryGroup c
    have hUU : (cliffordStringOp c)ᴴ * cliffordStringOp c = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    exact (isDensityMatrix_basisProj (fun _ ↦ 0)).conj_of_conjTranspose_mul_self hUU
  have hprob_nonneg : ∀ u ∈ E.circuits, ∀ b,
      0 ≤ (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re := fun c _ b ↦ by
    rw [ClassicalShadowEnsemble.outcomeProb_def, trace_basisProj_mul]
    have hdot := (hdm c).posSemidef.dotProduct_mulVec_nonneg (Pi.single b (1 : ℂ))
    have heq : (star (Pi.single b (1 : ℂ)) ⬝ᵥ E.physChannel c (basisProj (fun _ ↦ 0)) *ᵥ
        Pi.single b 1) = E.physChannel c (basisProj (fun _ ↦ 0)) b b := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq, Complex.nonneg_iff] at hdot; exact hdot.1
  have hprob_sum : ∀ u ∈ E.circuits,
      ∑ b : Fin 2 → Fin 2, (E.outcomeProb u b (basisProj (fun _ ↦ 0))).re = 1 := fun c _ ↦ by
    have h1 : (∑ b : Fin 2 → Fin 2, E.outcomeProb c b (basisProj (fun _ ↦ 0))).re = 1 := by
      have hsumc : ∑ b : Fin 2 → Fin 2, E.outcomeProb c b (basisProj (fun _ ↦ 0)) =
          (E.physChannel c (basisProj (fun _ ↦ 0))).trace := by
        simp_rw [ClassicalShadowEnsemble.outcomeProb_def]
        rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_basisProj, Matrix.one_mul]
      rw [hsumc, (hdm c).trace, Complex.one_re]
    simpa [Complex.re_sum] using h1
  let E0 := shallowTwirledNoisyEnsemble 2 0 Fin.elim0 (fun _ ↦ depolarizingNoiseTerms 2 (1 / 4))
  have hE_eq_E0 (P : PauliString 2) : E.pauliWeight P = E0.pauliWeight P := by
    let e0 : (Fin 2 → Clifford1) ≃ (Fin 1 → Fin 2 → Clifford1) :=
      (Equiv.funUnique (Fin 1) (Fin 2 → Clifford1)).symm
    rw [E.pauliWeight_eq_zero_ket hscr.isBasisFlipInvariant P,
      E0.pauliWeight_eq_zero_ket (isBasisFlipInvariant_shallowTwirledNoisyEnsemble _ _ _ _) P,
      randomPauliNoisyEnsemble_circuits, shallowTwirledNoisyEnsemble_circuits,
      ← Equiv.sum_comp e0]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc0 : e0 c 0 = c := rfl
    simp [E, E0, shallowTwirledNoisyEnsemble_weight, shallowTwirledNoisyEnsemble_postChannel,
      shallowTwirledNoisyEnsemble_physChannel, hc0]
  have hω_exact (P : PauliString 2) : E.pauliWeight P =
      ((Real.exp (-(1 / 4 : ℝ) * (pauliWeightCount P : ℝ)) *
        (1 / 3 : ℝ) ^ (pauliWeightCount P : ℝ) : ℝ) : ℂ) := by
    rw [hE_eq_E0 P, shallowTwirledNoisyEnsemble_pauliWeight_zero]
    have hterm (Q : PauliString 2) :
        (twirlTransitionProb Q P : ℂ) *
          ((pauliLindbladDamping (depolarizingNoiseTerms 2 (1 / 4)) Q : ℂ) *
            ∏ j : Fin 2, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) =
        (Real.exp (-(1 / 4 : ℝ) * (pauliWeightCount P : ℝ)) : ℂ) *
          ((twirlTransitionProb Q P : ℂ) *
            ∏ j : Fin 2, if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) := by
      by_cases hQ : twirlTransitionProb Q P = 0
      · simp [hQ]
      · have hwt := pauliWeightCount_eq_of_twirlTransitionProb_ne_zero hQ
        rw [pauliLindbladDamping_depolarizingNoiseTerms, hwt]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum : ∑ Q : PauliString 2, (twirlTransitionProb Q P : ℂ) *
        ∏ j : Fin 2, (if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) =
        (((1 / 3 : ℝ) ^ (pauliWeightCount P : ℝ) : ℝ) : ℂ) := by
      have hterm' (Q : PauliString 2) :
          (twirlTransitionProb Q P : ℂ) *
            ∏ j : Fin 2, (if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) =
          ∏ j : Fin 2, (singleQubitTwirlTransfer (Q j) (P j) : ℂ) *
            (if Q j = .I ∨ Q j = .Z then (1 : ℂ) else 0) := by
        rw [twirlTransitionProb_def, Complex.ofReal_prod, Finset.prod_mul_distrib]
      simp_rw [hterm']
      rw [← Fintype.prod_sum (fun (j : Fin 2) (q : PauliOp) ↦
        (singleQubitTwirlTransfer q (P j) : ℂ) * (if q = .I ∨ q = .Z then (1 : ℂ) else 0))]
      have hsite (j : Fin 2) : (∑ q : PauliOp, (singleQubitTwirlTransfer q (P j) : ℂ) *
          (if q = .I ∨ q = .Z then (1 : ℂ) else 0)) =
          if j ∈ pauliSupport P then (1 / 3 : ℂ) else 1 := by
        rw [show (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} by
          ext p; cases p <;> simp]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          or_self, not_false_eq_true, Finset.sum_singleton]
        cases hPj : P j <;> simp [hPj]
      simp_rw [hsite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, ← pauliWeightCount_def, Real.rpow_natCast]
      push_cast; rfl
    rw [hsum, ← Complex.ofReal_mul]
  have hω_real : ∀ P : PauliString 2, pauliWeightCount P ≤ 1 → (E.pauliWeight P).im = 0 :=
    fun P _ ↦ by rw [hω_exact P, Complex.ofReal_im]
  have hω_ne : ∀ P : PauliString 2, pauliWeightCount P ≤ 1 → E.pauliWeight P ≠ 0 :=
    fun P _ ↦ by
      rw [hω_exact P]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hmax : ∀ P : PauliString 2, pauliWeightCount P ≤ 1 →
      ‖E.pauliWeight P‖⁻¹ ^ 2 ≤ maxInvSq := fun P hP ↦ by
    rw [hω_exact P, Complex.norm_real, Real.norm_eq_abs]
    have hval_pos : 0 < Real.exp (-(1 / 4 : ℝ) * (pauliWeightCount P : ℝ)) *
        (1 / 3 : ℝ) ^ (pauliWeightCount P : ℝ) := by positivity
    rw [abs_of_pos hval_pos, inv_pow]
    have hexp_ge : Real.exp (-(1 / 4 : ℝ)) ≤
        Real.exp (-(1 / 4 : ℝ) * (pauliWeightCount P : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle1 : (pauliWeightCount P : ℝ) ≤ 1 := by exact_mod_cast hP
      linarith
    have hpow_ge : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ (pauliWeightCount P : ℝ) := by
      rw [Real.rpow_natCast]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hP with h0 | h1
      · rw [h0, pow_zero]; norm_num
      · rw [h1, pow_one]
    have hprod_ge : Real.exp (-(1 / 4 : ℝ)) * (1 / 3 : ℝ) ≤
        Real.exp (-(1 / 4 : ℝ) * (pauliWeightCount P : ℝ)) *
          (1 / 3 : ℝ) ^ (pauliWeightCount P : ℝ) :=
      mul_le_mul hexp_ge hpow_ge (by positivity) (Real.exp_pos _).le
    have hsq_ge : (Real.exp (-(1 / 4 : ℝ)) * (1 / 3 : ℝ)) ^ 2 ≤
        (Real.exp (-(1 / 4 : ℝ) * (pauliWeightCount P : ℝ)) *
          (1 / 3 : ℝ) ^ (pauliWeightCount P : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (-(1 / 4 : ℝ)), hval_pos]) hprod_ge
    have hinv_le := inv_anti₀ (by positivity) hsq_ge
    have heq : ((Real.exp (-(1 / 4 : ℝ)) * (1 / 3 : ℝ)) ^ 2)⁻¹ = maxInvSq := by
      dsimp [maxInvSq]
      rw [mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
      norm_num; ring
    exact hinv_le.trans_eq heq
  have hR_bound : Nat.ceil (64 * (1 / 2 : ℝ)⁻¹ ^ 2 * maxInvSq *
      ((1 : ℕ) * Real.log (2 : ℕ) + Real.log (2 / (1 / 4 : ℝ)))) ≤ R := by
    rw [Nat.ceil_le]
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        exact Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog8 : Real.log (2 / (1 / 4 : ℝ)) = 3 * Real.log 2 := by
      rw [show (2 / (1 / 4 : ℝ)) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hmax_lt : maxInvSq < 18 := by dsimp [maxInvSq]; linarith
    have hlog_lt : (1 : ℝ) * Real.log 2 + Real.log (2 / (1 / 4 : ℝ)) < 2.8 := by
      rw [hlog8]; linarith
    have hprod : 64 * (1 / 2 : ℝ)⁻¹ ^ 2 * maxInvSq *
        ((1 : ℕ) * Real.log (2 : ℕ) + Real.log (2 / (1 / 4 : ℝ))) ≤ (R : ℝ) := by
      dsimp [R]
      push_cast
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact hprod
  have hmain := calibration_sample_complexity_64 E (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    hscr hpost hprob_nonneg hprob_sum hω_real hω_ne hmax hR_bound
  have hO_ne : O ≠ 0 := by
    intro h0
    have htr := congrArg (fun M ↦ (M * O).trace) h0
    have h2 : (O * O).trace = (2 : ℂ) ^ 2 := by
      dsimp [O]; rw [pauliStringOp_mul_self, Matrix.trace_one]; simp; norm_num
    rw [h2, Matrix.zero_mul, Matrix.trace_zero] at htr
    norm_num at htr
  have hO_supp : ∀ P : PauliString 2, ¬pauliSupport P ⊆ S → (pauliStringOp P * O).trace = 0 := by
    intro P hnot
    have hne : P ≠ fun j ↦ if j = 0 then .Z else .I := by
      intro heq; apply hnot; subst heq; intro j hj; simpa [S] using hj
    rw [trace_pauliStringOp_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  refine ⟨isDensityMatrix_basisProj _, by simp [S], hO_ne, hO_supp, ?_⟩
  exact le_trans (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4) hmain

end Papers.arxiv_2402_17911
