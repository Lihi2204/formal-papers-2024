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


public import Papers.arxiv_2402_17911.Clifford1Basis

/-!
# Locally-Scrambled Classical Shadows with General Quantum Channels

Formalizes locally-scrambled classical shadows with distinct postprocessing and noisy physical
channels under standard Lean axioms, corresponding to Sections 2 and 3, Appendix A, and Appendix D
of Hu et al., *Demonstration of Robust and Efficient Quantum Property Learning with Shallow
Shadows* (`arXiv:2402.17911v2`).

## Main declarations

- `basisProj`, `isDensityMatrix_basisProj`, `bitFlipPauli`, `bitFlipPauli_conj_zero_ket`,
  `isDensityMatrix_maxMixed`: computational basis projectors and bit-flip preparation.
- `CliffordCoset`, `Clifford1`, `clifford1Mat`, `clifford1Act`, `clifford1Mat_mem_unitaryGroup`,
  `clifford1Mat_conj_pauliMat`, `clifford1_conj_right_perm`, `clifford1_conj_left_perm`,
  `cliffordStringOp`: 24-element projective single-qubit Clifford group and conjugation closure.
- `ClassicalShadowEnsemble`, `IsLocallyCliffordScrambled`, `pauliWeight_eq_of_support_eq`,
  `shadowChannel_eq_pauli_sum`, `pauliWeight_eq_zero_ket`, `pauliWeight_eq_twoReplica`,
  `shadowChannel_inv_eq`, `unmitigated_pauli_expectation`, `calibration_estimator_unbiased`,
  `observable_estimator_unbiased`, `twoCopyUStatistic_expectation`,
  `trace_kroneckerComm_mul_kronecker`: diagonality, inversion, bias ratio, 2-copy U-statistic, SWAP.
- `calibrationLikelihood`, `logNormalPrior`, `calibrationMAPObjective`,
  `calibration_posterior_pos_and_map_iff`, `norm_trace_unitary_snapshot_pauli_le_one`,
  `pauliEstimatorSecondMoment_le`, `pauliEstimatorSecondMoment_noiseless_eq`: Bayesian calibration
  MAP equivalence and Pauli shadow second-moment bounds.
- `randomPauliNoisyEnsemble`, `isLocallyCliffordScrambled_randomPauliNoisyEnsemble`,
  `pauliWeight_randomPauliNoisyEnsemble_nil`, `pauliWeight_randomPauliNoisyEnsemble_depolarizing`,
  `noisy_shadowNormSq_gt_inv_pauliWeight_counterexample`.

## Source correspondence

- Section 2 (`main.tex:185-207`): `shadowChannel_eq_pauli_sum`,
  `shadowChannel_inv_eq`, `trace_mul_pauli_eq_inv_pauliWeight_mul`,
  `unmitigated_pauli_expectation`, `twoCopyUStatistic_expectation`,
  `trace_kroneckerComm_mul_kronecker`.
- Section 3.1 (`main.tex:221-225`): `norm_trace_unitary_snapshot_pauli_le_one`,
  `pauliEstimatorSecondMoment_le`, `pauliEstimatorSecondMoment_noiseless_eq`.
- Section 3.2 & Appendix B.3 (`\label{sec:noise}`, `main.tex:246-277`,
  `main.tex:609-623`):
  `calibration_estimator_unbiased`, `observable_estimator_unbiased`, `calibrationLikelihood`,
  `logNormalPrior`, `calibrationMAPObjective`, `calibration_posterior_pos_and_map_iff`.
- Appendix A (`\label{app:local-scramble}`, `main.tex:390-436`):
  `Clifford1`, `IsLocallyCliffordScrambled`, `pauliWeight_eq_zero_ket`,
  `pauliWeight_eq_twoReplica`, `pauliWeight_eq_of_support_eq`, `randomPauliNoisyEnsemble`,
  `isLocallyCliffordScrambled_randomPauliNoisyEnsemble`.
- Appendix D (`\label{app:optimal-depth}`, `main.tex:763-768`):
  `pauliEstimatorSecondMoment_le`, `pauliEstimatorSecondMoment_noiseless_eq`.

## Formalization notes

- Section 3.1 (`main.tex:225`) writes $\|P\|_{\mathrm{sh}}^2 \le \omega_\lambda(P)^{-1}$ from
  $|\mathrm{Tr}(\hat{\sigma} P)| \le 1$; `noisy_shadowNormSq_gt_inv_pauliWeight_counterexample`
  shows at $\lambda = 1$ on `randomPauliNoisyEnsemble 1` and $\rho = \frac{1}{2} I_2$ that the
  second moment is $3 e^2 > 3 e = \omega_\lambda(Z)^{-1}$ (repaired bound $|\omega_\lambda(P)|^{-2}$
  in `pauliEstimatorSecondMoment_le`, consistent with `main.tex:767`).
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
private lemma trace_mul_conj {m : Type*} [Fintype m] (A U B V : Matrix m m ℂ) :
    (A * (U * B * V)).trace = ((V * A * U) * B).trace := by
  rw [← Matrix.mul_assoc A (U * B) V, Matrix.trace_mul_comm (A * (U * B)) V]
  simp only [Matrix.mul_assoc]
private lemma unitary_conj_inv {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    U * (Uᴴ * X * U) * Uᴴ = X ∧ Uᴴ * (U * X * Uᴴ) * U = X := by
  have h1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have e1 : U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
  have e2 : Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
  exact ⟨by rw [e1, h1, Matrix.one_mul, Matrix.mul_one],
    by rw [e2, h2, Matrix.one_mul, Matrix.mul_one]⟩


/-! ### 3. Dual-Channel Classical Shadow Ensemble & Genuine Local Clifford Scrambling -/

/-- Dual-channel classical shadow ensemble on $N$ qubits with postprocessing channel `postChannel`
and noisy physical channel `physChannel`. -/
structure ClassicalShadowEnsemble (N : ℕ) (ι : Type*) where
  /-- Finite index set of randomized measurement circuits. -/
  circuits : Finset ι
  /-- Sampling probability weight of each circuit. -/
  weight : ι → ℝ
  /-- Nonnegativity of circuit weights on `circuits`. -/
  weight_nonneg : ∀ u ∈ circuits, 0 ≤ weight u
  /-- Normalization of circuit weights over `circuits`. -/
  weight_sum : ∑ u ∈ circuits, weight u = 1
  /-- Postprocessing linear map $\mathcal{C}_{u,V}$. -/
  postChannel : ι →
    (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
  /-- Hilbert-Schmidt adjoint $\mathcal{C}_{u,V}^\dagger$ of `postChannel u`. -/
  postChannelAdj : ι →
    (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
  /-- Adjointness specification for `postChannel` and `postChannelAdj`. -/
  post_adj_spec : ∀ u ∈ circuits, ∀ A B,
    (A * postChannel u B).trace = (postChannelAdj u A * B).trace
  /-- Physical noisy evolution linear map $\mathcal{C}_{u,P}$. -/
  physChannel : ι →
    (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
  /-- Hilbert-Schmidt adjoint $\mathcal{C}_{u,P}^\dagger$ of `physChannel u`. -/
  physChannelAdj : ι →
    (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
  /-- Adjointness specification for `physChannel` and `physChannelAdj`. -/
  phys_adj_spec : ∀ u ∈ circuits, ∀ A B,
    (A * physChannel u B).trace = (physChannelAdj u A * B).trace

namespace ClassicalShadowEnsemble

variable {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι)

/-- Classical snapshot $\hat{\sigma}_{u,b} = \mathcal{C}_{u,V}^\dagger[|b\rangle\langle b|]$. -/
def snapshot (u : ι) (b : Fin N → Fin 2) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  E.postChannelAdj u (basisProj b)

lemma snapshot_def (u : ι) (b : Fin N → Fin 2) :
    E.snapshot u b = E.postChannelAdj u (basisProj b) := by rfl

/-- Outcome weight $p(\hat{\sigma}_{u,b} \mid \rho) =
\mathrm{Tr}(|b\rangle\langle b|\,\mathcal{C}_{u,P}[\rho])$. -/
def outcomeProb (u : ι) (b : Fin N → Fin 2) (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : ℂ :=
  (basisProj b * E.physChannel u ρ).trace

lemma outcomeProb_def (u : ι) (b : Fin N → Fin 2)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    E.outcomeProb u b ρ = (basisProj b * E.physChannel u ρ).trace := by rfl

/-- Shadow measurement channel $\mathcal{M}[\rho] = \mathbb{E}_u \sum_b \hat{\sigma}_{u,b}
p(\hat{\sigma}_{u,b} \mid \rho)$. -/
def shadowChannel (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ u ∈ E.circuits, (E.weight u : ℂ) • ∑ b : Fin N → Fin 2, E.outcomeProb u b ρ • E.snapshot u b

lemma shadowChannel_def (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    E.shadowChannel ρ =
      ∑ u ∈ E.circuits, (E.weight u : ℂ) •
        ∑ b : Fin N → Fin 2, E.outcomeProb u b ρ • E.snapshot u b := by rfl

/-- Noisy Pauli weight $\omega(P)$ of the dual-channel classical shadow ensemble. -/
noncomputable def pauliWeight (P : PauliString N) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * ∑ b : Fin N → Fin 2, ∑ u ∈ E.circuits, (E.weight u : ℂ) *
    ((E.postChannelAdj u (basisProj b) * pauliStringOp P).trace *
      (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace)

lemma pauliWeight_def (P : PauliString N) :
    E.pauliWeight P =
      ((2 : ℂ) ^ N)⁻¹ * ∑ b : Fin N → Fin 2, ∑ u ∈ E.circuits, (E.weight u : ℂ) *
        ((E.postChannelAdj u (basisProj b) * pauliStringOp P).trace *
          (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace) := by rfl

/-- Pauli-frame invariance of a dual-channel ensemble under conjugation by $R \in \mathbb{P}_N$. -/
def IsPauliScrambled : Prop :=
  ∀ (b : Fin N → Fin 2) (R P Q : PauliString N),
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj b) *
          (pauliStringOp R * pauliStringOp P * pauliStringOp R)).trace *
        (E.physChannelAdj u (basisProj b) *
          (pauliStringOp R * pauliStringOp Q * pauliStringOp R)).trace) =
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj b) * pauliStringOp P).trace *
        (E.physChannelAdj u (basisProj b) * pauliStringOp Q).trace)

/-- Unfolding equivalence for `IsPauliScrambled`. -/
lemma isPauliScrambled_iff :
    E.IsPauliScrambled ↔
      ∀ (b : Fin N → Fin 2) (R P Q : PauliString N),
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj b) *
              (pauliStringOp R * pauliStringOp P * pauliStringOp R)).trace *
            (E.physChannelAdj u (basisProj b) *
              (pauliStringOp R * pauliStringOp Q * pauliStringOp R)).trace) =
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj b) * pauliStringOp P).trace *
            (E.physChannelAdj u (basisProj b) * pauliStringOp Q).trace) :=
  Iff.rfl

/-- Computational-basis bit-flip invariance of the Pauli-weight integrand. -/
def IsBasisFlipInvariant : Prop :=
  ∀ (b : Fin N → Fin 2) (P : PauliString N),
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj b) * pauliStringOp P).trace *
        (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace) =
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj (fun _ ↦ 0)) * pauliStringOp P).trace *
        (E.physChannelAdj u (basisProj (fun _ ↦ 0)) * pauliStringOp P).trace)

/-- Unfolding equivalence for `IsBasisFlipInvariant`. -/
lemma isBasisFlipInvariant_iff :
    E.IsBasisFlipInvariant ↔
      ∀ (b : Fin N → Fin 2) (P : PauliString N),
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj b) * pauliStringOp P).trace *
            (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace) =
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj (fun _ ↦ 0)) * pauliStringOp P).trace *
            (E.physChannelAdj u (basisProj (fun _ ↦ 0)) * pauliStringOp P).trace) :=
  Iff.rfl

/-- Genuine local-Clifford scrambling: input local `Clifford1` conjugation invariance and output
Pauli-$X$ bit-flip invariance before measurement. -/
def IsLocallyCliffordScrambled : Prop :=
  (∀ (b : Fin N → Fin 2) (c : Fin N → Clifford1)
      (A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj b) *
          (cliffordStringOp c * A * (cliffordStringOp c)ᴴ)).trace *
        (E.physChannelAdj u (basisProj b) *
          (cliffordStringOp c * B * (cliffordStringOp c)ᴴ)).trace) =
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj b) * A).trace *
        (E.physChannelAdj u (basisProj b) * B).trace)) ∧
  (∀ (b : Fin N → Fin 2) (A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (pauliStringOp (bitFlipPauli b) * basisProj (fun _ ↦ 0) *
            pauliStringOp (bitFlipPauli b)) * A).trace *
        (E.physChannelAdj u (pauliStringOp (bitFlipPauli b) * basisProj (fun _ ↦ 0) *
            pauliStringOp (bitFlipPauli b)) * B).trace) =
    ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj (fun _ ↦ 0)) * A).trace *
        (E.physChannelAdj u (basisProj (fun _ ↦ 0)) * B).trace))

/-- Unfolding equivalence for `IsLocallyCliffordScrambled`. -/
lemma isLocallyCliffordScrambled_iff :
    E.IsLocallyCliffordScrambled ↔
      (∀ (b : Fin N → Fin 2) (c : Fin N → Clifford1)
          (A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj b) *
              (cliffordStringOp c * A * (cliffordStringOp c)ᴴ)).trace *
            (E.physChannelAdj u (basisProj b) *
              (cliffordStringOp c * B * (cliffordStringOp c)ᴴ)).trace) =
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj b) * A).trace *
            (E.physChannelAdj u (basisProj b) * B).trace)) ∧
      (∀ (b : Fin N → Fin 2) (A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ),
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (pauliStringOp (bitFlipPauli b) * basisProj (fun _ ↦ 0) *
                pauliStringOp (bitFlipPauli b)) * A).trace *
            (E.physChannelAdj u (pauliStringOp (bitFlipPauli b) * basisProj (fun _ ↦ 0) *
                pauliStringOp (bitFlipPauli b)) * B).trace) =
        ∑ u ∈ E.circuits, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj (fun _ ↦ 0)) * A).trace *
            (E.physChannelAdj u (basisProj (fun _ ↦ 0)) * B).trace)) :=
  Iff.rfl

/-- Every locally Clifford-scrambled ensemble is Pauli-scrambled. -/
theorem IsLocallyCliffordScrambled.isPauliScrambled {E : ClassicalShadowEnsemble N ι}
    (h : E.IsLocallyCliffordScrambled) : E.IsPauliScrambled := fun b R P Q ↦ by
  have hV : cliffordStringOp (fun j ↦ (CliffordCoset.id, R j)) = pauliStringOp R := by
    rw [cliffordStringOp_def, pauliStringOp_def]; congr 1; funext j
    simp [clifford1Mat_def, cosetMat_id]
  have h1 := h.1 b (fun j ↦ (CliffordCoset.id, R j)) (pauliStringOp P) (pauliStringOp Q)
  rwa [hV, pauliStringOp_conjTranspose] at h1

/-- Every locally Clifford-scrambled ensemble is computational-basis bit-flip invariant. -/
theorem IsLocallyCliffordScrambled.isBasisFlipInvariant {E : ClassicalShadowEnsemble N ι}
    (h : E.IsLocallyCliffordScrambled) : E.IsBasisFlipInvariant := fun b P ↦ by
  have h2 := h.2 b (pauliStringOp P) (pauliStringOp P); rwa [bitFlipPauli_conj_zero_ket] at h2

/-- Support-only dependence of Pauli weights under local Clifford scrambling. -/
theorem pauliWeight_eq_of_support_eq (h : E.IsLocallyCliffordScrambled) {P Q : PauliString N}
    (hsupp : pauliSupport P = pauliSupport Q) : E.pauliWeight P = E.pauliWeight Q := by
  have hex (j : Fin N) : ∃ cj : Clifford1, clifford1Act cj (P j) = Q j := by
    have hj : P j ≠ .I ↔ Q j ≠ .I := by simpa [mem_pauliSupport] using Finset.ext_iff.mp hsupp j
    by_cases hp : P j = .I
    · exact ⟨(.id, .I), by rw [hp, clifford1Act_I]; by_contra hq; exact hj.mpr (Ne.symm hq) hp⟩
    · exact exists_clifford1Act_eq hp (hj.mp hp)
  choose c hc using hex; obtain ⟨hss, hVP⟩ := cliffordStringOp_conj_pauliStringOp c P
  rw [funext hc] at hVP; set s := ∏ j : Fin N, (clifford1Sign (c j) (P j) : ℂ)
  unfold pauliWeight; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hinv := (h.1 b c (pauliStringOp P) (pauliStringOp P)).symm; rw [hVP] at hinv
  refine hinv.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  linear_combination (E.weight u : ℂ) * ((E.postChannelAdj u (basisProj b) * pauliStringOp Q).trace
    * (E.physChannelAdj u (basisProj b) * pauliStringOp Q).trace) * hss

/-! ### 4. Diagonality, Inversion, Unmitigated Bias, 2-Copy U-Statistic, MAP & Shadow Norm -/

private lemma exists_pauli_diff_sign {P Q : PauliString N} (hPQ : P ≠ Q) :
    ∃ (R : PauliString N) (εP εQ : ℤ), εP * εQ = -1 ∧
      pauliStringOp R * pauliStringOp P * pauliStringOp R = (εP : ℂ) • pauliStringOp P ∧
      pauliStringOp R * pauliStringOp Q * pauliStringOp R = (εQ : ℂ) • pauliStringOp Q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hPQ
  let f : PauliOp → PauliOp → PauliOp := fun p q ↦ match p, q with
    | .I, .X => .Z | .I, .Y => .Z | .I, .Z => .X | .X, .I => .Z | .Y, .I => .Z | .Z, .I => .X
    | .X, .Y => .X | .X, .Z => .X | .Y, .X => .Y | .Y, .Z => .Y | .Z, .X => .Z | .Z, .Y => .Z
    | _, _ => .I
  let rj : PauliOp := f (P j) (Q j)
  let R : PauliString N := fun k ↦ if k = j then rj else .I
  have hsite_aux (p q : PauliOp) (hpq : p ≠ q) :
      pauliConjSign (f p q) p * pauliConjSign (f p q) q = -1 := by
    rw [pauliConjSign_def, pauliConjSign_def]
    cases p <;> cases q
    all_goals try exact absurd rfl hpq
    all_goals simp [f]
  have hsite : pauliConjSign rj (P j) * pauliConjSign rj (Q j) = -1 := hsite_aux (P j) (Q j) hj
  have hact (S : PauliString N) : pauliStringOp R * pauliStringOp S * pauliStringOp R =
      (pauliConjSign rj (S j) : ℂ) • pauliStringOp S := by
    rw [pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    ext x y; simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ pauliMat (S k) (x k) (y k)) (Finset.mem_univ j)]
    have hconj := congr_fun₂ (pauliMat_conjTranspose rj ▸ pauliMat_conj_pauliMat rj (S j))
      (x j) (y j)
    simp only [R, ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at hconj ⊢
    rw [hconj, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  exact ⟨R, pauliConjSign rj (P j), pauliConjSign rj (Q j), hsite, hact P, hact Q⟩

/-- Eigenvalue action of the shadow channel inside Pauli expectations:
$\mathrm{Tr}(\mathcal{M}[\rho] Q) = \omega(Q)\,\mathrm{Tr}(\rho Q)$. -/
theorem trace_shadowChannel_mul_pauli (hscr : E.IsPauliScrambled)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (Q : PauliString N) :
    (E.shadowChannel ρ * pauliStringOp Q).trace =
      E.pauliWeight Q * (ρ * pauliStringOp Q).trace := by
  have hoff (b : Fin N → Fin 2) (P : PauliString N) (hPQ : P ≠ Q) :
      ∑ u ∈ E.circuits, (E.weight u : ℂ) *
        ((E.postChannelAdj u (basisProj b) * pauliStringOp Q).trace *
          (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace) = 0 := by
    obtain ⟨R, εQ, εP, hε, hRQ, hRP⟩ := exists_pauli_diff_sign hPQ.symm
    have hinv := hscr b R Q P; rw [hRQ, hRP] at hinv
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hinv
    set S := ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((E.postChannelAdj u (basisProj b) * pauliStringOp Q).trace *
        (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace)
    have hinv' : ((εQ * εP : ℤ) : ℂ) * S = S := by
      dsimp [S]; rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun u _ ↦ by push_cast; ring).trans hinv
    rw [hε, Int.cast_neg, Int.cast_one] at hinv'
    exact (mul_eq_zero.mp (by linear_combination -hinv' : (2 : ℂ) * S = 0)).resolve_left
      (by norm_num)
  unfold shadowChannel outcomeProb snapshot
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have hu (u : ι) (hu : u ∈ E.circuits) : (E.weight u : ℂ) * ∑ b : Fin N → Fin 2,
      (basisProj b * E.physChannel u ρ).trace *
        (E.postChannelAdj u (basisProj b) * pauliStringOp Q).trace =
      ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N, (ρ * pauliStringOp P).trace *
        ∑ b : Fin N → Fin 2, (E.weight u : ℂ) *
          ((E.postChannelAdj u (basisProj b) * pauliStringOp Q).trace *
            (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace) := by
    simp_rw [E.phys_adj_spec u hu]
    conv_lhs => arg 2; arg 2; ext b; arg 1; arg 1; rw [pauli_basis_expansion ρ]
    simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [Finset.sum_congr rfl hu, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_single Q]
  · rw [← Finset.mul_sum, Finset.sum_comm]; unfold pauliWeight; ring
  · intro P _ hPQ
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero fun b _ ↦ hoff b P hPQ, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ Q))

/-- Pauli-basis diagonality of locally-scrambled shadow channels. -/
theorem shadowChannel_eq_pauli_sum (hscr : E.IsPauliScrambled)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    E.shadowChannel ρ = ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
      (E.pauliWeight P * (ρ * pauliStringOp P).trace) • pauliStringOp P := by
  conv_lhs => rw [pauli_basis_expansion (E.shadowChannel ρ)]
  simp_rw [E.trace_shadowChannel_mul_pauli hscr ρ]

/-- Bitstring independence of Pauli weights under bit-flip invariance. -/
theorem pauliWeight_eq_zero_ket (hflip : E.IsBasisFlipInvariant) (P : PauliString N) :
    E.pauliWeight P = ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((basisProj (fun _ ↦ 0) * E.postChannel u (pauliStringOp P)).trace *
        (basisProj (fun _ ↦ 0) * E.physChannel u (pauliStringOp P)).trace) := by
  unfold pauliWeight; simp_rw [hflip _ P]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (pow_ne_zero N (by norm_num))]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [E.post_adj_spec u hu, E.phys_adj_spec u hu]

/-- Two-replica Kronecker trace representation of noisy Pauli weights. -/
theorem pauliWeight_eq_twoReplica (hflip : E.IsBasisFlipInvariant) (P : PauliString N) :
    E.pauliWeight P = ∑ u ∈ E.circuits, (E.weight u : ℂ) *
      ((basisProj (fun _ ↦ 0) ⊗ₖ basisProj (fun _ ↦ 0)) *
        (E.postChannel u (pauliStringOp P) ⊗ₖ E.physChannel u (pauliStringOp P))).trace := by
  rw [E.pauliWeight_eq_zero_ket hflip P]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- Unbiased Pauli expectation recovery from the shadow channel. -/
theorem trace_mul_pauli_eq_inv_pauliWeight_mul (hscr : E.IsPauliScrambled) {P : PauliString N}
    (hω : E.pauliWeight P ≠ 0) (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (ρ * pauliStringOp P).trace =
      (E.pauliWeight P)⁻¹ * (E.shadowChannel ρ * pauliStringOp P).trace := by
  rw [E.trace_shadowChannel_mul_pauli hscr ρ P, inv_mul_cancel_left₀ hω]

/-- Exact shadow-channel inversion formula recovering $\rho$ from $\mathcal{M}[\rho]$. -/
theorem shadowChannel_inv_eq (hscr : E.IsPauliScrambled)
    (hω : ∀ P : PauliString N, E.pauliWeight P ≠ 0)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
      ((E.pauliWeight P)⁻¹ * (E.shadowChannel ρ * pauliStringOp P).trace) •
        pauliStringOp P = ρ := by
  simp_rw [← E.trace_mul_pauli_eq_inv_pauliWeight_mul hscr (hω _) ρ]
  exact (pauli_basis_expansion ρ).symm

/-- Unmitigated Pauli expectation bias ratio $(\omega(P) / \omega_0(P))\,\mathrm{Tr}(\rho P)$. -/
theorem unmitigated_pauli_expectation (hscr : E.IsPauliScrambled)
    {ω₀ : PauliString N → ℂ} {P : PauliString N} (hω₀ : ω₀ P ≠ 0)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (ω₀ P)⁻¹ * (E.shadowChannel ρ * pauliStringOp P).trace =
        (E.pauliWeight P / ω₀ P) * (ρ * pauliStringOp P).trace ∧
      ((ω₀ P)⁻¹ * (E.shadowChannel ρ * pauliStringOp P).trace = (ρ * pauliStringOp P).trace ↔
        E.pauliWeight P = ω₀ P ∨ (ρ * pauliStringOp P).trace = 0) := by
  rw [E.trace_shadowChannel_mul_pauli hscr ρ P]
  have hmul : (ω₀ P)⁻¹ * (E.pauliWeight P * (ρ * pauliStringOp P).trace) =
      (E.pauliWeight P / ω₀ P) * (ρ * pauliStringOp P).trace := by rw [div_eq_mul_inv]; ring
  refine ⟨hmul, ?_⟩; rw [hmul]; refine ⟨fun heq ↦ ?_, ?_⟩
  · exact (mul_eq_zero.mp (by linear_combination heq :
      (E.pauliWeight P / ω₀ P - 1) * (ρ * pauliStringOp P).trace = 0)).imp
      (fun h ↦ (div_eq_one_iff_eq hω₀).mp (sub_eq_zero.mp h)) id
  · rintro (hw | htr); · rw [hw, div_self hω₀, one_mul]
    · rw [htr, mul_zero]

/-- Unbiasedness of the calibration Pauli-weight estimator on $|0\rangle\langle 0|^{\otimes N}$
for any $Z/I$ Pauli string $P \in \{I, Z\}^N$. -/
theorem calibration_estimator_unbiased (hscr : E.IsPauliScrambled)
    {P : PauliString N} (hIZ : ∀ j : Fin N, P j = .I ∨ P j = .Z) :
    (basisProj (fun _ ↦ 0) * pauliStringOp P).trace = 1 ∧
      (E.shadowChannel (basisProj (fun _ ↦ 0)) * pauliStringOp P).trace /
        (basisProj (fun _ ↦ 0) * pauliStringOp P).trace = E.pauliWeight P := by
  have htr : (basisProj (fun _ ↦ 0) * pauliStringOp P).trace = 1 := by
    rw [trace_basisProj_mul, pauliStringOp_apply]
    exact Finset.prod_eq_one fun j _ ↦ by rcases hIZ j with h | h <;> simp [h]
  exact ⟨htr, by rw [E.trace_shadowChannel_mul_pauli hscr _ P, htr, mul_one, div_one]⟩

/-- Unbiasedness of the error-mitigated linear observable estimator. -/
theorem observable_estimator_unbiased (hscr : E.IsPauliScrambled)
    (hω : ∀ P : PauliString N, E.pauliWeight P ≠ 0)
    (ρ O : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N, (E.pauliWeight P)⁻¹ *
      (E.shadowChannel ρ * pauliStringOp P).trace * (O * pauliStringOp P).trace =
      (ρ * O).trace := by
  conv_rhs => rw [← E.shadowChannel_inv_eq hscr hω ρ, Matrix.smul_mul, Matrix.trace_smul,
    Finset.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact congrArg _ (Finset.sum_congr rfl fun P _ ↦ by
    rw [Matrix.trace_mul_comm O (pauliStringOp P)])

/-- Single-shot inverted classical shadow $\mathcal{M}^{-1}[\hat{\sigma}_{u,b}]$. -/
noncomputable def invertedSnapshot (u : ι) (b : Fin N → Fin 2) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
    ((E.pauliWeight P)⁻¹ * (E.snapshot u b * pauliStringOp P).trace) • pauliStringOp P

/-- Two-copy U-statistic estimator $\tilde{\rho}^{(2)} = \frac{1}{K(K-1)} \sum_{i \neq j}
\mathcal{M}^{-1}[\hat{\sigma}_i] \otimes \mathcal{M}^{-1}[\hat{\sigma}_j]$. -/
noncomputable def twoCopyUStatistic (K : ℕ) (shots : Fin K → ι × (Fin N → Fin 2)) :
    Matrix ((Fin N → Fin 2) × (Fin N → Fin 2)) ((Fin N → Fin 2) × (Fin N → Fin 2)) ℂ :=
  ((K : ℂ) * ((K : ℂ) - 1))⁻¹ • ∑ ij ∈ (Finset.univ : Finset (Fin K)).offDiag,
    E.invertedSnapshot (shots ij.1).1 (shots ij.1).2 ⊗ₖ
      E.invertedSnapshot (shots ij.2).1 (shots ij.2).2

/-- Single-shot unbiasedness of the inverted classical shadow. -/
theorem invertedSnapshot_expectation (hscr : E.IsPauliScrambled)
    (hω : ∀ P : PauliString N, E.pauliWeight P ≠ 0)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    ∑ u ∈ E.circuits, (E.weight u : ℂ) •
      ∑ b : Fin N → Fin 2, E.outcomeProb u b ρ • E.invertedSnapshot u b = ρ := by
  conv_rhs => rw [← E.shadowChannel_inv_eq hscr hω ρ]
  unfold invertedSnapshot shadowChannel
  simp only [Finset.smul_sum, smul_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp_rw [← Finset.sum_smul]; rw [Finset.sum_comm]
  exact congrArg (· • pauliStringOp P)
    (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

/-- Unbiasedness of the $K$-shot 2-copy U-statistic estimator ($K \ge 2$) under $K$ independent
shots from a Pauli-scrambled ensemble preserving unit trace on $\rho$. -/
theorem twoCopyUStatistic_expectation {K : ℕ} (hK : 2 ≤ K)
    (hscr : E.IsPauliScrambled) (hω : ∀ P : PauliString N, E.pauliWeight P ≠ 0)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (htr : ∀ u ∈ E.circuits, (E.physChannel u ρ).trace = 1) :
    ∑ shots ∈ Fintype.piFinset
        (fun _ : Fin K ↦ E.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))),
      (∏ k : Fin K, ((E.weight (shots k).1 : ℂ) * E.outcomeProb (shots k).1 (shots k).2 ρ)) •
        E.twoCopyUStatistic K shots = ρ ⊗ₖ ρ := by
  classical
  let S : Finset (ι × (Fin N → Fin 2)) := E.circuits ×ˢ Finset.univ
  let w (x : ι × (Fin N → Fin 2)) : ℂ := (E.weight x.1 : ℂ) * E.outcomeProb x.1 x.2 ρ
  have hw_sum : ∑ x ∈ S, w x = 1 := by
    dsimp [S, w]; rw [Finset.sum_product]
    have hb (u : ι) (hu : u ∈ E.circuits) : ∑ b : Fin N → Fin 2, E.outcomeProb u b ρ = 1 := by
      unfold outcomeProb
      rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_basisProj, Matrix.one_mul, htr u hu]
    dsimp only
    have h1 : ∑ u ∈ E.circuits, ∑ y : Fin N → Fin 2, (E.weight u : ℂ) * E.outcomeProb u y ρ =
        ∑ u ∈ E.circuits, (E.weight u : ℂ) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [← Finset.mul_sum, hb u hu, mul_one]
    rw [h1, ← Complex.ofReal_sum, E.weight_sum, Complex.ofReal_one]
  have hw_inv (r c : Fin N → Fin 2) : ∑ x ∈ S, w x * E.invertedSnapshot x.1 x.2 r c = ρ r c := by
    dsimp [S, w]
    rw [Finset.sum_product, ← congr_fun₂ (E.invertedSnapshot_expectation hscr hω ρ) r c]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have pair_exp : ∀ ij ∈ (Finset.univ : Finset (Fin K)).offDiag,
      ∑ shots ∈ Fintype.piFinset (fun _ : Fin K ↦ S), (∏ k : Fin K, w (shots k)) •
        (E.invertedSnapshot (shots ij.1).1 (shots ij.1).2 ⊗ₖ
          E.invertedSnapshot (shots ij.2).1 (shots ij.2).2) = ρ ⊗ₖ ρ := by
    rintro ⟨i, j⟩ hij; have hne : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
    ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    let g (k : Fin K) (x : ι × (Fin N → Fin 2)) : ℂ :=
      if k = i then w x * E.invertedSnapshot x.1 x.2 r₁ c₁
      else if k = j then w x * E.invertedSnapshot x.1 x.2 r₂ c₂ else w x
    have hsplit (f : Fin K → ℂ) :
        ∏ k : Fin K, f k = f i * (f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), ← Finset.mul_prod_erase _ f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
    have hterm (shots : Fin K → ι × (Fin N → Fin 2)) :
        (∏ k, w (shots k)) * (E.invertedSnapshot (shots i).1 (shots i).2 r₁ c₁ *
          E.invertedSnapshot (shots j).1 (shots j).2 r₂ c₂) = ∏ k, g k (shots k) := by
      rw [hsplit (fun k ↦ w (shots k)), hsplit (fun k ↦ g k (shots k))]
      have hgk : ∏ k ∈ (Finset.univ.erase i).erase j, g k (shots k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, w (shots k) := Finset.prod_congr rfl fun k hk ↦ by
        simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
      simp only [g, ↓reduceIte, eq_false hne.symm] at hgk ⊢; rw [hgk]; ring
    simp_rw [hterm, ← Finset.prod_univ_sum, hsplit (fun k ↦ ∑ x ∈ S, g k x)]
    rw [show ∑ x ∈ S, g i x = ρ r₁ c₁ by simpa [g] using hw_inv r₁ c₁,
      show ∑ x ∈ S, g j x = ρ r₂ c₂ by simpa [g, hne.symm] using hw_inv r₂ c₂,
      Finset.prod_eq_one fun k hk ↦ by
        simpa [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          (Finset.mem_erase.mp hk).1] using hw_sum, mul_one]
  unfold twoCopyUStatistic
  change ∑ shots ∈ Fintype.piFinset (fun _ : Fin K ↦ S), (∏ k : Fin K, w (shots k)) • _ = _
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  simp_rw [smul_comm _ (((K : ℂ) * ((K : ℂ) - 1))⁻¹), ← Finset.smul_sum]
  rw [Finset.sum_congr rfl pair_exp, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcard : ((K * K - K : ℕ) : ℂ) = (K : ℂ) * ((K : ℂ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self K), Nat.cast_mul]; ring
  have hne0 : (K : ℂ) * ((K : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) fun h ↦ by
      linarith [show (K : ℝ) = 1 by exact_mod_cast sub_eq_zero.mp h,
        show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK]
  rw [hcard, inv_mul_cancel₀ hne0, one_smul]

/-- Single-shot Pauli observable estimator second moment. -/
noncomputable def pauliEstimatorSecondMoment (P : PauliString N)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : ℝ :=
  ∑ u ∈ E.circuits, E.weight u * ∑ b : Fin N → Fin 2,
    (E.outcomeProb u b ρ).re * ‖(E.pauliWeight P)⁻¹ * (E.snapshot u b * pauliStringOp P).trace‖ ^ 2

end ClassicalShadowEnsemble

/-- Two-copy SWAP trace identity: $\mathrm{Tr}(\mathrm{SWAP}\,(A \otimes B)) = \mathrm{Tr}(A B)$. -/
theorem trace_kroneckerComm_mul_kronecker {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) : (Matrix.kroneckerComm ℂ d d * (A ⊗ₖ B)).trace = (A * B).trace := by
  rw [Matrix.kroneckerComm_mul]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.kroneckerMap_apply]; rw [Finset.sum_comm]

/-- Two-copy SWAP purity identity: $\mathrm{Tr}(\mathrm{SWAP}\,(\rho \otimes \rho)) =
\mathrm{Tr}(\rho^2)$. -/
theorem trace_kroneckerComm_mul_kronecker_self {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : Matrix d d ℂ) : (Matrix.kroneckerComm ℂ d d * (ρ ⊗ₖ ρ)).trace = (ρ * ρ).trace :=
  trace_kroneckerComm_mul_kronecker ρ ρ

/-- Normalized Gaussian calibration likelihood density on empirical Pauli weights. -/
noncomputable def calibrationLikelihood {α : Type*} (S : Finset α) (ωHat σP ω : α → ℝ) : ℝ :=
  ∏ P ∈ S, (σP P * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(ωHat P - ω P) ^ 2 / (2 * σP P ^ 2))

/-- Normalized independent log-normal prior density on positive noise rates $\lambda > 0$. -/
noncomputable def logNormalPrior {κ : Type*} [Fintype κ] (lamRef : κ → ℝ) (σPrior : ℝ)
    (lam : κ → ℝ) : ℝ :=
  ∏ k : κ, (lam k * σPrior * Real.sqrt (2 * Real.pi))⁻¹ *
    Real.exp (-(Real.log (lam k) - Real.log (lamRef k)) ^ 2 / (2 * σPrior ^ 2))

/-- Negative log-posterior MAP minimization objective. -/
noncomputable def calibrationMAPObjective {α κ : Type*} [Fintype κ] (S : Finset α)
    (ωHat σP : α → ℝ) (lamRef : κ → ℝ) (σPrior : ℝ) (ωModel : (κ → ℝ) → α → ℝ)
    (lam : κ → ℝ) : ℝ :=
  (∑ P ∈ S, (ωHat P - ωModel lam P) ^ 2 / (2 * σP P ^ 2)) +
    ∑ k : κ, ((Real.log (lam k) - Real.log (lamRef k)) ^ 2 / (2 * σPrior ^ 2) + Real.log (lam k))

/-- Positivity of the Bayesian calibration posterior density and exact equivalence between
maximizing `calibrationLikelihood * logNormalPrior` over $(0, \infty)^\kappa$ and minimizing
`calibrationMAPObjective`. -/
theorem calibration_posterior_pos_and_map_iff {α κ : Type*} [Fintype κ] (S : Finset α)
    (ωHat σP : α → ℝ) (lamRef : κ → ℝ) (σPrior : ℝ) (ωModel : (κ → ℝ) → α → ℝ)
    (hσP : ∀ P ∈ S, 0 < σP P) (hσPrior : 0 < σPrior) (hlamRef : ∀ k : κ, 0 < lamRef k) :
    (0 < calibrationLikelihood S ωHat σP (ωModel lamRef) * logNormalPrior lamRef σPrior lamRef) ∧
      ∀ {lam₁ lam₂ : κ → ℝ}, (∀ k : κ, 0 < lam₁ k) → (∀ k : κ, 0 < lam₂ k) →
        (calibrationLikelihood S ωHat σP (ωModel lam₂) * logNormalPrior lamRef σPrior lam₂ ≤
            calibrationLikelihood S ωHat σP (ωModel lam₁) * logNormalPrior lamRef σPrior lam₁ ↔
          calibrationMAPObjective S ωHat σP lamRef σPrior ωModel lam₁ ≤
            calibrationMAPObjective S ωHat σP lamRef σPrior ωModel lam₂) := by
  let c₀ := Real.sqrt (2 * Real.pi)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hpost {lam : κ → ℝ} (hlam : ∀ k : κ, 0 < lam k) :
      0 < calibrationLikelihood S ωHat σP (ωModel lam) * logNormalPrior lamRef σPrior lam ∧
        Real.log (calibrationLikelihood S ωHat σP (ωModel lam) * logNormalPrior lamRef σPrior lam) =
        -(calibrationMAPObjective S ωHat σP lamRef σPrior ωModel lam) -
          (∑ P ∈ S, Real.log (σP P * c₀) + ∑ _k : κ, Real.log (σPrior * c₀)) := by
    have hL : 0 < calibrationLikelihood S ωHat σP (ωModel lam) :=
      Finset.prod_pos fun P hP ↦ mul_pos (inv_pos.mpr (mul_pos (hσP P hP) hc₀)) (Real.exp_pos _)
    have hP : 0 < logNormalPrior lamRef σPrior lam := Finset.prod_pos fun k _ ↦
      mul_pos (inv_pos.mpr (mul_pos (mul_pos (hlam k) hσPrior) hc₀)) (Real.exp_pos _)
    refine ⟨mul_pos hL hP, ?_⟩; rw [Real.log_mul hL.ne' hP.ne']
    have hlogL : Real.log (calibrationLikelihood S ωHat σP (ωModel lam)) = ∑ P ∈ S,
        (-Real.log (σP P * c₀) + (-(ωHat P - ωModel lam P) ^ 2 / (2 * σP P ^ 2))) := by
      unfold calibrationLikelihood; rw [Real.log_prod fun P hP ↦
        (mul_pos (inv_pos.mpr (mul_pos (hσP P hP) hc₀)) (Real.exp_pos _)).ne']
      exact Finset.sum_congr rfl fun P hP ↦ by
        rw [Real.log_mul (inv_pos.mpr (mul_pos (hσP P hP) hc₀)).ne' (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
    have hlogP : Real.log (logNormalPrior lamRef σPrior lam) = ∑ k : κ,
        (-(Real.log (lam k) + Real.log (σPrior * c₀)) +
          (-(Real.log (lam k) - Real.log (lamRef k)) ^ 2 / (2 * σPrior ^ 2))) := by
      unfold logNormalPrior; rw [Real.log_prod fun k _ ↦
        (mul_pos (inv_pos.mpr (mul_pos (mul_pos (hlam k) hσPrior) hc₀)) (Real.exp_pos _)).ne']
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc (lam k), Real.log_mul
          (inv_pos.mpr (mul_pos (hlam k) (mul_pos hσPrior hc₀))).ne' (Real.exp_pos _).ne',
          Real.log_inv, Real.log_mul (hlam k).ne' (mul_pos hσPrior hc₀).ne', Real.log_exp]
    rw [hlogL, hlogP, Finset.sum_add_distrib, Finset.sum_add_distrib]
    unfold calibrationMAPObjective
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_div, neg_add_rev]; ring
  refine ⟨(hpost hlamRef).1, fun hlam₁ hlam₂ ↦ ?_⟩
  obtain ⟨hp₁, hl₁⟩ := hpost hlam₁; obtain ⟨hp₂, hl₂⟩ := hpost hlam₂
  rw [← Real.log_le_log_iff hp₂ hp₁, hl₁, hl₂]; constructor <;> intro h <;> linarith

/-- Every unitary classical snapshot expectation $\mathrm{Tr}((U^\dagger |b\rangle\langle b| U) P)$
is a real number bounded in magnitude by $1$. -/
theorem norm_trace_unitary_snapshot_pauli_le_one {N : ℕ}
    {U : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (b : Fin N → Fin 2) (P : PauliString N) :
    (((Uᴴ * basisProj b * U) * pauliStringOp P).trace).im = 0 ∧
      ‖((Uᴴ * basisProj b * U) * pauliStringOp P).trace‖ ≤ 1 := by
  let M : QMat N := U * pauliStringOp P * Uᴴ
  have hMH : Mᴴ = M := by simp [M, Matrix.mul_assoc]
  have hM2 : M * M = 1 := by
    have hUU1 : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hUU2 : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have hassoc : M * M = U * (pauliStringOp P * (Uᴴ * U) * pauliStringOp P) * Uᴴ := by
      simp only [M, Matrix.mul_assoc]
    rw [hassoc, hUU1, Matrix.mul_one, pauliStringOp_mul_self, Matrix.mul_one, hUU2]
  rw [← trace_mul_conj (basisProj b) U (pauliStringOp P) Uᴴ, trace_basisProj_mul]
  refine ⟨Complex.conj_eq_iff_im.mp (by
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congr_fun₂ hMH b b), ?_⟩
  have hsum_sq : (1 : ℝ) = ∑ x : Fin N → Fin 2, ‖M b x‖ ^ 2 := by
    rw [← show ((M * M) b b).re = 1 by rw [hM2]; simp, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hxb : M x b = star (M b x) := by
      simpa only [Matrix.conjTranspose_apply] using (congr_fun₂ hMH x b).symm
    rw [hxb, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hle : ‖M b b‖ ^ 2 ≤ 1 := hsum_sq ▸
    Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖M b x‖) (Finset.mem_univ b)
  nlinarith [norm_nonneg (M b b)]

namespace ClassicalShadowEnsemble

variable {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι)

/-- General Pauli shadow second-moment upper bound $|\omega(P)|^{-2}$ under unitary
postprocessing. -/
theorem pauliEstimatorSecondMoment_le
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hprob_nonneg : ∀ u ∈ E.circuits, ∀ b, 0 ≤ (E.outcomeProb u b ρ).re)
    (hprob_sum : ∀ u ∈ E.circuits, ∑ b : Fin N → Fin 2, (E.outcomeProb u b ρ).re = 1)
    {P : PauliString N} (hω : E.pauliWeight P ≠ 0) :
    0 < ‖E.pauliWeight P‖⁻¹ ^ 2 ∧ E.pauliEstimatorSecondMoment P ρ ≤ ‖E.pauliWeight P‖⁻¹ ^ 2 := by
  have hpos : 0 < ‖E.pauliWeight P‖ := norm_pos_iff.mpr hω
  refine ⟨by positivity, ?_⟩; unfold pauliEstimatorSecondMoment
  refine le_trans (b := ∑ u ∈ E.circuits, E.weight u * ∑ b : Fin N → Fin 2,
      (E.outcomeProb u b ρ).re * ‖E.pauliWeight P‖⁻¹ ^ 2)
    (Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (E.weight_nonneg u hu)) ?_
  · obtain ⟨U, hU, hUpost⟩ := hpost u hu
    refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hprob_nonneg u hu b)
    have htr : (E.snapshot u b * pauliStringOp P).trace =
        ((Uᴴ * basisProj b * U) * pauliStringOp P).trace := by
      unfold snapshot; rw [← E.post_adj_spec u hu, hUpost, trace_mul_conj]
    have hbnd := (norm_trace_unitary_snapshot_pauli_le_one hU b P).2
    rw [htr, norm_mul, norm_inv, mul_pow]
    have hsq : ‖((Uᴴ * basisProj b * U) * pauliStringOp P).trace‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((Uᴴ * basisProj b * U) * pauliStringOp P).trace]
    nlinarith [sq_nonneg ‖E.pauliWeight P‖⁻¹]
  · rw [Finset.sum_congr rfl fun u hu ↦ by rw [← Finset.sum_mul, hprob_sum u hu, one_mul],
      ← Finset.sum_mul, E.weight_sum, one_mul]

/-- Exact noiseless Pauli shadow second moment $\omega(P)^{-1}$ on $2^{-N} I_{2^N}$. -/
theorem pauliEstimatorSecondMoment_noiseless_eq
    (hpost : ∀ u ∈ E.circuits, ∃ U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ,
      ∀ X, E.postChannel u X = U * X * Uᴴ)
    (hnoiseless : E.physChannel = E.postChannel) {P : PauliString N} (hω : E.pauliWeight P ≠ 0) :
    (E.pauliWeight P).im = 0 ∧ 0 < (E.pauliWeight P).re ∧
      E.pauliEstimatorSecondMoment P (((2 : ℂ) ^ N)⁻¹ • 1) = ((E.pauliWeight P).re)⁻¹ := by
  have hω_eq_real : E.pauliWeight P = ((((2 : ℝ) ^ N)⁻¹ * ∑ b : Fin N → Fin 2, ∑ u ∈ E.circuits,
      E.weight u * ‖(E.snapshot u b * pauliStringOp P).trace‖ ^ 2 : ℝ) : ℂ) := by
    unfold pauliWeight snapshot
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨U, hU, hUpost⟩ := hpost u hu
    rw [show (E.physChannelAdj u (basisProj b) * pauliStringOp P).trace =
      (E.postChannelAdj u (basisProj b) * pauliStringOp P).trace by
        rw [← E.phys_adj_spec u hu, ← E.post_adj_spec u hu, hnoiseless]]
    set z := (E.postChannelAdj u (basisProj b) * pauliStringOp P).trace
    have hreal : z.im = 0 := by
      dsimp [z]; rw [← E.post_adj_spec u hu, hUpost, trace_mul_conj]
      exact (norm_trace_unitary_snapshot_pauli_le_one hU b P).1
    have hz : z = (z.re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (hreal.trans (Complex.ofReal_im _).symm)
    conv_lhs => rw [hz]
    conv_rhs => rw [hz, Complex.norm_real, Real.norm_eq_abs]
    norm_cast; rw [← sq, sq_abs]
  have him : (E.pauliWeight P).im = 0 := by rw [hω_eq_real, Complex.ofReal_im]
  have hre_nonneg : 0 ≤ (E.pauliWeight P).re := by
    rw [hω_eq_real, Complex.ofReal_re]; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun u hu ↦
        mul_nonneg (E.weight_nonneg u hu) (sq_nonneg _))
  have hre_pos : 0 < (E.pauliWeight P).re := lt_of_le_of_ne hre_nonneg
    fun h0 ↦ hω (Complex.ext (h0.symm.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm))
  refine ⟨him, hre_pos, ?_⟩
  have hprob (u : ι) (hu : u ∈ E.circuits) (b : Fin N → Fin 2) :
      (E.outcomeProb u b (((2 : ℂ) ^ N)⁻¹ • 1)).re = ((2 : ℝ) ^ N)⁻¹ := by
    obtain ⟨U, hU, hUpost⟩ := hpost u hu
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    unfold outcomeProb; rw [hnoiseless, LinearMap.map_smul, hUpost 1, Matrix.mul_one, hUU,
      Matrix.mul_smul, Matrix.trace_smul, trace_basisProj_mul, Matrix.one_apply]
    simp only [↓reduceIte, smul_eq_mul, mul_one]
    rw [show (((2 : ℂ) ^ N)⁻¹) = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  have hnorm_ω : ‖E.pauliWeight P‖ = (E.pauliWeight P).re := by
    have hre : E.pauliWeight P = ((E.pauliWeight P).re : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im (E.pauliWeight P)]
      simp [him]
    conv_lhs => rw [hre]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
  have hre_val : (E.pauliWeight P).re = ((2 : ℝ) ^ N)⁻¹ * ∑ b : Fin N → Fin 2, ∑ u ∈ E.circuits,
      E.weight u * ‖(E.snapshot u b * pauliStringOp P).trace‖ ^ 2 := by
    rw [hω_eq_real, Complex.ofReal_re]
  unfold pauliEstimatorSecondMoment
  refine Eq.trans ?_ (show ((E.pauliWeight P).re)⁻¹ ^ 2 * (E.pauliWeight P).re =
    ((E.pauliWeight P).re)⁻¹ by field_simp [hre_pos.ne'])
  conv_rhs => arg 2; rw [hre_val]
  simp_rw [norm_mul, norm_inv, hnorm_ω, mul_pow]
  conv_lhs => arg 2; ext u; rw [Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun u hu ↦ by rw [hprob u hu b]; ring

end ClassicalShadowEnsemble

/-! ### 5. Concrete $N$-Qubit Noisy Random Pauli Ensemble & Counterexamples -/

private lemma exp_pauliLindblad_pauliStringOp_conj {N : ℕ} (terms : List (ℝ × PauliString N))
    (R : PauliString N) (A : QMat N) :
    NormedSpace.exp (pauliLindblad terms) (pauliStringOp R * A * pauliStringOp R) =
      pauliStringOp R * NormedSpace.exp (pauliLindblad terms) A * pauliStringOp R := by
  conv_lhs => rw [pauli_basis_expansion A]
  conv_rhs => rw [pauli_basis_expansion A]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_; congr 1
  rcases pauliStringOp_comm_or_anticomm R P with hcomm | hanti
  · have hRPR : pauliStringOp R * pauliStringOp P * pauliStringOp R = pauliStringOp P := by
      rw [hcomm.eq, Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
    rw [hRPR, exp_pauliLindblad_apply_pauliStringOp, Matrix.mul_smul, Matrix.smul_mul, hRPR]
  · have hRPR : pauliStringOp R * pauliStringOp P * pauliStringOp R = -pauliStringOp P := by
      rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
    rw [hRPR, map_neg, exp_pauliLindblad_apply_pauliStringOp, Matrix.mul_smul, Matrix.smul_mul,
      hRPR, smul_neg]

/-- Concrete $N$-qubit noisy random Pauli ($d = 0$) classical shadow ensemble. -/
noncomputable def randomPauliNoisyEnsemble (N : ℕ) (terms : List (ℝ × PauliString N)) :
    ClassicalShadowEnsemble N (Fin N → Clifford1) where
  circuits := Finset.univ
  weight _ := (24 : ℝ)⁻¹ ^ N
  weight_nonneg _ _ := by positivity
  weight_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_clifford1, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  postChannel c := { toFun X := cliffordStringOp c * X * (cliffordStringOp c)ᴴ
                     map_add' _ _ := by noncomm_ring, map_smul' _ _ := by simp }
  postChannelAdj c := { toFun A := (cliffordStringOp c)ᴴ * A * cliffordStringOp c
                        map_add' _ _ := by noncomm_ring, map_smul' _ _ := by simp }
  post_adj_spec c _ A B := trace_mul_conj A (cliffordStringOp c) B (cliffordStringOp c)ᴴ
  physChannel c :=
    { toFun ρ :=
        NormedSpace.exp (pauliLindblad terms) (cliffordStringOp c * ρ * (cliffordStringOp c)ᴴ)
      map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul], map_smul' _ _ := by simp }
  physChannelAdj c :=
    { toFun A :=
        (cliffordStringOp c)ᴴ * NormedSpace.exp (pauliLindblad terms) A * cliffordStringOp c
      map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul], map_smul' _ _ := by simp }
  phys_adj_spec c _ A B := by
    dsimp; rw [exp_pauliLindblad_selfAdjoint]; exact trace_mul_conj _ _ _ _

@[simp] lemma randomPauliNoisyEnsemble_circuits (N : ℕ) (terms : List (ℝ × PauliString N)) :
    (randomPauliNoisyEnsemble N terms).circuits = Finset.univ := by rfl

@[simp] lemma randomPauliNoisyEnsemble_weight (N : ℕ) (terms : List (ℝ × PauliString N))
    (c : Fin N → Clifford1) :
    (randomPauliNoisyEnsemble N terms).weight c = (24 : ℝ)⁻¹ ^ N := by rfl

@[simp] lemma randomPauliNoisyEnsemble_postChannel (N : ℕ) (terms : List (ℝ × PauliString N))
    (c : Fin N → Clifford1) (X : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (randomPauliNoisyEnsemble N terms).postChannel c X =
      cliffordStringOp c * X * (cliffordStringOp c)ᴴ := by rfl

@[simp] lemma randomPauliNoisyEnsemble_postChannelAdj (N : ℕ) (terms : List (ℝ × PauliString N))
    (c : Fin N → Clifford1) (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (randomPauliNoisyEnsemble N terms).postChannelAdj c A =
      (cliffordStringOp c)ᴴ * A * cliffordStringOp c := by rfl

@[simp] lemma randomPauliNoisyEnsemble_physChannel (N : ℕ) (terms : List (ℝ × PauliString N))
    (c : Fin N → Clifford1) (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (randomPauliNoisyEnsemble N terms).physChannel c ρ =
      NormedSpace.exp (pauliLindblad terms) (cliffordStringOp c * ρ * (cliffordStringOp c)ᴴ) := by
  rfl

@[simp] lemma randomPauliNoisyEnsemble_physChannelAdj (N : ℕ) (terms : List (ℝ × PauliString N))
    (c : Fin N → Clifford1) (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (randomPauliNoisyEnsemble N terms).physChannelAdj c A =
      (cliffordStringOp c)ᴴ * NormedSpace.exp (pauliLindblad terms) A * cliffordStringOp c := by
  rfl

private lemma piKronecker_conj_eq_of_site_eq {N : ℕ} {U W : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hsite : ∀ (j : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ), U j * M * (U j)ᴴ = W j * M * (W j)ᴴ)
    (A : QMat N) :
    Matrix.piKronecker U * A * (Matrix.piKronecker U)ᴴ =
      Matrix.piKronecker W * A * (Matrix.piKronecker W)ᴴ := by
  conv_lhs => rw [pauli_basis_expansion A]
  conv_rhs => rw [pauli_basis_expansion A]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_; congr 1
  rw [pauliStringOp_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1; funext j; exact hsite j (pauliMat (P j))
private lemma cliffordStringOp_piCongrRight_conj {N : ℕ} (e : Fin N → Equiv.Perm Clifford1)
    {U₁ U₂ : (Fin N → Clifford1) → Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (he : ∀ j c M, clifford1Mat (e j c) * M * (clifford1Mat (e j c))ᴴ =
      (U₁ (fun _ ↦ c) j * U₂ (fun _ ↦ c) j) * M * (U₁ (fun _ ↦ c) j * U₂ (fun _ ↦ c) j)ᴴ)
    (hU : ∀ c j, U₁ (fun _ ↦ c j) j * U₂ (fun _ ↦ c j) j = U₁ c j * U₂ c j)
    (c : Fin N → Clifford1) (X : QMat N) :
    cliffordStringOp (Equiv.piCongrRight e c) * X * (cliffordStringOp (Equiv.piCongrRight e c))ᴴ =
      Matrix.piKronecker (U₁ c) * (Matrix.piKronecker (U₂ c) * X * (Matrix.piKronecker (U₂ c))ᴴ) *
        (Matrix.piKronecker (U₁ c))ᴴ := by
  have h1 := piKronecker_conj_eq_of_site_eq (U := fun j ↦ clifford1Mat (Equiv.piCongrRight e c j))
    (W := fun j ↦ U₁ c j * U₂ c j) (fun j M ↦ by
      simp only [Equiv.piCongrRight_apply, Pi.map_apply]; rw [he j (c j) M, hU c j]) X
  rw [cliffordStringOp_def, h1, ← Matrix.piKronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- For every qubit count $N$ and every sparse Pauli-Lindblad generator list `terms`,
`randomPauliNoisyEnsemble N terms` is genuinely locally Clifford-scrambled. -/
theorem isLocallyCliffordScrambled_randomPauliNoisyEnsemble (N : ℕ)
    (terms : List (ℝ × PauliString N)) :
    (randomPauliNoisyEnsemble N terms).IsLocallyCliffordScrambled := by
  let E := randomPauliNoisyEnsemble N terms; constructor
  · intro b c₀ A B; choose e he using fun j : Fin N ↦ clifford1_conj_right_perm (c₀ j)
    let ep : Equiv.Perm (Fin N → Clifford1) := Equiv.piCongrRight e
    have hconj (c : Fin N → Clifford1) (X : QMat N) :
        cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
          cliffordStringOp c * (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ) *
            (cliffordStringOp c)ᴴ := by
      have h := cliffordStringOp_piCongrRight_conj e (U₁ := fun d j ↦ clifford1Mat (d j))
        (U₂ := fun _ j ↦ clifford1Mat (c₀ j)) (fun j d M ↦ by
          rw [he j d M, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc])
        (fun _ _ ↦ rfl) c X
      rw [cliffordStringOp_def c, cliffordStringOp_def c₀]; exact h
    change ∑ c : Fin N → Clifford1, _ = ∑ c : Fin N → Clifford1, _
    conv_rhs => rw [← Equiv.sum_comp ep]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← E.post_adj_spec c (Finset.mem_univ _), ← E.post_adj_spec (ep c) (Finset.mem_univ _),
      ← E.phys_adj_spec c (Finset.mem_univ _), ← E.phys_adj_spec (ep c) (Finset.mem_univ _)]
    dsimp [E, randomPauliNoisyEnsemble]; rw [hconj c A, hconj c B]
  · intro b A B; let c₀ : Fin N → Clifford1 := fun j ↦ (.id, bitFlipPauli b j)
    have hc₀ : cliffordStringOp c₀ = pauliStringOp (bitFlipPauli b) := by
      rw [cliffordStringOp_def, pauliStringOp_def]; congr 1; funext j
      simp [c₀, clifford1Mat_def, cosetMat_id]
    choose e he using fun j : Fin N ↦ clifford1_conj_left_perm (c₀ j)
    let ep : Equiv.Perm (Fin N → Clifford1) := Equiv.piCongrRight e
    set Xb := pauliStringOp (bitFlipPauli b)
    have hconj (c : Fin N → Clifford1) (X : QMat N) :
        cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
          Xb * (cliffordStringOp c * X * (cliffordStringOp c)ᴴ) * Xb := by
      have h := cliffordStringOp_piCongrRight_conj e (U₁ := fun _ j ↦ clifford1Mat (c₀ j))
        (U₂ := fun d j ↦ clifford1Mat (d j)) (fun j d M ↦ by
          rw [he j d M, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc])
        (fun _ _ ↦ rfl) c X
      rw [← cliffordStringOp_def c₀, hc₀, ← cliffordStringOp_def c] at h
      simpa only [Xb, pauliStringOp_conjTranspose] using h
    change ∑ c : Fin N → Clifford1, _ = ∑ c : Fin N → Clifford1, _
    conv_rhs => rw [← Equiv.sum_comp ep]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← E.post_adj_spec c (Finset.mem_univ _), ← E.post_adj_spec (ep c) (Finset.mem_univ _),
      ← E.phys_adj_spec c (Finset.mem_univ _), ← E.phys_adj_spec (ep c) (Finset.mem_univ _)]
    dsimp [E, randomPauliNoisyEnsemble]
    rw [exp_pauliLindblad_selfAdjoint, exp_pauliLindblad_selfAdjoint,
      exp_pauliLindblad_pauliStringOp_conj, hconj c A, hconj c B,
      ← trace_mul_conj _ Xb _ Xb, ← trace_mul_conj _ Xb _ Xb]

private lemma sum_clifford1_weighted_zero_zero_sq (f : PauliOp → ℂ) (p : PauliOp) :
    ∑ c : Clifford1, f (clifford1Act c p) * (pauliMat (clifford1Act c p) 0 0) ^ 2 =
      if p = .I then 24 * f .I else 8 * f .Z := by
  have hterm (c : Clifford1) :
      f (clifford1Act c p) * (pauliMat (clifford1Act c p) 0 0) ^ 2 =
        if p = .I then f .I else ((if clifford1Act c p = .Z then 1 else 0 : ℕ) : ℂ) * f .Z := by
    by_cases hp : p = .I
    · subst hp; simp [clifford1Act_I]
    · simp only [eq_false hp, ↓reduceIte]
      have hneI : clifford1Act c p ≠ .I := clifford1Act_ne_I c hp
      generalize hq : clifford1Act c p = q; rw [hq] at hneI
      cases q; · exact absurd rfl hneI
      all_goals simp
  simp_rw [hterm]; by_cases hp : p = .I
  · subst hp; simp only [↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, card_clifford1, nsmul_eq_mul]; push_cast; rfl
  · simp only [eq_false hp, ↓reduceIte, ← Finset.sum_mul, ← Nat.cast_sum]
    rw [sum_clifford1Act_eq_Z hp]; push_cast; rfl
private lemma pauliWeight_randomPauli_site_eigen {N : ℕ} (terms : List (ℝ × PauliString N))
    (g : PauliOp → ℂ)
    (hg : ∀ Q, NormedSpace.exp (pauliLindblad terms) (pauliStringOp Q) =
      (∏ j : Fin N, g (Q j)) • pauliStringOp Q) (P : PauliString N) :
    (randomPauliNoisyEnsemble N terms).pauliWeight P =
      ∏ j : Fin N, if P j = .I then g .I else (3 : ℂ)⁻¹ * g .Z := by
  have hflip := (isLocallyCliffordScrambled_randomPauliNoisyEnsemble N terms).isBasisFlipInvariant
  rw [(randomPauliNoisyEnsemble N terms).pauliWeight_eq_zero_ket hflip P]
  have hc (c : Fin N → Clifford1) :
      ((randomPauliNoisyEnsemble N terms).weight c : ℂ) *
        (((basisProj fun _ ↦ 0) *
            (randomPauliNoisyEnsemble N terms).postChannel c (pauliStringOp P)).trace *
          ((basisProj fun _ ↦ 0) *
            (randomPauliNoisyEnsemble N terms).physChannel c (pauliStringOp P)).trace) =
        ∏ j : Fin N, (24 : ℂ)⁻¹ *
          (g (clifford1Act (c j) (P j)) * (pauliMat (clifford1Act (c j) (P j)) 0 0) ^ 2) := by
    obtain ⟨hss, hconj⟩ := cliffordStringOp_conj_pauliStringOp c P
    dsimp [randomPauliNoisyEnsemble]; rw [hconj, map_smul, hg]
    simp only [Matrix.mul_smul, Matrix.trace_smul, trace_basisProj_mul, pauliStringOp_apply,
      smul_eq_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, ← show (∏ j, pauliMat (clifford1Act (c j) (P j)) 0 0) *
        ∏ j, pauliMat (clifford1Act (c j) (P j)) 0 0 =
        ∏ j, (pauliMat (clifford1Act (c j) (P j)) 0 0) ^ 2 by
          rw [← Finset.prod_mul_distrib]; simp [sq]]
    linear_combination (24 : ℂ)⁻¹ ^ N * (∏ j, g (clifford1Act (c j) (P j))) *
      (∏ j, pauliMat (clifford1Act (c j) (P j)) 0 0) *
      (∏ j, pauliMat (clifford1Act (c j) (P j)) 0 0) * hss
  change ∑ c : Fin N → Clifford1, _ = _; simp_rw [hc]
  have hswap := (Finset.prod_univ_sum (t := fun _ : Fin N ↦ (Finset.univ : Finset Clifford1))
    (f := fun (j : Fin N) (cj : Clifford1) ↦
      (24 : ℂ)⁻¹ * (g (clifford1Act cj (P j)) * (pauliMat (clifford1Act cj (P j)) 0 0) ^ 2))).symm
  simp only [Fintype.piFinset_univ] at hswap; rw [hswap]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_clifford1_weighted_zero_zero_sq]
  by_cases hp : P j = .I <;> simp [hp]; ring

/-- Exact noiseless Pauli weight of `randomPauliNoisyEnsemble N []`: $\omega(P) = 3^{-|P|}$. -/
theorem pauliWeight_randomPauliNoisyEnsemble_nil (N : ℕ) (P : PauliString N) :
    (randomPauliNoisyEnsemble N []).pauliWeight P = (3 : ℂ)⁻¹ ^ pauliWeightCount P := by
  rw [pauliWeight_randomPauli_site_eigen [] (fun _ ↦ 1) (fun Q ↦ by
    rw [exp_pauliLindblad_apply_pauliStringOp]; simp) P]
  have hsite (j : Fin N) :
      (if P j = .I then (1 : ℂ) else (3 : ℂ)⁻¹ * 1) = if j ∈ pauliSupport P then (3 : ℂ)⁻¹ else 1 :=
    by by_cases hp : P j = .I <;> simp [hp]
  simp_rw [hsite]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, pauliWeightCount_def]

/-- Single-qubit depolarizing Pauli-Lindblad generator list with symmetric rate $\lambda / 4$. -/
noncomputable def singleQubitDepolarizingTerms (lam : ℝ) : List (ℝ × PauliString 1) :=
  [(lam / 4, fun _ ↦ .X), (lam / 4, fun _ ↦ .Y), (lam / 4, fun _ ↦ .Z)]

/-- Exact Pauli weight of `randomPauliNoisyEnsemble 1 (singleQubitDepolarizingTerms lam)`:
$1$ on $I$ and $\frac{1}{3} e^{-\lambda}$ on $X, Y, Z$. -/
theorem pauliWeight_randomPauliNoisyEnsemble_depolarizing (lam : ℝ) (p : PauliOp) :
    (randomPauliNoisyEnsemble 1 (singleQubitDepolarizingTerms lam)).pauliWeight (fun _ ↦ p) =
      if p = .I then 1 else (1 / 3 : ℂ) * Real.exp (-lam) := by
  have hprod1 (f : Fin 1 → ℂ) : (∏ j : Fin 1, f j) = f 0 :=
    Finset.prod_eq_single 0 (fun j _ hj ↦ absurd (Subsingleton.elim j 0) hj)
      fun h ↦ False.elim (h (Finset.mem_univ 0))
  rw [pauliWeight_randomPauli_site_eigen _ (fun q ↦ if q = .I then 1 else Real.exp (-lam))
    (fun Q ↦ by
      have hQ : Q = fun _ : Fin 1 ↦ Q 0 := funext fun j ↦ congrArg Q (Subsingleton.elim j 0)
      rw [hprod1, hQ, singleQubitDepolarizingTerms, exp_singleQubitPauliLindblad_apply]
      have hlam : -2 * (lam / 4 + lam / 4) = -lam := by ring
      generalize Q 0 = q; cases q <;> simp [hlam]) (fun _ ↦ p), hprod1]
  by_cases hp : p = .I <;> simp [hp, one_div]

/-- Concrete single-qubit counterexample showing that under non-zero depolarizing noise
($\lambda = 1$), the Pauli shadow second moment on $\rho = \frac{1}{2} I_2$ equals
$3 e^2 > 3 e = \omega_\lambda(Z)^{-1}$. -/
theorem noisy_shadowNormSq_gt_inv_pauliWeight_counterexample :
    let E := randomPauliNoisyEnsemble 1 (singleQubitDepolarizingTerms 1)
    let ρ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := (1 / 2 : ℂ) • 1
    let P : PauliString 1 := fun _ ↦ .Z
    Matrix.IsDensityMatrix ρ ∧ E.pauliWeight P = (1 / 3 : ℂ) * Real.exp (-1) ∧
      E.pauliEstimatorSecondMoment P ρ = 3 * Real.exp 2 ∧
      ((E.pauliWeight P).re)⁻¹ < E.pauliEstimatorSecondMoment P ρ := by
  intro E ρ P
  have hω : E.pauliWeight P = (1 / 3 : ℂ) * Real.exp (-1) := by
    simpa [E, P] using pauliWeight_randomPauliNoisyEnsemble_depolarizing 1 .Z
  let E₀ := randomPauliNoisyEnsemble 1 []
  have hω₀ : E₀.pauliWeight P = (3 : ℂ)⁻¹ := by
    have hcnt : pauliWeightCount P = 1 := by rw [pauliWeightCount_def, pauliSupport_def]; simp [P]
    simpa [E₀, hcnt] using pauliWeight_randomPauliNoisyEnsemble_nil 1 P
  have hnoiseless₀ : E₀.physChannel = E₀.postChannel := by
    have hexp0 : NormedSpace.exp (pauliLindblad ([] : List (ℝ × PauliString 1))) = 1 := by
      rw [show pauliLindblad ([] : List (ℝ × PauliString 1)) = 0 by ext X x y; simp,
        NormedSpace.exp_zero]
    funext c; ext X x y; simp [E₀, randomPauliNoisyEnsemble, hexp0, one_apply_eq_self]
  have hmom₀ := (E₀.pauliEstimatorSecondMoment_noiseless_eq
    (fun c _ ↦ ⟨cliffordStringOp c, cliffordStringOp_mem_unitaryGroup c, fun _ ↦ rfl⟩)
    hnoiseless₀ (by rw [hω₀]; norm_num)).2.2
  have hprob_eq (c : Fin 1 → Clifford1) (b : Fin 1 → Fin 2) :
      E.outcomeProb c b ρ = E₀.outcomeProb c b ((2 : ℂ)⁻¹ • 1) := by
    have hUU : cliffordStringOp c * (cliffordStringOp c)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (cliffordStringOp_mem_unitaryGroup c)
    simp only [ClassicalShadowEnsemble.outcomeProb, E, E₀, ρ, randomPauliNoisyEnsemble,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.mul_one, hUU, map_smul,
      exp_pauliLindblad_one]; norm_num
  have hcastE : E.pauliWeight P = (((1 / 3 : ℝ) * Real.exp (-1) : ℝ) : ℂ) := by
    rw [hω]; push_cast; rfl
  have hnorm_E : ‖E.pauliWeight P‖ = (1 / 3 : ℝ) * Real.exp (-1) := by
    rw [hcastE, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnorm_E₀ : ‖E₀.pauliWeight P‖ = (3 : ℝ)⁻¹ := by
    rw [show E₀.pauliWeight P = (((3 : ℝ)⁻¹ : ℝ) : ℂ) by rw [hω₀]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hmomE : E.pauliEstimatorSecondMoment P ρ = 3 * Real.exp 2 := by
    have h0 : ‖E₀.pauliWeight P‖ ≠ 0 := by rw [hnorm_E₀]; positivity
    have hrel : E.pauliEstimatorSecondMoment P ρ =
        (‖E.pauliWeight P‖⁻¹ ^ 2 * ‖E₀.pauliWeight P‖ ^ 2) *
          E₀.pauliEstimatorSecondMoment P (((2 : ℂ) ^ 1)⁻¹ • 1) := by
      unfold ClassicalShadowEnsemble.pauliEstimatorSecondMoment
      simp only [pow_one, hprob_eq, norm_mul, norm_inv, mul_pow]
      change ∑ c : Fin 1 → Clifford1, (24 : ℝ)⁻¹ ^ 1 * _ =
        _ * ∑ c : Fin 1 → Clifford1, (24 : ℝ)⁻¹ ^ 1 * _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsnap : E.snapshot c b = E₀.snapshot c b := rfl; rw [hsnap]; field_simp [h0]
    have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [hrel, hmom₀, show (E₀.pauliWeight P).re = (3 : ℝ)⁻¹ by rw [hω₀]; norm_num, hnorm_E,
      hnorm_E₀, mul_inv, Real.exp_neg, inv_inv]; linear_combination 3 * hexp2
  have hre_inv : ((E.pauliWeight P).re)⁻¹ = 3 * Real.exp 1 := by
    rw [hcastE, Complex.ofReal_re, mul_inv, Real.exp_neg, inv_inv]; ring
  refine ⟨by simpa [ρ] using isDensityMatrix_maxMixed 1, hω, hmomE, ?_⟩
  rw [hre_inv, hmomE]; linarith [Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)]

end Papers.arxiv_2402_17911
