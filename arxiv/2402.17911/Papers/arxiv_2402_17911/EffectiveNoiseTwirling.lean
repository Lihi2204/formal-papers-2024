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

public import Papers.arxiv_2402_17911.MarkovianNoiseTwirling

/-!
# Effective Noise Twirling: Time-Dependent Markovian & Two-Stage Non-Markovian Noise

Formalizes §4 time-dependent Markovian randomized compiling and §5a two-stage non-Markovian
process tensor results from Appendix B.2 (`\label{app:effective}`, `main.tex:540-594`, Fig. 7
`fig:effective_channel_twirling` at `542-547`) under standard Lean axioms for `arXiv:2402.17911v2`:

- §4 (`IsDivisibleDynamicalMap`, `lemma:RC2`, `thm:time-noise`): CP-divisible two-parameter
  dynamical maps and reduction of time-dependent Markovian noise under randomized compiling to
  effective stochastic Pauli channels preserving `shadowChannel`, `pauliWeight`, linear observable
  estimation, and 2-copy U-statistic swap estimation.
- §5a (`twoStagePauliProcess`, `lemma:RC3`, `envKrausChi`, `bipartiteKrausChi`,
  `envInstrumentChi`, `bipartiteProcessChi`): Pauli-coefficient and process-tensor representation
  of arbitrary bipartite CPTP/Kraus two-stage channels and single-gate two-stage Pauli twirling.

Multi-layer bipartite non-Markovian twirling (`thm:non-markovian`) lives in
`NonMarkovianNoiseTwirling.lean`, and concrete non-vacuity witnesses live in
`EffectiveNoiseWitnesses.lean`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped Kronecker Matrix
open QuantumInformation (IsCPMap IsQuantumChannel krausConjLinearMap krausConjLinearMap_apply)
open Finset (sum_congr sum_comm smul_sum sum_smul sum_eq_single)

/-- Joint system-environment matrix space on `(Fin N → Fin 2) × E`. -/
abbrev JointMat (N : ℕ) (E : Type*) := Matrix ((Fin N → Fin 2) × E) ((Fin N → Fin 2) × E) ℂ

/-- Joint system-environment superoperator space on `JointMat N E`. -/
abbrev JointMap (N : ℕ) (E : Type*) := JointMat N E →ₗ[ℂ] JointMat N E

/-- Environment superoperator space on `Matrix E E ℂ`. -/
abbrev EnvMap (E : Type*) := Matrix E E ℂ →ₗ[ℂ] Matrix E E ℂ

/-- Trace of the $N$-qubit identity matrix equals $2^N$. -/
theorem trace_one_qubit {N : ℕ} : (1 : QubitMat N).trace = (2 : ℂ) ^ N := by
  simp [Matrix.trace_one, Fintype.card_fin]

/-- Equivalence splitting `Fin (n + 1) → α` into its head entry and `Fin n → α` tail. -/
@[expose] noncomputable def finConsEquiv {α : Type*} (n : ℕ) :
    (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun f ↦ (f 0, fun l ↦ f l.succ), fun _ ↦ by simp,
    Fin.cons_self_tail⟩

/-- Head evaluation of `finConsEquiv`. -/
@[simp] theorem finConsEquiv_zero {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) :
    finConsEquiv n (a, f) 0 = a := rfl

/-- Tail evaluation of `finConsEquiv`. -/
@[simp] theorem finConsEquiv_succ {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (l : Fin n) :
    finConsEquiv n (a, f) l.succ = f l := rfl

/-! ### 4. Divisible Dynamical Maps, Lemma 7 (`lemma:RC2`), & Theorem 8 (`thm:time-noise`) -/

/-- CP-divisible two-parameter dynamical map $\Phi(t_2, t_1)$ (`main.tex:577`). -/
def IsDivisibleDynamicalMap {N : ℕ} (Φ : ℝ → ℝ → QubitMap N) : Prop :=
  (∀ t, Φ t t = LinearMap.id) ∧
  (∀ s t u, s ≤ t → t ≤ u → Φ u s = (Φ u t).comp (Φ t s)) ∧
  (∀ s t, s ≤ t → IsQuantumChannel (Φ t s))

@[simp, grind =] theorem isDivisibleDynamicalMap_iff {N : ℕ} (Φ : ℝ → ℝ → QubitMap N) :
    IsDivisibleDynamicalMap Φ ↔ (∀ t, Φ t t = LinearMap.id) ∧
      (∀ s t u, s ≤ t → t ≤ u → Φ u s = (Φ u t).comp (Φ t s)) ∧
      (∀ s t, s ≤ t → IsQuantumChannel (Φ t s)) := Iff.rfl

/-- **Lemma 7 (`lemma:RC2`, `main.tex:576-579`, Fig. 7(b), `main.tex:545, 580`) — Twirling of
time-dependent Markovian noise**. -/
theorem rc2_timeDependent_markovian_twirling {N L : ℕ} (Φ : ℝ → ℝ → QubitMap N)
    (hΦ : IsDivisibleDynamicalMap Φ) (t : Fin (L + 1) → ℝ) (ht : Monotone t)
    (gate : Fin L → QubitUnitary N) (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (easyNoise : Fin (L + 1) → QubitMap N)
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyNoise l)) :
    let hardNoise : Fin L → QubitMap N := fun l ↦ Φ (t l.succ) (t l.castSucc)
    let p : Fin L → PauliString N → ℝ :=
      fun l ↦ pauliTwirlProb (effRoundNoise gate hardNoise easyNoise l)
    (∀ l A, 0 ≤ p l A) ∧ (∀ l, ∑ A : PauliString N, p l A = 1) ∧
    (∀ (c : Fin (L + 1) → Fin N → Clifford1) (ρ : QubitMat N),
      (((4 : ℂ) ^ N)⁻¹ ^ L) • ∑ R : Fin L → PauliString N,
        twirledGeneralPhysMap gate (twirlCompilePerm gatePerm R c) hardNoise easyNoise ρ =
      twirledGeneralPhysMap gate c (fun l ↦ stochasticPauliChannel (p l))
        (lastOnlyEasyNoise L (easyNoise (Fin.last L))) ρ) :=
  let h := rc1_markovian_randomized_compiling gate gatePerm hperm
    (fun l ↦ Φ (t l.succ) (t l.castSucc)) easyNoise
    (fun l ↦ hΦ.2.2 _ _ (ht (Fin.le_def.mpr (Nat.le_succ l.val)))) heasy
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Theorem 8 (`thm:time-noise`, `main.tex:581-587`, Fig. 7(b)) — Time-dependent Markovian
noise**: a CP-divisible time-dependent dynamical map $\Phi(t_2, t_1)$ yields Markovian round
channels whose twirled shadow ensemble matches an effective stochastic Pauli noise model in
`shadowChannel`, `pauliWeight`, linear observable estimation, and 2-copy U-statistic swap
estimation. -/
theorem thm_timeNoise_unbiased {N L : ℕ} (Φ : ℝ → ℝ → QubitMap N)
    (hΦ : IsDivisibleDynamicalMap Φ) (t : Fin (L + 1) → ℝ) (ht : Monotone t)
    (gate : Fin L → QubitUnitary N) (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (easyNoise : Fin (L + 1) → QubitMap N)
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyNoise l)) :
    let hardNoise : Fin L → QubitMap N := fun l ↦ Φ (t l.succ) (t l.castSucc)
    let E_phys := twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise
    let pLayer : Fin L → PauliString N → ℝ :=
      fun l ↦ pauliTwirlProb (effRoundNoise gate hardNoise easyNoise l)
    let pRo : PauliString N → ℝ := pauliTwirlProb (easyNoise (Fin.last L))
    let E_eff := twirledGeneralNoisyEnsemble N L gate
      (fun l ↦ stochasticPauliChannel (pLayer l))
      (lastOnlyEasyNoise L (stochasticPauliChannel pRo))
    (∀ l A, 0 ≤ pLayer l A) ∧ (∀ l, ∑ A : PauliString N, pLayer l A = 1) ∧
    (∀ A, 0 ≤ pRo A) ∧ (∑ A : PauliString N, pRo A = 1) ∧ E_eff.IsLocallyCliffordScrambled ∧
    (∀ ρ, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ) ∧
    (∀ P, E_phys.pauliWeight P = E_eff.pauliWeight P) ∧
    ((∀ P : PauliString N, E_eff.pauliWeight P ≠ 0) →
      (∀ (ρ O : QubitMat N), ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N,
        (E_eff.pauliWeight P)⁻¹ * (E_phys.shadowChannel ρ * pauliStringOp P).trace *
          (O * pauliStringOp P).trace = (ρ * O).trace) ∧
      (∀ {K : ℕ} (_ : 2 ≤ K) {ρ : QubitMat N} (_ : Matrix.IsDensityMatrix ρ),
        let S := ∑ shots ∈ Fintype.piFinset
            (fun _ : Fin K ↦ E_phys.circuits ×ˢ (Finset.univ : Finset (Fin N → Fin 2))),
          (∏ k : Fin K, ((E_phys.weight (shots k).1 : ℂ) *
            E_phys.outcomeProb (shots k).1 (shots k).2 ρ)) • E_phys.twoCopyUStatistic K shots
        S = ρ ⊗ₖ ρ ∧ (Matrix.kroneckerComm ℂ (Fin N → Fin 2) (Fin N → Fin 2) * S).trace =
          (ρ * ρ).trace)) :=
  thm_markovianNoise_effective_shadow gate gatePerm hperm
    (fun l ↦ Φ (t l.succ) (t l.castSucc)) easyNoise
    (fun l ↦ hΦ.2.2 _ _ (ht (Fin.le_def.mpr (Nat.le_succ l.val)))) heasy

/-! ### 5a. Two-Stage Process Tensors & Lemma 9 (`lemma:RC3`) -/

/-- Two-stage non-Markovian Pauli process (`main.tex:590`). -/
noncomputable def twoStagePauliProcess {N : ℕ}
    (χ : PauliString N → PauliString N → PauliString N → PauliString N → ℂ)
    (U : QubitMat N) : QubitMap N where
  toFun ρ := ∑ i, ∑ j, ∑ k, ∑ l, χ i j k l •
    (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ * pauliStringOp l)
  map_add' ρ σ := by
    simp_rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ by
        rw [← smul_add]; congr 1; simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z ρ := by
    simp_rw [RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
      sum_congr rfl fun _ _ ↦ by
        rw [smul_comm]; congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]

@[simp, grind =] theorem twoStagePauliProcess_apply {N : ℕ}
    (χ : PauliString N → PauliString N → PauliString N → PauliString N → ℂ) (U ρ : QubitMat N) :
    twoStagePauliProcess χ U ρ = ∑ i, ∑ j, ∑ k, ∑ l, χ i j k l •
      (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ * pauliStringOp l) := by
  rfl

private lemma sum_comm4 {α β : Type*} [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M]
    (f : α → β → β → β → β → M) :
    (∑ a : α, ∑ i : β, ∑ j : β, ∑ k : β, ∑ l : β, f a i j k l) =
      ∑ i : β, ∑ j : β, ∑ k : β, ∑ l : β, ∑ a : α, f a i j k l := by
  rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ sum_comm

/-- **Lemma 9 (`lemma:RC3`, `main.tex:589-594`, Fig. 7(c), `main.tex:545`)**: independent Pauli
twirls $R_1, R_2$ collapse `twoStagePauliProcess χ U` to
$\sum_{i,j} \chi_{ijij}\, P_j U (P_i \rho P_i) U^\dagger P_j$. -/
theorem rc3_nonMarkovian_twoStage_twirling {N : ℕ}
    (χ : PauliString N → PauliString N → PauliString N → PauliString N → ℂ) (U ρ : QubitMat N) :
    ((4 : ℂ) ^ N)⁻¹ • ∑ R₁ : PauliString N, ((4 : ℂ) ^ N)⁻¹ • ∑ R₂ : PauliString N,
      pauliStringOp R₂ * twoStagePauliProcess χ (pauliStringOp R₂ * U * pauliStringOp R₁)
          (pauliStringOp R₁ * ρ * pauliStringOp R₁) * pauliStringOp R₂ =
    ∑ i : PauliString N, ∑ j : PauliString N,
      χ i j i j • (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp i) * Uᴴ *
        pauliStringOp j) := by
  let M i j k l := pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ *
    pauliStringOp l
  have hterm (R₁ R₂ : PauliString N) :
      pauliStringOp R₂ * twoStagePauliProcess χ (pauliStringOp R₂ * U * pauliStringOp R₁)
          (pauliStringOp R₁ * ρ * pauliStringOp R₁) * pauliStringOp R₂ =
      ∑ i, ∑ j, ∑ k, ∑ l, ((pauliCommSign R₁ i : ℂ) * (pauliCommSign R₁ k : ℂ) *
          (pauliCommSign R₂ j : ℂ) * (pauliCommSign R₂ l : ℂ) * χ i j k l) • M i j k l := by
    simp only [twoStagePauliProcess_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
      sum_congr rfl fun l _ ↦ ?_
    rw [show (pauliStringOp R₂ * U * pauliStringOp R₁)ᴴ = pauliStringOp R₁ * Uᴴ * pauliStringOp R₂
          by simp only [Matrix.conjTranspose_mul, pauliStringOp_conjTranspose, Matrix.mul_assoc],
      show pauliStringOp R₂ * (pauliStringOp j * (pauliStringOp R₂ * U * pauliStringOp R₁) *
          (pauliStringOp i * (pauliStringOp R₁ * ρ * pauliStringOp R₁) * pauliStringOp k) *
          (pauliStringOp R₁ * Uᴴ * pauliStringOp R₂) * pauliStringOp l) * pauliStringOp R₂ =
          (pauliStringOp R₂ * pauliStringOp j * pauliStringOp R₂) * U *
            ((pauliStringOp R₁ * pauliStringOp i * pauliStringOp R₁) * ρ *
              (pauliStringOp R₁ * pauliStringOp k * pauliStringOp R₁)) * Uᴴ *
            (pauliStringOp R₂ * pauliStringOp l * pauliStringOp R₂) by simp only [Matrix.mul_assoc],
      pauliStringOp_conj_pauliStringOp R₂ j, pauliStringOp_conj_pauliStringOp R₁ i,
      pauliStringOp_conj_pauliStringOp R₁ k, pauliStringOp_conj_pauliStringOp R₂ l]
    simp only [Matrix.smul_mul, Matrix.mul_smul, M]; rw [smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hterm, ← smul_sum]; rw [smul_smul]
  conv_lhs => arg 2; arg 2; ext R₁; rw [sum_comm4]
  rw [sum_comm4, smul_sum]; have h4 : (4 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  let c4 : ℂ := ((4 : ℂ) ^ N)⁻¹
  refine sum_congr rfl fun i _ ↦ ?_; rw [smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_; rw [smul_sum]
  have hcoef (k l : PauliString N) : (c4 * c4) • ∑ R₁, ∑ R₂,
        ((pauliCommSign R₁ i : ℂ) * (pauliCommSign R₁ k : ℂ) *
          (pauliCommSign R₂ j : ℂ) * (pauliCommSign R₂ l : ℂ) * χ i j k l) • M i j k l =
      (c4 * c4 * ((∑ R₁, (pauliCommSign R₁ i : ℂ) * (pauliCommSign R₁ k : ℂ)) *
          (∑ R₂, (pauliCommSign R₂ j : ℂ) * (pauliCommSign R₂ l : ℂ)) * χ i j k l)) •
        M i j k l := by
    simp_rw [← sum_smul]; rw [smul_smul]; congr 2; rw [Finset.sum_mul, Finset.sum_mul]
    exact sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
  rw [sum_eq_single i]
  · rw [smul_sum, sum_eq_single j]
    · rw [hcoef, sum_pauliCommSign_mul, sum_pauliCommSign_mul]; simp [c4]; congr 1; field_simp [h4]
    · intro l _ hlj; rw [hcoef, sum_pauliCommSign_mul, sum_pauliCommSign_mul]; simp [hlj.symm]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro k _ hki; rw [smul_sum]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hcoef, sum_pauliCommSign_mul]; simp [hki.symm]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Pauli-basis coefficient $c_P(M) = 2^{-N} \mathrm{Tr}(M P)$. -/
@[expose] noncomputable def pauliCoeff {N : ℕ} (M : QubitMat N) (P : PauliString N) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * (M * pauliStringOp P).trace

theorem pauliCoeff_def {N : ℕ} (M : QubitMat N) (P : PauliString N) :
    pauliCoeff M P = ((2 : ℂ) ^ N)⁻¹ * (M * pauliStringOp P).trace := rfl

/-- Additivity of Pauli-basis coefficients. -/
theorem pauliCoeff_add {N : ℕ} (M₁ M₂ : QubitMat N) (P : PauliString N) :
    pauliCoeff (M₁ + M₂) P = pauliCoeff M₁ P + pauliCoeff M₂ P := by
  simp [pauliCoeff, Matrix.add_mul, Matrix.trace_add, mul_add]

/-- Scalar homogeneity of Pauli-basis coefficients. -/
theorem pauliCoeff_smul {N : ℕ} (z : ℂ) (M : QubitMat N) (P : PauliString N) :
    pauliCoeff (z • M) P = z * pauliCoeff M P := by
  simp [pauliCoeff, Matrix.trace_smul, smul_eq_mul, mul_left_comm]

/-- Pauli-basis expansion of any $N$-qubit matrix in terms of `pauliCoeff`. -/
theorem matrix_eq_sum_pauliCoeff {N : ℕ} (M : QubitMat N) :
    M = ∑ P : PauliString N, pauliCoeff M P • pauliStringOp P := by
  conv_lhs => rw [pauli_basis_expansion M]
  rw [smul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [smul_smul, pauliCoeff]

/-- Pauli-basis expansion of the conjugate transpose `Mᴴ`. -/
theorem conjTranspose_eq_sum_pauliCoeff {N : ℕ} (M : QubitMat N) :
    Mᴴ = ∑ P : PauliString N, star (pauliCoeff M P) • pauliStringOp P := by
  conv_lhs => rw [matrix_eq_sum_pauliCoeff M]
  rw [Matrix.conjTranspose_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [Matrix.conjTranspose_smul, pauliStringOp_conjTranspose]

/-- Pauli-basis coefficient of a Pauli string `pauliStringOp A` is the Kronecker delta. -/
theorem pauliCoeff_pauliStringOp {N : ℕ} (A P : PauliString N) :
    pauliCoeff (pauliStringOp A) P = if P = A then 1 else 0 := by
  rw [pauliCoeff, trace_pauliStringOp_mul]; by_cases h : P = A
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma trace_pauli_sum_mul {N : ℕ} (c : PauliString N → ℂ) :
    ((∑ P, star (c P) • pauliStringOp P) * (∑ Q, c Q • pauliStringOp Q)).trace =
      (2 : ℂ) ^ N * ∑ P, star (c P) * c P := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun P _ ↦ ?_; rw [sum_eq_single P]
  · rw [trace_pauliStringOp_mul, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; ring
  · intro Q _ hQP; rw [trace_pauliStringOp_mul, ite_eq_right_iff.mpr (fun h ↦ (hQP h).elim)]; ring
  · intro h; exact (h (Finset.mem_univ P)).elim

/-- Parseval identity for Pauli-basis coefficients:
$\sum_P |c_P(M)|^2 = 2^{-N}\mathrm{Tr}(M^\dagger M)$. -/
theorem sum_normSq_pauliCoeff {N : ℕ} (M : QubitMat N) :
    ∑ P : PauliString N, Complex.normSq (pauliCoeff M P) =
      (((2 : ℂ) ^ N)⁻¹ * (Mᴴ * M).trace).re := by
  have htr := trace_pauli_sum_mul (pauliCoeff M)
  rw [← conjTranspose_eq_sum_pauliCoeff M, ← matrix_eq_sum_pauliCoeff M] at htr
  have hC : ((2 : ℂ) ^ N)⁻¹ * (Mᴴ * M).trace =
      ((∑ P : PauliString N, Complex.normSq (pauliCoeff M P) : ℝ) : ℂ) := by
    rw [htr, inv_mul_cancel_left₀ (pow_ne_zero N (by norm_num)), Complex.ofReal_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [mul_comm, RCLike.star_def, Complex.mul_conj]
  rw [hC, Complex.ofReal_re]

/-- Process tensor $\chi_{i,j,k,l}$ of an environment-coupled two-stage Kraus process. -/
@[expose] noncomputable def envKrausChi {N : ℕ} {ι : Type*} [Fintype ι] (A B : ι → QubitMat N)
    (i j k l : PauliString N) : ℂ :=
  ∑ α : ι, pauliCoeff (A α) i * pauliCoeff (B α) j *
    star (pauliCoeff (A α) k) * star (pauliCoeff (B α) l)

theorem envKrausChi_def {N : ℕ} {ι : Type*} [Fintype ι] (A B : ι → QubitMat N)
    (i j k l : PauliString N) :
    envKrausChi A B i j k l = ∑ α : ι, pauliCoeff (A α) i * pauliCoeff (B α) j *
      star (pauliCoeff (A α) k) * star (pauliCoeff (B α) l) := rfl

/-- Diagonal entries of `envKrausChi` are real and nonnegative sums of squared norms. -/
theorem envKrausChi_diag {N : ℕ} {ι : Type*} [Fintype ι] (A B : ι → QubitMat N)
    (i j : PauliString N) :
    envKrausChi A B i j i j = ((∑ α : ι, Complex.normSq (pauliCoeff (A α) i) *
      Complex.normSq (pauliCoeff (B α) j) : ℝ) : ℂ) := by
  rw [envKrausChi, Complex.ofReal_sum]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.mul_conj]
  simp only [RCLike.star_def]; ring

private lemma twoStage_expand_pauli_sum {N : ℕ} (cA₁ cB₁ cA₂ cB₂ : PauliString N → ℂ)
    (U ρ : QubitMat N) :
    (∑ j, cB₁ j • pauliStringOp j) * U * ((∑ i, cA₁ i • pauliStringOp i) * ρ *
        (∑ k, cA₂ k • pauliStringOp k)) * Uᴴ * (∑ l, cB₂ l • pauliStringOp l) =
      ∑ i, ∑ j, ∑ k, ∑ l, (cA₁ i * cB₁ j * cA₂ k * cB₂ l) •
        (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ *
          pauliStringOp l) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_sum, smul_smul]
  rw [sum_comm]; conv_lhs => arg 2; ext k; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]; conv_lhs => arg 2; ext l; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ congrArg (· • _) (by ring)

/-- Exact equivalence between `twoStagePauliProcess (envKrausChi A B)` and the two-stage
environment-coupled Kraus action $\sum_\alpha B_\alpha U A_\alpha \rho A_\alpha^\dagger U^\dagger
B_\alpha^\dagger$. -/
theorem twoStagePauliProcess_envKrausChi_eq {N : ℕ} {ι : Type*} [Fintype ι]
    (A B : ι → QubitMat N) (U ρ : QubitMat N) :
    twoStagePauliProcess (envKrausChi A B) U ρ =
      ∑ α : ι, B α * U * (A α * ρ * (A α)ᴴ) * Uᴴ * (B α)ᴴ := by
  have hα (α : ι) : B α * U * (A α * ρ * (A α)ᴴ) * Uᴴ * (B α)ᴴ =
      ∑ i, ∑ j, ∑ k, ∑ l, (pauliCoeff (A α) i * pauliCoeff (B α) j *
        star (pauliCoeff (A α) k) * star (pauliCoeff (B α) l)) •
        (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ * pauliStringOp l) := by
    have h := twoStage_expand_pauli_sum (pauliCoeff (A α)) (pauliCoeff (B α))
      (fun k ↦ star (pauliCoeff (A α) k)) (fun l ↦ star (pauliCoeff (B α) l)) U ρ
    rwa [← matrix_eq_sum_pauliCoeff (A α), ← conjTranspose_eq_sum_pauliCoeff (A α),
      ← matrix_eq_sum_pauliCoeff (B α), ← conjTranspose_eq_sum_pauliCoeff (B α)] at h
  simp_rw [hα]; rw [twoStagePauliProcess_apply, sum_comm4]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ by rw [← sum_smul]; rfl

/-- System-block submatrix $M_{(\cdot, e_1), (\cdot, e_2)}$ of a joint matrix `M`. -/
@[expose] def sysBlock {N : ℕ} {E : Type*} (M : JointMat N E) (e₁ e₂ : E) : QubitMat N :=
  Matrix.of fun s₁ s₂ ↦ M (s₁, e₁) (s₂, e₂)

@[simp, grind =] theorem sysBlock_apply {N : ℕ} {E : Type*} (M : JointMat N E) (e₁ e₂ : E)
    (s₁ s₂ : Fin N → Fin 2) : sysBlock M e₁ e₂ s₁ s₂ = M (s₁, e₁) (s₂, e₂) := rfl

/-- Conjugate transpose of $M \otimes I_E$ equals $M^\dagger \otimes I_E$. -/
theorem kronecker_one_conjTranspose {N : ℕ} {E : Type*} [DecidableEq E] (M : QubitMat N) :
    (M ⊗ₖ (1 : Matrix E E ℂ))ᴴ = Mᴴ ⊗ₖ (1 : Matrix E E ℂ) := by
  ext ⟨s₁, e₁⟩ ⟨s₂, e₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  by_cases h : e₁ = e₂ <;> simp [h, eq_comm]

/-- Hilbert-Schmidt inner product of two $N$-qubit matrices in Pauli coefficients. -/
theorem sum_pauliCoeff_mul_star {N : ℕ} (X Y : QubitMat N) :
    ∑ P : PauliString N, pauliCoeff X P * star (pauliCoeff Y P) =
      ((2 : ℂ) ^ N)⁻¹ * (Yᴴ * X).trace := by
  have h : (Yᴴ * X).trace = (2 : ℂ) ^ N *
      ∑ P : PauliString N, pauliCoeff X P * star (pauliCoeff Y P) := by
    conv_lhs => rw [conjTranspose_eq_sum_pauliCoeff Y, matrix_eq_sum_pauliCoeff X]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun P _ ↦ ?_; rw [sum_eq_single P]
    · rw [trace_pauliStringOp_mul, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; ring
    · intro Q _ hQP
      rw [trace_pauliStringOp_mul, ite_eq_right_iff.mpr (fun h ↦ (hQP h).elim)]; ring
    · intro h; exact (h (Finset.mem_univ P)).elim
  rw [h, inv_mul_cancel_left₀ (pow_ne_zero N (by norm_num))]

/-- Entrywise orthogonality of the $N$-qubit Pauli basis:
$2^{-N} \sum_Q (P_Q)_{a,c} (P_Q)_{d',b'} = \delta_{d', c} \delta_{b', a}$. -/
theorem pauli_basis_hortho {N : ℕ} (a c d' b' : Fin N → Fin 2) :
    ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N, pauliStringOp Q a c * pauliStringOp Q d' b' =
      if d' = c ∧ b' = a then 1 else 0 := by
  have hexp : Matrix.single c a (1 : ℂ) =
      ((2 : ℂ) ^ N)⁻¹ • ∑ Q : PauliString N, pauliStringOp Q a c • pauliStringOp Q := by
    conv_lhs => rw [pauli_basis_expansion (Matrix.single c a (1 : ℂ))]
    congr 1; refine sum_congr rfl fun Q _ ↦ ?_; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [sum_eq_single c (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm]) (by simp),
      sum_eq_single a (fun _ _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, eq_comm] using
    congr_fun₂ hexp d' b'

private lemma pauliCoeff_single_conj {N : ℕ} (M₁ M₂ : QubitMat N) (i k : PauliString N) :
    ((4 : ℂ) ^ N)⁻¹ * ∑ a : Fin N → Fin 2, ∑ b : Fin N → Fin 2,
        ((pauliStringOp i * (M₁ * Matrix.single a b (1 : ℂ) * M₂ᴴ) * pauliStringOp k) :
          QubitMat N) a b =
      pauliCoeff M₁ i * star (pauliCoeff M₂ k) := by
  have hsingle (a b s₁ s₂ : Fin N → Fin 2) :
      (M₁ * Matrix.single a b (1 : ℂ) * M₂ᴴ) s₁ s₂ = M₁ s₁ a * star (M₂ s₂ b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Finset.sum_mul]
    rw [sum_eq_single b (fun _ _ hzb ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hzb.symm])
        (by simp), sum_eq_single a (fun _ _ hya ↦ by simp [hya.symm]) (by simp)]; simp
  have hterm (a b : Fin N → Fin 2) :
      ((pauliStringOp i * (M₁ * Matrix.single a b (1 : ℂ) * M₂ᴴ) * pauliStringOp k) :
        QubitMat N) a b =
        (∑ s₁, M₁ s₁ a * pauliStringOp i a s₁) *
          (∑ s₂, star (M₂ s₂ b) * pauliStringOp k s₂ b) := by
    simp only [Matrix.mul_apply, hsingle, Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h4 : ((4 : ℂ) ^ N)⁻¹ = ((2 : ℂ) ^ N)⁻¹ * ((2 : ℂ) ^ N)⁻¹ := by
    rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow, mul_inv]
  have hF1 : ∑ a, ∑ s₁, M₁ s₁ a * pauliStringOp i a s₁ = (M₁ * pauliStringOp i).trace := by
    rw [sum_comm]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hF2 : ∑ b, ∑ s₂, star (M₂ s₂ b) * pauliStringOp k s₂ b =
      star (M₂ * pauliStringOp k).trace := by
    have hk (s₂ b : Fin N → Fin 2) : pauliStringOp k s₂ b = star (pauliStringOp k b s₂) := by
      simpa [Matrix.conjTranspose_apply] using congr_fun₂ (pauliStringOp_conjTranspose k).symm s₂ b
    rw [sum_comm]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_sum,
      star_mul']
    exact sum_congr rfl fun s₂ _ ↦ sum_congr rfl fun b _ ↦ by rw [hk s₂ b]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hF1, hF2, h4, pauliCoeff, star_mul']
  rw [show star ((2 : ℂ) ^ N)⁻¹ = ((2 : ℂ) ^ N)⁻¹ by
    rw [show ((2 : ℂ) ^ N)⁻¹ = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) by push_cast; rfl, RCLike.star_def,
      Complex.conj_ofReal]]; ring

/-- Left environment slice $s', s \mapsto A_{(s', e), s}$ of a joint Kraus operator `A`. -/
@[expose] def leftKrausSlice {N : ℕ} {E : Type*}
    (A : Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ) (e : E) : QubitMat N :=
  Matrix.of fun s' s ↦ A (s', e) s

@[simp, grind =] theorem leftKrausSlice_apply {N : ℕ} {E : Type*}
    (A : Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ) (e : E) (s' s : Fin N → Fin 2) :
    leftKrausSlice A e s' s = A (s', e) s := rfl

/-- Right environment slice $s', s \mapsto B_{s', (s, e)}$ of a joint Kraus operator `B`. -/
@[expose] def rightKrausSlice {N : ℕ} {E : Type*}
    (B : Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) (e : E) : QubitMat N :=
  Matrix.of fun s' s ↦ B s' (s, e)

@[simp, grind =] theorem rightKrausSlice_apply {N : ℕ} {E : Type*}
    (B : Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) (e : E) (s' s : Fin N → Fin 2) :
    rightKrausSlice B e s' s = B s' (s, e) := rfl

/-- Process tensor $\chi_{i,j,k,l}$ of arbitrary finite bipartite two-stage Kraus collections
$A : \iota_1 \to \mathrm{Mat}_{S \times E, S}$, $B : \iota_2 \to \mathrm{Mat}_{S, S \times E}$. -/
@[expose] noncomputable def bipartiteKrausChi {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [Fintype ι₁]
    [Fintype ι₂] (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (i j k l : PauliString N) : ℂ :=
  ∑ a : ι₁, ∑ b : ι₂,
    (∑ e₁ : E, pauliCoeff (leftKrausSlice (A a) e₁) i *
      pauliCoeff (rightKrausSlice (B b) e₁) j) *
    star (∑ e₂ : E, pauliCoeff (leftKrausSlice (A a) e₂) k *
      pauliCoeff (rightKrausSlice (B b) e₂) l)

theorem bipartiteKrausChi_def {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (i j k l : PauliString N) :
    bipartiteKrausChi A B i j k l = ∑ a : ι₁, ∑ b : ι₂,
      (∑ e₁ : E, pauliCoeff (leftKrausSlice (A a) e₁) i *
        pauliCoeff (rightKrausSlice (B b) e₁) j) *
      star (∑ e₂ : E, pauliCoeff (leftKrausSlice (A a) e₂) k *
        pauliCoeff (rightKrausSlice (B b) e₂) l) := rfl

/-- Exact equivalence between `twoStagePauliProcess (bipartiteKrausChi A B)` and the bipartite
two-stage Kraus action. -/
theorem twoStagePauliProcess_bipartiteKrausChi_eq {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E]
    [DecidableEq E] [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) (U ρ : QubitMat N) :
    twoStagePauliProcess (bipartiteKrausChi A B) U ρ = ∑ a : ι₁, ∑ b : ι₂,
      B b * ((U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ) * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        (B b)ᴴ := by
  have hmul (a : ι₁) (b : ι₂) :
      B b * ((U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ) * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
          (B b)ᴴ =
        ∑ e₁ : E, ∑ e₂ : E, rightKrausSlice (B b) e₁ * U *
          (leftKrausSlice (A a) e₁ * ρ * (leftKrausSlice (A a) e₂)ᴴ) * Uᴴ *
          (rightKrausSlice (B b) e₂)ᴴ := by
    have hmid (s₁ s₂ : Fin N → Fin 2) (e₁ e₂ : E) :
        ((U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ) * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ)
            (s₁, e₁) (s₂, e₂) =
          (U * (leftKrausSlice (A a) e₁ * ρ * (leftKrausSlice (A a) e₂)ᴴ) * Uᴴ) s₁ s₂ := by
      have hAblock (x₂ x : Fin N → Fin 2) :
          (A a * ρ * (A a)ᴴ) (x₂, e₁) (x, e₂) =
            (leftKrausSlice (A a) e₁ * ρ * (leftKrausSlice (A a) e₂)ᴴ) x₂ x := by
        simp [Matrix.mul_apply, leftKrausSlice]
      rw [kronecker_one_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      have hcol (x : Fin N → Fin 2) :
          (∑ x₁ : E, if x₁ = e₂ then
            ((U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ)) (s₁, e₁) (x, x₁) * Uᴴ x s₂
            else 0) =
          ((U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ)) (s₁, e₁) (x, e₂) * Uᴴ x s₂ :=
        (sum_eq_single e₂ (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
            (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
      have hrow (x : Fin N → Fin 2) :
          ((U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ)) (s₁, e₁) (x, e₂) =
            ∑ x₂ : Fin N → Fin 2, U s₁ x₂ * (A a * ρ * (A a)ᴴ) (x₂, e₁) (x, e₂) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul]
        refine sum_congr rfl fun x₂ _ ↦ ?_
        exact (sum_eq_single e₁ (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h'.symm).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
            (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
      simp_rw [hcol, hrow, hAblock]
      conv_rhs => rw [Matrix.mul_apply]; arg 2; ext x; rw [Matrix.mul_apply]
    ext s'₁ s'₂
    let M : JointMat N E :=
      (U ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ * (A a)ᴴ) * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ
    have hL : (B b * M * (B b)ᴴ) s'₁ s'₂ =
        ∑ e₁ : E, ∑ e₂ : E, ∑ s₂ : Fin N → Fin 2, ∑ s₁ : Fin N → Fin 2,
          B b s'₁ (s₁, e₁) * M (s₁, e₁) (s₂, e₂) * star (B b s'₂ (s₂, e₂)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
      have hmidL : (∑ e₂ : E, ∑ s₂ : Fin N → Fin 2,
            (B b * M) s'₁ (s₂, e₂) * (B b)ᴴ (s₂, e₂) s'₂) =
          ∑ e₂ : E, ∑ e₁ : E, ∑ s₂ : Fin N → Fin 2, ∑ s₁ : Fin N → Fin 2,
            B b s'₁ (s₁, e₁) * M (s₁, e₁) (s₂, e₂) * star (B b s'₂ (s₂, e₂)) := by
        refine sum_congr rfl fun e₂ _ ↦ ?_
        have hs₂ (s₂ : Fin N → Fin 2) :
            (B b * M) s'₁ (s₂, e₂) * (B b)ᴴ (s₂, e₂) s'₂ =
              ∑ e₁ : E, ∑ s₁ : Fin N → Fin 2,
                B b s'₁ (s₁, e₁) * M (s₁, e₁) (s₂, e₂) * star (B b s'₂ (s₂, e₂)) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, sum_comm]
          exact sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
        simp_rw [hs₂]; exact sum_comm
      exact hmidL.trans sum_comm
    change (B b * M * (B b)ᴴ) s'₁ s'₂ = _
    rw [hL, Matrix.sum_apply]; simp_rw [Matrix.sum_apply]
    refine sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
    simp_rw [M, hmid]
    have hassoc : rightKrausSlice (B b) e₁ * U *
          (leftKrausSlice (A a) e₁ * ρ * (leftKrausSlice (A a) e₂)ᴴ) * Uᴴ =
        rightKrausSlice (B b) e₁ *
          (U * (leftKrausSlice (A a) e₁ * ρ * (leftKrausSlice (A a) e₂)ᴴ) * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    conv_rhs =>
      rw [hassoc, Matrix.mul_apply]; arg 2; ext s₂
      rw [Matrix.mul_apply, Finset.sum_mul]
      simp only [rightKrausSlice, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hterm (a : ι₁) (b : ι₂) (e₁ e₂ : E) :
      rightKrausSlice (B b) e₁ * U * (leftKrausSlice (A a) e₁ * ρ * (leftKrausSlice (A a) e₂)ᴴ) *
          Uᴴ * (rightKrausSlice (B b) e₂)ᴴ =
        ∑ i, ∑ j, ∑ k, ∑ l, (pauliCoeff (leftKrausSlice (A a) e₁) i *
          pauliCoeff (rightKrausSlice (B b) e₁) j * star (pauliCoeff (leftKrausSlice (A a) e₂) k) *
          star (pauliCoeff (rightKrausSlice (B b) e₂) l)) •
          (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ *
            pauliStringOp l) := by
    have h' := twoStage_expand_pauli_sum (pauliCoeff (leftKrausSlice (A a) e₁))
      (pauliCoeff (rightKrausSlice (B b) e₁))
        (fun k ↦ star (pauliCoeff (leftKrausSlice (A a) e₂) k))
      (fun l ↦ star (pauliCoeff (rightKrausSlice (B b) e₂) l)) U ρ
    rwa [← matrix_eq_sum_pauliCoeff (leftKrausSlice (A a) e₁),
      ← conjTranspose_eq_sum_pauliCoeff (leftKrausSlice (A a) e₂),
      ← matrix_eq_sum_pauliCoeff (rightKrausSlice (B b) e₁),
      ← conjTranspose_eq_sum_pauliCoeff (rightKrausSlice (B b) e₂)] at h'
  simp_rw [hmul, hterm]; rw [twoStagePauliProcess_apply]
  have hf (a : ι₁) (b : ι₂) :
      (∑ e₁ : E, ∑ e₂ : E, ∑ i : PauliString N, ∑ j : PauliString N,
          ∑ k : PauliString N, ∑ l : PauliString N,
          (pauliCoeff (leftKrausSlice (A a) e₁) i * pauliCoeff (rightKrausSlice (B b) e₁) j *
            star (pauliCoeff (leftKrausSlice (A a) e₂) k) *
            star (pauliCoeff (rightKrausSlice (B b) e₂) l)) •
            (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ *
              pauliStringOp l)) =
        ∑ i, ∑ j, ∑ k, ∑ l,
        ((∑ e₁ : E, pauliCoeff (leftKrausSlice (A a) e₁) i *
            pauliCoeff (rightKrausSlice (B b) e₁) j) *
          star (∑ e₂ : E, pauliCoeff (leftKrausSlice (A a) e₂) k *
            pauliCoeff (rightKrausSlice (B b) e₂) l)) •
        (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp k) * Uᴴ *
          pauliStringOp l) := by
    simp_rw [sum_comm4]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
      sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp_rw [← sum_smul]; congr 1
    rw [star_sum, Finset.sum_mul]; refine sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine sum_congr rfl fun e₂ _ ↦ ?_; rw [star_mul']; ring
  simp_rw [hf, sum_comm4]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
    sum_congr rfl fun _ _ ↦ by simp_rw [← sum_smul]; exact congrArg (· • _) rfl

/-- Reality, nonnegativity, and normalization $\sum_{i,j} \mathrm{Re}(\chi_{ijij}) = 1$ for
arbitrary finite bipartite two-stage Kraus collections with $\sum_a A_a^\dagger A_a = 1$ and
$\sum_b B_b^\dagger B_b = 1$. -/
theorem chi_diag_nonneg_and_sum_one_of_envKraus {N : ℕ} {E ι₁ ι₂ : Type*}
    [Fintype E] [DecidableEq E] [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (hA : ∑ a : ι₁, (A a)ᴴ * A a = 1) (hB : ∑ b : ι₂, (B b)ᴴ * B b = 1) :
    let χ := bipartiteKrausChi A B
    (∀ i j, (χ i j i j).im = 0) ∧ (∀ i j, 0 ≤ (χ i j i j).re) ∧
    ∑ i : PauliString N, ∑ j : PauliString N, (χ i j i j).re = 1 := by
  intro χ
  have hdiag (i j : PauliString N) : χ i j i j =
      ((∑ a : ι₁, ∑ b : ι₂, Complex.normSq (∑ e : E, pauliCoeff (leftKrausSlice (A a) e) i *
        pauliCoeff (rightKrausSlice (B b) e) j) : ℝ) : ℂ) := by
    dsimp only [χ, bipartiteKrausChi]; rw [Complex.ofReal_sum]
    refine sum_congr rfl fun a _ ↦ ?_; rw [Complex.ofReal_sum]
    exact sum_congr rfl fun b _ ↦ by rw [← Complex.mul_conj]; simp only [RCLike.star_def]
  refine ⟨fun i j ↦ by rw [hdiag, Complex.ofReal_im], fun i j ↦ by
      rw [hdiag, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _, ?_⟩
  have hterm (a : ι₁) (b : ι₂) (i j : PauliString N) :
      (∑ e₁, pauliCoeff (leftKrausSlice (A a) e₁) i * pauliCoeff (rightKrausSlice (B b) e₁) j) *
        star (∑ e₂, pauliCoeff (leftKrausSlice (A a) e₂) i *
          pauliCoeff (rightKrausSlice (B b) e₂) j) =
      ∑ e₁ : E, ∑ e₂ : E, (pauliCoeff (leftKrausSlice (A a) e₁) i *
        star (pauliCoeff (leftKrausSlice (A a) e₂) i)) *
        (pauliCoeff (rightKrausSlice (B b) e₁) j *
          star (pauliCoeff (rightKrausSlice (B b) e₂) j)) := by
    rw [star_sum, Finset.sum_mul]; refine sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]; exact sum_congr rfl fun e₂ _ ↦ by rw [star_mul']; ring
  have hb_sum (e₁ e₂ : E) : ∑ b : ι₂, ∑ j : PauliString N, pauliCoeff (rightKrausSlice (B b) e₁) j *
      star (pauliCoeff (rightKrausSlice (B b) e₂) j) = if e₁ = e₂ then 1 else 0 := by
    simp_rw [sum_pauliCoeff_mul_star, ← Finset.mul_sum, ← Matrix.trace_sum]
    have hmat : (∑ b : ι₂, (rightKrausSlice (B b) e₂)ᴴ * rightKrausSlice (B b) e₁) =
        if e₁ = e₂ then (1 : QubitMat N) else 0 := by
      ext s₂ s₁
      have hc : (∑ b : ι₂, (rightKrausSlice (B b) e₂)ᴴ * rightKrausSlice (B b) e₁) s₂ s₁ =
          (∑ b : ι₂, (B b)ᴴ * B b) (s₂, e₂) (s₁, e₁) := by
        simp [Matrix.mul_apply, rightKrausSlice]
      rw [hc, hB, Matrix.one_apply]
      by_cases he : e₁ = e₂
      · subst he; by_cases hs : s₂ = s₁
        · subst hs; simp
        · simp [hs]
      · simp [he, Ne.symm he]
    rw [hmat]; split_ifs
    · rw [trace_one_qubit, inv_mul_cancel₀ (pow_ne_zero N (by norm_num))]
    · simp
  have ha_sum : ∑ a : ι₁, ∑ i : PauliString N, ∑ e₁ : E,
      pauliCoeff (leftKrausSlice (A a) e₁) i * star (pauliCoeff (leftKrausSlice (A a) e₁) i) =
      1 := by
    have hsw (a : ι₁) : (∑ i, ∑ e₁, pauliCoeff (leftKrausSlice (A a) e₁) i *
        star (pauliCoeff (leftKrausSlice (A a) e₁) i)) =
        ∑ e₁, ∑ i, pauliCoeff (leftKrausSlice (A a) e₁) i *
          star (pauliCoeff (leftKrausSlice (A a) e₁) i) := sum_comm
    simp_rw [hsw, sum_pauliCoeff_mul_star, ← Finset.mul_sum, ← Matrix.trace_sum]
    have htr : (∑ a : ι₁, ∑ e : E, (leftKrausSlice (A a) e)ᴴ * leftKrausSlice (A a) e).trace =
        (∑ a : ι₁, (A a)ᴴ * A a).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type, leftKrausSlice, Matrix.of_apply]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
    rw [htr, hA, trace_one_qubit, inv_mul_cancel₀ (pow_ne_zero N (by norm_num))]
  have hC : ((∑ i : PauliString N, ∑ j : PauliString N, (χ i j i j).re : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_sum]
    rw [show (∑ i, ∑ j, ((χ i j i j).re : ℂ)) = ∑ i, ∑ j, χ i j i j from
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
        Complex.ext rfl (hdiag i j ▸ Complex.ofReal_im _).symm]
    dsimp only [χ, bipartiteKrausChi]; simp_rw [hterm]
    calc (∑ i, ∑ j, ∑ a, ∑ b, ∑ e₁, ∑ e₂, _)
        = ∑ a : ι₁, ∑ i : PauliString N, ∑ e₁ : E, ∑ e₂ : E,
            (pauliCoeff (leftKrausSlice (A a) e₁) i *
              star (pauliCoeff (leftKrausSlice (A a) e₂) i)) *
            (∑ b : ι₂, ∑ j : PauliString N, pauliCoeff (rightKrausSlice (B b) e₁) j *
              star (pauliCoeff (rightKrausSlice (B b) e₂) j)) := by
          rw [sum_comm]; conv_lhs => arg 2; ext j; rw [sum_comm]
          rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
          rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_comm]; conv_lhs => arg 2; ext b; rw [sum_comm]
          rw [sum_comm]; refine sum_congr rfl fun e₁ _ ↦ ?_
          conv_lhs => arg 2; ext b; rw [sum_comm]
          rw [sum_comm]; refine sum_congr rfl fun e₂ _ ↦ ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
      _ = 1 := by
          simp_rw [hb_sum, mul_ite, mul_one, mul_zero]
          simp_rw [fun (a : ι₁) (i : PauliString N) (e₁ : E) ↦
            show (∑ e₂ : E, if e₁ = e₂ then pauliCoeff (leftKrausSlice (A a) e₁) i *
              star (pauliCoeff (leftKrausSlice (A a) e₂) i) else 0) =
              pauliCoeff (leftKrausSlice (A a) e₁) i *
                star (pauliCoeff (leftKrausSlice (A a) e₁) i) from
              (sum_eq_single e₁ (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h'.symm).elim)
                (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
                  (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)]
          exact ha_sum
  exact Complex.ofReal_injective (by simpa using hC)

/-- Two-stage instrument process tensor for `A : ι₁ → QubitMat N` and conditional
`B : ι₁ → ι₂ → QubitMat N`. -/
@[expose] noncomputable def envInstrumentChi {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → QubitMat N) (B : ι₁ → ι₂ → QubitMat N) (i j k l : PauliString N) : ℂ :=
  ∑ a : ι₁, ∑ b : ι₂, pauliCoeff (A a) i * pauliCoeff (B a b) j *
    star (pauliCoeff (A a) k) * star (pauliCoeff (B a b) l)

theorem envInstrumentChi_def {N : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : ι₁ → QubitMat N) (B : ι₁ → ι₂ → QubitMat N) (i j k l : PauliString N) :
    envInstrumentChi A B i j k l = ∑ a : ι₁, ∑ b : ι₂, pauliCoeff (A a) i *
      pauliCoeff (B a b) j * star (pauliCoeff (A a) k) * star (pauliCoeff (B a b) l) := rfl

/-- Reality, nonnegativity, and normalization $\sum_{i,j} \mathrm{Re}(\chi_{ijij}) = 1$ for
`envInstrumentChi`. -/
theorem chi_diag_nonneg_and_sum_one_of_envInstrument {N : ℕ} {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (A : ι₁ → QubitMat N) (B : ι₁ → ι₂ → QubitMat N)
    (hA : ∑ a : ι₁, (A a)ᴴ * A a = 1) (hB : ∀ a : ι₁, ∑ b : ι₂, (B a b)ᴴ * B a b = 1) :
    let χ := envInstrumentChi A B
    (∀ i j, (χ i j i j).im = 0) ∧ (∀ i j, 0 ≤ (χ i j i j).re) ∧
    ∑ i : PauliString N, ∑ j : PauliString N, (χ i j i j).re = 1 := by
  intro χ
  have hdiag (i j : PauliString N) : χ i j i j = ((∑ a : ι₁, ∑ b : ι₂,
      Complex.normSq (pauliCoeff (A a) i) * Complex.normSq (pauliCoeff (B a b) j) : ℝ) : ℂ) := by
    dsimp only [χ, envInstrumentChi]; rw [Complex.ofReal_sum]; refine sum_congr rfl fun a _ ↦ ?_
    rw [Complex.ofReal_sum]; refine sum_congr rfl fun b _ ↦ ?_
    rw [Complex.ofReal_mul, ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [RCLike.star_def]; ring
  refine ⟨fun i j ↦ by rw [hdiag, Complex.ofReal_im], fun i j ↦ by
      rw [hdiag, Complex.ofReal_re]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), ?_⟩
  have hBsum (a : ι₁) : ∑ b : ι₂, ∑ j : PauliString N, Complex.normSq (pauliCoeff (B a b) j) =
    1 := by
    simp_rw [sum_normSq_pauliCoeff]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← Matrix.trace_sum, hB a, trace_one_qubit,
      inv_mul_cancel₀ (pow_ne_zero N (by norm_num)), Complex.one_re]
  have hAsum : ∑ a : ι₁, ∑ i : PauliString N, Complex.normSq (pauliCoeff (A a) i) = 1 := by
    simp_rw [sum_normSq_pauliCoeff]
    rw [← Complex.re_sum, ← Finset.mul_sum, ← Matrix.trace_sum, hA, trace_one_qubit,
      inv_mul_cancel₀ (pow_ne_zero N (by norm_num)), Complex.one_re]
  simp_rw [hdiag, Complex.ofReal_re]
  rw [sum_comm]; conv_lhs => arg 2; ext j; rw [sum_comm]
  rw [sum_comm]; conv_lhs => arg 2; ext a; rw [sum_comm]
  simp_rw [fun (a : ι₁) (i : PauliString N) ↦ show (∑ j : PauliString N, ∑ b : ι₂,
      Complex.normSq (pauliCoeff (A a) i) * Complex.normSq (pauliCoeff (B a b) j)) =
      Complex.normSq (pauliCoeff (A a) i) *
        ∑ b : ι₂, ∑ j : PauliString N, Complex.normSq (pauliCoeff (B a b) j) by
      simp_rw [Finset.mul_sum]; exact sum_comm, hBsum, mul_one]; exact hAsum

/-- Process tensor $\chi_{i,j,k,l}$ of an arbitrary bipartite two-stage linear process
$\Psi_1 : \mathrm{Mat}_S \to \mathrm{Mat}_{S \times E}$,
$\Psi_2 : \mathrm{Mat}_{S \times E} \to \mathrm{Mat}_S$. -/
@[expose] noncomputable def bipartiteProcessChi {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Ψ₁ : QubitMat N →ₗ[ℂ] JointMat N E) (Ψ₂ : JointMat N E →ₗ[ℂ] QubitMat N)
    (i j k l : PauliString N) : ℂ :=
  ∑ e₁ : E, ∑ e₂ : E,
    (((4 : ℂ) ^ N)⁻¹ * ∑ a : Fin N → Fin 2, ∑ b : Fin N → Fin 2,
      (pauliStringOp i * sysBlock (Ψ₁ (Matrix.single a b 1)) e₁ e₂ * pauliStringOp k) a b) *
    (((4 : ℂ) ^ N)⁻¹ * ∑ c : Fin N → Fin 2, ∑ d : Fin N → Fin 2,
      (pauliStringOp j * Ψ₂ (Matrix.single c d 1 ⊗ₖ Matrix.single e₁ e₂ 1) *
        pauliStringOp l) c d)

theorem bipartiteProcessChi_def {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Ψ₁ : QubitMat N →ₗ[ℂ] JointMat N E) (Ψ₂ : JointMat N E →ₗ[ℂ] QubitMat N)
    (i j k l : PauliString N) :
    bipartiteProcessChi Ψ₁ Ψ₂ i j k l = ∑ e₁ : E, ∑ e₂ : E,
      (((4 : ℂ) ^ N)⁻¹ * ∑ a : Fin N → Fin 2, ∑ b : Fin N → Fin 2,
        (pauliStringOp i * sysBlock (Ψ₁ (Matrix.single a b 1)) e₁ e₂ * pauliStringOp k) a b) *
      (((4 : ℂ) ^ N)⁻¹ * ∑ c : Fin N → Fin 2, ∑ d : Fin N → Fin 2,
        (pauliStringOp j * Ψ₂ (Matrix.single c d 1 ⊗ₖ Matrix.single e₁ e₂ 1) *
          pauliStringOp l) c d) := rfl

private lemma bipartiteProcessChi_eq_kraus {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (Ψ₁ : QubitMat N →ₗ[ℂ] JointMat N E)
    (Ψ₂ : JointMat N E →ₗ[ℂ] QubitMat N)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (hK₁ : ∀ X, Ψ₁ X = ∑ a, A a * X * (A a)ᴴ) (hK₂ : ∀ Y, Ψ₂ Y = ∑ b, B b * Y * (B b)ᴴ) :
    bipartiteProcessChi Ψ₁ Ψ₂ = bipartiteKrausChi A B := by
  funext i j k l; simp only [bipartiteProcessChi, bipartiteKrausChi]
  have h1 (e₁ e₂ : E) : ((4 : ℂ) ^ N)⁻¹ * ∑ a, ∑ b, (pauliStringOp i *
        sysBlock (Ψ₁ (Matrix.single a b 1)) e₁ e₂ * pauliStringOp k) a b =
      ∑ α, pauliCoeff (leftKrausSlice (A α) e₁) i * star (pauliCoeff (leftKrausSlice (A α) e₂) k)
        := by
    have hs (a b : Fin N → Fin 2) : sysBlock (Ψ₁ (Matrix.single a b 1)) e₁ e₂ =
        ∑ α, leftKrausSlice (A α) e₁ * Matrix.single a b 1 * (leftKrausSlice (A α) e₂)ᴴ := by
      rw [hK₁]; ext s₁ s₂; simp [sysBlock, Matrix.mul_apply, leftKrausSlice, Finset.sum_mul]
    simp_rw [hs, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    conv_lhs => arg 2; arg 2; ext a; rw [sum_comm]
    rw [sum_comm, Finset.mul_sum]; exact sum_congr rfl fun α _ ↦ pauliCoeff_single_conj _ _ i k
  have h2 (e₁ e₂ : E) : ((4 : ℂ) ^ N)⁻¹ * ∑ c, ∑ d, (pauliStringOp j *
        Ψ₂ (Matrix.single c d 1 ⊗ₖ Matrix.single e₁ e₂ 1) * pauliStringOp l) c d =
      ∑ β, pauliCoeff (rightKrausSlice (B β) e₁) j * star (pauliCoeff (rightKrausSlice (B β) e₂) l)
        := by
    have hs (c d : Fin N → Fin 2) : Ψ₂ (Matrix.single c d 1 ⊗ₖ Matrix.single e₁ e₂ 1) =
        ∑ β, rightKrausSlice (B β) e₁ * Matrix.single c d 1 * (rightKrausSlice (B β) e₂)ᴴ := by
      rw [hK₂]; ext s'₁ s'₂; simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
        rightKrausSlice, Matrix.of_apply]
      refine sum_congr rfl fun β _ ↦ ?_
      have hrow (x : Fin N → Fin 2) :
          (∑ x₁ : E, (∑ x₂ : Fin N → Fin 2, ∑ x₃ : E, B β s'₁ (x₂, x₃) *
              ((if c = x₂ ∧ d = x then 1 else 0) * (if e₁ = x₃ ∧ e₂ = x₁ then 1 else 0))) *
            star (B β s'₂ (x, x₁))) =
          (∑ x₂ : Fin N → Fin 2, ∑ x₃ : E, B β s'₁ (x₂, x₃) *
              ((if c = x₂ ∧ d = x then 1 else 0) * (if e₁ = x₃ ∧ e₂ = e₂ then 1 else 0))) *
            star (B β s'₂ (x, e₂)) :=
        sum_eq_single e₂ (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)
      simp_rw [hrow]
      refine sum_congr rfl fun s₁ _ ↦ congrArg (· * star (B β s'₂ (s₁, e₂))) ?_
      refine sum_congr rfl fun s₂ _ ↦ ?_
      exact (sum_eq_single e₁ (fun _ _ h ↦ by simp [h.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    simp_rw [hs, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    conv_lhs => arg 2; arg 2; ext c; rw [sum_comm]
    rw [sum_comm, Finset.mul_sum]; exact sum_congr rfl fun β _ ↦ pauliCoeff_single_conj _ _ j l
  simp_rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext e₁; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
  conv_lhs => arg 2; ext e₁; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun β _ ↦ ?_
  simp_rw [star_sum, Finset.mul_sum]
  refine sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
  rw [star_mul']; ring

/-- Exact representation of any bipartite CP two-stage process $\Psi_2 \circ (\mathrm{Ad}_U \otimes
\mathrm{Id}_E) \circ \Psi_1$ via `twoStagePauliProcess (bipartiteProcessChi Ψ₁ Ψ₂) U`. -/
theorem twoStagePauliProcess_bipartite_eq {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Ψ₁ : QubitMat N →ₗ[ℂ] JointMat N E) (Ψ₂ : JointMat N E →ₗ[ℂ] QubitMat N)
    (hΨ₁ : IsCPMap Ψ₁) (hΨ₂ : IsCPMap Ψ₂) (U ρ : QubitMat N) :
    twoStagePauliProcess (bipartiteProcessChi Ψ₁ Ψ₂) U ρ =
      Ψ₂ ((U ⊗ₖ (1 : Matrix E E ℂ)) * Ψ₁ ρ * (U ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
  obtain ⟨A, hK₁⟩ := QuantumInformation.isCPMap_iff_exists_kraus.mp hΨ₁
  obtain ⟨B, hK₂⟩ := QuantumInformation.isCPMap_iff_exists_kraus.mp hΨ₂
  rw [bipartiteProcessChi_eq_kraus Ψ₁ Ψ₂ A B hK₁ hK₂, twoStagePauliProcess_bipartiteKrausChi_eq]
  simp only [hK₁, hK₂, Matrix.mul_sum, Matrix.sum_mul]; rw [sum_comm]

/-- Reality, nonnegativity, and normalization $\sum_{i,j} \mathrm{Re}(\chi_{ijij}) = 1$ for any
general bipartite CPTP two-stage process $\Psi_1 : S \to S \times E$, $\Psi_2 : S \times E \to S$.
-/
theorem chi_diag_nonneg_and_sum_one_of_bipartite {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Ψ₁ : QubitMat N →ₗ[ℂ] JointMat N E) (Ψ₂ : JointMat N E →ₗ[ℂ] QubitMat N)
    (hΨ₁ : IsQuantumChannel Ψ₁) (hΨ₂ : IsQuantumChannel Ψ₂) :
    let χ := bipartiteProcessChi Ψ₁ Ψ₂
    (∀ i j, (χ i j i j).im = 0) ∧ (∀ i j, 0 ≤ (χ i j i j).re) ∧
    ∑ i : PauliString N, ∑ j : PauliString N, (χ i j i j).re = 1 := by
  obtain ⟨A, hA, hK₁⟩ := hΨ₁.exists_kraus; obtain ⟨B, hB, hK₂⟩ := hΨ₂.exists_kraus
  rw [bipartiteProcessChi_eq_kraus Ψ₁ Ψ₂ A B hK₁ hK₂]
  exact chi_diag_nonneg_and_sum_one_of_envKraus A B hA hB

private lemma pauliTwirl_pauli_sum {N : ℕ} (c : PauliString N → ℂ) (X : QubitMat N) :
    ((4 : ℂ) ^ N)⁻¹ • ∑ R : PauliString N, pauliStringOp R *
        ((∑ A, c A • pauliStringOp A) * (pauliStringOp R * X * pauliStringOp R) *
          (∑ B, star (c B) • pauliStringOp B)) * pauliStringOp R =
      ∑ A : PauliString N,
        (Complex.normSq (c A) : ℂ) • (pauliStringOp A * X * pauliStringOp A) := by
  have hterm (R : PauliString N) : pauliStringOp R * ((∑ A, c A • pauliStringOp A) *
      (pauliStringOp R * X * pauliStringOp R) * (∑ B, star (c B) • pauliStringOp B)) *
      pauliStringOp R = ∑ A, ∑ B, ((pauliCommSign R A : ℂ) * (pauliCommSign R B : ℂ) *
        (c A * star (c B))) • (pauliStringOp A * X * pauliStringOp B) := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_sum,
      smul_smul]
    rw [sum_comm]; refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    rw [show pauliStringOp R * (pauliStringOp A * (pauliStringOp R * X * pauliStringOp R) *
          pauliStringOp B) * pauliStringOp R = (pauliStringOp R * pauliStringOp A * pauliStringOp R)
          * X * (pauliStringOp R * pauliStringOp B * pauliStringOp R) by simp [Matrix.mul_assoc],
      pauliStringOp_conj_pauliStringOp R A, pauliStringOp_conj_pauliStringOp R B]
    simp only [Matrix.smul_mul, Matrix.mul_smul]; rw [smul_smul, smul_smul]; congr 1; ring
  have hfac (A B : PauliString N) : ((4 : ℂ) ^ N)⁻¹ * ∑ R, (pauliCommSign R A : ℂ) *
      (pauliCommSign R B : ℂ) * (c A * star (c B)) =
      (((4 : ℂ) ^ N)⁻¹ * ∑ R, (pauliCommSign R A : ℂ) * (pauliCommSign R B : ℂ)) *
        (c A * star (c B)) := by rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hterm]; rw [sum_comm, smul_sum]
  refine sum_congr rfl fun A _ ↦ ?_; rw [sum_comm, smul_sum, sum_eq_single A]
  · simp_rw [← sum_smul]; rw [smul_smul, hfac, sum_pauliCommSign_mul,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), inv_mul_cancel₀ (pow_ne_zero N (by norm_num)),
      one_mul, RCLike.star_def, Complex.mul_conj]
  · intro B _ hBA; simp_rw [← sum_smul]
    rw [smul_smul, hfac, sum_pauliCommSign_mul, ite_eq_right_iff.mpr (fun h ↦ (hBA h.symm).elim),
      mul_zero, zero_mul, zero_smul]
  · intro h; exact (h (Finset.mem_univ A)).elim

/-- Pauli twirl of a single-Kraus map $\mathrm{Ad}_K$ has Pauli weights $|c_A(K)|^2$. -/
theorem pauliTwirl_krausConjLinearMap {N : ℕ} (K X : QubitMat N) :
    pauliTwirl (krausConjLinearMap K) X = ∑ A : PauliString N,
      (Complex.normSq (pauliCoeff K A) : ℂ) • (pauliStringOp A * X * pauliStringOp A) := by
  have h := pauliTwirl_pauli_sum (pauliCoeff K) X
  rw [← matrix_eq_sum_pauliCoeff K, ← conjTranspose_eq_sum_pauliCoeff K] at h
  simpa only [pauliTwirl_apply, krausConjLinearMap_apply] using h

private lemma stochasticPauli_coeff_unique {N : ℕ} {c₁ c₂ : PauliString N → ℂ}
    (h : ∀ X : QubitMat N,
      ∑ A, c₁ A • (pauliStringOp A * X * pauliStringOp A) =
        ∑ A, c₂ A • (pauliStringOp A * X * pauliStringOp A)) (P : PauliString N) :
    c₁ P = c₂ P := by
  have hQ (Q : PauliString N) :
      ∑ A, c₁ A * (pauliCommSign A Q : ℂ) = ∑ A, c₂ A * (pauliCommSign A Q : ℂ) := by
    have htr := congrArg (fun M ↦ (M * pauliStringOp Q).trace) (h (pauliStringOp Q))
    have heval (c : PauliString N → ℂ) : ((∑ A, c A • (pauliStringOp A * pauliStringOp Q *
        pauliStringOp A)) * pauliStringOp Q).trace =
        (2 : ℂ) ^ N * ∑ A, c A * (pauliCommSign A Q : ℂ) := by
      simp_rw [pauliStringOp_conj_pauliStringOp, smul_smul]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul, pauliStringOp_mul_self, trace_one_qubit, Finset.mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [heval c₁, heval c₂] at htr; exact mul_left_cancel₀ (pow_ne_zero N (by norm_num)) htr
  have hsum (c : PauliString N → ℂ) :
      ∑ Q, (pauliCommSign Q P : ℂ) * ∑ A, c A * (pauliCommSign A Q : ℂ) = (4 : ℂ) ^ N * c P := by
    have hfac (A : PauliString N) : ∑ Q, (pauliCommSign Q P : ℂ) * (c A * (pauliCommSign A Q : ℂ)) =
        (∑ Q, (pauliCommSign Q P : ℂ) * (pauliCommSign Q A : ℂ)) * c A := by
      rw [Finset.sum_mul]; exact sum_congr rfl fun Q _ ↦ by rw [pauliCommSign_comm A Q]; ring
    simp_rw [Finset.mul_sum]; rw [sum_comm, sum_eq_single P]
    · rw [hfac, sum_pauliCommSign_mul, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · intro A _ hAP; rw [hfac, sum_pauliCommSign_mul,
        ite_eq_right_iff.mpr (fun h ↦ (hAP h.symm).elim), zero_mul]
    · intro h; exact (h (Finset.mem_univ P)).elim
  have hmul := congrArg (fun f : PauliString N → ℂ ↦ ∑ Q, (pauliCommSign Q P : ℂ) * f Q) (funext hQ)
  rw [hsum c₁, hsum c₂] at hmul; exact mul_left_cancel₀ (pow_ne_zero N (by norm_num)) hmul

/-- For any unitary $U$, the Pauli-twirl probability of $\mathrm{Ad}_U$ on $A$ equals
$|c_A(U)|^2$. -/
theorem pauliTwirlProb_unitary {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N)
    (A : PauliString N) :
    pauliTwirlProb (krausConjLinearMap U) A = Complex.normSq (pauliCoeff U A) := by
  refine Complex.ofReal_injective (stochasticPauli_coeff_unique
    (c₁ := fun B ↦ (pauliTwirlProb (krausConjLinearMap U) B : ℂ))
    (c₂ := fun B ↦ (Complex.normSq (pauliCoeff U B) : ℂ)) (fun X ↦ ?_) A)
  have hch := isQuantumChannel_unitary_conj hU
  have h1 := LinearMap.congr_fun (pauliTwirl_eq_stochasticPauliChannel hch) X
  rw [stochasticPauliChannel_apply (pauliTwirlProb_nonneg hch.isCPMap)] at h1
  rw [← h1, pauliTwirl_krausConjLinearMap]

end Papers.arxiv_2402_17911
