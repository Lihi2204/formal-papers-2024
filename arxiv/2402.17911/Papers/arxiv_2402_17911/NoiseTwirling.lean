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

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
public import Papers.arxiv_2402_17911.ShallowWalkBridge

/-!
# Pauli Twirling and Stochastic Pauli Channels

Formalizes Pauli twirling of arbitrary quantum channels (`pauliTwirl`), stochastic Pauli channels
(`stochasticPauliChannel`), Choi-positivity non-negativity (`pauliTwirlProb_nonneg`), and exact
reduction of any quantum channel (`QuantumInformation.IsQuantumChannel`) under Pauli twirling to
a stochastic Pauli channel (`pauliTwirl_eq_stochasticPauliChannel`, `isQuantumChannel_pauliTwirl`)
under standard Lean axioms for `arXiv:2402.17911v2`. See `EffectiveNoiseTwirling.lean` for
multi-round Markovian and non-Markovian randomized compiling (`lemma:RC1`–`thm:non-markovian`) and
`GroupShadowMaps.lean` for group-twirled PTM shadow maps.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-! ### 1. Pauli Twirling & Stochastic Pauli Channels -/

private def singlePauliCommSign (p q : PauliOp) : ℤ :=
  if p = .I ∨ q = .I ∨ p = q then 1 else -1

/-- Commutation sign `ε(R, Q) ∈ {1, -1}` satisfying $P_R P_Q P_R = \varepsilon(R, Q) P_Q$. -/
def pauliCommSign {N : ℕ} (R Q : PauliString N) : ℤ :=
  ∏ j : Fin N, singlePauliCommSign (R j) (Q j)

theorem pauliCommSign_def {N : ℕ} (R Q : PauliString N) :
    pauliCommSign R Q = ∏ j : Fin N, if R j = .I ∨ Q j = .I ∨ R j = Q j then 1 else -1 := by
  rfl

theorem pauliCommSign_comm {N : ℕ} (R Q : PauliString N) :
    pauliCommSign R Q = pauliCommSign Q R := by
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [singlePauliCommSign]
  by_cases h1 : R j = .I <;> by_cases h2 : Q j = .I <;> by_cases h3 : R j = Q j <;>
    simp [h1, h2, h3, eq_comm]

theorem pauliCommSign_eq_one_or_neg_one {N : ℕ} (R Q : PauliString N) :
    pauliCommSign R Q = 1 ∨ pauliCommSign R Q = -1 := by
  have hprod : ∀ S : Finset (Fin N),
      (∏ j ∈ S, singlePauliCommSign (R j) (Q j)) = 1 ∨
        (∏ j ∈ S, singlePauliCommSign (R j) (Q j)) = -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_sign : singlePauliCommSign (R a) (Q a) = 1 ∨
          singlePauliCommSign (R a) (Q a) = -1 := by
        dsimp [singlePauliCommSign]; split_ifs <;> decide
      rcases ha_sign with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
  exact hprod Finset.univ

@[simp]
theorem pauliCommSign_id_left {N : ℕ} (Q : PauliString N) :
    pauliCommSign (fun _ ↦ .I) Q = 1 := by
  simp [pauliCommSign_def]

@[simp]
theorem pauliCommSign_id_right {N : ℕ} (R : PauliString N) :
    pauliCommSign R (fun _ ↦ .I) = 1 := by
  simp [pauliCommSign_def]

/-- Conjugating a Pauli string $P_Q$ by $P_R$ yields `(pauliCommSign R Q : ℂ) • P_Q`. -/
theorem pauliStringOp_conj_pauliStringOp {N : ℕ} (R Q : PauliString N) :
    pauliStringOp R * pauliStringOp Q * pauliStringOp R =
      (pauliCommSign R Q : ℂ) • pauliStringOp Q := by
  have hsite (p q : PauliOp) :
      pauliMat p * pauliMat q * pauliMat p = (singlePauliCommSign p q : ℂ) • pauliMat q := by
    dsimp [singlePauliCommSign]
    by_cases hc : p = .I ∨ q = .I ∨ p = q
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, Int.cast_one, one_smul]
      rw [((pauliMat_commute_iff p q).mpr hc).eq, Matrix.mul_assoc, pauliMat_mul_self,
        Matrix.mul_one]
    · have hanti :=
        (pauliMat_comm_or_anticomm p q).resolve_left (mt (pauliMat_commute_iff p q).mp hc)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, Int.cast_neg, Int.cast_one, neg_one_smul]
      rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]
  have hsite_apply (p q : PauliOp) (a b : Fin 2) :
      (pauliMat p * pauliMat q * pauliMat p) a b =
        (singlePauliCommSign p q : ℂ) * pauliMat q a b := by
    rw [hsite, Matrix.smul_apply, smul_eq_mul]
  rw [pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  ext x y
  simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul, pauliCommSign, Int.cast_prod]
  simp_rw [hsite_apply, Finset.prod_mul_distrib]

private lemma sum_pauliOp_local {M : Type*} [AddCommMonoid M] (f : PauliOp → M) :
    ∑ p : PauliOp, f p = f .I + f .X + f .Y + f .Z := by
  rw [show (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} by ext p; cases p <;> simp]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton]
  abel

/-- Character orthogonality for Pauli commutation signs:
$\sum_{R \in \mathbb{P}_N} \varepsilon(R, P)\varepsilon(R, Q) = 4^N \delta_{P, Q}$. -/
theorem sum_pauliCommSign_mul {N : ℕ} (P Q : PauliString N) :
    ∑ R : PauliString N, (pauliCommSign R P : ℂ) * (pauliCommSign R Q : ℂ) =
      if P = Q then (4 : ℂ) ^ N else 0 := by
  have hterm (R : PauliString N) :
      (pauliCommSign R P : ℂ) * (pauliCommSign R Q : ℂ) =
        ∏ j : Fin N,
          ((singlePauliCommSign (R j) (P j) : ℂ) * (singlePauliCommSign (R j) (Q j) : ℂ)) := by
    simp only [pauliCommSign, Int.cast_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : Fin N) (r : PauliOp) ↦
    (singlePauliCommSign r (P j) : ℂ) * (singlePauliCommSign r (Q j) : ℂ))]
  have hsite (j : Fin N) :
      (∑ r : PauliOp,
        (singlePauliCommSign r (P j) : ℂ) * (singlePauliCommSign r (Q j) : ℂ)) =
        if P j = Q j then 4 else 0 := by
    rw [sum_pauliOp_local]
    cases hPj : P j <;> cases hQj : Q j <;> simp [singlePauliCommSign] <;> norm_num
  simp_rw [hsite]
  split_ifs with hPQ
  · subst hPQ; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hPQ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Pauli twirl superoperator
$\mathcal{T}(\Phi) = 4^{-N} \sum_{R \in \mathbb{P}_N} \mathrm{Ad}_{P_R} \circ \Phi \circ
\mathrm{Ad}_{P_R}$. -/
noncomputable def pauliTwirl {N : ℕ}
    (Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((4 : ℂ) ^ N)⁻¹ • ∑ R : PauliString N,
    (QuantumInformation.krausConjLinearMap (pauliStringOp R)).comp
      (Φ.comp (QuantumInformation.krausConjLinearMap (pauliStringOp R)))

theorem pauliTwirl_def {N : ℕ}
    (Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    pauliTwirl Φ = ((4 : ℂ) ^ N)⁻¹ • ∑ R : PauliString N,
      (QuantumInformation.krausConjLinearMap (pauliStringOp R)).comp
        (Φ.comp (QuantumInformation.krausConjLinearMap (pauliStringOp R))) := by
  rfl

@[simp]
theorem pauliTwirl_apply {N : ℕ}
    (Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    pauliTwirl Φ ρ = ((4 : ℂ) ^ N)⁻¹ • ∑ R : PauliString N,
      pauliStringOp R * Φ (pauliStringOp R * ρ * pauliStringOp R) * pauliStringOp R := by
  simp [pauliTwirl_def, QuantumInformation.krausConjLinearMap_apply, pauliStringOp_conjTranspose]

/-- Eigen-action of a Pauli-twirled superoperator on every Pauli string $P_Q$. -/
theorem pauliTwirl_apply_pauliStringOp {N : ℕ}
    (Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (Q : PauliString N) :
    pauliTwirl Φ (pauliStringOp Q) =
      (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace) • pauliStringOp Q := by
  rw [pauliTwirl_apply]
  have hR (R : PauliString N) :
      pauliStringOp R * Φ (pauliStringOp R * pauliStringOp Q * pauliStringOp R) *
          pauliStringOp R =
        ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
          ((pauliCommSign R Q : ℂ) * (pauliCommSign R P : ℂ) *
            (Φ (pauliStringOp Q) * pauliStringOp P).trace) • pauliStringOp P := by
    rw [pauliStringOp_conj_pauliStringOp, map_smul, Matrix.mul_smul, Matrix.smul_mul]
    conv_lhs => arg 2; rw [pauli_basis_expansion (Φ (pauliStringOp Q))]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      pauliStringOp_conj_pauliStringOp, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    congr 1; ring
  simp_rw [hR, ← Finset.smul_sum]
  rw [smul_smul, Finset.sum_comm]
  have hsum : ∑ P : PauliString N, ∑ R : PauliString N,
      ((pauliCommSign R Q : ℂ) * (pauliCommSign R P : ℂ) *
        (Φ (pauliStringOp Q) * pauliStringOp P).trace) • pauliStringOp P =
      ((4 : ℂ) ^ N * (Φ (pauliStringOp Q) * pauliStringOp Q).trace) • pauliStringOp Q := by
    rw [Finset.sum_eq_single Q]
    · simp_rw [← Finset.sum_smul, ← Finset.sum_mul, sum_pauliCommSign_mul]; simp
    · intro P _ hPQ
      simp_rw [← Finset.sum_smul, ← Finset.sum_mul, sum_pauliCommSign_mul]; simp [hPQ.symm]
    · intro h; exact False.elim (h (Finset.mem_univ Q))
  rw [hsum, smul_smul]
  have h4 : (4 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  congr 1
  field_simp [h4]

/-- Complex-weighted stochastic Pauli linear map $\rho \mapsto \sum_A c_A P_A \rho P_A$. -/
noncomputable def complexStochasticPauliChannel {N : ℕ} (c : PauliString N → ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ where
  toFun ρ := ∑ A : PauliString N, c A • (pauliStringOp A * ρ * pauliStringOp A)
  map_add' ρ σ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [← smul_add]; congr 1; noncomm_ring
  map_smul' z ρ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by
      rw [smul_comm]; congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem complexStochasticPauliChannel_def {N : ℕ} (c : PauliString N → ℂ) :
    complexStochasticPauliChannel c =
      { toFun := fun ρ ↦ ∑ A : PauliString N, c A • (pauliStringOp A * ρ * pauliStringOp A)
        map_add' := fun ρ σ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun A _ ↦ by rw [← smul_add]; congr 1; noncomm_ring
        map_smul' := fun z ρ ↦ by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun A _ ↦ by
            rw [smul_comm]; congr 1; simp only [Matrix.mul_smul, Matrix.smul_mul] } := by
  rfl

@[simp, grind =]
theorem complexStochasticPauliChannel_apply {N : ℕ} (c : PauliString N → ℂ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    complexStochasticPauliChannel c ρ =
      ∑ A : PauliString N, c A • (pauliStringOp A * ρ * pauliStringOp A) := by
  rfl

/-- Stochastic Pauli channel with real weights $p_A$, defined via
`QuantumInformation.krausConjLinearMap` with Kraus operators $\sqrt{p_A}\, P_A$. -/
noncomputable def stochasticPauliChannel {N : ℕ} (p : PauliString N → ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ A : PauliString N, QuantumInformation.krausConjLinearMap
    ((Real.sqrt (p A) : ℂ) • pauliStringOp A)

theorem stochasticPauliChannel_def {N : ℕ} (p : PauliString N → ℝ) :
    stochasticPauliChannel p = ∑ A : PauliString N, QuantumInformation.krausConjLinearMap
      ((Real.sqrt (p A) : ℂ) • pauliStringOp A) := by
  rfl

@[simp, grind =]
theorem stochasticPauliChannel_apply {N : ℕ} {p : PauliString N → ℝ} (hp : ∀ A, 0 ≤ p A)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    stochasticPauliChannel p ρ =
      ∑ A : PauliString N, (p A : ℂ) • (pauliStringOp A * ρ * pauliStringOp A) := by
  simp only [stochasticPauliChannel_def, LinearMap.sum_apply,
    QuantumInformation.krausConjLinearMap_apply, Matrix.conjTranspose_smul, RCLike.star_def,
    Complex.conj_ofReal, pauliStringOp_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp A)]

theorem stochasticPauliChannel_eq_complex {N : ℕ} {p : PauliString N → ℝ} (hp : ∀ A, 0 ≤ p A) :
    stochasticPauliChannel p = complexStochasticPauliChannel (fun A ↦ (p A : ℂ)) := by
  ext ρ x y; simp [stochasticPauliChannel_apply hp]

/-- Any stochastic Pauli channel with nonnegative weights summing to $1$ is a genuine quantum
channel (`QuantumInformation.IsQuantumChannel`). -/
theorem isQuantumChannel_stochasticPauliChannel {N : ℕ} {p : PauliString N → ℝ}
    (hp : ∀ A, 0 ≤ p A) (hsum : ∑ A : PauliString N, p A = 1) :
    QuantumInformation.IsQuantumChannel (stochasticPauliChannel p) := by
  refine QuantumInformation.isQuantumChannel_iff.mpr
    ⟨QuantumInformation.isCPMap_sum Finset.univ _ fun A _ ↦
      QuantumInformation.isCPMap_conj _, fun X ↦ ?_⟩
  rw [stochasticPauliChannel_apply hp, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm _ (pauliStringOp _),
    ← Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.one_mul, ← Finset.sum_mul,
    ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

/-- Effective Pauli error probability $p_A$ induced by Pauli twirling $\Phi$. -/
noncomputable def pauliTwirlProb {N : ℕ}
    (Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (A : PauliString N) : ℝ :=
  ((4 : ℝ) ^ N)⁻¹ * ∑ Q : PauliString N, (pauliCommSign A Q : ℝ) *
    (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace).re

theorem pauliTwirlProb_def {N : ℕ}
    (Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) (A : PauliString N) :
    pauliTwirlProb Φ A = ((4 : ℝ) ^ N)⁻¹ * ∑ Q : PauliString N, (pauliCommSign A Q : ℝ) *
      (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace).re := by
  rfl

private lemma isStarPreserving_of_isCPMap {N : ℕ} {Φ : QMat N →ₗ[ℂ] QMat N}
    (hΦ : QuantumInformation.IsCPMap Φ) (X : QMat N) : Φ Xᴴ = (Φ X)ᴴ := by
  obtain ⟨K, hK⟩ := QuantumInformation.isCPMap_iff_exists_kraus.mp hΦ
  rw [hK Xᴴ, hK X, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma pauliTwirlProb_complex_eq {N : ℕ} {Φ : QMat N →ₗ[ℂ] QMat N}
    (hΦ : ∀ A, Φ Aᴴ = (Φ A)ᴴ) (A : PauliString N) :
    (pauliTwirlProb Φ A : ℂ) = ((4 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N,
      (pauliCommSign A Q : ℂ) * (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace)
        := by
  have him (Q : PauliString N) :
      (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace).im = 0 := by
    have hH : (Φ (pauliStringOp Q)).IsHermitian := by
      rw [Matrix.IsHermitian, ← hΦ (pauliStringOp Q), pauliStringOp_conjTranspose]
    have htr : star (Φ (pauliStringOp Q) * pauliStringOp Q).trace =
        (Φ (pauliStringOp Q) * pauliStringOp Q).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliStringOp_conjTranspose,
        hH.eq, Matrix.trace_mul_comm]
    have hre : (Φ (pauliStringOp Q) * pauliStringOp Q).trace.im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using htr)
    have h2 : (((2 : ℂ) ^ N)⁻¹).im = 0 := by
      have : ((2 : ℂ) ^ N)⁻¹ = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    simp [Complex.mul_im, hre, h2]
  simp only [pauliTwirlProb_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_intCast]
  congr 1; refine Finset.sum_congr rfl fun Q _ ↦ ?_
  congr 1
  exact Complex.ext rfl (by rw [Complex.ofReal_im, him Q])

/-- For any star-preserving superoperator $\Phi$, `pauliTwirl Φ` agrees with
`complexStochasticPauliChannel (fun A ↦ (pauliTwirlProb Φ A : ℂ))`. -/
theorem pauliTwirl_eq_complexStochasticPauliChannel {N : ℕ}
    {Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hΦ : ∀ A, Φ Aᴴ = (Φ A)ᴴ) :
    pauliTwirl Φ = complexStochasticPauliChannel (fun A ↦ (pauliTwirlProb Φ A : ℂ)) := by
  have hpauli (Q : PauliString N) :
      complexStochasticPauliChannel (fun A ↦ (pauliTwirlProb Φ A : ℂ)) (pauliStringOp Q) =
        pauliTwirl Φ (pauliStringOp Q) := by
    rw [complexStochasticPauliChannel_apply, pauliTwirl_apply_pauliStringOp]
    simp_rw [pauliStringOp_conj_pauliStringOp, smul_smul, ← Finset.sum_smul,
      pauliTwirlProb_complex_eq hΦ]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single Q]
    · have hmul : ∑ A : PauliString N, ((4 : ℂ) ^ N)⁻¹ * ((pauliCommSign A Q : ℂ) *
          (((2 : ℂ) ^ N)⁻¹ * ((Φ (pauliStringOp Q) * pauliStringOp Q).trace *
            (pauliCommSign A Q : ℂ)))) =
          ((4 : ℂ) ^ N)⁻¹ * (∑ A : PauliString N, (pauliCommSign A Q : ℂ) *
            (pauliCommSign A Q : ℂ)) *
            (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ ↦ ?_; ring
      rw [hmul, sum_pauliCommSign_mul]; simp
    · intro P _ hPQ
      have hmul : ∑ A : PauliString N, ((4 : ℂ) ^ N)⁻¹ * ((pauliCommSign A P : ℂ) *
          (((2 : ℂ) ^ N)⁻¹ * ((Φ (pauliStringOp P) * pauliStringOp P).trace *
            (pauliCommSign A Q : ℂ)))) =
          ((4 : ℂ) ^ N)⁻¹ * (∑ A : PauliString N, (pauliCommSign A P : ℂ) *
            (pauliCommSign A Q : ℂ)) *
            (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp P) * pauliStringOp P).trace) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ ↦ ?_; ring
      rw [hmul, sum_pauliCommSign_mul]; simp [hPQ]
    · intro h; exact False.elim (h (Finset.mem_univ Q))
  ext ρ x y
  conv_lhs => rw [pauli_basis_expansion ρ]
  conv_rhs => rw [pauli_basis_expansion ρ]
  simp only [map_smul, map_sum, hpauli]

/-- Choi-positivity proof that `0 ≤ pauliTwirlProb Φ A` for every completely positive map $\Phi$. -/
theorem pauliTwirlProb_nonneg {N : ℕ} {Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hΦ : QuantumInformation.IsCPMap Φ) (A : PauliString N) :
    0 ≤ pauliTwirlProb Φ A := by
  have hJ : (QuantumInformation.choiMatrix Φ).PosSemidef :=
    QuantumInformation.isCPMap_iff_choiMatrix_posSemidef.mp hΦ
  let v : (Fin N → Fin 2) × (Fin N → Fin 2) → ℂ := fun p ↦ pauliStringOp A p.2 p.1
  have hquad := hJ.dotProduct_mulVec_nonneg v
  have hstar_v (a b : Fin N → Fin 2) : star (v (a, b)) = pauliStringOp A a b := by
    have hH := pauliStringOp_conjTranspose A
    have hconj := congr_fun₂ hH a b
    simpa [v, Matrix.conjTranspose_apply, RCLike.star_def] using hconj
  have hquad_eq : star v ⬝ᵥ QuantumInformation.choiMatrix Φ *ᵥ v =
      ((4 : ℂ) ^ N) * (pauliTwirlProb Φ A : ℂ) := by
    have hinner (Q : PauliString N) :
        (pauliCommSign A Q : ℂ) * (Φ (pauliStringOp Q) * pauliStringOp Q).trace =
          ∑ a : Fin N → Fin 2, ∑ b : Fin N → Fin 2, ∑ c : Fin N → Fin 2, ∑ d : Fin N → Fin 2,
            pauliStringOp Q a c * Φ (Matrix.single a c (1 : ℂ)) b d *
              (pauliStringOp A * pauliStringOp Q * pauliStringOp A) d b := by
      have hQexp : pauliStringOp Q =
          ∑ a : Fin N → Fin 2, ∑ c : Fin N → Fin 2,
            pauliStringOp Q a c • Matrix.single a c (1 : ℂ) := by
        conv_lhs => rw [Matrix.matrix_eq_sum_single (pauliStringOp Q)]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      have hconjQ : (pauliCommSign A Q : ℂ) • pauliStringOp Q =
          pauliStringOp A * pauliStringOp Q * pauliStringOp A :=
        (pauliStringOp_conj_pauliStringOp A Q).symm
      calc (pauliCommSign A Q : ℂ) * (Φ (pauliStringOp Q) * pauliStringOp Q).trace
          = (Φ (pauliStringOp Q) * ((pauliCommSign A Q : ℂ) • pauliStringOp Q)).trace := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        _ = (Φ (pauliStringOp Q) *
              (pauliStringOp A * pauliStringOp Q * pauliStringOp A)).trace := by
            rw [hconjQ]
        _ = ((∑ a : Fin N → Fin 2, ∑ c : Fin N → Fin 2,
              pauliStringOp Q a c • Φ (Matrix.single a c (1 : ℂ))) *
              (pauliStringOp A * pauliStringOp Q * pauliStringOp A)).trace := by
            conv_lhs => arg 1; arg 1; rw [hQexp]
            simp only [map_sum, map_smul]
        _ = _ := by
            simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
              smul_eq_mul]
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
              Finset.sum_congr rfl fun d _ ↦ by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    have hortho (a c d' b' : Fin N → Fin 2) :
        ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N, pauliStringOp Q a c * pauliStringOp Q d' b' =
          if d' = c ∧ b' = a then 1 else 0 := by
      have hexp : Matrix.single c a (1 : ℂ) =
          ((2 : ℂ) ^ N)⁻¹ • ∑ Q : PauliString N, pauliStringOp Q a c • pauliStringOp Q := by
        conv_lhs => rw [pauli_basis_expansion (Matrix.single c a (1 : ℂ))]
        congr 1; refine Finset.sum_congr rfl fun Q _ ↦ ?_
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro h; exact False.elim (h (Finset.mem_univ a))
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
        · intro h; exact False.elim (h (Finset.mem_univ c))
      have hij := congr_fun₂ hexp d' b'
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        eq_comm] using hij
    have hsumQ : ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
          (((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace) =
        ∑ a : Fin N → Fin 2, ∑ b : Fin N → Fin 2, ∑ c : Fin N → Fin 2, ∑ d : Fin N → Fin 2,
          pauliStringOp A a b * Φ (Matrix.single a c (1 : ℂ)) b d * pauliStringOp A d c := by
      have hrw (Q : PauliString N) :
          (pauliCommSign A Q : ℂ) * (((2 : ℂ) ^ N)⁻¹ *
            (Φ (pauliStringOp Q) * pauliStringOp Q).trace) =
          ((2 : ℂ) ^ N)⁻¹ * ((pauliCommSign A Q : ℂ) *
            (Φ (pauliStringOp Q) * pauliStringOp Q).trace) := by ring
      simp_rw [hrw, hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hexp_mul (Q : PauliString N) :
          (pauliStringOp A * pauliStringOp Q * pauliStringOp A) d b =
            ∑ d' : Fin N → Fin 2, ∑ b' : Fin N → Fin 2,
              pauliStringOp A d d' * pauliStringOp Q d' b' * pauliStringOp A b' b := by
        simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      simp_rw [hexp_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hd' : (∑ d' : Fin N → Fin 2, ∑ Q : PauliString N, ∑ b' : Fin N → Fin 2,
          ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp Q a c * Φ (Matrix.single a c (1 : ℂ)) b d *
            (pauliStringOp A d d' * pauliStringOp Q d' b' * pauliStringOp A b' b))) =
          ∑ d' : Fin N → Fin 2, ∑ b' : Fin N → Fin 2,
            Φ (Matrix.single a c (1 : ℂ)) b d * pauliStringOp A d d' * pauliStringOp A b' b *
              (((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N,
                pauliStringOp Q a c * pauliStringOp Q d' b') := by
        refine Finset.sum_congr rfl fun d' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ by ring
      rw [hd']
      simp_rw [hortho]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single a]
        · simp; ring
        · intro b' _ hb'; simp [hb']
        · intro h; exact False.elim (h (Finset.mem_univ a))
      · intro d' _ hd'; exact Finset.sum_eq_zero fun b' _ ↦ by simp [hd']
      · intro h; exact False.elim (h (Finset.mem_univ c))
    rw [pauliTwirlProb_complex_eq (isStarPreserving_of_isCPMap hΦ) A]
    have h4 : (4 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [mul_inv_cancel_left₀ h4, hsumQ]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      QuantumInformation.choiMatrix_apply, Finset.mul_sum]
    have hconj (a b : Fin N → Fin 2) :
        (starRingEnd ℂ) (pauliStringOp A b a) = pauliStringOp A a b := by
      simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
        congr_fun₂ (pauliStringOp_conjTranspose A) a b
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [v]; rw [hconj a b]; ring
  rw [hquad_eq, Complex.nonneg_iff] at hquad
  have hre : 0 ≤ (4 : ℝ) ^ N * pauliTwirlProb Φ A := by
    have h1 := hquad.1
    simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using h1
  exact nonneg_of_mul_nonneg_right hre (by positivity)

/-- Normalization $\sum_A p_A = 1$ for any trace-preserving superoperator $\Phi$. -/
theorem sum_pauliTwirlProb {N : ℕ} {Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hΦ : ∀ X, (Φ X).trace = X.trace) :
    ∑ A : PauliString N, pauliTwirlProb Φ A = 1 := by
  have hsumC : ∑ A : PauliString N, ((4 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N,
      (pauliCommSign A Q : ℂ) *
        ((((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace).re : ℂ) = 1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (fun _ : Fin N ↦ PauliOp.I)]
    · have htr : Φ (pauliStringOp (fun _ ↦ .I)) * pauliStringOp (fun _ ↦ .I) = Φ 1 := by
        simp [pauliStringOp_id]
      have h1 : (Φ (pauliStringOp (fun _ ↦ .I)) * pauliStringOp (fun _ ↦ .I)).trace =
          (2 : ℂ) ^ N := by
        rw [htr, hΦ 1, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin]
        norm_num
      have h2 : (((2 : ℂ) ^ N)⁻¹ * (2 : ℂ) ^ N) = 1 := inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
      rw [h1, h2, Complex.one_re, Complex.ofReal_one]
      simp [Finset.card_univ, card_pauliOp, Fintype.card_fin]
    · intro Q _ hQ
      have hmul : ∑ A : PauliString N, ((4 : ℂ) ^ N)⁻¹ * ((pauliCommSign A Q : ℂ) *
          ((((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace).re : ℂ)) =
          ((4 : ℂ) ^ N)⁻¹ * (∑ A : PauliString N, (pauliCommSign A Q : ℂ) *
            (pauliCommSign A (fun _ ↦ .I) : ℂ)) *
            ((((2 : ℂ) ^ N)⁻¹ * (Φ (pauliStringOp Q) * pauliStringOp Q).trace).re : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ ↦ ?_; simp [mul_assoc]
      rw [hmul, sum_pauliCommSign_mul]; simp [hQ]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcast : ((∑ A : PauliString N, pauliTwirlProb Φ A : ℝ) : ℂ) = 1 := by
    rw [← hsumC, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp [pauliTwirlProb_def]
  exact Complex.ofReal_injective (by simpa using hcast)

/-- Any quantum channel $\Phi$ (`QuantumInformation.IsQuantumChannel`) has Pauli twirl equal to
`stochasticPauliChannel (pauliTwirlProb Φ)`. -/
theorem pauliTwirl_eq_stochasticPauliChannel {N : ℕ}
    {Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hΦ : QuantumInformation.IsQuantumChannel Φ) :
    pauliTwirl Φ = stochasticPauliChannel (pauliTwirlProb Φ) := by
  rw [pauliTwirl_eq_complexStochasticPauliChannel (isStarPreserving_of_isCPMap hΦ.isCPMap),
    stochasticPauliChannel_eq_complex (pauliTwirlProb_nonneg hΦ.isCPMap)]

/-- The Pauli twirl of any quantum channel is a quantum channel. -/
theorem isQuantumChannel_pauliTwirl {N : ℕ} {Φ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ}
    (hΦ : QuantumInformation.IsQuantumChannel Φ) :
    QuantumInformation.IsQuantumChannel (pauliTwirl Φ) := by
  rw [pauliTwirl_eq_stochasticPauliChannel hΦ]
  exact isQuantumChannel_stochasticPauliChannel
    (pauliTwirlProb_nonneg hΦ.isCPMap)
    (sum_pauliTwirlProb hΦ.trace_eq)

end Papers.arxiv_2402_17911
