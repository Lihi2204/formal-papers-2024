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

public import Papers.arxiv_2402_17911.EffectiveNoiseTwirling
public import Papers.arxiv_2402_17911.BrickworkCNOT
public import Papers.arxiv_2402_17911.NonMarkovianEnvKraus

/-!
# Concrete Non-Vacuity Witnesses for Effective Noise Twirling Models

Formalizes unconditional, non-degenerate joint-hypothesis witnesses for:
- `thm_noise_coherent_errors` (`thm:noise`, `coherentOverRotationWitness_thm_noise`)
- `IsDivisibleDynamicalMap`, `rc2_timeDependent_markovian_twirling`, and
  `thm_timeNoise_unbiased` (`divisibleChannelWitness_rc2_and_thm`)
- `thm_nonMarkovian_unbiased` (`thm:non-markovian`, `nonMarkovianQuantumMemoryWitness_thm`)
- `rc3_nonMarkovian_twoStage_twirling` (`lemma:RC3`), `twoStagePauliProcess_bipartiteKrausChi_eq`,
  and `thm_nonMarkovian_envKraus_unbiased` (`nonMarkovianEnvKrausWitness_rc3_and_thm`)
under standard Lean axioms for `arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix
open QuantumInformation (IsQuantumChannel krausConjLinearMap krausConjLinearMap_apply
  isQuantumChannel_iff isQuantumChannel_id isCPMap_conj)
open Finset (sum_congr sum_eq_single)

/-! ### 1. Shared Unitary-Rotation, Pauli-Eigenvalue, and Positivity Helpers -/

/-- Any coherent Pauli rotation $z I + i w P$ with real $z, w$ ($z^2 + w^2 = 1$) is unitary. -/
theorem pauliIdRot_mem_unitaryGroup {N : ℕ} {I₀ : PauliString N} (hI : I₀ = fun _ ↦ .I)
    {z w : ℂ} (hz : z.im = 0) (hw : w.im = 0) (hzw : z ^ 2 + w ^ 2 = 1) (P : PauliString N) :
    (z • pauliStringOp I₀ + (w * Complex.I) • pauliStringOp P) ∈ QubitUnitary N := by
  subst hI
  have hzs : star z = z := Complex.conj_eq_iff_im.mpr hz
  have hws : star w = w := Complex.conj_eq_iff_im.mpr hw
  rw [pauliStringOp_id, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, pauliStringOp_conjTranspose, hzs, star_mul, hws,
    show star Complex.I = -Complex.I by simp [RCLike.star_def], add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    pauliStringOp_mul_self, smul_smul]
  have h1 : z * z + (w * Complex.I) * (-Complex.I * w) = 1 := by
    linear_combination hzw - w ^ 2 * Complex.I_sq
  have h2 : z * (-Complex.I * w) + (w * Complex.I) * z = 0 := by ring
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  linear_combination (if i = j then (1 : ℂ) else 0) * h1 + pauliStringOp P i j * h2

private noncomputable def pauliEig {N : ℕ} (p : PauliString N → ℝ) (Q : PauliString N) : ℝ :=
  ∑ A : PauliString N, p A * (pauliCommSign A Q : ℝ)

private lemma stochasticPauliChannel_apply_pauliStringOp {N : ℕ} {p : PauliString N → ℝ}
    (hp : ∀ A, 0 ≤ p A) (Q : PauliString N) :
    stochasticPauliChannel p (pauliStringOp Q) = (pauliEig p Q : ℂ) • pauliStringOp Q := by
  rw [stochasticPauliChannel_apply hp]
  simp_rw [pauliStringOp_conj_pauliStringOp, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [pauliEig, Complex.ofReal_sum]

private lemma stochasticPauliChannel_pauli_comm_local {N : ℕ} {p : PauliString N → ℝ}
    (hp : ∀ A, 0 ≤ p A) (R : PauliString N) (X : QubitMat N) :
    stochasticPauliChannel p (pauliStringOp R * X * pauliStringOp R) =
      pauliStringOp R * stochasticPauliChannel p X * pauliStringOp R := by
  simp only [stochasticPauliChannel_apply hp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]
  refine sum_congr rfl fun A _ ↦ congrArg _ ?_
  rw [show pauliStringOp A * (pauliStringOp R * X * pauliStringOp R) * pauliStringOp A =
      (pauliStringOp A * pauliStringOp R) * X * (pauliStringOp R * pauliStringOp A) by
        simp only [Matrix.mul_assoc],
    show pauliStringOp R * (pauliStringOp A * X * pauliStringOp A) * pauliStringOp R =
      (pauliStringOp R * pauliStringOp A) * X * (pauliStringOp A * pauliStringOp R) by
        simp only [Matrix.mul_assoc]]
  rcases pauliStringOp_comm_or_anticomm A R with hcomm | hanti
  · rw [hcomm.eq]
  · rw [hanti]; simp only [Matrix.neg_mul, Matrix.mul_neg]

private lemma pauliTwirlProb_stochasticPauliChannel {N : ℕ} {p : PauliString N → ℝ}
    (hp : ∀ A, 0 ≤ p A) (A : PauliString N) :
    pauliTwirlProb (stochasticPauliChannel p) A = p A := by
  have hre (Q : PauliString N) :
      (((2 : ℂ) ^ N)⁻¹ *
          (stochasticPauliChannel p (pauliStringOp Q) * pauliStringOp Q).trace).re =
        pauliEig p Q := by
    rw [stochasticPauliChannel_apply_pauliStringOp hp Q, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, pauliStringOp_mul_self, trace_one_qubit, mul_comm (pauliEig p Q : ℂ),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N (by norm_num)), one_mul, Complex.ofReal_re]
  rw [pauliTwirlProb_def]
  simp_rw [hre]
  have hcast : ((∑ Q : PauliString N, (pauliCommSign A Q : ℝ) * pauliEig p Q : ℝ) : ℂ) =
      (4 : ℂ) ^ N * (p A : ℂ) := by
    simp only [pauliEig, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Finset.mul_sum]
    rw [Finset.sum_comm, sum_eq_single A]
    · have hfac : ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
          ((p A : ℂ) * (pauliCommSign A Q : ℂ)) =
          (p A : ℂ) * ∑ Q : PauliString N, (pauliCommSign Q A : ℂ) * (pauliCommSign Q A : ℂ) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun Q _ ↦ ?_
        rw [pauliCommSign_comm A Q]; ring
      rw [hfac, sum_pauliCommSign_mul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; ring
    · intro B _ hBA
      have hfac : ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
          ((p B : ℂ) * (pauliCommSign B Q : ℂ)) =
          (p B : ℂ) * ∑ Q : PauliString N, (pauliCommSign Q A : ℂ) * (pauliCommSign Q B : ℂ) := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun Q _ ↦ ?_
        rw [pauliCommSign_comm A Q, pauliCommSign_comm B Q]; ring
      rw [hfac, sum_pauliCommSign_mul, ite_eq_right_iff.mpr fun h ↦ (hBA h.symm).elim, mul_zero]
    · intro h; exact (h (Finset.mem_univ A)).elim
  have hreal : ∑ Q : PauliString N, (pauliCommSign A Q : ℝ) * pauliEig p Q = (4 : ℝ) ^ N * p A :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hcast)
  rw [hreal, inv_mul_cancel_left₀ (pow_ne_zero N (by norm_num))]

private lemma stochasticPauliChannel_delta_id (N : ℕ) :
    stochasticPauliChannel (fun A : PauliString N ↦ if A = fun _ ↦ .I then 1 else 0) =
      LinearMap.id := by
  ext ρ x y
  rw [stochasticPauliChannel_apply (fun A ↦ by split_ifs <;> norm_num),
    sum_eq_single (fun _ : Fin N ↦ .I)]
  · simp [pauliStringOp_id]
  · intro A _ hA; simp [hA]
  · intro h; exact (h (Finset.mem_univ _)).elim

private def twirlFinalPauli {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → Equiv.Perm (PauliString N)) →
      (Fin (L + 1) → Fin N → Clifford1) → PauliString N → PauliString N
  | 0, _, c, P => fun j ↦ clifford1Act (c 0 j) (P j)
  | _ + 1, gatePerm, c, P =>
      twirlFinalPauli (fun l ↦ gatePerm l.succ) (fun l ↦ c l.succ)
        (gatePerm 0 (fun j ↦ clifford1Act (c 0 j) (P j)))

private lemma exists_clifford_to_IZ :
    ∀ {N L : ℕ} (gatePerm : Fin L → Equiv.Perm (PauliString N)) (P : PauliString N),
      ∃ c : Fin (L + 1) → Fin N → Clifford1,
        ∀ j : Fin N, twirlFinalPauli gatePerm c P j = .I ∨ twirlFinalPauli gatePerm c P j = .Z
  | N, 0, gatePerm, P => by
    have hsite (j : Fin N) : ∃ cj : Clifford1,
        clifford1Act cj (P j) = .I ∨ clifford1Act cj (P j) = .Z := by
      by_cases hP : P j = .I
      · exact ⟨(.id, .I), Or.inl (by simp [hP])⟩
      · obtain ⟨cj, hcj⟩ := exists_clifford1Act_eq hP (by decide : PauliOp.Z ≠ .I)
        exact ⟨cj, Or.inr hcj⟩
    choose c hc using hsite
    exact ⟨fun _ ↦ c, hc⟩
  | N, L + 1, gatePerm, P => by
    let c0 : Fin N → Clifford1 := fun _ ↦ (.id, .I)
    let P1 : PauliString N := gatePerm 0 (fun j ↦ clifford1Act (c0 j) (P j))
    obtain ⟨cTail, hcTail⟩ := exists_clifford_to_IZ (fun l ↦ gatePerm l.succ) P1
    refine ⟨Fin.cons c0 cTail, fun j ↦ ?_⟩
    simpa [twirlFinalPauli, c0, P1] using hcTail j

private lemma twirledStochastic_post_phys_action :
    ∀ {N L : ℕ} (gate : Fin L → QubitUnitary N)
      (gatePerm : Fin L → Equiv.Perm (PauliString N)),
      (∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l)) →
      ∀ (pLayer : Fin L → PauliString N → ℝ),
      (∀ l A, 0 ≤ pLayer l A) → (∀ l Q, 0 < pauliEig (pLayer l) Q) →
      ∀ (pRo : PauliString N → ℝ),
      (∀ A, 0 ≤ pRo A) → (∀ Q, 0 < pauliEig pRo Q) →
      ∀ (c : Fin (L + 1) → Fin N → Clifford1) (P : PauliString N),
      ∃ (ε : ℤ) (r : ℝ),
        (ε = 1 ∨ ε = -1) ∧ 0 < r ∧
        shallowTwirledPostUnitary gate c * pauliStringOp P *
            (shallowTwirledPostUnitary gate c)ᴴ =
          (ε : ℂ) • pauliStringOp (twirlFinalPauli gatePerm c P) ∧
        twirledGeneralPhysMap gate c (fun l ↦ stochasticPauliChannel (pLayer l))
            (lastOnlyEasyNoise L (stochasticPauliChannel pRo)) (pauliStringOp P) =
          ((ε : ℂ) * (r : ℂ)) • pauliStringOp (twirlFinalPauli gatePerm c P)
  | N, 0, gate, gatePerm, _, pLayer, _, _, pRo, hpRo, hEigRo, c, P => by
    obtain ⟨ε, hε, hc⟩ := cliffordStringOp_conj_pauliStringOp_exists (c 0) P
    refine ⟨ε, pauliEig pRo (twirlFinalPauli gatePerm c P), hε, hEigRo _, ?_, ?_⟩
    · simpa [shallowTwirledPostUnitary_zero, twirlFinalPauli] using hc
    · rw [twirledGeneralPhysMap_zero, lastOnlyEasyNoise_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, lt_self_iff_false, ↓reduceIte]
      rw [show (fun j ↦ clifford1Act (c 0 j) (P j)) = twirlFinalPauli gatePerm c P from rfl] at hc
      rw [hc, map_smul, stochasticPauliChannel_apply_pauliStringOp hpRo, smul_smul]
  | N, L + 1, gate, gatePerm, hperm, pLayer, hpLayer, hEigLayer, pRo, hpRo, hEigRo, c, P => by
    let P0' : PauliString N := fun j ↦ clifford1Act (c 0 j) (P j)
    let P1 : PauliString N := gatePerm 0 P0'
    obtain ⟨ε0, hε0, hc0⟩ := cliffordStringOp_conj_pauliStringOp_exists (c 0) P
    obtain ⟨ε1, hε1, hg0⟩ := (isPauliPermGate_iff _ _).mp (hperm 0) P0'
    obtain ⟨ε', r', hε', hr', ihPost, ihPhys⟩ :=
      twirledStochastic_post_phys_action (fun l ↦ gate l.succ) (fun l ↦ gatePerm l.succ)
        (fun l ↦ hperm l.succ) (fun l ↦ pLayer l.succ) (fun l ↦ hpLayer l.succ)
        (fun l ↦ hEigLayer l.succ) pRo hpRo hEigRo (fun l ↦ c l.succ) P1
    refine ⟨ε0 * ε1 * ε', pauliEig (pLayer 0) P1 * r', ?_, mul_pos (hEigLayer 0 P1) hr', ?_, ?_⟩
    · rcases hε0 with rfl | rfl <;> rcases hε1 with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
    · have h01 : (gate 0 : QubitMat N) * (cliffordStringOp (c 0) * pauliStringOp P *
          (cliffordStringOp (c 0))ᴴ) * (gate 0 : QubitMat N)ᴴ =
          ((ε0 * ε1 : ℤ) : ℂ) • pauliStringOp P1 := by
        rw [hc0, Matrix.mul_smul, Matrix.smul_mul, hg0, smul_smul, Int.cast_mul]
      rw [shallowTwirledPostUnitary_succ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ) *
              (gate 0 : QubitMat N) * cliffordStringOp (c 0)) * pauliStringOp P *
            ((cliffordStringOp (c 0))ᴴ * ((gate 0 : QubitMat N)ᴴ *
              (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ))ᴴ))
          = shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ) *
              ((gate 0 : QubitMat N) * (cliffordStringOp (c 0) * pauliStringOp P *
                (cliffordStringOp (c 0))ᴴ) * (gate 0 : QubitMat N)ᴴ) *
              (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ))ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = ((ε0 * ε1 : ℤ) : ℂ) • (shallowTwirledPostUnitary (fun l ↦ gate l.succ)
              (fun l ↦ c l.succ) * pauliStringOp P1 *
              (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ))ᴴ) := by
            rw [h01, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((ε0 * ε1 * ε' : ℤ) : ℂ) • pauliStringOp (twirlFinalPauli gatePerm c P) := by
            rw [ihPost, smul_smul, twirlFinalPauli]; push_cast; rfl
    · have heasy0 : lastOnlyEasyNoise (L + 1) (stochasticPauliChannel pRo) 0 = LinearMap.id :=
        lastOnlyEasyNoise_castSucc (stochasticPauliChannel pRo) 0
      have h01 : (gate 0 : QubitMat N) * lastOnlyEasyNoise (L + 1) (stochasticPauliChannel pRo) 0
          (cliffordStringOp (c 0) * pauliStringOp P * (cliffordStringOp (c 0))ᴴ) *
          (gate 0 : QubitMat N)ᴴ = ((ε0 * ε1 : ℤ) : ℂ) • pauliStringOp P1 := by
        rw [heasy0, LinearMap.id_apply, hc0, Matrix.mul_smul, Matrix.smul_mul, hg0, smul_smul,
          Int.cast_mul]
      rw [twirledGeneralPhysMap_succ, h01, map_smul,
        stochasticPauliChannel_apply_pauliStringOp (hpLayer 0), smul_smul,
        lastOnlyEasyNoise_succ_tail, map_smul, ihPhys, smul_smul, twirlFinalPauli]
      congr 1; push_cast; ring

private lemma twirledStochastic_pauliWeight_ne_zero {N L : ℕ}
    (gate : Fin L → QubitUnitary N) (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (pLayer : Fin L → PauliString N → ℝ)
    (hpLayer : ∀ l A, 0 ≤ pLayer l A) (hEigLayer : ∀ l Q, 0 < pauliEig (pLayer l) Q)
    (pRo : PauliString N → ℝ)
    (hpRo : ∀ A, 0 ≤ pRo A) (hEigRo : ∀ Q, 0 < pauliEig pRo Q) (P : PauliString N) :
    (twirledGeneralNoisyEnsemble N L gate (fun l ↦ stochasticPauliChannel (pLayer l))
      (lastOnlyEasyNoise L (stochasticPauliChannel pRo))).pauliWeight P ≠ 0 := by
  let E_eff := twirledGeneralNoisyEnsemble N L gate (fun l ↦ stochasticPauliChannel (pLayer l))
    (lastOnlyEasyNoise L (stochasticPauliChannel pRo))
  have hscr : E_eff.IsLocallyCliffordScrambled :=
    isLocallyCliffordScrambled_twirledGeneralNoisyEnsemble_of_commute N L gate _ _ fun b X ↦ by
      rw [lastOnlyEasyNoise_last]; exact stochasticPauliChannel_pauli_comm_local hpRo _ X
  have hterm : ∀ c : Fin (L + 1) → Fin N → Clifford1,
      ∃ t : ℝ, 0 ≤ t ∧
        (∀ _ : ∀ j : Fin N, twirlFinalPauli gatePerm c P j = .I ∨
          twirlFinalPauli gatePerm c P j = .Z, 0 < t) ∧
        (E_eff.weight c : ℂ) *
          ((basisProj (fun _ ↦ 0) * E_eff.postChannel c (pauliStringOp P)).trace *
            (basisProj (fun _ ↦ 0) * E_eff.physChannel c (pauliStringOp P)).trace) = (t : ℂ) := by
    intro c
    obtain ⟨ε, r, hε, hr, hpost, hphys⟩ := twirledStochastic_post_phys_action gate gatePerm hperm
      pLayer hpLayer hEigLayer pRo hpRo hEigRo c P
    let Q := twirlFinalPauli gatePerm c P
    let w : ℝ := (24 : ℝ)⁻¹ ^ ((L + 1) * N)
    have hw : 0 < w := by positivity
    have hpost' : E_eff.postChannel c (pauliStringOp P) = (ε : ℂ) • pauliStringOp Q := by
      simpa [E_eff, twirledGeneralNoisyEnsemble_def] using hpost
    have hphys' : E_eff.physChannel c (pauliStringOp P) =
        ((ε : ℂ) * (r : ℂ)) • pauliStringOp Q := by
      simpa [E_eff, twirledGeneralNoisyEnsemble_def] using hphys
    have htrQ : (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
        (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace =
        if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0 := by
      rw [trace_basisProj_mul, pauliStringOp_apply]
      have hsite (j : Fin N) : pauliMat (Q j) 0 0 = if Q j = .I ∨ Q j = .Z then 1 else 0 := by
        cases Q j <;> simp
      simp_rw [hsite]
      by_cases hIZ : ∀ j : Fin N, Q j = .I ∨ Q j = .Z
      · simp [hIZ]
      · simp only [hIZ, ↓reduceIte]
        push Not at hIZ
        obtain ⟨j, hj⟩ := hIZ
        have hz : (∏ k : Fin N, (if Q k = .I ∨ Q k = .Z then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.1, hj.2])
        rw [hz, mul_zero]
    have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine ⟨w * r * (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0), by positivity, ?_, ?_⟩
    · intro hIZ
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hIZ h, mul_one]
      exact mul_pos hw hr
    · rw [hpost', hphys', Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      have hwt : (E_eff.weight c : ℂ) = (w : ℂ) := by
        simp [E_eff, twirledGeneralNoisyEnsemble_def, w]
      rw [hwt]
      calc (w : ℂ) * ((ε : ℂ) * (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
              (((ε : ℂ) * (r : ℂ)) * (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace))
          = (w : ℂ) * (r : ℂ) * ((ε : ℂ) * (ε : ℂ)) *
              ((basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
                (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace) := by ring
        _ = (w : ℂ) * (r : ℂ) * (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0) := by
            rw [hε2, mul_one, htrQ]
        _ = ((w * r * (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0) : ℝ) : ℂ) := by
            split_ifs <;> simp
  choose t ht_nonneg ht_pos ht_eq using hterm
  obtain ⟨c0, hc0⟩ := exists_clifford_to_IZ gatePerm P
  have hsum_pos : 0 < ∑ c : Fin (L + 1) → Fin N → Clifford1, t c :=
    lt_of_lt_of_le (ht_pos c0 hc0)
      (Finset.single_le_sum (fun c _ ↦ ht_nonneg c) (Finset.mem_univ c0))
  change E_eff.pauliWeight P ≠ 0
  rw [E_eff.pauliWeight_eq_zero_ket hscr.isBasisFlipInvariant P]
  have hcirc : E_eff.circuits = Finset.univ := by
    simp [E_eff, twirledGeneralNoisyEnsemble_def]
  rw [hcirc]
  simp_rw [ht_eq, ← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hsum_pos)

private lemma twirledPauliTraj_post_phys_action :
    ∀ {N L : ℕ} (gate : Fin L → QubitUnitary N)
      (gatePerm : Fin L → Equiv.Perm (PauliString N)),
      (∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l)) →
      ∀ (A : Fin L → PauliString N) (A_ro : PauliString N)
        (c : Fin (L + 1) → Fin N → Clifford1) (P : PauliString N),
      ∃ (ε σ : ℤ),
        (ε = 1 ∨ ε = -1) ∧ (σ = 1 ∨ σ = -1) ∧
        (A = (fun _ _ ↦ .I) → A_ro = (fun _ ↦ .I) → σ = 1) ∧
        shallowTwirledPostUnitary gate c * pauliStringOp P *
            (shallowTwirledPostUnitary gate c)ᴴ =
          (ε : ℂ) • pauliStringOp (twirlFinalPauli gatePerm c P) ∧
        twirledGeneralPhysMap gate c (fun l ↦ krausConjLinearMap (pauliStringOp (A l)))
            (lastOnlyEasyNoise L (krausConjLinearMap (pauliStringOp A_ro))) (pauliStringOp P) =
          ((ε * σ : ℤ) : ℂ) • pauliStringOp (twirlFinalPauli gatePerm c P)
  | N, 0, gate, gatePerm, _, A, A_ro, c, P => by
    obtain ⟨ε, hε, hc⟩ := cliffordStringOp_conj_pauliStringOp_exists (c 0) P
    let Q := twirlFinalPauli gatePerm c P
    refine ⟨ε, pauliCommSign A_ro Q, hε, pauliCommSign_eq_one_or_neg_one A_ro Q, ?_, ?_, ?_⟩
    · intro _ hAro
      rw [hAro, pauliCommSign_id_left]
    · simpa [shallowTwirledPostUnitary_zero, twirlFinalPauli, Q] using hc
    · rw [twirledGeneralPhysMap_zero, lastOnlyEasyNoise_apply]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, lt_self_iff_false, ↓reduceIte]
      rw [show (fun j ↦ clifford1Act (c 0 j) (P j)) = Q from rfl] at hc
      rw [hc, map_smul, krausConjLinearMap_apply, pauliStringOp_conjTranspose,
        pauliStringOp_conj_pauliStringOp, smul_smul, Int.cast_mul]
  | N, L + 1, gate, gatePerm, hperm, A, A_ro, c, P => by
    let P0' : PauliString N := fun j ↦ clifford1Act (c 0 j) (P j)
    let P1 : PauliString N := gatePerm 0 P0'
    obtain ⟨ε0, hε0, hc0⟩ := cliffordStringOp_conj_pauliStringOp_exists (c 0) P
    obtain ⟨ε1, hε1, hg0⟩ := (isPauliPermGate_iff _ _).mp (hperm 0) P0'
    obtain ⟨ε', σ', hε', hσ', hσId', ihPost, ihPhys⟩ :=
      twirledPauliTraj_post_phys_action (fun l ↦ gate l.succ) (fun l ↦ gatePerm l.succ)
        (fun l ↦ hperm l.succ) (fun l ↦ A l.succ) A_ro (fun l ↦ c l.succ) P1
    let σ0 : ℤ := pauliCommSign (A 0) P1
    refine ⟨ε0 * ε1 * ε', σ0 * σ', ?_, ?_, ?_, ?_, ?_⟩
    · rcases hε0 with rfl | rfl <;> rcases hε1 with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
    · rcases pauliCommSign_eq_one_or_neg_one (A 0) P1 with h0 | h0 <;>
        rcases hσ' with h1 | h1 <;> simp [σ0, h0, h1]
    · intro hA hAro
      have hA0 : A 0 = fun _ ↦ .I := congr_fun hA 0
      have hAtail : (fun l : Fin L ↦ A l.succ) = fun _ _ ↦ .I :=
        funext fun l ↦ congr_fun hA l.succ
      rw [show σ0 = 1 by simp [σ0, hA0], hσId' hAtail hAro, one_mul]
    · have h01 : (gate 0 : QubitMat N) * (cliffordStringOp (c 0) * pauliStringOp P *
          (cliffordStringOp (c 0))ᴴ) * (gate 0 : QubitMat N)ᴴ =
          ((ε0 * ε1 : ℤ) : ℂ) • pauliStringOp P1 := by
        rw [hc0, Matrix.mul_smul, Matrix.smul_mul, hg0, smul_smul, Int.cast_mul]
      rw [shallowTwirledPostUnitary_succ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ) *
              (gate 0 : QubitMat N) * cliffordStringOp (c 0)) * pauliStringOp P *
            ((cliffordStringOp (c 0))ᴴ * ((gate 0 : QubitMat N)ᴴ *
              (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ))ᴴ))
          = shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ) *
              ((gate 0 : QubitMat N) * (cliffordStringOp (c 0) * pauliStringOp P *
                (cliffordStringOp (c 0))ᴴ) * (gate 0 : QubitMat N)ᴴ) *
              (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ))ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = ((ε0 * ε1 : ℤ) : ℂ) • (shallowTwirledPostUnitary (fun l ↦ gate l.succ)
              (fun l ↦ c l.succ) * pauliStringOp P1 *
              (shallowTwirledPostUnitary (fun l ↦ gate l.succ) (fun l ↦ c l.succ))ᴴ) := by
            rw [h01, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((ε0 * ε1 * ε' : ℤ) : ℂ) • pauliStringOp (twirlFinalPauli gatePerm c P) := by
            rw [ihPost, smul_smul, twirlFinalPauli]; push_cast; rfl
    · have heasy0 : lastOnlyEasyNoise (L + 1) (krausConjLinearMap (pauliStringOp A_ro)) 0 =
          LinearMap.id := lastOnlyEasyNoise_castSucc _ 0
      have h01 : (gate 0 : QubitMat N) *
          lastOnlyEasyNoise (L + 1) (krausConjLinearMap (pauliStringOp A_ro)) 0
            (cliffordStringOp (c 0) * pauliStringOp P * (cliffordStringOp (c 0))ᴴ) *
          (gate 0 : QubitMat N)ᴴ = ((ε0 * ε1 : ℤ) : ℂ) • pauliStringOp P1 := by
        rw [heasy0, LinearMap.id_apply, hc0, Matrix.mul_smul, Matrix.smul_mul, hg0, smul_smul,
          Int.cast_mul]
      rw [twirledGeneralPhysMap_succ, h01, map_smul, krausConjLinearMap_apply,
        pauliStringOp_conjTranspose, pauliStringOp_conj_pauliStringOp, smul_smul,
        lastOnlyEasyNoise_succ_tail, map_smul, ihPhys, smul_smul, twirlFinalPauli]
      congr 1; push_cast; ring

private lemma correlatedPauli_pauliWeight_ne_zero_of_dominant_id {N L : ℕ} {Ω : Type*} [Fintype Ω]
    (gate : Fin L → QubitUnitary N) (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (p : Ω → ℝ) (pLayer : Ω → Fin L → PauliString N) (pRo : Ω → PauliString N)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hdom : ∃ ω₀ : Ω, pLayer ω₀ = (fun _ _ ↦ .I) ∧ pRo ω₀ = (fun _ ↦ .I) ∧ (1 / 2 : ℝ) < p ω₀)
    (P : PauliString N) :
    (correlatedPauliNoisyEnsemble N L p pLayer pRo gate).pauliWeight P ≠ 0 := by
  let E_eff := correlatedPauliNoisyEnsemble N L p pLayer pRo gate
  have hscr : E_eff.IsLocallyCliffordScrambled :=
    isLocallyCliffordScrambled_correlatedPauliNoisyEnsemble N L p pLayer pRo gate
  obtain ⟨ω₀, hL0, hR0, hgt⟩ := hdom
  have hterm : ∀ c : Fin (L + 1) → Fin N → Clifford1,
      ∃ t : ℝ, 0 ≤ t ∧
        (∀ _ : ∀ j : Fin N, twirlFinalPauli gatePerm c P j = .I ∨
          twirlFinalPauli gatePerm c P j = .Z, 0 < t) ∧
        (E_eff.weight c : ℂ) *
          ((basisProj (fun _ ↦ 0) * E_eff.postChannel c (pauliStringOp P)).trace *
            (basisProj (fun _ ↦ 0) * E_eff.physChannel c (pauliStringOp P)).trace) = (t : ℂ) := by
    intro c
    let Q := twirlFinalPauli gatePerm c P
    have hact (ω : Ω) := twirledPauliTraj_post_phys_action gate gatePerm hperm
      (pLayer ω) (pRo ω) c P
    choose ε σ hε hσ hσId hpost hphys using hact
    let ε0 : ℤ := ε ω₀
    have hε0 : ε0 = 1 ∨ ε0 = -1 := hε ω₀
    have hε_eq (ω : Ω) : (ε ω : ℂ) = (ε0 : ℂ) := by
      have heq : ((ε ω : ℂ) • pauliStringOp Q) = ((ε0 : ℂ) • pauliStringOp Q) :=
        (hpost ω).symm.trans (hpost ω₀)
      have htr := congrArg (fun M ↦ (M * pauliStringOp Q).trace) heq
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliStringOp_mul_self,
        trace_one_qubit] at htr
      exact mul_right_cancel₀ (pow_ne_zero N (by norm_num)) htr
    have hσ0 : σ ω₀ = 1 := hσId ω₀ hL0 hR0
    let r : ℝ := ∑ ω : Ω, p ω * (σ ω : ℝ)
    have hr_pos : 0 < r := by
      have hnonneg (ω : Ω) : 0 ≤ p ω * ((σ ω : ℝ) + 1) := by
        have hge : (0 : ℝ) ≤ (σ ω : ℝ) + 1 := by
          rcases hσ ω with h1 | h1 <;> rw [h1] <;> norm_num
        exact mul_nonneg (hp ω) hge
      have hle : p ω₀ * ((σ ω₀ : ℝ) + 1) ≤ ∑ ω : Ω, p ω * ((σ ω : ℝ) + 1) :=
        Finset.single_le_sum (fun ω _ ↦ hnonneg ω) (Finset.mem_univ ω₀)
      have hsum_eq : ∑ ω : Ω, p ω * ((σ ω : ℝ) + 1) = r + 1 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum]; rfl
      have h0 : p ω₀ * ((σ ω₀ : ℝ) + 1) = 2 * p ω₀ := by rw [hσ0]; ring
      linarith
    have hpost' : E_eff.postChannel c (pauliStringOp P) = (ε0 : ℂ) • pauliStringOp Q := by
      simpa [E_eff, correlatedPauliNoisyEnsemble_def, Q, ε0] using hpost ω₀
    have hphys' : E_eff.physChannel c (pauliStringOp P) =
        ((ε0 : ℂ) * (r : ℂ)) • pauliStringOp Q := by
      simp only [E_eff, correlatedPauliNoisyEnsemble_def, mkShallowEnsemble_physChannel,
        correlatedPauliPhysMap_apply]
      have hω (ω : Ω) : (p ω : ℂ) • twirledGeneralPhysMap gate c
          (fun l ↦ krausConjLinearMap (pauliStringOp (pLayer ω l)))
          (lastOnlyEasyNoise L (krausConjLinearMap (pauliStringOp (pRo ω)))) (pauliStringOp P) =
          ((ε0 : ℂ) * ((p ω : ℂ) * (σ ω : ℂ))) • pauliStringOp Q := by
        rw [hphys ω, smul_smul, Int.cast_mul, hε_eq ω]; congr 1; ring
      simp_rw [hω, ← Finset.sum_smul]
      congr 1
      simp only [r, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
    have htrQ : (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
        (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace =
        if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0 := by
      rw [trace_basisProj_mul, pauliStringOp_apply]
      have hsite (j : Fin N) : pauliMat (Q j) 0 0 = if Q j = .I ∨ Q j = .Z then 1 else 0 := by
        cases Q j <;> simp
      simp_rw [hsite]
      by_cases hIZ : ∀ j : Fin N, Q j = .I ∨ Q j = .Z
      · simp [hIZ]
      · simp only [hIZ, ↓reduceIte]
        push Not at hIZ
        obtain ⟨j, hj⟩ := hIZ
        have hz : (∏ k : Fin N, (if Q k = .I ∨ Q k = .Z then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.1, hj.2])
        rw [hz, mul_zero]
    let w : ℝ := (24 : ℝ)⁻¹ ^ ((L + 1) * N)
    have hw : 0 < w := by positivity
    have hε2 : (ε0 : ℂ) * (ε0 : ℂ) = 1 := by rcases hε0 with h | h <;> rw [h] <;> norm_num
    refine ⟨w * r * (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0), by positivity, ?_, ?_⟩
    · intro hIZ
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hIZ h, mul_one]
      exact mul_pos hw hr_pos
    · rw [hpost', hphys', Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      have hwt : (E_eff.weight c : ℂ) = (w : ℂ) := by
        simp [E_eff, correlatedPauliNoisyEnsemble_def, w]
      rw [hwt]
      calc (w : ℂ) * ((ε0 : ℂ) * (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
              (((ε0 : ℂ) * (r : ℂ)) * (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace))
          = (w : ℂ) * (r : ℂ) * ((ε0 : ℂ) * (ε0 : ℂ)) *
              ((basisProj (fun _ ↦ 0) * pauliStringOp Q).trace *
                (basisProj (fun _ ↦ 0) * pauliStringOp Q).trace) := by ring
        _ = (w : ℂ) * (r : ℂ) * (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0) := by
            rw [hε2, mul_one, htrQ]
        _ = ((w * r * (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0) : ℝ) : ℂ) := by
            split_ifs <;> simp
  choose t ht_nonneg ht_pos ht_eq using hterm
  obtain ⟨c0, hc0⟩ := exists_clifford_to_IZ gatePerm P
  have hsum_pos : 0 < ∑ c : Fin (L + 1) → Fin N → Clifford1, t c :=
    lt_of_lt_of_le (ht_pos c0 hc0)
      (Finset.single_le_sum (fun c _ ↦ ht_nonneg c) (Finset.mem_univ c0))
  change E_eff.pauliWeight P ≠ 0
  rw [E_eff.pauliWeight_eq_zero_ket hscr.isBasisFlipInvariant P]
  have hcirc : E_eff.circuits = Finset.univ := by
    simp [E_eff, correlatedPauliNoisyEnsemble_def]
  rw [hcirc]
  simp_rw [ht_eq, ← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hsum_pos)

/-! ### 2. Witness 1: Coherent Over-Rotation (`thm_noise_coherent_errors`) -/

private lemma pauliTwirlProb_pauliRot {N : ℕ} {I₀ P : PauliString N} (hI : I₀ = fun _ ↦ .I)
    (hP : P ≠ I₀) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (A : PauliString N) :
    pauliTwirlProb (krausConjLinearMap
        ((a : ℂ) • pauliStringOp I₀ + ((b : ℂ) * Complex.I) • pauliStringOp P)) A =
      if A = I₀ then a ^ 2 else if A = P then b ^ 2 else 0 := by
  have hU : ((a : ℂ) • pauliStringOp I₀ + ((b : ℂ) * Complex.I) • pauliStringOp P) ∈
      QubitUnitary N :=
    pauliIdRot_mem_unitaryGroup hI (Complex.ofReal_im a) (Complex.ofReal_im b)
      (by exact_mod_cast hab) P
  rw [pauliTwirlProb_unitary hU, pauliCoeff_add,
    pauliCoeff_smul, pauliCoeff_smul, pauliCoeff_pauliStringOp, pauliCoeff_pauliStringOp]
  by_cases hA1 : A = I₀
  · subst hA1; simp [hP.symm, Complex.normSq_ofReal, sq]
  · by_cases hA2 : A = P
    · subst hA2; simp [hP, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, sq]
    · simp [hA1, hA2]

private lemma pauliEig_pauliRot_pos {N : ℕ} {I₀ P : PauliString N} (hI : I₀ = fun _ ↦ .I)
    (hP : P ≠ I₀) {a b : ℝ} (hb : b ^ 2 < a ^ 2) (Q : PauliString N) :
    0 < pauliEig (fun A ↦ if A = I₀ then a ^ 2 else if A = P then b ^ 2 else 0) Q := by
  have hsplit : pauliEig (fun A ↦ if A = I₀ then a ^ 2 else if A = P then b ^ 2 else 0) Q =
      a ^ 2 * (pauliCommSign I₀ Q : ℝ) + b ^ 2 * (pauliCommSign P Q : ℝ) := by
    rw [pauliEig, ← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : (if I₀ = I₀ then a ^ 2 else if I₀ = P then b ^ 2 else 0) *
        (pauliCommSign I₀ Q : ℝ) = a ^ 2 * (pauliCommSign I₀ Q : ℝ) := by simp
    have h2 : ∑ A ∈ Finset.univ.erase I₀,
        (if A = I₀ then a ^ 2 else if A = P then b ^ 2 else 0) * (pauliCommSign A Q : ℝ) =
        b ^ 2 * (pauliCommSign P Q : ℝ) := by
      rw [sum_eq_single P]
      · simp [hP]
      · intro A hA hAP
        have hAI : A ≠ I₀ := (Finset.mem_erase.mp hA).1
        simp [hAI, hAP]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨hP, Finset.mem_univ P⟩)).elim
    rw [h1, h2]
  have hI_sign : pauliCommSign I₀ Q = 1 := by subst hI; exact pauliCommSign_id_left Q
  rw [hsplit, hI_sign, Int.cast_one, mul_one]
  rcases pauliCommSign_eq_one_or_neg_one P Q with hs | hs <;> rw [hs] <;> norm_num <;> nlinarith

private lemma pauliString2_II_eq : (![.I, .I] : PauliString 2) = fun _ ↦ .I := by
  ext i; fin_cases i <;> rfl

private lemma pauliString2_XI_ne_II : (![.X, .I] : PauliString 2) ≠ ![.I, .I] := fun h ↦ by
  have := congr_fun h 0; contradiction

private lemma pauliString2_ZI_ne_II : (![.Z, .I] : PauliString 2) ≠ ![.I, .I] := fun h ↦ by
  have := congr_fun h 0; contradiction

/-- Unconditional, non-degenerate joint-hypothesis witness for `thm_noise_coherent_errors`
(`thm:noise`) on `N = 2, L = 1` with CNOT entangling layer, coherent $X$-axis over-rotation
`errUnitary 0`, and coherent $Z$-axis readout over-rotation `errReadout`. -/
theorem coherentOverRotationWitness_thm_noise :
    let gate : Fin 1 → QubitUnitary 2 := ![⟨cnotMat, cnotMat_properties.2.2⟩]
    let gatePerm : Fin 1 → Equiv.Perm (PauliString 2) := ![cnotPauliPerm]
    let errUnitary : Fin 1 → QubitUnitary 2 :=
      ![⟨(4 / 5 : ℂ) • pauliStringOp ![.I, .I] +
          ((3 / 5 : ℂ) * Complex.I) • pauliStringOp ![.X, .I],
        pauliIdRot_mem_unitaryGroup (by ext i; fin_cases i <;> rfl)
          (by norm_num) (by norm_num) (by norm_num) ![.X, .I]⟩]
    let errReadout : QubitUnitary 2 :=
      ⟨(12 / 13 : ℂ) • pauliStringOp ![.I, .I] +
        ((5 / 13 : ℂ) * Complex.I) • pauliStringOp ![.Z, .I],
       pauliIdRot_mem_unitaryGroup (by ext i; fin_cases i <;> rfl)
         (by norm_num) (by norm_num) (by norm_num) ![.Z, .I]⟩
    let hardNoise : Fin 1 → QubitMap 2 :=
      fun l ↦ krausConjLinearMap (errUnitary l : QubitMat 2)
    let easyNoise : Fin 2 → QubitMap 2 :=
      lastOnlyEasyNoise 1 (krausConjLinearMap (errReadout : QubitMat 2))
    let E_phys := twirledGeneralNoisyEnsemble 2 1 gate hardNoise easyNoise
    let pLayer : Fin 1 → PauliString 2 → ℝ := fun l ↦ pauliTwirlProb (hardNoise l)
    let pRo : PauliString 2 → ℝ := pauliTwirlProb (krausConjLinearMap (errReadout : QubitMat 2))
    let E_eff := twirledGeneralNoisyEnsemble 2 1 gate
      (fun l ↦ stochasticPauliChannel (pLayer l))
      (lastOnlyEasyNoise 1 (stochasticPauliChannel pRo))
    (∀ l, IsPauliPermGate (gate l : QubitMat 2) (gatePerm l)) ∧
    (∀ l A, 0 ≤ pLayer l A) ∧ (∀ l, ∑ A : PauliString 2, pLayer l A = 1) ∧
    (∀ A, 0 ≤ pRo A) ∧ (∑ A : PauliString 2, pRo A = 1) ∧
    pLayer 0 ![.I, .I] = 16 / 25 ∧ pLayer 0 ![.X, .I] = 9 / 25 ∧
    pRo ![.I, .I] = 144 / 169 ∧ pRo ![.Z, .I] = 25 / 169 ∧
    (∀ ρ, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ) ∧
    (∀ P, E_phys.pauliWeight P = E_eff.pauliWeight P) ∧
    (∀ P : PauliString 2, E_eff.pauliWeight P ≠ 0) ∧
    (∀ (ρ O : QubitMat 2), ((2 : ℂ) ^ 2)⁻¹ * ∑ P : PauliString 2,
      (E_eff.pauliWeight P)⁻¹ * (E_phys.shadowChannel ρ * pauliStringOp P).trace *
        (O * pauliStringOp P).trace = (ρ * O).trace) := by
  intro gate gatePerm errUnitary errReadout hardNoise easyNoise E_phys pLayer pRo E_eff
  have hperm : ∀ l : Fin 1, IsPauliPermGate (gate l : QubitMat 2) (gatePerm l) := by
    intro l
    rw [Fin.fin_one_eq_zero l]
    exact (isPauliPermGate_iff _ _).mpr fun P ↦ by
      simpa [gate, gatePerm, cnotMat_properties.2.1] using
        (cnotMat_kronecker_conj_pauliStringOp P).1
  have hmain := thm_noise_coherent_errors gate gatePerm hperm errUnitary errReadout
  have hII := pauliString2_II_eq
  have hXI_ne := pauliString2_XI_ne_II
  have hZI_ne := pauliString2_ZI_ne_II
  have hpLayer_eval : pLayer 0 = fun A : PauliString 2 ↦
      if A = ![.I, .I] then (4 / 5 : ℝ) ^ 2 else if A = ![.X, .I] then (3 / 5 : ℝ) ^ 2 else 0 :=
    funext fun A ↦ by
      simpa [pLayer, hardNoise, errUnitary] using
        pauliTwirlProb_pauliRot hII hXI_ne (a := 4 / 5) (b := 3 / 5) (by norm_num) A
  have hpRo_eval : pRo = fun A : PauliString 2 ↦
      if A = ![.I, .I] then (12 / 13 : ℝ) ^ 2 else if A = ![.Z, .I] then (5 / 13 : ℝ) ^ 2 else 0 :=
    funext fun A ↦ by
      simpa [pRo, errReadout] using
        pauliTwirlProb_pauliRot hII hZI_ne (a := 12 / 13) (b := 5 / 13) (by norm_num) A
  have hpLayer0_II : pLayer 0 ![.I, .I] = 16 / 25 := by rw [hpLayer_eval]; norm_num
  have hpLayer0_XI : pLayer 0 ![.X, .I] = 9 / 25 := by
    rw [hpLayer_eval]; simp [hXI_ne]; norm_num
  have hpRo_II : pRo ![.I, .I] = 144 / 169 := by rw [hpRo_eval]; norm_num
  have hpRo_ZI : pRo ![.Z, .I] = 25 / 169 := by
    rw [hpRo_eval]; simp [hZI_ne]; norm_num
  have hEigLayer : ∀ (l : Fin 1) (Q : PauliString 2), 0 < pauliEig (pLayer l) Q := by
    intro l Q
    rw [Fin.fin_one_eq_zero l, hpLayer_eval]
    exact pauliEig_pauliRot_pos hII hXI_ne (by norm_num) Q
  have hEigRo : ∀ Q : PauliString 2, 0 < pauliEig pRo Q := by
    intro Q
    rw [hpRo_eval]
    exact pauliEig_pauliRot_pos hII hZI_ne (by norm_num) Q
  have hω : ∀ P : PauliString 2, E_eff.pauliWeight P ≠ 0 :=
    twirledStochastic_pauliWeight_ne_zero gate gatePerm hperm pLayer hmain.1 hEigLayer
      pRo hmain.2.2.1 hEigRo
  exact ⟨hperm, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hpLayer0_II, hpLayer0_XI,
    hpRo_II, hpRo_ZI, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, hω, hmain.2.2.2.2.2.2 hω⟩

/-! ### 3. Witness 2: Time-Dependent Divisible Dephasing (`rc2` & `thm_timeNoise_unbiased`) -/

private noncomputable def dephasingProb (Δ : ℝ) (A : PauliString 2) : ℝ :=
  if A = ![.I, .I] then (1 + Real.exp (-Δ)) / 2
  else if A = ![.Z, .I] then (1 - Real.exp (-Δ)) / 2 else 0

private lemma dephasingProb_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (A : PauliString 2) :
    0 ≤ dephasingProb Δ A := by
  have hexp_pos : 0 < Real.exp (-Δ) := Real.exp_pos _
  have hexp_le : Real.exp (-Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  dsimp only [dephasingProb]
  split_ifs <;> linarith

private lemma sum_dephasingProb (Δ : ℝ) : ∑ A : PauliString 2, dephasingProb Δ A = 1 := by
  have hne : (![.Z, .I] : PauliString 2) ≠ ![.I, .I] := fun h ↦ by
    have := congr_fun h 0; contradiction
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (![.I, .I] : PauliString 2)),
    sum_eq_single ![.Z, .I]]
  · simp [dephasingProb, hne]; ring
  · intro A hA hAZ
    have hAI : A ≠ ![.I, .I] := (Finset.mem_erase.mp hA).1
    simp [dephasingProb, hAI, hAZ]
  · intro h; exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim

private lemma pauliEig_dephasingProb (Δ : ℝ) (Q : PauliString 2) :
    pauliEig (dephasingProb Δ) Q =
      if Q 0 = .I ∨ Q 0 = .Z then 1 else Real.exp (-Δ) := by
  have hne : (![.Z, .I] : PauliString 2) ≠ ![.I, .I] := fun h ↦ by
    have := congr_fun h 0; contradiction
  have hsplit : pauliEig (dephasingProb Δ) Q =
      dephasingProb Δ ![.I, .I] * (pauliCommSign ![.I, .I] Q : ℝ) +
        dephasingProb Δ ![.Z, .I] * (pauliCommSign ![.Z, .I] Q : ℝ) := by
    rw [pauliEig, ← Finset.add_sum_erase _ _ (Finset.mem_univ (![.I, .I] : PauliString 2))]
    congr 1
    rw [sum_eq_single ![.Z, .I]]
    · intro A hA hAZ
      have hAI : A ≠ ![.I, .I] := (Finset.mem_erase.mp hA).1
      simp [dephasingProb, hAI, hAZ]
    · intro h; exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
  have hI : pauliCommSign ![.I, .I] Q = 1 := by
    rw [show (![.I, .I] : PauliString 2) = fun _ ↦ .I by ext i; fin_cases i <;> rfl]
    exact pauliCommSign_id_left Q
  have hZ : pauliCommSign ![.Z, .I] Q = if Q 0 = .I ∨ Q 0 = .Z then 1 else -1 := by
    rw [pauliCommSign_def, Fin.prod_univ_two]
    cases Q 0 <;> simp
  rw [hsplit, hI, hZ]
  simp only [dephasingProb, ↓reduceIte, hne, Int.cast_one, mul_one]
  split_ifs <;> simp <;> ring

private lemma dephasingMap_isDivisible :
    IsDivisibleDynamicalMap (fun t₂ t₁ : ℝ ↦ stochasticPauliChannel (dephasingProb (t₂ - t₁))) := by
  rw [isDivisibleDynamicalMap_iff]
  refine ⟨fun t ↦ ?_, fun s t u hst htu ↦ ?_, fun s t hst ↦ ?_⟩
  · ext ρ x y
    rw [sub_self, stochasticPauliChannel_apply (dephasingProb_nonneg le_rfl),
      sum_eq_single (![.I, .I] : PauliString 2)]
    · have hI : pauliStringOp (![.I, .I] : PauliString 2) = 1 := by
        rw [show (![.I, .I] : PauliString 2) = fun _ ↦ .I by ext i; fin_cases i <;> rfl,
          pauliStringOp_id]
      simp [dephasingProb, hI]
    · intro A _ hAI
      have hAZ : dephasingProb 0 A = 0 := by
        dsimp only [dephasingProb]; split_ifs with h1 h2 <;> simp [hAI] at h1 ⊢
      simp [hAZ]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hsu : s ≤ u := le_trans hst htu
    have hpauli (Q : PauliString 2) :
        stochasticPauliChannel (dephasingProb (u - s)) (pauliStringOp Q) =
          (stochasticPauliChannel (dephasingProb (u - t))).comp
            (stochasticPauliChannel (dephasingProb (t - s))) (pauliStringOp Q) := by
      simp only [LinearMap.comp_apply,
        stochasticPauliChannel_apply_pauliStringOp (dephasingProb_nonneg (sub_nonneg.mpr hsu)),
        stochasticPauliChannel_apply_pauliStringOp (dephasingProb_nonneg (sub_nonneg.mpr hst)),
        map_smul,
        stochasticPauliChannel_apply_pauliStringOp (dephasingProb_nonneg (sub_nonneg.mpr htu)),
        smul_smul, pauliEig_dephasingProb]
      congr 1
      by_cases hQ : Q 0 = .I ∨ Q 0 = .Z
      · simp [hQ]
      · simp only [hQ, ↓reduceIte, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; ring
    ext ρ x y
    conv_lhs => rw [pauli_basis_expansion ρ]
    conv_rhs => rw [pauli_basis_expansion ρ]
    simp only [map_smul, map_sum, hpauli]
  · exact isQuantumChannel_stochasticPauliChannel
      (dephasingProb_nonneg (sub_nonneg.mpr hst)) (sum_dephasingProb _)

/-- Unconditional, non-degenerate joint-hypothesis witness for `IsDivisibleDynamicalMap`,
`rc2_timeDependent_markovian_twirling`, and `thm_timeNoise_unbiased` on `N = 2, L = 2` with
`t = ![0, 1, 3]`, brickwork CNOT layers, and two-parameter CP-divisible dephasing `Φ`. -/
theorem divisibleChannelWitness_rc2_and_thm :
    let t : Fin 3 → ℝ := ![0, 1, 3]
    let gate : Fin 2 → QubitUnitary 2 :=
      fun _ ↦ ⟨evenBrickworkCNOT 2, evenBrickworkCNOT_mem_unitaryGroup 2⟩
    let gatePerm : Fin 2 → Equiv.Perm (PauliString 2) := fun _ ↦ evenBrickworkPauliPerm 2
    let easyNoise : Fin 3 → QubitMap 2 := fun _ ↦ LinearMap.id
    let Φ : ℝ → ℝ → QubitMap 2 := fun t₂ t₁ ↦ stochasticPauliChannel fun A : PauliString 2 ↦
      if A = ![.I, .I] then (1 + Real.exp (-(t₂ - t₁))) / 2
      else if A = ![.Z, .I] then (1 - Real.exp (-(t₂ - t₁))) / 2 else 0
    let hardNoise : Fin 2 → QubitMap 2 := fun l ↦ Φ (t l.succ) (t l.castSucc)
    let E_phys := twirledGeneralNoisyEnsemble 2 2 gate hardNoise easyNoise
    let pLayer : Fin 2 → PauliString 2 → ℝ :=
      fun l ↦ pauliTwirlProb (effRoundNoise gate hardNoise easyNoise l)
    let pRo : PauliString 2 → ℝ := pauliTwirlProb (easyNoise (Fin.last 2))
    let E_eff := twirledGeneralNoisyEnsemble 2 2 gate
      (fun l ↦ stochasticPauliChannel (pLayer l))
      (lastOnlyEasyNoise 2 (stochasticPauliChannel pRo))
    IsDivisibleDynamicalMap Φ ∧ Monotone t ∧ pLayer 0 ≠ pLayer 1 ∧
    (∀ l A, 0 ≤ pLayer l A) ∧ (∀ l, ∑ A : PauliString 2, pLayer l A = 1) ∧
    (∀ A, 0 ≤ pRo A) ∧ (∑ A : PauliString 2, pRo A = 1) ∧
    E_eff.IsLocallyCliffordScrambled ∧
    (∀ (c : Fin 3 → Fin 2 → Clifford1) (ρ : QubitMat 2),
      (((4 : ℂ) ^ 2)⁻¹ ^ 2) • ∑ R : Fin 2 → PauliString 2,
        twirledGeneralPhysMap gate (twirlCompilePerm gatePerm R c) hardNoise easyNoise ρ =
      twirledGeneralPhysMap gate c (fun l ↦ stochasticPauliChannel (pLayer l))
        (lastOnlyEasyNoise 2 (easyNoise (Fin.last 2))) ρ) ∧
    (∀ ρ, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ) ∧
    (∀ P, E_phys.pauliWeight P = E_eff.pauliWeight P) ∧
    (∀ P : PauliString 2, E_eff.pauliWeight P ≠ 0) ∧
    (∀ (ρ O : QubitMat 2), ((2 : ℂ) ^ 2)⁻¹ * ∑ P : PauliString 2,
      (E_eff.pauliWeight P)⁻¹ * (E_phys.shadowChannel ρ * pauliStringOp P).trace *
        (O * pauliStringOp P).trace = (ρ * O).trace) ∧
    (∀ {K : ℕ} (_ : 2 ≤ K) {ρ : QubitMat 2} (_ : Matrix.IsDensityMatrix ρ),
      let S := ∑ shots ∈ Fintype.piFinset
          (fun _ : Fin K ↦ E_phys.circuits ×ˢ (Finset.univ : Finset (Fin 2 → Fin 2))),
        (∏ k : Fin K, ((E_phys.weight (shots k).1 : ℂ) *
          E_phys.outcomeProb (shots k).1 (shots k).2 ρ)) • E_phys.twoCopyUStatistic K shots
      S = ρ ⊗ₖ ρ ∧ (Matrix.kroneckerComm ℂ (Fin 2 → Fin 2) (Fin 2 → Fin 2) * S).trace =
        (ρ * ρ).trace) := by
  intro t gate gatePerm easyNoise Φ hardNoise E_phys pLayer pRo E_eff
  have hΦ : IsDivisibleDynamicalMap Φ := dephasingMap_isDivisible
  have ht : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hperm : ∀ l : Fin 2, IsPauliPermGate (gate l : QubitMat 2) (gatePerm l) :=
    fun _ ↦ isPauliPermGate_evenBrickworkCNOT 2
  have heasy : ∀ l : Fin 3, IsQuantumChannel (easyNoise l) :=
    fun _ ↦ QuantumInformation.isQuantumChannel_id
  have hrc2 := rc2_timeDependent_markovian_twirling Φ hΦ t ht gate gatePerm hperm easyNoise heasy
  have hthm := thm_timeNoise_unbiased Φ hΦ t ht gate gatePerm hperm easyNoise heasy
  have hpLayer_eq (l : Fin 2) : pLayer l = dephasingProb (t l.succ - t l.castSucc) := by
    funext A
    have hdt : 0 ≤ t l.succ - t l.castSucc :=
      sub_nonneg.mpr (ht (Fin.le_def.mpr (Nat.le_succ l.val)))
    have heff : effRoundNoise gate hardNoise easyNoise l = hardNoise l :=
      effRoundNoise_eq_hardNoise_of_ideal_easy gate hardNoise easyNoise l rfl
    dsimp only [pLayer]
    rw [heff]
    exact pauliTwirlProb_stochasticPauliChannel (dephasingProb_nonneg hdt) A
  have hp_ne : pLayer 0 ≠ pLayer 1 := by
    intro heq
    have h0 := congr_fun heq ![.I, .I]
    rw [hpLayer_eq 0, hpLayer_eq 1] at h0
    have ht01 : t (0 : Fin 2).succ - t (0 : Fin 2).castSucc = 1 := by norm_num [t]
    have ht12 : t (1 : Fin 2).succ - t (1 : Fin 2).castSucc = 2 := by norm_num [t]
    rw [ht01, ht12] at h0
    simp only [dephasingProb, ↓reduceIte] at h0
    have hexp : Real.exp (-1) = Real.exp (-2) := by linarith
    linarith [Real.exp_injective hexp]
  have hpRo_eq : pRo = fun A : PauliString 2 ↦ if A = fun _ ↦ .I then 1 else 0 := by
    funext A
    dsimp only [pRo, easyNoise]
    rw [← stochasticPauliChannel_delta_id 2]
    exact pauliTwirlProb_stochasticPauliChannel (fun B ↦ by split_ifs <;> norm_num) A
  have hEigLayer : ∀ (l : Fin 2) (Q : PauliString 2), 0 < pauliEig (pLayer l) Q := by
    intro l Q
    rw [hpLayer_eq l, pauliEig_dephasingProb]
    split_ifs <;> [norm_num; exact Real.exp_pos _]
  have hEigRo : ∀ Q : PauliString 2, 0 < pauliEig pRo Q := by
    intro Q
    rw [hpRo_eq, pauliEig, sum_eq_single (fun _ : Fin 2 ↦ .I)]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hω : ∀ P : PauliString 2, E_eff.pauliWeight P ≠ 0 :=
    twirledStochastic_pauliWeight_ne_zero gate gatePerm hperm pLayer hthm.1 hEigLayer
      pRo hthm.2.2.1 hEigRo
  have hrest := hthm.2.2.2.2.2.2.2 hω
  exact ⟨hΦ, ht, hp_ne, hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2.1, hthm.2.2.2.2.1,
    hrc2.2.2, hthm.2.2.2.2.2.1, hthm.2.2.2.2.2.2.1, hω, hrest.1, hrest.2⟩

/-! ### 4. Witness 3: Quantum-Memory Non-Markovian Noise (`thm_nonMarkovian_unbiased`) -/

private lemma isQuantumChannel_krausConj_of_ct_mul {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : Kᴴ * K = 1) :
    IsQuantumChannel (krausConjLinearMap K) := by
  refine isQuantumChannel_iff.mpr ⟨isCPMap_conj K, fun M ↦ ?_⟩
  rw [krausConjLinearMap_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hK, Matrix.one_mul]

private lemma sysBlock_kron_local {N : ℕ} {E : Type*} (X : QubitMat N) (σ : Matrix E E ℂ)
    (e₁ e₂ : E) : sysBlock (X ⊗ₖ σ) e₁ e₂ = σ e₁ e₂ • X := by
  ext s₁ s₂; simp [sysBlock_apply, mul_comm]

private lemma sysBlock_add_local {N : ℕ} {E : Type*} (M₁ M₂ : JointMat N E) (e₁ e₂ : E) :
    sysBlock (M₁ + M₂) e₁ e₂ = sysBlock M₁ e₁ e₂ + sysBlock M₂ e₁ e₂ := by
  ext s₁ s₂; simp [sysBlock_apply]

private lemma sysBlock_smul_local {N : ℕ} {E : Type*} (z : ℂ) (M : JointMat N E) (e₁ e₂ : E) :
    sysBlock (z • M) e₁ e₂ = z • sysBlock M e₁ e₂ := by
  ext s₁ s₂; simp [sysBlock_apply]

private lemma sysBlock_one_local {N : ℕ} {E : Type*} [DecidableEq E] (e₁ e₂ : E) :
    sysBlock (1 : JointMat N E) e₁ e₂ = if e₁ = e₂ then 1 else 0 := by
  ext s₁ s₂
  simp only [sysBlock_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases he : e₁ = e₂ <;> simp [he, and_comm, Matrix.one_apply]

private lemma isPauliPermGate_cnot_fin1 :
    let gate : Fin 1 → QubitUnitary 2 := ![⟨cnotMat, cnotMat_properties.2.2⟩]
    let gatePerm : Fin 1 → Equiv.Perm (PauliString 2) := ![cnotPauliPerm]
    ∀ l : Fin 1, IsPauliPermGate (gate l : QubitMat 2) (gatePerm l) := by
  intro gate gatePerm l
  rw [Fin.fin_one_eq_zero l]
  exact (isPauliPermGate_iff _ _).mpr fun P ↦ by
    simpa [gate, gatePerm, cnotMat_properties.2.1] using
      (cnotMat_kronecker_conj_pauliStringOp P).1

/-- Unconditional, non-degenerate joint-hypothesis witness for `thm_nonMarkovian_unbiased`
(`thm:non-markovian`, `main.tex:597-602`) on `N = 2, L = 1, E = Fin 2` with a genuinely
non-Markovian coherent system-memory interaction `U₁` and memory-controlled `Z` readout `U₂`. -/
theorem nonMarkovianQuantumMemoryWitness_thm :
    let ρE : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let gate : Fin 1 → QubitUnitary 2 := ![⟨cnotMat, cnotMat_properties.2.2⟩]
    let gatePerm : Fin 1 → Equiv.Perm (PauliString 2) := ![cnotPauliPerm]
    let U₁ : JointMat 2 (Fin 2) :=
      (4 / 5 : ℂ) • (1 : JointMat 2 (Fin 2)) +
        ((3 / 5 : ℂ) * Complex.I) • (pauliStringOp ![.X, .I] ⊗ₖ pauliMat .X)
    let U₂ : JointMat 2 (Fin 2) :=
      pauliStringOp ![.I, .I] ⊗ₖ Matrix.single 0 0 1 +
        pauliStringOp ![.Z, .I] ⊗ₖ Matrix.single 1 1 1
    let hardJoint : Fin 1 → JointMap 2 (Fin 2) := fun _ ↦ krausConjLinearMap U₁
    let easyJoint : Fin 2 → JointMap 2 (Fin 2) :=
      fun l ↦ if l = 0 then LinearMap.id else krausConjLinearMap U₂
    let E_phys := nonMarkovianNoisyEnsemble 2 1 ρE gate hardJoint easyJoint
    let p := nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint
    let E_eff := correlatedPauliNoisyEnsemble 2 1 p Prod.fst Prod.snd gate
    Matrix.IsDensityMatrix ρE ∧
    (∀ l, IsPauliPermGate (gate l : QubitMat 2) (gatePerm l)) ∧
    (∀ l, IsQuantumChannel (hardJoint l)) ∧
    (∀ l, IsQuantumChannel (easyJoint l)) ∧
    p (fun _ ↦ ![.I, .I], ![.I, .I]) = 16 / 25 ∧
    p (fun _ ↦ ![.X, .I], ![.Z, .I]) = 9 / 25 ∧
    p (fun _ ↦ ![.I, .I], ![.Z, .I]) = 0 ∧
    p (fun _ ↦ ![.X, .I], ![.I, .I]) = 0 ∧
    p (fun _ ↦ ![.I, .I], ![.I, .I]) * p (fun _ ↦ ![.X, .I], ![.Z, .I]) ≠
      p (fun _ ↦ ![.I, .I], ![.Z, .I]) * p (fun _ ↦ ![.X, .I], ![.I, .I]) ∧
    (∀ traj, 0 ≤ p traj) ∧ (∑ traj, p traj = 1) ∧ E_eff.IsLocallyCliffordScrambled ∧
    (∀ ρ : QubitMat 2, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ) ∧
    (∀ P : PauliString 2, E_phys.pauliWeight P = E_eff.pauliWeight P ∧
      E_eff.pauliWeight P ≠ 0) ∧
    (∀ ρ O : QubitMat 2, ((2 : ℂ) ^ 2)⁻¹ * ∑ P : PauliString 2,
      (E_eff.pauliWeight P)⁻¹ * (E_phys.shadowChannel ρ * pauliStringOp P).trace *
        (O * pauliStringOp P).trace = (ρ * O).trace) ∧
    (∀ (K : ℕ) (_ : 2 ≤ K) (ρ : QubitMat 2) (_ : Matrix.IsDensityMatrix ρ),
      let S := ∑ shots ∈ Fintype.piFinset
          (fun _ : Fin K ↦ E_phys.circuits ×ˢ (Finset.univ : Finset (Fin 2 → Fin 2))),
        (∏ k : Fin K, ((E_phys.weight (shots k).1 : ℂ) *
          E_phys.outcomeProb (shots k).1 (shots k).2 ρ)) • E_phys.twoCopyUStatistic K shots
      S = ρ ⊗ₖ ρ ∧ (Matrix.kroneckerComm ℂ (Fin 2 → Fin 2) (Fin 2 → Fin 2) * S).trace =
        (ρ * ρ).trace) := by
  intro ρE gate gatePerm U₁ U₂ hardJoint easyJoint E_phys p E_eff
  have hρE : Matrix.IsDensityMatrix ρE := by
    have hmul : ρEᴴ * ρE = ρE := by
      rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    exact Matrix.isDensityMatrix_iff.mpr ⟨hmul ▸ Matrix.posSemidef_conjTranspose_mul_self ρE,
      by simp [ρE, Matrix.trace]⟩
  have hperm := isPauliPermGate_cnot_fin1
  have hU₁_unit : U₁ᴴ * U₁ = 1 := by
    let K₁ : JointMat 2 (Fin 2) := pauliStringOp ![.X, .I] ⊗ₖ pauliMat .X
    have hK₁_ct : K₁ᴴ = K₁ := by
      simp [K₁, Matrix.conjTranspose_kronecker]
    have hK₁_sq : K₁ * K₁ = 1 := by
      rw [show K₁ = pauliStringOp ![.X, .I] ⊗ₖ pauliMat .X from rfl,
        ← Matrix.mul_kronecker_mul, pauliStringOp_mul_self, pauliMat_mul_self,
        Matrix.one_kronecker_one]
    have hU₁_ct : U₁ᴴ = (4 / 5 : ℂ) • (1 : JointMat 2 (Fin 2)) +
        (-((3 / 5 : ℂ) * Complex.I)) • K₁ := by
      simp only [U₁, K₁, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hK₁_ct]
      congr 1
      · congr 1; simp
      · congr 1; simp [RCLike.star_def]
    rw [hU₁_ct, show U₁ = (4 / 5 : ℂ) • (1 : JointMat 2 (Fin 2)) +
        ((3 / 5 : ℂ) * Complex.I) • K₁ from rfl, add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hK₁_sq, smul_smul]
    have hc1 : (4 / 5 : ℂ) * (4 / 5 : ℂ) +
        (-((3 / 5 : ℂ) * Complex.I)) * ((3 / 5 : ℂ) * Complex.I) = 1 := by
      linear_combination -(9 / 25 : ℂ) * Complex.I_sq
    have hc2 : (4 / 5 : ℂ) * ((3 / 5 : ℂ) * Complex.I) +
        (-((3 / 5 : ℂ) * Complex.I)) * (4 / 5 : ℂ) = 0 := by ring
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    linear_combination (if a = b then (1 : ℂ) else 0) * hc1 + K₁ a b * hc2
  have hhard : ∀ l : Fin 1, IsQuantumChannel (hardJoint l) := fun _ ↦
    isQuantumChannel_krausConj_of_ct_mul hU₁_unit
  have hU₂_unit : U₂ᴴ * U₂ = 1 := by
    have hU₂_ct : U₂ᴴ = U₂ := by
      simp only [U₂, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
        pauliStringOp_conjTranspose, Matrix.conjTranspose_single, star_one]
    have h01 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) * Matrix.single 1 1 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have h10 : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) * Matrix.single 0 0 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hsumE : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) + Matrix.single 1 1 1 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hU₂_ct]
    dsimp only [U₂]
    rw [add_mul, mul_add, mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliStringOp_mul_self,
      pauliStringOp_mul_self, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
      h01, h10, Matrix.kronecker_zero, Matrix.kronecker_zero, add_zero, zero_add, one_mul,
      ← Matrix.kronecker_add, hsumE, Matrix.one_kronecker_one]
  have heasy : ∀ l : Fin 2, IsQuantumChannel (easyJoint l) := fun l ↦ by
    dsimp only [easyJoint]
    split_ifs
    · exact isQuantumChannel_id
    · exact isQuantumChannel_krausConj_of_ct_mul hU₂_unit
  have hII := pauliString2_II_eq
  have hXI_ne := pauliString2_XI_ne_II
  have hZI_ne := pauliString2_ZI_ne_II
  have heff0 : effJointRoundNoise gate hardJoint easyJoint 0 = krausConjLinearMap U₁ := by
    ext M a b
    simp only [effJointRoundNoise_apply, Fin.castSucc_zero,
      show easyJoint 0 = LinearMap.id by simp [easyJoint], LinearMap.id_apply]
    have hinv := LinearMap.congr_fun (krausConjJoint_unitary_inv (E := Fin 2) (gate 0).2).1 M
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hinv
    rw [hinv]
  let E₁ (i : PauliString 2) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock U₁ e₁ e₂) i
  have hinst₁ (i : PauliString 2) :
      jointPauliInstrument (krausConjLinearMap U₁) i ρE = E₁ i * ρE * (E₁ i)ᴴ := by
    rw [jointPauliInstrument_of_kraus (krausConjLinearMap U₁) (fun _ : Unit ↦ U₁)
      (fun M ↦ by simp [krausConjLinearMap_apply]) i ρE, Fintype.sum_unique]
  have hblk₁ (e₁ e₂ : Fin 2) : sysBlock U₁ e₁ e₂ =
      (if e₁ = e₂ then (4 / 5 : ℂ) else 0) • pauliStringOp ![.I, .I] +
        (pauliMat .X e₁ e₂ * ((3 / 5 : ℂ) * Complex.I)) • pauliStringOp ![.X, .I] := by
    rw [show U₁ = (4 / 5 : ℂ) • (1 : JointMat 2 (Fin 2)) +
        ((3 / 5 : ℂ) * Complex.I) • (pauliStringOp ![.X, .I] ⊗ₖ pauliMat .X) from rfl,
      sysBlock_add_local, sysBlock_smul_local, sysBlock_smul_local, sysBlock_one_local,
      sysBlock_kron_local, show (1 : QubitMat 2) = pauliStringOp ![.I, .I] by rw [hII,
        pauliStringOp_id]]
    congr 1
    · by_cases he : e₁ = e₂ <;> simp [he]
    · rw [smul_smul, mul_comm]
  have hE₁_eq (i : PauliString 2) : E₁ i =
      (if i = ![.I, .I] then (4 / 5 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (if i = ![.X, .I] then ((3 / 5 : ℂ) * Complex.I) else 0) • pauliMat .X := by
    ext e₁ e₂
    simp only [E₁, Matrix.of_apply, hblk₁, pauliCoeff_add, pauliCoeff_smul,
      pauliCoeff_pauliStringOp]
    by_cases h1 : i = ![.I, .I] <;> by_cases h2 : i = ![.X, .I] <;>
      fin_cases e₁ <;> fin_cases e₂ <;> simp [h1, h2]
  have hσ₁_II :
      jointPauliInstrument (krausConjLinearMap U₁) ![.I, .I] ρE =
        (16 / 25 : ℂ) • Matrix.single 0 0 1 := by
    rw [hinst₁, hE₁_eq]
    simp only [↓reduceIte, hXI_ne.symm, zero_smul, add_zero]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ρE, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hσ₁_XI :
      jointPauliInstrument (krausConjLinearMap U₁) ![.X, .I] ρE =
        (9 / 25 : ℂ) • Matrix.single 1 1 1 := by
    rw [hinst₁, hE₁_eq]
    simp only [hXI_ne, ↓reduceIte, zero_smul, zero_add]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ρE, Matrix.mul_apply, Fin.sum_univ_two, RCLike.star_def];
      linear_combination -(9 / 25 : ℂ) * Complex.I_sq
  let E₂ (j : PauliString 2) : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock U₂ e₁ e₂) j
  have hinst₂ (j : PauliString 2) (σ : Matrix (Fin 2) (Fin 2) ℂ) :
      jointPauliInstrument (krausConjLinearMap U₂) j σ = E₂ j * σ * (E₂ j)ᴴ := by
    rw [jointPauliInstrument_of_kraus (krausConjLinearMap U₂) (fun _ : Unit ↦ U₂)
      (fun M ↦ by simp [krausConjLinearMap_apply]) j σ, Fintype.sum_unique]
  have hblk₂ (e₁ e₂ : Fin 2) : sysBlock U₂ e₁ e₂ =
      (Matrix.single (0 : Fin 2) 0 (1 : ℂ) e₁ e₂) • pauliStringOp ![.I, .I] +
        (Matrix.single (1 : Fin 2) 1 (1 : ℂ) e₁ e₂) • pauliStringOp ![.Z, .I] := by
    dsimp only [U₂]; rw [sysBlock_add_local, sysBlock_kron_local, sysBlock_kron_local]
  have hE₂_eq (j : PauliString 2) : E₂ j =
      (if j = ![.I, .I] then (1 : ℂ) else 0) • Matrix.single 0 0 1 +
        (if j = ![.Z, .I] then (1 : ℂ) else 0) • Matrix.single 1 1 1 := by
    ext e₁ e₂
    simp only [E₂, Matrix.of_apply, hblk₂, pauliCoeff_add, pauliCoeff_smul,
      pauliCoeff_pauliStringOp]
    by_cases h1 : j = ![.I, .I] <;> by_cases h2 : j = ![.Z, .I] <;>
      fin_cases e₁ <;> fin_cases e₂ <;> simp [h1, h2]
  have hp_eval (i j : PauliString 2) :
      p (fun _ ↦ i, j) =
        (E₂ j * jointPauliInstrument (krausConjLinearMap U₁) i ρE * (E₂ j)ᴴ).trace.re := by
    dsimp only [p]
    rw [nonMarkovianPauliTrajProb_def, envTrajState_succ, envTrajState_zero, heff0,
      show easyJoint (Fin.succ 0) = krausConjLinearMap U₂ by simp [easyJoint], hinst₂]
  have hp_IIII : p (fun _ ↦ ![.I, .I], ![.I, .I]) = 16 / 25 := by
    rw [hp_eval, hσ₁_II, hE₂_eq]
    simp [Matrix.trace, hZI_ne.symm]
  have hp_XIZI : p (fun _ ↦ ![.X, .I], ![.Z, .I]) = 9 / 25 := by
    rw [hp_eval, hσ₁_XI, hE₂_eq]
    simp [Matrix.trace, hZI_ne]
  have hp_IIZI : p (fun _ ↦ ![.I, .I], ![.Z, .I]) = 0 := by
    rw [hp_eval, hσ₁_II, hE₂_eq]
    simp [Matrix.trace, hZI_ne]
  have hp_XIII : p (fun _ ↦ ![.X, .I], ![.I, .I]) = 0 := by
    rw [hp_eval, hσ₁_XI, hE₂_eq]
    simp [Matrix.trace, hZI_ne.symm]
  have hp_corr : p (fun _ ↦ ![.I, .I], ![.I, .I]) * p (fun _ ↦ ![.X, .I], ![.Z, .I]) ≠
      p (fun _ ↦ ![.I, .I], ![.Z, .I]) * p (fun _ ↦ ![.X, .I], ![.I, .I]) := by
    rw [hp_IIII, hp_XIZI, hp_IIZI, hp_XIII]; norm_num
  have hmain := thm_nonMarkovian_unbiased ρE hρE gate gatePerm hperm hardJoint easyJoint hhard heasy
  have hdom : ∃ ω₀ : (Fin 1 → PauliString 2) × PauliString 2,
      Prod.fst ω₀ = (fun _ _ ↦ .I) ∧ Prod.snd ω₀ = (fun _ ↦ .I) ∧ (1 / 2 : ℝ) < p ω₀ := by
    refine ⟨(fun _ _ ↦ .I, fun _ ↦ .I), rfl, rfl, ?_⟩
    have heq : (fun (_ : Fin 1) (_ : Fin 2) ↦ PauliOp.I) = fun _ ↦ ![.I, .I] :=
      funext fun _ ↦ hII.symm
    rw [heq, ← hII, hp_IIII]; norm_num
  have hω : ∀ P : PauliString 2, E_eff.pauliWeight P ≠ 0 :=
    correlatedPauli_pauliWeight_ne_zero_of_dominant_id gate gatePerm hperm p Prod.fst Prod.snd
      hmain.1 hmain.2.1 hdom
  have hrest := hmain.2.2.2.2.2 hω
  exact ⟨hρE, hperm, hhard, heasy, hp_IIII, hp_XIZI, hp_IIZI, hp_XIII, hp_corr, hmain.1,
    hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, fun P ↦ ⟨hmain.2.2.2.2.1 P, hω P⟩, hrest.1,
    fun K hK ρ hρ ↦ hrest.2 hK hρ⟩

/-! ### 5. Witness 4: Two-Stage Environment-Kraus (`rc3` & `thm_nonMarkovian_envKraus_unbiased`) -/

/-- Unconditional, non-degenerate joint-hypothesis witness for
`thm_nonMarkovian_envKraus_unbiased`, `rc3_nonMarkovian_twoStage_twirling` (`lemma:RC3`), and
`twoStagePauliProcess_bipartiteKrausChi_eq` on `N = 2, E = Fin 2, ι₁ = Fin 2, ι₂ = Fin 2 × Fin 2`
with genuinely correlated bipartite environment Kraus channels `A` and `B`. -/
theorem nonMarkovianEnvKrausWitness_rc3_and_thm :
    let gate : Fin 1 → QubitUnitary 2 := ![⟨cnotMat, cnotMat_properties.2.2⟩]
    let gatePerm : Fin 1 → Equiv.Perm (PauliString 2) := ![cnotPauliPerm]
    let A : Fin 2 → Matrix ((Fin 2 → Fin 2) × Fin 2) (Fin 2 → Fin 2) ℂ :=
      fun a ↦ Matrix.of fun p s ↦ if p.2 = a then
        (if a = 0 then (4 / 5 : ℂ) * pauliStringOp ![.I, .I] p.1 s
        else (3 / 5 : ℂ) * pauliStringOp ![.X, .I] p.1 s) else 0
    let B : Fin 2 × Fin 2 → Matrix (Fin 2 → Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℂ :=
      fun bk ↦ Matrix.of fun s' q ↦ if q.2 = bk.1 then
        if bk = (0, 0) ∨ bk = (1, 1) then
          (if bk.1 = 0 then (12 / 13 : ℂ) else (5 / 13 : ℂ)) * pauliStringOp ![.I, .I] s' q.1
        else
          (if bk.1 = 0 then (5 / 13 : ℂ) else (12 / 13 : ℂ)) * pauliStringOp ![.Z, .I] s' q.1
      else 0
    let E_phys := envKrausNoisyEnsemble 2 gate A B
    let p : PauliString 2 × PauliString 2 → ℝ :=
      fun ij ↦ (bipartiteKrausChi A B ij.1 ij.2 ij.1 ij.2).re
    let E_eff := correlatedPauliNoisyEnsemble 2 1 p (fun ij _ ↦ ij.1) Prod.snd gate
    (∀ l, IsPauliPermGate (gate l : QubitMat 2) (gatePerm l)) ∧
    (∑ a : Fin 2, (A a)ᴴ * A a = 1) ∧
    (∑ b : Fin 2 × Fin 2, (B b)ᴴ * B b = 1) ∧
    p (![.I, .I], ![.I, .I]) = 2304 / 4225 ∧
    p (![.I, .I], ![.Z, .I]) = 400 / 4225 ∧
    p (![.X, .I], ![.Z, .I]) = 1296 / 4225 ∧
    p (![.X, .I], ![.I, .I]) = 225 / 4225 ∧
    p (![.I, .I], ![.I, .I]) * p (![.X, .I], ![.Z, .I]) ≠
      p (![.I, .I], ![.Z, .I]) * p (![.X, .I], ![.I, .I]) ∧
    (∀ U ρ, twoStagePauliProcess (bipartiteKrausChi A B) U ρ = ∑ a : Fin 2, ∑ b : Fin 2 × Fin 2,
      B b * ((U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A a * ρ * (A a)ᴴ) *
        (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ) * (B b)ᴴ) ∧
    (∀ U ρ, ((4 : ℂ) ^ 2)⁻¹ • ∑ R₁ : PauliString 2, ((4 : ℂ) ^ 2)⁻¹ • ∑ R₂ : PauliString 2,
      pauliStringOp R₂ * twoStagePauliProcess (bipartiteKrausChi A B)
        (pauliStringOp R₂ * U * pauliStringOp R₁) (pauliStringOp R₁ * ρ * pauliStringOp R₁) *
        pauliStringOp R₂ =
      ∑ i : PauliString 2, ∑ j : PauliString 2, bipartiteKrausChi A B i j i j •
        (pauliStringOp j * U * (pauliStringOp i * ρ * pauliStringOp i) * Uᴴ *
          pauliStringOp j)) ∧
    (∀ ij, 0 ≤ p ij) ∧ (∑ ij, p ij = 1) ∧ E_eff.IsLocallyCliffordScrambled ∧
    (∀ ρ : QubitMat 2, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ) ∧
    (∀ P : PauliString 2, E_phys.pauliWeight P = E_eff.pauliWeight P ∧
      E_eff.pauliWeight P ≠ 0) ∧
    (∀ ρ O : QubitMat 2, ((2 : ℂ) ^ 2)⁻¹ * ∑ P : PauliString 2,
      (E_eff.pauliWeight P)⁻¹ * (E_phys.shadowChannel ρ * pauliStringOp P).trace *
        (O * pauliStringOp P).trace = (ρ * O).trace) ∧
    (∀ (K : ℕ) (_ : 2 ≤ K) (ρ : QubitMat 2) (_ : Matrix.IsDensityMatrix ρ),
      let S := ∑ shots ∈ Fintype.piFinset (fun _ : Fin K ↦ E_phys.circuits ×ˢ Finset.univ),
        (∏ k : Fin K, ((E_phys.weight (shots k).1 : ℂ) *
          E_phys.outcomeProb (shots k).1 (shots k).2 ρ)) • E_phys.twoCopyUStatistic K shots
      S = ρ ⊗ₖ ρ ∧
        (Matrix.kroneckerComm ℂ (Fin 2 → Fin 2) (Fin 2 → Fin 2) * S).trace = (ρ * ρ).trace) := by
  intro gate gatePerm A B E_phys p E_eff
  have hperm := isPauliPermGate_cnot_fin1
  have hA_slice (a e : Fin 2) : leftKrausSlice (A a) e =
      if e = a then (if a = 0 then (4 / 5 : ℂ) • pauliStringOp ![.I, .I]
        else (3 / 5 : ℂ) • pauliStringOp ![.X, .I]) else 0 := by
    ext s' s; simp only [leftKrausSlice_apply, A, Matrix.of_apply]; split_ifs <;> simp
  have hB_slice (bk : Fin 2 × Fin 2) (e : Fin 2) : rightKrausSlice (B bk) e =
      if e = bk.1 then (if bk = (0, 0) ∨ bk = (1, 1) then
        (if bk.1 = 0 then (12 / 13 : ℂ) else (5 / 13 : ℂ)) • pauliStringOp ![.I, .I]
      else
        (if bk.1 = 0 then (5 / 13 : ℂ) else (12 / 13 : ℂ)) • pauliStringOp ![.Z, .I]) else 0 := by
    ext s' s; simp only [rightKrausSlice_apply, B, Matrix.of_apply]; split_ifs <;> simp
  have hA : ∑ a : Fin 2, (A a)ᴴ * A a = 1 := by
    ext s₁ s₂
    have ha_mul (a : Fin 2) : ((A a)ᴴ * A a) s₁ s₂ =
        (∑ e : Fin 2, (leftKrausSlice (A a) e)ᴴ * leftKrausSlice (A a) e) s₁ s₂ := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, leftKrausSlice_apply]
      exact Finset.sum_comm
    have h0 : ∑ e : Fin 2, (leftKrausSlice (A 0) e)ᴴ * leftKrausSlice (A 0) e =
        (16 / 25 : ℂ) • 1 := by
      ext x y; simp [hA_slice, Fin.sum_univ_two, Matrix.one_apply]
      by_cases hxy : x = y <;> simp [hxy]; norm_num
    have h1 : ∑ e : Fin 2, (leftKrausSlice (A 1) e)ᴴ * leftKrausSlice (A 1) e =
        (9 / 25 : ℂ) • 1 := by
      ext x y; simp [hA_slice, Fin.sum_univ_two, Matrix.one_apply]
      by_cases hxy : x = y <;> simp [hxy]; norm_num
    rw [Matrix.sum_apply, Fin.sum_univ_two, ha_mul 0, ha_mul 1, h0, h1, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← add_mul]
    norm_num
  have hB : ∑ b : Fin 2 × Fin 2, (B b)ᴴ * B b = 1 := by
    ext ⟨s₁, e₁⟩ ⟨s₂, e₂⟩
    have hb_mul (bk : Fin 2 × Fin 2) : ((B bk)ᴴ * B bk) (s₁, e₁) (s₂, e₂) =
        ((rightKrausSlice (B bk) e₁)ᴴ * rightKrausSlice (B bk) e₂) s₁ s₂ := by
      simp [Matrix.mul_apply, rightKrausSlice_apply]
    simp only [Matrix.sum_apply, hb_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases e₁ <;> fin_cases e₂ <;> dsimp
    · simp [hB_slice, Matrix.one_apply]
      by_cases hs : s₁ = s₂ <;> simp [hs]; norm_num
    · simp [hB_slice]
    · simp [hB_slice]
    · simp [hB_slice, Matrix.one_apply]
      by_cases hs : s₁ = s₂ <;> simp [hs]; norm_num
  have hpc_zero (P : PauliString 2) : pauliCoeff (0 : QubitMat 2) P = 0 := by
    simp [pauliCoeff_def]
  have hA_coeff (a e : Fin 2) (i : PauliString 2) : pauliCoeff (leftKrausSlice (A a) e) i =
      if e = a then (if a = 0 then (if i = ![.I, .I] then (4 / 5 : ℂ) else 0)
        else (if i = ![.X, .I] then (3 / 5 : ℂ) else 0)) else 0 := by
    by_cases hea : e = a
    · rcases hea with rfl
      fin_cases e <;> simp [hA_slice, pauliCoeff_smul, pauliCoeff_pauliStringOp]
    · simp [hA_slice, hea, hpc_zero]
  have hB_coeff (bk : Fin 2 × Fin 2) (e : Fin 2) (j : PauliString 2) :
      pauliCoeff (rightKrausSlice (B bk) e) j = if e = bk.1 then
        (if bk = (0, 0) ∨ bk = (1, 1) then
          (if bk.1 = 0 then (12 / 13 : ℂ) else (5 / 13 : ℂ)) * (if j = ![.I, .I] then 1 else 0)
        else
          (if bk.1 = 0 then (5 / 13 : ℂ) else (12 / 13 : ℂ)) * (if j = ![.Z, .I] then 1 else 0))
      else 0 := by
    rcases bk with ⟨b, k⟩
    by_cases heb : e = b
    · rcases heb with rfl
      fin_cases e <;> fin_cases k <;> simp [hB_slice, pauliCoeff_smul, pauliCoeff_pauliStringOp]
    · simp [hB_slice, heb, hpc_zero]
  have hII := pauliString2_II_eq
  have hXI_ne := pauliString2_XI_ne_II
  have hZI_ne := pauliString2_ZI_ne_II
  have hp_eval (i j : PauliString 2) :
      p (i, j) = (bipartiteKrausChi A B i j i j).re := rfl
  have hp_IIII : p (![.I, .I], ![.I, .I]) = 2304 / 4225 := by
    rw [hp_eval, bipartiteKrausChi_def]
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, hA_coeff, hB_coeff, hZI_ne.symm,
      map_div₀, map_ofNat]
    norm_num
  have hp_IIZI : p (![.I, .I], ![.Z, .I]) = 400 / 4225 := by
    rw [hp_eval, bipartiteKrausChi_def]
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, hA_coeff, hB_coeff, hZI_ne,
      map_div₀, map_ofNat]
    norm_num
  have hp_XIZI : p (![.X, .I], ![.Z, .I]) = 1296 / 4225 := by
    rw [hp_eval, bipartiteKrausChi_def]
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, hA_coeff, hB_coeff, hXI_ne, hZI_ne,
      map_div₀, map_ofNat]
    norm_num
  have hp_XIII : p (![.X, .I], ![.I, .I]) = 225 / 4225 := by
    rw [hp_eval, bipartiteKrausChi_def]
    simp [Fin.sum_univ_two, Fintype.sum_prod_type, hA_coeff, hB_coeff, hXI_ne, hZI_ne.symm,
      map_div₀, map_ofNat]
    norm_num
  have hp_corr : p (![.I, .I], ![.I, .I]) * p (![.X, .I], ![.Z, .I]) ≠
      p (![.I, .I], ![.Z, .I]) * p (![.X, .I], ![.I, .I]) := by
    rw [hp_IIII, hp_XIZI, hp_IIZI, hp_XIII]; norm_num
  have hmain := thm_nonMarkovian_envKraus_unbiased gate gatePerm hperm A B hA hB
  have hdom : ∃ ω₀ : PauliString 2 × PauliString 2,
      (fun _ : Fin 1 ↦ ω₀.1) = (fun _ _ ↦ .I) ∧ ω₀.2 = (fun _ ↦ .I) ∧ (1 / 2 : ℝ) < p ω₀ := by
    refine ⟨(![.I, .I], ![.I, .I]), funext fun _ ↦ hII, hII, ?_⟩
    rw [hp_IIII]; norm_num
  have hω : ∀ P : PauliString 2, E_eff.pauliWeight P ≠ 0 :=
    correlatedPauli_pauliWeight_ne_zero_of_dominant_id gate gatePerm hperm p
      (fun ij _ ↦ ij.1) Prod.snd hmain.1 hmain.2.1 hdom
  have hrest := hmain.2.2.2.2.2 hω
  exact ⟨hperm, hA, hB, hp_IIII, hp_IIZI, hp_XIZI, hp_XIII, hp_corr,
    fun U ρ ↦ twoStagePauliProcess_bipartiteKrausChi_eq A B U ρ,
    fun U ρ ↦ rc3_nonMarkovian_twoStage_twirling (bipartiteKrausChi A B) U ρ,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, fun P ↦ ⟨hmain.2.2.2.2.1 P, hω P⟩, hrest.1,
    fun K hK ρ hρ ↦ hrest.2 hK hρ⟩

end Papers.arxiv_2402_17911
