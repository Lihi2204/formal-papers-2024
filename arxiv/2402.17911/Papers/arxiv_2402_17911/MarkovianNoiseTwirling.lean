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

public import Papers.arxiv_2402_17911.NoiseTwirling

/-!
# Markovian Noise Twirling for Robust Shallow Shadows

Formalizes general noisy shallow twirled circuits, Lemma 5 (`lemma:RC1`), Theorem 3 (`thm:noise`,
including coherent errors), and Theorem 6 (`thm:nonmarkovian-noise_app`) under standard Lean axioms
for `arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator
open QuantumInformation (IsQuantumChannel krausConjLinearMap krausConjLinearMap_apply
  isQuantumChannel_iff isQuantumChannel_id isCPMap_conj)
open ClassicalShadowEnsemble (snapshot_def outcomeProb_def shadowChannel_def isPauliScrambled_iff
  isLocallyCliffordScrambled_iff)
open Finset (sum_congr sum_comm smul_sum sum_smul sum_eq_single)

/-- $2^N \times 2^N$ complex matrix space on $N$ qubits. -/
abbrev QubitMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-- Superoperator space on $N$-qubit complex matrices. -/
abbrev QubitMap (N : ℕ) := QubitMat N →ₗ[ℂ] QubitMat N

/-- $N$-qubit unitary group. -/
abbrev QubitUnitary (N : ℕ) := Matrix.unitaryGroup (Fin N → Fin 2) ℂ

/-! ### 0. Adjoint, Unitary Conjugation, and Clifford-Pauli Permutation Helpers -/

private lemma trace_mul_conj_local {m : Type*} [Fintype m] (A U B V : Matrix m m ℂ) :
    (A * (U * B * V)).trace = ((V * A * U) * B).trace := by
  rw [← Matrix.mul_assoc A (U * B) V,
    Matrix.trace_mul_comm (A * (U * B)) V]; simp [Matrix.mul_assoc]
private lemma trace_one_qubit {N : ℕ} : (1 : QubitMat N).trace = (2 : ℂ) ^ N := by
  simp [Matrix.trace_one, Fintype.card_fin]
private lemma matrix_eq_of_trace_mul_eq_local {N : ℕ} {A B : QubitMat N}
    (h : ∀ X : QubitMat N, (X * A).trace = (X * B).trace) : A = B := by
  ext i j; have hij := h (Matrix.single j i 1)
  have hs (M : QubitMat N) : (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
    rw [sum_eq_single j (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]) (by simp),
      sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm]) (by simp)]; simp
  rwa [hs A, hs B] at hij
private noncomputable def hsDual {N : ℕ} (Φ : QubitMap N) : QubitMap N where
  toFun A := ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
    (A * Φ (pauliStringOp P)).trace • pauliStringOp P
  map_add' A B := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ by rw [Matrix.add_mul, Matrix.trace_add, add_smul])
  map_smul' z A := by
    rw [RingHom.id_apply, smul_comm]; congr 1; rw [smul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul]
private lemma hsDual_spec {N : ℕ} (Φ : QubitMap N) (A B : QubitMat N) :
    (A * Φ B).trace = (hsDual Φ A * B).trace := by
  conv_lhs => rw [pauli_basis_expansion B]
  simp only [map_smul, map_sum, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, hsDual, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mul,
    Matrix.sum_mul]
  exact congrArg _ (sum_congr rfl fun P _ ↦ by rw [Matrix.trace_mul_comm B (pauliStringOp P),
    mul_comm])
private lemma unitary_mul_ct {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
private lemma unitary_ct_mul {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
/-- Unitary conjugation defines a quantum channel (`IsQuantumChannel`). -/
theorem isQuantumChannel_unitary_conj {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N) :
    IsQuantumChannel (krausConjLinearMap U) :=
  isQuantumChannel_iff.mpr ⟨isCPMap_conj U, fun X ↦ by
    rw [krausConjLinearMap_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, unitary_ct_mul hU,
      Matrix.one_mul]⟩
private lemma krausConj_unitary_inv {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N) :
    (krausConjLinearMap U).comp (krausConjLinearMap Uᴴ) = LinearMap.id ∧
    (krausConjLinearMap Uᴴ).comp (krausConjLinearMap U) = LinearMap.id :=
  ⟨by ext X i j; simp [← Matrix.mul_assoc, unitary_mul_ct hU]; simp [Matrix.mul_assoc,
    unitary_mul_ct hU],
    by ext X i j; simp [← Matrix.mul_assoc, unitary_ct_mul hU]; simp [Matrix.mul_assoc,
      unitary_ct_mul hU]⟩
private lemma isPauliPermGate_krausConj_comm {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N)
    {π : Equiv.Perm (PauliString N)} (hπ : IsPauliPermGate U π) (R : PauliString N) (X : QubitMat N)
      :
    U * (pauliStringOp R * X * pauliStringOp R) * Uᴴ =
      pauliStringOp (π R) * (U * X * Uᴴ) * pauliStringOp (π R) := by
  obtain ⟨ε, hε, hconj⟩ := (isPauliPermGate_iff U π).mp hπ R
  have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [show U * (pauliStringOp R * X * pauliStringOp R) * Uᴴ =
      (U * pauliStringOp R * Uᴴ) * (U * X * Uᴴ) * (U * pauliStringOp R * Uᴴ) by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, unitary_ct_mul hU, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U,
          unitary_ct_mul hU, Matrix.one_mul], hconj]
  simp only [Matrix.smul_mul, Matrix.mul_smul]; rw [smul_smul, hε2, one_smul]
private lemma cliffordStringOp_pauli {N : ℕ} (R : PauliString N) :
    cliffordStringOp (fun j ↦ (CliffordCoset.id, R j)) = pauliStringOp R := by
  rw [cliffordStringOp_def, pauliStringOp_def]; congr 1; funext j; simp [clifford1Mat_def]
private lemma piKronecker_conj_lift {N : ℕ} (U V W : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ j p, U j * pauliMat p * (U j)ᴴ = V j * (W j * pauliMat p * (W j)ᴴ) * (V j)ᴴ)
    (X : QubitMat N) :
    Matrix.piKronecker U * X * (Matrix.piKronecker U)ᴴ =
      Matrix.piKronecker V * (Matrix.piKronecker W * X * (Matrix.piKronecker W)ᴴ) *
        (Matrix.piKronecker V)ᴴ := by
  conv_lhs => rw [pauli_basis_expansion X]
  conv_rhs => rw [pauli_basis_expansion X]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (sum_congr rfl fun P _ ↦ congrArg _ ?_)
  simp only [pauliStringOp_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  congr 1; funext j; exact h j (P j)
private lemma exists_cliffordStringOp_conj_right_local {N : ℕ} (c₀ : Fin N → Clifford1) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QubitMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        cliffordStringOp c * (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ) *
          (cliffordStringOp c)ᴴ := by
  choose e he using fun j : Fin N ↦ clifford1_conj_right_perm (c₀ j)
  exact ⟨Equiv.piCongrRight e, fun c X ↦ by
    simpa only [cliffordStringOp_def, Equiv.piCongrRight_apply, Pi.map_apply] using
      piKronecker_conj_lift (fun j ↦ clifford1Mat (e j (c j))) (fun j ↦ clifford1Mat (c j))
        (fun j ↦ clifford1Mat (c₀ j)) (fun j p ↦ he j (c j) (pauliMat p)) X⟩
private lemma exists_cliffordStringOp_pauli_left {N : ℕ} (R : PauliString N) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QubitMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        pauliStringOp R * (cliffordStringOp c * X * (cliffordStringOp c)ᴴ) * pauliStringOp R := by
  choose e he using fun j : Fin N ↦ clifford1_conj_left_perm (CliffordCoset.id, R j)
  exact ⟨Equiv.piCongrRight e, fun c X ↦ by
    simpa only [cliffordStringOp_def, pauliStringOp_def, Matrix.piKronecker_conjTranspose,
      pauliMat_conjTranspose, Equiv.piCongrRight_apply, Pi.map_apply] using
      piKronecker_conj_lift (fun j ↦ clifford1Mat (e j (c j))) (fun j ↦ pauliMat (R j))
        (fun j ↦ clifford1Mat (c j)) (fun j p ↦ by
          simpa [clifford1Mat_def, pauliMat_conjTranspose] using he j (c j) (pauliMat p)) X⟩
private lemma exists_cliffordStringOp_pauli_right {N : ℕ} (R : PauliString N) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QubitMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        cliffordStringOp c * (pauliStringOp R * X * pauliStringOp R) * (cliffordStringOp c)ᴴ := by
  obtain ⟨ep, hep⟩ := exists_cliffordStringOp_conj_right_local (fun j ↦ (CliffordCoset.id, R j))
  exact ⟨ep, fun c X ↦ by simpa [cliffordStringOp_pauli, pauliStringOp_conjTranspose] using hep c X⟩
/-- Lift a permutation on a single coordinate `k : Fin n` to `Fin n → α`. -/
def permAtCoordLocal {α : Type*} {n : ℕ} (k : Fin n) (ep : Equiv.Perm α) :
    Equiv.Perm (Fin n → α) :=
  ⟨fun c i ↦ if i = k then ep (c k) else c i, fun c i ↦ if i = k then ep.symm (c k) else c i,
    fun c ↦ funext fun i ↦ by dsimp; by_cases h : i = k <;> simp [h],
    fun c ↦ funext fun i ↦ by dsimp; by_cases h : i = k <;> simp [h]⟩
private noncomputable def finConsEquiv {α : Type*} (n : ℕ) : (α × (Fin n → α)) ≃
    (Fin (n + 1) → α) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun f ↦ (f 0, fun l ↦ f l.succ), fun _ ↦ by simp, Fin.cons_self_tail⟩
/-- Construct a shallow twirled `ClassicalShadowEnsemble` from a physical channel family. -/
noncomputable def mkShallowEnsemble (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (phys : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) :
    ClassicalShadowEnsemble N (Fin (L + 1) → Fin N → Clifford1) where
  circuits := Finset.univ
  weight _ := (24 : ℝ)⁻¹ ^ ((L + 1) * N)
  weight_nonneg _ _ := by positivity
  weight_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, card_clifford1, nsmul_eq_mul, ← pow_mul, mul_comm (L + 1) N, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]; norm_num
  postChannel c := krausConjLinearMap (shallowTwirledPostUnitary gate c)
  postChannelAdj c := krausConjLinearMap (shallowTwirledPostUnitary gate c)ᴴ
  post_adj_spec c _ A B := by simpa [krausConjLinearMap_apply] using trace_mul_conj_local A _ B _
  physChannel := phys
  physChannelAdj c := hsDual (phys c)
  phys_adj_spec c _ A B := hsDual_spec _ A B

section MkShallowSimp
variable (N L : ℕ) (gate : Fin L → QubitUnitary N)
  (phys : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N)

@[simp] theorem mkShallowEnsemble_circuits :
    (mkShallowEnsemble N L gate phys).circuits = Finset.univ := by rfl

@[simp] theorem mkShallowEnsemble_weight (c : Fin (L + 1) → Fin N → Clifford1) :
    (mkShallowEnsemble N L gate phys).weight c = (24 : ℝ)⁻¹ ^ ((L + 1) * N) := by rfl

@[simp] theorem mkShallowEnsemble_postChannel (c : Fin (L + 1) → Fin N → Clifford1)
    (X : QubitMat N) :
    (mkShallowEnsemble N L gate phys).postChannel c X =
      shallowTwirledPostUnitary gate c * X * (shallowTwirledPostUnitary gate c)ᴴ := by
  exact krausConjLinearMap_apply _ _

@[simp] theorem mkShallowEnsemble_postChannelAdj (c : Fin (L + 1) → Fin N → Clifford1)
    (A : QubitMat N) :
    (mkShallowEnsemble N L gate phys).postChannelAdj c A =
      (shallowTwirledPostUnitary gate c)ᴴ * A * shallowTwirledPostUnitary gate c := by
  change krausConjLinearMap (shallowTwirledPostUnitary gate c)ᴴ A = _
  rw [krausConjLinearMap_apply, Matrix.conjTranspose_conjTranspose]

@[simp] theorem mkShallowEnsemble_physChannel (c : Fin (L + 1) → Fin N → Clifford1)
    (ρ : QubitMat N) :
    (mkShallowEnsemble N L gate phys).physChannel c ρ = phys c ρ := by rfl
end MkShallowSimp

private lemma mkShallowEnsemble_snapshot_eq (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (phys₁ phys₂ : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N)
    (c : Fin (L + 1) → Fin N → Clifford1) (b : Fin N → Fin 2) :
    (mkShallowEnsemble N L gate phys₁).snapshot c b =
      (mkShallowEnsemble N L gate phys₂).snapshot c b := by
  simp only [snapshot_def, mkShallowEnsemble]

/-! ### 1. General Multi-Round Noisy Shallow Twirled Channels & Ensembles -/
/-- General depth-$L$ noisy shallow twirled physical channel. -/
noncomputable def twirledGeneralPhysMap {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → QubitUnitary N) → (Fin (L + 1) → Fin N → Clifford1) →
      (Fin L → QubitMap N) → (Fin (L + 1) → QubitMap N) → QubitMap N
  | 0, _, c, _, easyNoise => (easyNoise 0).comp (krausConjLinearMap (cliffordStringOp (c 0)))
  | _ + 1, gate, c, hardNoise, easyNoise =>
      (twirledGeneralPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ)
        (fun l ↦ hardNoise l.succ) (fun l ↦ easyNoise l.succ)).comp
        ((hardNoise 0).comp ((krausConjLinearMap (gate 0 : QubitMat N)).comp
          ((easyNoise 0).comp (krausConjLinearMap (cliffordStringOp (c 0))))))
@[simp] theorem twirledGeneralPhysMap_zero {N : ℕ} (gate : Fin 0 → QubitUnitary N)
    (c : Fin 1 → Fin N → Clifford1) (hardNoise : Fin 0 → QubitMap N)
    (easyNoise : Fin 1 → QubitMap N) (ρ : QubitMat N) :
    twirledGeneralPhysMap gate c hardNoise easyNoise ρ =
      easyNoise 0 (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) := by
  simp [twirledGeneralPhysMap]
@[simp] theorem twirledGeneralPhysMap_succ {N L : ℕ} (gate : Fin (L + 1) → QubitUnitary N)
    (c : Fin (L + 2) → Fin N → Clifford1) (hardNoise : Fin (L + 1) → QubitMap N)
    (easyNoise : Fin (L + 2) → QubitMap N) (ρ : QubitMat N) :
    twirledGeneralPhysMap gate c hardNoise easyNoise ρ =
      twirledGeneralPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (fun l ↦ hardNoise l.succ)
        (fun l ↦ easyNoise l.succ) (hardNoise 0 ((gate 0 : QubitMat N) *
          easyNoise 0 (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
          (gate 0 : QubitMat N)ᴴ)) := by
  simp [twirledGeneralPhysMap]
theorem isQuantumChannel_twirledGeneralPhysMap {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (c : Fin (L + 1) → Fin N → Clifford1) (hardNoise : Fin L → QubitMap N)
    (easyNoise : Fin (L + 1) → QubitMap N) (hhard : ∀ l : Fin L, IsQuantumChannel (hardNoise l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyNoise l)) :
    IsQuantumChannel (twirledGeneralPhysMap gate c hardNoise easyNoise) := by
  induction L with
  | zero =>
    exact (heasy 0).comp (isQuantumChannel_unitary_conj (cliffordStringOp_mem_unitaryGroup _))
  | succ L ih =>
    exact (ih (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (fun l ↦ hardNoise l.succ)
        (fun l ↦ easyNoise l.succ) (fun l ↦ hhard l.succ) (fun l ↦ heasy l.succ)).comp
      ((hhard 0).comp ((isQuantumChannel_unitary_conj (gate 0).2).comp
        ((heasy 0).comp (isQuantumChannel_unitary_conj (cliffordStringOp_mem_unitaryGroup _)))))
/-- General depth-$L$ noisy shallow twirled `ClassicalShadowEnsemble` on $N$ qubits. -/
noncomputable def twirledGeneralNoisyEnsemble (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) :
    ClassicalShadowEnsemble N (Fin (L + 1) → Fin N → Clifford1) :=
  mkShallowEnsemble N L gate fun c ↦ twirledGeneralPhysMap gate c hardNoise easyNoise
/-- Definitional unfolding equation for `twirledGeneralNoisyEnsemble`. -/
theorem twirledGeneralNoisyEnsemble_def (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) :
    twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise =
      mkShallowEnsemble N L gate fun c ↦ twirledGeneralPhysMap gate c hardNoise easyNoise := by
  rfl
theorem isDensityMatrix_twirledGeneral_physChannel {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardNoise l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyNoise l))
    (c : Fin (L + 1) → Fin N → Clifford1) {ρ : QubitMat N} (hρ : Matrix.IsDensityMatrix ρ) :
    Matrix.IsDensityMatrix
      ((twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise).physChannel c ρ) :=
  (isQuantumChannel_twirledGeneralPhysMap gate c hardNoise easyNoise hhard heasy).isDensityMatrix hρ
/-- Input single-qubit Clifford equivariance predicate for shallow physical channel families. -/
abbrev InputCliffordEquiv {N L : ℕ}
    (phys : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) : Prop :=
  ∀ (c₀ : Fin N → Clifford1) (ep₀ : Equiv.Perm (Fin N → Clifford1)),
    (∀ d X, cliffordStringOp (ep₀ d) * X * (cliffordStringOp (ep₀ d))ᴴ =
      cliffordStringOp d * (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ) *
        (cliffordStringOp d)ᴴ) →
    ∀ c X, phys (permAtCoordLocal 0 ep₀ c) X =
      phys c (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ)
private lemma permAtCoord_zero_ht {α : Type*} {L : ℕ} (ep : Equiv.Perm α) (c : Fin (L + 2) → α) :
    permAtCoordLocal 0 ep c 0 = ep (c 0) ∧
    (fun l : Fin (L + 1) ↦ permAtCoordLocal 0 ep c l.succ) = fun l ↦ c l.succ :=
  ⟨by simp [permAtCoordLocal], funext fun l ↦ by simp [permAtCoordLocal, Fin.succ_ne_zero]⟩
private lemma permAtCoord_last_ht {α : Type*} {L : ℕ} (ep : Equiv.Perm α) (c : Fin (L + 2) → α) :
    permAtCoordLocal (Fin.last (L + 1)) ep c 0 = c 0 ∧
    (fun l : Fin (L + 1) ↦ permAtCoordLocal (Fin.last (L + 1)) ep c l.succ) =
      permAtCoordLocal (Fin.last L) ep (fun l ↦ c l.succ) :=
  ⟨by simp [permAtCoordLocal, Fin.ext_iff], funext fun l ↦ by simp [permAtCoordLocal, Fin.ext_iff]⟩
private lemma postUnitary_perm_zero {N L : ℕ} (gate : Fin L → QubitUnitary N)
    {ep₀ : Equiv.Perm (Fin N → Clifford1)} {U₀ : QubitMat N}
    (hep₀ : ∀ d X, cliffordStringOp (ep₀ d) * X * (cliffordStringOp (ep₀ d))ᴴ =
      cliffordStringOp d * (U₀ * X * U₀ᴴ) * (cliffordStringOp d)ᴴ)
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    shallowTwirledPostUnitary gate (permAtCoordLocal 0 ep₀ c) * X *
        (shallowTwirledPostUnitary gate (permAtCoordLocal 0 ep₀ c))ᴴ =
      shallowTwirledPostUnitary gate c * (U₀ * X * U₀ᴴ) * (shallowTwirledPostUnitary gate c)ᴴ := by
  cases L with
  | zero => simpa [permAtCoordLocal] using hep₀ (c 0) X
  | succ L =>
    obtain ⟨h0, ht⟩ := permAtCoord_zero_ht ep₀ c
    simp only [shallowTwirledPostUnitary_succ, ht, h0, Matrix.conjTranspose_mul]
    have hs (U G C M : QubitMat N) : (U * G * C) * M * (Cᴴ * (Gᴴ * Uᴴ)) =
        (U * G) * (C * M * Cᴴ) * (Gᴴ * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [hs, hep₀, ← hs]
/-- Permuting the initial Clifford layer conjugates the input state of `twirledGeneralPhysMap`. -/
theorem generalPhysMap_perm_zero {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    {ep₀ : Equiv.Perm (Fin N → Clifford1)} {U₀ : QubitMat N}
    (hep₀ : ∀ d X, cliffordStringOp (ep₀ d) * X * (cliffordStringOp (ep₀ d))ᴴ =
      cliffordStringOp d * (U₀ * X * U₀ᴴ) * (cliffordStringOp d)ᴴ)
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    twirledGeneralPhysMap gate (permAtCoordLocal 0 ep₀ c) hardNoise easyNoise X =
      twirledGeneralPhysMap gate c hardNoise easyNoise (U₀ * X * U₀ᴴ) := by
  cases L with
  | zero => simp [permAtCoordLocal, hep₀]
  | succ L => obtain ⟨h0, ht⟩ := permAtCoord_zero_ht ep₀ c; simp [h0, ht, hep₀]
private lemma postUnitary_perm_last {N L : ℕ} (gate : Fin L → QubitUnitary N)
    {epL : Equiv.Perm (Fin N → Clifford1)} {R : PauliString N}
    (hepL : ∀ d X, cliffordStringOp (epL d) * X * (cliffordStringOp (epL d))ᴴ =
      pauliStringOp R * (cliffordStringOp d * X * (cliffordStringOp d)ᴴ) * pauliStringOp R)
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    shallowTwirledPostUnitary gate (permAtCoordLocal (Fin.last L) epL c) * X *
        (shallowTwirledPostUnitary gate (permAtCoordLocal (Fin.last L) epL c))ᴴ =
      pauliStringOp R * (shallowTwirledPostUnitary gate c * X *
        (shallowTwirledPostUnitary gate c)ᴴ) * pauliStringOp R := by
  induction L generalizing X with
  | zero => simpa [permAtCoordLocal, Fin.last_zero] using hepL (c 0) X
  | succ L ih =>
    obtain ⟨h0, ht⟩ := permAtCoord_last_ht epL c
    simp only [shallowTwirledPostUnitary_succ, h0, ht, Matrix.conjTranspose_mul]
    set U₀ := (gate 0 : QubitMat N) * cliffordStringOp (c 0)
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, U₀] using
      ih (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (U₀ * X * U₀ᴴ)
private lemma twirledGeneralPhysMap_pull_last {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (c : Fin (L + 1) → Fin N → Clifford1) (hardNoise : Fin L → QubitMap N)
    (easyNoise : Fin (L + 1) → QubitMap N) (lastMap : QubitMap N) (X : QubitMat N) :
    lastMap (twirledGeneralPhysMap gate c hardNoise
        (fun l ↦ if (l : ℕ) < L then easyNoise l else LinearMap.id) X) =
      twirledGeneralPhysMap gate c hardNoise
        (fun l ↦ if (l : ℕ) < L then easyNoise l else lastMap) X := by
  induction L generalizing X with
  | zero => simp
  | succ L ih =>
    have ht (m : QubitMap N) : (fun l : Fin (L + 1) ↦
        if ((l.succ : Fin (L + 2)) : ℕ) < L + 1 then easyNoise l.succ else m) =
        (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then easyNoise l.succ else m) :=
      funext fun l ↦ by simp [Fin.val_succ]
    simp only [twirledGeneralPhysMap_succ, ht, show ((0 : Fin (L + 2)) : ℕ) < L + 1 by simp,
      ↓reduceIte]
    exact ih (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (fun l ↦ hardNoise l.succ)
      (fun l ↦ easyNoise l.succ) _
private lemma generalPhysMap_perm_last_pauli {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    {epL : Equiv.Perm (Fin N → Clifford1)} {R : PauliString N}
    (hepL : ∀ d X, cliffordStringOp (epL d) * X * (cliffordStringOp (epL d))ᴴ =
      pauliStringOp R * (cliffordStringOp d * X * (cliffordStringOp d)ᴴ) * pauliStringOp R)
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    twirledGeneralPhysMap gate (permAtCoordLocal (Fin.last L) epL c) hardNoise easyNoise X =
      easyNoise (Fin.last L) (pauliStringOp R * twirledGeneralPhysMap gate c hardNoise
        (fun l ↦ if (l : ℕ) < L then easyNoise l else LinearMap.id) X * pauliStringOp R) := by
  induction L generalizing X with
  | zero => simp [permAtCoordLocal, Fin.last_zero, hepL]
  | succ L ih =>
    obtain ⟨h0, ht⟩ := permAtCoord_last_ht epL c
    have he : (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then easyNoise l.succ else LinearMap.id) =
        (fun l : Fin (L + 1) ↦
          if ((l.succ : Fin (L + 2)) : ℕ) < L + 1 then easyNoise l.succ else LinearMap.id) :=
      funext fun l ↦ by simp [Fin.val_succ]
    simp only [twirledGeneralPhysMap_succ, h0, ht, show ((0 : Fin (L + 2)) : ℕ) < L + 1 by simp,
      ↓reduceIte]
    rw [ih (fun l ↦ gate l.succ) (fun l ↦ hardNoise l.succ) (fun l ↦ easyNoise l.succ)
      (fun l ↦ c l.succ), he]; rfl
private lemma mkShallowEnsemble_input_clifford_invariant (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (phys : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) (hphys : InputCliffordEquiv phys)
    (b : Fin N → Fin 2) (c₀ : Fin N → Clifford1) (A B : QubitMat N) :
    let E := mkShallowEnsemble N L gate phys
    let U₀ := cliffordStringOp c₀
    ∑ c ∈ E.circuits, (E.weight c : ℂ) *
      ((E.postChannelAdj c (basisProj b) * (U₀ * A * U₀ᴴ)).trace *
        (E.physChannelAdj c (basisProj b) * (U₀ * B * U₀ᴴ)).trace) =
    ∑ c ∈ E.circuits, (E.weight c : ℂ) *
      ((E.postChannelAdj c (basisProj b) * A).trace *
        (E.physChannelAdj c (basisProj b) * B).trace) := by
  intro E U₀; obtain ⟨ep₀, hep₀⟩ := exists_cliffordStringOp_conj_right_local c₀
  let ep := permAtCoordLocal (n := L + 1) 0 ep₀
  change ∑ c : Fin (L + 1) → Fin N → Clifford1, _ = ∑ c, _; conv_rhs => rw [← Equiv.sum_comp ep]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← E.post_adj_spec c (Finset.mem_univ _), ← E.post_adj_spec (ep c) (Finset.mem_univ _),
    ← E.phys_adj_spec c (Finset.mem_univ _), ← E.phys_adj_spec (ep c) (Finset.mem_univ _)]
  simp only [E, U₀, mkShallowEnsemble, krausConjLinearMap_apply]
  rw [postUnitary_perm_zero gate hep₀ c A, hphys c₀ ep₀ hep₀ c B]
/-- Any input-Clifford-equivariant `mkShallowEnsemble` is Pauli-scrambled. -/
theorem mkShallowEnsemble_isPauliScrambled (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (phys : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) (hphys : InputCliffordEquiv phys) :
    (mkShallowEnsemble N L gate phys).IsPauliScrambled :=
  (isPauliScrambled_iff _).mpr fun b R P Q ↦ by
    simpa [cliffordStringOp_pauli, pauliStringOp_conjTranspose] using
      mkShallowEnsemble_input_clifford_invariant N L gate phys hphys b
        (fun j ↦ (CliffordCoset.id, R j)) (pauliStringOp P) (pauliStringOp Q)
/-- Any `mkShallowEnsemble` with `InputCliffordEquiv` and final bit-flip equivariance is
locally Clifford-scrambled (`IsLocallyCliffordScrambled`). -/
theorem mkShallowEnsemble_isLocallyCliffordScrambled (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (phys : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) (hphys : InputCliffordEquiv phys)
    (hlast : ∀ (b : Fin N → Fin 2) (epL : Equiv.Perm (Fin N → Clifford1)),
      (∀ d X, cliffordStringOp (epL d) * X * (cliffordStringOp (epL d))ᴴ =
        pauliStringOp (bitFlipPauli b) * (cliffordStringOp d * X * (cliffordStringOp d)ᴴ) *
          pauliStringOp (bitFlipPauli b)) →
      ∀ c X, phys (permAtCoordLocal (Fin.last L) epL c) X =
        pauliStringOp (bitFlipPauli b) * phys c X * pauliStringOp (bitFlipPauli b)) :
    (mkShallowEnsemble N L gate phys).IsLocallyCliffordScrambled := by
  let E := mkShallowEnsemble N L gate phys
  rw [isLocallyCliffordScrambled_iff]
  refine ⟨mkShallowEnsemble_input_clifford_invariant N L gate phys hphys, fun b A B ↦ ?_⟩
  obtain ⟨epL, hepL⟩ := exists_cliffordStringOp_pauli_left (bitFlipPauli b)
  let ep := permAtCoordLocal (Fin.last L) epL; set Xb := pauliStringOp (bitFlipPauli b)
  change ∑ c : Fin (L + 1) → Fin N → Clifford1, _ = ∑ c, _; conv_rhs => rw [← Equiv.sum_comp ep]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← E.post_adj_spec c (Finset.mem_univ _), ← E.post_adj_spec (ep c) (Finset.mem_univ _),
    ← E.phys_adj_spec c (Finset.mem_univ _), ← E.phys_adj_spec (ep c) (Finset.mem_univ _)]
  simp only [E, mkShallowEnsemble, krausConjLinearMap_apply]
  rw [postUnitary_perm_last gate hepL c A, hlast b epL hepL c B,
    ← trace_mul_conj_local _ Xb _ Xb, ← trace_mul_conj_local _ Xb _ Xb]

/-- Permuting the final Clifford layer by a bit-flip permutation conjugates `twirledGeneralPhysMap`
whenever `easyNoise (Fin.last L)` commutes with bit-flip Pauli conjugation. -/
theorem generalPhysMap_perm_last_of_commute {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    {b : Fin N → Fin 2} {epL : Equiv.Perm (Fin N → Clifford1)}
    (hepL : ∀ d X, cliffordStringOp (epL d) * X * (cliffordStringOp (epL d))ᴴ =
      pauliStringOp (bitFlipPauli b) * (cliffordStringOp d * X * (cliffordStringOp d)ᴴ) *
        pauliStringOp (bitFlipPauli b))
    (hcomm : ∀ X : QubitMat N,
      easyNoise (Fin.last L) (pauliStringOp (bitFlipPauli b) * X * pauliStringOp (bitFlipPauli b)) =
        pauliStringOp (bitFlipPauli b) * easyNoise (Fin.last L) X *
          pauliStringOp (bitFlipPauli b))
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    twirledGeneralPhysMap gate (permAtCoordLocal (Fin.last L) epL c) hardNoise easyNoise X =
      pauliStringOp (bitFlipPauli b) * twirledGeneralPhysMap gate c hardNoise easyNoise X *
        pauliStringOp (bitFlipPauli b) := by
  have heq_easy : (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then easyNoise l
      else easyNoise (Fin.last L)) = easyNoise := funext fun l ↦ by
    by_cases hlt : (l : ℕ) < L
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]; congr 1
      exact Fin.ext (by have := l.isLt; simp only [Fin.val_last]; omega)
  rw [generalPhysMap_perm_last_pauli gate hardNoise easyNoise hepL c X, hcomm,
    twirledGeneralPhysMap_pull_last, heq_easy]

/-- Every `twirledGeneralNoisyEnsemble` is Pauli-scrambled (`IsPauliScrambled`). -/
theorem isPauliScrambled_twirledGeneralNoisyEnsemble (N L : ℕ) (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) :
    (twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise).IsPauliScrambled :=
  mkShallowEnsemble_isPauliScrambled N L gate _ fun _ _ hep₀ c X ↦
    generalPhysMap_perm_zero gate hardNoise easyNoise hep₀ c X
/-- Whenever `easyNoise (Fin.last L)` commutes with bit-flip Pauli conjugation,
`twirledGeneralNoisyEnsemble` is genuinely locally Clifford-scrambled. -/
theorem isLocallyCliffordScrambled_twirledGeneralNoisyEnsemble_of_commute (N L : ℕ)
    (gate : Fin L → QubitUnitary N) (hardNoise : Fin L → QubitMap N)
    (easyNoise : Fin (L + 1) → QubitMap N)
    (hcomm : ∀ (b : Fin N → Fin 2) (X : QubitMat N),
      easyNoise (Fin.last L) (pauliStringOp (bitFlipPauli b) * X * pauliStringOp (bitFlipPauli b)) =
        pauliStringOp (bitFlipPauli b) * easyNoise (Fin.last L) X *
          pauliStringOp (bitFlipPauli b)) :
    (twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise).IsLocallyCliffordScrambled :=
  mkShallowEnsemble_isLocallyCliffordScrambled N L gate _
    (fun _ _ hep₀ c X ↦ generalPhysMap_perm_zero gate hardNoise easyNoise hep₀ c X)
    fun b _ hepL c X ↦ generalPhysMap_perm_last_of_commute gate hardNoise easyNoise hepL (hcomm b)
      c X
/-- When `easyNoise (Fin.last L) = LinearMap.id`, `twirledGeneralNoisyEnsemble` is locally
Clifford-scrambled. -/
theorem isLocallyCliffordScrambled_twirledGeneralNoisyEnsemble (N L : ℕ)
    (gate : Fin L → QubitUnitary N) (hardNoise : Fin L → QubitMap N)
    (easyNoise : Fin (L + 1) → QubitMap N) (hlast : easyNoise (Fin.last L) = LinearMap.id) :
    (twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise).IsLocallyCliffordScrambled :=
  isLocallyCliffordScrambled_twirledGeneralNoisyEnsemble_of_commute N L gate hardNoise easyNoise
    fun _ _ ↦ by simp [hlast]

/-! ### 2. Lemma 5 (`lemma:RC1`): Time-Independent Markovian Randomized Compiling -/
/-- Effective combined noise channel of cycle $l < L$. -/
noncomputable def effRoundNoise {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) (l : Fin L) :
    QubitMap N :=
  (hardNoise l).comp ((krausConjLinearMap (gate l : QubitMat N)).comp
    ((easyNoise l.castSucc).comp (krausConjLinearMap (gate l : QubitMat N)ᴴ)))
theorem effRoundNoise_eq_hardNoise_of_ideal_easy {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) (l : Fin L)
    (hideal : easyNoise l.castSucc = LinearMap.id) :
    effRoundNoise gate hardNoise easyNoise l = hardNoise l := by
  rw [effRoundNoise, hideal, LinearMap.id_comp, (krausConj_unitary_inv (gate l).2).1,
    LinearMap.comp_id]
theorem isQuantumChannel_effRoundNoise {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) (l : Fin L)
    (hh : IsQuantumChannel (hardNoise l)) (he : IsQuantumChannel (easyNoise l.castSucc)) :
    IsQuantumChannel (effRoundNoise gate hardNoise easyNoise l) := by
  have hct : (gate l : QubitMat N)ᴴ ∈ QubitUnitary N := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]; exact unitary_ct_mul (gate l).2
  exact hh.comp ((isQuantumChannel_unitary_conj (gate l).2).comp
    (he.comp (isQuantumChannel_unitary_conj hct)))
/-- Easy-noise profile keeping only `lastNoise` at `Fin.last L` and `LinearMap.id` on $l < L$. -/
def lastOnlyEasyNoise {N : ℕ} (L : ℕ) (lastNoise : QubitMap N) : Fin (L + 1) → QubitMap N :=
  fun l ↦ if (l : ℕ) < L then LinearMap.id else lastNoise
/-- Evaluation lemma for `lastOnlyEasyNoise`. -/
theorem lastOnlyEasyNoise_apply {N : ℕ} (L : ℕ) (lastNoise : QubitMap N) (l : Fin (L + 1)) :
    lastOnlyEasyNoise L lastNoise l = if (l : ℕ) < L then LinearMap.id else lastNoise := by
  rfl
@[simp] theorem lastOnlyEasyNoise_castSucc {N L : ℕ} (lastNoise : QubitMap N) (l : Fin L) :
    lastOnlyEasyNoise L lastNoise l.castSucc = LinearMap.id := by simp [lastOnlyEasyNoise, l.isLt]
@[simp] theorem lastOnlyEasyNoise_last {N L : ℕ} (lastNoise : QubitMap N) :
    lastOnlyEasyNoise L lastNoise (Fin.last L) = lastNoise := by simp [lastOnlyEasyNoise]
/-- Tail shift identity for `lastOnlyEasyNoise`. -/
theorem lastOnlyEasyNoise_succ_tail {N L : ℕ} (lastNoise : QubitMap N) :
    (fun l : Fin (L + 1) ↦ lastOnlyEasyNoise (L + 1) lastNoise l.succ) =
      lastOnlyEasyNoise L lastNoise := funext fun l ↦ by simp [lastOnlyEasyNoise, Fin.val_succ]
/-- Compiled Pauli-twirl bijection on single-qubit Clifford layers. -/
noncomputable def twirlCompilePerm {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → Equiv.Perm (PauliString N)) → (Fin L → PauliString N) →
      Equiv.Perm (Fin (L + 1) → Fin N → Clifford1)
  | 0, _, _ => Equiv.refl _
  | L + 1, gatePerm, R =>
      let epL0 := Classical.choose (exists_cliffordStringOp_pauli_left (R 0))
      let epR1 := Classical.choose (exists_cliffordStringOp_pauli_right (gatePerm 0 (R 0)))
      let epTail := twirlCompilePerm (fun l ↦ gatePerm l.succ) (fun l ↦ R l.succ)
      let e := finConsEquiv (L + 1)
      (e.symm.trans (Equiv.prodCongr epL0 (epTail.trans (permAtCoordLocal 0 epR1)))).trans e
private lemma twirlCompilePerm_succ_eval {N L : ℕ} (gatePerm : Fin (L + 1) →
    Equiv.Perm (PauliString N)) (R : Fin (L + 1) → PauliString N)
    (c : Fin (L + 2) → Fin N → Clifford1) :
    twirlCompilePerm gatePerm R c 0 =
      Classical.choose (exists_cliffordStringOp_pauli_left (R 0)) (c 0) ∧
    (fun l : Fin (L + 1) ↦ twirlCompilePerm gatePerm R c l.succ) =
      permAtCoordLocal 0 (Classical.choose (exists_cliffordStringOp_pauli_right (gatePerm 0 (R 0))))
        (twirlCompilePerm (fun l ↦ gatePerm l.succ) (fun l ↦ R l.succ) (fun l ↦ c l.succ)) :=
  ⟨rfl, funext fun _ ↦ rfl⟩
private lemma twirlCompilePerm_postUnitary {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (R : Fin L → PauliString N) (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    shallowTwirledPostUnitary gate (twirlCompilePerm gatePerm R c) * X *
        (shallowTwirledPostUnitary gate (twirlCompilePerm gatePerm R c))ᴴ =
      shallowTwirledPostUnitary gate c * X * (shallowTwirledPostUnitary gate c)ᴴ := by
  induction L generalizing X with
  | zero => rfl
  | succ L ih =>
    let Q₀ := gatePerm 0 (R 0)
    have ⟨h0, ht⟩ := twirlCompilePerm_succ_eval gatePerm R c
    have hepL0 := Classical.choose_spec (exists_cliffordStringOp_pauli_left (R 0))
    have hepR1 := Classical.choose_spec (exists_cliffordStringOp_pauli_right Q₀)
    have hs (U G C M : QubitMat N) : (U * G * C) * M * (Cᴴ * (Gᴴ * Uᴴ)) =
        U * (G * (C * M * Cᴴ) * Gᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
    simp only [shallowTwirledPostUnitary_succ, h0, ht, Matrix.conjTranspose_mul]
    rw [hs, hepL0, postUnitary_perm_zero (fun l ↦ gate l.succ) (U₀ := pauliStringOp Q₀)
      (fun d Y ↦ by simpa [pauliStringOp_conjTranspose] using hepR1 d Y),
      ih (fun l ↦ gate l.succ) (fun l ↦ gatePerm l.succ) (fun l ↦ hperm l.succ)
        (fun l ↦ R l.succ) (fun l ↦ c l.succ),
      isPauliPermGate_krausConj_comm (gate 0).2 (hperm 0) (R 0), pauliStringOp_conjTranspose,
      show ∀ M : QubitMat N, pauliStringOp Q₀ * (pauliStringOp Q₀ * M * pauliStringOp Q₀) *
        pauliStringOp Q₀ = M from fun M ↦ by
          simp only [← Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.one_mul]
          rw [Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one], ← hs]
/-- **Lemma 5 (`lemma:RC1`, `main.tex:550-552`) — Exact Pauli-twirl averaging identity**. -/
theorem rc1_pauliTwirl_average {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    (c : Fin (L + 1) → Fin N → Clifford1) (ρ : QubitMat N) :
    (((4 : ℂ) ^ N)⁻¹ ^ L) • ∑ R : Fin L → PauliString N,
      twirledGeneralPhysMap gate (twirlCompilePerm gatePerm R c) hardNoise easyNoise ρ =
    twirledGeneralPhysMap gate c (fun l ↦ pauliTwirl (effRoundNoise gate hardNoise easyNoise l))
      (lastOnlyEasyNoise L (easyNoise (Fin.last L))) ρ := by
  induction L generalizing ρ with
  | zero => simp [twirlCompilePerm, Fin.last_zero, lastOnlyEasyNoise]
  | succ L ih =>
    rw [← Equiv.sum_comp (finConsEquiv L), Fintype.sum_prod_type, pow_succ', ← smul_smul, smul_sum]
    set X₀ := (gate 0 : QubitMat N) * (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
      (gate 0 : QubitMat N)ᴴ
    let g' (l : Fin L) := gate l.succ; let gp' (l : Fin L) := gatePerm l.succ
    let hn' (l : Fin L) := hardNoise l.succ
    let en' (l : Fin (L + 1)) := easyNoise l.succ; let c' (l : Fin (L + 1)) := c l.succ
    let E₀ := effRoundNoise gate hardNoise easyNoise 0
    have hinner (R₀ : PauliString N) :
        let Q₀ := gatePerm 0 R₀
        (((4 : ℂ) ^ N)⁻¹ ^ L) • ∑ R' : Fin L → PauliString N,
          twirledGeneralPhysMap gate (twirlCompilePerm gatePerm (finConsEquiv L (R₀, R')) c)
            hardNoise easyNoise ρ =
        twirledGeneralPhysMap g' c' (fun l ↦ pauliTwirl (effRoundNoise g' hn' en' l))
          (lastOnlyEasyNoise L (en' (Fin.last L)))
          (pauliStringOp Q₀ * E₀ (pauliStringOp Q₀ * X₀ * pauliStringOp Q₀) *
            pauliStringOp Q₀) := by
      intro Q₀
      have hepL0 := Classical.choose_spec (exists_cliffordStringOp_pauli_left R₀)
      have hepR1 := Classical.choose_spec (exists_cliffordStringOp_pauli_right Q₀)
      have hterm (R' : Fin L → PauliString N) :
          twirledGeneralPhysMap gate (twirlCompilePerm gatePerm (finConsEquiv L (R₀, R')) c)
            hardNoise easyNoise ρ =
          twirledGeneralPhysMap g' (twirlCompilePerm gp' R' c') hn' en'
            (pauliStringOp Q₀ * E₀ (pauliStringOp Q₀ * X₀ * pauliStringOp Q₀) *
              pauliStringOp Q₀) := by
        have ⟨hc0, hct⟩ := twirlCompilePerm_succ_eval gatePerm (finConsEquiv L (R₀, R')) c
        rw [show finConsEquiv L (R₀, R') 0 = R₀ from rfl] at hc0 hct
        rw [show (fun l : Fin L ↦ finConsEquiv L (R₀, R') l.succ) = R' from rfl] at hct
        rw [twirledGeneralPhysMap_succ, hc0, hct, hepL0,
          generalPhysMap_perm_zero g' hn' en' (U₀ := pauliStringOp Q₀)
            (fun d Y ↦ by simpa [pauliStringOp_conjTranspose] using hepR1 d Y),
          pauliStringOp_conjTranspose]; congr 2
        have hinv := LinearMap.congr_fun (krausConj_unitary_inv (gate 0).2).2
          (pauliStringOp R₀ * (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
            pauliStringOp R₀)
        simp only [LinearMap.comp_apply, krausConjLinearMap_apply, LinearMap.id_apply] at hinv
        simp only [E₀, effRoundNoise, LinearMap.comp_apply, krausConjLinearMap_apply,
          Fin.castSucc_zero, X₀]
        rw [← isPauliPermGate_krausConj_comm (gate 0).2 (hperm 0) R₀, hinv]
      simp_rw [hterm]; exact ih g' gp' (fun l ↦ hperm l.succ) hn' en' c' _
    simp_rw [hinner, ← map_sum, ← map_smul]
    rw [Equiv.sum_comp (gatePerm 0) (fun Q ↦ pauliStringOp Q *
      E₀ (pauliStringOp Q * X₀ * pauliStringOp Q) * pauliStringOp Q), ← pauliTwirl_apply,
      ← lastOnlyEasyNoise_succ_tail]
    simp only [twirledGeneralPhysMap_succ, lastOnlyEasyNoise,
      show ((0 : Fin (L + 2)) : ℕ) < L + 1 by simp, ↓reduceIte, LinearMap.id_apply, X₀,
      E₀, g', hn', en', c']; rfl
/-- **Lemma 5 (`lemma:RC1`, `main.tex:550-552`) — Time-independent Markovian randomized
compiling**. -/
theorem rc1_markovian_randomized_compiling {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardNoise l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyNoise l)) :
    let p : Fin L → PauliString N → ℝ :=
      fun l ↦ pauliTwirlProb (effRoundNoise gate hardNoise easyNoise l)
    (∀ l A, 0 ≤ p l A) ∧ (∀ l, ∑ A : PauliString N, p l A = 1) ∧
    (∀ (R : Fin L → PauliString N) (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N),
      shallowTwirledPostUnitary gate (twirlCompilePerm gatePerm R c) * X *
          (shallowTwirledPostUnitary gate (twirlCompilePerm gatePerm R c))ᴴ =
        shallowTwirledPostUnitary gate c * X * (shallowTwirledPostUnitary gate c)ᴴ) ∧
    (∀ (c : Fin (L + 1) → Fin N → Clifford1) (ρ : QubitMat N),
      (((4 : ℂ) ^ N)⁻¹ ^ L) • ∑ R : Fin L → PauliString N,
        twirledGeneralPhysMap gate (twirlCompilePerm gatePerm R c) hardNoise easyNoise ρ =
      twirledGeneralPhysMap gate c (fun l ↦ stochasticPauliChannel (p l))
        (lastOnlyEasyNoise L (easyNoise (Fin.last L))) ρ) := by
  intro p
  have heff (l : Fin L) := isQuantumChannel_effRoundNoise gate hardNoise easyNoise l
    (hhard l) (heasy l.castSucc)
  refine ⟨fun l A ↦ pauliTwirlProb_nonneg (heff l).isCPMap A,
    fun l ↦ sum_pauliTwirlProb (heff l).trace_eq,
    fun R c X ↦ twirlCompilePerm_postUnitary gate gatePerm hperm R c X, fun c ρ ↦ ?_⟩
  rw [rc1_pauliTwirl_average gate gatePerm hperm hardNoise easyNoise c ρ,
    show (fun l : Fin L ↦ pauliTwirl (effRoundNoise gate hardNoise easyNoise l)) =
      fun l ↦ stochasticPauliChannel (p l) from
      funext fun l ↦ pauliTwirl_eq_stochasticPauliChannel (heff l)]

/-! ### 3. Theorem 3 (`thm:noise`) & Theorem 6 (`thm:nonmarkovian-noise_app`) -/
/-- Bitstring XOR action `b ↦ b ⊕ x(R)` flipping site $j$ iff $R_j \in \{X, Y\}$. -/
def pauliBitFlip {N : ℕ} (R : PauliString N) (b : Fin N → Fin 2) : Fin N → Fin 2 :=
  fun j ↦ if R j = .X ∨ R j = .Y then b j + 1 else b j
theorem pauliBitFlip_involutive {N : ℕ} (R : PauliString N) :
    Function.Involutive (pauliBitFlip R) := fun b ↦ by
  funext j; dsimp [pauliBitFlip]
  by_cases h : R j = .X ∨ R j = .Y
  · simp only [h, ↓reduceIte]; generalize b j = bj; fin_cases bj <;> decide
  · simp [h]
/-- Exact computational-basis Pauli-twirl identity:
$P_R |b\rangle\langle b| P_R = |b \oplus x(R)\rangle\langle b \oplus x(R)|$. -/
theorem pauliStringOp_conj_basisProj {N : ℕ} (R : PauliString N) (b : Fin N → Fin 2) :
    pauliStringOp R * basisProj b * pauliStringOp R = basisProj (pauliBitFlip R b) := by
  have hsingle (p : PauliOp) (a : Fin 2) : pauliMat p * Matrix.single a a (1 : ℂ) * pauliMat p =
      Matrix.single (if p = .X ∨ p = .Y then a + 1 else a)
        (if p = .X ∨ p = .Y then a + 1 else a) (1 : ℂ) := by
    cases p <;> fin_cases a <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  have hbp (x : Fin N → Fin 2) :
      basisProj x = Matrix.piKronecker fun j ↦ Matrix.single (x j) (x j) (1 : ℂ) := by
    ext r c; simp only [basisProj_apply, Matrix.piKronecker_apply, Matrix.single_apply]
    by_cases h : x = r ∧ x = c
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [eq_false h, ↓reduceIte]
      have ⟨j, hj⟩ : ∃ j : Fin N, ¬(x j = r j ∧ x j = c j) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [eq_false hj])).symm
  rw [hbp b, hbp (pauliBitFlip R b), pauliStringOp_def, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul]; congr 1; funext j; exact hsingle (R j) (b j)
private lemma stochasticPauliChannel_pauli_comm {N : ℕ} {p : PauliString N → ℝ}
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
private lemma shadowChannel_eq_of_avg {N L : ℕ} {α : Type*} [Fintype α]
    (hcard : (Fintype.card α : ℂ) ≠ 0) (gate : Fin L → QubitUnitary N)
    (phys₁ phys₂ : (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) (ρ : QubitMat N)
    (f : α → (Fin (L + 1) → Fin N → Clifford1) → QubitMat N)
    (hstep : ∀ a : α, (mkShallowEnsemble N L gate phys₁).shadowChannel ρ =
      ∑ c : Fin (L + 1) → Fin N → Clifford1, (((24 : ℝ)⁻¹ ^ ((L + 1) * N) : ℝ) : ℂ) •
        ∑ b : Fin N → Fin 2, (basisProj b * f a c).trace •
          (mkShallowEnsemble N L gate phys₁).snapshot c b)
    (havg : ∀ c, ((Fintype.card α : ℂ)⁻¹) • ∑ a : α, f a c = phys₂ c ρ) :
    (mkShallowEnsemble N L gate phys₁).shadowChannel ρ =
      (mkShallowEnsemble N L gate phys₂).shadowChannel ρ := by
  rw [show (mkShallowEnsemble N L gate phys₁).shadowChannel ρ =
      (Fintype.card α : ℂ)⁻¹ • ∑ _a : α, (mkShallowEnsemble N L gate phys₁).shadowChannel ρ by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]]
  conv_lhs => arg 2; arg 2; ext a; rw [hstep a]
  rw [sum_comm, smul_sum, shadowChannel_def]; refine sum_congr rfl fun c _ ↦ ?_
  rw [← smul_sum, smul_comm]; congr 1; rw [sum_comm, smul_sum]; refine sum_congr rfl fun b _ ↦ ?_
  rw [← sum_smul, smul_smul, mkShallowEnsemble_snapshot_eq N L gate phys₁ phys₂ c b,
    outcomeProb_def]
  congr 1; rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← smul_eq_mul, ← Matrix.trace_smul,
    ← Matrix.mul_smul, havg c]; rfl
/-- Linearity of `shadowChannel` in finite linear combinations of physical channels. -/
theorem mkShallowEnsemble_shadowChannel_linear_comb {N L : ℕ} {E : Type*} [Fintype E]
    (gate : Fin L → QubitUnitary N) (w : E → ℂ)
    (phys : E → (Fin (L + 1) → Fin N → Clifford1) → QubitMap N) (ρ : QubitMat N) :
    (mkShallowEnsemble N L gate fun c ↦ ∑ α : E, w α • phys α c).shadowChannel ρ =
      ∑ α : E, w α • (mkShallowEnsemble N L gate (phys α)).shadowChannel ρ := by
  let snap c b := (mkShallowEnsemble N L gate fun _ ↦ 0).snapshot c b
  have hs1 (c b) : (mkShallowEnsemble N L gate fun c ↦ ∑ α : E, w α • phys α c).snapshot c b =
      snap c b := mkShallowEnsemble_snapshot_eq N L gate _ _ c b
  have hs2 (α c b) : (mkShallowEnsemble N L gate (phys α)).snapshot c b = snap c b :=
    mkShallowEnsemble_snapshot_eq N L gate _ _ c b
  simp only [shadowChannel_def, outcomeProb_def, hs1, hs2]
  simp only [mkShallowEnsemble, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_sum,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, sum_smul, smul_sum,
    smul_smul]
  symm; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ congrArg (· • _) (by ring)
/-- Replacing the final slot of `lastOnlyEasyNoise` by its Pauli twirl yields a stochastic Pauli
readout layer. -/
theorem lastOnlyEasyNoise_readoutTwirl {N L : ℕ} (ro : QubitMap N) (hro : IsQuantumChannel ro) :
    (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then lastOnlyEasyNoise L ro l
      else pauliTwirl (lastOnlyEasyNoise L ro (Fin.last L))) =
    lastOnlyEasyNoise L (stochasticPauliChannel (pauliTwirlProb ro)) :=
  funext fun l ↦ by
    dsimp only [lastOnlyEasyNoise]
    by_cases hlt : (l : ℕ) < L <;> [simp [hlt]; simp [hlt,
      pauliTwirl_eq_stochasticPauliChannel hro]]
/-- Final-layer readout noise can be Pauli-twirled without changing `shadowChannel`. -/
theorem shadowChannel_twirledGeneral_eq_readoutTwirl {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) (ρ : QubitMat N) :
    (twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise).shadowChannel ρ =
      (twirledGeneralNoisyEnsemble N L gate hardNoise
        (fun l ↦ if (l : ℕ) < L then easyNoise l
          else pauliTwirl (easyNoise (Fin.last L)))).shadowChannel ρ := by
  let phys₁ := fun d ↦ twirledGeneralPhysMap gate d hardNoise easyNoise
  refine shadowChannel_eq_of_avg
    (by rw [Fintype.card_fun, card_pauliOp, Fintype.card_fin]; positivity) gate phys₁ _ ρ
    (fun (R : PauliString N) c ↦ pauliStringOp R * easyNoise (Fin.last L)
      (pauliStringOp R * twirledGeneralPhysMap gate c hardNoise
        (fun l ↦ if (l : ℕ) < L then easyNoise l else LinearMap.id) ρ * pauliStringOp R) *
      pauliStringOp R) (fun R ↦ ?_) (fun c ↦ ?_)
  · obtain ⟨epL, hepL⟩ := exists_cliffordStringOp_pauli_left R
    let ep := permAtCoordLocal (Fin.last L) epL
    let eB : Equiv.Perm (Fin N → Fin 2) := (pauliBitFlip_involutive R).toPerm (pauliBitFlip R)
    rw [shadowChannel_def]; change ∑ c, _ = _; rw [← Equiv.sum_comp ep]
    refine sum_congr rfl fun c _ ↦ congrArg _ ?_; rw [← Equiv.sum_comp eB]
    refine sum_congr rfl fun b _ ↦ ?_
    have hsnap : (mkShallowEnsemble N L gate phys₁).snapshot (ep c) (eB b) =
        (mkShallowEnsemble N L gate phys₁).snapshot c b := by
      let U := shallowTwirledPostUnitary gate c
      simp only [snapshot_def, mkShallowEnsemble, krausConjLinearMap_apply,
        Matrix.conjTranspose_conjTranspose]
      refine (matrix_eq_of_trace_mul_eq_local
        (B := Uᴴ * (pauliStringOp R * basisProj (eB b) * pauliStringOp R) * U) fun X ↦ ?_).trans ?_
      · rw [trace_mul_conj_local, Matrix.trace_mul_comm, postUnitary_perm_last gate hepL c X,
          trace_mul_conj_local]; conv_rhs => rw [trace_mul_conj_local, Matrix.trace_mul_comm]
      · rw [pauliStringOp_conj_basisProj]
        simpa [eB] using congrArg (fun x ↦ Uᴴ * basisProj x * U) (pauliBitFlip_involutive R b)
    rw [hsnap, outcomeProb_def]; change _ • _ = (basisProj b * _).trace • _; congr 1
    change (basisProj (eB b) * phys₁ (ep c) ρ).trace = _
    rw [generalPhysMap_perm_last_pauli gate hardNoise easyNoise hepL c ρ,
      show eB b = pauliBitFlip R b from rfl, ← pauliStringOp_conj_basisProj R b,
      trace_mul_conj_local]
  · rw [Fintype.card_fun, card_pauliOp, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← pauliTwirl_apply, twirledGeneralPhysMap_pull_last]
/-- Randomized compiling preserves `shadowChannel` of `twirledGeneralNoisyEnsemble`. -/
theorem shadowChannel_twirledGeneral_eq_rc1 {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N) (ρ : QubitMat N) :
    (twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise).shadowChannel ρ =
      (twirledGeneralNoisyEnsemble N L gate
        (fun l ↦ pauliTwirl (effRoundNoise gate hardNoise easyNoise l))
        (lastOnlyEasyNoise L (easyNoise (Fin.last L)))).shadowChannel ρ := by
  let phys₁ := fun d ↦ twirledGeneralPhysMap gate d hardNoise easyNoise
  refine shadowChannel_eq_of_avg (by
      rw [Fintype.card_fun, Fintype.card_fun, card_pauliOp, Fintype.card_fin, Fintype.card_fin]
      positivity) gate phys₁ _ ρ
    (fun (R : Fin L → PauliString N) c ↦ phys₁ (twirlCompilePerm gatePerm R c) ρ)
    (fun R ↦ ?_) (fun c ↦ ?_)
  · rw [shadowChannel_def]; change ∑ c, _ = _; rw [← Equiv.sum_comp (twirlCompilePerm gatePerm R)]
    refine sum_congr rfl fun c _ ↦ congrArg _ (sum_congr rfl fun b _ ↦ ?_)
    have hsnap : (mkShallowEnsemble N L gate phys₁).snapshot (twirlCompilePerm gatePerm R c) b =
        (mkShallowEnsemble N L gate phys₁).snapshot c b := by
      simp only [snapshot_def, mkShallowEnsemble, krausConjLinearMap_apply,
        Matrix.conjTranspose_conjTranspose]
      exact matrix_eq_of_trace_mul_eq_local fun X ↦ by
        rw [trace_mul_conj_local, trace_mul_conj_local,
          twirlCompilePerm_postUnitary gate gatePerm hperm R c X]
    rw [hsnap, outcomeProb_def]; rfl
  · rw [Fintype.card_fun, Fintype.card_fun, card_pauliOp, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow,
      rc1_pauliTwirl_average gate gatePerm hperm hardNoise easyNoise c ρ]
/-- Equal `shadowChannel` on Pauli-scrambled ensembles implies equal `pauliWeight`. -/
theorem pauliWeight_eq_of_shadowChannel_eq {N : ℕ} {ι₁ ι₂ : Type*}
    {E₁ : ClassicalShadowEnsemble N ι₁} {E₂ : ClassicalShadowEnsemble N ι₂}
    (h1 : E₁.IsPauliScrambled) (h2 : E₂.IsPauliScrambled)
    (hsh : ∀ ρ, E₁.shadowChannel ρ = E₂.shadowChannel ρ) (P : PauliString N) :
    E₁.pauliWeight P = E₂.pauliWeight P := by
  have htr : (E₁.shadowChannel (pauliStringOp P) * pauliStringOp P).trace =
      (E₂.shadowChannel (pauliStringOp P) * pauliStringOp P).trace := by rw [hsh]
  rw [E₁.trace_shadowChannel_mul_pauli h1 _ P, E₂.trace_shadowChannel_mul_pauli h2 _ P,
    pauliStringOp_mul_self, trace_one_qubit] at htr
  exact mul_right_cancel₀ (pow_ne_zero N (by norm_num)) htr
/-- **Theorem 3 (`thm:noise`, `main.tex:264-266`) & Theorem 6 (`thm:nonmarkovian-noise_app`,
`main.tex:554-574`)**: any time-independent Markovian noisy shallow circuit matches its effective
stochastic Pauli noise model in `shadowChannel` and `pauliWeight`, with unbiased linear observable
and 2-copy U-statistic estimation. -/
theorem thm_markovianNoise_effective_shadow {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardNoise : Fin L → QubitMap N) (easyNoise : Fin (L + 1) → QubitMap N)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardNoise l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyNoise l)) :
    let E_phys := twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise
    let pLayer : Fin L → PauliString N → ℝ :=
      fun l ↦ pauliTwirlProb (effRoundNoise gate hardNoise easyNoise l)
    let pRo : PauliString N → ℝ := pauliTwirlProb (easyNoise (Fin.last L))
    let E_eff := twirledGeneralNoisyEnsemble N L gate (fun l ↦ stochasticPauliChannel (pLayer l))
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
          (ρ * ρ).trace)) := by
  intro E_phys pLayer pRo E_eff
  have heff (l : Fin L) := isQuantumChannel_effRoundNoise gate hardNoise easyNoise l
    (hhard l) (heasy l.castSucc)
  have hro := heasy (Fin.last L); have hpRo_nn : ∀ A, 0 ≤ pRo A := pauliTwirlProb_nonneg hro.isCPMap
  have hscr_phys := isPauliScrambled_twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise
  have hscr_eff : E_eff.IsLocallyCliffordScrambled :=
    isLocallyCliffordScrambled_twirledGeneralNoisyEnsemble_of_commute N L gate _ _ fun b X ↦ by
      rw [lastOnlyEasyNoise_last]; exact stochasticPauliChannel_pauli_comm hpRo_nn _ X
  have hsh : ∀ ρ, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ := fun ρ ↦ by
    rw [shadowChannel_twirledGeneral_eq_rc1 gate gatePerm hperm hardNoise easyNoise ρ,
      shadowChannel_twirledGeneral_eq_readoutTwirl,
      show (fun l : Fin L ↦ pauliTwirl (effRoundNoise gate hardNoise easyNoise l)) =
        fun l ↦ stochasticPauliChannel (pLayer l) from
        funext fun l ↦ pauliTwirl_eq_stochasticPauliChannel (heff l),
      lastOnlyEasyNoise_readoutTwirl _ hro]
  have hpw : ∀ P, E_phys.pauliWeight P = E_eff.pauliWeight P :=
    pauliWeight_eq_of_shadowChannel_eq hscr_phys hscr_eff.isPauliScrambled hsh
  refine ⟨fun l A ↦ pauliTwirlProb_nonneg (heff l).isCPMap A,
    fun l ↦ sum_pauliTwirlProb (heff l).trace_eq, hpRo_nn, sum_pauliTwirlProb hro.trace_eq,
    hscr_eff, hsh, hpw, fun hω ↦ ⟨fun ρ O ↦ ?_, fun {_} hK {_} hρ ↦ ?_⟩⟩
  · simpa only [← hpw] using
      E_phys.observable_estimator_unbiased hscr_phys (fun P ↦ by rw [hpw P]; exact hω P) ρ O
  · have h2 := E_phys.twoCopyUStatistic_expectation hK hscr_phys
      (fun P ↦ by rw [hpw P]; exact hω P) fun c _ ↦
        (isDensityMatrix_twirledGeneral_physChannel gate hardNoise easyNoise hhard heasy c hρ).trace
    exact ⟨h2, by rw [h2, trace_kroneckerComm_mul_kronecker_self]⟩
/-- **Theorem 3 (`thm:noise`, `main.tex:264-266`) — Coherent-error corollary**. -/
theorem thm_noise_coherent_errors {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (errUnitary : Fin L → QubitUnitary N) (errReadout : QubitUnitary N) :
    let hardNoise : Fin L → QubitMap N :=
      fun l ↦ krausConjLinearMap (errUnitary l : QubitMat N)
    let easyNoise : Fin (L + 1) → QubitMap N :=
      lastOnlyEasyNoise L (krausConjLinearMap (errReadout : QubitMat N))
    let E_phys := twirledGeneralNoisyEnsemble N L gate hardNoise easyNoise
    let pLayer : Fin L → PauliString N → ℝ := fun l ↦ pauliTwirlProb (hardNoise l)
    let pRo : PauliString N → ℝ := pauliTwirlProb (krausConjLinearMap (errReadout : QubitMat N))
    let E_eff := twirledGeneralNoisyEnsemble N L gate (fun l ↦ stochasticPauliChannel (pLayer l))
      (lastOnlyEasyNoise L (stochasticPauliChannel pRo))
    (∀ l A, 0 ≤ pLayer l A) ∧ (∀ l, ∑ A : PauliString N, pLayer l A = 1) ∧
    (∀ A, 0 ≤ pRo A) ∧ (∑ A : PauliString N, pRo A = 1) ∧
    (∀ ρ, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ) ∧
    (∀ P, E_phys.pauliWeight P = E_eff.pauliWeight P) ∧
    ((∀ P : PauliString N, E_eff.pauliWeight P ≠ 0) → ∀ (ρ O : QubitMat N),
      ((2 : ℂ) ^ N)⁻¹ * ∑ P : PauliString N, (E_eff.pauliWeight P)⁻¹ *
        (E_phys.shadowChannel ρ * pauliStringOp P).trace * (O * pauliStringOp P).trace =
        (ρ * O).trace) := by
  intro hardNoise easyNoise E_phys pLayer pRo E_eff
  have heasy (l : Fin (L + 1)) : IsQuantumChannel (easyNoise l) := by
    dsimp only [easyNoise, lastOnlyEasyNoise]
    split_ifs <;> [exact isQuantumChannel_id; exact isQuantumChannel_unitary_conj errReadout.2]
  have hmain := thm_markovianNoise_effective_shadow gate gatePerm hperm hardNoise easyNoise
    (fun l ↦ isQuantumChannel_unitary_conj (errUnitary l).2) heasy
  rw [show (fun l : Fin L ↦ pauliTwirlProb (effRoundNoise gate hardNoise easyNoise l)) = pLayer from
      funext fun l ↦ by rw [effRoundNoise_eq_hardNoise_of_ideal_easy _ _ _ l
        (lastOnlyEasyNoise_castSucc _ l)],
    show pauliTwirlProb (easyNoise (Fin.last L)) = pRo by simp [easyNoise, pRo]] at hmain
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.1, fun hω ↦ (hmain.2.2.2.2.2.2.2 hω).1⟩

end Papers.arxiv_2402_17911
