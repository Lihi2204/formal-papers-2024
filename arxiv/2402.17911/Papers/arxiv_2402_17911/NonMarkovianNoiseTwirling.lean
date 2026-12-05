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

/-!
# Multi-Layer Non-Markovian Noise Twirling for Robust Shallow Shadows

Formalizes Theorem 10 (`\label{thm:non-markovian}`, `main.tex:597-602`, Fig. 7(c) at
`main.tex:542-547`) under standard Lean axioms for `arXiv:2402.17911v2`. The bipartite
environment-Kraus two-stage corollary (`lemma:RC3` + `thm:non-markovian`) lives in
`NonMarkovianEnvKraus.lean`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator
open QuantumInformation (IsCPMap IsQuantumChannel krausConjLinearMap krausConjLinearMap_apply
  isQuantumChannel_iff isQuantumChannel_id isCPMap_conj isCPMap_iff isCPMap_iff_exists_kraus
  isCPMap_sum blockLift blockLift_apply)
open ClassicalShadowEnsemble (snapshot_def outcomeProb_def shadowChannel_def isPauliScrambled_iff)
open Finset (sum_congr sum_comm smul_sum sum_smul sum_eq_single)

/-! ### 0. Private Matrix, Kronecker, and Clifford-Twirl Helpers -/

private lemma trace_mul_conj_nm {m : Type*} [Fintype m] (A U B V : Matrix m m ℂ) :
    (A * (U * B * V)).trace = ((V * A * U) * B).trace := by
  rw [← Matrix.mul_assoc A (U * B) V, Matrix.trace_mul_comm (A * (U * B)) V]
  simp only [Matrix.mul_assoc]
private lemma matrix_eq_of_trace_mul_eq_nm {N : ℕ} {A B : QubitMat N}
    (h : ∀ X : QubitMat N, (X * A).trace = (X * B).trace) : A = B := by
  ext i j; have hij := h (Matrix.single j i 1)
  have hs (M : QubitMat N) : (Matrix.single j i (1 : ℂ) * M).trace = M i j := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul,
      one_mul, zero_mul]
    rw [sum_eq_single j (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm]) (by simp),
      sum_eq_single i (fun _ _ hk ↦ by simp [hk.symm]) (by simp)]; simp
  rwa [hs A, hs B] at hij
private lemma sum_kronecker {ι l m n p : Type*} (s : Finset ι)
    (A : ι → Matrix l m ℂ) (B : Matrix n p ℂ) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]
private lemma kronecker_sum {ι l m n p : Type*} (s : Finset ι)
    (A : Matrix l m ℂ) (B : ι → Matrix n p ℂ) : A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
private lemma one_kronecker_one {N : ℕ} {E : Type*} [DecidableEq E] :
    (1 : QubitMat N) ⊗ₖ (1 : Matrix E E ℂ) = 1 := by
  ext ⟨s₁, e₁⟩ ⟨s₂, e₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases he : e₁ = e₂ <;> simp [he, and_comm]
private lemma unitary_mul_ct_nm {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
private lemma unitary_ct_mul_nm {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
private lemma isPauliPermGate_krausConj_comm_nm {N : ℕ} {U : QubitMat N} (hU : U ∈ QubitUnitary N)
    {π : Equiv.Perm (PauliString N)} (hπ : IsPauliPermGate U π) (R : PauliString N)
    (X : QubitMat N) :
    U * (pauliStringOp R * X * pauliStringOp R) * Uᴴ =
      pauliStringOp (π R) * (U * X * Uᴴ) * pauliStringOp (π R) := by
  obtain ⟨ε, hε, hconj⟩ := (isPauliPermGate_iff U π).mp hπ R
  have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [show U * (pauliStringOp R * X * pauliStringOp R) * Uᴴ =
      (U * pauliStringOp R * Uᴴ) * (U * X * Uᴴ) * (U * pauliStringOp R * Uᴴ) by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, unitary_ct_mul_nm hU, Matrix.one_mul,
          ← Matrix.mul_assoc Uᴴ U, unitary_ct_mul_nm hU, Matrix.one_mul], hconj]
  simp only [Matrix.smul_mul, Matrix.mul_smul]; rw [smul_smul, hε2, one_smul]
private lemma cliffordStringOp_pauli_nm {N : ℕ} (R : PauliString N) :
    cliffordStringOp (fun j ↦ (CliffordCoset.id, R j)) = pauliStringOp R := by
  rw [cliffordStringOp_def, pauliStringOp_def]; congr 1; funext j; simp [clifford1Mat_def]
private lemma piKronecker_conj_lift_nm {N : ℕ} (U V W : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ j p, U j * pauliMat p * (U j)ᴴ = V j * (W j * pauliMat p * (W j)ᴴ) * (V j)ᴴ)
    (X : QubitMat N) :
    Matrix.piKronecker U * X * (Matrix.piKronecker U)ᴴ = Matrix.piKronecker V *
      (Matrix.piKronecker W * X * (Matrix.piKronecker W)ᴴ) * (Matrix.piKronecker V)ᴴ := by
  conv_lhs => rw [pauli_basis_expansion X]
  conv_rhs => rw [pauli_basis_expansion X]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (sum_congr rfl fun P _ ↦ congrArg _ ?_)
  simp only [pauliStringOp_def, Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  congr 1; funext j; exact h j (P j)
private lemma exists_cliffordStringOp_conj_right_nm {N : ℕ} (c₀ : Fin N → Clifford1) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QubitMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ = cliffordStringOp c *
        (cliffordStringOp c₀ * X * (cliffordStringOp c₀)ᴴ) * (cliffordStringOp c)ᴴ := by
  choose e he using fun j : Fin N ↦ clifford1_conj_right_perm (c₀ j)
  exact ⟨Equiv.piCongrRight e, fun c X ↦ by
    simpa only [cliffordStringOp_def, Equiv.piCongrRight_apply, Pi.map_apply] using
      piKronecker_conj_lift_nm (fun j ↦ clifford1Mat (e j (c j))) (fun j ↦ clifford1Mat (c j))
        (fun j ↦ clifford1Mat (c₀ j)) (fun j p ↦ he j (c j) (pauliMat p)) X⟩
private lemma exists_cliffordStringOp_pauli_left_nm {N : ℕ} (R : PauliString N) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QubitMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        pauliStringOp R * (cliffordStringOp c * X * (cliffordStringOp c)ᴴ) * pauliStringOp R := by
  choose e he using fun j : Fin N ↦ clifford1_conj_left_perm (CliffordCoset.id, R j)
  exact ⟨Equiv.piCongrRight e, fun c X ↦ by
    simpa only [cliffordStringOp_def, pauliStringOp_def, Matrix.piKronecker_conjTranspose,
      pauliMat_conjTranspose, Equiv.piCongrRight_apply, Pi.map_apply] using
      piKronecker_conj_lift_nm (fun j ↦ clifford1Mat (e j (c j))) (fun j ↦ pauliMat (R j))
        (fun j ↦ clifford1Mat (c j)) (fun j p ↦ by
          simpa [clifford1Mat_def, pauliMat_conjTranspose] using he j (c j) (pauliMat p)) X⟩
private lemma exists_cliffordStringOp_pauli_right_nm {N : ℕ} (R : PauliString N) :
    ∃ ep : Equiv.Perm (Fin N → Clifford1), ∀ (c : Fin N → Clifford1) (X : QubitMat N),
      cliffordStringOp (ep c) * X * (cliffordStringOp (ep c))ᴴ =
        cliffordStringOp c * (pauliStringOp R * X * pauliStringOp R) * (cliffordStringOp c)ᴴ := by
  obtain ⟨ep, hep⟩ := exists_cliffordStringOp_conj_right_nm (fun j ↦ (CliffordCoset.id, R j))
  exact ⟨ep, fun c X ↦ by
    simpa [cliffordStringOp_pauli_nm, pauliStringOp_conjTranspose] using hep c X⟩
private def permAtCoordNM {α : Type*} {n : ℕ} (k : Fin n) (ep : Equiv.Perm α) :
    Equiv.Perm (Fin n → α) where
  toFun c i := if i = k then ep (c k) else c i
  invFun c i := if i = k then ep.symm (c k) else c i
  left_inv c := funext fun i ↦ by dsimp; by_cases h : i = k <;> simp [h]
  right_inv c := funext fun i ↦ by dsimp; by_cases h : i = k <;> simp [h]
private lemma permAtCoordNM_zero {α : Type*} {L : ℕ} (ep : Equiv.Perm α) (c : Fin (L + 1) → α) :
    permAtCoordNM 0 ep c 0 = ep (c 0) := by simp [permAtCoordNM]
private lemma permAtCoordNM_zero_tail {α : Type*} {L : ℕ} (ep : Equiv.Perm α)
    (c : Fin (L + 2) → α) :
    (fun l : Fin (L + 1) ↦ permAtCoordNM 0 ep c l.succ) = fun l ↦ c l.succ :=
  funext fun l ↦ by simp [permAtCoordNM, Fin.succ_ne_zero]
private lemma permAtCoordNM_last_ht {α : Type*} {L : ℕ} (ep : Equiv.Perm α)
    (c : Fin (L + 2) → α) :
    permAtCoordNM (Fin.last (L + 1)) ep c 0 = c 0 ∧
    (fun l : Fin (L + 1) ↦ permAtCoordNM (Fin.last (L + 1)) ep c l.succ) =
      permAtCoordNM (Fin.last L) ep (fun l ↦ c l.succ) :=
  ⟨by simp [permAtCoordNM, Fin.ext_iff], funext fun l ↦ by simp [permAtCoordNM, Fin.ext_iff]⟩
private lemma jointMat_ext_sysBlock {N : ℕ} {E : Type*} {M₁ M₂ : JointMat N E}
    (h : ∀ e₁ e₂ : E, sysBlock M₁ e₁ e₂ = sysBlock M₂ e₁ e₂) : M₁ = M₂ := by
  ext ⟨s₁, e₁⟩ ⟨s₂, e₂⟩; exact congr_fun₂ (h e₁ e₂) s₁ s₂
private lemma sysBlock_add {N : ℕ} {E : Type*} (M₁ M₂ : JointMat N E) (e₁ e₂ : E) :
    sysBlock (M₁ + M₂) e₁ e₂ = sysBlock M₁ e₁ e₂ + sysBlock M₂ e₁ e₂ := rfl
private lemma sysBlock_smul {N : ℕ} {E : Type*} (z : ℂ) (M : JointMat N E) (e₁ e₂ : E) :
    sysBlock (z • M) e₁ e₂ = z • sysBlock M e₁ e₂ := rfl
/-- System-block extraction distributes over finite sums of joint matrices. -/
theorem sysBlock_sum {N : ℕ} {E ι : Type*} (s : Finset ι) (f : ι → JointMat N E)
    (e₁ e₂ : E) : sysBlock (∑ i ∈ s, f i) e₁ e₂ = ∑ i ∈ s, sysBlock (f i) e₁ e₂ := by
  ext s₁ s₂; simp [sysBlock_apply]
private lemma sysBlock_kron {N : ℕ} {E : Type*} (X : QubitMat N) (σ : Matrix E E ℂ)
    (e₁ e₂ : E) : sysBlock (X ⊗ₖ σ) e₁ e₂ = σ e₁ e₂ • X := by
  ext s₁ s₂; simp [sysBlock_apply, mul_comm]
private lemma jointMat_eq_sum_sysBlock_kron {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (M : JointMat N E) : M = ∑ e₁ : E, ∑ e₂ : E, sysBlock M e₁ e₂ ⊗ₖ Matrix.single e₁ e₂ 1 := by
  ext ⟨s₁, f₁⟩ ⟨s₂, f₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sysBlock_apply, Matrix.single_apply]
  rw [sum_eq_single f₁ (fun e₁ _ h ↦ Finset.sum_eq_zero fun e₂ _ ↦ by simp [h]) (by simp),
    sum_eq_single f₂ (fun e₂ _ h ↦ by simp [h]) (by simp)]; simp
private lemma jointMat_eq_sum_pauliCoeff {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (M : JointMat N E) : M = ∑ e₁ : E, ∑ e₂ : E, ∑ P : PauliString N,
      pauliCoeff (sysBlock M e₁ e₂) P • (pauliStringOp P ⊗ₖ Matrix.single e₁ e₂ 1) := by
  conv_lhs => rw [jointMat_eq_sum_sysBlock_kron M]
  refine sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ ?_
  conv_lhs => arg 2; rw [matrix_eq_sum_pauliCoeff (sysBlock M e₁ e₂)]
  rw [sum_kronecker]; exact sum_congr rfl fun P _ ↦ Matrix.smul_kronecker _ _ _
private lemma posSemidef_re_im_trace {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : 0 ≤ M.trace.re ∧ M.trace.im = 0 :=
  let h := Complex.nonneg_iff.mp hM.trace_nonneg; ⟨h.1, h.2.symm⟩
private noncomputable def tensorAppendEnv {N : ℕ} {E : Type*} (ρE : Matrix E E ℂ) :
    QubitMat N →ₗ[ℂ] JointMat N E where
  toFun ρ := ρ ⊗ₖ ρE
  map_add' _ _ := Matrix.add_kronecker _ _ _
  map_smul' z ρ := by rw [RingHom.id_apply, Matrix.smul_kronecker]
private lemma isQuantumChannel_tensorAppendEnv {N : ℕ} {E : Type*} [Fintype E]
    {ρE : Matrix E E ℂ} (hρE : Matrix.IsDensityMatrix ρE) :
    IsQuantumChannel (tensorAppendEnv (N := N) ρE) := by
  refine isQuantumChannel_iff.mpr ⟨isCPMap_iff.mpr fun k M hM ↦ ?_, fun X ↦ ?_⟩
  · have hblk : blockLift (Fin k) (tensorAppendEnv (N := N) ρE) M =
        (M ⊗ₖ ρE).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
      ext ⟨p, s₁, e₁⟩ ⟨q, s₂, e₂⟩; simp [blockLift_apply, tensorAppendEnv]
    rw [hblk]; exact (hM.kronecker hρE.posSemidef).submatrix _
  · dsimp [tensorAppendEnv]; rw [Matrix.trace_kronecker, hρE.trace, mul_one]

/-! ### 1. Joint-Space Conjugation, Partial Trace, Tensor Superoperators & Pauli Twirl -/

/-- System-unitary conjugation $M \mapsto (U \otimes I_E) M (U^\dagger \otimes I_E)$ on `JointMat`.
-/
noncomputable def krausConjJoint {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (U : QubitMat N) : JointMap N E := krausConjLinearMap (U ⊗ₖ (1 : Matrix E E ℂ))
@[grind =] theorem krausConjJoint_apply {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (U : QubitMat N) (M : JointMat N E) :
    krausConjJoint U M = (U ⊗ₖ (1 : Matrix E E ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix E E ℂ)) := by
  rw [krausConjJoint, krausConjLinearMap_apply, kronecker_one_conjTranspose]
theorem sysBlock_krausConjJoint {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (U : QubitMat N) (M : JointMat N E) (e₁ e₂ : E) :
    sysBlock (krausConjJoint U M) e₁ e₂ = U * sysBlock M e₁ e₂ * Uᴴ := by
  rw [krausConjJoint_apply]; ext s₁ s₂
  have hcol (x : Fin N → Fin 2) : (∑ x₁ : E, if x₁ = e₂ then
        ((U ⊗ₖ (1 : Matrix E E ℂ)) * M) (s₁, e₁) (x, x₁) * Uᴴ x s₂ else 0) =
      ((U ⊗ₖ (1 : Matrix E E ℂ)) * M) (s₁, e₁) (x, e₂) * Uᴴ x s₂ :=
    (sum_eq_single e₂ (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h').elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  have hrow (x : Fin N → Fin 2) : ((U ⊗ₖ (1 : Matrix E E ℂ)) * M) (s₁, e₁) (x, e₂) =
      ∑ y : Fin N → Fin 2, U s₁ y * M (y, e₁) (x, e₂) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    exact sum_congr rfl fun y _ ↦ (sum_eq_single e₁ (fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦
      (h h'.symm).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  change ((U ⊗ₖ (1 : Matrix E E ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix E E ℂ))) (s₁, e₁) (s₂, e₂) =
    (U * sysBlock M e₁ e₂ * Uᴴ) s₁ s₂
  conv_lhs =>
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    tactic => simp_rw [hcol, hrow]
  conv_rhs =>
    rw [Matrix.mul_apply]; arg 2; ext x; arg 1; rw [Matrix.mul_apply]; simp [sysBlock_apply]
@[simp] theorem krausConjJoint_kron {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (U X : QubitMat N) (σ : Matrix E E ℂ) :
    krausConjJoint U (X ⊗ₖ σ) = (U * X * Uᴴ) ⊗ₖ σ := by
  rw [krausConjJoint_apply, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
theorem krausConjJoint_comp {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] (U V : QubitMat N) :
    (krausConjJoint U).comp (krausConjJoint V : JointMap N E) = krausConjJoint (U * V) := by
  ext M p q; simp only [LinearMap.comp_apply, krausConjJoint_apply, Matrix.conjTranspose_mul]
  have h1 : (U ⊗ₖ (1 : Matrix E E ℂ)) * ((V ⊗ₖ (1 : Matrix E E ℂ)) * M *
      (Vᴴ ⊗ₖ (1 : Matrix E E ℂ))) * (Uᴴ ⊗ₖ (1 : Matrix E E ℂ)) =
      ((U * V) ⊗ₖ (1 : Matrix E E ℂ)) * M * ((Vᴴ * Uᴴ) ⊗ₖ (1 : Matrix E E ℂ)) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [h1]
@[simp] theorem krausConjJoint_one {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    krausConjJoint (1 : QubitMat N) = (LinearMap.id : JointMap N E) := by
  ext M p q; simp [krausConjJoint_apply]
theorem krausConjJoint_unitary_inv {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {U : QubitMat N} (hU : U ∈ QubitUnitary N) :
    (krausConjJoint U).comp (krausConjJoint Uᴴ : JointMap N E) = LinearMap.id ∧
    (krausConjJoint Uᴴ).comp (krausConjJoint U : JointMap N E) = LinearMap.id :=
  ⟨by rw [krausConjJoint_comp, unitary_mul_ct_nm hU, krausConjJoint_one],
   by rw [krausConjJoint_comp, unitary_ct_mul_nm hU, krausConjJoint_one]⟩
theorem isQuantumChannel_krausConjJoint {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {U : QubitMat N} (hU : U ∈ QubitUnitary N) :
    IsQuantumChannel (krausConjJoint U : JointMap N E) := by
  refine isQuantumChannel_iff.mpr ⟨isCPMap_conj _, fun M ↦ ?_⟩
  rw [krausConjJoint_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, unitary_ct_mul_nm hU, one_kronecker_one, Matrix.one_mul]

/-- Partial trace over the finite memory space `E`, mapping `JointMat N E →ₗ[ℂ] QubitMat N`. -/
def partialTraceEnv {N : ℕ} {E : Type*} [Fintype E] : JointMat N E →ₗ[ℂ] QubitMat N where
  toFun M := ∑ e : E, sysBlock M e e
  map_add' M₁ M₂ := by ext s₁ s₂; simp [sysBlock_apply, Finset.sum_add_distrib]
  map_smul' z M := by ext s₁ s₂; simp [sysBlock_apply, Finset.mul_sum]
@[grind =] theorem partialTraceEnv_apply {N : ℕ} {E : Type*} [Fintype E] (M : JointMat N E) :
    partialTraceEnv M = ∑ e : E, sysBlock M e e := by rfl
@[simp] theorem partialTraceEnv_kron {N : ℕ} {E : Type*} [Fintype E]
    (X : QubitMat N) (σ : Matrix E E ℂ) : partialTraceEnv (X ⊗ₖ σ) = σ.trace • X := by
  ext s₁ s₂
  simp only [partialTraceEnv_apply, Matrix.sum_apply, sysBlock_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
  rw [← Finset.mul_sum, mul_comm]
@[simp] theorem trace_partialTraceEnv {N : ℕ} {E : Type*} [Fintype E] (M : JointMat N E) :
    (partialTraceEnv M).trace = M.trace := by
  simp [partialTraceEnv_apply, Matrix.trace, sysBlock_apply, Fintype.sum_prod_type]
theorem partialTraceEnv_krausConjJoint {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (U : QubitMat N) (M : JointMat N E) :
    partialTraceEnv (krausConjJoint U M) = U * partialTraceEnv M * Uᴴ := by
  simp only [partialTraceEnv_apply, sysBlock_krausConjJoint, Matrix.mul_sum, Matrix.sum_mul]
/-- Partial trace over `E` is a genuine quantum channel (`IsQuantumChannel`). -/
theorem isQuantumChannel_partialTraceEnv {N : ℕ} {E : Type*} [Fintype E] :
    IsQuantumChannel (partialTraceEnv (N := N) (E := E)) := by
  classical
  let K : E → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ :=
    fun e s p ↦ if s = p.1 ∧ e = p.2 then 1 else 0
  have hK : (partialTraceEnv (N := N) (E := E)) = ∑ e : E, krausConjLinearMap (K e) := by
    ext M s₁ s₂
    simp only [partialTraceEnv_apply, Matrix.sum_apply, sysBlock_apply, LinearMap.sum_apply,
      krausConjLinearMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ ↦ ?_
    have hL : (∑ x : Fin N → Fin 2, ∑ y : E,
        (∑ a : Fin N → Fin 2, ∑ b : E, K e s₁ (a, b) * M (a, b) (x, y)) * star (K e s₂ (x, y))) =
        ∑ a : Fin N → Fin 2, ∑ b : E, K e s₁ (a, b) * M (a, b) (s₂, e) := by
      rw [sum_eq_single s₂ (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
        simp [K, hx.symm]) (by simp), sum_eq_single e (fun y _ hy ↦ by simp [K, hy.symm])
        (by simp)]; simp [K]
    rw [hL, sum_eq_single s₁ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [K, ha.symm]) (by simp), sum_eq_single e (fun b _ hb ↦ by simp [K, hb.symm]) (by simp)]
    simp [K]
  refine isQuantumChannel_iff.mpr ⟨?_, trace_partialTraceEnv⟩
  rw [hK]; exact isCPMap_sum Finset.univ _ fun e _ ↦ isCPMap_conj (K e)

/-- Tensor-product superoperator $F \otimes G$ on `JointMat N E`. -/
noncomputable def tensorSuper {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (F : QubitMap N) (G : EnvMap E) : JointMap N E where
  toFun M := ∑ e₁ : E, ∑ e₂ : E, F (sysBlock M e₁ e₂) ⊗ₖ G (Matrix.single e₁ e₂ 1)
  map_add' M₁ M₂ := by
    simp only [sysBlock_add, map_add, Matrix.add_kronecker, ← Finset.sum_add_distrib]
  map_smul' z M := by
    simp only [RingHom.id_apply, sysBlock_smul, map_smul, Matrix.smul_kronecker, smul_sum]
theorem tensorSuper_apply {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (F : QubitMap N) (G : EnvMap E) (M : JointMat N E) :
    tensorSuper F G M = ∑ e₁ : E, ∑ e₂ : E, F (sysBlock M e₁ e₂) ⊗ₖ G (Matrix.single e₁ e₂ 1) :=
  by rfl
@[simp] theorem tensorSuper_kron {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (F : QubitMap N) (G : EnvMap E) (X : QubitMat N) (σ : Matrix E E ℂ) :
    tensorSuper F G (X ⊗ₖ σ) = F X ⊗ₖ G σ := by
  rw [tensorSuper_apply]
  have hterm (e₁ e₂ : E) : F (sysBlock (X ⊗ₖ σ) e₁ e₂) ⊗ₖ G (Matrix.single e₁ e₂ 1) =
      F X ⊗ₖ G (σ e₁ e₂ • Matrix.single e₁ e₂ 1) := by
    rw [sysBlock_kron, map_smul, Matrix.smul_kronecker, ← Matrix.kronecker_smul, ← map_smul]
  simp_rw [hterm]
  have h1 (e₁ : E) : ∑ e₂ : E, F X ⊗ₖ G (σ e₁ e₂ • Matrix.single e₁ e₂ 1) =
      F X ⊗ₖ ∑ e₂ : E, G (σ e₁ e₂ • Matrix.single e₁ e₂ 1) := (kronecker_sum _ _ _).symm
  simp_rw [h1, ← kronecker_sum, ← map_sum]
  congr 2; ext f₁ f₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [sum_eq_single f₁ (fun e₁ _ h ↦ Finset.sum_eq_zero fun e₂ _ ↦ by simp [h]) (by simp),
    sum_eq_single f₂ (fun e₂ _ h ↦ by simp [h]) (by simp)]; simp
theorem tensorSuper_comp {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (F₁ F₂ : QubitMap N) (G₁ G₂ : EnvMap E) :
    (tensorSuper F₁ G₁).comp (tensorSuper F₂ G₂) = tensorSuper (F₁.comp F₂) (G₁.comp G₂) := by
  ext M p q; conv_lhs => rw [jointMat_eq_sum_sysBlock_kron M]
  conv_rhs => rw [jointMat_eq_sum_sysBlock_kron M]
  simp only [LinearMap.comp_apply, map_sum, tensorSuper_kron]
theorem tensorSuper_krausConj_id {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] (U : QubitMat N) :
    tensorSuper (krausConjLinearMap U) (LinearMap.id : EnvMap E) = krausConjJoint U := by
  ext M p q; conv_lhs => rw [jointMat_eq_sum_sysBlock_kron M]
  conv_rhs => rw [jointMat_eq_sum_sysBlock_kron M]
  simp only [map_sum, tensorSuper_kron, krausConjLinearMap_apply, LinearMap.id_apply,
    krausConjJoint_kron]

/-- Joint system-only Pauli twirl $\mathcal{T}_S(\Phi)$ on `JointMap N E`. -/
noncomputable def jointPauliTwirl {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : JointMap N E) : JointMap N E :=
  ((4 : ℂ) ^ N)⁻¹ • ∑ R : PauliString N,
    (krausConjJoint (pauliStringOp R)).comp (Φ.comp (krausConjJoint (pauliStringOp R)))
@[simp] theorem jointPauliTwirl_apply {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : JointMap N E) (M : JointMat N E) :
    jointPauliTwirl Φ M = ((4 : ℂ) ^ N)⁻¹ • ∑ R : PauliString N,
      krausConjJoint (pauliStringOp R) (Φ (krausConjJoint (pauliStringOp R) M)) := by
  simp [jointPauliTwirl]

/-- Environment quantum instrument $\mathcal{E}_A : \mathrm{Mat}_E \to \mathrm{Mat}_E$ induced by
joint channel $\Phi$ at Pauli error label $A \in \mathbb{P}_N$. -/
noncomputable def jointPauliInstrument {N : ℕ} {E : Type*}
    (Φ : JointMap N E) (A : PauliString N) : EnvMap E where
  toFun σ := ((4 : ℂ) ^ N)⁻¹ • ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) •
    ((2 : ℂ) ^ N)⁻¹ • Matrix.of fun e₁ e₂ ↦
      (pauliStringOp Q * sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace
  map_add' σ₁ σ₂ := by
    rw [← smul_add, ← Finset.sum_add_distrib]; congr 1; refine sum_congr rfl fun Q _ ↦ ?_
    rw [← smul_add, ← smul_add]; congr 2; ext e₁ e₂
    simp [Matrix.kronecker_add, sysBlock_add, Matrix.mul_add]
  map_smul' z σ := by
    ext e₁ e₂; simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.of_apply, Matrix.kronecker_smul, map_smul, sysBlock_smul, Matrix.mul_smul,
      Matrix.trace_smul, Finset.mul_sum]; exact sum_congr rfl fun Q _ ↦ by ring
theorem jointPauliInstrument_apply {N : ℕ} {E : Type*}
    (Φ : JointMap N E) (A : PauliString N) (σ : Matrix E E ℂ) :
    jointPauliInstrument Φ A σ = ((4 : ℂ) ^ N)⁻¹ • ∑ Q : PauliString N,
      (pauliCommSign A Q : ℂ) • ((2 : ℂ) ^ N)⁻¹ • Matrix.of fun e₁ e₂ ↦
        (pauliStringOp Q * sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace := by rfl

private lemma jointPauliTwirl_kron_pauli {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : JointMap N E) (P : PauliString N) (σ : Matrix E E ℂ) :
    jointPauliTwirl Φ (pauliStringOp P ⊗ₖ σ) =
      pauliStringOp P ⊗ₖ Matrix.of fun e₁ e₂ ↦
        ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp P * sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂).trace := by
  have hR (R : PauliString N) : krausConjJoint (pauliStringOp R)
        (Φ (krausConjJoint (pauliStringOp R) (pauliStringOp P ⊗ₖ σ))) =
      ∑ e₁ : E, ∑ e₂ : E, ∑ Q : PauliString N, ((pauliCommSign R P : ℂ) *
        (pauliCommSign R Q : ℂ) * pauliCoeff (sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂) Q) •
        (pauliStringOp Q ⊗ₖ Matrix.single e₁ e₂ 1) := by
    rw [krausConjJoint_kron, pauliStringOp_conjTranspose, pauliStringOp_conj_pauliStringOp,
      Matrix.smul_kronecker, map_smul]
    conv_lhs => arg 2; arg 2; rw [jointMat_eq_sum_pauliCoeff (Φ (pauliStringOp P ⊗ₖ σ))]
    simp only [map_sum, map_smul, smul_sum, krausConjJoint_kron, pauliStringOp_conjTranspose,
      pauliStringOp_conj_pauliStringOp, Matrix.smul_kronecker, smul_smul]
    exact sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ sum_congr rfl fun Q _ ↦
      congrArg (· • _) (by ring)
  rw [jointPauliTwirl_apply]; simp_rw [hR]; rw [sum_comm]
  conv_lhs => arg 2; arg 2; ext e₁; rw [sum_comm]
  have hcol (e₁ : E) : (∑ e₂ : E, ∑ R : PauliString N, ∑ Q : PauliString N,
        ((pauliCommSign R P : ℂ) * (pauliCommSign R Q : ℂ) *
          pauliCoeff (sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂) Q) •
          (pauliStringOp Q ⊗ₖ Matrix.single e₁ e₂ 1)) =
      ∑ e₂ : E, ((4 : ℂ) ^ N * pauliCoeff (sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂) P) •
        (pauliStringOp P ⊗ₖ Matrix.single e₁ e₂ 1) := by
    refine sum_congr rfl fun e₂ _ ↦ ?_; rw [sum_comm, sum_eq_single P]
    · simp_rw [← sum_smul, ← Finset.sum_mul, sum_pauliCommSign_mul]; simp
    · intro Q _ hQP; simp_rw [← sum_smul, ← Finset.sum_mul, sum_pauliCommSign_mul]; simp [hQP.symm]
    · intro h; exact (h (Finset.mem_univ P)).elim
  simp_rw [hcol, smul_sum, smul_smul]
  have h4 : ((4 : ℂ) ^ N)⁻¹ * (4 : ℂ) ^ N = 1 := inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
  have hterm (e₁ e₂ : E) : (((4 : ℂ) ^ N)⁻¹ * ((4 : ℂ) ^ N *
        pauliCoeff (sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂) P)) •
        (pauliStringOp P ⊗ₖ Matrix.single e₁ e₂ 1) = pauliStringOp P ⊗ₖ ((((2 : ℂ) ^ N)⁻¹ *
          (pauliStringOp P * sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂).trace) •
          Matrix.single e₁ e₂ 1) := by
    rw [← mul_assoc, h4, one_mul, pauliCoeff_def, Matrix.trace_mul_comm, ← Matrix.kronecker_smul]
  simp_rw [hterm, ← kronecker_sum]; congr 1; ext f₁ f₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.of_apply]
  rw [sum_eq_single f₁ (fun e₁ _ h ↦ Finset.sum_eq_zero fun e₂ _ ↦ by simp [h]) (by simp),
    sum_eq_single f₂ (fun e₂ _ h ↦ by simp [h]) (by simp)]; simp

/-- Exact decomposition of `jointPauliTwirl Φ` as $\sum_A \mathrm{Ad}_{P_A} \otimes
\mathcal{E}_A$. -/
theorem jointPauliTwirl_eq_sum_tensorSuper {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (Φ : JointMap N E) : jointPauliTwirl Φ =
      ∑ A : PauliString N, tensorSuper (krausConjLinearMap (pauliStringOp A))
        (jointPauliInstrument Φ A) := by
  have hkron (P : PauliString N) (σ : Matrix E E ℂ) : (∑ A : PauliString N,
        tensorSuper (krausConjLinearMap (pauliStringOp A)) (jointPauliInstrument Φ A))
        (pauliStringOp P ⊗ₖ σ) = jointPauliTwirl Φ (pauliStringOp P ⊗ₖ σ) := by
    rw [jointPauliTwirl_kron_pauli]
    simp only [LinearMap.sum_apply, tensorSuper_kron, krausConjLinearMap_apply,
      pauliStringOp_conjTranspose, pauliStringOp_conj_pauliStringOp, Matrix.smul_kronecker,
      ← Matrix.kronecker_smul, ← kronecker_sum]
    congr 1; simp only [jointPauliInstrument_apply, smul_sum, smul_smul]
    rw [sum_comm, sum_eq_single P]
    · ext e₁ e₂; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have hfac (A : PauliString N) : (pauliCommSign A P : ℂ) * (((4 : ℂ) ^ N)⁻¹ *
          ((pauliCommSign A P : ℂ) * ((2 : ℂ) ^ N)⁻¹)) * (pauliStringOp P *
            sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂).trace = ((4 : ℂ) ^ N)⁻¹ *
          ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp P * sysBlock (Φ (pauliStringOp P ⊗ₖ σ)) e₁ e₂).trace *
          ((pauliCommSign A P : ℂ) * (pauliCommSign A P : ℂ)) := by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_pauliCommSign_mul]
      have h4 : (4 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      simp only [↓reduceIte]; field_simp [h4]
    · intro Q _ hQP; ext e₁ e₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.zero_apply]
      have hfac (A : PauliString N) : (pauliCommSign A P : ℂ) * (((4 : ℂ) ^ N)⁻¹ *
          ((pauliCommSign A Q : ℂ) * ((2 : ℂ) ^ N)⁻¹)) * (pauliStringOp Q *
            sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace = ((4 : ℂ) ^ N)⁻¹ *
          ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp Q * sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace *
          ((pauliCommSign A P : ℂ) * (pauliCommSign A Q : ℂ)) := by ring
      simp_rw [hfac, ← Finset.mul_sum, sum_pauliCommSign_mul]; simp [Ne.symm hQP]
    · intro h; exact (h (Finset.mem_univ P)).elim
  ext M p q
  conv_lhs => rw [jointMat_eq_sum_pauliCoeff M]
  conv_rhs => rw [jointMat_eq_sum_pauliCoeff M]
  simp only [map_sum, map_smul, hkron]

private lemma pauliTwirl_coeff_conj {N : ℕ} (X Y : QubitMat N) (A : PauliString N) :
    ((4 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
        (((2 : ℂ) ^ N)⁻¹ * (pauliStringOp Q * (X * pauliStringOp Q * Yᴴ)).trace) =
      pauliCoeff X A * star (pauliCoeff Y A) := by
  have hsum_op : ∑ Q : PauliString N,
      (pauliCommSign A Q : ℂ) • (pauliStringOp Q * X * pauliStringOp Q) =
      ((4 : ℂ) ^ N * pauliCoeff X A) • pauliStringOp A := by
    have hQ (Q : PauliString N) :
        (pauliCommSign A Q : ℂ) • (pauliStringOp Q * X * pauliStringOp Q) =
          ∑ P : PauliString N, ((pauliCommSign Q A : ℂ) * (pauliCommSign Q P : ℂ) *
            pauliCoeff X P) • pauliStringOp P := by
      conv_lhs => arg 2; arg 1; arg 2; rw [matrix_eq_sum_pauliCoeff X]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum,
        pauliStringOp_conj_pauliStringOp, smul_smul]
      exact sum_congr rfl fun P _ ↦ congrArg (· • _) (by rw [pauliCommSign_comm A Q]; ring)
    simp_rw [hQ]; rw [sum_comm, sum_eq_single A]
    · simp_rw [← sum_smul, ← Finset.sum_mul, sum_pauliCommSign_mul]; simp
    · intro P _ hPA; simp_rw [← sum_smul, ← Finset.sum_mul, sum_pauliCommSign_mul]
      simp [Ne.symm hPA]
    · intro h; exact (h (Finset.mem_univ A)).elim
  have htr : ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
      (pauliStringOp Q * (X * pauliStringOp Q * Yᴴ)).trace =
      ((4 : ℂ) ^ N * pauliCoeff X A) * (pauliStringOp A * Yᴴ).trace := by
    have hrw (Q : PauliString N) : (pauliCommSign A Q : ℂ) *
        (pauliStringOp Q * (X * pauliStringOp Q * Yᴴ)).trace =
        (((pauliCommSign A Q : ℂ) • (pauliStringOp Q * X * pauliStringOp Q)) * Yᴴ).trace := by
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [hrw, ← Matrix.trace_sum, ← Matrix.sum_mul, hsum_op, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
  have hfac : ((4 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
      (((2 : ℂ) ^ N)⁻¹ * (pauliStringOp Q * (X * pauliStringOp Q * Yᴴ)).trace) =
      ((4 : ℂ) ^ N)⁻¹ * ((2 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) *
        (pauliStringOp Q * (X * pauliStringOp Q * Yᴴ)).trace := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact sum_congr rfl fun Q _ ↦ by ring
  have hstar : star (pauliCoeff Y A) = ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp A * Yᴴ).trace := by
    rw [pauliCoeff_def, star_mul']
    have h2 : star (((2 : ℂ) ^ N)⁻¹) = ((2 : ℂ) ^ N)⁻¹ := by
      rw [show ((2 : ℂ) ^ N)⁻¹ = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) by push_cast; rfl, RCLike.star_def,
        Complex.conj_ofReal]
    rw [h2, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliStringOp_conjTranspose]
  rw [hfac, htr, hstar]
  have h4 : ((4 : ℂ) ^ N)⁻¹ * (4 : ℂ) ^ N = 1 := inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
  calc (((4 : ℂ) ^ N)⁻¹ * ((2 : ℂ) ^ N)⁻¹) *
        (((4 : ℂ) ^ N * pauliCoeff X A) * (pauliStringOp A * Yᴴ).trace)
      = (((4 : ℂ) ^ N)⁻¹ * (4 : ℂ) ^ N) *
          (pauliCoeff X A * (((2 : ℂ) ^ N)⁻¹ * (pauliStringOp A * Yᴴ).trace)) := by ring
    _ = _ := by rw [h4, one_mul]
private lemma sysBlock_kraus_conj {N : ℕ} {E : Type*} [Fintype E]
    (K : JointMat N E) (Q : QubitMat N) (σ : Matrix E E ℂ) (e₁ e₂ : E) :
    sysBlock (K * (Q ⊗ₖ σ) * Kᴴ) e₁ e₂ =
      ∑ f₁ : E, ∑ f₂ : E, σ f₁ f₂ • (sysBlock K e₁ f₁ * Q * (sysBlock K e₂ f₂)ᴴ) := by
  ext s₁ s₂; simp only [sysBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; conv_lhs => arg 2; ext t₂; arg 2; ext f₂; rw [sum_comm]
  conv_lhs => arg 2; ext t₂; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun f₁ _ ↦ ?_; rw [sum_comm]
  exact sum_congr rfl fun f₂ _ ↦ sum_congr rfl fun t₂ _ ↦ sum_congr rfl fun t₁ _ ↦ by ring
/-- Kraus-operator decomposition of the induced environment instrument `jointPauliInstrument`. -/
theorem jointPauliInstrument_of_kraus {N : ℕ} {E ι : Type*} [Fintype E]
    [Fintype ι] (Φ : JointMap N E) (K : ι → JointMat N E)
    (hK : ∀ M, Φ M = ∑ α : ι, K α * M * (K α)ᴴ) (A : PauliString N) (σ : Matrix E E ℂ) :
    jointPauliInstrument Φ A σ = ∑ α : ι,
      (Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock (K α) e₁ e₂) A) * σ *
        (Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock (K α) e₁ e₂) A)ᴴ := by
  ext e₁ e₂; rw [jointPauliInstrument_apply]
  have htr (Q : PauliString N) :
      (pauliStringOp Q * sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace =
      ∑ α : ι, ∑ f₁ : E, ∑ f₂ : E, σ f₁ f₂ * (pauliStringOp Q *
        (sysBlock (K α) e₁ f₁ * pauliStringOp Q * (sysBlock (K α) e₂ f₂)ᴴ)).trace := by
    rw [hK, sysBlock_sum]; simp_rw [sysBlock_kraus_conj, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply]; simp_rw [htr]
  have hrw : ((4 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N, (pauliCommSign A Q : ℂ) * (((2 : ℂ) ^ N)⁻¹ *
      ∑ α : ι, ∑ f₁ : E, ∑ f₂ : E, σ f₁ f₂ * (pauliStringOp Q *
        (sysBlock (K α) e₁ f₁ * pauliStringOp Q * (sysBlock (K α) e₂ f₂)ᴴ)).trace) =
      ∑ α : ι, ∑ f₁ : E, ∑ f₂ : E, σ f₁ f₂ * (((4 : ℂ) ^ N)⁻¹ * ∑ Q : PauliString N,
        (pauliCommSign A Q : ℂ) * (((2 : ℂ) ^ N)⁻¹ * (pauliStringOp Q *
          (sysBlock (K α) e₁ f₁ * pauliStringOp Q * (sysBlock (K α) e₂ f₂)ᴴ)).trace)) := by
    simp_rw [Finset.mul_sum]; rw [sum_comm]; refine sum_congr rfl fun α _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun f₁ _ ↦ ?_; rw [sum_comm]
    exact sum_congr rfl fun f₂ _ ↦ sum_congr rfl fun Q _ ↦ by ring
  rw [hrw]; simp_rw [pauliTwirl_coeff_conj]; refine sum_congr rfl fun α _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun f₁ _ ↦ sum_congr rfl fun f₂ _ ↦ by ring

/-- Every completely positive joint map `Φ` induces completely positive instruments
`jointPauliInstrument Φ A`. -/
theorem isCPMap_jointPauliInstrument {N : ℕ} {E : Type*} [Finite E]
    {Φ : JointMap N E} (hΦ : IsCPMap Φ) (A : PauliString N) :
    IsCPMap (jointPauliInstrument Φ A) := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨K, hK⟩ := isCPMap_iff_exists_kraus.mp hΦ
  let E_op : ((Fin N → Fin 2) × E) × ((Fin N → Fin 2) × E) → Matrix E E ℂ :=
    fun α ↦ Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock (K α) e₁ e₂) A
  have hEq : jointPauliInstrument Φ A = ∑ α, krausConjLinearMap (E_op α) := by
    ext σ e₁ e₂; rw [jointPauliInstrument_of_kraus Φ K hK A σ]
    simp [E_op, LinearMap.sum_apply, krausConjLinearMap_apply]
  rw [hEq]; exact isCPMap_sum Finset.univ _ fun α _ ↦ isCPMap_conj (E_op α)

/-- Trace preservation of `{jointPauliInstrument Φ A}` whenever `Φ` is trace-preserving. -/
theorem sum_trace_jointPauliInstrument {N : ℕ} {E : Type*} [Fintype E]
    {Φ : JointMap N E} (htr : ∀ M, (Φ M).trace = M.trace) (σ : Matrix E E ℂ) :
    ∑ A : PauliString N, (jointPauliInstrument Φ A σ).trace = σ.trace := by
  simp only [jointPauliInstrument_apply, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    Finset.mul_sum]; rw [sum_comm]
  have hQ (Q : PauliString N) : (∑ A : PauliString N, ((4 : ℂ) ^ N)⁻¹ * ((pauliCommSign A Q : ℂ) *
        (((2 : ℂ) ^ N)⁻¹ * (Matrix.of fun e₁ e₂ ↦ (pauliStringOp Q *
          sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace).trace))) =
      (((4 : ℂ) ^ N)⁻¹ * ∑ A : PauliString N, (pauliCommSign A (fun _ ↦ .I) : ℂ) *
        (pauliCommSign A Q : ℂ)) * (((2 : ℂ) ^ N)⁻¹ * (Matrix.of fun e₁ e₂ ↦ (pauliStringOp Q *
          sysBlock (Φ (pauliStringOp Q ⊗ₖ σ)) e₁ e₂).trace).trace) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact sum_congr rfl fun A _ ↦ by rw [pauliCommSign_id_right, Int.cast_one, one_mul]; ring
  simp_rw [hQ, sum_pauliCommSign_mul]; rw [sum_eq_single (fun _ : Fin N ↦ PauliOp.I)]
  · have h4 : ((4 : ℂ) ^ N)⁻¹ * (4 : ℂ) ^ N = 1 := inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
    have htr2 : (Matrix.of fun e₁ e₂ : E ↦ (pauliStringOp (fun _ ↦ .I) *
        sysBlock (Φ (pauliStringOp (fun _ ↦ .I) ⊗ₖ σ)) e₁ e₂).trace).trace =
        (Φ (1 ⊗ₖ σ)).trace := by
      simp only [pauliStringOp_id, Matrix.one_mul, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      exact sum_comm.trans (by
        simpa [partialTraceEnv_apply, Matrix.trace] using trace_partialTraceEnv (Φ (1 ⊗ₖ σ)))
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), h4, one_mul, htr2, htr, Matrix.trace_kronecker,
      trace_one_qubit, inv_mul_cancel_left₀ (pow_ne_zero N (by norm_num))]
  · intro Q _ hQ0; simp [hQ0.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### 2. Multi-Layer Non-Markovian Circuits, Correlated Trajectories & Theorem 10 -/

/-- General depth-$L$ non-Markovian joint physical channel acting on `JointMat N E`. -/
noncomputable def twirledJointPhysMap {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ {L : ℕ}, (Fin L → QubitUnitary N) → (Fin (L + 1) → Fin N → Clifford1) →
      (Fin L → JointMap N E) → (Fin (L + 1) → JointMap N E) → JointMap N E
  | 0, _, c, _, easyJoint => (easyJoint 0).comp (krausConjJoint (cliffordStringOp (c 0)))
  | _ + 1, gate, c, hardJoint, easyJoint =>
      (twirledJointPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ)
        (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ)).comp
        ((hardJoint 0).comp ((krausConjJoint (gate 0 : QubitMat N)).comp
          ((easyJoint 0).comp (krausConjJoint (cliffordStringOp (c 0))))))
@[simp] theorem twirledJointPhysMap_zero {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin 0 → QubitUnitary N) (c : Fin 1 → Fin N → Clifford1)
    (hardJoint : Fin 0 → JointMap N E) (easyJoint : Fin 1 → JointMap N E) (M : JointMat N E) :
    twirledJointPhysMap gate c hardJoint easyJoint M =
      easyJoint 0 (krausConjJoint (cliffordStringOp (c 0)) M) := by rfl
@[simp] theorem twirledJointPhysMap_succ {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin (L + 1) → QubitUnitary N) (c : Fin (L + 2) → Fin N → Clifford1)
    (hardJoint : Fin (L + 1) → JointMap N E) (easyJoint : Fin (L + 2) → JointMap N E)
    (M : JointMat N E) :
    twirledJointPhysMap gate c hardJoint easyJoint M =
      twirledJointPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (fun l ↦ hardJoint l.succ)
        (fun l ↦ easyJoint l.succ) (hardJoint 0 (krausConjJoint (gate 0 : QubitMat N)
          (easyJoint 0 (krausConjJoint (cliffordStringOp (c 0)) M)))) := by rfl
theorem isQuantumChannel_twirledJointPhysMap {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardJoint l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyJoint l)) :
    IsQuantumChannel (twirledJointPhysMap gate c hardJoint easyJoint) := by
  induction L with
  | zero =>
    exact (heasy 0).comp (isQuantumChannel_krausConjJoint (cliffordStringOp_mem_unitaryGroup _))
  | succ L ih =>
    exact (ih _ _ _ _ (fun l ↦ hhard l.succ) (fun l ↦ heasy l.succ)).comp
      ((hhard 0).comp ((isQuantumChannel_krausConjJoint (gate 0).2).comp
        ((heasy 0).comp (isQuantumChannel_krausConjJoint (cliffordStringOp_mem_unitaryGroup _)))))

/-- Reduced system physical channel obtained by initializing memory in `ρE`, evolving under
`twirledJointPhysMap`, and tracing out `E`. -/
noncomputable def nonMarkovianPhysMap {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E) : QubitMap N :=
  partialTraceEnv.comp ((twirledJointPhysMap gate c hardJoint easyJoint).comp (tensorAppendEnv ρE))
@[simp, grind =] theorem nonMarkovianPhysMap_apply {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (ρ : QubitMat N) : nonMarkovianPhysMap ρE gate c hardJoint easyJoint ρ =
      partialTraceEnv (twirledJointPhysMap gate c hardJoint easyJoint (ρ ⊗ₖ ρE)) := by rfl
theorem isQuantumChannel_nonMarkovianPhysMap {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {ρE : Matrix E E ℂ} (hρE : Matrix.IsDensityMatrix ρE) (gate : Fin L → QubitUnitary N)
    (c : Fin (L + 1) → Fin N → Clifford1) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardJoint l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyJoint l)) :
    IsQuantumChannel (nonMarkovianPhysMap ρE gate c hardJoint easyJoint) :=
  isQuantumChannel_partialTraceEnv.comp
    ((isQuantumChannel_twirledJointPhysMap gate c hardJoint easyJoint hhard heasy).comp
      (isQuantumChannel_tensorAppendEnv hρE))

/-- Depth-$L$ non-Markovian noisy shallow twirled `ClassicalShadowEnsemble` on $N$ qubits. -/
noncomputable def nonMarkovianNoisyEnsemble (N L : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E) :
    ClassicalShadowEnsemble N (Fin (L + 1) → Fin N → Clifford1) :=
  mkShallowEnsemble N L gate fun c ↦ nonMarkovianPhysMap ρE gate c hardJoint easyJoint
theorem nonMarkovianNoisyEnsemble_def (N L : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E) :
    nonMarkovianNoisyEnsemble N L ρE gate hardJoint easyJoint =
      mkShallowEnsemble N L gate fun c ↦ nonMarkovianPhysMap ρE gate c hardJoint easyJoint := by
  rfl
private lemma krausConjJoint_eq_of_conj {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {U₁ U₂ U₀ : QubitMat N} (h : ∀ X, U₁ * X * U₁ᴴ = U₂ * (U₀ * X * U₀ᴴ) * U₂ᴴ)
    (M : JointMat N E) : krausConjJoint U₁ M = krausConjJoint U₂ (krausConjJoint U₀ M) :=
  jointMat_ext_sysBlock fun e₁ e₂ ↦ by simp only [sysBlock_krausConjJoint]; exact h _
private lemma twirledJointPhysMap_perm_zero {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E) {ep₀ : Equiv.Perm (Fin N → Clifford1)}
    {U₀ : QubitMat N}
    (hep₀ : ∀ d X, cliffordStringOp (ep₀ d) * X * (cliffordStringOp (ep₀ d))ᴴ =
      cliffordStringOp d * (U₀ * X * U₀ᴴ) * (cliffordStringOp d)ᴴ)
    (c : Fin (L + 1) → Fin N → Clifford1) (M : JointMat N E) :
    twirledJointPhysMap gate (permAtCoordNM 0 ep₀ c) hardJoint easyJoint M =
      twirledJointPhysMap gate c hardJoint easyJoint (krausConjJoint U₀ M) := by
  cases L with
  | zero =>
    simp only [twirledJointPhysMap_zero, permAtCoordNM_zero]
    rw [krausConjJoint_eq_of_conj (hep₀ (c 0)) M]
  | succ L =>
    simp only [twirledJointPhysMap_succ, permAtCoordNM_zero, permAtCoordNM_zero_tail]
    rw [krausConjJoint_eq_of_conj (hep₀ (c 0)) M]
private lemma postUnitary_perm_zero_nm {N L : ℕ} (gate : Fin L → QubitUnitary N)
    {ep₀ : Equiv.Perm (Fin N → Clifford1)} {U₀ : QubitMat N}
    (hep₀ : ∀ d X, cliffordStringOp (ep₀ d) * X * (cliffordStringOp (ep₀ d))ᴴ =
      cliffordStringOp d * (U₀ * X * U₀ᴴ) * (cliffordStringOp d)ᴴ)
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    shallowTwirledPostUnitary gate (permAtCoordNM 0 ep₀ c) * X *
        (shallowTwirledPostUnitary gate (permAtCoordNM 0 ep₀ c))ᴴ =
      shallowTwirledPostUnitary gate c * (U₀ * X * U₀ᴴ) * (shallowTwirledPostUnitary gate c)ᴴ := by
  cases L with
  | zero => simpa [permAtCoordNM_zero] using hep₀ (c 0) X
  | succ L =>
    simp only [shallowTwirledPostUnitary_succ, permAtCoordNM_zero, permAtCoordNM_zero_tail,
      Matrix.conjTranspose_mul]
    have hs (U G C M : QubitMat N) : (U * G * C) * M * (Cᴴ * (Gᴴ * Uᴴ)) =
        (U * G) * (C * M * Cᴴ) * (Gᴴ * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [hs, hep₀, ← hs]
theorem isPauliScrambled_nonMarkovianNoisyEnsemble (N L : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E) :
    (nonMarkovianNoisyEnsemble N L ρE gate hardJoint easyJoint).IsPauliScrambled := by
  let Enm := nonMarkovianNoisyEnsemble N L ρE gate hardJoint easyJoint
  refine (isPauliScrambled_iff _).mpr fun b R P Q ↦ ?_
  obtain ⟨ep₀, hep₀⟩ := exists_cliffordStringOp_pauli_right_nm R
  let ep := permAtCoordNM (n := L + 1) 0 ep₀
  have hep' (d X) : cliffordStringOp (ep₀ d) * X * (cliffordStringOp (ep₀ d))ᴴ =
      cliffordStringOp d * (pauliStringOp R * X * (pauliStringOp R)ᴴ) * (cliffordStringOp d)ᴴ := by
    simpa [pauliStringOp_conjTranspose] using hep₀ d X
  have hcir : Enm.circuits = Finset.univ := by
    simp only [Enm, nonMarkovianNoisyEnsemble_def, mkShallowEnsemble_circuits]
  have hmem (x) : x ∈ Enm.circuits := hcir ▸ Finset.mem_univ x
  change ∑ c ∈ Enm.circuits, _ = ∑ c ∈ Enm.circuits, _
  rw [hcir]; conv_rhs => rw [← Equiv.sum_comp ep]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← Enm.post_adj_spec c (hmem _), ← Enm.post_adj_spec (ep c) (hmem _),
    ← Enm.phys_adj_spec c (hmem _), ← Enm.phys_adj_spec (ep c) (hmem _)]
  simp only [Enm, nonMarkovianNoisyEnsemble_def, mkShallowEnsemble_weight,
    mkShallowEnsemble_postChannel, mkShallowEnsemble_physChannel, nonMarkovianPhysMap_apply]
  rw [postUnitary_perm_zero_nm gate hep' c, twirledJointPhysMap_perm_zero gate hardJoint easyJoint
    hep' c, krausConjJoint_kron, pauliStringOp_conjTranspose]

/-- Effective combined joint noise channel of cycle $l < L$. -/
noncomputable def effJointRoundNoise {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E) (l : Fin L) : JointMap N E :=
  (hardJoint l).comp ((krausConjJoint (gate l : QubitMat N)).comp
    ((easyJoint l.castSucc).comp (krausConjJoint (gate l : QubitMat N)ᴴ)))
theorem effJointRoundNoise_apply {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E) (l : Fin L) (M : JointMat N E) :
    effJointRoundNoise gate hardJoint easyJoint l M = hardJoint l (krausConjJoint
      (gate l : QubitMat N) (easyJoint l.castSucc (krausConjJoint (gate l : QubitMat N)ᴴ M))) :=
  by rfl
private lemma isCPMap_effJointRoundNoise {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E) (l : Fin L)
    (hh : IsCPMap (hardJoint l)) (he : IsCPMap (easyJoint l.castSucc)) :
    IsCPMap (effJointRoundNoise gate hardJoint easyJoint l) :=
  hh.comp ((isCPMap_conj _).comp (he.comp (isCPMap_conj _)))
theorem isQuantumChannel_effJointRoundNoise {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E) (l : Fin L)
    (hh : IsQuantumChannel (hardJoint l)) (he : IsQuantumChannel (easyJoint l.castSucc)) :
    IsQuantumChannel (effJointRoundNoise gate hardJoint easyJoint l) := by
  have hct : (gate l : QubitMat N)ᴴ ∈ QubitUnitary N := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]; exact unitary_ct_mul_nm (gate l).2
  exact hh.comp ((isQuantumChannel_krausConjJoint (gate l).2).comp
    (he.comp (isQuantumChannel_krausConjJoint hct)))
private lemma effJointRoundNoise_succ {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin (L + 1) → QubitUnitary N) (hardJoint : Fin (L + 1) → JointMap N E)
    (easyJoint : Fin (L + 2) → JointMap N E) (l : Fin L) :
    effJointRoundNoise gate hardJoint easyJoint l.succ =
      effJointRoundNoise (fun k ↦ gate k.succ) (fun k ↦ hardJoint k.succ)
        (fun k ↦ easyJoint k.succ) l := by ext M p q; rfl

/-- Joint easy-noise profile keeping only `lastNoise` at `Fin.last L` and `LinearMap.id` on
$l < L$. -/
def lastOnlyEasyJoint {N : ℕ} {E : Type*} (L : ℕ) (lastNoise : JointMap N E) :
    Fin (L + 1) → JointMap N E := fun l ↦ if (l : ℕ) < L then LinearMap.id else lastNoise
theorem lastOnlyEasyJoint_apply {N : ℕ} {E : Type*} (L : ℕ) (lastNoise : JointMap N E)
    (l : Fin (L + 1)) :
    lastOnlyEasyJoint L lastNoise l = if (l : ℕ) < L then LinearMap.id else lastNoise := by rfl
@[simp] theorem lastOnlyEasyJoint_castSucc {N L : ℕ} {E : Type*} (lastNoise : JointMap N E)
    (l : Fin L) : lastOnlyEasyJoint L lastNoise l.castSucc = LinearMap.id := by
  simp [lastOnlyEasyJoint, l.isLt]
@[simp] theorem lastOnlyEasyJoint_last {N L : ℕ} {E : Type*} (lastNoise : JointMap N E) :
    lastOnlyEasyJoint L lastNoise (Fin.last L) = lastNoise := by simp [lastOnlyEasyJoint]
theorem lastOnlyEasyJoint_succ_tail {N L : ℕ} {E : Type*} (lastNoise : JointMap N E) :
    (fun l : Fin (L + 1) ↦ lastOnlyEasyJoint (L + 1) lastNoise l.succ) =
      lastOnlyEasyJoint L lastNoise := funext fun l ↦ by simp [lastOnlyEasyJoint, Fin.val_succ]

/-- Unnormalized conditional environment density matrix along Pauli error trajectory `(A, A_ro)`.
-/
noncomputable def envTrajState {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ {L : ℕ}, Matrix E E ℂ → (Fin L → QubitUnitary N) →
      (Fin L → JointMap N E) → (Fin (L + 1) → JointMap N E) →
      (Fin L → PauliString N) → PauliString N → Matrix E E ℂ
  | 0, ρE, _, _, easyJoint, _, A_ro => jointPauliInstrument (easyJoint 0) A_ro ρE
  | _ + 1, ρE, gate, hardJoint, easyJoint, A, A_ro =>
      let σ₁ := jointPauliInstrument (effJointRoundNoise gate hardJoint easyJoint 0) (A 0) ρE
      envTrajState σ₁ (fun l ↦ gate l.succ) (fun l ↦ hardJoint l.succ)
        (fun l ↦ easyJoint l.succ) (fun l ↦ A l.succ) A_ro
@[simp] theorem envTrajState_zero {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ)
    (gate : Fin 0 → QubitUnitary N) (hardJoint : Fin 0 → JointMap N E)
    (easyJoint : Fin 1 → JointMap N E) (A : Fin 0 → PauliString N) (A_ro : PauliString N) :
    envTrajState ρE gate hardJoint easyJoint A A_ro =
      jointPauliInstrument (easyJoint 0) A_ro ρE := by rfl
@[simp] theorem envTrajState_succ {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin (L + 1) → QubitUnitary N)
    (hardJoint : Fin (L + 1) → JointMap N E) (easyJoint : Fin (L + 2) → JointMap N E)
    (A : Fin (L + 1) → PauliString N) (A_ro : PauliString N) :
    envTrajState ρE gate hardJoint easyJoint A A_ro =
      envTrajState (jointPauliInstrument (effJointRoundNoise gate hardJoint easyJoint 0) (A 0) ρE)
        (fun l ↦ gate l.succ) (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ)
        (fun l ↦ A l.succ) A_ro := by rfl

/-- Joint probability of Pauli error trajectory `traj = (A, A_ro)` across all $L + 1$ layers. -/
noncomputable def nonMarkovianPauliTrajProb {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (traj : (Fin L → PauliString N) × PauliString N) : ℝ :=
  (envTrajState ρE gate hardJoint easyJoint traj.1 traj.2).trace.re
theorem nonMarkovianPauliTrajProb_def {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (traj : (Fin L → PauliString N) × PauliString N) :
    nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint traj =
      (envTrajState ρE gate hardJoint easyJoint traj.1 traj.2).trace.re := by rfl
private lemma posSemidef_envTrajState {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ {L : ℕ} {ρE : Matrix E E ℂ} (_ : ρE.PosSemidef) (gate : Fin L → QubitUnitary N)
      (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
      (_ : ∀ l : Fin L, IsCPMap (hardJoint l)) (_ : ∀ l : Fin (L + 1), IsCPMap (easyJoint l))
      (A : Fin L → PauliString N) (A_ro : PauliString N),
      (envTrajState ρE gate hardJoint easyJoint A A_ro).PosSemidef
  | 0, _, hρE, _, _, _, _, heasy, _, A_ro =>
      (isCPMap_jointPauliInstrument (heasy 0) A_ro).posSemidef hρE
  | _ + 1, _, hρE, gate, hardJoint, easyJoint, hhard, heasy, A, A_ro =>
      posSemidef_envTrajState
        ((isCPMap_jointPauliInstrument (isCPMap_effJointRoundNoise gate hardJoint easyJoint 0
          (hhard 0) (heasy 0)) (A 0)).posSemidef hρE)
        (fun l ↦ gate l.succ) (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ)
        (fun l ↦ hhard l.succ) (fun l ↦ heasy l.succ) (fun l ↦ A l.succ) A_ro
theorem nonMarkovianPauliTrajProb_nonneg {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {ρE : Matrix E E ℂ} (hρE : ρE.PosSemidef) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (hhard : ∀ l : Fin L, IsCPMap (hardJoint l)) (heasy : ∀ l : Fin (L + 1), IsCPMap (easyJoint l))
    (traj : (Fin L → PauliString N) × PauliString N) :
    0 ≤ nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint traj :=
  (posSemidef_re_im_trace (posSemidef_envTrajState hρE gate hardJoint easyJoint hhard heasy
    traj.1 traj.2)).1
private lemma sum_trace_envTrajState {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ {L : ℕ} (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
      (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
      (_ : ∀ l : Fin L, ∀ M, (hardJoint l M).trace = M.trace)
      (_ : ∀ l : Fin (L + 1), ∀ M, (easyJoint l M).trace = M.trace),
      ∑ traj : (Fin L → PauliString N) × PauliString N,
        (envTrajState ρE gate hardJoint easyJoint traj.1 traj.2).trace = ρE.trace
  | 0, ρE, _, _, easyJoint, _, heasy => by
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    exact sum_trace_jointPauliInstrument (heasy 0) ρE
  | L + 1, ρE, gate, hardJoint, easyJoint, hhard, heasy => by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (finConsEquiv L), Fintype.sum_prod_type]
    have hstep (A₀ : PauliString N) :
        ∑ A' : Fin L → PauliString N, ∑ A_ro : PauliString N,
          (envTrajState ρE gate hardJoint easyJoint (finConsEquiv L (A₀, A')) A_ro).trace =
        (jointPauliInstrument (effJointRoundNoise gate hardJoint easyJoint 0) A₀ ρE).trace := by
      have ih := sum_trace_envTrajState
        (jointPauliInstrument (effJointRoundNoise gate hardJoint easyJoint 0) A₀ ρE)
        (fun l ↦ gate l.succ) (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ)
        (fun l ↦ hhard l.succ) (fun l ↦ heasy l.succ)
      rw [Fintype.sum_prod_type] at ih; exact ih
    simp_rw [hstep]
    refine sum_trace_jointPauliInstrument (fun M ↦ ?_) ρE
    simp only [effJointRoundNoise_apply, hhard 0]
    have htrU (U : QubitMat N) (hU : U ∈ QubitUnitary N) (X : JointMat N E) :
        (krausConjJoint U X).trace = X.trace := (isQuantumChannel_krausConjJoint hU).trace_eq X
    have hct : (gate 0 : QubitMat N)ᴴ ∈ QubitUnitary N := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]; exact unitary_ct_mul_nm (gate 0).2
    rw [htrU _ (gate 0).2, heasy (Fin.castSucc 0), htrU _ hct]
theorem sum_nonMarkovianPauliTrajProb {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {ρE : Matrix E E ℂ} (hρE : Matrix.IsDensityMatrix ρE) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardJoint l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyJoint l)) :
    ∑ traj : (Fin L → PauliString N) × PauliString N,
      nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint traj = 1 := by
  have him (traj : (Fin L → PauliString N) × PauliString N) :
      ((nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint traj : ℝ) : ℂ) =
        (envTrajState ρE gate hardJoint easyJoint traj.1 traj.2).trace :=
    Complex.ext rfl (posSemidef_re_im_trace (posSemidef_envTrajState hρE.posSemidef gate hardJoint
      easyJoint (fun l ↦ (hhard l).isCPMap) (fun l ↦ (heasy l).isCPMap)
      traj.1 traj.2)).2.symm
  have hC : ((∑ traj, nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint traj : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; simp_rw [him]
    rw [sum_trace_envTrajState ρE gate hardJoint easyJoint (fun l ↦ (hhard l).trace_eq)
      (fun l ↦ (heasy l).trace_eq), hρE.trace]
  exact Complex.ofReal_injective (by simpa using hC)

private noncomputable def twirlCompilePermNM {N : ℕ} :
    ∀ {L : ℕ}, (Fin L → Equiv.Perm (PauliString N)) → (Fin L → PauliString N) →
      Equiv.Perm (Fin (L + 1) → Fin N → Clifford1)
  | 0, _, _ => Equiv.refl _
  | L + 1, gatePerm, R =>
      let epL0 := Classical.choose (exists_cliffordStringOp_pauli_left_nm (R 0))
      let epR1 := Classical.choose (exists_cliffordStringOp_pauli_right_nm (gatePerm 0 (R 0)))
      let epTail := twirlCompilePermNM (fun l ↦ gatePerm l.succ) (fun l ↦ R l.succ)
      let e := finConsEquiv (L + 1)
      (e.symm.trans (Equiv.prodCongr epL0 (epTail.trans (permAtCoordNM 0 epR1)))).trans e
private lemma twirlCompilePermNM_succ_eval {N L : ℕ}
    (gatePerm : Fin (L + 1) → Equiv.Perm (PauliString N)) (R : Fin (L + 1) → PauliString N)
    (c : Fin (L + 2) → Fin N → Clifford1) :
    twirlCompilePermNM gatePerm R c 0 =
      Classical.choose (exists_cliffordStringOp_pauli_left_nm (R 0)) (c 0) ∧
    (fun l : Fin (L + 1) ↦ twirlCompilePermNM gatePerm R c l.succ) = permAtCoordNM 0
      (Classical.choose (exists_cliffordStringOp_pauli_right_nm (gatePerm 0 (R 0))))
      (twirlCompilePermNM (fun l ↦ gatePerm l.succ) (fun l ↦ R l.succ) (fun l ↦ c l.succ)) :=
  ⟨rfl, funext fun _ ↦ rfl⟩
private lemma postUnitary_perm_last_nm {N L : ℕ} (gate : Fin L → QubitUnitary N)
    {epL : Equiv.Perm (Fin N → Clifford1)} {R : PauliString N}
    (hepL : ∀ d X, cliffordStringOp (epL d) * X * (cliffordStringOp (epL d))ᴴ =
      pauliStringOp R * (cliffordStringOp d * X * (cliffordStringOp d)ᴴ) * pauliStringOp R)
    (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    shallowTwirledPostUnitary gate (permAtCoordNM (Fin.last L) epL c) * X *
        (shallowTwirledPostUnitary gate (permAtCoordNM (Fin.last L) epL c))ᴴ =
      pauliStringOp R * (shallowTwirledPostUnitary gate c * X *
        (shallowTwirledPostUnitary gate c)ᴴ) * pauliStringOp R := by
  induction L generalizing X with
  | zero => simpa [permAtCoordNM, Fin.last_zero] using hepL (c 0) X
  | succ L ih =>
    obtain ⟨h0, ht⟩ := permAtCoordNM_last_ht epL c
    simp only [shallowTwirledPostUnitary_succ, h0, ht, Matrix.conjTranspose_mul]
    set U₀ := (gate 0 : QubitMat N) * cliffordStringOp (c 0)
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, U₀] using
      ih (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (U₀ * X * U₀ᴴ)
private lemma twirlCompilePermNM_postUnitary {N L : ℕ} (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (R : Fin L → PauliString N) (c : Fin (L + 1) → Fin N → Clifford1) (X : QubitMat N) :
    shallowTwirledPostUnitary gate (twirlCompilePermNM gatePerm R c) * X *
        (shallowTwirledPostUnitary gate (twirlCompilePermNM gatePerm R c))ᴴ =
      shallowTwirledPostUnitary gate c * X * (shallowTwirledPostUnitary gate c)ᴴ := by
  induction L generalizing X with
  | zero => rfl
  | succ L ih =>
    let Q₀ := gatePerm 0 (R 0)
    have ⟨h0, ht⟩ := twirlCompilePermNM_succ_eval gatePerm R c
    have hepL0 := Classical.choose_spec (exists_cliffordStringOp_pauli_left_nm (R 0))
    have hepR1 := Classical.choose_spec (exists_cliffordStringOp_pauli_right_nm Q₀)
    have hs (U G C M : QubitMat N) : (U * G * C) * M * (Cᴴ * (Gᴴ * Uᴴ)) =
        U * (G * (C * M * Cᴴ) * Gᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
    simp only [shallowTwirledPostUnitary_succ, h0, ht, Matrix.conjTranspose_mul]
    rw [hs, hepL0, postUnitary_perm_zero_nm (fun l ↦ gate l.succ) (U₀ := pauliStringOp Q₀)
      (fun d Y ↦ by simpa [pauliStringOp_conjTranspose] using hepR1 d Y),
      ih (fun l ↦ gate l.succ) (fun l ↦ gatePerm l.succ) (fun l ↦ hperm l.succ)
        (fun l ↦ R l.succ) (fun l ↦ c l.succ),
      isPauliPermGate_krausConj_comm_nm (gate 0).2 (hperm 0) (R 0), pauliStringOp_conjTranspose,
      show ∀ M : QubitMat N, pauliStringOp Q₀ * (pauliStringOp Q₀ * M * pauliStringOp Q₀) *
        pauliStringOp Q₀ = M from fun M ↦ by
          simp only [← Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.one_mul]
          rw [Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one], ← hs]
private lemma twirledJointPhysMap_pull_last {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (lastMap : JointMap N E) (M : JointMat N E) :
    lastMap (twirledJointPhysMap gate c hardJoint
        (fun l ↦ if (l : ℕ) < L then easyJoint l else LinearMap.id) M) =
      twirledJointPhysMap gate c hardJoint
        (fun l ↦ if (l : ℕ) < L then easyJoint l else lastMap) M := by
  induction L generalizing M with
  | zero => simp
  | succ L ih =>
    have ht (m : JointMap N E) : (fun l : Fin (L + 1) ↦
        if ((l.succ : Fin (L + 2)) : ℕ) < L + 1 then easyJoint l.succ else m) =
        (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then easyJoint l.succ else m) :=
      funext fun l ↦ by simp [Fin.val_succ]
    simp only [twirledJointPhysMap_succ, ht, show ((0 : Fin (L + 2)) : ℕ) < L + 1 by simp,
      ↓reduceIte]
    exact ih (fun l ↦ gate l.succ) (fun l ↦ c l.succ) (fun l ↦ hardJoint l.succ)
      (fun l ↦ easyJoint l.succ) _
private lemma twirledJointPhysMap_perm_last_pauli {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (hardJoint : Fin L → JointMap N E)
    (easyJoint : Fin (L + 1) → JointMap N E) {epL : Equiv.Perm (Fin N → Clifford1)}
    {R : PauliString N}
    (hepL : ∀ d X, cliffordStringOp (epL d) * X * (cliffordStringOp (epL d))ᴴ =
      pauliStringOp R * (cliffordStringOp d * X * (cliffordStringOp d)ᴴ) * pauliStringOp R)
    (c : Fin (L + 1) → Fin N → Clifford1) (M : JointMat N E) :
    twirledJointPhysMap gate (permAtCoordNM (Fin.last L) epL c) hardJoint easyJoint M =
      easyJoint (Fin.last L) (krausConjJoint (pauliStringOp R) (twirledJointPhysMap gate c
        hardJoint (fun l ↦ if (l : ℕ) < L then easyJoint l else LinearMap.id) M)) := by
  induction L generalizing M with
  | zero =>
    simp only [twirledJointPhysMap_zero, Fin.last_zero, Fin.val_zero, lt_self_iff_false,
      ↓reduceIte, LinearMap.id_apply]
    congr 1; exact jointMat_ext_sysBlock fun e₁ e₂ ↦ by
      simp only [sysBlock_krausConjJoint, pauliStringOp_conjTranspose]
      rw [show permAtCoordNM 0 epL c 0 = epL (c 0) from rfl]
      exact hepL (c 0) (sysBlock M e₁ e₂)
  | succ L ih =>
    obtain ⟨h0, ht⟩ := permAtCoordNM_last_ht epL c
    have he : (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then easyJoint l.succ else LinearMap.id) =
        (fun l : Fin (L + 1) ↦
          if ((l.succ : Fin (L + 2)) : ℕ) < L + 1 then easyJoint l.succ else LinearMap.id) :=
      funext fun l ↦ by simp [Fin.val_succ]
    simp only [twirledJointPhysMap_succ, h0, ht, show ((0 : Fin (L + 2)) : ℕ) < L + 1 by simp,
      ↓reduceIte]
    rw [ih (fun l ↦ gate l.succ) (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ)
      (fun l ↦ c l.succ), he]; rfl
private lemma rc1_nm_step {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin (L + 1) → QubitUnitary N) (gatePerm : Fin (L + 1) → Equiv.Perm (PauliString N))
    (hperm0 : IsPauliPermGate (gate 0 : QubitMat N) (gatePerm 0))
    (hardJoint : Fin (L + 1) → JointMap N E) (easyJoint : Fin (L + 2) → JointMap N E)
    (c : Fin (L + 2) → Fin N → Clifford1) (R₀ : PauliString N) (R' : Fin L → PauliString N)
    (M : JointMat N E) :
    twirledJointPhysMap gate (twirlCompilePermNM gatePerm (finConsEquiv L (R₀, R')) c)
        hardJoint easyJoint M =
      twirledJointPhysMap (fun l ↦ gate l.succ)
        (twirlCompilePermNM (fun l ↦ gatePerm l.succ) R' (fun l ↦ c l.succ))
        (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ)
        (krausConjJoint (pauliStringOp (gatePerm 0 R₀)) (effJointRoundNoise gate hardJoint
          easyJoint 0 (krausConjJoint (pauliStringOp (gatePerm 0 R₀))
            (krausConjJoint (gate 0 : QubitMat N)
              (krausConjJoint (cliffordStringOp (c 0)) M))))) := by
  have ⟨hc0, hct⟩ := twirlCompilePermNM_succ_eval gatePerm (finConsEquiv L (R₀, R')) c
  rw [show finConsEquiv L (R₀, R') 0 = R₀ from rfl] at hc0 hct
  rw [show (fun l : Fin L ↦ finConsEquiv L (R₀, R') l.succ) = R' from rfl] at hct
  have hepL0 := Classical.choose_spec (exists_cliffordStringOp_pauli_left_nm R₀)
  have hepR1 := Classical.choose_spec (exists_cliffordStringOp_pauli_right_nm (gatePerm 0 R₀))
  rw [twirledJointPhysMap_succ, hc0, hct,
    krausConjJoint_eq_of_conj (U₂ := pauliStringOp R₀) (U₀ := cliffordStringOp (c 0))
      (fun X ↦ by simpa [pauliStringOp_conjTranspose] using hepL0 (c 0) X) M,
    twirledJointPhysMap_perm_zero (fun l ↦ gate l.succ) (fun l ↦ hardJoint l.succ)
      (fun l ↦ easyJoint l.succ) (U₀ := pauliStringOp (gatePerm 0 R₀))
      (fun d Y ↦ by simpa [pauliStringOp_conjTranspose] using hepR1 d Y)]
  congr 2
  set X₀ := krausConjJoint (cliffordStringOp (c 0)) M
  have hpermJ : krausConjJoint (gate 0 : QubitMat N) (krausConjJoint (pauliStringOp R₀) X₀) =
      krausConjJoint (pauliStringOp (gatePerm 0 R₀)) (krausConjJoint (gate 0 : QubitMat N) X₀) :=
    jointMat_ext_sysBlock fun e₁ e₂ ↦ by
      simp only [sysBlock_krausConjJoint, pauliStringOp_conjTranspose]
      exact isPauliPermGate_krausConj_comm_nm (gate 0).2 hperm0 R₀ _
  have hinv := LinearMap.congr_fun (krausConjJoint_unitary_inv (E := E) (gate 0).2).2
    (krausConjJoint (pauliStringOp R₀) X₀)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hinv
  rw [← hinv, hpermJ]; rfl
private lemma rc1_nonMarkovian_twirl_average {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (gate : Fin L → QubitUnitary N) (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (c : Fin (L + 1) → Fin N → Clifford1) (M : JointMat N E) :
    (((4 : ℂ) ^ N)⁻¹ ^ L) • ∑ R : Fin L → PauliString N,
      twirledJointPhysMap gate (twirlCompilePermNM gatePerm R c) hardJoint easyJoint M =
    twirledJointPhysMap gate c
      (fun l ↦ jointPauliTwirl (effJointRoundNoise gate hardJoint easyJoint l))
      (lastOnlyEasyJoint L (easyJoint (Fin.last L))) M := by
  induction L generalizing M with
  | zero => simp [twirlCompilePermNM, Fin.last_zero, lastOnlyEasyJoint]
  | succ L ih =>
    rw [← Equiv.sum_comp (finConsEquiv L), Fintype.sum_prod_type, pow_succ', ← smul_smul, smul_sum]
    set M₀ := krausConjJoint (gate 0 : QubitMat N) (krausConjJoint (cliffordStringOp (c 0)) M)
    let E₀ := effJointRoundNoise gate hardJoint easyJoint 0
    have hinner (R₀ : PauliString N) : (((4 : ℂ) ^ N)⁻¹ ^ L) • ∑ R' : Fin L → PauliString N,
        twirledJointPhysMap gate (twirlCompilePermNM gatePerm (finConsEquiv L (R₀, R')) c)
          hardJoint easyJoint M =
        twirledJointPhysMap (fun l ↦ gate l.succ) (fun l ↦ c l.succ)
          (fun l ↦ jointPauliTwirl (effJointRoundNoise (fun l ↦ gate l.succ)
            (fun l ↦ hardJoint l.succ) (fun l ↦ easyJoint l.succ) l))
          (lastOnlyEasyJoint L (easyJoint (Fin.last (L + 1))))
          (krausConjJoint (pauliStringOp (gatePerm 0 R₀))
            (E₀ (krausConjJoint (pauliStringOp (gatePerm 0 R₀)) M₀))) := by
      simp_rw [rc1_nm_step gate gatePerm (hperm 0) hardJoint easyJoint c R₀]
      exact ih _ _ (fun l ↦ hperm l.succ) _ _ _ _
    simp_rw [hinner, ← map_sum, ← map_smul]
    rw [Equiv.sum_comp (gatePerm 0) (fun Q ↦
      krausConjJoint (pauliStringOp Q) (E₀ (krausConjJoint (pauliStringOp Q) M₀))),
      ← jointPauliTwirl_apply, ← lastOnlyEasyJoint_succ_tail]
    simp only [twirledJointPhysMap_succ, lastOnlyEasyJoint_apply, Fin.val_zero,
      Nat.zero_lt_succ, ↓reduceIte, LinearMap.id_apply, M₀, E₀]
    congr 1

private lemma shadowChannel_eq_of_avg_nm {N L : ℕ} {α : Type*} [Fintype α]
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
  rw [sum_comm, smul_sum, shadowChannel_def, mkShallowEnsemble_circuits]
  refine sum_congr rfl fun c _ ↦ ?_; rw [← smul_sum, smul_comm, mkShallowEnsemble_weight]
  congr 1; rw [sum_comm, smul_sum]; refine sum_congr rfl fun b _ ↦ ?_
  rw [← sum_smul, smul_smul, snapshot_def, snapshot_def, mkShallowEnsemble_postChannelAdj,
    mkShallowEnsemble_postChannelAdj, outcomeProb_def, mkShallowEnsemble_physChannel]
  congr 1; rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← smul_eq_mul, ← Matrix.trace_smul,
    ← Matrix.mul_smul, havg c]
private lemma shadowChannel_nonMarkovian_eq_rc1 {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E) (ρ : QubitMat N) :
    (nonMarkovianNoisyEnsemble N L ρE gate hardJoint easyJoint).shadowChannel ρ =
      (mkShallowEnsemble N L gate fun c ↦ nonMarkovianPhysMap ρE gate c
        (fun l ↦ jointPauliTwirl (effJointRoundNoise gate hardJoint easyJoint l))
        (lastOnlyEasyJoint L (easyJoint (Fin.last L)))).shadowChannel ρ := by
  rw [nonMarkovianNoisyEnsemble_def]
  refine shadowChannel_eq_of_avg_nm (by rw [Fintype.card_fun, Fintype.card_fun, card_pauliOp,
      Fintype.card_fin, Fintype.card_fin]; positivity) gate _ _ ρ
    (fun (R : Fin L → PauliString N) c ↦
      nonMarkovianPhysMap ρE gate (twirlCompilePermNM gatePerm R c) hardJoint easyJoint ρ)
    (fun R ↦ ?_) (fun c ↦ ?_)
  · rw [shadowChannel_def, mkShallowEnsemble_circuits,
      ← Equiv.sum_comp (twirlCompilePermNM gatePerm R)]
    refine sum_congr rfl fun c _ ↦ ?_; rw [mkShallowEnsemble_weight]; congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    have hsnap : (mkShallowEnsemble N L gate (fun d ↦ nonMarkovianPhysMap ρE gate d hardJoint
        easyJoint)).snapshot (twirlCompilePermNM gatePerm R c) b = (mkShallowEnsemble N L gate
        (fun d ↦ nonMarkovianPhysMap ρE gate d hardJoint easyJoint)).snapshot c b := by
      simp only [snapshot_def, mkShallowEnsemble_postChannelAdj]
      exact matrix_eq_of_trace_mul_eq_nm fun X ↦ by rw [trace_mul_conj_nm, trace_mul_conj_nm,
        twirlCompilePermNM_postUnitary gate gatePerm hperm R c X]
    rw [hsnap, outcomeProb_def, mkShallowEnsemble_physChannel]
  · rw [Fintype.card_fun, Fintype.card_fun, card_pauliOp, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
    simp only [nonMarkovianPhysMap_apply, ← map_sum, ← map_smul,
      rc1_nonMarkovian_twirl_average gate gatePerm hperm hardJoint easyJoint c (ρ ⊗ₖ ρE)]
private lemma shadowChannel_nonMarkovian_eq_readoutTwirl {N L : ℕ} {E : Type*} [Fintype E]
    [DecidableEq E] (ρE : Matrix E E ℂ) (gate : Fin L → QubitUnitary N)
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E) (ρ : QubitMat N) :
    (mkShallowEnsemble N L gate fun c ↦
        nonMarkovianPhysMap ρE gate c hardJoint easyJoint).shadowChannel ρ =
      (mkShallowEnsemble N L gate fun c ↦ nonMarkovianPhysMap ρE gate c hardJoint
        (fun l ↦ if (l : ℕ) < L then easyJoint l
          else jointPauliTwirl (easyJoint (Fin.last L)))).shadowChannel ρ := by
  refine shadowChannel_eq_of_avg_nm
    (by rw [Fintype.card_fun, card_pauliOp, Fintype.card_fin]; positivity) gate _ _ ρ
    (fun (R : PauliString N) c ↦ partialTraceEnv (krausConjJoint (pauliStringOp R)
      (easyJoint (Fin.last L) (krausConjJoint (pauliStringOp R) (twirledJointPhysMap gate c
        hardJoint (fun l ↦ if (l : ℕ) < L then easyJoint l else LinearMap.id) (ρ ⊗ₖ ρE))))))
    (fun R ↦ ?_) (fun c ↦ ?_)
  · obtain ⟨epL, hepL⟩ := exists_cliffordStringOp_pauli_left_nm R
    let ep := permAtCoordNM (Fin.last L) epL
    let eB : Equiv.Perm (Fin N → Fin 2) := (pauliBitFlip_involutive R).toPerm (pauliBitFlip R)
    rw [shadowChannel_def, mkShallowEnsemble_circuits, ← Equiv.sum_comp ep]
    refine sum_congr rfl fun c _ ↦ ?_; rw [mkShallowEnsemble_weight]; congr 1
    rw [← Equiv.sum_comp eB]; refine sum_congr rfl fun b _ ↦ ?_
    have hsnap : (mkShallowEnsemble N L gate (fun d ↦ nonMarkovianPhysMap ρE gate d hardJoint
        easyJoint)).snapshot (ep c) (eB b) = (mkShallowEnsemble N L gate
        (fun d ↦ nonMarkovianPhysMap ρE gate d hardJoint easyJoint)).snapshot c b := by
      let U := shallowTwirledPostUnitary gate c
      simp only [snapshot_def, mkShallowEnsemble_postChannelAdj]
      refine (matrix_eq_of_trace_mul_eq_nm (B := Uᴴ * (pauliStringOp R * basisProj (eB b) *
          pauliStringOp R) * U) fun X ↦ ?_).trans ?_
      · rw [trace_mul_conj_nm, Matrix.trace_mul_comm, postUnitary_perm_last_nm gate hepL c X,
          trace_mul_conj_nm]; conv_rhs => rw [trace_mul_conj_nm, Matrix.trace_mul_comm]
      · rw [pauliStringOp_conj_basisProj]
        simpa [eB] using congrArg (fun x ↦ Uᴴ * basisProj x * U) (pauliBitFlip_involutive R b)
    rw [hsnap, outcomeProb_def, mkShallowEnsemble_physChannel, nonMarkovianPhysMap_apply,
      twirledJointPhysMap_perm_last_pauli gate hardJoint easyJoint hepL c (ρ ⊗ₖ ρE),
      show eB b = pauliBitFlip R b from rfl, ← pauliStringOp_conj_basisProj R b,
      partialTraceEnv_krausConjJoint, pauliStringOp_conjTranspose, trace_mul_conj_nm]
  · rw [Fintype.card_fun, card_pauliOp, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ← map_sum, ← map_smul, ← jointPauliTwirl_apply, twirledJointPhysMap_pull_last]
    rw [nonMarkovianPhysMap_apply]
private lemma twirledJointPhysMap_twirl_expand {N : ℕ} {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ {L : ℕ} (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1)
      (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
      (ρ : QubitMat N) (σ : Matrix E E ℂ),
    twirledJointPhysMap gate c
        (fun l ↦ jointPauliTwirl (effJointRoundNoise gate hardJoint easyJoint l))
        (lastOnlyEasyJoint L (jointPauliTwirl (easyJoint (Fin.last L)))) (ρ ⊗ₖ σ) =
      ∑ traj : (Fin L → PauliString N) × PauliString N,
        twirledGeneralPhysMap gate c (fun l ↦ krausConjLinearMap (pauliStringOp (traj.1 l)))
          (lastOnlyEasyNoise L (krausConjLinearMap (pauliStringOp traj.2))) ρ ⊗ₖ
          envTrajState σ gate hardJoint easyJoint traj.1 traj.2
  | 0, gate, c, hardJoint, easyJoint, ρ, σ => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [twirledJointPhysMap_zero, h0, lastOnlyEasyJoint_last, krausConjJoint_kron,
      jointPauliTwirl_eq_sum_tensorSuper, LinearMap.sum_apply, Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Fin 0 → PauliString N)]
    refine sum_congr rfl fun A_ro _ ↦ ?_
    simp [tensorSuper_kron, twirledGeneralPhysMap_zero, lastOnlyEasyNoise_apply,
      envTrajState_zero, pauliStringOp_conjTranspose]
  | L + 1, gate, c, hardJoint, easyJoint, ρ, σ => by
    let g' (l : Fin L) := gate l.succ; let c' (l : Fin (L + 1)) := c l.succ
    let hj' (l : Fin L) := hardJoint l.succ; let ej' (l : Fin (L + 1)) := easyJoint l.succ
    let ρ₁ := (gate 0 : QubitMat N) * (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
      (gate 0 : QubitMat N)ᴴ
    have htail_eq : (fun l : Fin L ↦ jointPauliTwirl (effJointRoundNoise gate hardJoint easyJoint
        l.succ)) = fun l ↦ jointPauliTwirl (effJointRoundNoise g' hj' ej' l) :=
      funext fun l ↦ by rw [effJointRoundNoise_succ]
    have hlast : (Fin.last (L + 1) : Fin (L + 2)) = (Fin.last L).succ := by ext; simp
    rw [twirledJointPhysMap_succ, lastOnlyEasyJoint_apply]
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, LinearMap.id_apply, krausConjJoint_kron]
    rw [htail_eq, lastOnlyEasyJoint_succ_tail, hlast,
      jointPauliTwirl_eq_sum_tensorSuper (effJointRoundNoise gate hardJoint easyJoint 0)]
    simp only [LinearMap.sum_apply, tensorSuper_kron, krausConjLinearMap_apply,
      pauliStringOp_conjTranspose, map_sum]
    have hstep (A₀ : PauliString N) := twirledJointPhysMap_twirl_expand g' c' hj' ej'
      (pauliStringOp A₀ * ρ₁ * pauliStringOp A₀)
      (jointPauliInstrument (effJointRoundNoise gate hardJoint easyJoint 0) A₀ σ)
    refine (sum_congr rfl fun A₀ _ ↦ hstep A₀).trans ?_; symm
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (finConsEquiv L), Fintype.sum_prod_type]
    refine sum_congr rfl fun A₀ _ ↦ ?_; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun A' _ ↦ sum_congr rfl fun A_ro _ ↦ ?_
    simp only [twirledGeneralPhysMap_succ, lastOnlyEasyNoise_succ_tail, krausConjLinearMap_apply,
      pauliStringOp_conjTranspose, finConsEquiv_zero, finConsEquiv_succ, envTrajState_succ]
    rw [lastOnlyEasyNoise_apply (L + 1)]
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, LinearMap.id_apply]; rfl

/-- Effective classically correlated stochastic Pauli physical channel across trajectory space `Ω`.
-/
noncomputable def correlatedPauliPhysMap {N L : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (pLayer : Ω → Fin L → PauliString N) (pRo : Ω → PauliString N)
    (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1) : QubitMap N :=
  ∑ ω : Ω, (p ω : ℂ) • twirledGeneralPhysMap gate c
    (fun l ↦ krausConjLinearMap (pauliStringOp (pLayer ω l)))
    (lastOnlyEasyNoise L (krausConjLinearMap (pauliStringOp (pRo ω))))
@[simp, grind =] theorem correlatedPauliPhysMap_apply {N L : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (pLayer : Ω → Fin L → PauliString N) (pRo : Ω → PauliString N)
    (gate : Fin L → QubitUnitary N) (c : Fin (L + 1) → Fin N → Clifford1) (ρ : QubitMat N) :
    correlatedPauliPhysMap p pLayer pRo gate c ρ = ∑ ω : Ω, (p ω : ℂ) • twirledGeneralPhysMap gate c
      (fun l ↦ krausConjLinearMap (pauliStringOp (pLayer ω l)))
      (lastOnlyEasyNoise L (krausConjLinearMap (pauliStringOp (pRo ω)))) ρ := by
  simp [correlatedPauliPhysMap]

/-- Effective classically correlated stochastic Pauli `ClassicalShadowEnsemble` on $N$ qubits. -/
noncomputable def correlatedPauliNoisyEnsemble (N L : ℕ) {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (pLayer : Ω → Fin L → PauliString N) (pRo : Ω → PauliString N)
    (gate : Fin L → QubitUnitary N) :
    ClassicalShadowEnsemble N (Fin (L + 1) → Fin N → Clifford1) :=
  mkShallowEnsemble N L gate fun c ↦ correlatedPauliPhysMap p pLayer pRo gate c
theorem correlatedPauliNoisyEnsemble_def (N L : ℕ) {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (pLayer : Ω → Fin L → PauliString N) (pRo : Ω → PauliString N)
    (gate : Fin L → QubitUnitary N) : correlatedPauliNoisyEnsemble N L p pLayer pRo gate =
      mkShallowEnsemble N L gate fun c ↦ correlatedPauliPhysMap p pLayer pRo gate c := by rfl
private lemma pauli_krausConj_comm {N : ℕ} (R₁ R₂ : PauliString N) (X : QubitMat N) :
    pauliStringOp R₁ * (pauliStringOp R₂ * X * pauliStringOp R₂) * pauliStringOp R₁ =
      pauliStringOp R₂ * (pauliStringOp R₁ * X * pauliStringOp R₁) * pauliStringOp R₂ := by
  rcases pauliStringOp_comm_or_anticomm R₁ R₂ with hc | ha
  · simp only [Matrix.mul_assoc]; rw [hc.eq]; simp only [← Matrix.mul_assoc, hc.eq]
  · have ha2 : pauliStringOp R₂ * pauliStringOp R₁ = -(pauliStringOp R₁ * pauliStringOp R₂) := by
      rw [ha, neg_neg]
    simp only [Matrix.mul_assoc]; rw [ha]
    simp only [← Matrix.mul_assoc, ha2, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
theorem isLocallyCliffordScrambled_correlatedPauliNoisyEnsemble (N L : ℕ) {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (pLayer : Ω → Fin L → PauliString N) (pRo : Ω → PauliString N)
    (gate : Fin L → QubitUnitary N) :
    (correlatedPauliNoisyEnsemble N L p pLayer pRo gate).IsLocallyCliffordScrambled := by
  refine mkShallowEnsemble_isLocallyCliffordScrambled N L gate _
    (fun c₀ ep₀ hep₀ c X ↦ ?_) (fun b epL hepL c X ↦ ?_)
  · simp only [correlatedPauliPhysMap_apply]
    exact sum_congr rfl fun ω _ ↦ congrArg _ (generalPhysMap_perm_zero gate _ _ hep₀ c X)
  · simp only [correlatedPauliPhysMap_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    refine sum_congr rfl fun ω _ ↦ congrArg _ ?_
    refine generalPhysMap_perm_last_of_commute gate _ _ hepL (fun Y ↦ ?_) c X
    simp only [lastOnlyEasyNoise_last, krausConjLinearMap_apply, pauliStringOp_conjTranspose]
    exact pauli_krausConj_comm (pRo ω) (bitFlipPauli b) Y

/-- **Theorem 10 (`thm:non-markovian`, `main.tex:597-602`, Fig. 7(c), `main.tex:542-547`)**:
under randomized compiling with Pauli-permutation entangling gates, arbitrary multi-layer
non-Markovian quantum-memory noise reduces in `shadowChannel` and `pauliWeight` to a classically
correlated stochastic Pauli noise model `correlatedPauliNoisyEnsemble`, yielding unbiased linear
observable and 2-copy U-statistic SWAP estimators. -/
theorem thm_nonMarkovian_unbiased {N L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (ρE : Matrix E E ℂ) (hρE : Matrix.IsDensityMatrix ρE)
    (gate : Fin L → QubitUnitary N) (gatePerm : Fin L → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin L, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (hardJoint : Fin L → JointMap N E) (easyJoint : Fin (L + 1) → JointMap N E)
    (hhard : ∀ l : Fin L, IsQuantumChannel (hardJoint l))
    (heasy : ∀ l : Fin (L + 1), IsQuantumChannel (easyJoint l)) :
    let E_phys := nonMarkovianNoisyEnsemble N L ρE gate hardJoint easyJoint
    let p := nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint
    let E_eff := correlatedPauliNoisyEnsemble N L p Prod.fst Prod.snd gate
    (∀ traj, 0 ≤ p traj) ∧ (∑ traj, p traj = 1) ∧ E_eff.IsLocallyCliffordScrambled ∧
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
  intro E_phys p E_eff
  have hp_nn : ∀ traj, 0 ≤ p traj := nonMarkovianPauliTrajProb_nonneg hρE.posSemidef gate hardJoint
    easyJoint (fun l ↦ (hhard l).isCPMap) (fun l ↦ (heasy l).isCPMap)
  have hp_sum : ∑ traj, p traj = 1 :=
    sum_nonMarkovianPauliTrajProb hρE gate hardJoint easyJoint hhard heasy
  have hscr_phys := isPauliScrambled_nonMarkovianNoisyEnsemble N L ρE gate hardJoint easyJoint
  have hscr_eff :=
    isLocallyCliffordScrambled_correlatedPauliNoisyEnsemble N L p Prod.fst Prod.snd gate
  have hsh : ∀ ρ, E_phys.shadowChannel ρ = E_eff.shadowChannel ρ := fun ρ ↦ by
    have hro := shadowChannel_nonMarkovian_eq_readoutTwirl ρE gate
      (fun l ↦ jointPauliTwirl (effJointRoundNoise gate hardJoint easyJoint l))
      (lastOnlyEasyJoint L (easyJoint (Fin.last L))) ρ
    simp only [lastOnlyEasyJoint_last] at hro
    rw [shadowChannel_nonMarkovian_eq_rc1 ρE gate gatePerm hperm hardJoint easyJoint ρ, hro]
    dsimp only [E_eff]; rw [correlatedPauliNoisyEnsemble_def]
    refine congrArg (fun f ↦ (mkShallowEnsemble N L gate f).shadowChannel ρ)
      (funext fun c ↦ LinearMap.ext fun X ↦ ?_)
    simp only [nonMarkovianPhysMap_apply, correlatedPauliPhysMap_apply]
    have hif : (fun l : Fin (L + 1) ↦ if (l : ℕ) < L then
        lastOnlyEasyJoint L (easyJoint (Fin.last L)) l else
        jointPauliTwirl (easyJoint (Fin.last L))) =
        lastOnlyEasyJoint L (jointPauliTwirl (easyJoint (Fin.last L))) :=
      funext fun l ↦ by dsimp [lastOnlyEasyJoint]; split_ifs <;> rfl
    rw [hif, twirledJointPhysMap_twirl_expand, map_sum]; refine sum_congr rfl fun traj _ ↦ ?_
    rw [partialTraceEnv_kron]
    have him : ((p traj : ℝ) : ℂ) =
        (envTrajState ρE gate hardJoint easyJoint traj.1 traj.2).trace :=
      Complex.ext rfl (posSemidef_re_im_trace (posSemidef_envTrajState hρE.posSemidef gate hardJoint
        easyJoint (fun l ↦ (hhard l).isCPMap) (fun l ↦ (heasy l).isCPMap)
        traj.1 traj.2)).2.symm
    rw [him]
  have hpw : ∀ P, E_phys.pauliWeight P = E_eff.pauliWeight P :=
    pauliWeight_eq_of_shadowChannel_eq hscr_phys hscr_eff.isPauliScrambled hsh
  refine ⟨hp_nn, hp_sum, hscr_eff, hsh, hpw, fun hω ↦ ⟨fun ρ O ↦ ?_, fun {_} hK {_} hρ ↦ ?_⟩⟩
  · simpa only [← hpw] using
      E_phys.observable_estimator_unbiased hscr_phys (fun P ↦ by rw [hpw P]; exact hω P) ρ O
  · have h2 := E_phys.twoCopyUStatistic_expectation hK hscr_phys
      (fun P ↦ by rw [hpw P]; exact hω P) fun c _ ↦ by
        dsimp only [E_phys]; rw [nonMarkovianNoisyEnsemble_def, mkShallowEnsemble_physChannel]
        exact ((isQuantumChannel_nonMarkovianPhysMap hρE gate c hardJoint easyJoint
          hhard heasy).trace_eq _).trans hρ.trace
    exact ⟨h2, by rw [h2, trace_kroneckerComm_mul_kronecker_self]⟩

end Papers.arxiv_2402_17911
