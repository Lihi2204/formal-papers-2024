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

public import Papers.arxiv_2402_17911.NonMarkovianNoiseTwirling

/-!
# Two-Stage Bipartite Environment-Kraus Non-Markovian Noise Twirling

Formalizes the bipartite environment-Kraus two-stage corollary combining Lemma 9
(`\label{lemma:RC3}`, `main.tex:589-594`) and Theorem 10 (`\label{thm:non-markovian}`,
`main.tex:597-602`, Fig. 7(c) at `main.tex:542-547`) under standard Lean axioms for
`arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix
open QuantumInformation (IsCPMap IsQuantumChannel krausConjLinearMap krausConjLinearMap_apply
  isQuantumChannel_iff isQuantumChannel_id isCPMap_conj isCPMap_sum)
open Finset (sum_congr sum_comm smul_sum sum_eq_single)

/-! ### 3. Two-Stage Bipartite Environment-Kraus Corollary (`lemma:RC3` + `thm:non-markovian`) -/

/-- Two-stage bipartite environment-Kraus physical channel on `L = 1` with Kraus families
`A : ι₁ → Mat_{S×E, S}` and `B : ι₂ → Mat_{S, S×E}`. -/
noncomputable def envKrausPhysMap {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (gate : Fin 1 → QubitUnitary N) (c : Fin 2 → Fin N → Clifford1)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) : QubitMap N where
  toFun ρ :=
    let ρ₀ := (gate 0 : QubitMat N) * (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
      (gate 0 : QubitMat N)ᴴ
    let U₁ := cliffordStringOp (c 1)
    ∑ a : ι₁, ∑ b : ι₂, B b * ((U₁ ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ₀ * (A a)ᴴ) *
      (U₁ ⊗ₖ (1 : Matrix E E ℂ))ᴴ) * (B b)ᴴ
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul, ← Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sum]
@[simp, grind =] theorem envKrausPhysMap_apply {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (gate : Fin 1 → QubitUnitary N) (c : Fin 2 → Fin N → Clifford1)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) (ρ : QubitMat N) :
    envKrausPhysMap gate c A B ρ = ∑ a : ι₁, ∑ b : ι₂, B b * ((cliffordStringOp (c 1) ⊗ₖ
      (1 : Matrix E E ℂ)) * (A a * ((gate 0 : QubitMat N) * (cliffordStringOp (c 0) * ρ *
      (cliffordStringOp (c 0))ᴴ) * (gate 0 : QubitMat N)ᴴ) * (A a)ᴴ) *
      (cliffordStringOp (c 1) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) * (B b)ᴴ := by rfl

/-- Exact identification of `envKrausPhysMap` with `twoStagePauliProcess (bipartiteKrausChi A B)`.
-/
theorem envKrausPhysMap_eq_twoStagePauliProcess {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E]
    [DecidableEq E] [Fintype ι₁] [Fintype ι₂] (gate : Fin 1 → QubitUnitary N)
    (c : Fin 2 → Fin N → Clifford1) (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) (ρ : QubitMat N) :
    envKrausPhysMap gate c A B ρ = twoStagePauliProcess (bipartiteKrausChi A B)
      (cliffordStringOp (c 1)) ((gate 0 : QubitMat N) * (cliffordStringOp (c 0) * ρ *
        (cliffordStringOp (c 0))ᴴ) * (gate 0 : QubitMat N)ᴴ) :=
  (twoStagePauliProcess_bipartiteKrausChi_eq A B (cliffordStringOp (c 1)) _).symm

/-- Depth-1 two-stage bipartite Kraus `ClassicalShadowEnsemble`. -/
noncomputable def envKrausNoisyEnsemble (N : ℕ) {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (gate : Fin 1 → QubitUnitary N)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) :
    ClassicalShadowEnsemble N (Fin 2 → Fin N → Clifford1) :=
  mkShallowEnsemble N 1 gate fun c ↦ envKrausPhysMap gate c A B
theorem envKrausNoisyEnsemble_def (N : ℕ) {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (gate : Fin 1 → QubitUnitary N)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) :
    envKrausNoisyEnsemble N gate A B =
      mkShallowEnsemble N 1 gate fun c ↦ envKrausPhysMap gate c A B := by rfl

private lemma nonempty_of_sum_kraus_left {N : ℕ} {E ι₁ : Type*} [Fintype E] [Fintype ι₁]
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (hA : ∑ a : ι₁, (A a)ᴴ * A a = 1) : Nonempty E := by
  by_contra hE; rw [not_nonempty_iff] at hE
  have h1 := congr_fun₂ hA (fun _ ↦ 0) (fun _ ↦ 0)
  have h0 : (∑ a : ι₁, (A a)ᴴ * A a) (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    simp [Matrix.sum_apply, Matrix.mul_apply]
  rw [h0, Matrix.one_apply_eq] at h1; exact zero_ne_one h1
private def embedLeftKraus {N : ℕ} {E : Type*} [DecidableEq E] (e₀ : E)
    (A : Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ) : JointMat N E :=
  Matrix.of fun p q ↦ if q.2 = e₀ then A p q.1 else 0
private def embedLeftRest {N : ℕ} {E : Type*} [DecidableEq E] (e₀ : E) : JointMat N E :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 ∧ q.2 ≠ e₀ then 1 else 0
private def embedRightKraus {N : ℕ} {E : Type*} [DecidableEq E] (e₀ : E)
    (B : Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) : JointMat N E :=
  Matrix.of fun p q ↦ if p.2 = e₀ then B p.1 q else 0
private lemma isQuantumChannel_embedLeft {N : ℕ} {E ι₁ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] (e₀ : E) (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (hA : ∑ a : ι₁, (A a)ᴴ * A a = 1) :
    let K : ι₁ ⊕ Unit → JointMat N E :=
      Sum.elim (fun a ↦ embedLeftKraus e₀ (A a)) (fun _ ↦ embedLeftRest e₀)
    IsQuantumChannel (∑ x : ι₁ ⊕ Unit, krausConjLinearMap (K x)) := by
  intro K; refine isQuantumChannel_iff.mpr ⟨isCPMap_sum Finset.univ _ fun x _ ↦ isCPMap_conj (K x),
    fun M ↦ ?_⟩
  have hsum : ∑ x : ι₁ ⊕ Unit, (K x)ᴴ * K x = 1 := by
    ext ⟨s₁, e₁⟩ ⟨s₂, e₂⟩; rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have hA_entry : (∑ a : ι₁, (embedLeftKraus e₀ (A a))ᴴ * embedLeftKraus e₀ (A a))
        (s₁, e₁) (s₂, e₂) = if e₁ = e₀ ∧ e₂ = e₀ then if s₁ = s₂ then 1 else 0 else 0 := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, embedLeftKraus,
        Matrix.of_apply]
      by_cases h1 : e₁ = e₀ <;> by_cases h2 : e₂ = e₀ <;> simp [h1, h2]
      subst h1 h2; simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply] using congr_fun₂ hA s₁ s₂
    have hR_entry : ((embedLeftRest (N := N) e₀)ᴴ * embedLeftRest (N := N) e₀) (s₁, e₁) (s₂, e₂) =
        if s₁ = s₂ ∧ e₁ = e₂ ∧ e₁ ≠ e₀ then 1 else 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedLeftRest, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [sum_eq_single s₁ (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx]) (by simp),
        sum_eq_single e₁ (fun y _ hy ↦ by simp [hy]) (by simp)]
      by_cases hs : s₁ = s₂ <;> by_cases he : e₁ = e₂ <;> by_cases h0 : e₁ = e₀ <;>
        simp [hs, he, h0, eq_comm]
    simp only [Matrix.add_apply, K, Sum.elim_inl, Sum.elim_inr, hA_entry, hR_entry,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hs : s₁ = s₂
    · subst hs; by_cases he : e₁ = e₂
      · subst he; by_cases h0 : e₁ = e₀ <;> simp [h0]
      · by_cases h0 : e₁ = e₀
        · simp [h0, h0 ▸ he, Ne.symm (h0 ▸ he)]
        · simp [h0, he]
    · simp [hs]
  simp only [LinearMap.sum_apply, krausConjLinearMap_apply, Matrix.trace_sum]
  have htr : ∑ x, (K x * M * (K x)ᴴ).trace = ((∑ x, (K x)ᴴ * K x) * M).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    exact sum_congr rfl fun x _ ↦ by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [htr, hsum, Matrix.one_mul]
private lemma isQuantumChannel_embedRight {N : ℕ} {E ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₂] (e₀ : E) (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (hB : ∑ b : ι₂, (B b)ᴴ * B b = 1) :
    IsQuantumChannel (∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b))) := by
  refine isQuantumChannel_iff.mpr ⟨isCPMap_sum Finset.univ _ fun b _ ↦ isCPMap_conj _, fun M ↦ ?_⟩
  have hsum : ∑ b : ι₂, (embedRightKraus e₀ (B b))ᴴ * embedRightKraus e₀ (B b) = 1 := by
    ext p q; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      embedRightKraus, Matrix.of_apply, Fintype.sum_prod_type]
    have hrow (b : ι₂) (s' : Fin N → Fin 2) :
        (∑ e' : E, star (if e' = e₀ then B b s' p else 0) *
          if e' = e₀ then B b s' q else 0) = star (B b s' p) * B b s' q :=
      (sum_eq_single e₀ (fun e' _ he ↦ by simp [he]) (by simp)).trans (by simp)
    simp_rw [hrow]; rw [← congr_fun₂ hB p q]
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [LinearMap.sum_apply, krausConjLinearMap_apply, Matrix.trace_sum]
  have htr : ∑ b, (embedRightKraus e₀ (B b) * M * (embedRightKraus e₀ (B b))ᴴ).trace =
      ((∑ b, (embedRightKraus e₀ (B b))ᴴ * embedRightKraus e₀ (B b)) * M).trace := by
    rw [Finset.sum_mul, Matrix.trace_sum]
    exact sum_congr rfl fun b _ ↦ by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [htr, hsum, Matrix.one_mul]
private lemma embed_nonMarkovianPhysMap_eq {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (e₀ : E) (gate : Fin 1 → QubitUnitary N)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ) :
    let K₁ : ι₁ ⊕ Unit → JointMat N E :=
      Sum.elim (fun a ↦ embedLeftKraus e₀ (A a)) (fun _ ↦ embedLeftRest e₀)
    let hardJoint : Fin 1 → JointMap N E := fun _ ↦ ∑ x : ι₁ ⊕ Unit, krausConjLinearMap (K₁ x)
    let easyJoint : Fin 2 → JointMap N E := fun l ↦
      if l = 0 then LinearMap.id else ∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b))
    nonMarkovianNoisyEnsemble N 1 (Matrix.single e₀ e₀ 1) gate hardJoint easyJoint =
      envKrausNoisyEnsemble N gate A B := by
  intro K₁ hardJoint easyJoint
  rw [nonMarkovianNoisyEnsemble_def, envKrausNoisyEnsemble_def]
  refine congrArg (mkShallowEnsemble N 1 gate) (funext fun c ↦ LinearMap.ext fun ρ ↦ ?_)
  simp only [nonMarkovianPhysMap_apply, twirledJointPhysMap_succ, twirledJointPhysMap_zero,
    krausConjJoint_kron, envKrausPhysMap_apply]
  have he0 : easyJoint 0 = LinearMap.id := by simp [easyJoint]
  have he1 : easyJoint (Fin.succ 0) = ∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b)) := by
    simp [easyJoint]
  rw [he0, LinearMap.id_apply, krausConjJoint_kron]
  set ρ₀ := (gate 0 : QubitMat N) * (cliffordStringOp (c 0) * ρ * (cliffordStringOp (c 0))ᴴ) *
    (gate 0 : QubitMat N)ᴴ
  have hhard0 : hardJoint 0 (ρ₀ ⊗ₖ Matrix.single e₀ e₀ 1) = ∑ a : ι₁, A a * ρ₀ * (A a)ᴴ := by
    simp only [hardJoint, LinearMap.sum_apply, krausConjLinearMap_apply]
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    simp only [K₁, Sum.elim_inl, Sum.elim_inr]
    have hrest : embedLeftRest e₀ * (ρ₀ ⊗ₖ Matrix.single e₀ e₀ 1) * (embedLeftRest e₀)ᴴ = 0 := by
      ext ⟨s₁', e₁'⟩ ⟨s₂', e₂'⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, embedLeftRest, Matrix.of_apply, Matrix.single_apply,
        Matrix.zero_apply]
      exact Finset.sum_eq_zero fun s₂ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ by
        by_cases h2 : e₂ = e₀
        · simp [h2]
        · simp [Ne.symm h2]
    rw [hrest, add_zero]; refine sum_congr rfl fun a _ ↦ ?_
    ext ⟨s₁', e₁'⟩ ⟨s₂', e₂'⟩; simp only [Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, embedLeftKraus, Matrix.of_apply,
      Matrix.single_apply]
    rw [sum_comm, sum_eq_single e₀ (fun e₂ _ he ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, and_true]; refine sum_congr rfl fun s₂ _ ↦ ?_
    refine congrArg (· * star (A a (s₂', e₂') s₂)) (sum_congr rfl fun s₁ _ ↦ ?_)
    rw [sum_eq_single e₀ (fun e₁ _ he ↦ by simp [he]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [hhard0, he1]; simp only [krausConjJoint_apply, LinearMap.sum_apply, krausConjLinearMap_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, partialTraceEnv_apply, sysBlock_sum]
  rw [sum_comm]; conv_lhs => arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  set M := (cliffordStringOp (c 1) ⊗ₖ (1 : Matrix E E ℂ)) * (A a * ρ₀ * (A a)ᴴ) *
    (cliffordStringOp (c 1) ⊗ₖ (1 : Matrix E E ℂ))ᴴ
  rw [← kronecker_one_conjTranspose (E := E) (cliffordStringOp (c (Fin.succ 0)))]
  change (∑ e : E, sysBlock (embedRightKraus e₀ (B b) * M * (embedRightKraus e₀ (B b))ᴴ) e e) =
    B b * M * (B b)ᴴ
  rw [sum_eq_single e₀ (fun e _ he ↦ by ext s₁ s₂; simp [sysBlock_apply, Matrix.mul_apply,
    embedRightKraus, he]) (by simp)]
  ext s₁ s₂; simp only [sysBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    embedRightKraus, Matrix.of_apply, ↓reduceIte, Finset.sum_mul]
private lemma embed_traj_prob_eq {N : ℕ} {E ι₁ ι₂ : Type*} [Fintype E] [DecidableEq E]
    [Fintype ι₁] [Fintype ι₂] (e₀ : E) (gate : Fin 1 → QubitUnitary N)
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (traj : (Fin 1 → PauliString N) × PauliString N) :
    let K₁ : ι₁ ⊕ Unit → JointMat N E :=
      Sum.elim (fun a ↦ embedLeftKraus e₀ (A a)) (fun _ ↦ embedLeftRest e₀)
    let hardJoint : Fin 1 → JointMap N E := fun _ ↦ ∑ x : ι₁ ⊕ Unit, krausConjLinearMap (K₁ x)
    let easyJoint : Fin 2 → JointMap N E := fun l ↦
      if l = 0 then LinearMap.id else ∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b))
    nonMarkovianPauliTrajProb (Matrix.single e₀ e₀ 1) gate hardJoint easyJoint traj =
      (bipartiteKrausChi A B (traj.1 0) traj.2 (traj.1 0) traj.2).re := by
  intro K₁ hardJoint easyJoint
  rw [nonMarkovianPauliTrajProb_def, envTrajState_succ, envTrajState_zero]
  have heff0 : effJointRoundNoise gate hardJoint easyJoint 0 = hardJoint 0 := by
    ext M p q; simp only [effJointRoundNoise_apply, Fin.castSucc_zero,
      show easyJoint 0 = LinearMap.id by simp [easyJoint], LinearMap.id_apply]
    have hinv := LinearMap.congr_fun (krausConjJoint_unitary_inv (E := E) (gate 0).2).1 M
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hinv; rw [hinv]
  have he1 : easyJoint (Fin.succ 0) = ∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b)) := by
    simp [easyJoint]
  rw [heff0, he1]; set i := traj.1 0; set j := traj.2
  have hσ₁ : jointPauliInstrument (hardJoint 0) i (Matrix.single e₀ e₀ 1) = Matrix.of fun e₁ e₂ ↦
      ∑ a : ι₁, pauliCoeff (leftKrausSlice (A a) e₁) i *
        star (pauliCoeff (leftKrausSlice (A a) e₂) i) := by
    rw [jointPauliInstrument_of_kraus (hardJoint 0) K₁ (fun M ↦ by simp [hardJoint]) i,
      Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have hrest0 : (Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock (K₁ (Sum.inr ())) e₁ e₂) i) *
        Matrix.single e₀ e₀ 1 *
        (Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock (K₁ (Sum.inr ())) e₁ e₂) i)ᴴ = 0 := by
      ext e₁ e₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, K₁,
        Sum.elim_inr, Matrix.single_apply, Matrix.zero_apply, Finset.sum_mul]
      exact Finset.sum_eq_zero fun f₂ _ ↦ Finset.sum_eq_zero fun f₁ _ ↦ by
        by_cases hf : f₁ = e₀
        · have hs : sysBlock (embedLeftRest (N := N) e₀) e₁ f₁ = 0 := by
            ext s₁ s₂; simp [sysBlock_apply, embedLeftRest, hf]
          simp [hs, pauliCoeff_def]
        · simp [Ne.symm hf]
    rw [hrest0, add_zero]; ext e₁ e₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, K₁,
      Sum.elim_inl, Matrix.single_apply, Finset.sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_eq_single e₀ (fun f₂ _ hf ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hf.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [and_true, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single e₀ (fun f₁ _ hf ↦ by simp [hf.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    have hs (e : E) : sysBlock (embedLeftKraus e₀ (A a)) e e₀ = leftKrausSlice (A a) e := by
      ext s₁ s₂; simp [sysBlock_apply, embedLeftKraus, leftKrausSlice_apply]
    simp [hs]
  have hσ₂ : (jointPauliInstrument (∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b))) j
      (jointPauliInstrument (hardJoint 0) i (Matrix.single e₀ e₀ 1))).trace =
      bipartiteKrausChi A B i j i j := by
    rw [jointPauliInstrument_of_kraus _ (fun b ↦ embedRightKraus e₀ (B b))
      (fun M ↦ by simp [LinearMap.sum_apply, krausConjLinearMap_apply]) j, hσ₁, Matrix.trace_sum]
    have hterm (b : ι₂) : ((Matrix.of fun e₁ e₂ ↦
          pauliCoeff (sysBlock (embedRightKraus e₀ (B b)) e₁ e₂) j) *
          (Matrix.of fun e₁ e₂ ↦ ∑ a : ι₁, pauliCoeff (leftKrausSlice (A a) e₁) i *
            star (pauliCoeff (leftKrausSlice (A a) e₂) i)) *
          (Matrix.of fun e₁ e₂ ↦ pauliCoeff (sysBlock (embedRightKraus e₀ (B b)) e₁ e₂) j)ᴴ).trace =
        ∑ a : ι₁, (∑ e₁ : E, pauliCoeff (leftKrausSlice (A a) e₁) i *
            pauliCoeff (rightKrausSlice (B b) e₁) j) *
          star (∑ e₂ : E, pauliCoeff (leftKrausSlice (A a) e₂) i *
            pauliCoeff (rightKrausSlice (B b) e₂) j) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hrow (e : E) : (∑ x : E, (∑ x₁ : E, pauliCoeff (sysBlock (embedRightKraus e₀ (B b)) e x₁)
            j * ∑ a : ι₁, pauliCoeff (leftKrausSlice (A a) x₁) i *
            star (pauliCoeff (leftKrausSlice (A a) x) i)) *
            star (pauliCoeff (sysBlock (embedRightKraus e₀ (B b)) e x) j)) =
          if e = e₀ then ∑ x : E, ∑ x₁ : E, ∑ a : ι₁, (pauliCoeff (leftKrausSlice (A a) x₁) i *
            pauliCoeff (rightKrausSlice (B b) x₁) j) * (star (pauliCoeff (leftKrausSlice (A a) x) i)
            * star (pauliCoeff (rightKrausSlice (B b) x) j)) else 0 := by
        by_cases he : e = e₀
        · rw [he, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
          refine sum_congr rfl fun x _ ↦ ?_
          have hsx (y : E) :
              sysBlock (embedRightKraus e₀ (B b)) e₀ y = rightKrausSlice (B b) y := by
            ext s₁ s₂; simp [sysBlock_apply, embedRightKraus, rightKrausSlice_apply]
          simp only [hsx, Finset.sum_mul, Finset.mul_sum]
          exact sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun a _ ↦ by ring
        · rw [ite_eq_right_iff.mpr fun h ↦ (he h).elim]
          exact Finset.sum_eq_zero fun x _ ↦ by
            have hs0 : sysBlock (embedRightKraus e₀ (B b)) e x = 0 := by
              ext s₁ s₂; simp [sysBlock_apply, embedRightKraus, he]
            simp [hs0, pauliCoeff_def]
      simp_rw [hrow]
      rw [sum_eq_single e₀ (fun e _ he ↦ by simp [he]) (fun h ↦ (h (Finset.mem_univ _)).elim),
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      rw [sum_comm]; conv_lhs => arg 2; ext a; rw [sum_comm]
      rw [sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      exact sum_congr rfl fun e₁ _ ↦ sum_congr rfl fun e₂ _ ↦ by rw [star_mul']
    simp_rw [hterm, bipartiteKrausChi_def]; exact sum_comm
  rw [hσ₂]

/-- **Theorem 10 (`thm:non-markovian`) + Lemma 9 (`lemma:RC3`) two-stage bipartite environment-Kraus
corollary**: any depth-1 shallow shadow circuit interrupted between layers by arbitrary CPTP
bipartite environment-coupled Kraus operations $A : \iota_1 \to \mathrm{Mat}_{S \times E, S}$ and
$B : \iota_2 \to \mathrm{Mat}_{S, S \times E}$ matches the classically correlated stochastic Pauli
model with joint probabilities $p_{i,j} = \mathrm{Re}(\chi_{ijij})$ from `bipartiteKrausChi A B`,
yielding unbiased linear observable and 2-copy U-statistic SWAP estimation. -/
theorem thm_nonMarkovian_envKraus_unbiased {N : ℕ} {E ι₁ ι₂ : Type*}
    [Fintype E] [DecidableEq E] [Fintype ι₁] [Fintype ι₂]
    (gate : Fin 1 → QubitUnitary N) (gatePerm : Fin 1 → Equiv.Perm (PauliString N))
    (hperm : ∀ l : Fin 1, IsPauliPermGate (gate l : QubitMat N) (gatePerm l))
    (A : ι₁ → Matrix ((Fin N → Fin 2) × E) (Fin N → Fin 2) ℂ)
    (B : ι₂ → Matrix (Fin N → Fin 2) ((Fin N → Fin 2) × E) ℂ)
    (hA : ∑ a : ι₁, (A a)ᴴ * A a = 1) (hB : ∑ b : ι₂, (B b)ᴴ * B b = 1) :
    let E_phys := envKrausNoisyEnsemble N gate A B
    let p : PauliString N × PauliString N → ℝ :=
      fun ij ↦ (bipartiteKrausChi A B ij.1 ij.2 ij.1 ij.2).re
    let E_eff := correlatedPauliNoisyEnsemble N 1 p (fun ij _ ↦ ij.1) Prod.snd gate
    (∀ ij, 0 ≤ p ij) ∧ (∑ ij, p ij = 1) ∧ E_eff.IsLocallyCliffordScrambled ∧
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
  have hE : Nonempty E := nonempty_of_sum_kraus_left A hA
  let e₀ : E := Classical.arbitrary E
  let ρE : Matrix E E ℂ := Matrix.single e₀ e₀ 1
  have hρE : Matrix.IsDensityMatrix ρE := by
    have hmul : ρEᴴ * ρE = ρE := by
      rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    exact Matrix.isDensityMatrix_iff.mpr ⟨hmul ▸ Matrix.posSemidef_conjTranspose_mul_self ρE,
      by simp [ρE, Matrix.trace]⟩
  let K₁ : ι₁ ⊕ Unit → JointMat N E :=
    Sum.elim (fun a ↦ embedLeftKraus e₀ (A a)) (fun _ ↦ embedLeftRest e₀)
  let hardJoint : Fin 1 → JointMap N E := fun _ ↦ ∑ x : ι₁ ⊕ Unit, krausConjLinearMap (K₁ x)
  let easyJoint : Fin 2 → JointMap N E := fun l ↦
    if l = 0 then LinearMap.id else ∑ b : ι₂, krausConjLinearMap (embedRightKraus e₀ (B b))
  have hhard : ∀ l : Fin 1, IsQuantumChannel (hardJoint l) := fun _ ↦
    isQuantumChannel_embedLeft e₀ A hA
  have heasy : ∀ l : Fin 2, IsQuantumChannel (easyJoint l) := fun l ↦ by
    dsimp [easyJoint]; split_ifs
    · exact isQuantumChannel_id
    · exact isQuantumChannel_embedRight e₀ B hB
  have hphys_eq := embed_nonMarkovianPhysMap_eq e₀ gate A B
  have hprob_eq := embed_traj_prob_eq e₀ gate A B
  let e₁ : ((Fin 1 → PauliString N) × PauliString N) ≃ (PauliString N × PauliString N) :=
    ⟨fun tr ↦ (tr.1 0, tr.2), fun ij ↦ (fun _ ↦ ij.1, ij.2),
      fun tr ↦ Prod.ext (funext fun l ↦ by fin_cases l; rfl) rfl, fun _ ↦ rfl⟩
  have heff_eq : correlatedPauliNoisyEnsemble N 1
        (nonMarkovianPauliTrajProb ρE gate hardJoint easyJoint) Prod.fst Prod.snd gate =
      E_eff := by
    simp only [E_eff, correlatedPauliNoisyEnsemble_def]
    refine congrArg (mkShallowEnsemble N 1 gate) (funext fun c ↦ LinearMap.ext fun ρ ↦ ?_)
    simp only [correlatedPauliPhysMap_apply]; rw [← Equiv.sum_comp e₁.symm]
    refine sum_congr rfl fun ij _ ↦ ?_
    rw [hprob_eq (e₁.symm ij)]; rfl
  have hmain := thm_nonMarkovian_unbiased ρE hρE gate gatePerm hperm hardJoint easyJoint hhard heasy
  dsimp only at hmain; rw [hphys_eq, heff_eq] at hmain
  refine ⟨fun ij ↦ ?_, ?_, hmain.2.2⟩
  · have h := hmain.1 (e₁.symm ij); rw [hprob_eq (e₁.symm ij)] at h; exact h
  · rw [← hmain.2.1, ← Equiv.sum_comp e₁]
    exact sum_congr rfl fun traj _ ↦ (hprob_eq traj).symm

end Papers.arxiv_2402_17911
