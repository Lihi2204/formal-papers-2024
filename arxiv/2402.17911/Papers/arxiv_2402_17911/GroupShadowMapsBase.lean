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

public import PaperLib.InformationTheory.UnitaryDesign.CliffordGroup
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2402_17911.NoiseTwirling

/-!
# Group-Twirled Shadow Maps: PTM and Global Clifford Foundations

Formalizes the Pauli transfer matrix (PTM) representation, superoperator trace, computational-basis
measurement channel, finite-ensemble channel twirling, general Schur projector formula, and
unconditional global Clifford noisy shadow map theorems from
Section 2 (`main.tex:196-198`) and Appendix B (`main.tex:437-467`, `fig:liouville`) of Hu et al.,
*Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows*
(`arXiv:2402.17911v2`) under standard Lean axioms.

Note: `PaperLib.InformationTheory.UnitaryDesign.CliffordTwirl` is not imported because its
transitive dependency `PaperLib/Analysis/Matrix/PosSemidefProjection.lean:507:37` fails in
`v4.36.0` (`Neg (Set ℝ)`), and existing `PaperLib/` files remain unmodified.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-- $N$-qubit complex matrix algebra $\mathrm{Mat}_{2^N \times 2^N}(\mathbb{C})$. -/
abbrev QMat (N : ℕ) : Type := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-- Cast a `ZMod 2`-indexed $N$-qubit matrix to `QMat N`. -/
@[expose] def toQMat {N : ℕ} (M : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) : QMat N := M
theorem toQMat_mul {N : ℕ} (A B : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) :
    toQMat (A * B) = toQMat A * toQMat B := rfl
theorem toQMat_conj {N : ℕ} (A : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) :
    toQMat Aᴴ = (toQMat A)ᴴ := rfl
theorem toQMat_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ) :
    toQMat (c • A) = c • toQMat A := rfl
theorem toQMat_mem_unitary {N : ℕ} {U : Matrix (Fin N → ZMod 2) (Fin N → ZMod 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) :
    toQMat U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := hU
private lemma two_pow_ne_zero (N : ℕ) : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private lemma real_pow_sub_one_ne_zero {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 1 ≤ N) :
    (a : ℂ) ^ N - 1 ≠ 0 := by
  have hgt : (1 : ℝ) < a ^ N := lt_of_lt_of_le (by simpa using ha) (pow_le_pow_right₀ ha.le hN)
  intro h0; have hre := congrArg Complex.re h0
  rw [Complex.sub_re, Complex.one_re, Complex.zero_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    at hre; linarith
private lemma unitary_mul_conj {d : Type*} [Fintype d] [DecidableEq d]
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) : U * Uᴴ = 1 ∧ Uᴴ * U = 1 :=
  ⟨by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU,
    by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU⟩
private lemma conj_mul_assoc {d : Type*} [Fintype d] (A B M : Matrix d d ℂ) :
    (A * B) * M * (A * B)ᴴ = A * (B * M * Bᴴ) * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
theorem linearMap_eq_of_pauliStringOp {N : ℕ} {Φ Ψ : QMat N →ₗ[ℂ] QMat N}
    (h : ∀ P : PauliString N, Φ (pauliStringOp P) = Ψ (pauliStringOp P)) : Φ = Ψ := by
  apply LinearMap.ext; intro X; conv_lhs => rw [pauli_basis_expansion X]
  conv_rhs => rw [pauli_basis_expansion X]
  simp only [map_smul, map_sum, h]
theorem sum_pauliOp {α : Type*} [AddCommMonoid α] (f : PauliOp → α) :
    ∑ p : PauliOp, f p = f .I + (f .X + (f .Y + f .Z)) := by
  rw [show (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} by ext p; cases p <;> simp,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

/-! ### 1. PTM / Liouville Representation, Superoperator Trace & Diagonality -/

/-- Pauli transfer matrix (PTM) entry $\widehat{\Phi}_{P,Q} = 2^{-N}\mathrm{Tr}(P\,\Phi[Q])$. -/
noncomputable def pauliTransferEntry {N : ℕ} (Φ : QMat N →ₗ[ℂ] QMat N) (P Q : PauliString N) : ℂ :=
  ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp P * Φ (pauliStringOp Q)).trace
theorem pauliTransferEntry_def {N : ℕ} (Φ : QMat N →ₗ[ℂ] QMat N) (P Q : PauliString N) :
    pauliTransferEntry Φ P Q =
      ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp P * Φ (pauliStringOp Q)).trace := by rfl

/-- Superoperator trace $\mathrm{Tr}(\Phi)$ on the $N$-qubit operator space. -/
noncomputable def superopTrace {N : ℕ} (Φ : QMat N →ₗ[ℂ] QMat N) : ℂ :=
  LinearMap.trace ℂ (QMat N) Φ
theorem superopTrace_def {N : ℕ} (Φ : QMat N →ₗ[ℂ] QMat N) :
    superopTrace Φ = LinearMap.trace ℂ (QMat N) Φ := by rfl
private lemma superopTrace_smul {N : ℕ} (c : ℂ) (Φ : QMat N →ₗ[ℂ] QMat N) :
    superopTrace (c • Φ) = c * superopTrace Φ := by
  rw [superopTrace_def, map_smul, smul_eq_mul, ← superopTrace_def]

private noncomputable def pauliBasis (N : ℕ) : Module.Basis (PauliString N) ℂ (QMat N) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliStringOp N) <| by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, card_pauliOp,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]; rfl
private lemma pauliBasis_repr {N : ℕ} (A : QMat N) (P : PauliString N) :
    (pauliBasis N).repr A P = ((2 : ℂ) ^ N)⁻¹ * (pauliStringOp P * A).trace := by
  have htr : (pauliStringOp P * A).trace =
      (pauliStringOp P * ∑ Q : PauliString N, (pauliBasis N).repr A Q • pauliBasis N Q).trace := by
    rw [(pauliBasis N).sum_repr A]
  rw [Matrix.mul_sum, Matrix.trace_sum] at htr
  simp_rw [show ∀ Q, pauliBasis N Q = pauliStringOp Q from fun Q ↦ by simp [pauliBasis],
    Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul, smul_eq_mul] at htr
  rw [Finset.sum_eq_single_of_mem P (Finset.mem_univ P) (fun Q _ hQP ↦ by simp [hQP.symm])] at htr
  simp only [↓reduceIte] at htr
  rw [htr, mul_comm ((pauliBasis N).repr A P), inv_mul_cancel_left₀ (two_pow_ne_zero N)]

/-- Superoperator trace equals the sum of diagonal PTM entries. -/
theorem superopTrace_eq_sum_pauliTransferEntry {N : ℕ} (Φ : QMat N →ₗ[ℂ] QMat N) :
    superopTrace Φ = ∑ P : PauliString N, pauliTransferEntry Φ P P := by
  rw [superopTrace_def, LinearMap.trace_eq_matrix_trace ℂ (pauliBasis N) Φ, Matrix.trace]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, pauliBasis_repr, pauliTransferEntry_def]
  simp [pauliBasis]

/-- Cyclicity of superoperator trace:
$\mathrm{Tr}(\Phi \circ \Psi) = \mathrm{Tr}(\Psi \circ \Phi)$. -/
theorem superopTrace_comp_comm {N : ℕ} (Φ Ψ : QMat N →ₗ[ℂ] QMat N) :
    superopTrace (Φ.comp Ψ) = superopTrace (Ψ.comp Φ) := by
  rw [superopTrace_def, superopTrace_def, LinearMap.trace_eq_matrix_trace ℂ (pauliBasis N),
    LinearMap.trace_eq_matrix_trace ℂ (pauliBasis N),
    LinearMap.toMatrix_comp (pauliBasis N) (pauliBasis N) (pauliBasis N),
    LinearMap.toMatrix_comp (pauliBasis N) (pauliBasis N) (pauliBasis N), Matrix.trace_mul_comm]

/-- Linear-map wrapper for `ClassicalShadowEnsemble.shadowChannel`. -/
noncomputable def shadowChannelLin {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι) :
    QMat N →ₗ[ℂ] QMat N where
  toFun := E.shadowChannel
  map_add' ρ σ := by
    simp only [ClassicalShadowEnsemble.shadowChannel_def, ClassicalShadowEnsemble.outcomeProb_def,
      map_add, Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c ρ := by
    simp only [RingHom.id_apply, ClassicalShadowEnsemble.shadowChannel_def,
      ClassicalShadowEnsemble.outcomeProb_def, map_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, mul_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun b _ ↦ smul_comm _ c _
@[simp, grind =]
theorem shadowChannelLin_apply {N : ℕ} {ι : Type*} (E : ClassicalShadowEnsemble N ι)
    (ρ : QMat N) : shadowChannelLin E ρ = E.shadowChannel ρ := by rfl

/-- PTM diagonality and spectral form of a Pauli-scrambled shadow channel (`main.tex:441-447`). -/
theorem pauliTransferEntry_shadowChannel_eq {N : ℕ} {ι : Type*}
    {E : ClassicalShadowEnsemble N ι} (hscr : E.IsPauliScrambled) :
    (∀ P Q : PauliString N,
      pauliTransferEntry (shadowChannelLin E) P Q = if P = Q then E.pauliWeight P else 0) ∧
    (∀ ρ : QMat N, E.shadowChannel ρ = ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N,
      (E.pauliWeight P * (ρ * pauliStringOp P).trace) • pauliStringOp P) := by
  refine ⟨fun P Q ↦ ?_, fun ρ ↦ E.shadowChannel_eq_pauli_sum hscr ρ⟩
  rw [pauliTransferEntry_def, shadowChannelLin_apply, Matrix.trace_mul_comm,
    E.trace_shadowChannel_mul_pauli hscr (pauliStringOp Q) P, trace_pauliStringOp_mul]
  by_cases hPQ : P = Q
  · subst hPQ; simp only [↓reduceIte]; field_simp [two_pow_ne_zero N]
  · simp [hPQ, Ne.symm hPQ]

/-- $4^N$ Pauli strings vs. $2^N$ supports under local Clifford scrambling (`main.tex:448`). -/
theorem card_pauliString_vs_pauliSupport (N : ℕ) {ι : Type*}
    {E : ClassicalShadowEnsemble N ι} (hloc : E.IsLocallyCliffordScrambled) :
    Fintype.card (PauliString N) = 4 ^ N ∧ Fintype.card (Finset (Fin N)) = 2 ^ N ∧
      ∀ P Q : PauliString N, pauliSupport P = pauliSupport Q → E.pauliWeight P = E.pauliWeight Q :=
  ⟨by rw [Fintype.card_fun, card_pauliOp, Fintype.card_fin],
    by rw [Fintype.card_finset, Fintype.card_fin],
    fun _ _ hsupp ↦ E.pauliWeight_eq_of_support_eq hloc hsupp⟩

/-! ### 2. Computational-Basis Measurement, Channel Twirl & Schur Projector Formula -/

/-- Computational-basis dephasing measurement superoperator $\widehat{\mathcal{M}}_z(X) =
\mathrm{diag}(X)$ (`main.tex:454`). -/
noncomputable def compBasisMeasMap (N : ℕ) : QMat N →ₗ[ℂ] QMat N where
  toFun X := Matrix.diagonal (Matrix.diag (X : QMat N))
  map_add' X Y := by ext i j; by_cases hij : i = j <;> simp [hij]
  map_smul' c X := by ext i j; by_cases hij : i = j <;> simp [hij]
@[simp, grind =]
theorem compBasisMeasMap_apply (N : ℕ) (X : QMat N) :
    compBasisMeasMap N X = Matrix.diagonal (Matrix.diag X) := by rfl

/-- Kraus expansion
$\widehat{\mathcal{M}}_z(X) = \sum_b |b\rangle\langle b| X |b\rangle\langle b|$. -/
theorem compBasisMeasMap_eq_sum_kraus (N : ℕ) :
    compBasisMeasMap N =
      ∑ b : Fin N → Fin 2, QuantumInformation.krausConjLinearMap (basisProj b) := by
  ext X i j
  simp only [compBasisMeasMap_apply, LinearMap.sum_apply, Matrix.sum_apply,
    QuantumInformation.krausConjLinearMap_apply, (basisProj_isHermitian _).eq,
    Matrix.diagonal_apply, Matrix.diag_apply]
  have hterm (b : Fin N → Fin 2) :
      (basisProj b * X * basisProj b) i j = if b = i ∧ b = j then X i j else 0 := by
    simp only [Matrix.mul_apply, basisProj_apply]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) (fun k _ hkb ↦ by simp [hkb.symm]),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ b) (fun x _ hxb ↦ by simp [hxb.symm])]
    by_cases hbi : b = i
    · subst hbi; by_cases hbj : b = j <;> simp [hbj]
    · simp [hbi]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun b _ hbi ↦ by simp [hbi])]
    simp
  · simp only [hij, ↓reduceIte]
    exact (Finset.sum_eq_zero fun b _ ↦ by
      by_cases hbi : b = i; · subst hbi; simp [hij]
      · simp [hbi]).symm

/-- Computational-basis measurement $\widehat{\mathcal{M}}_z$ is a quantum channel. -/
theorem isQuantumChannel_compBasisMeasMap (N : ℕ) :
    QuantumInformation.IsQuantumChannel (compBasisMeasMap N) := by
  refine QuantumInformation.isQuantumChannel_iff.mpr ⟨?_, fun X ↦ ?_⟩
  · rw [compBasisMeasMap_eq_sum_kraus]
    exact QuantumInformation.isCPMap_sum Finset.univ _ fun b _ ↦
      QuantumInformation.isCPMap_conj (basisProj b)
  · simp [compBasisMeasMap_apply, Matrix.trace, Matrix.diag_apply]

/-- Action of $\widehat{\mathcal{M}}_z$ on Pauli strings (`main.tex:454`). -/
theorem compBasisMeasMap_apply_pauliStringOp {N : ℕ} (P : PauliString N) :
    compBasisMeasMap N (pauliStringOp P) =
      if ∀ j : Fin N, P j = .I ∨ P j = .Z then pauliStringOp P else 0 := by
  split_ifs with hZ
  · ext x y; simp only [compBasisMeasMap_apply, Matrix.diagonal_apply, Matrix.diag_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]; obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      symm; rw [pauliStringOp_apply]; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rcases hZ j with hI | hZj
      · simp [hI, Matrix.one_apply_ne hj]
      · rw [hZj]; generalize ha : x j = a; generalize hb : y j = b; rw [ha, hb] at hj
        fin_cases a <;> fin_cases b <;> simp_all
  · push Not at hZ; obtain ⟨j, hjI, hjZ⟩ := hZ; ext x y
    simp only [compBasisMeasMap_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.zero_apply]
    split_ifs with hxy
    · rw [pauliStringOp_apply]; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      cases hPj : P j with
      | I => exact absurd hPj hjI | Z => exact absurd hPj hjZ | X => simp
      | Y => generalize x j = a; fin_cases a <;> simp
    · rfl

/-- Finite-ensemble channel twirl
$\mathcal{T}_S(\Phi) = |S|^{-1}\sum_{U \in S} \mathrm{Ad}_{U^\dagger} \circ \Phi \circ
\mathrm{Ad}_U$. -/
noncomputable def channelTwirl {N : ℕ} (S : Finset (QMat N)) (M : QMat N →ₗ[ℂ] QMat N) :
    QMat N →ₗ[ℂ] QMat N :=
  (S.card : ℂ)⁻¹ • ∑ U ∈ S,
    (QuantumInformation.krausConjLinearMap Uᴴ).comp
      (M.comp (QuantumInformation.krausConjLinearMap U))
theorem channelTwirl_def {N : ℕ} (S : Finset (QMat N)) (M : QMat N →ₗ[ℂ] QMat N) :
    channelTwirl S M = (S.card : ℂ)⁻¹ • ∑ U ∈ S,
      (QuantumInformation.krausConjLinearMap Uᴴ).comp
        (M.comp (QuantumInformation.krausConjLinearMap U)) := by rfl
@[simp, grind =]
theorem channelTwirl_apply {N : ℕ} (S : Finset (QMat N)) (M : QMat N →ₗ[ℂ] QMat N) (X : QMat N) :
    channelTwirl S M X = (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * M (U * X * Uᴴ) * U := by
  simp [channelTwirl_def, QuantumInformation.krausConjLinearMap_apply]

/-- Group-twirled noisy shadow measurement map (`main.tex:450-454`). -/
noncomputable def groupShadowMap {N : ℕ} (S : Finset (QMat N)) (Λ : QMat N →ₗ[ℂ] QMat N) :
    QMat N →ₗ[ℂ] QMat N :=
  channelTwirl S ((compBasisMeasMap N).comp Λ)
theorem groupShadowMap_def {N : ℕ} (S : Finset (QMat N)) (Λ : QMat N →ₗ[ℂ] QMat N) :
    groupShadowMap S Λ = channelTwirl S ((compBasisMeasMap N).comp Λ) := by rfl
@[simp, grind =]
theorem groupShadowMap_apply {N : ℕ} (S : Finset (QMat N)) (Λ : QMat N →ₗ[ℂ] QMat N) (X : QMat N) :
    groupShadowMap S Λ X =
      (S.card : ℂ)⁻¹ • ∑ U ∈ S, Uᴴ * compBasisMeasMap N (Λ (U * X * Uᴴ)) * U := by
  simp [groupShadowMap_def]

private lemma channelTwirl_sum {N : ℕ} {α : Type*} (S : Finset (QMat N)) (t : Finset α)
    (M : α → (QMat N →ₗ[ℂ] QMat N)) :
    channelTwirl S (∑ a ∈ t, M a) = ∑ a ∈ t, channelTwirl S (M a) := by
  classical
  induction t using Finset.induction_on with
  | empty => ext X i j; simp [channelTwirl_apply]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; ext X i j
    simp only [channelTwirl_apply, LinearMap.add_apply, Matrix.add_apply, Matrix.mul_add,
      Matrix.add_mul, Finset.sum_add_distrib, smul_add]

/-- Commutation invariance of superoperator trace under finite unitary channel twirling. -/
theorem superopTrace_channelTwirl_comp_of_comm {N : ℕ} {S : Finset (QMat N)}
    (hne : S.Nonempty) (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (M proj : QMat N →ₗ[ℂ] QMat N)
    (hproj : ∀ U ∈ S, ∀ X, proj (U * X * Uᴴ) = U * proj X * Uᴴ) :
    superopTrace ((channelTwirl S M).comp proj) = superopTrace (M.comp proj) := by
  have hterm (U : QMat N) (hUS : U ∈ S) :
      superopTrace (((QuantumInformation.krausConjLinearMap Uᴴ).comp
        (M.comp (QuantumInformation.krausConjLinearMap U))).comp proj) =
        superopTrace (M.comp proj) := by
    rcases unitary_mul_conj (hU U hUS) with ⟨hUU, _⟩
    have hinv : (QuantumInformation.krausConjLinearMap U).comp
        (QuantumInformation.krausConjLinearMap Uᴴ) = LinearMap.id := by
      ext X i j; simp only [LinearMap.comp_apply, QuantumInformation.krausConjLinearMap_apply,
        Matrix.conjTranspose_conjTranspose, LinearMap.id_apply]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
        Matrix.mul_one]
    calc superopTrace (((QuantumInformation.krausConjLinearMap Uᴴ).comp
            (M.comp (QuantumInformation.krausConjLinearMap U))).comp proj)
        = superopTrace ((QuantumInformation.krausConjLinearMap Uᴴ).comp
            ((M.comp proj).comp (QuantumInformation.krausConjLinearMap U))) := by
          congr 1; ext X i j; simp [hproj U hUS X, QuantumInformation.krausConjLinearMap_apply]
      _ = superopTrace (((M.comp proj).comp (QuantumInformation.krausConjLinearMap U)).comp
            (QuantumInformation.krausConjLinearMap Uᴴ)) := superopTrace_comp_comm _ _
      _ = superopTrace (M.comp proj) := by
        congr 1; rw [LinearMap.comp_assoc, hinv, LinearMap.comp_id]
  have hlin : (channelTwirl S M).comp proj = (S.card : ℂ)⁻¹ • ∑ U ∈ S,
      ((QuantumInformation.krausConjLinearMap Uᴴ).comp
        (M.comp (QuantumInformation.krausConjLinearMap U))).comp proj := by
    ext X i j; simp [channelTwirl_apply, QuantumInformation.krausConjLinearMap_apply]
  rw [hlin, superopTrace_def, map_smul, map_sum]
  change (S.card : ℂ)⁻¹ • ∑ U ∈ S,
    superopTrace (((QuantumInformation.krausConjLinearMap Uᴴ).comp
      (M.comp (QuantumInformation.krausConjLinearMap U))).comp proj) = superopTrace (M.comp proj)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_smul]

/-- Schur invariant-projector formula for group-twirled noisy shadow maps (`main.tex:452`). -/
theorem groupShadowMap_eq_sum_proj {N : ℕ} {R : Type*} [Fintype R]
    (S : Finset (QMat N)) (Λ : QMat N →ₗ[ℂ] QMat N) (proj : R → (QMat N →ₗ[ℂ] QMat N))
    (hne : S.Nonempty)
    (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    (hsum : ∑ r : R, proj r = LinearMap.id)
    (hcomm : ∀ r : R, ∀ U ∈ S, ∀ X, proj r (U * X * Uᴴ) = U * proj r X * Uᴴ)
    (hidem : ∀ r : R, (proj r).comp (proj r) = proj r)
    (htr_ne : ∀ r : R, superopTrace (proj r) ≠ 0)
    (hoff : ∀ r₁ r₂ : R, r₁ ≠ r₂ →
      channelTwirl S ((proj r₁).comp (((compBasisMeasMap N).comp Λ).comp (proj r₂))) = 0)
    (hschur : ∀ r : R, ∃ c : ℂ,
      channelTwirl S ((proj r).comp (((compBasisMeasMap N).comp Λ).comp (proj r))) =
        c • proj r) :
    groupShadowMap S Λ = ∑ r : R,
      (superopTrace (((compBasisMeasMap N).comp Λ).comp (proj r)) /
        superopTrace (proj r)) • proj r := by
  rw [groupShadowMap_def]; set M := (compBasisMeasMap N).comp Λ
  have hdecomp : M = ∑ r₁ : R, ∑ r₂ : R, (proj r₁).comp (M.comp (proj r₂)) := by
    calc M = LinearMap.id.comp (M.comp LinearMap.id) := by ext X i j; simp
      _ = (∑ r₁ : R, proj r₁).comp (M.comp (∑ r₂ : R, proj r₂)) := by rw [hsum]
      _ = ∑ r₁ : R, ∑ r₂ : R, (proj r₁).comp (M.comp (proj r₂)) := by
        ext X i j; simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, Matrix.sum_apply]
        rw [Finset.sum_comm]
  have hdiag : ∀ r : R,
      channelTwirl S ((proj r).comp (M.comp (proj r))) =
        (superopTrace (M.comp (proj r)) / superopTrace (proj r)) • proj r := by
    intro r
    obtain ⟨c, hc⟩ := hschur r
    have hpull :
        channelTwirl S ((proj r).comp (M.comp (proj r))) =
          (channelTwirl S ((proj r).comp M)).comp (proj r) := by
      apply LinearMap.ext; intro X
      simp only [channelTwirl_apply, LinearMap.comp_apply]
      congr 1; refine Finset.sum_congr rfl fun U hUS ↦ ?_
      rw [hcomm r U hUS X]
    have htr1 :
        superopTrace ((channelTwirl S ((proj r).comp M)).comp (proj r)) =
          superopTrace (M.comp (proj r)) := by
      rw [superopTrace_channelTwirl_comp_of_comm hne hU ((proj r).comp M) (proj r) (hcomm r),
        LinearMap.comp_assoc, superopTrace_comp_comm, LinearMap.comp_assoc, hidem r]
    have htr2 :
        superopTrace ((channelTwirl S ((proj r).comp M)).comp (proj r)) =
          c * superopTrace (proj r) := by
      rw [← hpull, hc, superopTrace_smul]
    have hc_eq : c = superopTrace (M.comp (proj r)) / superopTrace (proj r) :=
      eq_div_of_mul_eq (htr_ne r) (htr2.symm.trans htr1)
    rw [hc, hc_eq]
  conv_lhs => rw [hdecomp]
  rw [channelTwirl_sum]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [channelTwirl_sum, Finset.sum_eq_single_of_mem r₁ (Finset.mem_univ r₁)
    (fun r₂ _ hr₂ ↦ hoff r₁ r₂ hr₂.symm), hdiag r₁]

/-! ### 3. Symplectic Pauli Bridge, Subgroup Invariance & Clifford Transitivity -/

/-- Symplectic bit-pair encoding of a single-qubit Pauli operator. -/
def pauliOpToSymp : PauliOp → ZMod 2 × ZMod 2
  | .I => (0, 0) | .X => (1, 0) | .Z => (0, 1) | .Y => (1, 1)
/-- Single-qubit Pauli operator decoded from a symplectic bit pair. -/
def sympToPauliOp (u v : ZMod 2) : PauliOp :=
  if u = 0 then (if v = 0 then .I else .Z) else (if v = 0 then .X else .Y)
theorem pauliOpToSymp_sympToPauliOp (u v : ZMod 2) :
    pauliOpToSymp (sympToPauliOp u v) = (u, v) := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> decide
theorem pauliOpToSymp_ne_I_iff (p : PauliOp) :
    p ≠ .I ↔ (pauliOpToSymp p).1 ≠ 0 ∨ (pauliOpToSymp p).2 ≠ 0 := by
  cases p <;> simp [pauliOpToSymp]
theorem sympToPauliOp_ne_I_iff (u v : ZMod 2) :
    sympToPauliOp u v ≠ .I ↔ u ≠ 0 ∨ v ≠ 0 := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sympToPauliOp]

private lemma pauliMat_eq_pauliHermSingle (p : PauliOp) :
    pauliMat p = Matrix.pauliHermSingle (pauliOpToSymp p).1 (pauliOpToSymp p).2 := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hcast {A : Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (ZMod 2) (ZMod 2) ℂ}
      (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
      A = B := by
    ext (i : ZMod 2) (j : ZMod 2)
    rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;> assumption
  cases p <;> refine hcast ?_ ?_ ?_ ?_ <;>
    simp [pauliOpToSymp, Matrix.pauliHermSingle_zero_zero, Matrix.pauliHermSingle_one_zero,
      Matrix.pauliHermSingle_one_one, Matrix.pauliHermSingle_zero_one, zmod2_one_add_one, hv1]
theorem pauliStringOp_eq_toQMat_pauliHermOp {N : ℕ} (P : PauliString N) :
    pauliStringOp P = toQMat (Matrix.pauliHermOp (fun j ↦ (pauliOpToSymp (P j)).1)
      (fun j ↦ (pauliOpToSymp (P j)).2)) := by
  rw [pauliStringOp_def, toQMat, Matrix.pauliHermOp_def]
  congr 1; funext j; exact pauliMat_eq_pauliHermSingle (P j)
theorem pauliOpUnitary_conj_eq_pauliStringOp {N : ℕ} (R : PauliString N) (X : QMat N) :
    let a : Fin N → ZMod 2 := fun j ↦ (pauliOpToSymp (R j)).1
    let b : Fin N → ZMod 2 := fun j ↦ (pauliOpToSymp (R j)).2
    toQMat (Matrix.pauliOpUnitary a b).1 * X * (toQMat (Matrix.pauliOpUnitary a b).1)ᴴ =
      pauliStringOp R * X * pauliStringOp R := by
  intro a b
  have hIp (k : ℕ) : (Complex.I ^ k) * star (Complex.I ^ k) = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, star_mul', Complex.star_def, Complex.conj_I]
      calc Complex.I ^ k * Complex.I * ((starRingEnd ℂ) (Complex.I ^ k) * -Complex.I)
          = (Complex.I ^ k * (starRingEnd ℂ) (Complex.I ^ k)) * -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [← Complex.star_def, ih, Complex.I_mul_I]; norm_num
  have hH : pauliStringOp R =
      (Complex.I ^ (∑ j : Fin N, (a j * b j).val)) • toQMat (Matrix.pauliOpUnitary a b).1 := by
    rw [pauliStringOp_eq_toQMat_pauliHermOp, Matrix.pauliHermOp_eq_smul_pauliOp, toQMat_smul]; rfl
  conv_rhs => arg 2; rw [← pauliStringOp_conjTranspose R]
  rw [hH, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hIp, one_smul]
theorem channelTwirl_subgroupFinset_comm {N : ℕ}
    (G : Subgroup (Matrix.unitaryGroup (Fin N → ZMod 2) ℂ))
    (hG : (G : Set (Matrix.unitaryGroup (Fin N → ZMod 2) ℂ)).Finite)
    (M : QMat N →ₗ[ℂ] QMat N) {V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ} (hV : V ∈ G)
    (X : QMat N) :
    let S : Finset (QMat N) := Matrix.subgroupFinset G hG
    channelTwirl S M (toQMat V.1 * X * (toQMat V.1)ᴴ) =
      toQMat V.1 * channelTwirl S M X * (toQMat V.1)ᴴ := by
  intro S; set Vm : QMat N := toQMat V.1
  rcases unitary_mul_conj (toQMat_mem_unitary V.2) with ⟨hVV, hVV'⟩
  have hconj : Vmᴴ * channelTwirl S M (Vm * X * Vmᴴ) * Vm = channelTwirl S M X := by
    simp only [channelTwirl_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_bij (fun U _ ↦ U * Vm) ?_ ?_ ?_ ?_
    · intro U hU; obtain ⟨U', hU'G, hU'eq⟩ := (Matrix.mem_subgroupFinset G hG U).mp hU
      refine (Matrix.mem_subgroupFinset G hG _).mpr ⟨U' * V, mul_mem hU'G hV, ?_⟩
      change toQMat (U'.1 * V.1) = U * Vm; rw [toQMat_mul]; exact congrArg (· * Vm) hU'eq
    · intro U₁ _ U₂ _ h; have h' := congrArg (· * Vmᴴ) h
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one, Matrix.mul_one] at h'; exact h'
    · intro W hW; obtain ⟨W', hW'G, hW'eq⟩ := (Matrix.mem_subgroupFinset G hG W).mp hW
      refine ⟨toQMat (W' * V⁻¹).1,
        (Matrix.mem_subgroupFinset G hG _).mpr ⟨W' * V⁻¹, mul_mem hW'G (inv_mem hV), rfl⟩, ?_⟩
      change toQMat (W'.1 * (V⁻¹).1) * Vm = W
      rw [toQMat_mul, Matrix.coe_unitaryGroup_inv V, toQMat_conj, Matrix.mul_assoc, hVV',
        Matrix.mul_one]; exact hW'eq
    · intro U _; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  calc channelTwirl S M (Vm * X * Vmᴴ)
      = (Vm * Vmᴴ) * channelTwirl S M (Vm * X * Vmᴴ) * (Vm * Vmᴴ) := by
          rw [hVV, Matrix.one_mul, Matrix.mul_one]
    _ = Vm * (Vmᴴ * channelTwirl S M (Vm * X * Vmᴴ) * Vm) * Vmᴴ := by simp only [Matrix.mul_assoc]
    _ = Vm * channelTwirl S M X * Vmᴴ := by rw [hconj]
theorem pauli_diag_of_pauli_comm {N : ℕ} {T : QMat N →ₗ[ℂ] QMat N}
    (hP : ∀ (R : PauliString N) (X : QMat N),
      T (pauliStringOp R * X * pauliStringOp R) = pauliStringOp R * T X * pauliStringOp R)
    (Q : PauliString N) : T (pauliStringOp Q) = pauliTransferEntry T Q Q • pauliStringOp Q := by
  have htw : pauliTwirl T = T := by
    apply LinearMap.ext; intro X; rw [pauliTwirl_apply]
    have hterm (R : PauliString N) :
        pauliStringOp R * T (pauliStringOp R * X * pauliStringOp R) * pauliStringOp R = T X := by
      rw [hP R X, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.one_mul,
        Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_pauliOp,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ (pow_ne_zero N (by norm_num : (4 : ℂ) ≠ 0)), one_smul]
  conv_lhs => rw [← htw]
  rw [pauliTwirl_apply_pauliStringOp, pauliTransferEntry_def, Matrix.trace_mul_comm]
theorem pauliTransferEntry_diag_eq_of_conj {N : ℕ} {T : QMat N →ₗ[ℂ] QMat N}
    (hdiag : ∀ Q : PauliString N, T (pauliStringOp Q) = pauliTransferEntry T Q Q • pauliStringOp Q)
    {U : QMat N} (hU : ∀ X, T (U * X * Uᴴ) = U * T X * Uᴴ)
    {P Q : PauliString N} {s : ℂ} (hs : s ^ 2 = 1)
    (hconj : U * pauliStringOp P * Uᴴ = s • pauliStringOp Q) :
    pauliTransferEntry T Q Q = pauliTransferEntry T P P := by
  have h1 : T (s • pauliStringOp Q) = pauliTransferEntry T P P • (s • pauliStringOp Q) := by
    rw [← hconj, hU, hdiag P, Matrix.mul_smul, Matrix.smul_mul, hconj]
  rw [map_smul, hdiag Q, smul_smul, smul_smul] at h1
  have htr := congrArg (fun M ↦ (pauliStringOp Q * M).trace) h1
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul, ↓reduceIte,
    smul_eq_mul] at htr
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  exact mul_right_cancel₀ (mul_ne_zero hs0 (two_pow_ne_zero N)) (by linear_combination htr)
private lemma exists_localClifford_to_X_symp {N : ℕ} (a b : Fin N → ZMod 2) :
    ∃ (V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (s : ℂ),
      V ∈ Matrix.localCliffordGroup (Fin N) ∧ s ^ 2 = 1 ∧
      V.1 * Matrix.pauliHermOp a b * V.1ᴴ =
        s • Matrix.pauliHermOp (fun j ↦ if a j = 0 ∧ b j = 0 then 0 else 1) 0 := by
  have hstep : ∀ (t : Finset (Fin N)) (a b : Fin N → ZMod 2),
      ∃ (V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (s : ℂ),
        V ∈ Matrix.localCliffordGroup (Fin N) ∧ s ^ 2 = 1 ∧
        V.1 * Matrix.pauliHermOp a b * V.1ᴴ =
          s • Matrix.pauliHermOp
            (fun j ↦ if j ∈ t then (if a j = 0 ∧ b j = 0 then 0 else 1) else a j)
            (fun j ↦ if j ∈ t then 0 else b j) := by
    intro t; induction t using Finset.induction_on with
    | empty => intro a b; exact ⟨1, 1, one_mem _, one_pow 2, by simp⟩
    | @insert j t hjt ih =>
      intro a b
      have hsingle : ∃ (W : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (r : ℂ),
          W ∈ Matrix.localCliffordGroup (Fin N) ∧ r ^ 2 = 1 ∧
          W.1 * Matrix.pauliHermOp a b * W.1ᴴ =
            r • Matrix.pauliHermOp (Function.update a j (if a j = 0 ∧ b j = 0 then 0 else 1))
              (Function.update b j 0) := by
        rcases zmod2_cases (a j) with ha | ha <;> rcases zmod2_cases (b j) with hb | hb
        · refine ⟨1, 1, one_mem _, one_pow 2, ?_⟩
          simp only [ha, hb, and_self, ↓reduceIte, OneMemClass.coe_one, Matrix.one_mul,
            Matrix.conjTranspose_one, Matrix.mul_one, one_smul]
          congr 1 <;> (ext k; by_cases h : k = j <;> simp [h, ha, hb])
        · refine ⟨Matrix.hadamardGate j, (-1 : ℂ) ^ (a j * b j).val,
            Matrix.hadamardGate_mem_localCliffordGroup j, by simp [ha], ?_⟩
          rw [Matrix.hadamardGate_conj_pauliHermOp]; simp [ha, hb]
        · refine ⟨1, 1, one_mem _, one_pow 2, ?_⟩
          simp only [ha, hb, one_ne_zero, false_and, ↓reduceIte, OneMemClass.coe_one,
            Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, one_smul]
          congr 1 <;> (ext k; by_cases h : k = j <;> simp [h, ha, hb])
        · refine ⟨Matrix.phaseGate j, (-1 : ℂ) ^ (a j * b j).val,
            Matrix.phaseGate_mem_localCliffordGroup j, by rw [← pow_mul, mul_comm, pow_mul]; simp,
            ?_⟩
          rw [Matrix.phaseGate_conj_pauliHermOp]
          simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte, zmod2_one_add_one]
          congr 2; ext k; by_cases h : k = j <;> simp [h, ha]
      obtain ⟨W, r, hWG, hr, hW⟩ := hsingle; obtain ⟨V, s, hVG, hs, hV⟩ := ih _ _
      refine ⟨V * W, r * s, mul_mem hVG hWG, by rw [mul_pow, hr, hs, one_mul], ?_⟩
      rw [Submonoid.coe_mul, conj_mul_assoc, hW, Matrix.mul_smul, Matrix.smul_mul, hV, smul_smul]
      refine congrArg ((r * s) • ·) ?_; congr 1 <;>
        (funext k; by_cases hkj : k = j; · subst hkj; simp [hjt]
         · simp [hkj])
  obtain ⟨V, s, hVG, hs, hV⟩ := hstep Finset.univ a b
  exact ⟨V, s, hVG, hs, by
    rw [show (0 : Fin N → ZMod 2) = fun _ ↦ 0 from rfl]
    simpa only [Finset.mem_univ, ↓reduceIte] using hV⟩
theorem exists_localClifford_to_X {N : ℕ} (P : PauliString N) :
    ∃ (V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (s : ℂ),
      V ∈ Matrix.localCliffordGroup (Fin N) ∧ s ^ 2 = 1 ∧
      toQMat V.1 * pauliStringOp P * (toQMat V.1)ᴴ =
        s • pauliStringOp (fun j ↦ if P j = .I then .I else .X) := by
  obtain ⟨V, s, hVG, hs, hV⟩ := exists_localClifford_to_X_symp
    (fun j ↦ (pauliOpToSymp (P j)).1) (fun j ↦ (pauliOpToSymp (P j)).2)
  refine ⟨V, s, hVG, hs, ?_⟩
  rw [pauliStringOp_eq_toQMat_pauliHermOp P, pauliStringOp_eq_toQMat_pauliHermOp,
    ← toQMat_mul, ← toQMat_conj, ← toQMat_mul, hV, toQMat_smul]
  refine congrArg (s • toQMat ·) ?_; congr 1 <;> (funext j; cases P j <;> simp [pauliOpToSymp])
private lemma exists_clifford_swap_single_X {N : ℕ} (j₀ j₁ : Fin N) :
    ∃ (V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (s : ℂ),
      V ∈ Matrix.cliffordGroup (Fin N) ∧ s ^ 2 = 1 ∧
      V.1 * Matrix.pauliHermOp (Pi.single (M := fun _ : Fin N ↦ ZMod 2) j₀ 1) 0 * V.1ᴴ =
        s • Matrix.pauliHermOp (Pi.single (M := fun _ : Fin N ↦ ZMod 2) j₁ 1) 0 := by
  by_cases heq : j₀ = j₁
  · subst heq; exact ⟨1, 1, one_mem _, one_pow 2, by simp⟩
  · set e₀ : Fin N → ZMod 2 := Pi.single (M := fun _ : Fin N ↦ ZMod 2) j₀ 1
    obtain ⟨r₁, hr₁, hC₁⟩ := Matrix.cnotGate_conj_pauliHermOp heq e₀ 0
    set a₁ := Function.update e₀ j₁ (e₀ j₁ + e₀ j₀)
    obtain ⟨r₂, hr₂, hC₂⟩ := Matrix.cnotGate_conj_pauliHermOp (Ne.symm heq) a₁ 0
    refine ⟨Matrix.cnotGate (Ne.symm heq) * Matrix.cnotGate heq, r₁ * r₂,
      mul_mem (Matrix.cnotGate_mem_cliffordGroup (Ne.symm heq))
        (Matrix.cnotGate_mem_cliffordGroup heq), by rw [mul_pow, hr₁, hr₂, one_mul], ?_⟩
    rw [Submonoid.coe_mul, conj_mul_assoc, hC₁, Matrix.mul_smul, Matrix.smul_mul]
    rw [show Function.update (0 : Fin N → ZMod 2) j₀ ((0 : Fin N → ZMod 2) j₀ +
        (0 : Fin N → ZMod 2) j₁) = 0 by ext k; by_cases h : k = j₀ <;> simp [h]]
    rw [hC₂, smul_smul]; refine congrArg ((r₁ * r₂) • ·) ?_; congr 1
    · funext k; by_cases hk0 : k = j₀
      · subst hk0; simp [a₁, e₀, heq, Ne.symm heq, zmod2_one_add_one]
      · by_cases hk1 : k = j₁
        · subst hk1; simp [a₁, e₀, heq, Ne.symm heq]
        · simp [a₁, e₀, hk0, hk1]
    · funext k; simp
private lemma exists_clifford_to_single_X {N : ℕ} (hN : 1 ≤ N) {P : PauliString N}
    (hP : P ≠ fun _ ↦ .I) :
    ∃ (V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (s : ℂ),
      V ∈ Matrix.cliffordGroup (Fin N) ∧ s ^ 2 = 1 ∧
      toQMat V.1 * pauliStringOp P * (toQMat V.1)ᴴ =
        s • toQMat (Matrix.pauliHermOp
          (Pi.single (M := fun _ : Fin N ↦ ZMod 2) (⟨0, hN⟩ : Fin N) 1) 0) := by
  obtain ⟨V₁, s₁, hV₁G, hs₁, hV₁⟩ := exists_localClifford_to_X_symp
    (fun j ↦ (pauliOpToSymp (P j)).1) (fun j ↦ (pauliOpToSymp (P j)).2)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, P j₀ ≠ .I := by
    by_contra hall; push Not at hall; exact hP (funext hall)
  set a₀ : Fin N → ZMod 2 := fun j ↦
    if (pauliOpToSymp (P j)).1 = 0 ∧ (pauliOpToSymp (P j)).2 = 0 then 0 else 1
  have ha₀ : a₀ j₀ = 1 := by cases hPj : P j₀ <;> simp_all [a₀, pauliOpToSymp]
  have hclear : ∀ (t : Finset (Fin N)) (a : Fin N → ZMod 2), j₀ ∉ t → a j₀ = 1 →
      ∃ (W : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (r : ℂ),
        W ∈ Matrix.cliffordGroup (Fin N) ∧ r ^ 2 = 1 ∧
        W.1 * Matrix.pauliHermOp a 0 * W.1ᴴ =
          r • Matrix.pauliHermOp (fun j ↦ if j ∈ t then 0 else a j) 0 := by
    intro t; induction t using Finset.induction_on with
    | empty => intro a _ _; exact ⟨1, 1, one_mem _, one_pow 2, by simp⟩
    | @insert k t hkt ih =>
      intro a hj₀ins haj₀; have hjk : j₀ ≠ k := fun h ↦ hj₀ins (h ▸ Finset.mem_insert_self j₀ t)
      have hstep : ∃ (C : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ) (r₁ : ℂ),
          C ∈ Matrix.cliffordGroup (Fin N) ∧ r₁ ^ 2 = 1 ∧
          C.1 * Matrix.pauliHermOp a 0 * C.1ᴴ =
            r₁ • Matrix.pauliHermOp (Function.update a k 0) 0 := by
        rcases zmod2_cases (a k) with hak | hak
        · refine ⟨1, 1, one_mem _, one_pow 2, ?_⟩
          simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
            one_smul]
          congr 1; ext j; by_cases h : j = k <;> simp [h, hak]
        · obtain ⟨r₁, hr₁, hC⟩ := Matrix.cnotGate_conj_pauliHermOp hjk a 0
          refine ⟨Matrix.cnotGate hjk, r₁, Matrix.cnotGate_mem_cliffordGroup hjk, hr₁, ?_⟩
          rw [hC]; simp [hak, haj₀, zmod2_one_add_one]
      obtain ⟨C, r₁, hCG, hr₁, hC⟩ := hstep
      obtain ⟨W, r₂, hWG, hr₂, hW⟩ := ih (Function.update a k 0)
        (fun h ↦ hj₀ins (Finset.mem_insert_of_mem h)) (by rw [Function.update_of_ne hjk, haj₀])
      refine ⟨W * C, r₁ * r₂, mul_mem hWG hCG, by rw [mul_pow, hr₁, hr₂, one_mul], ?_⟩
      rw [Submonoid.coe_mul, conj_mul_assoc, hC, Matrix.mul_smul, Matrix.smul_mul, hW, smul_smul]
      refine congrArg ((r₁ * r₂) • ·) ?_; congr 1; funext j; by_cases hjk' : j = k
      · subst hjk'; simp [hkt]
      · simp [hjk']
  obtain ⟨V₂, s₂, hV₂G, hs₂, hV₂⟩ := hclear (Finset.univ.erase j₀) a₀ (Finset.notMem_erase j₀ _) ha₀
  rw [show (fun j ↦ if j ∈ Finset.univ.erase j₀ then (0 : ZMod 2) else a₀ j) =
      Pi.single (M := fun _ : Fin N ↦ ZMod 2) j₀ 1 from funext fun j ↦ by
        by_cases h : j = j₀; · subst h; simp [ha₀]
        · simp [h]] at hV₂
  obtain ⟨V₃, s₃, hV₃G, hs₃, hV₃⟩ := exists_clifford_swap_single_X j₀ ⟨0, hN⟩
  refine ⟨V₃ * (V₂ * V₁), s₁ * s₂ * s₃,
    mul_mem hV₃G (mul_mem hV₂G (Matrix.localCliffordGroup_le_cliffordGroup hV₁G)),
    by rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]; norm_num, ?_⟩
  rw [pauliStringOp_eq_toQMat_pauliHermOp P, ← toQMat_mul, ← toQMat_conj, ← toQMat_mul,
    ← toQMat_smul]
  congr 1; rw [Submonoid.coe_mul, conj_mul_assoc, Submonoid.coe_mul, conj_mul_assoc, hV₁,
    Matrix.mul_smul, Matrix.smul_mul, hV₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hV₃, smul_smul, smul_smul]

/-! ### 4. Global Clifford & Arbitrary Unitary 2-Design Noisy Shadow Maps -/

/-- Trivial-sector projector $\Pi_0(X) = \frac{\mathrm{Tr}(X)}{2^N} I$ (`main.tex:463-465`). -/
noncomputable def trivProjN (N : ℕ) : QMat N →ₗ[ℂ] QMat N where
  toFun X := (X.trace / (2 : ℂ) ^ N) • 1
  map_add' X Y := by rw [Matrix.trace_add, add_div, add_smul]
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, smul_smul]
@[simp, grind =]
theorem trivProjN_apply (N : ℕ) (X : QMat N) : trivProjN N X = (X.trace / (2 : ℂ) ^ N) • 1 := by rfl

/-- Adjoint (traceless) sector projector $\Pi_{\mathrm{adj}} = \mathrm{id} - \Pi_0$. -/
noncomputable def adjProjN (N : ℕ) : QMat N →ₗ[ℂ] QMat N := LinearMap.id - trivProjN N
theorem adjProjN_def (N : ℕ) : adjProjN N = LinearMap.id - trivProjN N := by rfl
@[simp, grind =]
theorem adjProjN_apply (N : ℕ) (X : QMat N) :
    adjProjN N X = X - (X.trace / (2 : ℂ) ^ N) • 1 := by rfl

theorem trivProjN_apply_pauliStringOp {N : ℕ} (P : PauliString N) :
    trivProjN N (pauliStringOp P) = if P = fun _ ↦ .I then pauliStringOp P else 0 := by
  rw [trivProjN_apply, trace_pauliStringOp]; split_ifs with hP
  · subst hP; rw [div_self (two_pow_ne_zero N), one_smul, pauliStringOp_id]
  · simp
theorem adjProjN_apply_pauliStringOp {N : ℕ} (P : PauliString N) :
    adjProjN N (pauliStringOp P) = if P = fun _ ↦ .I then 0 else pauliStringOp P := by
  rw [adjProjN_def, LinearMap.sub_apply, LinearMap.id_apply, trivProjN_apply_pauliStringOp]
  split_ifs <;> simp
private lemma trivProjN_unitary_comm {N : ℕ} {U : QMat N}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (X : QMat N) :
    trivProjN N (U * X * Uᴴ) = U * trivProjN N X * Uᴴ := by
  rcases unitary_mul_conj hU with ⟨hUU, hUU'⟩
  have htr : (U * X * Uᴴ).trace = X.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  simp only [trivProjN_apply, htr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
private lemma adjProjN_unitary_comm {N : ℕ} {U : QMat N}
    (hU : U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ) (X : QMat N) :
    adjProjN N (U * X * Uᴴ) = U * adjProjN N X * Uᴴ := by
  have h := trivProjN_unitary_comm hU X
  simp only [adjProjN_apply, trivProjN_apply] at h ⊢; rw [Matrix.mul_sub, Matrix.sub_mul, h]
private lemma eq_triv_add_adj_of_clifford_comm {N : ℕ} (hN : 1 ≤ N) {T : QMat N →ₗ[ℂ] QMat N}
    (hT : ∀ V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ, V ∈ Matrix.cliffordGroup (Fin N) → ∀ X,
      T (toQMat V.1 * X * (toQMat V.1)ᴴ) = toQMat V.1 * T X * (toQMat V.1)ᴴ) :
    T = superopTrace (T.comp (trivProjN N)) • trivProjN N +
      (superopTrace (T.comp (adjProjN N)) / ((4 : ℂ) ^ N - 1)) • adjProjN N := by
  have hdiag := pauli_diag_of_pauli_comm (T := T) fun R X ↦ by
    rw [← pauliOpUnitary_conj_eq_pauliStringOp R X, ← pauliOpUnitary_conj_eq_pauliStringOp R (T X)]
    exact hT _ (Matrix.pauliOpUnitary_mem_cliffordGroup _ _) X
  set P₀ : PauliString N := fun j ↦ if j = ⟨0, hN⟩ then .X else .I
  have hP₀ : pauliStringOp P₀ = toQMat (Matrix.pauliHermOp
      (Pi.single (M := fun _ : Fin N ↦ ZMod 2) (⟨0, hN⟩ : Fin N) 1) 0) := by
    rw [pauliStringOp_eq_toQMat_pauliHermOp]; congr 2 <;>
      (funext j; by_cases hj : j = ⟨0, hN⟩ <;> simp [P₀, hj, pauliOpToSymp])
  have hconst (P : PauliString N) (hP : P ≠ fun _ ↦ .I) :
      pauliTransferEntry T P P = pauliTransferEntry T P₀ P₀ := by
    obtain ⟨V, s, hVG, hs, hV⟩ := exists_clifford_to_single_X hN hP
    rw [← hP₀] at hV; exact (pauliTransferEntry_diag_eq_of_conj hdiag (hT V hVG) hs hV).symm
  have htr0 : superopTrace (T.comp (trivProjN N)) =
      pauliTransferEntry T (fun _ ↦ .I) (fun _ ↦ .I) := by
    rw [superopTrace_eq_sum_pauliTransferEntry, Finset.sum_eq_single_of_mem
      (fun _ : Fin N ↦ PauliOp.I) (Finset.mem_univ _)]
    · rw [pauliTransferEntry_def, LinearMap.comp_apply, trivProjN_apply_pauliStringOp]
      simp [pauliTransferEntry_def]
    · intro P _ hP; rw [pauliTransferEntry_def, LinearMap.comp_apply, trivProjN_apply_pauliStringOp]
      simp [hP]
  have htr1 : superopTrace (T.comp (adjProjN N)) =
      ((4 : ℂ) ^ N - 1) * pauliTransferEntry T P₀ P₀ := by
    rw [superopTrace_eq_sum_pauliTransferEntry]
    have hterm (P : PauliString N) : pauliTransferEntry (T.comp (adjProjN N)) P P =
        ((1 : ℂ) - if P = fun _ ↦ .I then 1 else 0) * pauliTransferEntry T P₀ P₀ := by
      rw [pauliTransferEntry_def, LinearMap.comp_apply, adjProjN_apply_pauliStringOp]
      by_cases hP : P = fun _ ↦ .I
      · simp [hP]
      · simp only [hP, ↓reduceIte, sub_zero, one_mul, ← pauliTransferEntry_def, hconst P hP]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, card_pauliOp, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat, Finset.sum_ite_eq']; simp
  have h4ne : (4 : ℂ) ^ N - 1 ≠ 0 := by
    simpa using real_pow_sub_one_ne_zero (a := 4) (by norm_num) hN
  refine linearMap_eq_of_pauliStringOp fun P ↦ ?_
  rw [hdiag P, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    trivProjN_apply_pauliStringOp, adjProjN_apply_pauliStringOp, htr0, htr1,
    mul_div_cancel_left₀ _ h4ne]
  split_ifs with hP
  · subst hP; simp
  · simp [hconst P hP]
private lemma superopTrace_compBasisMeas_comp_trivProjN {N : ℕ} {Λ : QMat N →ₗ[ℂ] QMat N}
    (hTP : ∀ X, (Λ X).trace = X.trace) :
    superopTrace (((compBasisMeasMap N).comp Λ).comp (trivProjN N)) = 1 := by
  rw [superopTrace_eq_sum_pauliTransferEntry,
    Finset.sum_eq_single_of_mem (fun _ : Fin N ↦ PauliOp.I) (Finset.mem_univ _)]
  · rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply,
      trivProjN_apply_pauliStringOp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, pauliStringOp_id,
      Matrix.one_mul, (isQuantumChannel_compBasisMeasMap N).trace_eq, hTP 1, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (two_pow_ne_zero N)
  · intro P _ hP
    rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply,
      trivProjN_apply_pauliStringOp, ite_eq_right_iff.mpr fun h ↦ absurd h hP, map_zero, map_zero,
      Matrix.mul_zero, Matrix.trace_zero, mul_zero]
theorem shadowMap_eq_proj_of_clifford_comm {N : ℕ} (hN : 1 ≤ N) {S : Finset (QMat N)}
    (hne : S.Nonempty) (hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ)
    {Λ : QMat N →ₗ[ℂ] QMat N} (hTP : ∀ X, (Λ X).trace = X.trace)
    (hcomm : ∀ V : Matrix.unitaryGroup (Fin N → ZMod 2) ℂ, V ∈ Matrix.cliffordGroup (Fin N) → ∀ X,
      groupShadowMap S Λ (toQMat V.1 * X * (toQMat V.1)ᴴ) =
        toQMat V.1 * groupShadowMap S Λ X * (toQMat V.1)ᴴ) :
    groupShadowMap S Λ = trivProjN N +
      (superopTrace (((compBasisMeasMap N).comp Λ).comp (adjProjN N)) /
        ((4 : ℂ) ^ N - 1)) • adjProjN N := by
  have heq := eq_triv_add_adj_of_clifford_comm hN hcomm
  have htr0 : superopTrace ((groupShadowMap S Λ).comp (trivProjN N)) = 1 := by
    rw [groupShadowMap_def,
      superopTrace_channelTwirl_comp_of_comm hne hU _ _ (fun U h ↦ trivProjN_unitary_comm (hU U h)),
      superopTrace_compBasisMeas_comp_trivProjN hTP]
  have htr1 : superopTrace ((groupShadowMap S Λ).comp (adjProjN N)) =
      superopTrace (((compBasisMeasMap N).comp Λ).comp (adjProjN N)) := by
    rw [groupShadowMap_def]
    exact superopTrace_channelTwirl_comp_of_comm hne hU _ _
      (fun U hUS ↦ adjProjN_unitary_comm (hU U hUS))
  rw [htr0, one_smul, htr1] at heq; exact heq

/-- Unconditional global Clifford noisy shadow map decomposition (`main.tex:465`). -/
theorem cliffordShadowMap_eq_proj {N : ℕ} (hN : 1 ≤ N) {Λ : QMat N →ₗ[ℂ] QMat N}
    (hTP : ∀ X, (Λ X).trace = X.trace) :
    groupShadowMap (Matrix.cliffordFinset (Fin N)) Λ =
      trivProjN N +
        (superopTrace (((compBasisMeasMap N).comp Λ).comp (adjProjN N)) /
          ((4 : ℂ) ^ N - 1)) • adjProjN N := by
  let S : Finset (QMat N) := Matrix.cliffordFinset (Fin N); change groupShadowMap S Λ = _
  have hSdef : S = Matrix.subgroupFinset (Matrix.cliffordGroup (Fin N))
      Matrix.cliffordGroup_finite := Matrix.cliffordFinset_def (Fin N)
  exact shadowMap_eq_proj_of_clifford_comm (S := S) hN
    (by rw [hSdef]; exact Matrix.subgroupFinset_nonempty _ _)
    (fun U hU ↦ by rw [hSdef] at hU; exact Matrix.mem_unitaryGroup_of_mem_subgroupFinset hU)
    hTP fun V hV X ↦ by
      rw [groupShadowMap_def, hSdef]
      exact channelTwirl_subgroupFinset_comm _ _ _ hV X

/-- Global Clifford noisy shadow map action on any operator $P$ (`main.tex:198`). -/
theorem cliffordShadowMap_apply_pauli {N : ℕ} (hN : 1 ≤ N) {Λ : QMat N →ₗ[ℂ] QMat N}
    (hTP : ∀ X, (Λ X).trace = X.trace) (P : QMat N) :
    let f := superopTrace (((compBasisMeasMap N).comp Λ).comp (adjProjN N)) / ((4 : ℂ) ^ N - 1)
    groupShadowMap (Matrix.cliffordFinset (Fin N)) Λ P =
      f • P + (((1 - f) / (2 : ℂ) ^ N) * P.trace) • 1 := by
  intro f; rw [cliffordShadowMap_eq_proj hN hTP, LinearMap.add_apply, LinearMap.smul_apply,
    trivProjN_apply, adjProjN_apply, smul_sub, smul_smul]
  have h1 : (P.trace / (2 : ℂ) ^ N) • (1 : QMat N) +
      (f • P - (f * (P.trace / (2 : ℂ) ^ N)) • 1) =
      f • P + ((P.trace / (2 : ℂ) ^ N - f * (P.trace / (2 : ℂ) ^ N)) • 1) := by rw [sub_smul]; abel
  rw [h1]; congr 2; ring

/-- Noiseless global Clifford eigenvalue $f = (2^N + 1)^{-1}$ (`main.tex:467`). -/
theorem cliffordShadowMap_noiseless_f {N : ℕ} (hN : 1 ≤ N) :
    superopTrace (((compBasisMeasMap N).comp LinearMap.id).comp (adjProjN N)) /
      ((4 : ℂ) ^ N - 1) = ((2 : ℂ) ^ N + 1)⁻¹ := by
  have hnum : superopTrace (((compBasisMeasMap N).comp LinearMap.id).comp (adjProjN N)) =
      (2 : ℂ) ^ N - 1 := by
    rw [superopTrace_eq_sum_pauliTransferEntry]
    have hterm (P : PauliString N) :
        pauliTransferEntry (((compBasisMeasMap N).comp LinearMap.id).comp (adjProjN N)) P P =
          (if ∀ j : Fin N, P j = .I ∨ P j = .Z then (1 : ℂ) else 0) -
            (if P = fun _ ↦ .I then (1 : ℂ) else 0) := by
      rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        adjProjN_apply_pauliStringOp]
      by_cases hP : P = fun _ ↦ .I; · subst hP; simp
      · simp only [hP, ↓reduceIte, sub_zero, compBasisMeasMap_apply_pauliStringOp]
        split_ifs with hZ
        · rw [trace_pauliStringOp_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            inv_mul_cancel₀ (two_pow_ne_zero N)]
        · simp
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]; congr 1
    rw [Finset.sum_boole, show (Finset.univ.filter fun P : PauliString N ↦
        ∀ j : Fin N, P j = .I ∨ P j = .Z) = Fintype.piFinset fun _ : Fin N ↦
        ({PauliOp.I, PauliOp.Z} : Finset PauliOp) by ext P; simp, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show ({PauliOp.I, PauliOp.Z} : Finset PauliOp).card = 2 by decide,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hnum, show (4 : ℂ) ^ N - 1 = ((2 : ℂ) ^ N - 1) * ((2 : ℂ) ^ N + 1) by
    rw [show (4 : ℂ) ^ N = (2 : ℂ) ^ N * (2 : ℂ) ^ N by rw [← mul_pow]; norm_num]; ring,
    div_eq_mul_inv, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by simpa using real_pow_sub_one_ne_zero (a := 2) (by norm_num) hN), one_mul]

/-- Unconditional $N = 1$, $R = \mathrm{Bool}$ non-vacuity witness instantiating
`groupShadowMap_eq_sum_proj` on `trivProjN 1`, `adjProjN 1`, `Finset.image toQMat
(Matrix.cliffordFinset (Fin 1))`, and a non-identity single-qubit depolarizing channel. -/
theorem groupShadowMap_eq_sum_proj_witness :
    let S : Finset (QMat 1) := Finset.image toQMat (Matrix.cliffordFinset (Fin 1))
    let proj : Bool → (QMat 1 →ₗ[ℂ] QMat 1) := fun b ↦ if b then trivProjN 1 else adjProjN 1
    let Λ : QMat 1 →ₗ[ℂ] QMat 1 :=
      stochasticPauliChannel (fun P : PauliString 1 ↦ if P 0 = .I then 5 / 8 else 1 / 8)
    QuantumInformation.IsQuantumChannel Λ ∧ Λ ≠ LinearMap.id ∧
      S.Nonempty ∧
      (∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin 1 → Fin 2) ℂ) ∧
      (∑ b : Bool, proj b = LinearMap.id) ∧
      (∀ b : Bool, ∀ U ∈ S, ∀ X, proj b (U * X * Uᴴ) = U * proj b X * Uᴴ) ∧
      (∀ b : Bool, (proj b).comp (proj b) = proj b) ∧
      (∀ b : Bool, superopTrace (proj b) ≠ 0) ∧
      (∀ b₁ b₂ : Bool, b₁ ≠ b₂ →
        channelTwirl S ((proj b₁).comp (((compBasisMeasMap 1).comp Λ).comp (proj b₂))) = 0) ∧
      (∀ b : Bool, ∃ c : ℂ,
        channelTwirl S ((proj b).comp (((compBasisMeasMap 1).comp Λ).comp (proj b))) =
          c • proj b) ∧
      groupShadowMap S Λ =
        ∑ b : Bool,
          (superopTrace (((compBasisMeasMap 1).comp Λ).comp (proj b)) /
            superopTrace (proj b)) • proj b ∧
      groupShadowMap S Λ = trivProjN 1 + (1 / 6 : ℂ) • adjProjN 1 := by
  intro S proj Λ
  have hS : S = Matrix.cliffordFinset (Fin 1) := by
    refine Finset.ext fun M ↦ ⟨fun hM ↦ ?_, fun hM ↦ Finset.mem_image.mpr ⟨M, hM, rfl⟩⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hM
    exact hA
  have hp_nonneg : ∀ P : PauliString 1,
      0 ≤ (fun P : PauliString 1 ↦ if P 0 = .I then (5 / 8 : ℝ) else 1 / 8) P := fun P ↦ by
    dsimp only; split_ifs <;> norm_num
  have hp_sum : ∑ P : PauliString 1,
      (fun P : PauliString 1 ↦ if P 0 = .I then (5 / 8 : ℝ) else 1 / 8) P = 1 := by
    rw [show (∑ P : PauliString 1, if P 0 = .I then (5 / 8 : ℝ) else 1 / 8) =
        ∑ p : PauliOp, if p = .I then (5 / 8 : ℝ) else 1 / 8 from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) PauliOp) _ _ (fun _ ↦ rfl)]
    rw [sum_pauliOp]; norm_num
  have hchan : QuantumInformation.IsQuantumChannel Λ :=
    isQuantumChannel_stochasticPauliChannel hp_nonneg hp_sum
  have hΛ_pauli (P : PauliString 1) :
      Λ (pauliStringOp P) = (if P 0 = .I then (1 : ℂ) else 1 / 2) • pauliStringOp P := by
    dsimp [Λ]; rw [stochasticPauliChannel_apply hp_nonneg]
    simp_rw [pauliStringOp_conj_pauliStringOp, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [show (∑ A : PauliString 1,
          (((if A 0 = .I then (5 / 8 : ℝ) else 1 / 8 : ℝ) : ℂ) * (pauliCommSign A P : ℂ))) =
        ∑ a : PauliOp, (if a = .I then (5 / 8 : ℂ) else 1 / 8) *
          (if a = .I ∨ P 0 = .I ∨ a = P 0 then (1 : ℂ) else -1) from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) PauliOp) _ _ fun A ↦ by
        simp only [Equiv.funUnique_apply, pauliCommSign_def, Fin.prod_univ_one, Fin.isValue,
          Fin.default_eq_zero]
        split_ifs <;> norm_num]
    rw [sum_pauliOp]; cases P 0 <;> simp <;> norm_num
  have hnot_id : Λ ≠ LinearMap.id := by
    intro hid
    have hz := congrArg (fun f ↦
      (pauliStringOp (fun _ : Fin 1 ↦ .Z) * f (pauliStringOp (fun _ ↦ .Z))).trace) hid
    rw [hΛ_pauli] at hz
    simp only [LinearMap.id_apply, Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul,
      ↓reduceIte, smul_eq_mul, reduceCtorEq] at hz
    norm_num at hz
  have hne : S.Nonempty := by
    rw [hS, Matrix.cliffordFinset_def]; exact Matrix.subgroupFinset_nonempty _ _
  have hU : ∀ U ∈ S, U ∈ Matrix.unitaryGroup (Fin 1 → Fin 2) ℂ := fun U hUS ↦ by
    rw [hS, Matrix.cliffordFinset_def] at hUS
    exact Matrix.mem_unitaryGroup_of_mem_subgroupFinset hUS
  have hsum : ∑ b : Bool, proj b = LinearMap.id := by
    rw [Fintype.sum_bool]
    ext X i j; simp [proj, trivProjN_apply, adjProjN_apply]
  have hcomm : ∀ b : Bool, ∀ U ∈ S, ∀ X, proj b (U * X * Uᴴ) = U * proj b X * Uᴴ :=
    fun b U hUS X ↦ by
      cases b
      · exact adjProjN_unitary_comm (hU U hUS) X
      · exact trivProjN_unitary_comm (hU U hUS) X
  have hidem : ∀ b : Bool, (proj b).comp (proj b) = proj b := fun b ↦ by
    cases b <;> refine linearMap_eq_of_pauliStringOp fun P ↦ ?_
    · simp only [proj, Bool.false_eq_true, ↓reduceIte, LinearMap.comp_apply,
        adjProjN_apply_pauliStringOp]
      split_ifs with hP
      · simp
      · simp only [adjProjN_apply_pauliStringOp, hP, ↓reduceIte]
    · simp only [proj, ↓reduceIte, LinearMap.comp_apply, trivProjN_apply_pauliStringOp]
      split_ifs with hP
      · simp only [trivProjN_apply_pauliStringOp, hP, ↓reduceIte]
      · simp
  have htr_triv : superopTrace (trivProjN 1) = 1 := by
    rw [superopTrace_eq_sum_pauliTransferEntry]
    have hterm (P : PauliString 1) :
        pauliTransferEntry (trivProjN 1) P P = if P 0 = .I then 1 else 0 := by
      rw [pauliTransferEntry_def, trivProjN_apply_pauliStringOp]
      by_cases hP : P = fun _ ↦ .I
      · subst hP; simp
      · have hP0 : P 0 ≠ .I := fun h0 ↦ hP (funext fun j ↦ by fin_cases j; exact h0)
        simp [hP, hP0]
    simp_rw [hterm]
    rw [show (∑ P : PauliString 1, if P 0 = .I then (1 : ℂ) else 0) =
        ∑ p : PauliOp, if p = .I then (1 : ℂ) else 0 from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) PauliOp) _ _ fun _ ↦ rfl]
    rw [sum_pauliOp]; simp
  have htr_adj : superopTrace (adjProjN 1) = 3 := by
    rw [superopTrace_eq_sum_pauliTransferEntry]
    have hterm (P : PauliString 1) :
        pauliTransferEntry (adjProjN 1) P P = if P 0 = .I then 0 else 1 := by
      rw [pauliTransferEntry_def, adjProjN_apply_pauliStringOp]
      by_cases hP : P = fun _ ↦ .I
      · subst hP; simp
      · have hP0 : P 0 ≠ .I := fun h0 ↦ hP (funext fun j ↦ by fin_cases j; exact h0)
        simp [hP, hP0]
    simp_rw [hterm]
    rw [show (∑ P : PauliString 1, if P 0 = .I then (0 : ℂ) else 1) =
        ∑ p : PauliOp, if p = .I then (0 : ℂ) else 1 from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) PauliOp) _ _ fun _ ↦ rfl]
    rw [sum_pauliOp]; simp; norm_num
  have htr_ne : ∀ b : Bool, superopTrace (proj b) ≠ 0 := fun b ↦ by
    cases b <;> dsimp [proj]
    · rw [htr_adj]; norm_num
    · rw [htr_triv]; norm_num
  have h01 : (trivProjN 1).comp (adjProjN 1) = 0 := by
    refine linearMap_eq_of_pauliStringOp fun P ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, adjProjN_apply_pauliStringOp]
    split_ifs with hP
    · simp
    · simp only [trivProjN_apply_pauliStringOp, hP, ↓reduceIte]
  have h02 : (adjProjN 1).comp (trivProjN 1) = 0 := by
    refine linearMap_eq_of_pauliStringOp fun P ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, trivProjN_apply_pauliStringOp]
    split_ifs with hP
    · simp only [adjProjN_apply_pauliStringOp, hP, ↓reduceIte]
    · simp
  have hcliff_twirl (Φ : QMat 1 →ₗ[ℂ] QMat 1) :
      channelTwirl S Φ =
        superopTrace (Φ.comp (trivProjN 1)) • trivProjN 1 +
          (superopTrace (Φ.comp (adjProjN 1)) / 3) • adjProjN 1 := by
    have hT := eq_triv_add_adj_of_clifford_comm (N := 1) (le_refl 1) (T := channelTwirl S Φ)
      fun V hVG X ↦ by
        rw [hS, Matrix.cliffordFinset_def]
        exact channelTwirl_subgroupFinset_comm _ _ _ hVG X
    rw [superopTrace_channelTwirl_comp_of_comm hne hU _ _
        (fun U hUS ↦ trivProjN_unitary_comm (hU U hUS)),
      superopTrace_channelTwirl_comp_of_comm hne hU _ _
        (fun U hUS ↦ adjProjN_unitary_comm (hU U hUS))] at hT
    rw [show (4 : ℂ) ^ 1 - 1 = 3 by norm_num] at hT
    exact hT
  have hoff : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ →
      channelTwirl S ((proj b₁).comp (((compBasisMeasMap 1).comp Λ).comp (proj b₂))) = 0 := by
    intro b₁ b₂ hne12
    rw [hcliff_twirl]
    cases b₁ <;> cases b₂
    · exact absurd rfl hne12
    · have h1 : superopTrace (((proj false).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj true))).comp (trivProjN 1)) = 0 := by
        dsimp [proj]
        rw [superopTrace_comp_comm, ← LinearMap.comp_assoc, h01, LinearMap.zero_comp,
          superopTrace_def, map_zero]
      have h2 : superopTrace (((proj false).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj true))).comp (adjProjN 1)) = 0 := by
        dsimp [proj]
        rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, h01]
        simp only [LinearMap.comp_zero, superopTrace_def, map_zero]
      rw [h1, h2, zero_div, zero_smul, zero_smul, add_zero]
    · have h1 : superopTrace (((proj true).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj false))).comp (trivProjN 1)) = 0 := by
        dsimp [proj]
        rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, h02]
        simp only [LinearMap.comp_zero, superopTrace_def, map_zero]
      have h2 : superopTrace (((proj true).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj false))).comp (adjProjN 1)) = 0 := by
        dsimp [proj]
        rw [superopTrace_comp_comm, ← LinearMap.comp_assoc, h02, LinearMap.zero_comp,
          superopTrace_def, map_zero]
      rw [h1, h2, zero_div, zero_smul, zero_smul, add_zero]
    · exact absurd rfl hne12
  have hschur : ∀ b : Bool, ∃ c : ℂ,
      channelTwirl S ((proj b).comp (((compBasisMeasMap 1).comp Λ).comp (proj b))) =
        c • proj b := by
    intro b
    cases b
    · refine ⟨superopTrace (((proj false).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj false))).comp (adjProjN 1)) / 3, ?_⟩
      rw [hcliff_twirl]
      have h1 : superopTrace (((proj false).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj false))).comp (trivProjN 1)) = 0 := by
        dsimp [proj]
        rw [superopTrace_comp_comm, ← LinearMap.comp_assoc, h01, LinearMap.zero_comp,
          superopTrace_def, map_zero]
      rw [h1, zero_smul, zero_add]; rfl
    · refine ⟨superopTrace (((proj true).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj true))).comp (trivProjN 1)), ?_⟩
      rw [hcliff_twirl]
      have h2 : superopTrace (((proj true).comp
          (((compBasisMeasMap 1).comp Λ).comp (proj true))).comp (adjProjN 1)) = 0 := by
        dsimp [proj]
        rw [superopTrace_comp_comm, ← LinearMap.comp_assoc, h02, LinearMap.zero_comp,
          superopTrace_def, map_zero]
      rw [h2, zero_div, zero_smul, add_zero]; rfl
  have hmain := groupShadowMap_eq_sum_proj S Λ proj hne hU hsum hcomm hidem htr_ne hoff hschur
  have htr_M_triv : superopTrace (((compBasisMeasMap 1).comp Λ).comp (trivProjN 1)) = 1 :=
    superopTrace_compBasisMeas_comp_trivProjN hchan.trace_eq
  have htr_M_adj : superopTrace (((compBasisMeasMap 1).comp Λ).comp (adjProjN 1)) = 1 / 2 := by
    rw [superopTrace_eq_sum_pauliTransferEntry]
    have hterm (P : PauliString 1) :
        pauliTransferEntry (((compBasisMeasMap 1).comp Λ).comp (adjProjN 1)) P P =
          if P 0 = .Z then (1 / 2 : ℂ) else 0 := by
      rw [pauliTransferEntry_def, LinearMap.comp_apply, LinearMap.comp_apply,
        adjProjN_apply_pauliStringOp]
      by_cases hP : P = fun _ ↦ .I
      · subst hP; simp [reduceCtorEq]
      · simp only [hP, ↓reduceIte, hΛ_pauli, map_smul, compBasisMeasMap_apply_pauliStringOp]
        have hP0 : P 0 ≠ .I := fun h0 ↦ hP (funext fun j ↦ by fin_cases j; exact h0)
        simp only [hP0, ↓reduceIte]
        have hiff : (∀ j : Fin 1, P j = .I ∨ P j = .Z) ↔ P 0 = .Z :=
          ⟨fun h ↦ (h 0).resolve_left hP0, fun h j ↦ by fin_cases j; exact Or.inr h⟩
        simp only [hiff]
        by_cases hPZ : P 0 = .Z
        · simp only [hPZ, ↓reduceIte, Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul,
            smul_eq_mul]
          rw [mul_comm _ ((2 : ℂ) ^ 1), inv_mul_cancel_left₀ (two_pow_ne_zero 1)]
        · simp [hPZ]
    simp_rw [hterm]
    rw [show (∑ P : PauliString 1, if P 0 = .Z then (1 / 2 : ℂ) else 0) =
        ∑ p : PauliOp, if p = .Z then (1 / 2 : ℂ) else 0 from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) PauliOp) _ _ fun _ ↦ rfl]
    rw [sum_pauliOp]; simp
  have hexact : groupShadowMap S Λ = trivProjN 1 + (1 / 6 : ℂ) • adjProjN 1 := by
    rw [hmain, Fintype.sum_bool]
    dsimp [proj]
    rw [htr_M_triv, htr_triv, div_one, one_smul, htr_M_adj, htr_adj]
    congr 2; norm_num
  exact ⟨hchan, hnot_id, hne, hU, hsum, hcomm, hidem, htr_ne, hoff, hschur, hmain, hexact⟩

end Papers.arxiv_2402_17911
