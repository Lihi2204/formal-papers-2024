module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Srivathsa Acharya, P. Vijay Kumar, and
Viveck R. Cadambe, "On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed
Data Storage Systems", arXiv:2405.06641 (v2), https://arxiv.org/abs/2405.06641v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2405_06641.Model
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Recovery Matrices, Parity-Check Parametrization, and Scalar MDS Decodability

Formalization of the scalar ($\alpha = 1$) bridge to canonical `TauCeti.LinearCode` and
`TauCeti.IsMDS`, the node recovery-matrix characterization $R^{(i)} = \Gamma + H^T A^{(i)}$ and
latency equivalence from Appendix F, and the decodability of scalar Maximum Distance Separable
(MDS) storage codes from Example 3 of Srivathsa Acharya, P. Vijay Kumar, and Viveck R. Cadambe,
*On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed Data Storage Systems*
(`arXiv:2405.06641v2`).

## Main declarations

- `Papers.arxiv_2405_06641.LinearStorageCode.scalarGenMatrix`,
  `Papers.arxiv_2405_06641.LinearStorageCode.scalarLinearCode`,
  `Papers.arxiv_2405_06641.LinearStorageCode.finrank_scalarLinearCode`: canonical
  $(k \times n)$ generator matrix and `TauCeti.LinearCode F (Fin n)` of a scalar ($\alpha = 1$)
  linear storage code.
- `Papers.arxiv_2405_06641.IsRecoveryMatrix`,
  `Papers.arxiv_2405_06641.exists_isRecoveryMatrix`,
  `Papers.arxiv_2405_06641.mul_transpose_eq_zero_of_isParityCheckMatrix`,
  `Papers.arxiv_2405_06641.isRecoveryMatrix_iff_exists_parityCheck_add`: existence of right
  inverse $\Gamma$, orthogonality $G H^T = 0$, and the affine recovery-matrix characterization
  $R = \Gamma + H^T A$ (`recovery`) via `TauCeti.LinearCode.IsParityCheckMatrix`.
- `Papers.arxiv_2405_06641.LinearStorageCode.canDecodeFile_iff_exists_recoveryMatrix`,
  `Papers.arxiv_2405_06641.StorageNetwork.fileLatency_le_iff_exists_recoveryMatrix`:
  equivalence between file decodability / file latency $l_j^{(i)}$ and recovery-matrix column
  support (`recovery`).
- `Papers.arxiv_2405_06641.LinearStorageCode.canDecodeFile_of_isMDS`: every scalar linear
  storage code whose underlying linear code satisfies `TauCeti.IsMDS` decodes any file from any
  $k$ storage nodes (`Example 3`).

## Source correspondence

- **Section III (Example 3, Scalar MDS Codes)**:
  `LinearStorageCode.scalarLinearCode`, `LinearStorageCode.canDecodeFile_of_isMDS`.
- **Appendix F**: `IsRecoveryMatrix`, `exists_isRecoveryMatrix`,
  `mul_transpose_eq_zero_of_isParityCheckMatrix`, `isRecoveryMatrix_iff_exists_parityCheck_add`,
  `LinearStorageCode.canDecodeFile_iff_exists_recoveryMatrix`,
  `StorageNetwork.fileLatency_le_iff_exists_recoveryMatrix`.

## Formalization notes

See `Papers/arxiv_2405_06641/README.md` (`## Formalization Notes`) for the parity-check
orthogonality misprint $G H^T = I_{k \times (n-k)}$ (instead of $G H^T = 0$) in Appendix F.
-/

public section

namespace Papers.arxiv_2405_06641

variable {n k m : ℕ} {F : Type*} [Field F]

/-! ### Scalar ($\alpha = 1$) Bridge to `TauCeti.LinearCode` -/

namespace LinearStorageCode

/-- The $(k \times n)$ scalar generator matrix of a linear storage code with sub-packetization
$\alpha = 1$. -/
def scalarGenMatrix (C : LinearStorageCode n k 1 F) : Matrix (Fin k) (Fin n) F :=
  Matrix.of fun j i ↦ C.genMatrix (j, 0) (i, 0)

/-- Definitional expansion of `scalarGenMatrix`. -/
theorem scalarGenMatrix_def (C : LinearStorageCode n k 1 F) :
    C.scalarGenMatrix = Matrix.of fun j i ↦ C.genMatrix (j, 0) (i, 0) := by
  rfl

@[simp, grind =]
theorem scalarGenMatrix_apply (C : LinearStorageCode n k 1 F) (j : Fin k) (i : Fin n) :
    C.scalarGenMatrix j i = C.genMatrix (j, 0) (i, 0) := by
  rfl

/-- The row-vector encoding map `W ↦ W ᵥ* C.scalarGenMatrix` is injective. -/
theorem vecMul_injective_scalarGenMatrix (C : LinearStorageCode n k 1 F) :
    Function.Injective C.scalarGenMatrix.vecMul := by
  intro w₁ w₂ hw
  let W₁ : Fin k × Fin 1 → F := fun p ↦ w₁ p.1
  let W₂ : Fin k × Fin 1 → F := fun p ↦ w₂ p.1
  have hW : C.genMatrix.vecMul W₁ = C.genMatrix.vecMul W₂ := by
    ext ⟨i, b⟩
    have hb : b = 0 := Subsingleton.elim b 0
    subst hb
    have h₁ : C.genMatrix.vecMul W₁ (i, 0) = C.scalarGenMatrix.vecMul w₁ i := by
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, W₁]
    have h₂ : C.genMatrix.vecMul W₂ (i, 0) = C.scalarGenMatrix.vecMul w₂ i := by
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, W₂]
    rw [h₁, h₂]
    exact congr_fun hw i
  have hEq := C.vecMul_injective hW
  ext j
  exact congr_fun hEq (j, 0)

/-- The rows of `C.scalarGenMatrix` are linearly independent over `F`. -/
theorem linearIndependent_row_scalarGenMatrix (C : LinearStorageCode n k 1 F) :
    LinearIndependent F C.scalarGenMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hzero : C.scalarGenMatrix.vecMul g = C.scalarGenMatrix.vecMul 0 := by
    ext i
    have hi := congr_fun hg i
    simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using hi
  exact fun j ↦ congr_fun (C.vecMul_injective_scalarGenMatrix hzero) j

/-- The canonical `TauCeti.LinearCode F (Fin n)` generated by the rows of `C.scalarGenMatrix`. -/
def scalarLinearCode (C : LinearStorageCode n k 1 F) : TauCeti.LinearCode F (Fin n) :=
  C.scalarGenMatrix.generatedBy

/-- Definitional expansion of `scalarLinearCode`. -/
theorem scalarLinearCode_def (C : LinearStorageCode n k 1 F) :
    C.scalarLinearCode = C.scalarGenMatrix.generatedBy := by
  rfl

/-- `C.scalarGenMatrix` is a generator matrix of `C.scalarLinearCode`. -/
theorem isGeneratorMatrix_scalarGenMatrix (C : LinearStorageCode n k 1 F) :
    C.scalarLinearCode.IsGeneratorMatrix C.scalarGenMatrix :=
  Matrix.isGeneratorMatrix_generatedBy C.scalarGenMatrix

/-- The dimension of `C.scalarLinearCode` equals the number of information files `k`. -/
theorem finrank_scalarLinearCode (C : LinearStorageCode n k 1 F) :
    Module.finrank F C.scalarLinearCode = k := by
  have hcard :=
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      C.isGeneratorMatrix_scalarGenMatrix C.linearIndependent_row_scalarGenMatrix
  simpa using hcard.symm

/-- For `k ≥ 1`, the scalar linear code `C.scalarLinearCode` is nonzero. -/
theorem scalarLinearCode_ne_bot (C : LinearStorageCode n k 1 F) (hk : 0 < k) :
    C.scalarLinearCode ≠ ⊥ := by
  intro hbot
  have hfin := C.finrank_scalarLinearCode
  rw [hbot, finrank_bot] at hfin
  omega

end LinearStorageCode

/-! ### Appendix F: Recovery Matrices and Parity-Check Parametrization -/

/-- An $(n \times k)$ matrix $R$ is a recovery matrix for a $(k \times n)$ generator matrix $G$ if
$G R = I_k$. -/
def IsRecoveryMatrix (G : Matrix (Fin k) (Fin n) F) (R : Matrix (Fin n) (Fin k) F) : Prop :=
  G * R = 1

/-- Definitional expansion of `IsRecoveryMatrix`. -/
theorem isRecoveryMatrix_def (G : Matrix (Fin k) (Fin n) F) (R : Matrix (Fin n) (Fin k) F) :
    IsRecoveryMatrix G R ↔ G * R = 1 :=
  Iff.rfl

/-- Any full-row-rank $(k \times n)$ generator matrix $G$ admits an $(n \times k)$ recovery matrix
$\Gamma$ satisfying $G \Gamma = I_k$. -/
theorem exists_isRecoveryMatrix {G : Matrix (Fin k) (Fin n) F}
    (hG : Function.Injective G.vecMul) :
    ∃ Γ : Matrix (Fin n) (Fin k) F, IsRecoveryMatrix G Γ := by
  classical
  have hker : LinearMap.ker G.vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hG
  obtain ⟨g, hg⟩ := G.vecMulLinear.exists_leftInverse_of_injective hker
  refine ⟨Matrix.of fun t j ↦ g (Pi.single t 1) j, ?_⟩
  rw [isRecoveryMatrix_def]
  ext j' j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let e : Fin k → F := Pi.single j' 1
  have hfg : g (G.vecMulLinear e) j = e j := congr_fun (LinearMap.congr_fun hg e) j
  have hfe : G.vecMulLinear e = ∑ t : Fin n, G j' t • (Pi.single t 1 : Fin n → F) := by
    ext t
    simp [e, Matrix.vecMul, dotProduct, Pi.single_apply]
  have hmap : g (G.vecMulLinear e) j = ∑ t : Fin n, G j' t * g (Pi.single t 1) j := by
    rw [hfe, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [map_smul, smul_eq_mul]
  simp only [Matrix.of_apply]
  rw [← hmap, hfg]
  simp [e, Pi.single_apply, eq_comm]

/-- A parity-check matrix $H$ of the linear code generated by $G$ satisfies $G H^T = 0$. -/
theorem mul_transpose_eq_zero_of_isParityCheckMatrix {G : Matrix (Fin k) (Fin n) F}
    {H : Matrix (Fin m) (Fin n) F} (hH : G.generatedBy.IsParityCheckMatrix H) :
    G * H.transpose = 0 := by
  have hHG : H * G.transpose = 0 :=
    TauCeti.LinearCode.IsGeneratorMatrix.mul_transpose_eq_zero
      (Matrix.isGeneratorMatrix_generatedBy G) hH
  have hT := congrArg Matrix.transpose hHG
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hT

/-- Characterization of the right kernel of $G$ via a parity-check matrix $H$ of `G.generatedBy`:
$G v = 0$ if and only if $v = H^T u$ for some $u \in F^m$. -/
theorem mulVec_eq_zero_iff_exists_transpose_mulVec {G : Matrix (Fin k) (Fin n) F}
    {H : Matrix (Fin m) (Fin n) F} (hH : G.generatedBy.IsParityCheckMatrix H) (v : Fin n → F) :
    G.mulVec v = 0 ↔ ∃ u : Fin m → F, H.transpose.mulVec u = v := by
  have hdual : TauCeti.LinearCode.IsGeneratorMatrix G.generatedBy.euclideanDual H :=
    (TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mp hH
  have hdual_eq : H.generatedBy = G.generatedBy.euclideanDual :=
    (TauCeti.LinearCode.isGeneratorMatrix_def G.generatedBy.euclideanDual H).mp hdual
  have hmem_dual : v ∈ G.generatedBy.euclideanDual ↔ G.mulVec v = 0 := by
    rw [Submodule.mem_euclideanDual]
    constructor
    · intro hv
      ext j
      have hrow := hv (G.row j) (Matrix.row_mem_generatedBy G j)
      simpa [Matrix.mulVec, dotProduct, Matrix.row] using hrow
    · intro hv x hx
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      calc
        G.vecMul a ⬝ᵥ v = a ⬝ᵥ G.mulVec v := (Matrix.dotProduct_mulVec a G v).symm
        _ = 0 := by rw [hv, dotProduct_zero]
  have hmem_H : v ∈ H.generatedBy ↔ ∃ u : Fin m → F, H.transpose.mulVec u = v := by
    rw [Matrix.mem_generatedBy_iff]
    refine exists_congr fun u ↦ ?_
    rw [Matrix.mulVec_transpose]
  rw [← hmem_dual, ← hdual_eq, hmem_H]

/-- Appendix F Proposition: given a particular $(n \times k)$ recovery matrix $\Gamma$ satisfying
$G \Gamma = I_k$ and a parity-check matrix $H$ for the code generated by $G$, an $(n \times k)$
matrix $R$ is a recovery matrix ($G R = I_k$) if and only if $R = \Gamma + H^T A$ for some
$(m \times k)$ matrix $A$. -/
theorem isRecoveryMatrix_iff_exists_parityCheck_add {G : Matrix (Fin k) (Fin n) F}
    {Γ R : Matrix (Fin n) (Fin k) F} {H : Matrix (Fin m) (Fin n) F}
    (hΓ : IsRecoveryMatrix G Γ) (hH : G.generatedBy.IsParityCheckMatrix H) :
    IsRecoveryMatrix G R ↔ ∃ A : Matrix (Fin m) (Fin k) F, R = Γ + H.transpose * A := by
  constructor
  · intro hR
    have hdiff : G * (R - Γ) = 0 := by
      rw [Matrix.mul_sub, hR, hΓ, sub_self]
    have hcol : ∀ j : Fin k, ∃ u : Fin m → F, H.transpose.mulVec u = fun t ↦ (R - Γ) t j := by
      intro j
      rw [← mulVec_eq_zero_iff_exists_transpose_mulVec hH]
      ext i
      exact congr_fun (congr_fun hdiff i) j
    choose u hu using hcol
    refine ⟨Matrix.of fun r j ↦ u j r, ?_⟩
    ext t j
    have hmul : (H.transpose * Matrix.of fun r j' ↦ u j' r) t j = H.transpose.mulVec (u j) t :=
      rfl
    have huj : H.transpose.mulVec (u j) t = R t j - Γ t j :=
      congr_fun (hu j) t
    rw [Matrix.add_apply, hmul, huj, add_sub_cancel]
  · rintro ⟨A, rfl⟩
    rw [isRecoveryMatrix_def, Matrix.mul_add, hΓ, ← Matrix.mul_assoc,
      mul_transpose_eq_zero_of_isParityCheckMatrix hH, Matrix.zero_mul, add_zero]

/-- For a scalar ($\alpha = 1$) linear storage code, file $W_j$ is linearly decodable from node
subset $S$ if and only if there exists a recovery matrix $R$ ($G R = I_k$) whose $j$-th column is
supported inside $S$. -/
theorem LinearStorageCode.canDecodeFile_iff_exists_recoveryMatrix
    (C : LinearStorageCode n k 1 F) (S : Finset (Fin n)) (j : Fin k) :
    C.CanDecodeFile S j ↔
      ∃ R : Matrix (Fin n) (Fin k) F,
        IsRecoveryMatrix C.scalarGenMatrix R ∧ ∀ t : Fin n, t ∉ S → R t j = 0 := by
  classical
  constructor
  · intro hdec
    obtain ⟨r, hrS, hrG⟩ := (C.canDecodeFile_def S j).mp hdec 0
    obtain ⟨Γ, hΓ⟩ := exists_isRecoveryMatrix C.vecMul_injective_scalarGenMatrix
    refine ⟨Matrix.of fun t j' ↦ if j' = j then r (t, 0) else Γ t j', ?_, ?_⟩
    · rw [isRecoveryMatrix_def]
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hj₂ : j₂ = j
      · subst hj₂
        have hsum :
            ∑ t : Fin n, C.scalarGenMatrix j₁ t * r (t, 0) =
              ∑ x : Fin n × Fin 1, C.genMatrix (j₁, 0) x * r x := by
          rw [Fintype.sum_prod_type]
          simp [LinearStorageCode.scalarGenMatrix_apply]
        simp only [Matrix.of_apply, ↓reduceIte, hsum, hrG j₁ 0, Prod.mk.injEq, and_true]
      · simp only [Matrix.of_apply, hj₂, ↓reduceIte]
        have hΓ' := congr_fun (congr_fun hΓ j₁) j₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using hΓ'
    · intro t ht
      simp [hrS t 0 ht]
  · rintro ⟨R, hR, hRsupp⟩
    rw [C.canDecodeFile_def]
    intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    refine ⟨fun x ↦ R x.1 j, fun t _ ht ↦ hRsupp t ht, fun j' a' ↦ ?_⟩
    have ha' : a' = 0 := Subsingleton.elim a' 0
    subst ha'
    rw [Fintype.sum_prod_type]
    have hR' := congr_fun (congr_fun hR j') j
    simpa [Matrix.mul_apply, Matrix.one_apply, LinearStorageCode.scalarGenMatrix_apply] using hR'

/-- Appendix F latency characterization: for a scalar ($\alpha = 1$) linear storage code and any
wait-time $L \ge 0$, the file latency satisfies $l_j^{(i)} \le L$ if and only if there exists a
recovery matrix $R$ whose $j$-th column is supported on nodes with $\tau(t, i) \le L$. -/
theorem StorageNetwork.fileLatency_le_iff_exists_recoveryMatrix
    (G : StorageNetwork n) (C : LinearStorageCode n k 1 F) (i : Fin n) (j : Fin k)
    {L : ℝ} (hL : 0 ≤ L) :
    G.fileLatency C i j ≤ L ↔
      ∃ R : Matrix (Fin n) (Fin k) F,
        IsRecoveryMatrix C.scalarGenMatrix R ∧ ∀ t : Fin n, R t j ≠ 0 → G.rtt t i ≤ L := by
  rw [G.fileLatency_le_iff C i j hL, C.canDecodeFile_iff_exists_recoveryMatrix]
  refine exists_congr fun R ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h t ht
    by_contra hnot
    exact ht (h t (by simpa [StorageNetwork.mem_accessibleNodes] using hnot))
  · intro h t ht
    by_contra hne
    exact ht ((G.mem_accessibleNodes i t L).mpr (h t hne))

/-! ### Example 3: Scalar MDS Code Decodability via `TauCeti.IsMDS` -/

/-- Example 3 (MDS recovery property): if a scalar ($\alpha = 1$) linear storage code generates a
Maximum Distance Separable linear code (`TauCeti.IsMDS C.scalarLinearCode`), then every information
file $W_j$ can be linearly decoded from any subset $S \subseteq \mathcal{N}$ of $k$ nodes. -/
theorem LinearStorageCode.canDecodeFile_of_isMDS [DecidableEq F] {C : LinearStorageCode n k 1 F}
    (hMDS : TauCeti.IsMDS C.scalarLinearCode) {S : Finset (Fin n)} (hS : S.card = k) (j : Fin k) :
    C.CanDecodeFile S j := by
  classical
  have hncard : (S : Set (Fin n)).ncard = Module.finrank F C.scalarLinearCode := by
    rw [Set.ncard_coe_finset, hS, C.finrank_scalarLinearCode]
  have hinfo : TauCeti.IsInformationSet C.scalarLinearCode (S : Set (Fin n)) :=
    (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS (S : Set (Fin n)) hncard
  let e₁ : (Fin k → F) ≃ₗ[F] C.scalarLinearCode :=
    C.isGeneratorMatrix_scalarGenMatrix.encodingEquiv C.linearIndependent_row_scalarGenMatrix
  let e : (Fin k → F) ≃ₗ[F] (↥(S : Set (Fin n)) → F) := e₁.trans hinfo.equiv
  rw [C.canDecodeFile_def]
  intro a
  have ha : a = 0 := Subsingleton.elim a 0
  subst ha
  let r : Fin n × Fin 1 → F := fun x ↦
    if hx : x.1 ∈ S then e.symm (Pi.single ⟨x.1, hx⟩ 1) j else 0
  refine ⟨r, ?_, ?_⟩
  · intro t b ht
    simp [r, ht]
  · intro j' a'
    have ha' : a' = 0 := Subsingleton.elim a' 0
    subst ha'
    have hcoeff : ∀ x : ↥(S : Set (Fin n)), e (Pi.single j' 1) x = C.scalarGenMatrix j' x.1 := by
      intro x
      change hinfo.equiv (e₁ (Pi.single j' 1)) x = C.scalarGenMatrix j' x.1
      rw [hinfo.equiv_apply, TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply]
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have hdecomp :
        e (Pi.single j' 1) =
          ∑ x : ↥(S : Set (Fin n)),
            C.scalarGenMatrix j' x.1 • (Pi.single x 1 : ↥(S : Set (Fin n)) → F) := by
      ext y
      rw [hcoeff y, Finset.sum_apply]
      simp [Pi.single_apply]
    have hsymm :
        ∑ x : ↥(S : Set (Fin n)),
            C.scalarGenMatrix j' x.1 * e.symm (Pi.single x 1) j =
          (Pi.single j' (1 : F) : Fin k → F) j := by
      have h1 := congr_fun (congrArg e.symm hdecomp) j
      rw [e.symm_apply_apply, map_sum, Finset.sum_apply] at h1
      simpa [map_smul, smul_eq_mul] using h1.symm
    rw [Fintype.sum_prod_type]
    have hsum_eq :
        (∑ t : Fin n, ∑ b : Fin 1, C.genMatrix (j', 0) (t, b) * r (t, b)) =
          ∑ x : ↥(S : Set (Fin n)), C.scalarGenMatrix j' x.1 * e.symm (Pi.single x 1) j := by
      simp only [Fin.sum_univ_one]
      have hsub :
          (∑ t : Fin n, C.genMatrix (j', 0) (t, 0) * r (t, 0)) =
            ∑ t ∈ S, C.genMatrix (j', 0) (t, 0) * r (t, 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ ?_
        simp [r, ht]
      rw [hsub, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx : x.1 ∈ S := x.2
      simp [r, hx, LinearStorageCode.scalarGenMatrix_apply]
    rw [hsum_eq, hsymm]
    simp [Pi.single_apply, eq_comm]

end Papers.arxiv_2405_06641
