module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.InformationSet
import TauCeti.InformationTheory.Coding.Systematic.Basic

/-!
# Linear Block Codes with Parity-Check and Encoder Pseudo-Inverse Matrices

This module formalizes $(n, k)$ binary linear block codes over `ZMod 2` grounded on the canonical
`TauCeti.LinearCode` carrier, together with generator matrices $\mathrm{G}$, parity-check
matrices $\mathrm{H}$, and encoder pseudo-inverse matrices $\mathrm{A}$ satisfying
$\mathrm{A} \mathrm{G}^T = \mathrm{I}_k$.

## Main declarations

- `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv`: $(n, k)$ binary linear block code
  `code : TauCeti.LinearCode (ZMod 2) (Fin n)` with `genMat`, `checkMat`, and `pseudoInvMat`.
- `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.syndromePseudoInvEquiv`: linear
  isomorphism $(\mathbb{Z}/2\mathbb{Z})^n \simeq_{\mathbb{F}_2}
  (\mathbb{Z}/2\mathbb{Z})^{n-k} \times (\mathbb{Z}/2\mathbb{Z})^k$ mapping
  $x \mapsto (\mathrm{H}x, \mathrm{A}x)$.
- `Papers.«arxiv-2403.02850».BinaryBlockCodeWithPseudoInv.isUnit_combinedSquareMatrix`: proof
  that $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$ is invertible (`IsUnit`).
- `Papers.«arxiv-2403.02850».exists_binaryBlockCodeWithPseudoInv`: existence of $(\mathrm{G},
  \mathrm{H}, \mathrm{A})$ for every `C : TauCeti.LinearCode (ZMod 2) (Fin n)` via
  `TauCeti.exists_isInformationSet`.
- `Papers.«arxiv-2403.02850».repetitionCode21`, `parityCode42`: concrete instantiations.
- `Papers.«arxiv-2403.02850».zmod2_vec_add_self`, `zmod2_vec_add_cancel_left`,
  `zmod2_vec_add_cancel_right`: binary vector XOR cancellation lemmas.

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section III-A (`\label{sec:cw_to_mess}`) and Appendix B
  (`\label{app:proof_sufficient_statistics}`, lines 386–392): `BinaryBlockCodeWithPseudoInv`,
  `syndromePseudoInvEquiv`, `isUnit_combinedSquareMatrix`,
  `exists_binaryBlockCodeWithPseudoInv`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_02850

section LinearCodes

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- In the binary vector space `Fin m → ZMod 2`, bitwise addition (XOR) is self-inverse. -/
theorem zmod2_vec_add_self {m : ℕ} (x : Fin m → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

/-- Left cancellation for bitwise XOR addition in `Fin m → ZMod 2`. -/
theorem zmod2_vec_add_cancel_left {m : ℕ} (x y : Fin m → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

/-- Right cancellation for bitwise XOR addition in `Fin m → ZMod 2`. -/
theorem zmod2_vec_add_cancel_right {m : ℕ} (x y : Fin m → ZMod 2) : (x + y) + y = x := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

/-- An $(n, k)$ binary linear block code `code : TauCeti.LinearCode (ZMod 2) (Fin n)` with
$k \le n$ equipped with a $k \times n$ generator matrix `genMat`, an $(n - k) \times n$
parity-check matrix `checkMat`, and a $k \times n$ encoder pseudo-inverse matrix `pseudoInvMat`
satisfying $\mathrm{A} \mathrm{G}^T = \mathrm{I}_k$. Invertibility of $\mathrm{B} =
[\mathrm{H}^T, \mathrm{A}^T]$ and linear independence of the rows of $\mathrm{G}$ and
$\mathrm{H}$ follow as theorems. -/
structure BinaryBlockCodeWithPseudoInv (n k : ℕ) where
  /-- The underlying $(n, k)$ binary linear code on `Fin n → ZMod 2`. -/
  code : TauCeti.LinearCode (ZMod 2) (Fin n)
  /-- Code dimension bound $k \le n$. -/
  k_le_n : k ≤ n
  /-- The $k \times n$ generator matrix $\mathrm{G}$ of `code`. -/
  genMat : Matrix (Fin k) (Fin n) (ZMod 2)
  /-- $\mathrm{G}$ is a generator matrix for `code`. -/
  isGenerator : code.IsGeneratorMatrix genMat
  /-- The $(n - k) \times n$ parity-check matrix $\mathrm{H}$ of `code`. -/
  checkMat : Matrix (Fin (n - k)) (Fin n) (ZMod 2)
  /-- $\mathrm{H}$ is a parity-check matrix for `code`. -/
  isParityCheck : code.IsParityCheckMatrix checkMat
  /-- The $k \times n$ pseudo-inverse matrix $\mathrm{A}$ such that
  $\mathrm{A} \mathrm{G}^T = \mathrm{I}_k$. -/
  pseudoInvMat : Matrix (Fin k) (Fin n) (ZMod 2)
  /-- Left-inverse property $\mathrm{A} \mathrm{G}^T = \mathrm{I}_k$. -/
  pseudoInv_mul_genMat_transpose : pseudoInvMat * genMatᵀ = 1

namespace BinaryBlockCodeWithPseudoInv

variable {n k : ℕ} (bc : BinaryBlockCodeWithPseudoInv n k)

/-- The linear encoder $u \mapsto u \ᵥ* \mathrm{G}$ mapping $k$-bit messages to $n$-bit
codewords. -/
noncomputable def encode : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  bc.genMat.vecMulLinear

/-- The parity-check syndrome map $x \mapsto \mathrm{H} x$ (`Matrix.mulVecLin bc.checkMat`). -/
noncomputable def parityCheck : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - k) → ZMod 2) :=
  bc.checkMat.mulVecLin

/-- The encoder pseudo-inverse map $x \mapsto \mathrm{A} x$ (`Matrix.mulVecLin bc.pseudoInvMat`).
-/
noncomputable def pseudoInv : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  bc.pseudoInvMat.mulVecLin

theorem encode_apply (u : Fin k → ZMod 2) : bc.encode u = u ᵥ* bc.genMat := rfl

theorem parityCheck_apply (x : Fin n → ZMod 2) : bc.parityCheck x = bc.checkMat *ᵥ x := rfl

theorem pseudoInv_apply (x : Fin n → ZMod 2) : bc.pseudoInv x = bc.pseudoInvMat *ᵥ x := rfl

/-- Every encoded vector belongs to `bc.code`. -/
theorem encode_mem (u : Fin k → ZMod 2) : bc.encode u ∈ bc.code := by
  have h := bc.isGenerator
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at h
  rw [← h]
  exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩

/-- Applying the pseudo-inverse matrix $\mathrm{A}$ to an encoded codeword recovers the message:
$\mathrm{A}(\mathrm{encode}(u)) = u$. -/
@[simp]
theorem pseudoInv_encode (u : Fin k → ZMod 2) : bc.pseudoInv (bc.encode u) = u := by
  calc
    bc.pseudoInv (bc.encode u) = bc.pseudoInvMat *ᵥ (u ᵥ* bc.genMat) := rfl
    _ = bc.pseudoInvMat *ᵥ (bc.genMatᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
    _ = (bc.pseudoInvMat * bc.genMatᵀ) *ᵥ u := Matrix.mulVec_mulVec u _ _
    _ = u := by rw [bc.pseudoInv_mul_genMat_transpose, Matrix.one_mulVec]

/-- Compatibility identity $\mathrm{H} \mathrm{G}^T = 0$ for the parity-check and generator
matrices. -/
theorem checkMat_mul_genMat_transpose : bc.checkMat * bc.genMatᵀ = 0 :=
  TauCeti.LinearCode.IsGeneratorMatrix.mul_transpose_eq_zero bc.isGenerator bc.isParityCheck

/-- Every encoded codeword has zero parity-check syndrome: $\mathrm{H}(\mathrm{encode}(u)) = 0$.
-/
@[simp]
theorem parityCheck_encode (u : Fin k → ZMod 2) : bc.parityCheck (bc.encode u) = 0 := by
  calc
    bc.parityCheck (bc.encode u) = bc.checkMat *ᵥ (u ᵥ* bc.genMat) := rfl
    _ = bc.checkMat *ᵥ (bc.genMatᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
    _ = (bc.checkMat * bc.genMatᵀ) *ᵥ u := Matrix.mulVec_mulVec u _ _
    _ = 0 := by rw [bc.checkMat_mul_genMat_transpose, Matrix.zero_mulVec]

/-- The encoder `bc.encode` is injective. -/
theorem encode_injective : Function.Injective bc.encode :=
  Function.LeftInverse.injective bc.pseudoInv_encode

/-- The rows of `bc.genMat` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_genMat_row : LinearIndependent (ZMod 2) bc.genMat.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : g ᵥ* bc.genMat = 0 := by
    rw [Matrix.vecMul_eq_sum]
    simpa only [Matrix.row_apply'] using hg
  have hpi := congrArg bc.pseudoInv hvec
  rw [show bc.pseudoInv (g ᵥ* bc.genMat) = bc.pseudoInv (bc.encode g) from rfl,
    bc.pseudoInv_encode, LinearMap.map_zero] at hpi
  intro i
  exact congrFun hpi i

/-- The code `bc.code` has dimension $k$ over `ZMod 2`. -/
theorem finrank_code : Module.finrank (ZMod 2) bc.code = k := by
  have hk := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    bc.isGenerator bc.linearIndependent_genMat_row
  simpa using hk.symm

/-- The rows of `bc.checkMat` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_checkMat_row : LinearIndependent (ZMod 2) bc.checkMat.row := by
  have hpc := bc.isParityCheck
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hpc
  have hrank_le : bc.checkMat.rank ≤ n := by
    simpa using Matrix.rank_le_width bc.checkMat
  have hdim : bc.checkMat.rank = n - k := by
    have hfin := Matrix.finrank_checkedBy bc.checkMat
    rw [hpc, bc.finrank_code, Fintype.card_fin] at hfin
    have hle := bc.k_le_n
    omega
  rw [bc.checkMat.rank_eq_finrank_span_row] at hdim
  have hcard : Fintype.card (Fin (n - k)) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range bc.checkMat.row)) := by
    simpa using hdim.symm
  exact linearIndependent_iff_card_eq_finrank_span.mpr hcard

/-- The combined syndrome and pseudo-inverse map $x \mapsto (\mathrm{H}x, \mathrm{A}x)$ is
bijective. -/
theorem syndrome_pseudoInv_bijective :
    Function.Bijective (fun x : Fin n → ZMod 2 ↦ (bc.parityCheck x, bc.pseudoInv x)) := by
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2) :=
    LinearMap.prod bc.parityCheck bc.pseudoInv
  change Function.Bijective L
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Prod.ext_iff] at hx
    have hxC : x ∈ bc.code := by
      have hpc := bc.isParityCheck
      rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem] at hpc
      exact (hpc x).mpr hx.1
    have hgen := bc.isGenerator
    rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall] at hgen
    obtain ⟨u, rfl⟩ := hgen.1 x hxC
    have hu : u = 0 := by
      have h2 := hx.2
      change bc.pseudoInv (bc.encode u) = 0 at h2
      simpa only [bc.pseudoInv_encode] using h2
    rw [hu, Matrix.zero_vecMul]
  refine (Fintype.bijective_iff_injective_and_card L).mpr ⟨hinj, ?_⟩
  simp [Fintype.card_pi, ZMod.card, ← pow_add, Nat.sub_add_cancel bc.k_le_n]

/-- The linear isomorphism
$(\mathbb{Z}/2\mathbb{Z})^n \simeq_{\mathbb{F}_2}
(\mathbb{Z}/2\mathbb{Z})^{n-k} \times (\mathbb{Z}/2\mathbb{Z})^k$
given by $x \mapsto (\mathrm{H}x, \mathrm{A}x)$. -/
noncomputable def syndromePseudoInvEquiv :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2) :=
  LinearEquiv.ofBijective (LinearMap.prod bc.parityCheck bc.pseudoInv)
    bc.syndrome_pseudoInv_bijective

@[simp]
theorem syndromePseudoInvEquiv_apply (x : Fin n → ZMod 2) :
    bc.syndromePseudoInvEquiv x = (bc.parityCheck x, bc.pseudoInv x) := rfl

@[simp]
theorem parityCheck_syndromePseudoInvEquiv_symm
    (s : Fin (n - k) → ZMod 2) (a : Fin k → ZMod 2) :
    bc.parityCheck (bc.syndromePseudoInvEquiv.symm (s, a)) = s :=
  congrArg Prod.fst (bc.syndromePseudoInvEquiv.apply_symm_apply (s, a))

@[simp]
theorem pseudoInv_syndromePseudoInvEquiv_symm
    (s : Fin (n - k) → ZMod 2) (a : Fin k → ZMod 2) :
    bc.pseudoInv (bc.syndromePseudoInvEquiv.symm (s, a)) = a :=
  congrArg Prod.snd (bc.syndromePseudoInvEquiv.apply_symm_apply (s, a))

/-- Encoding a message $u$ yields zero syndrome and pseudo-inverse $u$. -/
theorem syndromePseudoInvEquiv_encode (u : Fin k → ZMod 2) :
    bc.syndromePseudoInvEquiv (bc.encode u) = (0, u) :=
  Prod.ext (bc.parityCheck_encode u) (bc.pseudoInv_encode u)

@[simp]
theorem syndromePseudoInvEquiv_symm_zero_left (u : Fin k → ZMod 2) :
    bc.syndromePseudoInvEquiv.symm (0, u) = bc.encode u := by
  apply bc.syndromePseudoInvEquiv.injective
  rw [bc.syndromePseudoInvEquiv.apply_symm_apply, bc.syndromePseudoInvEquiv_encode]

/-- Every binary vector reconstructed from syndrome $s = \mathrm{H}x$ and pseudo-inverse
$a = \mathrm{A}x$ decomposes uniquely into $\mathrm{encode}(a) + \mathrm{B}^{-1}(s, 0)$. -/
theorem syndromePseudoInvEquiv_symm_eq_encode_add
    (s : Fin (n - k) → ZMod 2) (a : Fin k → ZMod 2) :
    bc.syndromePseudoInvEquiv.symm (s, a) =
      bc.encode a + bc.syndromePseudoInvEquiv.symm (s, 0) := by
  have hdecomp : (s, a) = ((0 : Fin (n - k) → ZMod 2), a) + (s, (0 : Fin k → ZMod 2)) := by
    ext <;> simp
  calc
    bc.syndromePseudoInvEquiv.symm (s, a)
      = bc.syndromePseudoInvEquiv.symm
          (((0 : Fin (n - k) → ZMod 2), a) + (s, (0 : Fin k → ZMod 2))) := by
        rw [← hdecomp]
    _ = bc.syndromePseudoInvEquiv.symm (0, a) + bc.syndromePseudoInvEquiv.symm (s, 0) :=
        bc.syndromePseudoInvEquiv.symm.map_add _ _
    _ = bc.encode a + bc.syndromePseudoInvEquiv.symm (s, 0) := by
        rw [bc.syndromePseudoInvEquiv_symm_zero_left]

/-- The $n \times n$ block matrix $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$ indexed by
`Fin n × (Fin (n - k) ⊕ Fin k)` whose columns are the transposes of $\mathrm{H}$ and $\mathrm{A}$.
-/
def combinedBlockMatrix : Matrix (Fin n) (Fin (n - k) ⊕ Fin k) (ZMod 2) :=
  Matrix.fromCols bc.checkMatᵀ bc.pseudoInvMatᵀ

/-- Square $n \times n$ matrix representation of $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$
under `finSumFinEquiv` (identifying `(n - k) + k = n`). -/
def combinedSquareMatrix : Matrix (Fin n) (Fin n) (ZMod 2) :=
  let e : Fin (n - k) ⊕ Fin k ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel bc.k_le_n))
  bc.combinedBlockMatrix.submatrix id e.symm

/-- Invertibility of $\mathrm{B} = [\mathrm{H}^T, \mathrm{A}^T]$: the square matrix
`bc.combinedSquareMatrix` is a unit in `Matrix (Fin n) (Fin n) (ZMod 2)`. -/
theorem isUnit_combinedSquareMatrix : IsUnit bc.combinedSquareMatrix := by
  classical
  let e : Fin (n - k) ⊕ Fin k ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel bc.k_le_n))
  let Bt : Matrix (Fin n) (Fin n) (ZMod 2) := bc.combinedSquareMatrixᵀ
  suffices hBt : IsUnit Bt by
    rw [Matrix.isUnit_iff_isUnit_det] at hBt ⊢
    rwa [← Matrix.det_transpose]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  let φ : (Fin (n - k) → ZMod 2) × (Fin k → ZMod 2) → (Fin n → ZMod 2) :=
    fun p i ↦ Sum.elim p.1 p.2 (e.symm i)
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ h
    ext r
    · have hi := congrFun h (e (Sum.inl r))
      simpa [φ] using hi
    · have hi := congrFun h (e (Sum.inr r))
      simpa [φ] using hi
  have hcomp : Bt.mulVec = φ ∘ bc.syndromePseudoInvEquiv := by
    ext x i
    simp only [Bt, combinedSquareMatrix, combinedBlockMatrix, Function.comp_apply, φ,
      syndromePseudoInvEquiv_apply, parityCheck_apply, pseudoInv_apply]
    rw [Matrix.mulVec_transpose]
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    change ∑ j : Fin n, x j * bc.combinedBlockMatrix j (e.symm i) =
      Sum.elim (bc.checkMat *ᵥ x) (bc.pseudoInvMat *ᵥ x) (e.symm i)
    cases hsi : e.symm i with
    | inl r =>
      simp [combinedBlockMatrix, Matrix.fromCols, Matrix.mulVec, dotProduct, mul_comm]
    | inr r =>
      simp [combinedBlockMatrix, Matrix.fromCols, Matrix.mulVec, dotProduct, mul_comm]
  rw [hcomp]
  exact hφ_inj.comp bc.syndromePseudoInvEquiv.injective

end BinaryBlockCodeWithPseudoInv

/-- Every finite-length binary linear code `C : TauCeti.LinearCode (ZMod 2) (Fin n)` of dimension
`k = Module.finrank (ZMod 2) C` admits generator, parity-check, and pseudo-inverse matrices
`(G, H, A)` forming a `BinaryBlockCodeWithPseudoInv n k` with `.code = C`. -/
theorem exists_binaryBlockCodeWithPseudoInv {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    ∃ bc : BinaryBlockCodeWithPseudoInv n (Module.finrank (ZMod 2) C), bc.code = C := by
  classical
  set k := Module.finrank (ZMod 2) C
  have hk_le : k ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      Submodule.finrank_le C
  obtain ⟨s, -, hinfo⟩ := TauCeti.exists_isInformationSet C
  have hcard_s : Fintype.card s = k := by
    rw [Set.fintypeCard_eq_ncard, hinfo.ncard_eq_finrank]
  have hcard_sc : Fintype.card (↥sᶜ) = n - k := by
    have hsum : Fintype.card s + Fintype.card (↥sᶜ) = Fintype.card (Fin n) := by
      simpa [Fintype.card_subtype] using
        (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not (· ∈ s)
    rw [hcard_s, Fintype.card_fin] at hsum
    omega
  let es : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let esc : Fin (n - k) ≃ ↥sᶜ := (Fintype.equivFinOfCardEq hcard_sc).symm
  let G : Matrix (Fin k) (Fin n) (ZMod 2) := hinfo.generatorMatrix.submatrix es id
  let H : Matrix (Fin (n - k)) (Fin n) (ZMod 2) := hinfo.parityCheckMatrix.submatrix esc id
  let A : Matrix (Fin k) (Fin n) (ZMod 2) :=
    Matrix.of fun r j ↦ if (es r : Fin n) = j then 1 else 0
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]
    ext x
    rw [Matrix.mem_generatedBy_iff]
    constructor
    · rintro ⟨a, rfl⟩
      have hmem : (a ᵥ* G) ∈ hinfo.generatorMatrix.generatedBy := by
        rw [Matrix.mem_generatedBy_iff]
        refine ⟨a ∘ es.symm, ?_⟩
        simp [G, Matrix.submatrix_vecMul_equiv]
      rwa [hinfo.generatedBy_generatorMatrix] at hmem
    · intro hx
      have hx' : x ∈ hinfo.generatorMatrix.generatedBy := by
        simpa [hinfo.generatedBy_generatorMatrix] using hx
      obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx'
      refine ⟨b ∘ es, ?_⟩
      ext j
      simp only [G, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
      exact Equiv.sum_comp es (fun i ↦ b i * hinfo.generatorMatrix i j)
  have hH : C.IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
    intro x
    have h0 : x ∈ C ↔ hinfo.parityCheckMatrix *ᵥ x = 0 := by
      have hchk : hinfo.parityCheckMatrix.checkedBy = C := hinfo.checkedBy_parityCheckMatrix
      rw [← Matrix.mem_checkedBy_iff, hchk]
    rw [h0]
    simp only [H, funext_iff, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Pi.zero_apply]
    exact ⟨fun h j ↦ h (esc j), fun h j ↦ by simpa using h (esc.symm j)⟩
  have hAG : A * Gᵀ = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, G, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply]
    have hsub := congrFun (congrFun hinfo.generatorMatrix_submatrix (es r₂)) (es r₁)
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
    rw [hsub, eq_comm]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg es h1.symm) h2
    · exact absurd (es.injective h2.symm) h1
    · rfl
  exact ⟨⟨C, hk_le, G, hG, H, hH, A, hAG⟩, rfl⟩

/-- The $(2, 1)$ binary repetition code `TauCeti.repetitionCode (ZMod 2) (Fin 2)` with generator
matrix $\mathrm{G} = [1, 1]$, parity-check matrix $\mathrm{H} = [1, 1]$, and pseudo-inverse
$\mathrm{A} = [1, 0]$. -/
def repetitionCode21 : BinaryBlockCodeWithPseudoInv 2 1 where
  code := TauCeti.repetitionCode (ZMod 2) (Fin 2)
  k_le_n := by norm_num
  genMat := Matrix.of fun _ _ ↦ 1
  isGenerator := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def]
    ext x
    rw [Matrix.mem_generatedBy_iff, TauCeti.mem_repetitionCode]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a 0, ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.vecMul, dotProduct]
    · rintro ⟨a, rfl⟩
      refine ⟨fun _ ↦ a, ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.vecMul, dotProduct]
  checkMat := Matrix.of fun _ _ ↦ 1
  isParityCheck := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
    intro x
    rw [TauCeti.mem_repetitionCode]
    simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      one_mul, Pi.zero_apply]
    constructor
    · rintro ⟨a, ha⟩ j
      fin_cases j
      rw [← ha 0, ← ha 1]
      exact CharTwo.add_self_eq_zero a
    · intro h
      have h0 : x 0 + x 1 = 0 := h 0
      refine ⟨x 0, fun i ↦ ?_⟩
      fin_cases i
      · rfl
      · change x 0 = x 1
        exact CharTwo.add_eq_zero.mp h0
  pseudoInvMat := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  pseudoInv_mul_genMat_transpose := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]

@[simp]
theorem repetitionCode21_parityCheck (x : Fin 2 → ZMod 2) :
    repetitionCode21.parityCheck x = ![x 0 + x 1] := by
  ext i; fin_cases i
  rw [BinaryBlockCodeWithPseudoInv.parityCheck_apply]
  simp [repetitionCode21, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem repetitionCode21_pseudoInv (x : Fin 2 → ZMod 2) :
    repetitionCode21.pseudoInv x = ![x 0] := by
  ext i; fin_cases i
  rw [BinaryBlockCodeWithPseudoInv.pseudoInv_apply]
  simp [repetitionCode21, Matrix.mulVec, dotProduct]

/-- The $(4, 2)$ systematic parity block code with generator matrix
$\mathrm{G} = \begin{bmatrix}1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1\end{bmatrix}$,
parity-check matrix $\mathrm{H} = \begin{bmatrix}1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1\end{bmatrix}$,
and pseudo-inverse $\mathrm{A} = \begin{bmatrix}1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0\end{bmatrix}$. -/
def parityCode42 : BinaryBlockCodeWithPseudoInv 4 2 where
  code := (Matrix.of (fun (i : Fin 2) (j : Fin 4) ↦
    if i.val = j.val ∨ i.val + 2 = j.val then (1 : ZMod 2) else 0)).generatedBy
  k_le_n := by norm_num
  genMat := Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if i.val = j.val ∨ i.val + 2 = j.val then 1 else 0
  isGenerator := Matrix.isGeneratorMatrix_generatedBy _
  checkMat := Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if i.val = j.val ∨ i.val + 2 = j.val then 1 else 0
  isParityCheck := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
    intro x
    rw [Matrix.mem_generatedBy_iff]
    simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Pi.zero_apply]
    constructor
    · rintro ⟨a, ha⟩ j
      fin_cases j <;> simp [← ha, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        CharTwo.add_self_eq_zero]
    · intro h
      have h0 : x 0 + x 2 = 0 := by simpa using h 0
      have h1 : x 1 + x 3 = 0 := by simpa using h 1
      have hx02 : x 0 = x 2 := CharTwo.add_eq_zero.mp h0
      have hx13 : x 1 = x 3 := CharTwo.add_eq_zero.mp h1
      refine ⟨![x 0, x 1], fun i ↦ ?_⟩
      fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx02, hx13]
  pseudoInvMat := Matrix.of fun (i : Fin 2) (j : Fin 4) ↦ if i.val = j.val then 1 else 0
  pseudoInv_mul_genMat_transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

end LinearCodes

end Papers.arxiv_2403_02850
