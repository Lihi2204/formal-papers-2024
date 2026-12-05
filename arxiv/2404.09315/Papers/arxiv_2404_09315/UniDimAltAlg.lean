module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Civino and Valerio Fedele, "Binary bi-braces and applications to cryptography",
arXiv:2404.09315 (v1), https://arxiv.org/abs/2404.09315. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2404_09315.BinaryEquivalences
public import Papers.arxiv_2404_09315.MatrixCongruence

import PaperLib.LinearAlgebra.BilinearForm.CharTwo
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Binary Alternating Algebras of Uni-Dimensional Square

This module formalizes defining matrices of binary alternating algebras over $\mathbb{F}_2$,
alternative $\circ$-differential propagation probabilities across diffusion and key-addition layers,
the semidirect-product automorphism group of binary alternating algebras with uni-dimensional
square ideal $R^2$, their single isomorphism class and explicit block-triangular isomorphism set,
and the concrete $8$-dimensional examples on $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$.

## Main declarations

- **Defining matrices**: `isAlternating_matrixSeqAlg_iff_mem_altBinSubmodule`,
  `binaryAltAlgOfMatrixSeq`, `mem_altBinSubmodule_of_binaryAltAlg_matrixSeq`,
  `binaryAltAlgOfMatrixSeqAlgEquiv`.
- **Alternative $\circ$-differential probabilities**: `circDiffProb`, `circDiffProb_aut`,
  `circDiffProb_addTranslation_self_of_mem_socle`, `keyAddCircDiffProb`,
  `BinaryBiBraceStr.mulRightLinearMap`, `keyAddCircDiffProb_eq_half_of_unidim`.
- **Uni-dimensional $R^2$ structure & block groups**: `existsUnique_nonzero_gen_of_unidim`,
  `unidim_alt_matrixSeqAlg_decomp`, `unidim_alt_of_isSymplecticBin_smul`, `fixGroup`,
  `blockUpperGL`, `unipotentUpperSubgroup`, `unipotentUpperMulEquiv`, `matrixSeqAutSubgroup`,
  `rowActionAlgEquiv`, `matrixSeqAutMulOpEquiv`, `matrixSeqAutMulEquiv`.
- **Semidirect product & single isomorphism class**: `mem_matrixSeqAutSubgroup_unidim_iff`,
  `existsUnique_sympGroup_fixGroup_of_algAut`, `spFixConjAction`, `spFixSemidirectMulEquiv`,
  `spFixSemidirectAlgAutMulEquiv`, `spFixSemidirectBiBraceAutMulEquiv`,
  `isComplement'_autUnipotent_autSpFixDiag`, `nonempty_algEquiv_of_unidim_alt`,
  `exists_unidim_alt_matrixSeqAlg_iff`, `nonempty_algEquiv_of_unidim_alt_abstract`,
  `unidimAlgEquivOfSympIso`, `algEquiv_unidim_iff_exists_sympIsoSet`,
  `existsUnique_sympIsoSet_of_algEquiv`.
- **Concrete $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$ examples**: `ex54B`, `ex54BB`, `ex54B0`,
  `ex540B`, `gl2Swap`, `gl2ShearLower`, `gl2ShearUpper`, `gl2OrderThree`, `fixGroup_ex54_11`,
  `fixGroup_ex54_10`, `fixGroup_ex54_01`, `gl2ShearUpper_not_ex54_iso`, `ex54_iso_transporter_eq`.

## Source correspondence

- `arXiv:2404.09315v1`, `AutBiMinimalU.tex`:
  - `eq:keydiffcirc`, `eq:Uone`, `eq:nox`: `circDiffProb`, `circDiffProb_aut`,
    `circDiffProb_addTranslation_self_of_mem_socle`, `keyAddCircDiffProb_eq_half_of_unidim`.
  - Section 5.0 (`\label{sec:binalg}`): `isAlternating_matrixSeqAlg_iff_mem_altBinSubmodule`,
    `binaryAltAlgOfMatrixSeq`, `mem_altBinSubmodule_of_binaryAltAlg_matrixSeq`.
  - Section 5.2 (`\label{SpFix}`, `\label{singleclass}`, `\label{isouni}`):
    `unidim_alt_matrixSeqAlg_decomp`, `spFixSemidirectMulEquiv`, `spFixSemidirectAlgAutMulEquiv`,
    `nonempty_algEquiv_of_unidim_alt`, `nonempty_algEquiv_of_unidim_alt_abstract`,
    `algEquiv_unidim_iff_exists_sympIsoSet`, `ex54BB`, `ex54B0`, `ex540B`, `fixGroup_ex54_11`,
    `fixGroup_ex54_10`, `fixGroup_ex54_01`.

## Formalization notes

- **Transporter matrix in the $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$ example**
  (`arXiv:2404.09315v1`, Section 5.2, lines 862--863): for $(B, B)$ ($b_1 = (1, 1)$) and $(0, B)$
  ($b_2 = (0, 1)$), $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ (`gl2ShearUpper`) maps
  $(1, 1) \mapsto (1, 0) \neq (0, 1)$ and fixes $(0, 1)$, so it induces an isomorphism in neither
  direction (`gl2ShearUpper_not_ex54_iso`); the transporter $\{D \in \mathrm{GL}_2(\mathbb{F}_2)
  \mid (1, 1) D = (0, 1)\}$ is $\left\{\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},
  \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}\right\}$ (`ex54_iso_transporter_eq`).
-/

public section

open scoped Matrix NonUnitalAlgEquiv

namespace Papers.arxiv_2404_09315

/-! ### 1. Defining Matrices of Binary Alternating Algebras -/

section DefiningMatricesBAA

private lemma zmod2_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (h : x + y = 0) : x = y := by
  have h2 : y + y = 0 := by
    have hz : ((1 : ZMod 2) + 1) • y = 0 := zero_smul (ZMod 2) y
    simpa [add_smul, one_smul] using hz
  calc x = x + (y + y) := by rw [h2, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

/-- `MatrixSeqAlg B` over `ZMod 2` satisfies `x * x = 0` for all `x` iff every `B k ∈ Λ_m`. -/
theorem isAlternating_matrixSeqAlg_iff_mem_altBinSubmodule {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (∀ x : MatrixSeqAlg B, x * x = 0) ↔ ∀ k : Fin d, B k ∈ altBinSubmodule m := by
  refine ⟨fun halt k ↦ ?_, fun hB x ↦ BilinProdAlg.ext rfl (funext fun k ↦ ?_)⟩
  · have hdiag : ∀ x₁, matrixSeqBilin B x₁ x₁ = 0 := fun x₁ ↦
      congrArg BilinProdAlg.snd (halt ⟨x₁, 0⟩)
    have hsymm : ∀ x₁ x₂, matrixSeqBilin B x₁ x₂ = matrixSeqBilin B x₂ x₁ := fun x₁ x₂ ↦ by
      have hpol := halt (⟨x₁, 0⟩ + ⟨x₂, 0⟩)
      rw [add_mul, mul_add, mul_add, halt ⟨x₁, 0⟩, halt ⟨x₂, 0⟩, zero_add, add_zero] at hpol
      exact zmod2_eq_of_add_eq_zero (congrArg BilinProdAlg.snd hpol)
    refine mem_altBinSubmodule_iff.mpr ⟨Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
    · simpa [Matrix.transpose_apply, matrixSeqBilin_apply, Matrix.mulVec_single,
        single_dotProduct] using congrFun (hsymm (Pi.single j 1) (Pi.single i 1)) k
    · simpa [matrixSeqBilin_apply, Matrix.mulVec_single, single_dotProduct] using
        congrFun (hdiag (Pi.single i 1)) k
  · have halt := Matrix.mem_altMatrixSubmodule_iff_isAlt_toBilin'.mp (hB k)
    simpa [BilinProdAlg.snd_mul, matrixSeqBilin_apply, Matrix.toBilin'_apply'] using halt x.fst

/-- Canonical binary alternating algebra structure on `MatrixSeqAlg B` when `∀ k, B k ∈ Λ_m`. -/
def binaryAltAlgOfMatrixSeq {m d : ℕ} {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : ∀ k : Fin d, B k ∈ altBinSubmodule m) : BinaryAltAlgStr (MatrixSeqAlg B) where
  mul x y := x * y; add_mul := add_mul; mul_add := mul_add
  smul_mul := smul_mul_assoc; mul_smul := mul_smul_comm
  mul_mul_left := IsNilpotentClassAtMostTwo.mul_mul_eq_zero
  mul_mul_right := IsNilpotentClassAtMostTwo.mul_mul_eq_zero'
  mul_self := (isAlternating_matrixSeqAlg_iff_mem_altBinSubmodule B).mpr hB

@[simp, grind =] theorem binaryAltAlgOfMatrixSeq_mul_apply {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} (hB : ∀ k : Fin d, B k ∈ altBinSubmodule m)
    (x y : MatrixSeqAlg B) : (binaryAltAlgOfMatrixSeq hB).mul x y = x * y := by rfl

/-- Converse: if `A : BinaryAltAlgStr (MatrixSeqAlg B)` has `A.mul x y = x * y`, then
`B k ∈ altBinSubmodule m`. -/
theorem mem_altBinSubmodule_of_binaryAltAlg_matrixSeq {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} (A : BinaryAltAlgStr (MatrixSeqAlg B))
    (hA : ∀ x y : MatrixSeqAlg B, A.mul x y = x * y) : ∀ k : Fin d, B k ∈ altBinSubmodule m :=
  (isAlternating_matrixSeqAlg_iff_mem_altBinSubmodule B).mp fun x ↦ hA x x ▸ A.mul_self x

/-- Canonical algebra isomorphism `(binaryAltAlgOfMatrixSeq hB).WithAlg ≃ₙₐ[ZMod 2]
MatrixSeqAlg B`. -/
def binaryAltAlgOfMatrixSeqAlgEquiv {m d : ℕ} {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hB : ∀ k : Fin d, B k ∈ altBinSubmodule m) :
    (binaryAltAlgOfMatrixSeq hB).WithAlg ≃ₙₐ[ZMod 2] MatrixSeqAlg B where
  toFun x := x.toR; invFun x := .ofR x; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem binaryAltAlgOfMatrixSeqAlgEquiv_apply {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} (hB : ∀ k : Fin d, B k ∈ altBinSubmodule m)
    (x : (binaryAltAlgOfMatrixSeq hB).WithAlg) :
    binaryAltAlgOfMatrixSeqAlgEquiv hB x = x.toR := by rfl

@[simp, grind =] theorem binaryAltAlgOfMatrixSeqAlgEquiv_symm_apply {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} (hB : ∀ k : Fin d, B k ∈ altBinSubmodule m)
    (x : MatrixSeqAlg B) : (binaryAltAlgOfMatrixSeqAlgEquiv hB).symm x = .ofR x := by rfl

end DefiningMatricesBAA

/-! ### 2. Alternative `∘`-Differential Probabilities -/

section CircDiffProb

private lemma card_filter_const_div {M : Type*} [Fintype M] [Nonempty M] {P : Prop} [Decidable P]
    {p : M → Prop} [DecidablePred p] (hp : ∀ x : M, p x ↔ P) :
    ((Finset.univ.filter p).card : ℚ) / (Fintype.card M : ℚ) = if P then 1 else 0 := by
  have hcard : (Fintype.card M : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases h : P
  · rw [show Finset.univ.filter p = Finset.univ by ext x; simp [hp x, h], Finset.card_univ,
      div_self hcard]; simp [h]
  · rw [show Finset.univ.filter p = ∅ by ext x; simp [hp x, h], Finset.card_empty, Nat.cast_zero,
      zero_div]; simp [h]

/-- Alternative `∘`-differential probability `ℙ_x(f(x) ∘ f(x ∘ Δ_I) = Δ_O)` on a finite bi-brace. -/
noncomputable def circDiffProb {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
    (s : BinaryBiBraceStr M) (f : M → M) (Δ_I Δ_O : M) : ℚ := by
  classical exact ((Finset.univ.filter (fun x : M ↦
    s.circ (f x) (f (s.circ x Δ_I)) = Δ_O)).card : ℚ) / (Fintype.card M : ℚ)

/-- Explicit `Finset.filter` formula for `circDiffProb`. -/
theorem circDiffProb_def {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
    [DecidableEq M] (s : BinaryBiBraceStr M) (f : M → M) (Δ_I Δ_O : M) :
    circDiffProb s f Δ_I Δ_O =
      ((Finset.univ.filter (fun x : M ↦ s.circ (f x) (f (s.circ x Δ_I)) = Δ_O)).card : ℚ) /
        (Fintype.card M : ℚ) := by
  unfold circDiffProb; congr 2; exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- For `μ ∈ autBinaryBiBrace s`, `μ(x) ∘ μ(x ∘ Δ_I) = Δ_O` iff `μ(Δ_I) = Δ_O`. -/
theorem autBinaryBiBrace_circ_diff_eq_iff {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (s : BinaryBiBraceStr M) {μ : Equiv.Perm M} (hμ : μ ∈ autBinaryBiBrace s) (x Δ_I Δ_O : M) :
    s.circ (μ x) (μ (s.circ x Δ_I)) = Δ_O ↔ μ Δ_I = Δ_O := by
  rw [← hμ.2 x (s.circ x Δ_I), ← s.circ_assoc, s.circ_self, s.zero_circ]

/-- Deterministic `∘`-differential propagation through `μ ∈ autBinaryBiBrace s`. -/
theorem circDiffProb_aut {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Fintype M]
    [DecidableEq M] (s : BinaryBiBraceStr M) {μ : Equiv.Perm M} (hμ : μ ∈ autBinaryBiBrace s)
    (Δ_I Δ_O : M) : circDiffProb s μ Δ_I Δ_O = if μ Δ_I = Δ_O then 1 else 0 := by
  rw [circDiffProb_def]
  exact card_filter_const_div fun x ↦ autBinaryBiBrace_circ_diff_eq_iff s hμ x Δ_I Δ_O

/-- Weak-key propagation: for `k ∈ s.socle`, `addTranslation k` preserves `Δ` with probability
`1`. -/
theorem circDiffProb_addTranslation_of_mem_socle {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Fintype M] [DecidableEq M] (s : BinaryBiBraceStr M) {k : M} (hk : k ∈ s.socle)
    (Δ Δ_O : M) : circDiffProb s (addTranslation k) Δ Δ_O = if Δ = Δ_O then 1 else 0 := by
  rw [circDiffProb_def]
  have hmul : s.mul k Δ = 0 := s.mul_comm k Δ ▸ s.mem_socle_iff_mul_eq_zero.mp hk Δ
  exact card_filter_const_div fun x ↦ by
    rw [addTranslation_apply, addTranslation_apply, s.key_add_diff_circ, hmul, add_zero]

/-- Weak-key self-propagation: if `k ∈ s.socle`, `circDiffProb s (addTranslation k) Δ Δ = 1`. -/
theorem circDiffProb_addTranslation_self_of_mem_socle {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [Fintype M] (s : BinaryBiBraceStr M) {k : M} (hk : k ∈ s.socle) (Δ : M) :
    circDiffProb s (addTranslation k) Δ Δ = 1 := by
  classical simp [circDiffProb_addTranslation_of_mem_socle s hk]

/-- Weak-key off-diagonal vanishing: if `k ∈ s.socle` and `Δ_O ≠ Δ`, the probability is `0`. -/
theorem circDiffProb_addTranslation_of_mem_socle_of_ne {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [Fintype M] (s : BinaryBiBraceStr M) {k : M} (hk : k ∈ s.socle)
    {Δ Δ_O : M} (hne : Δ_O ≠ Δ) : circDiffProb s (addTranslation k) Δ Δ_O = 0 := by
  classical simp [circDiffProb_addTranslation_of_mem_socle s hk, hne.symm]

/-- Joint `(x, k)` alternative differential probability across key addition on a finite bi-brace. -/
noncomputable def keyAddCircDiffProb {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R]
    (s : BinaryBiBraceStr R) (Δ_I Δ_O : R) : ℚ := by
  classical exact ((Finset.univ.filter (fun p : R × R ↦
    s.circ (p.1 + p.2) (s.circ p.1 Δ_I + p.2) = Δ_O)).card : ℚ) / (Fintype.card (R × R) : ℚ)

/-- Explicit `Finset.filter` formula for `keyAddCircDiffProb`. -/
theorem keyAddCircDiffProb_def {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] [Fintype R]
    [DecidableEq R] (s : BinaryBiBraceStr R) (Δ_I Δ_O : R) :
    keyAddCircDiffProb s Δ_I Δ_O =
      ((Finset.univ.filter (fun p : R × R ↦
        s.circ (p.1 + p.2) (s.circ p.1 Δ_I + p.2) = Δ_O)).card : ℚ) /
        (Fintype.card (R × R) : ℚ) := by
  unfold keyAddCircDiffProb; congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- `keyAddCircDiffProb` equals the uniform-`k` probability of `Δ_I + k · Δ_I = Δ_O`. -/
theorem keyAddCircDiffProb_eq_key_prob {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    [Fintype R] [DecidableEq R] (s : BinaryBiBraceStr R) (Δ_I Δ_O : R) :
    keyAddCircDiffProb s Δ_I Δ_O =
      ((Finset.univ.filter (fun k : R ↦ Δ_I + s.mul k Δ_I = Δ_O)).card : ℚ) /
        (Fintype.card R : ℚ) := by
  rw [keyAddCircDiffProb_def]
  have hprod : Finset.univ.filter
      (fun p : R × R ↦ s.circ (p.1 + p.2) (s.circ p.1 Δ_I + p.2) = Δ_O) =
      Finset.univ ×ˢ Finset.univ.filter (fun k : R ↦ Δ_I + s.mul k Δ_I = Δ_O) := by
    ext ⟨x, k⟩; simp [s.key_add_diff_circ]
  have hcard : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  push_cast; exact mul_div_mul_left _ _ hcard

/-- Right-multiplication linear map `k ↦ k · Δ` associated to a binary bi-brace `s`. -/
def BinaryBiBraceStr.mulRightLinearMap {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    (s : BinaryBiBraceStr R) (Δ : R) : R →ₗ[ZMod 2] R where
  toFun k := s.mul k Δ; map_add' k₁ k₂ := s.add_mul k₁ k₂ Δ; map_smul' δ k := s.smul_mul δ k Δ

@[simp, grind =] theorem BinaryBiBraceStr.mulRightLinearMap_apply {R : Type*} [AddCommGroup R]
    [Module (ZMod 2) R] (s : BinaryBiBraceStr R) (Δ k : R) :
    s.mulRightLinearMap Δ k = s.mul k Δ := by rfl

/-- When `k ↦ s.mul k Δ` has `1`-dimensional image over `ZMod 2`,
`keyAddCircDiffProb s Δ Δ = 1 / 2`. -/
theorem keyAddCircDiffProb_eq_half_of_finrank_range_eq_one {R : Type*} [AddCommGroup R]
    [Module (ZMod 2) R] [Fintype R] (s : BinaryBiBraceStr R) {Δ : R}
    (hrange : Module.finrank (ZMod 2) (LinearMap.range (s.mulRightLinearMap Δ)) = 1) :
    keyAddCircDiffProb s Δ Δ = 1 / 2 := by
  classical
  rw [keyAddCircDiffProb_eq_key_prob]
  let L := s.mulRightLinearMap Δ
  have hfilt : (Finset.univ.filter (fun k : R ↦ Δ + s.mul k Δ = Δ)).card =
      Fintype.card (LinearMap.ker L) := by
    simp_rw [show ∀ k : R, (Δ + s.mul k Δ = Δ) ↔ k ∈ LinearMap.ker L from
      fun k ↦ by simp [L, LinearMap.mem_ker]]
    exact (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
  have hdim := LinearMap.finrank_range_add_finrank_ker L; rw [hrange] at hdim
  have hR : Fintype.card R = 2 ^ Module.finrank (ZMod 2) R := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := R)
  have hK : Fintype.card (LinearMap.ker L) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
  have htwo : Fintype.card R = Fintype.card (LinearMap.ker L) * 2 := by
    rw [hR, hK, ← hdim, add_comm, pow_succ]
  have hK_ne : (Fintype.card (LinearMap.ker L) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hfilt, htwo, Nat.cast_mul, Nat.cast_ofNat]; simpa using mul_div_mul_left (1 : ℚ) 2 hK_ne

/-- When `finrank R^2 = 1`, every `Δ ∉ s.socle` propagates to `Δ` across uniform key addition with
probability `1 / 2`. -/
theorem keyAddCircDiffProb_eq_half_of_unidim {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
    [Fintype R] (s : BinaryBiBraceStr R)
    (hdim : Module.finrank (ZMod 2) (binaryBiBraceEquivBinaryAltAlg s).squareSubmodule = 1)
    {Δ : R} (hΔ : Δ ∉ s.socle) : keyAddCircDiffProb s Δ Δ = 1 / 2 := by
  refine keyAddCircDiffProb_eq_half_of_finrank_range_eq_one s ?_
  have hle : LinearMap.range (s.mulRightLinearMap Δ) ≤
      (binaryBiBraceEquivBinaryAltAlg s).squareSubmodule := by
    rintro _ ⟨k, rfl⟩; exact (binaryBiBraceEquivBinaryAltAlg s).mul_mem_squareSubmodule k Δ
  have hle_dim : Module.finrank (ZMod 2) (LinearMap.range (s.mulRightLinearMap Δ)) ≤ 1 := by
    simpa [hdim] using Submodule.finrank_mono hle
  have hex : ∃ x : LinearMap.range (s.mulRightLinearMap Δ), x ≠ 0 := by
    by_contra hall; push Not at hall; apply hΔ; rw [s.mem_socle_iff_mul_eq_zero]; intro k
    exact congrArg Subtype.val (hall ⟨s.mulRightLinearMap Δ k, LinearMap.mem_range_self _ k⟩)
  have hpos := Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2).mpr hex
  omega

end CircDiffProb

/-! ### 3. Uni-Dimensional `R^2` Structure, `Fix(b)`, and Block Matrix Subgroups -/

section UniDimSetup

private lemma eq_zero_or_eq_of_mem_span_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v x : V} (hx : x ∈ Submodule.span (ZMod 2) ({v} : Set V)) : x = 0 ∨ x = v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  fin_cases c
  · exact Or.inl (zero_smul (ZMod 2) v)
  · exact Or.inr (one_smul (ZMod 2) v)

private lemma squareSubmodule_eq_span_of_smul {m d : ℕ}
    {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    {b : Fin d → ZMod 2} (hB₀ : B₀ ≠ 0) (hB : ∀ k, B k = b k • B₀) :
    NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B) =
      Submodule.span (ZMod 2) ({(⟨0, b⟩ : MatrixSeqAlg B)} : Set (MatrixSeqAlg B)) := by
  refine le_antisymm ?_ ?_
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y _; rw [Submodule.mem_span_singleton]
    refine ⟨dotProduct x.fst (B₀ *ᵥ y.fst), BilinProdAlg.ext (by simp) (funext fun k ↦ ?_)⟩
    simp [BilinProdAlg.snd_mul, matrixSeqBilin_apply, hB k, Matrix.smul_mulVec, dotProduct_smul,
      mul_comm]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    obtain ⟨p, q, hpq⟩ : ∃ p q : Fin m, B₀ p q ≠ 0 := by
      by_contra hall; push Not at hall; exact hB₀ (Matrix.ext hall)
    have hmul : (⟨Pi.single p 1, 0⟩ : MatrixSeqAlg B) * ⟨Pi.single q 1, 0⟩ = ⟨0, b⟩ :=
      BilinProdAlg.ext rfl (funext fun k ↦ by
        simp [BilinProdAlg.snd_mul, matrixSeqBilin_apply, hB k, Matrix.mulVec_single,
          single_dotProduct, zmod2_eq_one_of_ne_zero hpq])
    exact hmul ▸ NonAssocAlgebra.mul_mem_squareSubmodule _ _

/-- In `MatrixSeqAlg B` over `ZMod 2` with `finrank R^2 = 1`, there is a unique nonzero matrix `B₀`
whose `ZMod 2`-span contains every `B k`. -/
theorem existsUnique_nonzero_gen_of_unidim {m d : ℕ} {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hdim : Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B)) = 1) :
    ∃! B₀ : Matrix (Fin m) (Fin m) (ZMod 2),
      B₀ ≠ 0 ∧ ∀ k : Fin d, B k ∈ Submodule.span (ZMod 2) ({B₀} : Set _) := by
  let S := Submodule.span (ZMod 2) (Set.range B)
  have hS : Module.finrank (ZMod 2) S = 1 := by rwa [← finrank_squareSubmodule_matrixSeqAlg B]
  obtain ⟨v, hv0, hv_span⟩ := finrank_eq_one_iff'.mp hS
  refine ⟨v.1, ⟨fun h0 ↦ hv0 (Subtype.ext h0), fun k ↦ ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := hv_span ⟨B k, Submodule.subset_span ⟨k, rfl⟩⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
  · rintro B₁ ⟨-, hspan₁⟩
    have hle : S ≤ Submodule.span (ZMod 2) ({B₁} : Set _) :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hspan₁ k)
    exact ((eq_zero_or_eq_of_mem_span_zmod2 (hle v.2)).resolve_left
      (fun h0 ↦ hv0 (Subtype.ext h0))).symm

/-- Structural decomposition of a nondegenerate binary alternating algebra `MatrixSeqAlg B` with
uni-dimensional `R^2`: the unique nonzero generator `B₀` is symplectic (`Even m`, `0 < m`) and
there is a unique `b ≠ 0` (`0 < d`) with `B k = b k • B₀` and `R^2 = span {⟨0, b⟩}`. -/
theorem unidim_alt_matrixSeqAlg_decomp {m d : ℕ} {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hAlt : ∀ k : Fin d, B k ∈ altBinSubmodule m) (hnd : IsNondegenerateBilinMap (matrixSeqBilin B))
    (hdim : Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B)) = 1) :
    ∃ B₀ : Matrix (Fin m) (Fin m) (ZMod 2),
      B₀ ≠ 0 ∧ IsSymplecticBin B₀ ∧ Even m ∧ 0 < m ∧
        (∀ k : Fin d, B k ∈ Submodule.span (ZMod 2) ({B₀} : Set _)) ∧
        ∃! b : Fin d → ZMod 2,
          b ≠ 0 ∧ 0 < d ∧ (∀ k : Fin d, B k = b k • B₀) ∧
            NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B) =
              Submodule.span (ZMod 2) ({(⟨0, b⟩ : MatrixSeqAlg B)} : Set _) := by
  obtain ⟨B₀, ⟨hB₀_ne, hspan⟩, -⟩ := existsUnique_nonzero_gen_of_unidim hdim
  obtain ⟨b, hb_eq⟩ := exists_smul_eq_of_mem_span_singleton hspan
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have hbot : Submodule.span (ZMod 2) (Set.range B) = ⊥ := Submodule.span_eq_bot.mpr
      (by rintro _ ⟨k, rfl⟩; rw [hb_eq k, hb0, Pi.zero_apply, zero_smul])
    have h0 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range B)) = 0 := by
      rw [hbot, finrank_bot]
    rw [← finrank_squareSubmodule_matrixSeqAlg B, hdim] at h0; omega
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hb_ne
  have hB₀_alt : B₀ ∈ altBinSubmodule m :=
    (show B₀ = B k₀ by simpa [zmod2_eq_one_of_ne_zero hk₀] using (hb_eq k₀).symm) ▸ hAlt k₀
  have hSymp : IsSymplecticBin B₀ :=
    ⟨hB₀_alt, rank_eq_of_unidim_refl b hb_eq (Or.inl (mem_altBinSubmodule_iff.mp hB₀_alt).1) hnd⟩
  have hm_pos : 0 < m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    exact hB₀_ne (Subsingleton.elim B₀ 0)
  refine ⟨B₀, hB₀_ne, hSymp, even_of_isSymplecticBin hSymp, hm_pos, hspan,
    ⟨b, ⟨hb_ne, Fin.pos k₀, hb_eq, squareSubmodule_eq_span_of_smul hB₀_ne hb_eq⟩, ?_⟩⟩
  rintro b' ⟨-, -, hb'_eq, -⟩
  obtain ⟨p, q, hpq⟩ : ∃ p q : Fin m, B₀ p q ≠ 0 := by
    by_contra hall; push Not at hall; exact hB₀_ne (Matrix.ext hall)
  ext k; have hk := congrFun (congrFun ((hb'_eq k).symm.trans (hb_eq k)) p) q
  simp only [Matrix.smul_apply, smul_eq_mul] at hk; exact mul_right_cancel₀ hpq hk

/-- Converse: if `IsSymplecticBin B₀`, `0 < m`, `b ≠ 0`, and `B k = b k • B₀`, then `MatrixSeqAlg B`
is a nondegenerate binary alternating algebra with `R^2 = span {⟨0, b⟩}` of dimension `1`. -/
theorem unidim_alt_of_isSymplecticBin_smul {m d : ℕ}
    {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)} {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    {b : Fin d → ZMod 2} (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0)
    (hB : ∀ k : Fin d, B k = b k • B₀) :
    (∀ k : Fin d, B k ∈ altBinSubmodule m) ∧ IsNondegenerateBilinMap (matrixSeqBilin B) ∧
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B) =
        Submodule.span (ZMod 2) ({(⟨0, b⟩ : MatrixSeqAlg B)} : Set _) ∧
      Module.finrank (ZMod 2)
        (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B)) = 1 := by
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by have hr := hSymp.2; rw [h0, Matrix.rank_zero] at hr; omega
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hb
  have hndB₀ := rank_eq_iff_nondegenerate_toBilin'.mp hSymp.2
  have hnd : IsNondegenerateBilinMap (matrixSeqBilin B) := fun x hx ↦ hndB₀.1 x fun y ↦ by
    simpa [matrixSeqBilin_apply, hB k₀, zmod2_eq_one_of_ne_zero hk₀, Matrix.toBilin'_apply'] using
      congrFun (hx y).1 k₀
  have hsq := squareSubmodule_eq_span_of_smul hB₀_ne hB
  have hb_ne : (⟨0, b⟩ : MatrixSeqAlg B) ≠ 0 := fun h0 ↦ hb (congrArg BilinProdAlg.snd h0)
  exact ⟨fun k ↦ hB k ▸ (altBinSubmodule m).smul_mem (b k) hSymp.1, hnd, hsq,
    by rw [hsq, finrank_span_singleton hb_ne]⟩

/-- Stabilizer subgroup `Fix(b) = {D ∈ GL(d, 𝔽₂) | b D = b}`. -/
def fixGroup {d : ℕ} (b : Fin d → ZMod 2) : Subgroup (GL (Fin d) (ZMod 2)) where
  carrier := {D : GL (Fin d) (ZMod 2) | b ᵥ* D.val = b}
  one_mem' := Matrix.vecMul_one b
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change b ᵥ* (D₁.val * D₂.val) = b; rw [← Matrix.vecMul_vecMul, h₁, h₂]
  inv_mem' {D} hD := by
    change b ᵥ* D.inv = b
    calc b ᵥ* D.inv = (b ᵥ* D.val) ᵥ* D.inv := by rw [hD]
      _ = b ᵥ* (D.val * D.inv) := Matrix.vecMul_vecMul b D.val D.inv
      _ = b := by simp

/-- Definitional carrier formula for `fixGroup`. -/
theorem fixGroup_def {d : ℕ} (b : Fin d → ZMod 2) :
    (fixGroup b : Set (GL (Fin d) (ZMod 2))) = {D | b ᵥ* D.val = b} := by rfl

@[simp, grind =] theorem mem_fixGroup_iff {d : ℕ} {b : Fin d → ZMod 2}
    {D : GL (Fin d) (ZMod 2)} : D ∈ fixGroup b ↔ b ᵥ* D.val = b := by rfl

private lemma blockUpperMatrix_eq_fromBlocks {F : Type*} [Field F] {m d : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin m) (Fin d) F) (D : Matrix (Fin d) (Fin d) F) :
    blockUpperMatrix A C D = Matrix.fromBlocks A C 0 D := by
  ext (i | i) (j | j) <;> simp

private lemma toBlocks_blockUpperMatrix {F : Type*} [Field F] {m d : ℕ}
    (A : Matrix (Fin m) (Fin m) F) (C : Matrix (Fin m) (Fin d) F) (D : Matrix (Fin d) (Fin d) F) :
    (blockUpperMatrix A C D).toBlocks₁₁ = A ∧ (blockUpperMatrix A C D).toBlocks₁₂ = C ∧
      (blockUpperMatrix A C D).toBlocks₂₁ = 0 ∧ (blockUpperMatrix A C D).toBlocks₂₂ = D := by
  rw [blockUpperMatrix_eq_fromBlocks]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- Invertible upper block-triangular matrix `[[A, C], [0, D]]` in `GL (Fin m ⊕ Fin d) F`. -/
def blockUpperGL {F : Type*} [Field F] {m d : ℕ} (A : GL (Fin m) F)
    (C : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) : GL (Fin m ⊕ Fin d) F where
  val := blockUpperMatrix A.val C D.val
  inv := blockUpperMatrix A.inv (-A.inv * C * D.inv) D.inv
  val_inv := by
    rw [blockUpperMatrix_eq_fromBlocks, blockUpperMatrix_eq_fromBlocks]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      A.val_inv, D.val_inv]
    have htop : A.val * (-A.inv * C * D.inv) + C * D.inv = 0 := by
      calc A.val * (-A.inv * C * D.inv) + C * D.inv
          = -(A.val * A.inv) * C * D.inv + C * D.inv := by
            simp [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
        _ = 0 := by simp
    rw [htop, Matrix.fromBlocks_one]
  inv_val := by
    rw [blockUpperMatrix_eq_fromBlocks, blockUpperMatrix_eq_fromBlocks]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      A.inv_val, D.inv_val]
    have htop : A.inv * C + -A.inv * C * D.inv * D.val = 0 := by
      calc A.inv * C + -A.inv * C * D.inv * D.val
          = A.inv * C + -(A.inv * C * (D.inv * D.val)) := by simp [Matrix.mul_assoc, Matrix.neg_mul]
        _ = 0 := by simp
    rw [htop, Matrix.fromBlocks_one]

@[simp, grind =] theorem val_blockUpperGL {F : Type*} [Field F] {m d : ℕ} (A : GL (Fin m) F)
    (C : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    (blockUpperGL A C D : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F) =
      blockUpperMatrix A.val C D.val := by rfl

@[simp, grind =] theorem blockUpperGL_one {F : Type*} [Field F] {m d : ℕ} :
    blockUpperGL (1 : GL (Fin m) F) (0 : Matrix (Fin m) (Fin d) F) (1 : GL (Fin d) F) = 1 := by
  apply Units.ext; exact (blockUpperMatrix_eq_fromBlocks 1 0 1).trans Matrix.fromBlocks_one

@[simp, grind =] theorem blockUpperGL_mul {F : Type*} [Field F] {m d : ℕ}
    (A₁ A₂ : GL (Fin m) F) (C₁ C₂ : Matrix (Fin m) (Fin d) F) (D₁ D₂ : GL (Fin d) F) :
    blockUpperGL A₁ C₁ D₁ * blockUpperGL A₂ C₂ D₂ =
      blockUpperGL (A₁ * A₂) (A₁.val * C₂ + C₁ * D₂.val) (D₁ * D₂) := by
  apply Units.ext
  simp [val_blockUpperGL, blockUpperMatrix_eq_fromBlocks, Matrix.fromBlocks_multiply]

@[simp, grind =] theorem blockUpperGL_inv {F : Type*} [Field F] {m d : ℕ}
    (A : GL (Fin m) F) (C : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    (blockUpperGL A C D)⁻¹ = blockUpperGL A⁻¹ (-A.inv * C * D.inv) D⁻¹ := by apply Units.ext; rfl

/-- `blockUpperGL` is injective in `(A, C, D)`. -/
theorem blockUpperGL_inj {F : Type*} [Field F] {m d : ℕ}
    {A₁ A₂ : GL (Fin m) F} {C₁ C₂ : Matrix (Fin m) (Fin d) F} {D₁ D₂ : GL (Fin d) F} :
    blockUpperGL A₁ C₁ D₁ = blockUpperGL A₂ C₂ D₂ ↔ A₁ = A₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl, rfl⟩ ↦ rfl⟩
  have hv := congrArg Units.val h; rw [val_blockUpperGL, val_blockUpperGL] at hv
  obtain ⟨h11, h12, -, h22⟩ := toBlocks_blockUpperMatrix A₁.val C₁ D₁.val
  obtain ⟨k11, k12, -, k22⟩ := toBlocks_blockUpperMatrix A₂.val C₂ D₂.val
  exact ⟨Units.ext (h11.symm.trans ((congrArg Matrix.toBlocks₁₁ hv).trans k11)),
    h12.symm.trans ((congrArg Matrix.toBlocks₁₂ hv).trans k12),
    Units.ext (h22.symm.trans ((congrArg Matrix.toBlocks₂₂ hv).trans k22))⟩

/-- Right row-action by `blockUpperGL A C D` coincides with `blockUpperLinearEquiv`. -/
@[simp, grind =] theorem rowActionLinearEquiv_blockUpperGL {F : Type*} [Field F] {m d : ℕ}
    (B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F)
    (A : GL (Fin m) F) (C : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F) :
    rowActionLinearEquiv B₁ B₂ (blockUpperGL A C D) = blockUpperLinearEquiv B₁ B₂ A C D := by
  obtain ⟨h11, h12, h21, h22⟩ := toBlocks_blockUpperMatrix A.val C D.val
  ext a : 1; exact BilinProdAlg.ext (by simp [h11, h21]) (by simp [h12, h22])

/-- Every `M ∈ GL(m + d, F)` with `M.val.toBlocks₂₁ = 0` equals `blockUpperGL A C D`. -/
theorem exists_blockUpperGL_of_toBlocks₂₁_eq_zero {F : Type*} [Field F] {m d : ℕ}
    {M : GL (Fin m ⊕ Fin d) F} (h21 : M.val.toBlocks₂₁ = 0) :
    ∃ (A : GL (Fin m) F) (C : Matrix (Fin m) (Fin d) F) (D : GL (Fin d) F),
      M = blockUpperGL A C D := by
  have hvb : M.val = Matrix.fromBlocks M.val.toBlocks₁₁ M.val.toBlocks₁₂ 0 M.val.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.val, h21]
  have hmul : Matrix.fromBlocks M.val.toBlocks₁₁ M.val.toBlocks₁₂ 0 M.val.toBlocks₂₂ *
      Matrix.fromBlocks M.inv.toBlocks₁₁ M.inv.toBlocks₁₂ M.inv.toBlocks₂₁ M.inv.toBlocks₂₂ =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [← hvb, Matrix.fromBlocks_toBlocks M.inv, M.val_inv, Matrix.fromBlocks_one]
  rw [Matrix.fromBlocks_multiply] at hmul
  have hDR : M.val.toBlocks₂₂ * M.inv.toBlocks₂₁ = 0 := by
    have h := congrArg Matrix.toBlocks₂₁ hmul
    simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.zero_mul, zero_add] at h; exact h
  have hDS : M.val.toBlocks₂₂ * M.inv.toBlocks₂₂ = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ hmul
    simp only [Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add] at h; exact h
  have hSD : M.inv.toBlocks₂₂ * M.val.toBlocks₂₂ = 1 := mul_eq_one_comm.mp hDS
  have hR0 : M.inv.toBlocks₂₁ = 0 := by
    rw [← Matrix.one_mul M.inv.toBlocks₂₁, ← hSD, Matrix.mul_assoc, hDR, Matrix.mul_zero]
  have hAP : M.val.toBlocks₁₁ * M.inv.toBlocks₁₁ = 1 := by
    have h := congrArg Matrix.toBlocks₁₁ hmul
    simp only [Matrix.toBlocks_fromBlocks₁₁, hR0, Matrix.mul_zero, add_zero] at h; exact h
  exact ⟨⟨M.val.toBlocks₁₁, M.inv.toBlocks₁₁, hAP, mul_eq_one_comm.mp hAP⟩, M.val.toBlocks₁₂,
    ⟨M.val.toBlocks₂₂, M.inv.toBlocks₂₂, hDS, hSD⟩,
    Units.ext (hvb.trans (blockUpperMatrix_eq_fromBlocks _ _ _).symm)⟩

/-- Unipotent upper-triangular subgroup `{[[1_m, C], [0, 1_d]] | C ∈ 𝔽₂^{m×d}}`. -/
def unipotentUpperSubgroup (m d : ℕ) : Subgroup (GL (Fin m ⊕ Fin d) (ZMod 2)) where
  carrier := {M | ∃ C : Matrix (Fin m) (Fin d) (ZMod 2), M = blockUpperGL 1 C 1}
  one_mem' := ⟨0, blockUpperGL_one.symm⟩
  mul_mem' := by rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩; exact ⟨C₂ + C₁, by simp [blockUpperGL_mul]⟩
  inv_mem' := by rintro _ ⟨C, rfl⟩; exact ⟨-C, by simp [blockUpperGL_inv]⟩

@[simp, grind =] theorem mem_unipotentUpperSubgroup_iff {m d : ℕ}
    {M : GL (Fin m ⊕ Fin d) (ZMod 2)} :
    M ∈ unipotentUpperSubgroup m d ↔
      ∃ C : Matrix (Fin m) (Fin d) (ZMod 2), M = blockUpperGL 1 C 1 := by rfl

/-- Group isomorphism `Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2)) ≃*
unipotentUpperSubgroup m d`. -/
def unipotentUpperMulEquiv (m d : ℕ) :
    Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2)) ≃* unipotentUpperSubgroup m d where
  toFun x := ⟨blockUpperGL 1 x.toAdd 1, ⟨x.toAdd, rfl⟩⟩
  invFun M := Multiplicative.ofAdd M.1.val.toBlocks₁₂
  left_inv x := by simp [(toBlocks_blockUpperMatrix 1 x.toAdd 1).2.1]
  right_inv := by
    rintro ⟨_, ⟨C, rfl⟩⟩; exact Subtype.ext (by simp [(toBlocks_blockUpperMatrix 1 C 1).2.1])
  map_mul' x y := Subtype.ext (by simp [blockUpperGL_mul, add_comm])

@[simp, grind =] theorem unipotentUpperMulEquiv_apply {m d : ℕ}
    (x : Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2))) :
    ((unipotentUpperMulEquiv m d x : unipotentUpperSubgroup m d) :
      GL (Fin m ⊕ Fin d) (ZMod 2)) = blockUpperGL 1 x.toAdd 1 := by rfl

@[simp, grind =] theorem unipotentUpperMulEquiv_symm_apply {m d : ℕ}
    (M : unipotentUpperSubgroup m d) :
    (unipotentUpperMulEquiv m d).symm M = Multiplicative.ofAdd M.1.val.toBlocks₁₂ := by rfl

private def sumVecEquiv {F : Type*} [Field F] {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F) :
    MatrixSeqAlg B ≃ₗ[F] (Fin m ⊕ Fin d → F) where
  toFun a := Sum.elim a.fst a.snd; invFun v := ⟨v ∘ Sum.inl, v ∘ Sum.inr⟩
  left_inv _ := BilinProdAlg.ext rfl rfl; right_inv v := funext fun i ↦ by cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by cases i <;> rfl

private lemma sumVecEquiv_rowAction {F : Type*} [Field F] {m d : ℕ}
    (B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F) (M : GL (Fin m ⊕ Fin d) F) (a : MatrixSeqAlg B₁) :
    sumVecEquiv B₂ (rowActionLinearEquiv B₁ B₂ M a) = sumVecEquiv B₁ a ᵥ* M.val := by
  ext i; cases i <;> simp [sumVecEquiv, rowActionLinearEquiv_apply_fst,
    rowActionLinearEquiv_apply_snd, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]

private lemma rowActionLinearEquiv_mul_apply {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) (M₁ M₂ : GL (Fin m ⊕ Fin d) F) (a : MatrixSeqAlg B) :
    rowActionLinearEquiv B B (M₁ * M₂) a =
      rowActionLinearEquiv B B M₂ (rowActionLinearEquiv B B M₁ a) :=
  (sumVecEquiv B).injective (by simp [sumVecEquiv_rowAction, Matrix.vecMul_vecMul])

/-- Matrix automorphism subgroup of `GL (Fin m ⊕ Fin d) F` preserving multiplication on
`MatrixSeqAlg B`. -/
def matrixSeqAutSubgroup {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) : Subgroup (GL (Fin m ⊕ Fin d) F) where
  carrier := {M | ∀ x y : MatrixSeqAlg B,
    rowActionLinearEquiv B B M (x * y) =
      rowActionLinearEquiv B B M x * rowActionLinearEquiv B B M y}
  one_mem' x y := by
    have hid : ∀ a, rowActionLinearEquiv B B 1 a = a := fun a ↦
      (sumVecEquiv B).injective (by simp [sumVecEquiv_rowAction])
    simp [hid]
  mul_mem' {M₁ M₂} h₁ h₂ x y := by
    rw [rowActionLinearEquiv_mul_apply, h₁ x y, h₂, ← rowActionLinearEquiv_mul_apply,
      ← rowActionLinearEquiv_mul_apply]
  inv_mem' {M} hM x y := by
    apply (rowActionLinearEquiv B B M).injective
    have hinv : ∀ a, rowActionLinearEquiv B B M (rowActionLinearEquiv B B M⁻¹ a) = a := fun a ↦ by
      rw [← rowActionLinearEquiv_mul_apply, inv_mul_cancel]
      exact (sumVecEquiv B).injective (by simp [sumVecEquiv_rowAction])
    rw [hinv, hM, hinv, hinv]

@[simp, grind =] theorem mem_matrixSeqAutSubgroup_iff {F : Type*} [Field F] {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} {M : GL (Fin m ⊕ Fin d) F} :
    M ∈ matrixSeqAutSubgroup B ↔ ∀ x y : MatrixSeqAlg B,
      rowActionLinearEquiv B B M (x * y) =
        rowActionLinearEquiv B B M x * rowActionLinearEquiv B B M y := by rfl

/-- Right row-action algebra automorphism of `MatrixSeqAlg B` induced by
`M ∈ matrixSeqAutSubgroup B`. -/
def rowActionAlgEquiv {F : Type*} [Field F] {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (M : matrixSeqAutSubgroup B) :
    MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg B where
  toFun := rowActionLinearEquiv B B M.1; invFun := (rowActionLinearEquiv B B M.1).symm
  left_inv := (rowActionLinearEquiv B B M.1).left_inv
  right_inv := (rowActionLinearEquiv B B M.1).right_inv
  map_add' := (rowActionLinearEquiv B B M.1).map_add
  map_smul' := (rowActionLinearEquiv B B M.1).map_smul; map_mul' := M.2

@[simp, grind =] theorem rowActionAlgEquiv_apply {F : Type*} [Field F] {m d : ℕ}
    {B : Fin d → Matrix (Fin m) (Fin m) F} (M : matrixSeqAutSubgroup B) (a : MatrixSeqAlg B) :
    rowActionAlgEquiv M a = rowActionLinearEquiv B B M.1 a := by rfl

private def mkMatOfLinearEquiv {F : Type*} [Field F] {m d : ℕ}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F}
    (e : MatrixSeqAlg B₁ ≃ₗ[F] MatrixSeqAlg B₂) : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) F :=
  Matrix.of fun i j ↦ sumVecEquiv B₂ (e ((sumVecEquiv B₁).symm (Pi.single i 1))) j

private lemma sumVecEquiv_eq_vecMul_mkMat {F : Type*} [Field F] {m d : ℕ}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F}
    (e : MatrixSeqAlg B₁ ≃ₗ[F] MatrixSeqAlg B₂) (a : MatrixSeqAlg B₁) :
    sumVecEquiv B₂ (e a) = sumVecEquiv B₁ a ᵥ* mkMatOfLinearEquiv e := by
  let L := (sumVecEquiv B₁).symm.trans (e.trans (sumVecEquiv B₂))
  have hv : sumVecEquiv B₁ a = ∑ i : Fin m ⊕ Fin d, sumVecEquiv B₁ a i • Pi.single i (1 : F) := by
    ext j; simp [Pi.single_apply]
  change L (sumVecEquiv B₁ a) = _; conv_lhs => rw [hv, map_sum]
  ext j; simp [L, map_smul, mkMatOfLinearEquiv, Matrix.vecMul, dotProduct]

private def glOfLinearEquiv {F : Type*} [Field F] {m d : ℕ}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F}
    (e : MatrixSeqAlg B₁ ≃ₗ[F] MatrixSeqAlg B₂) : GL (Fin m ⊕ Fin d) F :=
  have hmul : ∀ {C₁ C₂ : Fin d → Matrix (Fin m) (Fin m) F}
      (f : MatrixSeqAlg C₁ ≃ₗ[F] MatrixSeqAlg C₂),
      mkMatOfLinearEquiv f * mkMatOfLinearEquiv f.symm = 1 := fun f ↦ Matrix.ext fun i j ↦ by
    have h := congrFun
      (sumVecEquiv_eq_vecMul_mkMat f.symm (f ((sumVecEquiv _).symm (Pi.single i 1)))) j
    rw [f.symm_apply_apply, LinearEquiv.apply_symm_apply, sumVecEquiv_eq_vecMul_mkMat f,
      Matrix.vecMul_vecMul, LinearEquiv.apply_symm_apply] at h
    simpa [Matrix.single_vecMul, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  ⟨mkMatOfLinearEquiv e, mkMatOfLinearEquiv e.symm, hmul e, hmul e.symm⟩

private lemma rowActionLinearEquiv_glOfLinearEquiv {F : Type*} [Field F] {m d : ℕ}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F} (e : MatrixSeqAlg B₁ ≃ₗ[F] MatrixSeqAlg B₂) :
    rowActionLinearEquiv B₁ B₂ (glOfLinearEquiv e) = e := by
  ext a : 1; apply (sumVecEquiv B₂).injective
  exact (sumVecEquiv_rowAction B₁ B₂ _ a).trans (sumVecEquiv_eq_vecMul_mkMat e a).symm

private lemma rowActionLinearEquiv_injective {F : Type*} [Field F] {m d : ℕ}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) F} {M₁ M₂ : GL (Fin m ⊕ Fin d) F}
    (h : rowActionLinearEquiv B₁ B₂ M₁ = rowActionLinearEquiv B₁ B₂ M₂) : M₁ = M₂ := by
  apply Units.ext; ext i j
  have hi := congrFun (congrArg (sumVecEquiv B₂)
    (LinearEquiv.congr_fun h ((sumVecEquiv B₁).symm (Pi.single i 1)))) j
  rw [sumVecEquiv_rowAction, sumVecEquiv_rowAction, LinearEquiv.apply_symm_apply] at hi
  simpa [Matrix.single_vecMul] using hi

/-- Group isomorphism `matrixSeqAutSubgroup B ≃* (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg B)ᵐᵒᵖ`. -/
def matrixSeqAutMulOpEquiv {F : Type*} [Field F] {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F) :
    matrixSeqAutSubgroup B ≃* (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg B)ᵐᵒᵖ where
  toFun M := MulOpposite.op (rowActionAlgEquiv M)
  invFun e := ⟨glOfLinearEquiv (NonAssocAlgebra.toLinearEquiv e.unop), fun x y ↦ by
    rw [rowActionLinearEquiv_glOfLinearEquiv]; exact map_mul e.unop x y⟩
  left_inv M := Subtype.ext <| rowActionLinearEquiv_injective <| by
    rw [rowActionLinearEquiv_glOfLinearEquiv]; rfl
  right_inv e := MulOpposite.unop_injective <| NonUnitalAlgEquiv.ext fun a ↦ by
    change rowActionLinearEquiv B B (glOfLinearEquiv (NonAssocAlgebra.toLinearEquiv e.unop)) a =
      e.unop a
    rw [rowActionLinearEquiv_glOfLinearEquiv]; rfl
  map_mul' M₁ M₂ := MulOpposite.unop_injective <| NonUnitalAlgEquiv.ext fun a ↦
    rowActionLinearEquiv_mul_apply B M₁.1 M₂.1 a

@[simp, grind =] theorem matrixSeqAutMulOpEquiv_apply {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) (M : matrixSeqAutSubgroup B) :
    matrixSeqAutMulOpEquiv B M = MulOpposite.op (rowActionAlgEquiv M) := by rfl

/-- Group isomorphism `matrixSeqAutSubgroup B ≃* (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg B)` sending
`M ↦ rowActionAlgEquiv M⁻¹` so matrix multiplication matches function composition. -/
def matrixSeqAutMulEquiv {F : Type*} [Field F] {m d : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) F) :
    matrixSeqAutSubgroup B ≃* (MatrixSeqAlg B ≃ₙₐ[F] MatrixSeqAlg B) where
  toFun M := rowActionAlgEquiv M⁻¹
  invFun e := ((matrixSeqAutMulOpEquiv B).symm (MulOpposite.op e))⁻¹
  left_inv M := by
    change ((matrixSeqAutMulOpEquiv B).symm (matrixSeqAutMulOpEquiv B M⁻¹))⁻¹ = M
    rw [MulEquiv.symm_apply_apply, inv_inv]
  right_inv e := by
    let M₀ := (matrixSeqAutMulOpEquiv B).symm (MulOpposite.op e)
    have h : rowActionAlgEquiv M₀⁻¹⁻¹ = e := MulOpposite.op_injective
      (by rw [inv_inv]; exact (matrixSeqAutMulOpEquiv B).apply_symm_apply (MulOpposite.op e))
    simpa [M₀] using h
  map_mul' M₁ M₂ := by
    rw [mul_inv_rev]; exact MulOpposite.op_injective ((matrixSeqAutMulOpEquiv B).map_mul M₂⁻¹ M₁⁻¹)

@[simp, grind =] theorem matrixSeqAutMulEquiv_apply {F : Type*} [Field F] {m d : ℕ}
    (B : Fin d → Matrix (Fin m) (Fin m) F) (M : matrixSeqAutSubgroup B) :
    matrixSeqAutMulEquiv B M = rowActionAlgEquiv M⁻¹ := by rfl

end UniDimSetup

/-! ### 4. Semidirect Product Automorphism Group (`Sp(B₀) × Fix(b) ⋉ U`) -/

section SemidirectAut

variable {m d : ℕ} {B₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
  {B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} {b : Fin d → ZMod 2}

/-- Explicit block-matrix characterization of `matrixSeqAutSubgroup B` when `B k = b k • B₀`. -/
theorem mem_matrixSeqAutSubgroup_unidim_iff (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0)
    (hB : ∀ k : Fin d, B k = b k • B₀) {M : GL (Fin m ⊕ Fin d) (ZMod 2)} :
    M ∈ matrixSeqAutSubgroup B ↔
      ∃ (A : sympGroup B₀) (C : Matrix (Fin m) (Fin d) (ZMod 2)) (D : fixGroup b),
        M = blockUpperGL A.1 C D.1 := by
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by have hr := hSymp.2; rw [h0, Matrix.rank_zero] at hr; omega
  have hnd := (unidim_alt_of_isSymplecticBin_smul hSymp hm hb hB).2.1
  refine ⟨fun hM ↦ ?_, ?_⟩
  · obtain ⟨A, C, D, rfl⟩ := exists_blockUpperGL_of_toBlocks₂₁_eq_zero
      (((isMulHom_rowActionLinearEquiv_iff hnd M).mp hM).1)
    rw [mem_matrixSeqAutSubgroup_iff, rowActionLinearEquiv_blockUpperGL,
      isMulHom_blockUpper_unidim_zmod2_iff b hB hb hB₀_ne A C D] at hM
    exact ⟨⟨A, hM.1⟩, C, ⟨D, hM.2⟩, rfl⟩
  · rintro ⟨A, C, D, rfl⟩
    rw [mem_matrixSeqAutSubgroup_iff, rowActionLinearEquiv_blockUpperGL,
      isMulHom_blockUpper_unidim_zmod2_iff b hB hb hB₀_ne A.1 C D.1]
    exact ⟨A.2, D.2⟩

/-- Every algebra automorphism of `MatrixSeqAlg B` (`B k = b k • B₀`) is uniquely represented by
`(A, C, D) ∈ sympGroup B₀ × 𝔽₂^{m×d} × fixGroup b`. -/
theorem existsUnique_sympGroup_fixGroup_of_algAut (hSymp : IsSymplecticBin B₀) (hm : 0 < m)
    (hb : b ≠ 0) (hB : ∀ k : Fin d, B k = b k • B₀)
    (e : MatrixSeqAlg B ≃ₙₐ[ZMod 2] MatrixSeqAlg B) :
    ∃! p : sympGroup B₀ × Matrix (Fin m) (Fin d) (ZMod 2) × fixGroup b,
      ∀ a : MatrixSeqAlg B, e a = blockUpperLinearEquiv B B p.1.1 p.2.1 p.2.2.1 a := by
  let M := (matrixSeqAutMulOpEquiv B).symm (MulOpposite.op e)
  have hMe : ∀ a, rowActionLinearEquiv B B M.1 a = e a := fun a ↦ DFunLike.congr_fun
    (MulOpposite.op_injective ((matrixSeqAutMulOpEquiv B).apply_symm_apply (MulOpposite.op e))) a
  obtain ⟨A, C, D, hM_eq⟩ := (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mp M.2
  refine ⟨(A, C, D), fun a ↦ by rw [← hMe a, hM_eq, rowActionLinearEquiv_blockUpperGL], ?_⟩
  rintro ⟨A', C', D'⟩ hp'
  have hlin : rowActionLinearEquiv B B (blockUpperGL A'.1 C' D'.1) =
      rowActionLinearEquiv B B (blockUpperGL A.1 C D.1) := by
    ext a : 1; rw [rowActionLinearEquiv_blockUpperGL, rowActionLinearEquiv_blockUpperGL, ← hp' a,
      ← hMe a, hM_eq, rowActionLinearEquiv_blockUpperGL]
  obtain ⟨hA, hC, hD⟩ := blockUpperGL_inj.mp (rowActionLinearEquiv_injective hlin)
  exact Prod.ext (Subtype.ext hA) (Prod.ext hC (Subtype.ext hD))

/-- Conjugation action of `sympGroup B₀ × fixGroup b` on `Multiplicative 𝔽₂^{m×d}` sending `(A, D)`
to `C ↦ A C D⁻¹`. -/
def spFixConjAction (B₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (b : Fin d → ZMod 2) :
    sympGroup B₀ × fixGroup b →* MulAut (Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2))) where
  toFun p :=
    { toFun := fun C ↦ Multiplicative.ofAdd (p.1.1.val * C.toAdd * p.2.1.inv)
      invFun := fun C ↦ Multiplicative.ofAdd (p.1.1.inv * C.toAdd * p.2.1.val)
      left_inv := fun C ↦ Multiplicative.toAdd.injective (by
        calc p.1.1.inv * (p.1.1.val * C.toAdd * p.2.1.inv) * p.2.1.val
            = (p.1.1.inv * p.1.1.val) * C.toAdd * (p.2.1.inv * p.2.1.val) := by
              simp [Matrix.mul_assoc]
          _ = C.toAdd := by simp)
      right_inv := fun C ↦ Multiplicative.toAdd.injective (by
        calc p.1.1.val * (p.1.1.inv * C.toAdd * p.2.1.val) * p.2.1.inv
            = (p.1.1.val * p.1.1.inv) * C.toAdd * (p.2.1.val * p.2.1.inv) := by
              simp [Matrix.mul_assoc]
          _ = C.toAdd := by simp)
      map_mul' := fun C₁ C₂ ↦ Multiplicative.toAdd.injective
        (by simp [Matrix.mul_add, Matrix.add_mul]) }
  map_one' := MulEquiv.ext fun C ↦ by simp
  map_mul' p₁ p₂ := MulEquiv.ext fun C ↦ Multiplicative.toAdd.injective (by
    change (p₁.1.1.val * p₂.1.1.val) * C.toAdd * (p₂.2.1.inv * p₁.2.1.inv) =
      p₁.1.1.val * (p₂.1.1.val * C.toAdd * p₂.2.1.inv) * p₁.2.1.inv
    simp [Matrix.mul_assoc])

@[simp, grind =] theorem spFixConjAction_apply_toAdd (B₀ : Matrix (Fin m) (Fin m) (ZMod 2))
    (b : Fin d → ZMod 2) (p : sympGroup B₀ × fixGroup b)
    (C : Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2))) :
    (spFixConjAction B₀ b p C).toAdd = p.1.1.val * C.toAdd * p.2.1.inv := by rfl

private lemma mem_aut_blocks (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0)
    (hB : ∀ k : Fin d, B k = b k • B₀) (M : matrixSeqAutSubgroup B) :
    (M.1.val.toBlocks₁₁ * M.1.inv.toBlocks₁₁ = 1 ∧ M.1.inv.toBlocks₁₁ * M.1.val.toBlocks₁₁ = 1 ∧
      M.1.val.toBlocks₁₁ * B₀ * M.1.val.toBlocks₁₁ᵀ = B₀) ∧
    (M.1.val.toBlocks₂₂ * M.1.inv.toBlocks₂₂ = 1 ∧ M.1.inv.toBlocks₂₂ * M.1.val.toBlocks₂₂ = 1 ∧
      b ᵥ* M.1.val.toBlocks₂₂ = b) := by
  obtain ⟨A, C, D, hM⟩ := (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mp M.2
  have hv := (toBlocks_blockUpperMatrix A.1.val C D.1.val)
  have hi := (toBlocks_blockUpperMatrix A.1.inv (-A.1.inv * C * D.1.inv) D.1.inv)
  have hval : M.1.val = blockUpperMatrix A.1.val C D.1.val := by rw [hM]; rfl
  have hinv : M.1.inv = blockUpperMatrix A.1.inv (-A.1.inv * C * D.1.inv) D.1.inv := by
    rw [hM]; rfl
  rw [hval, hinv, hv.1, hi.1, hv.2.2.2, hi.2.2.2]
  exact ⟨⟨A.1.val_inv, A.1.inv_val, A.2⟩, ⟨D.1.val_inv, D.1.inv_val, D.2⟩⟩

/-- Group isomorphism `(Sp(B₀) × Fix(b)) ⋉ 𝔽₂^{m×d} ≃* matrixSeqAutSubgroup B` when
`B k = b k • B₀`. -/
def spFixSemidirectMulEquiv (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0)
    (hB : ∀ k : Fin d, B k = b k • B₀) :
    Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2)) ⋊[spFixConjAction B₀ b]
        (sympGroup B₀ × fixGroup b) ≃* matrixSeqAutSubgroup B where
  toFun x := ⟨blockUpperGL x.right.1.1 (x.left.toAdd * x.right.2.1.val) x.right.2.1,
    (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mpr
      ⟨x.right.1, x.left.toAdd * x.right.2.1.val, x.right.2, rfl⟩⟩
  invFun M :=
    ⟨Multiplicative.ofAdd (M.1.val.toBlocks₁₂ * M.1.inv.toBlocks₂₂),
      (⟨⟨M.1.val.toBlocks₁₁, M.1.inv.toBlocks₁₁, (mem_aut_blocks hSymp hm hb hB M).1.1,
          (mem_aut_blocks hSymp hm hb hB M).1.2.1⟩,
        mem_sympGroup_iff.mpr (mem_aut_blocks hSymp hm hb hB M).1.2.2⟩,
       ⟨⟨M.1.val.toBlocks₂₂, M.1.inv.toBlocks₂₂, (mem_aut_blocks hSymp hm hb hB M).2.1,
          (mem_aut_blocks hSymp hm hb hB M).2.2.1⟩,
        mem_fixGroup_iff.mpr (mem_aut_blocks hSymp hm hb hB M).2.2.2⟩)⟩
  left_inv x := by
    obtain ⟨h11, h12, -, h22⟩ := toBlocks_blockUpperMatrix x.right.1.1.val
      (x.left.toAdd * x.right.2.1.val) x.right.2.1.val
    obtain ⟨-, -, -, i22⟩ := toBlocks_blockUpperMatrix x.right.1.1.inv
      (-x.right.1.1.inv * (x.left.toAdd * x.right.2.1.val) * x.right.2.1.inv) x.right.2.1.inv
    ext : 1
    · apply Multiplicative.toAdd.injective
      change (blockUpperMatrix _ _ _).toBlocks₁₂ * (blockUpperMatrix _ _ _).toBlocks₂₂ =
        x.left.toAdd
      rw [h12, i22]; simp [Matrix.mul_assoc]
    · exact Prod.ext (Subtype.ext (Units.ext h11)) (Subtype.ext (Units.ext h22))
  right_inv M := by
    obtain ⟨A, C, D, hM⟩ := (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mp M.2
    obtain ⟨h11, h12, -, h22⟩ := toBlocks_blockUpperMatrix A.1.val C D.1.val
    obtain ⟨-, -, -, i22⟩ := toBlocks_blockUpperMatrix A.1.inv (-A.1.inv * C * D.1.inv) D.1.inv
    apply Subtype.ext; apply Units.ext
    change blockUpperMatrix M.1.val.toBlocks₁₁
      ((M.1.val.toBlocks₁₂ * M.1.inv.toBlocks₂₂) * M.1.val.toBlocks₂₂) M.1.val.toBlocks₂₂ = M.1.val
    have hval : M.1.val = blockUpperMatrix A.1.val C D.1.val := by rw [hM]; rfl
    have hinv : M.1.inv = blockUpperMatrix A.1.inv (-A.1.inv * C * D.1.inv) D.1.inv := by
      rw [hM]; rfl
    rw [hval, hinv, h11, h12, h22, i22]; simp [Matrix.mul_assoc]
  map_mul' x₁ x₂ := by
    apply Subtype.ext
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      spFixConjAction_apply_toAdd, Prod.snd_mul, Subgroup.coe_mul, blockUpperGL_mul]
    congr 1
    calc (x₁.left.toAdd + x₁.right.1.1.val * x₂.left.toAdd * x₁.right.2.1.inv) *
          (x₁.right.2.1.val * x₂.right.2.1.val)
        = (x₁.left.toAdd * x₁.right.2.1.val) * x₂.right.2.1.val +
          x₁.right.1.1.val * x₂.left.toAdd * (x₁.right.2.1.inv * x₁.right.2.1.val) *
            x₂.right.2.1.val := by simp [Matrix.add_mul, Matrix.mul_assoc]
      _ = x₁.right.1.1.val * (x₂.left.toAdd * x₂.right.2.1.val) +
          x₁.left.toAdd * x₁.right.2.1.val * x₂.right.2.1.val := by
            simp [Matrix.mul_assoc, add_comm]

/-- Group isomorphism `(Sp(B₀) × Fix(b)) ⋉ 𝔽₂^{m×d} ≃* (MatrixSeqAlg B ≃ₙₐ[ZMod 2]
MatrixSeqAlg B)`. -/
def spFixSemidirectAlgAutMulEquiv (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0)
    (hB : ∀ k : Fin d, B k = b k • B₀) :
    Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2)) ⋊[spFixConjAction B₀ b]
        (sympGroup B₀ × fixGroup b) ≃* (MatrixSeqAlg B ≃ₙₐ[ZMod 2] MatrixSeqAlg B) :=
  (spFixSemidirectMulEquiv hSymp hm hb hB).trans (matrixSeqAutMulEquiv B)

/-- Group isomorphism between `(Sp(B₀) × Fix(b)) ⋉ 𝔽₂^{m×d}` and `autBinaryBiBrace`. -/
def spFixSemidirectBiBraceAutMulEquiv (hSymp : IsSymplecticBin B₀) (hm : 0 < m) (hb : b ≠ 0)
    (hB : ∀ k : Fin d, B k = b k • B₀) :
    Multiplicative (Matrix (Fin m) (Fin d) (ZMod 2)) ⋊[spFixConjAction B₀ b]
        (sympGroup B₀ × fixGroup b) ≃*
      autBinaryBiBrace
        (binaryAltAlgOfMatrixSeq
          (unidim_alt_of_isSymplecticBin_smul hSymp hm hb hB).1).toBinaryBiBraceStr :=
  let hAlt := (unidim_alt_of_isSymplecticBin_smul hSymp hm hb hB).1
  let s := (binaryAltAlgOfMatrixSeq hAlt).toBinaryBiBraceStr
  have hs : binaryBiBraceEquivBinaryAltAlg s = binaryAltAlgOfMatrixSeq hAlt :=
    binaryBiBraceEquivBinaryAltAlg.apply_symm_apply (binaryAltAlgOfMatrixSeq hAlt)
  (spFixSemidirectAlgAutMulEquiv hSymp hm hb hB).trans
    ((NonUnitalAlgEquiv.autCongr (hs ▸ (binaryAltAlgOfMatrixSeqAlgEquiv hAlt).symm)).trans
      (algAutMulEquivAutBinaryBiBrace s))

/-- Normal unipotent subgroup inside `matrixSeqAutSubgroup B`. -/
def autUnipotentSubgroup (B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)) :
    Subgroup (matrixSeqAutSubgroup B) :=
  (unipotentUpperSubgroup m d).comap (matrixSeqAutSubgroup B).subtype

/-- When `matrixSeqBilin B` is nondegenerate, `autUnipotentSubgroup B` is normal in
`matrixSeqAutSubgroup B`. -/
theorem autUnipotentSubgroup_normal (hnd : IsNondegenerateBilinMap (matrixSeqBilin B)) :
    (autUnipotentSubgroup B).Normal where
  conj_mem U hU M := by
    obtain ⟨C, hU_eq⟩ : ∃ C, U.1 = blockUpperGL 1 C 1 := mem_unipotentUpperSubgroup_iff.mp hU
    obtain ⟨A, K, D, hM_eq⟩ := exists_blockUpperGL_of_toBlocks₂₁_eq_zero
      (((isMulHom_rowActionLinearEquiv_iff hnd M.1).mp M.2).1)
    change M.1 * U.1 * M.1⁻¹ ∈ unipotentUpperSubgroup m d
    rw [hU_eq, hM_eq, mem_unipotentUpperSubgroup_iff]
    refine ⟨A.val * C * D.inv, ?_⟩
    rw [blockUpperGL_inv, blockUpperGL_mul, blockUpperGL_mul]
    refine blockUpperGL_inj.mpr ⟨by simp, ?_, by simp⟩
    simp only [Units.val_mul, Units.val_one, Matrix.mul_one]
    calc A.val * (-A.inv * K * D.inv) + (A.val * C + K) * D.inv
        = -(A.val * A.inv) * K * D.inv + A.val * C * D.inv + K * D.inv := by
          simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
      _ = A.val * C * D.inv := by simp

/-- Block-diagonal `Sp(B₀) × Fix(b)` subgroup inside `matrixSeqAutSubgroup B`. -/
def autSpFixDiagSubgroup (B₀ : Matrix (Fin m) (Fin m) (ZMod 2))
    (B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)) (b : Fin d → ZMod 2) :
    Subgroup (matrixSeqAutSubgroup B) where
  carrier := {M | ∃ (A : sympGroup B₀) (D : fixGroup b), M.1 = blockUpperGL A.1 0 D.1}
  one_mem' := ⟨1, 1, blockUpperGL_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨A₁, D₁, h₁⟩ ⟨A₂, D₂, h₂⟩
    exact ⟨A₁ * A₂, D₁ * D₂, by simp [Subgroup.coe_mul, h₁, h₂, blockUpperGL_mul]⟩
  inv_mem' := by rintro _ ⟨A, D, h⟩; exact ⟨A⁻¹, D⁻¹, by simp [h, blockUpperGL_inv]⟩

/-- Internal semidirect-product complementarity `Subgroup.IsComplement'` in
`matrixSeqAutSubgroup B`. -/
theorem isComplement'_autUnipotent_autSpFixDiag (hSymp : IsSymplecticBin B₀) (hm : 0 < m)
    (hb : b ≠ 0) (hB : ∀ k : Fin d, B k = b k • B₀) :
    (autUnipotentSubgroup B).IsComplement' (autSpFixDiagSubgroup B₀ B b) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, fun M ↦ ?_⟩
  · rintro ⟨⟨u₁, hu₁⟩, ⟨g₁, A₁, D₁, hg₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨g₂, A₂, D₂, hg₂⟩⟩ hmul
    obtain ⟨C₁, hC₁⟩ : ∃ C₁, u₁.1 = blockUpperGL 1 C₁ 1 := mem_unipotentUpperSubgroup_iff.mp hu₁
    obtain ⟨C₂, hC₂⟩ : ∃ C₂, u₂.1 = blockUpperGL 1 C₂ 1 := mem_unipotentUpperSubgroup_iff.mp hu₂
    have hval : blockUpperGL 1 C₁ 1 * blockUpperGL A₁.1 0 D₁.1 =
        blockUpperGL 1 C₂ 1 * blockUpperGL A₂.1 0 D₂.1 := by
      simpa [hC₁, hg₁, hC₂, hg₂] using (congrArg Subtype.val hmul : u₁.1 * g₁.1 = u₂.1 * g₂.1)
    simp only [blockUpperGL_mul, one_mul, Units.val_one, Matrix.mul_zero, zero_add] at hval
    obtain ⟨hA, hCD, hD⟩ := blockUpperGL_inj.mp hval
    have hC : C₁ = C₂ := by
      calc C₁ = (C₁ * D₁.1.val) * D₁.1.inv := by simp [Matrix.mul_assoc]
        _ = (C₂ * D₁.1.val) * D₁.1.inv := by rw [hCD, ← hD]
        _ = C₂ := by simp [Matrix.mul_assoc]
    exact Prod.ext (Subtype.ext (Subtype.ext (by rw [hC₁, hC₂, hC])))
      (Subtype.ext (Subtype.ext (by rw [hg₁, hg₂, hA, hD])))
  · obtain ⟨A, C, D, hM⟩ := (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mp M.2
    have hu_m := (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mpr ⟨1, C * D.1.inv, 1, rfl⟩
    have hg_m := (mem_matrixSeqAutSubgroup_unidim_iff hSymp hm hb hB).mpr ⟨A, 0, D, rfl⟩
    refine ⟨(⟨⟨_, hu_m⟩, ⟨C * D.1.inv, rfl⟩⟩, ⟨⟨_, hg_m⟩, ⟨A, D, rfl⟩⟩), Subtype.ext ?_⟩
    change blockUpperGL 1 (C * D.1.inv) 1 * blockUpperGL A.1 0 D.1 = M.1
    simp [blockUpperGL_mul, Matrix.mul_assoc, hM]

end SemidirectAut

/-! ### 5. Single Isomorphism Class and Explicit Isomorphism Set -/

section SingleClassAndIsoSet

/-- Any two nondegenerate binary alternating algebras on `𝔽₂^m ⊕ 𝔽₂^d` with `1`-dimensional
square ideals are isomorphic as non-unital `𝔽₂`-algebras. -/
theorem nonempty_algEquiv_of_unidim_alt {m d : ℕ}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)}
    (hAlt₁ : ∀ k, B₁ k ∈ altBinSubmodule m) (hnd₁ : IsNondegenerateBilinMap (matrixSeqBilin B₁))
    (hdim₁ : Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B₁)) = 1)
    (hAlt₂ : ∀ k, B₂ k ∈ altBinSubmodule m) (hnd₂ : IsNondegenerateBilinMap (matrixSeqBilin B₂))
    (hdim₂ : Module.finrank (ZMod 2)
      (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B₂)) = 1) :
    Nonempty (MatrixSeqAlg B₁ ≃ₙₐ[ZMod 2] MatrixSeqAlg B₂) := by
  obtain ⟨B₀₁, -, hSymp₁, -, -, -, ⟨b₁, ⟨hb₁_ne, -, hb₁_eq, -⟩, -⟩⟩ :=
    unidim_alt_matrixSeqAlg_decomp hAlt₁ hnd₁ hdim₁
  obtain ⟨B₀₂, -, hSymp₂, -, -, -, ⟨b₂, ⟨hb₂_ne, -, hb₂_eq, -⟩, -⟩⟩ :=
    unidim_alt_matrixSeqAlg_decomp hAlt₂ hnd₂ hdim₂
  have hsp : ∀ {M₀ : Matrix (Fin m) (Fin m) (ZMod 2)}
      {M : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} {v : Fin d → ZMod 2},
      v ≠ 0 → (∀ k, M k = v k • M₀) →
      Submodule.span (ZMod 2) (Set.range M) = Submodule.span (ZMod 2) ({M₀} : Set _) := by
    intro M₀ M v hv hv_eq; obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv
    refine le_antisymm (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩; rw [hv_eq k]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    exact (show M₀ = M k₀ by simpa [zmod2_eq_one_of_ne_zero hk₀] using (hv_eq k₀).symm) ▸
      Submodule.subset_span ⟨k₀, rfl⟩
  rw [nonempty_matrixSeqAlg_equiv_iff_areCongruentMatrixSpaces hnd₁ hnd₂,
    areCongruentMatrixSpaces_iff, hsp hb₁_ne hb₁_eq, hsp hb₂_ne hb₂_eq,
    exists_map_span_congruenceLinearEquiv_iff hSymp₁.1 hSymp₂.1]
  exact hSymp₁.2.trans hSymp₂.2.symm

/-- A nondegenerate binary alternating algebra `MatrixSeqAlg B` on `𝔽₂^m ⊕ 𝔽₂^d` with
`1`-dimensional square ideal exists iff `Even m ∧ 0 < m ∧ 0 < d`. -/
theorem exists_unidim_alt_matrixSeqAlg_iff (m d : ℕ) :
    (∃ B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2),
      (∀ k, B k ∈ altBinSubmodule m) ∧ IsNondegenerateBilinMap (matrixSeqBilin B) ∧
        Module.finrank (ZMod 2)
          (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B)) = 1) ↔
      Even m ∧ 0 < m ∧ 0 < d := by
  refine ⟨fun ⟨B, hAlt, hnd, hdim⟩ ↦ ?_, fun ⟨⟨k, hk⟩, hm_pos, hd_pos⟩ ↦ ?_⟩
  · obtain ⟨_, _, _, hm_even, hm_pos, -, ⟨_, ⟨-, hd_pos, -⟩, -⟩⟩ :=
      unidim_alt_matrixSeqAlg_decomp hAlt hnd hdim
    exact ⟨hm_even, hm_pos, hd_pos⟩
  · obtain rfl : 2 * k = m := by omega
    let b : Fin d → ZMod 2 := Pi.single ⟨0, hd_pos⟩ 1
    have hb : b ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 ⟨0, hd_pos⟩; simp [b] at h1
    obtain ⟨hAlt, hnd, -, hdim⟩ := unidim_alt_of_isSymplecticBin_smul
      (B := fun j ↦ b j • stdAltMatrix k) (isSymplecticBin_stdAltMatrix k) hm_pos hb (fun _ ↦ rfl)
    exact ⟨fun j ↦ b j • stdAltMatrix k, hAlt, hnd, hdim⟩

/-- Coordinate representation of any finite-dimensional binary alternating algebra `R` over `ZMod 2`
with `finrank Ann(R) = d` and `finrank R = m + d` as `MatrixSeqAlg B`. -/
theorem exists_matrixSeqAlg_equiv_of_alt {R : Type*} [NonUnitalRing R] [Module (ZMod 2) R]
    [IsScalarTower (ZMod 2) R R] [SMulCommClass (ZMod 2) R R] [Module.Finite (ZMod 2) R]
    [IsNilpotentClassAtMostTwo R] (halt : ∀ x : R, x * x = 0) {m d : ℕ}
    (hd : Module.finrank (ZMod 2) (NonAssocAlgebra.annihilator (ZMod 2) R) = d)
    (hm : Module.finrank (ZMod 2) R = m + d) :
    ∃ B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2),
      (∀ k, B k ∈ altBinSubmodule m) ∧ IsNondegenerateBilinMap (matrixSeqBilin B) ∧
        Nonempty (MatrixSeqAlg B ≃ₙₐ[ZMod 2] R) := by
  classical
  let W := NonAssocAlgebra.annihilator (ZMod 2) R
  obtain ⟨V, hWV⟩ := Submodule.exists_isCompl W
  have hV : IsCompl V W := hWV.symm
  have hsum := Submodule.finrank_add_eq_of_isCompl hV
  have hV_dim : Module.finrank (ZMod 2) V = m := by dsimp only [W] at hsum; omega
  let eV := (Module.finBasisOfFinrankEq (ZMod 2) V hV_dim).equivFun.symm
  let eW := (Module.finBasisOfFinrankEq (ZMod 2) W hd).equivFun
  let φ := assocBilinMap (F := ZMod 2) V
  let B : Fin d → Matrix (Fin m) (Fin m) (ZMod 2) :=
    fun k ↦ Matrix.of fun i j ↦ eW (φ (eV (Pi.single i 1)) (eV (Pi.single j 1))) k
  have hbilin : ∀ x₁ x₂, matrixSeqBilin B x₁ x₂ = eW (φ (eV x₁) (eV x₂)) := fun x₁ x₂ ↦ by
    have hx₁ : x₁ = ∑ i : Fin m, x₁ i • Pi.single i (1 : ZMod 2) := by ext i; simp [Pi.single_apply]
    have hx₂ : x₂ = ∑ j : Fin m, x₂ j • Pi.single j (1 : ZMod 2) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx₁, hx₂]
    conv_rhs => rw [hx₁, hx₂]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]; ext k
    simp [B, matrixSeqBilin_apply, Matrix.mulVec_single, single_dotProduct]
  let eCoord : MatrixSeqAlg B ≃ₙₐ[ZMod 2] BilinProdAlg φ :=
    { toFun := fun a ↦ ⟨eV a.fst, eW.symm a.snd⟩
      invFun := fun a ↦ ⟨eV.symm a.fst, eW a.snd⟩
      left_inv := fun a ↦ BilinProdAlg.ext (eV.symm_apply_apply a.fst) (eW.apply_symm_apply a.snd)
      right_inv := fun a ↦ BilinProdAlg.ext (eV.apply_symm_apply a.fst) (eW.symm_apply_apply a.snd)
      map_add' := fun _ _ ↦ BilinProdAlg.ext (map_add eV _ _) (map_add eW.symm _ _)
      map_smul' := fun _ _ ↦ BilinProdAlg.ext (map_smul eV _ _) (map_smul eW.symm _ _)
      map_mul' := fun a b ↦ BilinProdAlg.ext (map_zero eV) (by
        change eW.symm (matrixSeqBilin B a.fst b.fst) = φ (eV a.fst) (eV b.fst)
        rw [hbilin, eW.symm_apply_apply]) }
  let eFull := eCoord.trans (bilinProdAlgEquivOfIsCompl hV)
  have hndφ := isNondegenerateBilinMap_assocBilinMap (F := ZMod 2) hV
  refine ⟨B, (isAlternating_matrixSeqAlg_iff_mem_altBinSubmodule B).mp fun x ↦
      eFull.injective (by rw [map_mul, halt, map_zero]), fun x hx ↦ eV.injective ?_, ⟨eFull⟩⟩
  rw [map_zero]; refine hndφ (eV x) fun y ↦ ?_
  obtain ⟨h₁, h₂⟩ := hx (eV.symm y); rw [hbilin, eV.apply_symm_apply] at h₁ h₂
  exact ⟨eW.injective (h₁.trans (map_zero eW).symm), eW.injective (h₂.trans (map_zero eW).symm)⟩

/-- Coordinate-free single isomorphism class theorem: any two finite-dimensional binary alternating
algebras `R₁, R₂` over `ZMod 2` of equal dimension, equal annihilator dimension, and
`1`-dimensional square ideals are isomorphic as non-unital `ZMod 2`-algebras. -/
theorem nonempty_algEquiv_of_unidim_alt_abstract {R₁ R₂ : Type*}
    [NonUnitalRing R₁] [Module (ZMod 2) R₁] [IsScalarTower (ZMod 2) R₁ R₁]
    [SMulCommClass (ZMod 2) R₁ R₁] [Module.Finite (ZMod 2) R₁] [IsNilpotentClassAtMostTwo R₁]
    [NonUnitalRing R₂] [Module (ZMod 2) R₂] [IsScalarTower (ZMod 2) R₂ R₂]
    [SMulCommClass (ZMod 2) R₂ R₂] [Module.Finite (ZMod 2) R₂] [IsNilpotentClassAtMostTwo R₂]
    (halt₁ : ∀ x : R₁, x * x = 0) (halt₂ : ∀ x : R₂, x * x = 0)
    (hdimR : Module.finrank (ZMod 2) R₁ = Module.finrank (ZMod 2) R₂)
    (hdimAnn : Module.finrank (ZMod 2) (NonAssocAlgebra.annihilator (ZMod 2) R₁) =
      Module.finrank (ZMod 2) (NonAssocAlgebra.annihilator (ZMod 2) R₂))
    (hsq₁ : Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) R₁) = 1)
    (hsq₂ : Module.finrank (ZMod 2) (NonAssocAlgebra.squareSubmodule (ZMod 2) R₂) = 1) :
    Nonempty (R₁ ≃ₙₐ[ZMod 2] R₂) := by
  let d := Module.finrank (ZMod 2) (NonAssocAlgebra.annihilator (ZMod 2) R₁)
  let m := Module.finrank (ZMod 2) R₁ - d
  have hle₁ := Submodule.finrank_le (NonAssocAlgebra.annihilator (ZMod 2) R₁)
  obtain ⟨B₁, hAlt₁, hnd₁, ⟨e₁⟩⟩ :=
    exists_matrixSeqAlg_equiv_of_alt halt₁ (d := d) (m := m) rfl (by omega)
  obtain ⟨B₂, hAlt₂, hnd₂, ⟨e₂⟩⟩ :=
    exists_matrixSeqAlg_equiv_of_alt halt₂ (d := d) (m := m) hdimAnn.symm (by omega)
  obtain ⟨e₁₂⟩ := nonempty_algEquiv_of_unidim_alt hAlt₁ hnd₁
    (by rw [finrank_squareSubmodule_eq_of_equiv e₁, hsq₁]) hAlt₂ hnd₂
    (by rw [finrank_squareSubmodule_eq_of_equiv e₂, hsq₂])
  exact ⟨e₁.symm.trans (e₁₂.trans e₂)⟩

/-- Construct an algebra isomorphism `MatrixSeqAlg B₁ ≃ₙₐ[ZMod 2] MatrixSeqAlg B₂` from
`A ∈ sympIsoSet B₀₁ B₀₂`, `C`, and `b₁ D = b₂`. -/
def unidimAlgEquivOfSympIso {m d : ℕ} {B₀₁ B₀₂ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} {b₁ b₂ : Fin d → ZMod 2}
    (hB₁ : ∀ k, B₁ k = b₁ k • B₀₁) (hB₂ : ∀ k, B₂ k = b₂ k • B₀₂)
    (A : GL (Fin m) (ZMod 2)) (hA : A ∈ sympIsoSet B₀₁ B₀₂)
    (C : Matrix (Fin m) (Fin d) (ZMod 2)) (D : GL (Fin d) (ZMod 2)) (hD : b₁ ᵥ* D.val = b₂) :
    MatrixSeqAlg B₁ ≃ₙₐ[ZMod 2] MatrixSeqAlg B₂ :=
  blockUpperAlgEquiv B₁ B₂ A C D <| (matrixSeqBilin_vecMul_eq_iff B₁ B₂ A.val D.val).mpr fun j ↦ by
    rw [hB₂ j, Matrix.mul_smul, Matrix.smul_mul, mem_sympIsoSet_iff.mp hA, ← hD]
    simp only [Matrix.vecMul, dotProduct, hB₁, smul_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (b₁ i)]

/-- Matrix characterization of algebra isomorphisms between uni-dimensional binary alternating
algebras `MatrixSeqAlg B₁` and `MatrixSeqAlg B₂`: `M` induces an isomorphism iff
`M = blockUpperGL A C D` with `A ∈ sympIsoSet B₀₁ B₀₂` and `b₁ D = b₂`. -/
theorem algEquiv_unidim_iff_exists_sympIsoSet {m d : ℕ}
    {B₀₁ B₀₂ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} {b₁ b₂ : Fin d → ZMod 2}
    (hSymp₁ : IsSymplecticBin B₀₁) (hSymp₂ : IsSymplecticBin B₀₂) (hm : 0 < m) (hb₂ : b₂ ≠ 0)
    (hB₁ : ∀ k, B₁ k = b₁ k • B₀₁) (hB₂ : ∀ k, B₂ k = b₂ k • B₀₂)
    (M : GL (Fin m ⊕ Fin d) (ZMod 2)) :
    (∀ x y : MatrixSeqAlg B₁,
      rowActionLinearEquiv B₁ B₂ M (x * y) =
        rowActionLinearEquiv B₁ B₂ M x * rowActionLinearEquiv B₁ B₂ M y) ↔
      ∃ A ∈ sympIsoSet B₀₁ B₀₂, ∃ (C : Matrix (Fin m) (Fin d) (ZMod 2))
        (D : GL (Fin d) (ZMod 2)), b₁ ᵥ* D.val = b₂ ∧ M = blockUpperGL A C D := by
  have hB₀₁ : B₀₁ ≠ 0 := fun h0 ↦ by have hr := hSymp₁.2; rw [h0, Matrix.rank_zero] at hr; omega
  have hB₀₂ : B₀₂ ≠ 0 := fun h0 ↦ by have hr := hSymp₂.2; rw [h0, Matrix.rank_zero] at hr; omega
  have hnd₂ := (unidim_alt_of_isSymplecticBin_smul hSymp₂ hm hb₂ hB₂).2.1
  refine ⟨fun hmul ↦ ?_, ?_⟩
  · have hy_ann : ∀ y : Fin d → ZMod 2, (rowActionLinearEquiv B₁ B₂ M ⟨0, y⟩).fst = 0 := fun y ↦
      hnd₂ _ fun z ↦ by
        obtain ⟨u, hu⟩ := (rowActionLinearEquiv B₁ B₂ M).surjective ⟨z, 0⟩
        have hL : rowActionLinearEquiv B₁ B₂ M (⟨0, y⟩ * u) = 0 := by
          rw [show (⟨0, y⟩ * u : MatrixSeqAlg B₁) = 0 from BilinProdAlg.ext rfl (by simp), map_zero]
        have hR : rowActionLinearEquiv B₁ B₂ M (u * ⟨0, y⟩) = 0 := by
          rw [show (u * ⟨0, y⟩ : MatrixSeqAlg B₁) = 0 from BilinProdAlg.ext rfl (by simp), map_zero]
        rw [hmul, hu] at hL hR; exact ⟨congrArg BilinProdAlg.snd hL, congrArg BilinProdAlg.snd hR⟩
    have h21 : M.val.toBlocks₂₁ = 0 := Matrix.ext fun i j ↦ by
      simpa [rowActionLinearEquiv_apply_fst] using congrFun (hy_ann (Pi.single i 1)) j
    obtain ⟨A, C, D, rfl⟩ := exists_blockUpperGL_of_toBlocks₂₁_eq_zero h21
    rw [rowActionLinearEquiv_blockUpperGL,
      isMulHom_blockUpper_unidim_iso_zmod2_iff b₁ b₂ hB₁ hB₂ hb₂ hB₀₁ hB₀₂ A C D] at hmul
    exact ⟨A, hmul.1, C, D, hmul.2, rfl⟩
  · rintro ⟨A, hA, C, D, hD, rfl⟩; rw [rowActionLinearEquiv_blockUpperGL]
    exact (isMulHom_blockUpper_unidim_iso_zmod2_iff b₁ b₂ hB₁ hB₂ hb₂ hB₀₁ hB₀₂ A C D).mpr ⟨hA, hD⟩

/-- Every algebra isomorphism `e : MatrixSeqAlg B₁ ≃ₙₐ[ZMod 2] MatrixSeqAlg B₂` between
uni-dimensional binary alternating algebras is uniquely given by `(A, C, D)` with
`A ∈ sympIsoSet B₀₁ B₀₂` and `b₁ D = b₂`. -/
theorem existsUnique_sympIsoSet_of_algEquiv {m d : ℕ}
    {B₀₁ B₀₂ : Matrix (Fin m) (Fin m) (ZMod 2)}
    {B₁ B₂ : Fin d → Matrix (Fin m) (Fin m) (ZMod 2)} {b₁ b₂ : Fin d → ZMod 2}
    (hSymp₁ : IsSymplecticBin B₀₁) (hSymp₂ : IsSymplecticBin B₀₂) (hm : 0 < m) (hb₂ : b₂ ≠ 0)
    (hB₁ : ∀ k, B₁ k = b₁ k • B₀₁) (hB₂ : ∀ k, B₂ k = b₂ k • B₀₂)
    (e : MatrixSeqAlg B₁ ≃ₙₐ[ZMod 2] MatrixSeqAlg B₂) :
    ∃! p : GL (Fin m) (ZMod 2) × Matrix (Fin m) (Fin d) (ZMod 2) × GL (Fin d) (ZMod 2),
      p.1 ∈ sympIsoSet B₀₁ B₀₂ ∧ b₁ ᵥ* p.2.2.val = b₂ ∧
        ∀ a : MatrixSeqAlg B₁, e a = blockUpperLinearEquiv B₁ B₂ p.1 p.2.1 p.2.2 a := by
  let M := glOfLinearEquiv (NonAssocAlgebra.toLinearEquiv e)
  have hMe : rowActionLinearEquiv B₁ B₂ M = NonAssocAlgebra.toLinearEquiv e :=
    rowActionLinearEquiv_glOfLinearEquiv _
  obtain ⟨A, hA, C, D, hD, hM_eq⟩ :=
    (algEquiv_unidim_iff_exists_sympIsoSet hSymp₁ hSymp₂ hm hb₂ hB₁ hB₂ M).mp fun x y ↦ by
      rw [hMe]; exact map_mul e x y
  have he_app : ∀ a, e a = blockUpperLinearEquiv B₁ B₂ A C D a := fun a ↦ by
    have h1 := LinearEquiv.congr_fun hMe.symm a
    change (NonAssocAlgebra.toLinearEquiv e) a = rowActionLinearEquiv B₁ B₂ M a at h1
    simpa [hM_eq] using h1
  refine ⟨(A, C, D), ⟨hA, hD, he_app⟩, ?_⟩
  rintro ⟨A', C', D'⟩ ⟨-, -, hp'⟩
  have hlin : rowActionLinearEquiv B₁ B₂ (blockUpperGL A' C' D') =
      rowActionLinearEquiv B₁ B₂ (blockUpperGL A C D) := by
    ext a : 1
    rw [rowActionLinearEquiv_blockUpperGL, rowActionLinearEquiv_blockUpperGL, ← hp' a, he_app a]
  obtain ⟨rfl, rfl, rfl⟩ := blockUpperGL_inj.mp (rowActionLinearEquiv_injective hlin); rfl

end SingleClassAndIsoSet

/-! ### 6. Concrete Rank-6 Examples on `𝔽₂^6 ⊕ 𝔽₂^2` -/

section ConcreteExample54

/-- Standard anti-diagonal `6 × 6` alternating matrix over `ZMod 2`. -/
def ex54B : Matrix (Fin 6) (Fin 6) (ZMod 2) := stdAltMatrix 3
/-- Defining matrix sequence `(B, B)` on `𝔽₂^6 ⊕ 𝔽₂^2`. -/
def ex54BB : Fin 2 → Matrix (Fin 6) (Fin 6) (ZMod 2) := ![ex54B, ex54B]
/-- Defining matrix sequence `(B, 0)` on `𝔽₂^6 ⊕ 𝔽₂^2`. -/
def ex54B0 : Fin 2 → Matrix (Fin 6) (Fin 6) (ZMod 2) := ![ex54B, 0]
/-- Defining matrix sequence `(0, B)` on `𝔽₂^6 ⊕ 𝔽₂^2`. -/
def ex540B : Fin 2 → Matrix (Fin 6) (Fin 6) (ZMod 2) := ![0, ex54B]

private lemma ex54_props {B : Fin 2 → Matrix (Fin 6) (Fin 6) (ZMod 2)} {b : Fin 2 → ZMod 2}
    (hb : b ≠ 0) (hB : ∀ k, B k = b k • ex54B) :
    (∀ k, B k ∈ altBinSubmodule 6) ∧ IsNondegenerateBilinMap (matrixSeqBilin B) ∧
      (∀ a : MatrixSeqAlg B,
        a ∈ NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg B) ↔ a.fst = 0) ∧
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B) =
        Submodule.span (ZMod 2) ({(⟨0, b⟩ : MatrixSeqAlg B)} : Set _) ∧
      Module.finrank (ZMod 2)
        (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg B)) = 1 := by
  obtain ⟨hAlt, hnd, hsq, hdim⟩ :=
    unidim_alt_of_isSymplecticBin_smul (isSymplecticBin_stdAltMatrix 3) (by decide) hb hB
  exact ⟨hAlt, hnd, mem_annihilator_bilinProdAlg_iff hnd, hsq, hdim⟩

/-- Structural properties of `(B, B)` (`R^2 = span {⟨0, ![1, 1]⟩}`). -/
theorem ex54BB_properties :
    (∀ k, ex54BB k ∈ altBinSubmodule 6) ∧ IsNondegenerateBilinMap (matrixSeqBilin ex54BB) ∧
      (∀ a : MatrixSeqAlg ex54BB,
        a ∈ NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg ex54BB) ↔ a.fst = 0) ∧
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex54BB) =
        Submodule.span (ZMod 2) ({(⟨0, ![1, 1]⟩ : MatrixSeqAlg ex54BB)} : Set _) ∧
      Module.finrank (ZMod 2)
        (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex54BB)) = 1 :=
  ex54_props (fun h ↦ one_ne_zero (congrFun h 0)) fun k ↦ by fin_cases k <;> simp [ex54BB]

/-- Structural properties of `(B, 0)` (`R^2 = span {⟨0, ![1, 0]⟩}`). -/
theorem ex54B0_properties :
    (∀ k, ex54B0 k ∈ altBinSubmodule 6) ∧ IsNondegenerateBilinMap (matrixSeqBilin ex54B0) ∧
      (∀ a : MatrixSeqAlg ex54B0,
        a ∈ NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg ex54B0) ↔ a.fst = 0) ∧
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex54B0) =
        Submodule.span (ZMod 2) ({(⟨0, ![1, 0]⟩ : MatrixSeqAlg ex54B0)} : Set _) ∧
      Module.finrank (ZMod 2)
        (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex54B0)) = 1 :=
  ex54_props (fun h ↦ one_ne_zero (congrFun h 0)) fun k ↦ by fin_cases k <;> simp [ex54B0]

/-- Structural properties of `(0, B)` (`R^2 = span {⟨0, ![0, 1]⟩}`). -/
theorem ex540B_properties :
    (∀ k, ex540B k ∈ altBinSubmodule 6) ∧ IsNondegenerateBilinMap (matrixSeqBilin ex540B) ∧
      (∀ a : MatrixSeqAlg ex540B,
        a ∈ NonAssocAlgebra.annihilator (ZMod 2) (MatrixSeqAlg ex540B) ↔ a.fst = 0) ∧
      NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex540B) =
        Submodule.span (ZMod 2) ({(⟨0, ![0, 1]⟩ : MatrixSeqAlg ex540B)} : Set _) ∧
      Module.finrank (ZMod 2)
        (NonAssocAlgebra.squareSubmodule (ZMod 2) (MatrixSeqAlg ex540B)) = 1 :=
  ex54_props (fun h ↦ one_ne_zero (congrFun h 1)) fun k ↦ by fin_cases k <;> simp [ex540B]

/-- Mutual algebra isomorphisms among the three algebras defined by `(B, B)`, `(B, 0)`, `(0, B)`. -/
theorem ex54_mutually_isomorphic :
    Nonempty (MatrixSeqAlg ex54BB ≃ₙₐ[ZMod 2] MatrixSeqAlg ex54B0) ∧
      Nonempty (MatrixSeqAlg ex54B0 ≃ₙₐ[ZMod 2] MatrixSeqAlg ex540B) ∧
      Nonempty (MatrixSeqAlg ex54BB ≃ₙₐ[ZMod 2] MatrixSeqAlg ex540B) :=
  ⟨nonempty_algEquiv_of_unidim_alt ex54BB_properties.1 ex54BB_properties.2.1
      ex54BB_properties.2.2.2.2 ex54B0_properties.1 ex54B0_properties.2.1 ex54B0_properties.2.2.2.2,
    nonempty_algEquiv_of_unidim_alt ex54B0_properties.1 ex54B0_properties.2.1
      ex54B0_properties.2.2.2.2 ex540B_properties.1 ex540B_properties.2.1 ex540B_properties.2.2.2.2,
    nonempty_algEquiv_of_unidim_alt ex54BB_properties.1 ex54BB_properties.2.1
      ex54BB_properties.2.2.2.2 ex540B_properties.1 ex540B_properties.2.1 ex540B_properties.2.2.2.2⟩

private def mkMat2 {α : Type*} (r0 r1 : Fin 2 → α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ match i with | 0 => r0 j | 1 => r1 j

/-- Coordinate-swap involution `[[0, 1], [1, 0]]` in `GL (Fin 2) (ZMod 2)`. -/
def gl2Swap : GL (Fin 2) (ZMod 2) :=
  let M := mkMat2 ![0, 1] ![1, 0]
  have hM : M * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ⟨M, M, hM, hM⟩

/-- Lower-triangular shear involution `[[1, 0], [1, 1]]` in `GL (Fin 2) (ZMod 2)`. -/
def gl2ShearLower : GL (Fin 2) (ZMod 2) :=
  let M := mkMat2 ![1, 0] ![1, 1]
  have hM : M * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ⟨M, M, hM, hM⟩

/-- Upper-triangular shear involution `[[1, 1], [0, 1]]` in `GL (Fin 2) (ZMod 2)`. -/
def gl2ShearUpper : GL (Fin 2) (ZMod 2) :=
  let M := mkMat2 ![1, 1] ![0, 1]
  have hM : M * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  ⟨M, M, hM, hM⟩

/-- Order-three element `[[1, 1], [1, 0]]` in `GL (Fin 2) (ZMod 2)` mapping `(1, 1) ↦ (0, 1)`. -/
def gl2OrderThree : GL (Fin 2) (ZMod 2) :=
  ⟨mkMat2 ![1, 1] ![1, 0], mkMat2 ![0, 1] ![1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private lemma det_gl2_eq_one (D : GL (Fin 2) (ZMod 2)) :
    D.val 0 0 * D.val 1 1 - D.val 0 1 * D.val 1 0 = 1 := by
  have h := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det D.val).mp D.isUnit)
  rw [← Matrix.det_fin_two]; exact zmod2_eq_one_of_ne_zero h

private lemma zpowers_gl2_of_involution {v : Fin 2 → ZMod 2} {g : GL (Fin 2) (ZMod 2)}
    (hg : g * g = 1) (hne : (1 : GL (Fin 2) (ZMod 2)) ≠ g)
    (hcases : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
      (v ᵥ* mkMat2 ![a, b] ![c, d] = v ↔
        mkMat2 ![a, b] ![c, d] = mkMat2 ![1, 0] ![0, 1] ∨ mkMat2 ![a, b] ![c, d] = g.val)) :
    fixGroup v = Subgroup.zpowers g ∧ Nat.card (fixGroup v) = 2 := by
  have hset : (fixGroup v : Set (GL (Fin 2) (ZMod 2))) = {1, g} := by
    ext D; simp only [SetLike.mem_coe, mem_fixGroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hD : D.val = mkMat2 ![D.val 0 0, D.val 0 1] ![D.val 1 0, D.val 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have h1 : (1 : GL (Fin 2) (ZMod 2)).val = mkMat2 ![1, 0] ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hc := hcases (D.val 0 0) (D.val 0 1) (D.val 1 0) (D.val 1 1) (det_gl2_eq_one D)
    rw [← hD, ← h1, ← Units.ext_iff, ← Units.ext_iff] at hc; exact hc
  have hz : (Subgroup.zpowers g : Set (GL (Fin 2) (ZMod 2))) = {1, g} := by
    ext x; simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have hsq : g ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hg
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩; rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul, zpow_mul, hsq, one_zpow]
      · right; rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul]
    · rintro (rfl | hxg)
      · exact ⟨0, zpow_zero g⟩
      · rw [hxg]; exact ⟨1, zpow_one g⟩
  refine ⟨SetLike.coe_injective (hset.trans hz.symm), ?_⟩
  change Nat.card (fixGroup v : Set (GL (Fin 2) (ZMod 2))) = 2
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- `fixGroup ![1, 1]` is the cyclic subgroup of order `2` generated by `gl2Swap`. -/
theorem fixGroup_ex54_11 :
    fixGroup (![1, 1] : Fin 2 → ZMod 2) = Subgroup.zpowers gl2Swap ∧
      Nat.card (fixGroup (![1, 1] : Fin 2 → ZMod 2)) = 2 :=
  zpowers_gl2_of_involution (Units.ext gl2Swap.val_inv)
    (fun h ↦ absurd (congrArg (fun u : GL (Fin 2) (ZMod 2) ↦ u.val 0 0) h) (by decide))
    fun a b c d ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- `fixGroup ![1, 0]` is the cyclic subgroup of order `2` generated by `gl2ShearLower`. -/
theorem fixGroup_ex54_10 :
    fixGroup (![1, 0] : Fin 2 → ZMod 2) = Subgroup.zpowers gl2ShearLower ∧
      Nat.card (fixGroup (![1, 0] : Fin 2 → ZMod 2)) = 2 :=
  zpowers_gl2_of_involution (Units.ext gl2ShearLower.val_inv)
    (fun h ↦ absurd (congrArg (fun u : GL (Fin 2) (ZMod 2) ↦ u.val 1 0) h) (by decide))
    fun a b c d ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- `fixGroup ![0, 1]` is the cyclic subgroup of order `2` generated by `gl2ShearUpper`. -/
theorem fixGroup_ex54_01 :
    fixGroup (![0, 1] : Fin 2 → ZMod 2) = Subgroup.zpowers gl2ShearUpper ∧
      Nat.card (fixGroup (![0, 1] : Fin 2 → ZMod 2)) = 2 :=
  zpowers_gl2_of_involution (Units.ext gl2ShearUpper.val_inv)
    (fun h ↦ absurd (congrArg (fun u : GL (Fin 2) (ZMod 2) ↦ u.val 0 1) h) (by decide))
    fun a b c d ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Counterexample showing `gl2ShearUpper` (`[[1, 1], [0, 1]]`) sends `(1, 1) ↦ (1, 0) ≠ (0, 1)`
and fixes `(0, 1)`, hence induces an algebra isomorphism between `(B, B)` and `(0, B)` in neither
direction. -/
theorem gl2ShearUpper_not_ex54_iso :
    (![1, 1] : Fin 2 → ZMod 2) ᵥ* gl2ShearUpper.val = ![1, 0] ∧
      (∀ (A : GL (Fin 6) (ZMod 2)) (C : Matrix (Fin 6) (Fin 2) (ZMod 2)),
        ¬ ∀ x y : MatrixSeqAlg ex54BB,
          blockUpperLinearEquiv ex54BB ex540B A C gl2ShearUpper (x * y) =
            blockUpperLinearEquiv ex54BB ex540B A C gl2ShearUpper x *
              blockUpperLinearEquiv ex54BB ex540B A C gl2ShearUpper y) ∧
      (∀ (A : GL (Fin 6) (ZMod 2)) (C : Matrix (Fin 6) (Fin 2) (ZMod 2)),
        ¬ ∀ x y : MatrixSeqAlg ex540B,
          blockUpperLinearEquiv ex540B ex54BB A C gl2ShearUpper (x * y) =
            blockUpperLinearEquiv ex540B ex54BB A C gl2ShearUpper x *
              blockUpperLinearEquiv ex540B ex54BB A C gl2ShearUpper y) := by
  have hB_ne : ex54B ≠ 0 := fun h ↦
    absurd (congrFun (congrFun h 0) 5) (by simp [ex54B, stdAltMatrix_apply])
  have hBB : ∀ k : Fin 2, ex54BB k = (![1, 1] : Fin 2 → ZMod 2) k • ex54B := fun k ↦ by
    fin_cases k <;> simp [ex54BB]
  have h0B : ∀ k : Fin 2, ex540B k = (![0, 1] : Fin 2 → ZMod 2) k • ex54B := fun k ↦ by
    fin_cases k <;> simp [ex540B]
  refine ⟨by decide, fun A C h ↦ ?_, fun A C h ↦ ?_⟩
  · have hd := ((isMulHom_blockUpper_unidim_iso_zmod2_iff ![1, 1] ![0, 1] hBB h0B
      (fun h0 ↦ one_ne_zero (congrFun h0 1)) hB_ne hB_ne A C gl2ShearUpper).mp h).2
    exact absurd (congrFun hd 0) (by decide)
  · have hd := ((isMulHom_blockUpper_unidim_iso_zmod2_iff ![0, 1] ![1, 1] h0B hBB
      (fun h0 ↦ one_ne_zero (congrFun h0 0)) hB_ne hB_ne A C gl2ShearUpper).mp h).2
    exact absurd (congrFun hd 0) (by decide)

/-- Exact `2 × 2` transporter set for algebra isomorphisms from `MatrixSeqAlg ex54BB` to
`MatrixSeqAlg ex540B`: `{D ∈ GL(2, 𝔽₂) | (1, 1) D = (0, 1)} = {gl2ShearLower, gl2OrderThree}`. -/
theorem ex54_iso_transporter_eq :
    {D : GL (Fin 2) (ZMod 2) | (![1, 1] : Fin 2 → ZMod 2) ᵥ* D.val = ![0, 1]} =
      {gl2ShearLower, gl2OrderThree} := by
  ext D; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hcases : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
      ((![1, 1] : Fin 2 → ZMod 2) ᵥ* mkMat2 ![a, b] ![c, d] = ![0, 1] ↔
        mkMat2 ![a, b] ![c, d] = gl2ShearLower.val ∨
          mkMat2 ![a, b] ![c, d] = gl2OrderThree.val) :=
    fun a b c d ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  have hD : D.val = mkMat2 ![D.val 0 0, D.val 0 1] ![D.val 1 0, D.val 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hc := hcases (D.val 0 0) (D.val 0 1) (D.val 1 0) (D.val 1 1) (det_gl2_eq_one D)
  rw [← hD, ← Units.ext_iff, ← Units.ext_iff] at hc; exact hc

end ConcreteExample54

end Papers.arxiv_2404_09315
