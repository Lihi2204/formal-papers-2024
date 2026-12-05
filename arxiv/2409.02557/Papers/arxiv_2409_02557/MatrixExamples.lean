module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Abramov, "Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity",
arXiv:2409.02557, https://arxiv.org/abs/2409.02557. Original paper copyright (c) 2024 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2409_02557.BasicIdentity
public import Papers.arxiv_2409_02557.Defs
public import Papers.arxiv_2409_02557.StructureConstants

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Matrix and Bilinear-Form Examples of Ternary $\omega$-Lie Algebras

Formalization of Section 4, Part 1 (`main.tex`, lines 512–591) of
Viktor Abramov, *Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity*
(`arXiv:2409.02557`).

## Main declarations

* **Square matrices $M_n(\mathbb{C})$ (lines 512–513)**: `squareMatrixTernaryMul`,
  `squareMatrix_isTernaryAssocFirstKind`, `squareMatrix_isComplexTernaryAlgebra`,
  `squareMatrix_isTernaryOmegaLieAlgebra`.
* **Symmetric bilinear form ternary algebra (lines 514–551)**: `bilinTernaryMul`,
  `bilinTernaryMul_isComplexTernaryAlgebra`, `bilinTernaryMul_isTernaryAssocSecondKind`,
  `ternaryBracket_bilinTernaryMul_eq`, `reducedBilinBracket`, `reducedBilinBracketConj`,
  cyclic $\omega$-symmetries, $D_{10}$-coset halving
  (`basicIdentityExpr_eq_add_reducedBasicIdentity`), the 10-term reduced basic identity
  (`reducedBilinBracket_reduced_basicIdentity`, `\label{reduced identity}`), and
  `reducedBilinBracket_isTernaryOmegaLieAlgebra`.
* **Row vectors $\mathbb{C}^n$ (`Fin n → ℂ`, lines 552–566)**: `dotBilinForm`,
  `vecReducedBracket`, `vecReducedBracket_structureConst`, and for $n = 2$ the realization of
  $\mathcal{L}_2$ (`vecReducedBracket_two_e0_e1_e0`, `vecReducedBracket_two_e1_e0_e1`,
  `vecReducedBracket_two_eq_L2Bracket`).
* **Square matrices with trace form (lines 568–580)**: `traceBilinForm`,
  `traceMatrixOmegaBracket`, `traceMatrixOmegaBracket_isTernaryOmegaLieAlgebra`, and the
  totally skew-symmetric Nambu–Awata–Minic 3-Lie bracket `nambuAwataMinicBracket`.
* **Rectangular matrices $M_{m,n}(\mathbb{C})$ (lines 582–591)**: `rectMatrixTernaryMul`,
  `rectMatrix_isComplexTernaryAlgebra`, `rectMatrix_isTernaryAssocSecondKind`,
  `rectMatrix_isTernaryOmegaLieAlgebra`, and the 1-row vector specialization
  `rectMatrix_one_row_eq_bilinTernaryMul`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02557

open Complex Matrix

/-! ### 1. Square Matrices $M_n(\mathbb{C})$ with Triple Matrix Product (Lines 512–513) -/

/-- Triple matrix product `(A, B, C) ↦ A * B * C` on complex `n × n` square matrices. -/
@[instance_reducible]
def squareMatrixTernaryMul (n : ℕ) : TernaryMul (Matrix (Fin n) (Fin n) ℂ) where
  tmul A B C := A * B * C

theorem squareMatrixTernaryMul_apply (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℂ) :
    (squareMatrixTernaryMul n).tmul A B C = A * B * C := rfl

/-- The triple matrix product `A * B * C` on $M_n(\mathbb{C})$ is associative of the first kind. -/
theorem squareMatrix_isTernaryAssocFirstKind (n : ℕ) :
    @IsTernaryAssocFirstKind (Matrix (Fin n) (Fin n) ℂ) (squareMatrixTernaryMul n) := by
  let _ : TernaryMul (Matrix (Fin n) (Fin n) ℂ) := squareMatrixTernaryMul n
  exact
    { assoc_first := fun A B C D F ↦ by
        simp only [tmul, Matrix.mul_assoc, and_self] }

/-- The triple matrix product `A * B * C` on $M_n(\mathbb{C})$ is `ℂ`-trilinear. -/
theorem squareMatrix_isComplexTernaryAlgebra (n : ℕ) :
    @IsComplexTernaryAlgebra (Matrix (Fin n) (Fin n) ℂ) _ _ (squareMatrixTernaryMul n) := by
  let _ : TernaryMul (Matrix (Fin n) (Fin n) ℂ) := squareMatrixTernaryMul n
  exact
    { tmul_add_left := fun A₁ A₂ B C ↦ by simp only [tmul, Matrix.add_mul]
      tmul_smul_left := fun r A B C ↦ by simp only [tmul, Matrix.smul_mul]
      tmul_add_mid := fun A B₁ B₂ C ↦ by simp only [tmul, Matrix.mul_add, Matrix.add_mul]
      tmul_smul_mid := fun r A B C ↦ by simp only [tmul, Matrix.mul_smul, Matrix.smul_mul]
      tmul_add_right := fun A B C₁ C₂ ↦ by simp only [tmul, Matrix.mul_add]
      tmul_smul_right := fun r A B C ↦ by simp only [tmul, Matrix.mul_smul] }

/-- $M_n(\mathbb{C})$ with `A * B * C` is a ternary algebra. -/
theorem squareMatrix_isTernaryAlgebra (n : ℕ) :
    @IsTernaryAlgebra (Matrix (Fin n) (Fin n) ℂ) _ _ (squareMatrixTernaryMul n) := by
  let _ : TernaryMul (Matrix (Fin n) (Fin n) ℂ) := squareMatrixTernaryMul n
  exact ⟨squareMatrix_isComplexTernaryAlgebra n, Or.inl (squareMatrix_isTernaryAssocFirstKind n)⟩

/-- $M_n(\mathbb{C})$ equipped with the ternary commutator of `A * B * C` at a primitive cube root
of unity `ω` is a ternary `ω`-Lie algebra. -/
theorem squareMatrix_isTernaryOmegaLieAlgebra (n : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Matrix (Fin n) (Fin n) ℂ) _ _
      ⟨@ternaryBracket (Matrix (Fin n) (Fin n) ℂ) _ _ (squareMatrixTernaryMul n) ω⟩ := by
  let _ : TernaryMul (Matrix (Fin n) (Fin n) ℂ) := squareMatrixTernaryMul n
  exact ternaryBracket_isTernaryOmegaLieAlgebra (squareMatrix_isTernaryAlgebra n) hω

/-! ### 2. Symmetric Bilinear Form Ternary Algebra & Reduced Bracket (Lines 514–551) -/

section BilinearFormAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Ternary product `x · y · z = B(x, y) • z` induced by a `ℂ`-bilinear form `B` on `V`
(`\label{ternary product of vectors}`). -/
@[instance_reducible]
def bilinTernaryMul (B : LinearMap.BilinForm ℂ V) : TernaryMul V where
  tmul x y z := B x y • z

theorem bilinTernaryMul_apply (B : LinearMap.BilinForm ℂ V) (x y z : V) :
    (bilinTernaryMul B).tmul x y z = B x y • z := rfl

/-- `bilinTernaryMul B` equips `V` with a `ℂ`-trilinear ternary multiplication. -/
theorem bilinTernaryMul_isComplexTernaryAlgebra (B : LinearMap.BilinForm ℂ V) :
    @IsComplexTernaryAlgebra V _ _ (bilinTernaryMul B) := by
  let _ : TernaryMul V := bilinTernaryMul B
  exact
    { tmul_add_left := fun x₁ x₂ y z ↦ by
        simp only [tmul, LinearMap.BilinForm.add_left, add_smul]
      tmul_smul_left := fun r x y z ↦ by
        simp only [tmul, LinearMap.BilinForm.smul_left, smul_smul]
      tmul_add_mid := fun x y₁ y₂ z ↦ by
        simp only [tmul, LinearMap.BilinForm.add_right, add_smul]
      tmul_smul_mid := fun r x y z ↦ by
        simp only [tmul, LinearMap.BilinForm.smul_right, smul_smul]
      tmul_add_right := fun x y z₁ z₂ ↦ by
        simp only [tmul, smul_add]
      tmul_smul_right := fun r x y z ↦ by
        simp only [tmul, smul_smul, mul_comm] }

/-- When `B` is symmetric (`B.IsSymm`), `x · y · z = B(x, y) • z` satisfies ternary associativity
of the second kind (`main.tex` lines 520–528). -/
theorem bilinTernaryMul_isTernaryAssocSecondKind {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) :
    @IsTernaryAssocSecondKind V (bilinTernaryMul B) := by
  let _ : TernaryMul V := bilinTernaryMul B
  exact
    { assoc_second := fun x y z u v ↦ by
        simp only [tmul, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, smul_smul]
        refine ⟨?_, ?_⟩
        · rw [hB.eq u z, mul_comm (B z u)]
        · rw [hB.eq u z, mul_comm (B z u)] }

/-- A vector space `V` with a symmetric `ℂ`-bilinear form `B` is a ternary algebra. -/
theorem bilinTernaryMul_isTernaryAlgebra {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) :
    @IsTernaryAlgebra V _ _ (bilinTernaryMul B) := by
  let _ : TernaryMul V := bilinTernaryMul B
  exact ⟨bilinTernaryMul_isComplexTernaryAlgebra B,
    Or.inr (bilinTernaryMul_isTernaryAssocSecondKind hB)⟩

/-- Six-term ternary commutator reduction for a symmetric bilinear form (`main.tex` lines 531–536):
`[x, y, z] = -(B(z, x) • y + ω • (B(x, y) • z) + conj ω • (B(y, z) • x))`. -/
theorem ternaryBracket_bilinTernaryMul_eq {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z : V) :
    @ternaryBracket V _ _ (bilinTernaryMul B) ω x y z =
      -(B z x • y + ω • (B x y • z) + starRingEnd ℂ ω • (B y z • x)) := by
  let _ : TernaryMul V := bilinTernaryMul B
  have h1 : 1 + starRingEnd ℂ ω = -ω := by
    linear_combination cubeRoot_one_add_add_conj hω
  have h2 : ω + 1 = -(starRingEnd ℂ ω) := by
    linear_combination cubeRoot_one_add_add_conj hω
  have h3 : starRingEnd ℂ ω + ω = -1 := by
    linear_combination cubeRoot_one_add_add_conj hω
  rw [ternaryBracket_def]
  simp only [tmul, hB.eq z y, hB.eq y x, hB.eq x z]
  have hz : B x y • z + starRingEnd ℂ ω • (B x y • z) = -(ω • (B x y • z)) := by
    calc
      B x y • z + starRingEnd ℂ ω • (B x y • z)
        = ((1 + starRingEnd ℂ ω) * B x y) • z := by
          rw [add_mul, one_mul, add_smul, smul_smul]
      _ = (-ω * B x y) • z := by rw [h1]
      _ = -(ω • (B x y • z)) := by rw [neg_mul, neg_smul, smul_smul]
  have hx : ω • (B y z • x) + B y z • x = -(starRingEnd ℂ ω • (B y z • x)) := by
    calc
      ω • (B y z • x) + B y z • x
        = ((ω + 1) * B y z) • x := by
          rw [add_mul, one_mul, add_smul, smul_smul]
      _ = (-(starRingEnd ℂ ω) * B y z) • x := by rw [h2]
      _ = -(starRingEnd ℂ ω • (B y z • x)) := by rw [neg_mul, neg_smul, smul_smul]
  have hy : starRingEnd ℂ ω • (B z x • y) + ω • (B z x • y) = -(B z x • y) := by
    calc
      starRingEnd ℂ ω • (B z x • y) + ω • (B z x • y)
        = ((starRingEnd ℂ ω + ω) * B z x) • y := by
          rw [add_mul, add_smul, smul_smul, smul_smul]
      _ = (-1 * B z x) • y := by rw [h3]
      _ = -(B z x • y) := by rw [neg_one_mul, neg_smul]
  calc
    B x y • z + ω • (B y z • x) + starRingEnd ℂ ω • (B z x • y) +
        B y z • x + starRingEnd ℂ ω • (B x y • z) + ω • (B z x • y)
      = (B x y • z + starRingEnd ℂ ω • (B x y • z)) +
          (ω • (B y z • x) + B y z • x) +
          (starRingEnd ℂ ω • (B z x • y) + ω • (B z x • y)) := by module
    _ = -(ω • (B x y • z)) + -(starRingEnd ℂ ω • (B y z • x)) + -(B z x • y) := by
        rw [hz, hx, hy]
    _ = -(B z x • y + ω • (B x y • z) + starRingEnd ℂ ω • (B y z • x)) := by module

/-- Reduced 3-term ternary commutator `[x, y, z] = B(z, x) • y + ω • B(x, y) • z +
conj ω • B(y, z) • x` (`\label{reduced}`). -/
def reducedBilinBracket (B : LinearMap.BilinForm ℂ V) (ω : ℂ) (x y z : V) : V :=
  B z x • y + ω • (B x y • z) + starRingEnd ℂ ω • (B y z • x)

/-- Conjugate reduced 3-term ternary commutator `[x, y, z]^* = B(z, x) • y +
conj ω • B(x, y) • z + ω • B(y, z) • x` (`\label{reduced conjugate}`). -/
def reducedBilinBracketConj (B : LinearMap.BilinForm ℂ V) (ω : ℂ) (x y z : V) : V :=
  B z x • y + starRingEnd ℂ ω • (B x y • z) + ω • (B y z • x)

theorem reducedBilinBracket_def (B : LinearMap.BilinForm ℂ V) (ω : ℂ) (x y z : V) :
    reducedBilinBracket B ω x y z =
      B z x • y + ω • (B x y • z) + starRingEnd ℂ ω • (B y z • x) := rfl

theorem reducedBilinBracketConj_def (B : LinearMap.BilinForm ℂ V) (ω : ℂ) (x y z : V) :
    reducedBilinBracketConj B ω x y z =
      B z x • y + starRingEnd ℂ ω • (B x y • z) + ω • (B y z • x) := rfl

/-- The full 6-term commutator of `bilinTernaryMul B` is `-reducedBilinBracket B ω`. -/
theorem ternaryBracket_bilinTernaryMul_eq_neg_reduced {B : LinearMap.BilinForm ℂ V}
    (hB : B.IsSymm) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z : V) :
    @ternaryBracket V _ _ (bilinTernaryMul B) ω x y z = -reducedBilinBracket B ω x y z :=
  ternaryBracket_bilinTernaryMul_eq hB hω x y z

/-- Conjugating `ω` turns `reducedBilinBracket` into `reducedBilinBracketConj`. -/
@[simp]
theorem reducedBilinBracket_conj_eq (B : LinearMap.BilinForm ℂ V) (ω : ℂ) (x y z : V) :
    reducedBilinBracket B (starRingEnd ℂ ω) x y z = reducedBilinBracketConj B ω x y z := by
  simp [reducedBilinBracket, reducedBilinBracketConj]

/-- Cyclic $\omega$-symmetry `[x, y, z] = ω • [y, z, x]` for `reducedBilinBracket`
(`\label{cyclic}`, line 544). -/
theorem reducedBilinBracket_cycle_one (B : LinearMap.BilinForm ℂ V)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z : V) :
    reducedBilinBracket B ω x y z = ω • reducedBilinBracket B ω y z x := by
  have hsq : ω * ω = starRingEnd ℂ ω := by
    rw [cubeRoot_conj_eq_sq hω, sq]
  have hconj : ω * starRingEnd ℂ ω = 1 := by
    rw [cubeRoot_conj_eq_sq hω, ← pow_succ', cubeRoot_pow_three hω]
  rw [reducedBilinBracket_def, reducedBilinBracket_def, smul_add, smul_add]
  simp only [smul_smul, ← mul_assoc, hsq, hconj, one_mul]
  module

/-- Second cyclic $\omega$-symmetry `[x, y, z] = conj ω • [z, x, y]` for `reducedBilinBracket`. -/
theorem reducedBilinBracket_cycle_two (B : LinearMap.BilinForm ℂ V)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z : V) :
    reducedBilinBracket B ω x y z = starRingEnd ℂ ω • reducedBilinBracket B ω z x y := by
  rw [reducedBilinBracket_cycle_one B hω x y z, reducedBilinBracket_cycle_one B hω y z x,
    smul_smul, ← sq, ← cubeRoot_conj_eq_sq hω]

/-- Cyclic $\overline{\omega}$-symmetry `[x, y, z]^* = conj ω • [y, z, x]^*` for
`reducedBilinBracketConj` (`\label{noncyclic}`, line 544). -/
theorem reducedBilinBracketConj_cycle_one (B : LinearMap.BilinForm ℂ V)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z : V) :
    reducedBilinBracketConj B ω x y z = starRingEnd ℂ ω • reducedBilinBracketConj B ω y z x := by
  rw [← reducedBilinBracket_conj_eq, ← reducedBilinBracket_conj_eq]
  exact reducedBilinBracket_cycle_one B (isPrimitiveRoot_conj_of_three hω) x y z

/-- Second cyclic $\overline{\omega}$-symmetry `[x, y, z]^* = ω • [z, x, y]^*` for
`reducedBilinBracketConj`. -/
theorem reducedBilinBracketConj_cycle_two (B : LinearMap.BilinForm ℂ V)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z : V) :
    reducedBilinBracketConj B ω x y z = ω • reducedBilinBracketConj B ω z x y := by
  rw [← reducedBilinBracket_conj_eq, ← reducedBilinBracket_conj_eq]
  have h := reducedBilinBracket_cycle_two B (isPrimitiveRoot_conj_of_three hω) x y z
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using h

/-- Trilinearity of `reducedBilinBracket B ω`. -/
theorem reducedBilinBracket_isTrilinearBracket (B : LinearMap.BilinForm ℂ V) (ω : ℂ) :
    @IsTrilinearBracket V _ _ ⟨reducedBilinBracket B ω⟩ := by
  let _ : TernaryBracket V := ⟨reducedBilinBracket B ω⟩
  exact
    { bracket_add_left := fun x₁ x₂ y z ↦ by
        simp only [bracket, reducedBilinBracket_def, LinearMap.BilinForm.add_left,
          LinearMap.BilinForm.add_right, add_smul, smul_add]
        module
      bracket_smul_left := fun c x y z ↦ by
        simp only [bracket, reducedBilinBracket_def, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, smul_add, smul_smul]
        module
      bracket_add_mid := fun x y₁ y₂ z ↦ by
        simp only [bracket, reducedBilinBracket_def, LinearMap.BilinForm.add_left,
          LinearMap.BilinForm.add_right, add_smul, smul_add]
        module
      bracket_smul_mid := fun c x y z ↦ by
        simp only [bracket, reducedBilinBracket_def, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, smul_add, smul_smul]
        module
      bracket_add_right := fun x y z₁ z₂ ↦ by
        simp only [bracket, reducedBilinBracket_def, LinearMap.BilinForm.add_left,
          LinearMap.BilinForm.add_right, add_smul, smul_add]
        module
      bracket_smul_right := fun c x y z ↦ by
        simp only [bracket, reducedBilinBracket_def, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, smul_add, smul_smul]
        module }

/-- The 10-term left-hand side of the reduced basic identity (`\label{reduced identity}`):
`\circlearrowleft [[x, y, z], u, v] + \circlearrowleft [[x, u, y], v, z]`. -/
def reducedBasicIdentityExpr {L : Type*} [AddCommGroup L] [TernaryBracket L]
    (x y z u v : L) : L :=
  cyclicFiveSum (fun a b c d f ↦ bracket (bracket a b c) d f) x y z u v +
    cyclicFiveSum (fun a b c d f ↦ bracket (bracket a d b) f c) x y z u v

theorem reducedBasicIdentityExpr_def {L : Type*} [AddCommGroup L] [TernaryBracket L]
    (x y z u v : L) :
    reducedBasicIdentityExpr x y z u v =
      cyclicFiveSum (fun a b c d f ↦ bracket (bracket a b c) d f) x y z u v +
        cyclicFiveSum (fun a b c d f ↦ bracket (bracket a d b) f c) x y z u v := rfl

/-- $D_{10}$-coset halving identity (`main.tex` line 550): the 20-term basic identity splits into
two 10-term $\mathbb{Z}_5$-cyclic halves related by reversing `(y, z, u, v)`. -/
theorem basicIdentityExpr_eq_add_reducedBasicIdentity {L : Type*} [AddCommGroup L]
    [TernaryBracket L] (x y z u v : L) :
    basicIdentityExpr x y z u v =
      reducedBasicIdentityExpr x y z u v + reducedBasicIdentityExpr x v u z y := by
  simp only [basicIdentityExpr_def, reducedBasicIdentityExpr_def, cyclicFiveSum_def]
  abel

/-- Orbit realization of the 10-term reduced basic identity (`main.tex` line 550): summing over
the two $\mathbb{Z}_5$-orbits `gaOrbit0` and `gaOrbit1` yields `reducedBasicIdentityExpr`. -/
theorem sum_gaOrbit01_eq_reducedBasicIdentityExpr {L : Type*} [AddCommGroup L]
    [TernaryBracket L] (w : Fin 5 → L) :
    (∑ g ∈ gaOrbit0, bracket (bracket (w (g 0)) (w (g 1)) (w (g 2))) (w (g 3)) (w (g 4))) +
      (∑ g ∈ gaOrbit1, bracket (bracket (w (g 0)) (w (g 1)) (w (g 2))) (w (g 3)) (w (g 4))) =
      reducedBasicIdentityExpr (w 0) (w 1) (w 2) (w 3) (w 4) := by
  have hev : ∀ (k : Fin 4) (j : Fin 5) (a b c d f : Fin 5),
      (gaTau ^ k.val * gaSigma ^ j.val) 0 = a →
      (gaTau ^ k.val * gaSigma ^ j.val) 1 = b →
      (gaTau ^ k.val * gaSigma ^ j.val) 2 = c →
      (gaTau ^ k.val * gaSigma ^ j.val) 3 = d →
      (gaTau ^ k.val * gaSigma ^ j.val) 4 = f →
      bracket (bracket (w ((gaTau ^ k.val * gaSigma ^ j.val) 0))
        (w ((gaTau ^ k.val * gaSigma ^ j.val) 1))
        (w ((gaTau ^ k.val * gaSigma ^ j.val) 2)))
        (w ((gaTau ^ k.val * gaSigma ^ j.val) 3))
        (w ((gaTau ^ k.val * gaSigma ^ j.val) 4)) =
      bracket (bracket (w a) (w b) (w c)) (w d) (w f) := by
    rintro k j a b c d f rfl rfl rfl rfl rfl; rfl
  have h0 :
      (∑ g ∈ gaOrbit0, bracket (bracket (w (g 0)) (w (g 1)) (w (g 2))) (w (g 3)) (w (g 4))) =
      ∑ j : Fin 5,
        let g := gaTau ^ (0 : Fin 4).val * gaSigma ^ j.val
        bracket (bracket (w (g 0)) (w (g 1)) (w (g 2))) (w (g 3)) (w (g 4)) := by
    refine (Finset.sum_nbij (fun j : Fin 5 ↦ gaTau ^ (0 : Fin 4).val * gaSigma ^ j.val)
      (fun j _ ↦ by
        rw [gaOrbit0_eq]
        fin_cases j <;> decide)
      (fun a _ b _ h ↦ by revert a b h; decide)
      (fun g hg ↦ by
        rw [gaOrbit0_eq] at hg
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, Finset.mem_univ _, by decide⟩
        · exact ⟨1, Finset.mem_univ _, by decide⟩
        · exact ⟨2, Finset.mem_univ _, by decide⟩
        · exact ⟨3, Finset.mem_univ _, by decide⟩
        · exact ⟨4, Finset.mem_univ _, by decide⟩)
      (fun _ _ ↦ rfl)).symm
  have h1 :
      (∑ g ∈ gaOrbit1, bracket (bracket (w (g 0)) (w (g 1)) (w (g 2))) (w (g 3)) (w (g 4))) =
      ∑ j : Fin 5,
        let g := gaTau ^ (1 : Fin 4).val * gaSigma ^ j.val
        bracket (bracket (w (g 0)) (w (g 1)) (w (g 2))) (w (g 3)) (w (g 4)) := by
    refine (Finset.sum_nbij (fun j : Fin 5 ↦ gaTau ^ (1 : Fin 4).val * gaSigma ^ j.val)
      (fun j _ ↦ by
        rw [gaOrbit1_eq]
        fin_cases j <;> decide)
      (fun a _ b _ h ↦ by revert a b h; decide)
      (fun g hg ↦ by
        rw [gaOrbit1_eq] at hg
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, Finset.mem_univ _, by decide⟩
        · exact ⟨1, Finset.mem_univ _, by decide⟩
        · exact ⟨2, Finset.mem_univ _, by decide⟩
        · exact ⟨3, Finset.mem_univ _, by decide⟩
        · exact ⟨4, Finset.mem_univ _, by decide⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h0, h1]
  simp only [Fin.sum_univ_five, reducedBasicIdentityExpr_def, cyclicFiveSum_def]
  rw [hev 0 0 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 0 1 1 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 0 2 2 3 4 0 1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 0 3 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 0 4 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 1 0 0 3 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 1 1 3 1 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 1 2 1 4 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 1 3 4 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide),
    hev 1 4 2 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)]
  abel

private lemma reducedBilinBracket_nested (B : LinearMap.BilinForm ℂ V)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z u v : V) :
    reducedBilinBracket B ω (reducedBilinBracket B ω x y z) u v =
      (B z x * B v y + ω * (B x y * B v z) + starRingEnd ℂ ω * (B y z * B v x)) • u +
      (ω * (B z x * B y u) + starRingEnd ℂ ω * (B x y * B z u) + B y z * B x u) • v +
      (starRingEnd ℂ ω * (B u v * B z x)) • y +
      (B u v * B x y) • z +
      (ω * (B u v * B y z)) • x := by
  have hw1 : ω * starRingEnd ℂ ω = 1 := by
    rw [cubeRoot_conj_eq_sq hω, ← pow_succ', cubeRoot_pow_three hω]
  have hw2 : starRingEnd ℂ ω * ω = 1 := by rw [mul_comm, hw1]
  have hw3 : ω * ω = starRingEnd ℂ ω := by rw [cubeRoot_conj_eq_sq hω, sq]
  have hw4 : starRingEnd ℂ ω * starRingEnd ℂ ω = ω := by
    rw [cubeRoot_conj_eq_sq hω]
    calc
      ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [cubeRoot_pow_three hω, one_mul]
  simp only [reducedBilinBracket_def, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, add_smul, smul_add, smul_smul]
  have h1 : ω * (ω * B x y * B z u) = starRingEnd ℂ ω * (B x y * B z u) := by
    calc
      ω * (ω * B x y * B z u) = (ω * ω) * (B x y * B z u) := by ring
      _ = starRingEnd ℂ ω * (B x y * B z u) := by rw [hw3]
  have h2 : ω * (starRingEnd ℂ ω * B y z * B x u) = B y z * B x u := by
    calc
      ω * (starRingEnd ℂ ω * B y z * B x u) = (ω * starRingEnd ℂ ω) * (B y z * B x u) := by ring
      _ = B y z * B x u := by rw [hw1, one_mul]
  have h3 : starRingEnd ℂ ω * (B u v * (ω * B x y)) = B u v * B x y := by
    calc
      starRingEnd ℂ ω * (B u v * (ω * B x y))
        = (starRingEnd ℂ ω * ω) * (B u v * B x y) := by ring
      _ = B u v * B x y := by rw [hw2, one_mul]
  have h4 : starRingEnd ℂ ω * (B u v * (starRingEnd ℂ ω * B y z)) = ω * (B u v * B y z) := by
    calc
      starRingEnd ℂ ω * (B u v * (starRingEnd ℂ ω * B y z))
        = (starRingEnd ℂ ω * starRingEnd ℂ ω) * (B u v * B y z) := by ring
      _ = ω * (B u v * B y z) := by rw [hw4]
  rw [h1, h2, h3, h4]
  module

/-- **10-term reduced basic identity** (`\label{reduced identity}`, line 547):
for any symmetric `ℂ`-bilinear form `B` and primitive cube root of unity `ω`,
`\circlearrowleft [[x, y, z], u, v] + \circlearrowleft [[x, u, y], v, z] = 0`. -/
theorem reducedBilinBracket_reduced_basicIdentity {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x y z u v : V) :
    @reducedBasicIdentityExpr V _ ⟨reducedBilinBracket B ω⟩ x y z u v = 0 := by
  let _ : TernaryBracket V := ⟨reducedBilinBracket B ω⟩
  have h2 : ω ^ 2 = -ω - 1 := by linear_combination cubeRoot_sq_add_add_one hω
  have hconj : starRingEnd ℂ ω = -ω - 1 := by rw [cubeRoot_conj_eq_sq hω, h2]
  simp only [reducedBasicIdentityExpr_def, cyclicFiveSum_def, reducedBilinBracket_nested B hω]
  simp only [hB.eq y x, hB.eq z x, hB.eq u x, hB.eq v x,
    hB.eq z y, hB.eq u y, hB.eq v y, hB.eq u z, hB.eq v z, hB.eq v u, hconj]
  module

/-- Any vector space `V` with a symmetric `ℂ`-bilinear form `B` and primitive cube root `ω`
becomes a ternary `ω`-Lie algebra under `reducedBilinBracket B ω`. -/
theorem reducedBilinBracket_isTernaryOmegaLieAlgebra {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω V _ _ ⟨reducedBilinBracket B ω⟩ := by
  let _ : TernaryBracket V := ⟨reducedBilinBracket B ω⟩
  refine
    { toIsTrilinearBracket := reducedBilinBracket_isTrilinearBracket B ω
      omega_symm_left := reducedBilinBracket_cycle_one B hω
      basic_identity := fun x y z u v ↦ ?_ }
  rw [basicIdentityExpr_eq_add_reducedBasicIdentity,
    reducedBilinBracket_reduced_basicIdentity hB hω x y z u v,
    reducedBilinBracket_reduced_basicIdentity hB hω x v u z y, add_zero]

end BilinearFormAlgebra

/-! ### 3. Row Vectors $\mathbb{C}^n$ (`Fin n → ℂ`) and Realization of $\mathcal{L}_2$
(Lines 552–566) -/

/-- The standard symmetric dot-product bilinear form `B(x, y) = ∑ i, x i * y i` on `Fin n → ℂ`
(`main.tex` line 552). -/
def dotBilinForm (n : ℕ) : LinearMap.BilinForm ℂ (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y : Fin n → ℂ ↦ ∑ i : Fin n, x i * y i)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring)

theorem dotBilinForm_apply (n : ℕ) (x y : Fin n → ℂ) :
    dotBilinForm n x y = ∑ i : Fin n, x i * y i := rfl

theorem dotBilinForm_eq_dotProduct (n : ℕ) (x y : Fin n → ℂ) :
    dotBilinForm n x y = x ⬝ᵥ y := rfl

/-- `dotBilinForm n` is symmetric. -/
theorem dotBilinForm_isSymm (n : ℕ) : (dotBilinForm n).IsSymm where
  eq x y := by
    simp only [dotBilinForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Reduced ternary commutator `[x, y, z] = (z ⬝ᵥ x) • y + ω • ((x ⬝ᵥ y) • z) +
conj ω • ((y ⬝ᵥ z) • x)` on `Fin n → ℂ` (`\label{ternary commutator for vectors}`). -/
@[instance_reducible]
def vecReducedBracket {n : ℕ} (ω : ℂ) : TernaryBracket (Fin n → ℂ) where
  bracket := reducedBilinBracket (dotBilinForm n) ω

theorem vecReducedBracket_apply {n : ℕ} (ω : ℂ) (x y z : Fin n → ℂ) :
    (vecReducedBracket ω).bracket x y z =
      (z ⬝ᵥ x) • y + ω • ((x ⬝ᵥ y) • z) + starRingEnd ℂ ω • ((y ⬝ᵥ z) • x) := rfl

/-- `vecReducedBracket ω` equips `Fin n → ℂ` with the structure of a ternary `ω`-Lie algebra. -/
theorem vecReducedBracket_isTernaryOmegaLieAlgebra (n : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Fin n → ℂ) _ _ (vecReducedBracket ω) :=
  reducedBilinBracket_isTernaryOmegaLieAlgebra (dotBilinForm_isSymm n) hω

private lemma dotBilinForm_basisFun (n : ℕ) (i j : Fin n) :
    dotBilinForm n (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) j) =
      if i = j then 1 else 0 := by
  classical
  simp only [dotBilinForm_apply, Pi.basisFun_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hri : r = i
    · subst hri
      have hrj : r ≠ j := hij
      simp [hrj]
    · simp [hri]

/-- Explicit structure constants of `vecReducedBracket ω` in the canonical basis
`Pi.basisFun ℂ (Fin n)` (`main.tex` line 560):
`C^m_{ijk} = δ_{ki} δ^m_j + ω δ_{ij} δ^m_k + conj ω δ_{jk} δ^m_i`. -/
theorem vecReducedBracket_structureConst (n : ℕ) (ω : ℂ) (m i j k : Fin n) :
    @structureConst n (Fin n → ℂ) _ _ (Pi.basisFun ℂ (Fin n)) (vecReducedBracket ω) m i j k =
      (if k = i then (1 : ℂ) else 0) * (if m = j then 1 else 0) +
        ω * ((if i = j then 1 else 0) * (if m = k then 1 else 0)) +
        starRingEnd ℂ ω * ((if j = k then 1 else 0) * (if m = i then 1 else 0)) := by
  classical
  let _ : TernaryBracket (Fin n → ℂ) := vecReducedBracket ω
  simp only [structureConst_def, Pi.basisFun_repr]
  change (reducedBilinBracket (dotBilinForm n) ω
    (Pi.basisFun ℂ (Fin n) i) (Pi.basisFun ℂ (Fin n) j) (Pi.basisFun ℂ (Fin n) k)) m = _
  simp only [reducedBilinBracket_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    dotBilinForm_basisFun]
  simp only [Pi.basisFun_apply, Pi.single_apply]

/-- For `n = 2`, `[e₀, e₁, e₀] = e₁` (`main.tex` line 564). -/
theorem vecReducedBracket_two_e0_e1_e0 (ω : ℂ) :
    (vecReducedBracket ω).bracket ![1, 0] ![0, 1] ![1, 0] = ![0, 1] := by
  ext i
  fin_cases i <;>
    simp [vecReducedBracket_apply, dotProduct, Fin.sum_univ_two]

/-- For `n = 2`, `[e₁, e₀, e₁] = e₀` (`main.tex` line 564). -/
theorem vecReducedBracket_two_e1_e0_e1 (ω : ℂ) :
    (vecReducedBracket ω).bracket ![0, 1] ![1, 0] ![0, 1] = ![1, 0] := by
  ext i
  fin_cases i <;>
    simp [vecReducedBracket_apply, dotProduct, Fin.sum_univ_two]

/-- On `Fin 2 → ℂ`, `vecReducedBracket ω` agrees pointwise with `L2Bracket ω` for any primitive
cube root of unity `ω`. -/
theorem vecReducedBracket_two_bracket_apply {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (x y z : Fin 2 → ℂ) :
    (vecReducedBracket ω).bracket x y z = (L2Bracket ω).bracket x y z := by
  have h1w : 1 + ω + starRingEnd ℂ ω = 0 := cubeRoot_one_add_add_conj hω
  ext i
  fin_cases i
  · change ((z ⬝ᵥ x) • y + ω • ((x ⬝ᵥ y) • z) + starRingEnd ℂ ω • ((y ⬝ᵥ z) • x)) 0 = _
    simp only [TernaryBracket.bracket, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
    linear_combination (x 0 * y 0 * z 0) * h1w
  · change ((z ⬝ᵥ x) • y + ω • ((x ⬝ᵥ y) • z) + starRingEnd ℂ ω • ((y ⬝ᵥ z) • x)) 1 = _
    simp only [TernaryBracket.bracket, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.mk_one, Fin.isValue]
    linear_combination (x 1 * y 1 * z 1) * h1w

/-- Realization of $\mathcal{L}_2$ on $\mathbb{C}^2$ (`main.tex` line 566): `(Fin 2 → ℂ)` equipped
with `vecReducedBracket ω` is isomorphic as a ternary `ω`-Lie algebra to `L2Bracket ω`. -/
theorem vecReducedBracket_two_eq_L2Bracket {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    Nonempty (@TernaryOmegaLieIso (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      (vecReducedBracket ω) _ _ (L2Bracket ω)) :=
  ⟨@TernaryOmegaLieIso.mk (Fin 2 → ℂ) (Fin 2 → ℂ) _ _ (vecReducedBracket ω) _ _ (L2Bracket ω)
    (LinearEquiv.refl ℂ (Fin 2 → ℂ))
    (fun x y z ↦ vecReducedBracket_two_bracket_apply hω x y z)⟩

/-! ### 4. Square Matrices with Trace Form and Nambu–Awata–Minic Bracket (Lines 568–580) -/

/-- Symmetric trace bilinear form `B(Φ, Ψ) = Tr(Φ * Ψ)` on $M_n(\mathbb{C})$
(`main.tex` line 568). -/
def traceBilinForm (n : ℕ) : LinearMap.BilinForm ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.mk₂ ℂ (fun Φ Ψ : Matrix (Fin n) (Fin n) ℂ ↦ Matrix.trace (Φ * Ψ))
    (fun Φ₁ Φ₂ Ψ ↦ by simp only [Matrix.add_mul, Matrix.trace_add])
    (fun c Φ Ψ ↦ by simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun Φ Ψ₁ Ψ₂ ↦ by simp only [Matrix.mul_add, Matrix.trace_add])
    (fun c Φ Ψ ↦ by simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

theorem traceBilinForm_apply (n : ℕ) (Φ Ψ : Matrix (Fin n) (Fin n) ℂ) :
    traceBilinForm n Φ Ψ = Matrix.trace (Φ * Ψ) := rfl

/-- `traceBilinForm n` is symmetric by cyclicity of matrix trace. -/
theorem traceBilinForm_isSymm (n : ℕ) : (traceBilinForm n).IsSymm where
  eq Φ Ψ := Matrix.trace_mul_comm Φ Ψ

/-- Reduced ternary `ω`-Lie bracket on $M_n(\mathbb{C})$ induced by the trace form
(`\label{ternary for square matrices}`, line 570):
`[Φ, Ψ, Ω] = Tr(Ω * Φ) • Ψ + ω • Tr(Φ * Ψ) • Ω + conj ω • Tr(Ψ * Ω) • Φ`. -/
@[instance_reducible]
def traceMatrixOmegaBracket {n : ℕ} (ω : ℂ) : TernaryBracket (Matrix (Fin n) (Fin n) ℂ) where
  bracket := reducedBilinBracket (traceBilinForm n) ω

theorem traceMatrixOmegaBracket_apply {n : ℕ} (ω : ℂ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    (traceMatrixOmegaBracket ω).bracket Φ Ψ Ω =
      Matrix.trace (Ω * Φ) • Ψ + ω • (Matrix.trace (Φ * Ψ) • Ω) +
        starRingEnd ℂ ω • (Matrix.trace (Ψ * Ω) • Φ) := rfl

/-- $M_n(\mathbb{C})$ equipped with `traceMatrixOmegaBracket ω` is a ternary `ω`-Lie algebra. -/
theorem traceMatrixOmegaBracket_isTernaryOmegaLieAlgebra (n : ℕ)
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Matrix (Fin n) (Fin n) ℂ) _ _ (traceMatrixOmegaBracket ω) :=
  reducedBilinBracket_isTernaryOmegaLieAlgebra (traceBilinForm_isSymm n) hω

/-- Nambu–Awata–Minic 3-Lie bracket on $M_n(\mathbb{C})$
(`\label{ternary commutator 3-Lie algebra}`, line 575):
`⟦Φ, Ψ, Ω⟧ = Tr(Φ)[Ψ, Ω] + Tr(Ψ)[Ω, Φ] + Tr(Ω)[Φ, Ψ]`. -/
def nambuAwataMinicBracket (n : ℕ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.trace Φ • (Ψ * Ω - Ω * Ψ) +
    Matrix.trace Ψ • (Ω * Φ - Φ * Ω) +
    Matrix.trace Ω • (Φ * Ψ - Ψ * Φ)

theorem nambuAwataMinicBracket_def (n : ℕ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Φ Ψ Ω =
      Matrix.trace Φ • (Ψ * Ω - Ω * Ψ) +
        Matrix.trace Ψ • (Ω * Φ - Φ * Ω) +
        Matrix.trace Ω • (Φ * Ψ - Ψ * Φ) := rfl

/-- Skew-symmetry of `nambuAwataMinicBracket` in the first two arguments (`main.tex` line 580). -/
theorem nambuAwataMinicBracket_swap_left_mid (n : ℕ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Ψ Φ Ω = -nambuAwataMinicBracket n Φ Ψ Ω := by
  simp only [nambuAwataMinicBracket_def, smul_sub]
  module

/-- Skew-symmetry of `nambuAwataMinicBracket` in the last two arguments (`main.tex` line 580). -/
theorem nambuAwataMinicBracket_swap_mid_right (n : ℕ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Φ Ω Ψ = -nambuAwataMinicBracket n Φ Ψ Ω := by
  simp only [nambuAwataMinicBracket_def, smul_sub]
  module

/-- Skew-symmetry of `nambuAwataMinicBracket` in the outer two arguments (`main.tex` line 580). -/
theorem nambuAwataMinicBracket_swap_left_right (n : ℕ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Ω Ψ Φ = -nambuAwataMinicBracket n Φ Ψ Ω := by
  simp only [nambuAwataMinicBracket_def, smul_sub]
  module

/-- Cyclic invariance of `nambuAwataMinicBracket` (`main.tex` line 580). -/
theorem nambuAwataMinicBracket_cycle (n : ℕ) (Φ Ψ Ω : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Ψ Ω Φ = nambuAwataMinicBracket n Φ Ψ Ω := by
  rw [nambuAwataMinicBracket_swap_left_mid, nambuAwataMinicBracket_swap_left_right, neg_neg]

/-- Vanishing of `nambuAwataMinicBracket` when the first two arguments coincide. -/
@[simp]
theorem nambuAwataMinicBracket_self_left (n : ℕ) (Φ Ω : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Φ Φ Ω = 0 := by
  simp only [nambuAwataMinicBracket_def, sub_self, smul_zero, smul_sub]
  module

/-- Vanishing of `nambuAwataMinicBracket` when the last two arguments coincide. -/
@[simp]
theorem nambuAwataMinicBracket_self_right (n : ℕ) (Φ Ψ : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Φ Ψ Ψ = 0 := by
  simp only [nambuAwataMinicBracket_def, sub_self, smul_zero, smul_sub]
  module

/-- Vanishing of `nambuAwataMinicBracket` when the outer two arguments coincide. -/
@[simp]
theorem nambuAwataMinicBracket_self_mid (n : ℕ) (Φ Ψ : Matrix (Fin n) (Fin n) ℂ) :
    nambuAwataMinicBracket n Φ Ψ Φ = 0 := by
  simp only [nambuAwataMinicBracket_def, sub_self, smul_zero, smul_sub]
  module

/-! ### 5. Rectangular Matrices $M_{m,n}(\mathbb{C})$ (`A * Bᵀ * C`, Lines 582–591) -/

/-- Rectangular matrix ternary product `(A, B, C) ↦ A * Bᵀ * C` on $M_{m,n}(\mathbb{C})$
(`main.tex` line 584). -/
@[instance_reducible]
def rectMatrixTernaryMul (m n : ℕ) : TernaryMul (Matrix (Fin m) (Fin n) ℂ) where
  tmul A B C := A * Bᵀ * C

theorem rectMatrixTernaryMul_apply (m n : ℕ) (A B C : Matrix (Fin m) (Fin n) ℂ) :
    (rectMatrixTernaryMul m n).tmul A B C = A * Bᵀ * C := rfl

/-- `A * Bᵀ * C` equips $M_{m,n}(\mathbb{C})$ with a `ℂ`-trilinear ternary multiplication. -/
theorem rectMatrix_isComplexTernaryAlgebra (m n : ℕ) :
    @IsComplexTernaryAlgebra (Matrix (Fin m) (Fin n) ℂ) _ _ (rectMatrixTernaryMul m n) := by
  let _ : TernaryMul (Matrix (Fin m) (Fin n) ℂ) := rectMatrixTernaryMul m n
  exact
    { tmul_add_left := fun A₁ A₂ B C ↦ by simp only [tmul, Matrix.add_mul]
      tmul_smul_left := fun r A B C ↦ by simp only [tmul, Matrix.smul_mul]
      tmul_add_mid := fun A B₁ B₂ C ↦ by
        simp only [tmul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
      tmul_smul_mid := fun r A B C ↦ by
        simp only [tmul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
      tmul_add_right := fun A B C₁ C₂ ↦ by simp only [tmul, Matrix.mul_add]
      tmul_smul_right := fun r A B C ↦ by simp only [tmul, Matrix.mul_smul] }

/-- `A * Bᵀ * C` on $M_{m,n}(\mathbb{C})$ satisfies ternary associativity of the second kind
(`main.tex` line 586). -/
theorem rectMatrix_isTernaryAssocSecondKind (m n : ℕ) :
    @IsTernaryAssocSecondKind (Matrix (Fin m) (Fin n) ℂ) (rectMatrixTernaryMul m n) := by
  let _ : TernaryMul (Matrix (Fin m) (Fin n) ℂ) := rectMatrixTernaryMul m n
  exact
    { assoc_second := fun A B C D F ↦ by
        simp only [tmul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc, and_self] }

/-- $M_{m,n}(\mathbb{C})$ with `A * Bᵀ * C` is a ternary algebra. -/
theorem rectMatrix_isTernaryAlgebra (m n : ℕ) :
    @IsTernaryAlgebra (Matrix (Fin m) (Fin n) ℂ) _ _ (rectMatrixTernaryMul m n) := by
  let _ : TernaryMul (Matrix (Fin m) (Fin n) ℂ) := rectMatrixTernaryMul m n
  exact ⟨rectMatrix_isComplexTernaryAlgebra m n, Or.inr (rectMatrix_isTernaryAssocSecondKind m n)⟩

/-- $M_{m,n}(\mathbb{C})$ equipped with the 6-term ternary commutator of `A * Bᵀ * C` at a
primitive cube root of unity `ω` is a ternary `ω`-Lie algebra (`main.tex` lines 588–591). -/
theorem rectMatrix_isTernaryOmegaLieAlgebra (m n : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω (Matrix (Fin m) (Fin n) ℂ) _ _
      ⟨@ternaryBracket (Matrix (Fin m) (Fin n) ℂ) _ _ (rectMatrixTernaryMul m n) ω⟩ := by
  let _ : TernaryMul (Matrix (Fin m) (Fin n) ℂ) := rectMatrixTernaryMul m n
  exact ternaryBracket_isTernaryOmegaLieAlgebra (rectMatrix_isTernaryAlgebra m n) hω

/-- Specialization of `rectMatrixTernaryMul 1 n` to `1 × n` row matrices recovers the dot-product
ternary product `(x ⬝ᵥ y) • z` on `Fin n → ℂ` (`main.tex` line 582). -/
theorem rectMatrix_one_row_eq_bilinTernaryMul (n : ℕ) (x y z : Fin n → ℂ) :
    (rectMatrixTernaryMul 1 n).tmul
        (Matrix.of fun (_ : Fin 1) j ↦ x j)
        (Matrix.of fun (_ : Fin 1) j ↦ y j)
        (Matrix.of fun (_ : Fin 1) j ↦ z j) =
      Matrix.of fun (_ : Fin 1) j ↦ ((bilinTernaryMul (dotBilinForm n)).tmul x y z) j := by
  ext i j
  fin_cases i
  simp only [rectMatrixTernaryMul_apply, bilinTernaryMul_apply, dotBilinForm_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Pi.smul_apply, smul_eq_mul]

end Papers.arxiv_2409_02557
