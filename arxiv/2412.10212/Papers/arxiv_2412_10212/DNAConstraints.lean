module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Priyanka Sharma, Ashutosh Singh, Om Prakash,
"DNA codes from (θ, d, γ)-constacyclic codes over Z_4 + ω Z_4", arXiv:2412.10212 (v2),
https://arxiv.org/abs/2412.10212. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_10212.RingAndSkewPoly

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# DNA Code Construction over $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$

This module formalizes Section 4 (DNA code construction over $\mathfrak{R}$) of Priyanka Sharma,
Ashutosh Singh, and Om Prakash, *"DNA codes from $(\text{\textbaro}, \mathfrak{d},
\gamma)$-constacyclic codes over $\mathbb{Z}_4 + \omega\mathbb{Z}_4$"* (`arXiv:2412.10212v2`):

1. **DNA alphabet $\{A, T, G, C\}$, Watson-Crick complement, and Table 1 correspondence**:
   * The DNA alphabet `DNABase` ($\{A, T, C, G\}$), the Watson-Crick involution
     `DNABase.complement` ($A \leftrightarrow T$, $C \leftrightarrow G$), the bijection
     `z4ToDNABase : ZMod 4 ≃ DNABase` ($0 \mapsto A$, $1 \mapsto T$, $2 \mapsto C$, $3 \mapsto G$),
     and the $\mathbb{Z}_4$-complement `complementZ4 x = 1 - x = 1 + 3 * x` intertwining with
     `DNABase.complement` (`z4ToDNABase_complementZ4`).
   * The Gray-induced DNA-pair correspondence `rToDNAPair : Z4Omega ≃ DNABase × DNABase` and
     complete verification of all $16$ rows of Table 1 (`\label{DNAcorres.}`,
     `table1_dna_correspondence`).
2. **Element-level complement $\mathfrak{a}^c$, pair-reverse $\mathfrak{a}^r$,
   pair-reverse-complement $\mathfrak{a}^{rc}$, and Lemma 4**:
   * `complementR`, `revR`, `revComplementR` on $\mathfrak{R}$, their Gray-map compatibilities
     (`grayMap_complementR`, `grayMap_revR`, `grayMap_revComplementR`), and the identities of
     Lemma 4 (`add_complementR`, `complementR_add_complementR`, `revR_add`,
     `one_add_three_mul_revR`, `one_add_three_mul_revComplementR`).
3. **Definition 4 (R-constraint, RC-constraint, DNA code), Gray-reverse resolution via
   $\text{\textbaro}$, and Theorem 7 (`\label{DNA}`)**:
   * Coordinate reversal `revVecZ4` and reverse-complement `revComplementVecZ4` on
     $\mathbb{Z}_4^m$, together with `IsRCodeZ4`, `IsRCCodeZ4`, and `IsDNACodeZ4`.
   * $\text{\textbaro}$-twisted reversal `grayRevVecR` ($\textfrak{c}^R$) and reverse-complement
     `grayRevComplementVecR` ($\textfrak{c}^{RC}$) on $\mathfrak{R}^n$, fundamental bridge
     theorems `grayMapVec_grayRevVecR` and `grayMapVec_grayRevComplementVecR`, the length-$8$
     motivating reversibility-problem example `motivatingCodeword8` (line 313), and the
     characterization Theorem 7 (`\label{DNA}`, `isRCCodeR_iff_isRCodeR_and_allOnes_mem`,
     `isDNACodeR_iff_isRCodeR_and_allOnes_mem`).
4. **Definition 5 (sum of codes), Lemma 5 (`\label{revsum}`), and Theorem 8 (`\label{DNA2}`,
   Construction 2)**:
   * Closure of R-codes under submodule sums (`isRCodeZ4_sup`, `isRCodeR_sup`) and Construction 2
     extending any R-code $\mathcal{C}_1$ by the all-ones code $\mathcal{C}_2 = \langle \mathbf{1}
     \rangle$ to obtain a DNA code (`isDNACodeR_sup_allOnesCodeR`).
5. **Self-reciprocal polynomials over $\mathbb{Z}_4$ and polynomial Gray-reverse identities for
   Theorems 5 & 6**:
   * Reciprocal polynomial `reciprocalPolyZ4`, self-reciprocity `IsSelfReciprocalZ4`, shifted
     self-reciprocity `reciprocalPolyZ4_mul_X_pow_eq_iff`, the embedding `ofZ4SkewPoly` into
     $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$, the polynomial Gray-reverse operator
     `skewPolyGrayRev`, and the four exact termwise algebraic identities for
     `skewPolyGrayRev n (X ^ i * (ofZ4SkewPoly g₁ + C ω * ofZ4SkewPoly g₂))` underlying
     Theorems 5 and 6 (`\label{CREven}`, `\label{CROdd}`).

## Main declarations

* `Z4Omega.DNABase`, `Z4Omega.DNABase.complement`, `Z4Omega.z4ToDNABase`,
  `Z4Omega.complementZ4`, `Z4Omega.rToDNAPair`, `Z4Omega.table1_dna_correspondence`
* `Z4Omega.complementR`, `Z4Omega.revR`, `Z4Omega.revComplementR`,
  `Z4Omega.add_complementR`, `Z4Omega.complementR_add_complementR`, `Z4Omega.revR_add`
* `Z4Omega.revVecZ4`, `Z4Omega.revComplementVecZ4`, `Z4Omega.IsRCodeZ4`,
  `Z4Omega.IsRCCodeZ4`, `Z4Omega.IsDNACodeZ4`, `Z4Omega.grayRevVecR`,
  `Z4Omega.grayRevComplementVecR`, `Z4Omega.grayMapVec_grayRevVecR`,
  `Z4Omega.grayMapVec_grayRevComplementVecR`, `Z4Omega.motivatingCodeword8`
* `Z4Omega.IsRCodeR`, `Z4Omega.IsRCCodeR`, `Z4Omega.IsDNACodeR`,
  `Z4Omega.allOnesVecR`, `Z4Omega.allOnesVecZ4`,
  `Z4Omega.isRCCodeR_iff_isRCodeR_and_allOnes_mem`,
  `Z4Omega.isDNACodeR_iff_isRCodeR_and_allOnes_mem`
* `Z4Omega.isRCodeZ4_sup`, `Z4Omega.isRCodeR_sup`, `Z4Omega.allOnesCodeR`,
  `Z4Omega.isRCodeR_allOnesCodeR`, `Z4Omega.isDNACodeR_sup_allOnesCodeR`
* `Z4Omega.reciprocalPolyZ4`, `Z4Omega.IsSelfReciprocalZ4`,
  `Z4Omega.isSelfReciprocalZ4_iff_coeff`, `Z4Omega.reciprocalPolyZ4_mul_X_pow_eq_iff`,
  `Z4Omega.ofZ4SkewPoly`, `Z4Omega.skewPolyGrayRev`,
  `Z4Omega.skewPolyGrayRev_term_of_even_sub_of_even`,
  `Z4Omega.skewPolyGrayRev_term_of_even_sub_of_odd`,
  `Z4Omega.skewPolyGrayRev_term_of_odd_sub_of_even`,
  `Z4Omega.skewPolyGrayRev_term_of_odd_sub_of_odd`

## Source correspondence

* Section 4, DNA code construction over $\mathfrak{R}$
  (`main.tex`, lines 275–514):
  * DNA alphabet $\{A, T, G, C\}$, Watson-Crick complement, and Definition 4 (lines 275–285):
    `DNABase`, `DNABase.complement`, `z4ToDNABase`, `complementZ4`, `revVecZ4`,
    `revComplementVecZ4`, `IsRCodeZ4`, `IsRCCodeZ4`, `IsDNACodeZ4`.
  * Table 1 (`\label{DNAcorres.}`, lines 286–311): `rToDNAPair`, `table1_dna_correspondence`.
  * Reversibility problem motivating example and $\text{\textbaro}$-twisted Gray-reverse
    resolution (lines 312–315): `motivatingCodeword8`, `grayRevVecR`, `grayRevComplementVecR`,
    `grayMapVec_grayRevVecR`, `grayMapVec_grayRevComplementVecR`.
  * Self-reciprocal polynomials and Theorems 5 & 6 (`\label{CREven}`, `\label{CROdd}`,
    lines 316–438): `reciprocalPolyZ4`, `IsSelfReciprocalZ4`, `isSelfReciprocalZ4_iff_coeff`,
    `reciprocalPolyZ4_mul_X_pow_eq_iff`, `ofZ4SkewPoly`, `skewPolyGrayRev`,
    `skewPolyGrayRev_term_of_even_sub_of_even`, `skewPolyGrayRev_term_of_even_sub_of_odd`,
    `skewPolyGrayRev_term_of_odd_sub_of_even`, `skewPolyGrayRev_term_of_odd_sub_of_odd`.
  * Lemma 4 (lines 440–447): `add_complementR`, `complementR_add_complementR`, `revR_add`.
  * Theorem 7 (`\label{DNA}`, lines 449–470): `grayRevComplementVecR_eq_allOnes_add_three_smul`,
    `grayRevVecR_eq_allOnes_add_three_smul`, `isRCCodeR_iff_isRCodeR_and_allOnes_mem`,
    `isDNACodeR_iff_isRCodeR_and_allOnes_mem`, `isRCCodeZ4_iff_isRCodeZ4_and_allOnes_mem`,
    `isDNACodeZ4_iff_isRCodeZ4_and_allOnes_mem`.
  * Definition 5 and Lemma 5 (`\label{revsum}`, lines 473–502): `isRCodeZ4_sup`, `isRCodeR_sup`.
  * Theorem 8 (`\label{DNA2}`, Construction 2, lines 504–513): `allOnesCodeR`,
    `isRCodeR_allOnesCodeR`, `isDNACodeR_sup_allOnesCodeR`.
-/

@[expose] public section

open Polynomial
open TauCeti (OreExtension)

namespace Papers.arxiv_2412_10212

namespace Z4Omega

/-! ### 1. DNA alphabet $\{A, T, G, C\}$, Watson-Crick complement, and Table 1 correspondence -/

/-- The four DNA nucleotide bases $\{A, T, C, G\}$ (Section 4, line 276). -/
inductive DNABase
  | A | T | C | G
  deriving DecidableEq

/-- The Watson-Crick complement rule on DNA bases: $A^c = T$, $T^c = A$, $C^c = G$, and
$G^c = C$ (Section 4, line 276). -/
def DNABase.complement : DNABase → DNABase
  | .A => .T | .T => .A | .C => .G | .G => .C

@[simp, grind =] theorem DNABase.complement_A : DNABase.A.complement = .T := rfl
@[simp, grind =] theorem DNABase.complement_T : DNABase.T.complement = .A := rfl
@[simp, grind =] theorem DNABase.complement_C : DNABase.C.complement = .G := rfl
@[simp, grind =] theorem DNABase.complement_G : DNABase.G.complement = .C := rfl

/-- The Watson-Crick complement on `DNABase` is an involution. -/
@[simp, grind =]
theorem DNABase.complement_complement (b : DNABase) : b.complement.complement = b := by
  cases b <;> rfl

/-- The standard bijection $\mathbb{Z}_4 \simeq \{A, T, C, G\}$ mapping
$0 \mapsto A$, $1 \mapsto T$, $2 \mapsto C$, and $3 \mapsto G$ (Section 4, line 276). -/
def z4ToDNABase : ZMod 4 ≃ DNABase where
  toFun x := match x.val with | 0 => .A | 1 => .T | 2 => .C | _ => .G
  invFun | .A => 0 | .T => 1 | .C => 2 | .G => 3
  left_inv x := by revert x; decide
  right_inv b := by cases b <;> rfl

/-- Finite type instance on `DNABase` with $4$ elements. -/
instance instFintypeDNABase : Fintype DNABase :=
  Fintype.ofEquiv (ZMod 4) z4ToDNABase

@[simp, grind =] theorem z4ToDNABase_zero : z4ToDNABase 0 = .A := rfl
@[simp, grind =] theorem z4ToDNABase_one : z4ToDNABase 1 = .T := rfl
@[simp, grind =] theorem z4ToDNABase_two : z4ToDNABase 2 = .C := rfl
@[simp, grind =] theorem z4ToDNABase_three : z4ToDNABase 3 = .G := rfl

@[simp, grind =] theorem z4ToDNABase_symm_A : z4ToDNABase.symm .A = 0 := rfl
@[simp, grind =] theorem z4ToDNABase_symm_T : z4ToDNABase.symm .T = 1 := rfl
@[simp, grind =] theorem z4ToDNABase_symm_C : z4ToDNABase.symm .C = 2 := rfl
@[simp, grind =] theorem z4ToDNABase_symm_G : z4ToDNABase.symm .G = 3 := rfl

/-- The Watson-Crick complement on $\mathbb{Z}_4$ under $0 \mapsto A, 1 \mapsto T, 2 \mapsto C,
3 \mapsto G$, given algebraically by $x^c = 1 - x = 1 + 3x$ ($0 \leftrightarrow 1$ and
$2 \leftrightarrow 3$). -/
def complementZ4 (x : ZMod 4) : ZMod 4 := 1 - x

theorem complementZ4_def (x : ZMod 4) : complementZ4 x = 1 - x := rfl

/-- In $\mathbb{Z}_4$, $1 - x = 1 + 3x$. -/
theorem complementZ4_eq_one_add_three_mul (x : ZMod 4) : complementZ4 x = 1 + 3 * x := by
  revert x; decide

@[simp, grind =]
theorem add_complementZ4 (x : ZMod 4) : x + complementZ4 x = 1 := add_sub_cancel x 1

@[simp, grind =]
theorem complementZ4_complementZ4 (x : ZMod 4) : complementZ4 (complementZ4 x) = x :=
  sub_sub_cancel 1 x

/-- `complementZ4` on $\mathbb{Z}_4$ corresponds to Watson-Crick complement `DNABase.complement`
under `z4ToDNABase`. -/
@[simp, grind =]
theorem z4ToDNABase_complementZ4 (x : ZMod 4) :
    z4ToDNABase (complementZ4 x) = (z4ToDNABase x).complement := by
  revert x; decide

/-- The one-to-one correspondence between elements of $\mathfrak{R} = \mathbb{Z}_4 +
\omega\mathbb{Z}_4$ and DNA base pairs via the Gray map $\phi(a + \omega b) = (a, a + b)$
(Table 1, `\label{DNAcorres.}`, lines 286–311). -/
def rToDNAPair : Z4Omega ≃ DNABase × DNABase :=
  grayRingEquiv.toEquiv.trans (Equiv.prodCongr z4ToDNABase z4ToDNABase)

theorem rToDNAPair_apply (r : Z4Omega) :
    rToDNAPair r = (z4ToDNABase (grayMap r).1, z4ToDNABase (grayMap r).2) := rfl

/-- **Table 1** (`\label{DNAcorres.}`, lines 291–311): complete verification of the $16$-element
correspondence between $\mathfrak{R}$ and DNA base pairs $\{A, T, C, G\}^2$ under the Gray map
$a + \omega b \mapsto (a, a + b)$. -/
theorem table1_dna_correspondence :
    rToDNAPair 0 = (.A, .A) ∧ rToDNAPair 1 = (.T, .T) ∧
    rToDNAPair 2 = (.C, .C) ∧ rToDNAPair 3 = (.G, .G) ∧
    rToDNAPair (2 * ω) = (.A, .C) ∧ rToDNAPair (1 + 2 * ω) = (.T, .G) ∧
    rToDNAPair (2 + 2 * ω) = (.C, .A) ∧ rToDNAPair (3 + 2 * ω) = (.G, .T) ∧
    rToDNAPair ω = (.A, .T) ∧ rToDNAPair (1 + ω) = (.T, .C) ∧
    rToDNAPair (2 + ω) = (.C, .G) ∧ rToDNAPair (3 + ω) = (.G, .A) ∧
    rToDNAPair (3 * ω) = (.A, .G) ∧ rToDNAPair (1 + 3 * ω) = (.T, .A) ∧
    rToDNAPair (2 + 3 * ω) = (.C, .T) ∧ rToDNAPair (3 + 3 * ω) = (.G, .C) := by
  decide

/-! ### 2. Element-level complement $\mathfrak{a}^c$, pair-reverse $\mathfrak{a}^r$,
pair-reverse-complement $\mathfrak{a}^{rc}$, and Lemma 4 -/

/-- The DNA complement $\mathfrak{a}^c = 1 - \mathfrak{a}$ of an element
$\mathfrak{a} \in \mathfrak{R}$, corresponding to complementing both DNA bases in Table 1
(Lemma 4, lines 440–447). -/
def complementR (r : Z4Omega) : Z4Omega := 1 - r

/-- The DNA pair-reverse $\mathfrak{a}^r = \text{\textbaro}(\mathfrak{a})$ of an element
$\mathfrak{a} \in \mathfrak{R}$, corresponding to reversing the order of the two DNA bases in
Table 1 (Section 4, lines 314–315 & Lemma 4(3)). -/
def revR (r : Z4Omega) : Z4Omega := thetaAlgHom r

/-- The DNA pair-reverse-complement $\mathfrak{a}^{rc} = 1 + 3\text{\textbaro}(\mathfrak{a})$
of an element $\mathfrak{a} \in \mathfrak{R}$, corresponding to reversing and complementing the
two DNA bases in Table 1 (Section 4, lines 315 & 459). -/
def revComplementR (r : Z4Omega) : Z4Omega := 1 + 3 * thetaAlgHom r

theorem complementR_def (r : Z4Omega) : complementR r = 1 - r := rfl
theorem revR_def (r : Z4Omega) : revR r = thetaAlgHom r := rfl
theorem revComplementR_def (r : Z4Omega) : revComplementR r = 1 + 3 * thetaAlgHom r := rfl

/-- In $\mathfrak{R}$, $\mathfrak{a}^c = 1 - \mathfrak{a} = 1 + 3\mathfrak{a}$. -/
theorem complementR_eq_one_add_three_mul (r : Z4Omega) : complementR r = 1 + 3 * r := by
  revert r; decide

/-- The pair-reverse-complement equals the complement of the pair-reverse:
$\mathfrak{a}^{rc} = (\mathfrak{a}^r)^c$. -/
theorem revComplementR_eq_complementR_revR (r : Z4Omega) :
    revComplementR r = complementR (revR r) := by
  rw [revComplementR_def, complementR_eq_one_add_three_mul, revR_def]

/-- The pair-reverse-complement equals the pair-reverse of the complement:
$\mathfrak{a}^{rc} = (\mathfrak{a}^c)^r$. -/
theorem revComplementR_eq_revR_complementR (r : Z4Omega) :
    revComplementR r = revR (complementR r) := by revert r; decide

/-- Under the Gray map $\phi$, `complementR` complements both $\mathbb{Z}_4$-components:
$\phi(\mathfrak{a}^c) = (\phi(\mathfrak{a})_1^c, \phi(\mathfrak{a})_2^c)$. -/
theorem grayMap_complementR (r : Z4Omega) :
    grayMap (complementR r) = (complementZ4 (grayMap r).1, complementZ4 (grayMap r).2) := by
  revert r; decide

/-- Under the Gray map $\phi$, `revR` swaps the two $\mathbb{Z}_4$-components:
$\phi(\mathfrak{a}^r) = (\phi(\mathfrak{a})_2, \phi(\mathfrak{a})_1)$. -/
theorem grayMap_revR (r : Z4Omega) : grayMap (revR r) = ((grayMap r).2, (grayMap r).1) :=
  grayMap_thetaAlgHom r

/-- Under the Gray map $\phi$, `revComplementR` swaps and complements the two
$\mathbb{Z}_4$-components:
$\phi(\mathfrak{a}^{rc}) = (\phi(\mathfrak{a})_2^c, \phi(\mathfrak{a})_1^c)$. -/
theorem grayMap_revComplementR (r : Z4Omega) :
    grayMap (revComplementR r) = (complementZ4 (grayMap r).2, complementZ4 (grayMap r).1) := by
  revert r; decide

/-- **Lemma 4(1)** (line 443): $\mathfrak{a} + \mathfrak{a}^c = 1$ for all
$\mathfrak{a} \in \mathfrak{R}$. -/
@[simp, grind =]
theorem add_complementR (a : Z4Omega) : a + complementR a = 1 := add_sub_cancel a 1

/-- **Lemma 4(2)** (line 444):
$\mathfrak{a}^c + \mathfrak{b}^c = (\mathfrak{a} + \mathfrak{b})^c + 1$ for all
$\mathfrak{a}, \mathfrak{b} \in \mathfrak{R}$. -/
theorem complementR_add_complementR (a b : Z4Omega) :
    complementR a + complementR b = complementR (a + b) + 1 := by
  simp only [complementR_def]; ring

/-- **Lemma 4(3)** (line 445):
$(\mathfrak{a} + \mathfrak{b})^r = \text{\textbaro}(\mathfrak{a}) +
\text{\textbaro}(\mathfrak{b})$ for all $\mathfrak{a}, \mathfrak{b} \in \mathfrak{R}$. -/
theorem revR_add (a b : Z4Omega) : revR (a + b) = thetaAlgHom a + thetaAlgHom b :=
  map_add thetaAlgHom a b

/-- Algebraic identity $1 + 3\mathfrak{a}^r = \mathfrak{a}^{rc}$ used in the proof of Theorem 7
(line 459). -/
@[simp, grind =]
theorem one_add_three_mul_revR (a : Z4Omega) : 1 + 3 * revR a = revComplementR a := rfl

/-- Algebraic identity $1 + 3\mathfrak{a}^{rc} = \mathfrak{a}^r$ used in the proof of Theorem 7
(line 466). -/
@[simp, grind =]
theorem one_add_three_mul_revComplementR (a : Z4Omega) : 1 + 3 * revComplementR a = revR a := by
  revert a; decide

@[simp, grind =]
theorem revR_revR (a : Z4Omega) : revR (revR a) = a := thetaAlgHom_apply_thetaAlgHom a

@[simp, grind =]
theorem revComplementR_revComplementR (a : Z4Omega) : revComplementR (revComplementR a) = a := by
  revert a; decide

/-! ### 3. Definition 4, Gray-reverse resolution via $\text{\textbaro}$, and Theorem 7
(`\label{DNA}`) -/

/-- Coordinate reversal $x^r = (x_{m-1}, x_{m-2}, \dots, x_0)$ of a vector $x \in \mathbb{Z}_4^m$
(Definition 4(1), line 281). -/
def revVecZ4 {m : ℕ} (v : Fin m → ZMod 4) : Fin m → ZMod 4 :=
  fun i ↦ v ⟨m - 1 - i.1, by omega⟩

/-- Coordinate reverse-complement $x^{rc} = (x_{m-1}^c, \dots, x_1^c, x_0^c)$ of a vector
$x \in \mathbb{Z}_4^m$ (Definition 4(2), line 282). -/
def revComplementVecZ4 {m : ℕ} (v : Fin m → ZMod 4) : Fin m → ZMod 4 :=
  fun i ↦ complementZ4 (v ⟨m - 1 - i.1, by omega⟩)

/-- **Definition 4(1)** (line 281): a linear code $\mathfrak{D} \subseteq \mathbb{Z}_4^m$ satisfies
the R-constraint (is an R-code) if it is closed under coordinate reversal `revVecZ4`. -/
def IsRCodeZ4 {m : ℕ} (D : Submodule (ZMod 4) (Fin m → ZMod 4)) : Prop :=
  ∀ v ∈ D, revVecZ4 v ∈ D

/-- **Definition 4(2)** (line 282): a linear code $\mathfrak{D} \subseteq \mathbb{Z}_4^m$ satisfies
the RC-constraint (is an RC-code) if it is closed under coordinate reverse-complement
`revComplementVecZ4`. -/
def IsRCCodeZ4 {m : ℕ} (D : Submodule (ZMod 4) (Fin m → ZMod 4)) : Prop :=
  ∀ v ∈ D, revComplementVecZ4 v ∈ D

/-- **Definition 4** (line 284): a linear code $\mathfrak{D} \subseteq \mathbb{Z}_4^m$ is a DNA
code if it satisfies both the R-constraint and the RC-constraint. -/
def IsDNACodeZ4 {m : ℕ} (D : Submodule (ZMod 4) (Fin m → ZMod 4)) : Prop :=
  IsRCodeZ4 D ∧ IsRCCodeZ4 D

/-- The $\text{\textbaro}$-twisted Gray-reverse
$\textfrak{c}^R = (\text{\textbaro}(\textfrak{c}_{n-1}), \dots,
\text{\textbaro}(\textfrak{c}_1), \text{\textbaro}(\textfrak{c}_0)) =
(\textfrak{c}_{n-1}^r, \dots, \textfrak{c}_1^r, \textfrak{c}_0^r)$ of a codeword
$\textfrak{c} \in \mathfrak{R}^n$ (Section 4, line 315). -/
def grayRevVecR {n : ℕ} (c : Fin n → Z4Omega) : Fin n → Z4Omega :=
  fun i ↦ revR (c ⟨n - 1 - i.1, by omega⟩)

/-- The $\text{\textbaro}$-twisted Gray-reverse-complement
$\textfrak{c}^{RC} = (\textfrak{c}_{n-1}^{rc}, \dots, \textfrak{c}_1^{rc}, \textfrak{c}_0^{rc})$
of a codeword $\textfrak{c} \in \mathfrak{R}^n$ (Section 4, line 315). -/
def grayRevComplementVecR {n : ℕ} (c : Fin n → Z4Omega) : Fin n → Z4Omega :=
  fun i ↦ revComplementR (c ⟨n - 1 - i.1, by omega⟩)

/-- **Fundamental Gray-reverse bridge theorem** (Section 4, line 315): the Gray image of
$\textfrak{c}^R = (\text{\textbaro}(\textfrak{c}_{n-1}), \dots,
\text{\textbaro}(\textfrak{c}_0))$ equals the exact coordinate reversal of the Gray image
$\Phi(\textfrak{c}) \in \mathbb{Z}_4^{2n}$. -/
theorem grayMapVec_grayRevVecR {n : ℕ} (c : Fin n → Z4Omega) :
    grayMapVec n (grayRevVecR c) = revVecZ4 (grayMapVec n c) := by
  ext j
  change (if j.1 % 2 = 0 then (grayRevVecR c ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).a
      else (grayRevVecR c ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).a +
        (grayRevVecR c ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).b) =
    (if (2 * n - 1 - j.1) % 2 = 0 then (c ⟨(2 * n - 1 - j.1) / 2, by omega⟩).a
    else (c ⟨(2 * n - 1 - j.1) / 2, by omega⟩).a + (c ⟨(2 * n - 1 - j.1) / 2, by omega⟩).b)
  have hdiv : (2 * n - 1 - j.1) / 2 = n - 1 - j.1 / 2 := by omega
  have hidx : (⟨(2 * n - 1 - j.1) / 2, by omega⟩ : Fin n) = ⟨n - 1 - j.1 / 2, by omega⟩ :=
    Fin.ext hdiv
  split_ifs with h1 h2 h2
  · exfalso; omega
  · simp only [grayRevVecR, revR_def, thetaAlgHom_a, hidx]
  · simp only [grayRevVecR, hidx]
    change (grayMap (revR (c ⟨n - 1 - j.1 / 2, by omega⟩))).2 = _
    rw [grayMap_revR, grayMap_fst]
  · exfalso; omega

/-- **Fundamental Gray-reverse-complement bridge theorem** (Section 4, line 315): the Gray image of
$\textfrak{c}^{RC} = (\textfrak{c}_{n-1}^{rc}, \dots, \textfrak{c}_0^{rc})$ equals the exact
coordinate reverse-complement of the Gray image $\Phi(\textfrak{c}) \in \mathbb{Z}_4^{2n}$. -/
theorem grayMapVec_grayRevComplementVecR {n : ℕ} (c : Fin n → Z4Omega) :
    grayMapVec n (grayRevComplementVecR c) = revComplementVecZ4 (grayMapVec n c) := by
  ext j
  change (if j.1 % 2 = 0 then (grayRevComplementVecR c ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).a
      else (grayRevComplementVecR c ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).a +
        (grayRevComplementVecR c ⟨j.1 / 2, Nat.div_lt_of_lt_mul j.2⟩).b) =
    complementZ4 (if (2 * n - 1 - j.1) % 2 = 0 then (c ⟨(2 * n - 1 - j.1) / 2, by omega⟩).a
    else (c ⟨(2 * n - 1 - j.1) / 2, by omega⟩).a + (c ⟨(2 * n - 1 - j.1) / 2, by omega⟩).b)
  have hdiv : (2 * n - 1 - j.1) / 2 = n - 1 - j.1 / 2 := by omega
  have hidx : (⟨(2 * n - 1 - j.1) / 2, by omega⟩ : Fin n) = ⟨n - 1 - j.1 / 2, by omega⟩ :=
    Fin.ext hdiv
  split_ifs with h1 h2 h2
  · exfalso; omega
  · simp only [grayRevComplementVecR, hidx]
    change (grayMap (revComplementR (c ⟨n - 1 - j.1 / 2, by omega⟩))).1 = _
    rw [grayMap_revComplementR, grayMap_snd]
  · simp only [grayRevComplementVecR, hidx]
    change (grayMap (revComplementR (c ⟨n - 1 - j.1 / 2, by omega⟩))).2 = _
    rw [grayMap_revComplementR, grayMap_fst]
  · exfalso; omega

/-- The length-$8$ motivating codeword
$(3 + 3\omega) + (3 + \omega)x + (3 + 3\omega)x^2 + (1 + 3\omega)x^3 + (3 + 3\omega)x^4 +
(3 + \omega)x^5 + (3 + 3\omega)x^6 + (1 + 3\omega)x^7 \in \mathfrak{R}^8$ illustrating the DNA
pair reversibility problem (Section 4, line 313). -/
def motivatingCodeword8 : Fin 8 → Z4Omega
  | ⟨0, _⟩ => 3 + 3 * ω | ⟨1, _⟩ => 3 + ω | ⟨2, _⟩ => 3 + 3 * ω | ⟨3, _⟩ => 1 + 3 * ω
  | ⟨4, _⟩ => 3 + 3 * ω | ⟨5, _⟩ => 3 + ω | ⟨6, _⟩ => 3 + 3 * ω | ⟨7, _⟩ => 1 + 3 * ω

/-- **Reversibility problem (Section 4, line 313)**: naive coordinate reversal of
`motivatingCodeword8` over $\mathfrak{R}^8$ (producing DNA sequence `TAGCGAGCTAGCGAGC`) does NOT
map under $\Phi$ to the reverse of $\Phi(\text{motivatingCodeword8})$ (`ATCGAGCGATCGAGCG`). -/
theorem motivatingCodeword8_naiveRev_grayMapVec_ne :
    grayMapVec 8 (fun i : Fin 8 ↦ motivatingCodeword8 ⟨7 - i.1, by omega⟩) ≠
      revVecZ4 (grayMapVec 8 motivatingCodeword8) := by
  decide

/-- **Resolution of the reversibility problem via $\text{\textbaro}$ (Section 4, lines 313–315)**:
the $\text{\textbaro}$-twisted Gray-reverse `grayRevVecR motivatingCodeword8` maps under $\Phi$ to
the exact reverse `revVecZ4 (grayMapVec 8 motivatingCodeword8)`. -/
theorem motivatingCodeword8_grayRevVecR_grayMapVec_eq :
    grayMapVec 8 (grayRevVecR motivatingCodeword8) =
      revVecZ4 (grayMapVec 8 motivatingCodeword8) :=
  grayMapVec_grayRevVecR motivatingCodeword8

/-- A linear code $\mathcal{C} \subseteq \mathfrak{R}^n$ is an R-code over $\mathfrak{R}$ if it is
closed under the $\text{\textbaro}$-twisted Gray-reverse $\textfrak{c} \mapsto \textfrak{c}^R$
(Section 4, lines 315 & 320). -/
def IsRCodeR {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) : Prop :=
  ∀ c ∈ C, grayRevVecR c ∈ C

/-- A linear code $\mathcal{C} \subseteq \mathfrak{R}^n$ is an RC-code over $\mathfrak{R}$ if it is
closed under the $\text{\textbaro}$-twisted Gray-reverse-complement
$\textfrak{c} \mapsto \textfrak{c}^{RC}$ (Section 4, lines 315 & 450). -/
def IsRCCodeR {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) : Prop :=
  ∀ c ∈ C, grayRevComplementVecR c ∈ C

/-- A linear code $\mathcal{C} \subseteq \mathfrak{R}^n$ is a DNA code over $\mathfrak{R}$ if it is
both an R-code and an RC-code (Definition 4, lines 284 & 315). -/
def IsDNACodeR {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) : Prop :=
  IsRCodeR C ∧ IsRCCodeR C

/-- The all-ones vector $(1, 1, \dots, 1) \in \mathfrak{R}^n$, corresponding to the polynomial
$1 + x + \cdots + x^{n-1}$ (Theorem 7, line 450, and Theorem 8, line 505). -/
def allOnesVecR (n : ℕ) : Fin n → Z4Omega := fun _ ↦ 1

/-- The all-ones vector $(1, 1, \dots, 1) \in \mathbb{Z}_4^m$ (Theorem 8, line 512). -/
def allOnesVecZ4 (m : ℕ) : Fin m → ZMod 4 := fun _ ↦ 1

/-- The Gray image of the all-ones vector of length $n$ over $\mathfrak{R}$ is the all-ones vector
of length $2n$ over $\mathbb{Z}_4$ (Theorem 8 proof, line 512). -/
@[simp, grind =]
theorem grayMapVec_allOnesVecR (n : ℕ) :
    grayMapVec n (allOnesVecR n) = allOnesVecZ4 (2 * n) := by
  ext j
  change (if j.1 % 2 = 0 then (1 : Z4Omega).a else (1 : Z4Omega).a + (1 : Z4Omega).b) = 1
  split_ifs <;> rfl

/-- Vector identity $\textfrak{c}^{RC} = (1, \dots, 1) + 3\textfrak{c}^R$ in $\mathfrak{R}^n$
(Theorem 7 proof, lines 457–460). -/
theorem grayRevComplementVecR_eq_allOnes_add_three_smul {n : ℕ} (c : Fin n → Z4Omega) :
    grayRevComplementVecR c = allOnesVecR n + (3 : Z4Omega) • grayRevVecR c := by
  funext i
  exact (one_add_three_mul_revR (c ⟨n - 1 - i.1, by omega⟩)).symm

/-- Vector identity $\textfrak{c}^R = (1, \dots, 1) + 3\textfrak{c}^{RC}$ in $\mathfrak{R}^n$
(Theorem 7 proof, lines 465–467). -/
theorem grayRevVecR_eq_allOnes_add_three_smul {n : ℕ} (c : Fin n → Z4Omega) :
    grayRevVecR c = allOnesVecR n + (3 : Z4Omega) • grayRevComplementVecR c := by
  funext i
  exact (one_add_three_mul_revComplementR (c ⟨n - 1 - i.1, by omega⟩)).symm

/-- **Theorem 7** (`\label{DNA}`, lines 449–470): a linear code $\mathcal{C} \subseteq
\mathfrak{R}^n$ is an RC-code if and only if $\mathcal{C}$ is an R-code and the all-ones vector
$(1, 1, \dots, 1)$ (corresponding to $1 + x + \cdots + x^{n-1}$) belongs to $\mathcal{C}$. -/
theorem isRCCodeR_iff_isRCodeR_and_allOnes_mem {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsRCCodeR C ↔ IsRCodeR C ∧ allOnesVecR n ∈ C := by
  constructor
  · intro hRC
    have hones : allOnesVecR n ∈ C := by
      have h0 : grayRevComplementVecR (0 : Fin n → Z4Omega) = allOnesVecR n := by
        funext i; change revComplementR 0 = 1; decide
      rw [← h0]; exact hRC 0 C.zero_mem
    refine ⟨fun c hc ↦ ?_, hones⟩
    rw [grayRevVecR_eq_allOnes_add_three_smul]
    exact C.add_mem hones (C.smul_mem 3 (hRC c hc))
  · rintro ⟨hR, hones⟩ c hc
    rw [grayRevComplementVecR_eq_allOnes_add_three_smul]
    exact C.add_mem hones (C.smul_mem 3 (hR c hc))

/-- Consequence of **Theorem 7** (`\label{DNA}`): a linear code $\mathcal{C} \subseteq
\mathfrak{R}^n$ is a DNA code if and only if $\mathcal{C}$ is an R-code and
$(1, 1, \dots, 1) \in \mathcal{C}$. -/
theorem isDNACodeR_iff_isRCodeR_and_allOnes_mem {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsDNACodeR C ↔ IsRCodeR C ∧ allOnesVecR n ∈ C := by
  rw [IsDNACodeR, isRCCodeR_iff_isRCodeR_and_allOnes_mem, and_self_left]

/-- $\mathbb{Z}_4$-counterpart of **Theorem 7** (`\label{DNA}`): a linear code
$\mathfrak{D} \subseteq \mathbb{Z}_4^m$ is an RC-code if and only if $\mathfrak{D}$ is an R-code
and $(1, 1, \dots, 1) \in \mathfrak{D}$. -/
theorem isRCCodeZ4_iff_isRCodeZ4_and_allOnes_mem {m : ℕ}
    (D : Submodule (ZMod 4) (Fin m → ZMod 4)) :
    IsRCCodeZ4 D ↔ IsRCodeZ4 D ∧ allOnesVecZ4 m ∈ D := by
  have hrc_eq : ∀ v : Fin m → ZMod 4,
      revComplementVecZ4 v = allOnesVecZ4 m + (3 : ZMod 4) • revVecZ4 v := fun v ↦ by
    ext i; exact complementZ4_eq_one_add_three_mul (v ⟨m - 1 - i.1, by omega⟩)
  have hr_eq : ∀ v : Fin m → ZMod 4,
      revVecZ4 v = allOnesVecZ4 m + (3 : ZMod 4) • revComplementVecZ4 v := fun v ↦ by
    ext i
    change v ⟨m - 1 - i.1, by omega⟩ = 1 + 3 * complementZ4 (v ⟨m - 1 - i.1, by omega⟩)
    rw [← complementZ4_eq_one_add_three_mul, complementZ4_complementZ4]
  constructor
  · intro hRC
    have hones : allOnesVecZ4 m ∈ D := by
      have h0 : revComplementVecZ4 (0 : Fin m → ZMod 4) = allOnesVecZ4 m := by ext i; rfl
      rw [← h0]; exact hRC 0 D.zero_mem
    refine ⟨fun v hv ↦ ?_, hones⟩
    rw [hr_eq]; exact D.add_mem hones (D.smul_mem 3 (hRC v hv))
  · rintro ⟨hR, hones⟩ v hv
    rw [hrc_eq]; exact D.add_mem hones (D.smul_mem 3 (hR v hv))

/-- $\mathbb{Z}_4$-counterpart of **Theorem 7** (`\label{DNA}`): a linear code
$\mathfrak{D} \subseteq \mathbb{Z}_4^m$ is a DNA code if and only if $\mathfrak{D}$ is an R-code
and $(1, 1, \dots, 1) \in \mathfrak{D}$. -/
theorem isDNACodeZ4_iff_isRCodeZ4_and_allOnes_mem {m : ℕ}
    (D : Submodule (ZMod 4) (Fin m → ZMod 4)) :
    IsDNACodeZ4 D ↔ IsRCodeZ4 D ∧ allOnesVecZ4 m ∈ D := by
  rw [IsDNACodeZ4, isRCCodeZ4_iff_isRCodeZ4_and_allOnes_mem, and_self_left]

/-! ### 4. Definition 5 (sum of codes), Lemma 5 (`\label{revsum}`), and Theorem 8 (`\label{DNA2}`,
Construction 2) -/

/-- `revVecZ4` is additive on $\mathbb{Z}_4^m$ (Lemma 5 proof, lines 494–499). -/
@[simp, grind =]
theorem revVecZ4_add {m : ℕ} (u v : Fin m → ZMod 4) :
    revVecZ4 (u + v) = revVecZ4 u + revVecZ4 v := rfl

/-- `grayRevVecR` is additive on $\mathfrak{R}^n$. -/
@[simp, grind =]
theorem grayRevVecR_add {n : ℕ} (c₁ c₂ : Fin n → Z4Omega) :
    grayRevVecR (c₁ + c₂) = grayRevVecR c₁ + grayRevVecR c₂ := by
  funext i; exact revR_add (c₁ ⟨n - 1 - i.1, by omega⟩) (c₂ ⟨n - 1 - i.1, by omega⟩)

/-- **Lemma 5** (`\label{revsum}`, lines 478–502, $\mathbb{Z}_4$-formulation): if
$\mathfrak{D}_1, \mathfrak{D}_2 \subseteq \mathbb{Z}_4^m$ are R-codes, then their sum
$\mathfrak{D}_1 + \mathfrak{D}_2 = \mathfrak{D}_1 \sqcup \mathfrak{D}_2$ is an R-code. -/
theorem isRCodeZ4_sup {m : ℕ} {D₁ D₂ : Submodule (ZMod 4) (Fin m → ZMod 4)}
    (h₁ : IsRCodeZ4 D₁) (h₂ : IsRCodeZ4 D₂) : IsRCodeZ4 (D₁ ⊔ D₂) := by
  intro v hv; rw [Submodule.mem_sup] at hv ⊢
  rcases hv with ⟨u, hu, w, hw, rfl⟩
  exact ⟨revVecZ4 u, h₁ u hu, revVecZ4 w, h₂ w hw, (revVecZ4_add u w).symm⟩

/-- **Lemma 5** (`\label{revsum}`, lines 478–502, $\mathfrak{R}$-formulation): if
$\mathcal{C}_1, \mathcal{C}_2 \subseteq \mathfrak{R}^n$ are R-codes, then their sum
$\mathcal{C}_1 + \mathcal{C}_2 = \mathcal{C}_1 \sqcup \mathcal{C}_2$ is an R-code. -/
theorem isRCodeR_sup {n : ℕ} {C₁ C₂ : Submodule Z4Omega (Fin n → Z4Omega)}
    (h₁ : IsRCodeR C₁) (h₂ : IsRCodeR C₂) : IsRCodeR (C₁ ⊔ C₂) := by
  intro c hc; rw [Submodule.mem_sup] at hc ⊢
  rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  exact ⟨grayRevVecR c₁, h₁ c₁ hc₁, grayRevVecR c₂, h₂ c₂ hc₂, (grayRevVecR_add c₁ c₂).symm⟩

/-- The linear code $\mathcal{C}_2 = \langle (1, 1, \dots, 1) \rangle \subseteq \mathfrak{R}^n$
generated by the all-$1$ vector of length $n$ over $\mathfrak{R}$
(Theorem 8, Construction 2, lines 504–510). -/
def allOnesCodeR (n : ℕ) : Submodule Z4Omega (Fin n → Z4Omega) :=
  Submodule.span Z4Omega {allOnesVecR n}

/-- The all-$1$ vector belongs to `allOnesCodeR n`. -/
theorem allOnesVecR_mem_allOnesCodeR (n : ℕ) : allOnesVecR n ∈ allOnesCodeR n :=
  Submodule.subset_span (Set.mem_singleton _)

/-- The code `allOnesCodeR n` generated by the all-$1$ vector is an R-code over $\mathfrak{R}$
(Theorem 8 proof, lines 509–511). -/
theorem isRCodeR_allOnesCodeR (n : ℕ) : IsRCodeR (allOnesCodeR n) := by
  intro c hc; rw [allOnesCodeR, Submodule.mem_span_singleton] at hc ⊢
  rcases hc with ⟨r, rfl⟩
  refine ⟨thetaAlgHom r, ?_⟩
  funext i; change thetaAlgHom r * 1 = thetaAlgHom (r * 1); rw [mul_one, mul_one]

/-- **Theorem 8 (Construction 2)** (`\label{DNA2}`, lines 504–513): if
$\mathcal{C}_1 \subseteq \mathfrak{R}^n$ is an R-code and $\mathcal{C}_2 = \text{allOnesCodeR } n$
is the code generated by the all-$1$ vector of length $n$, then $\mathcal{C}_1 + \mathcal{C}_2$ is
a DNA code. -/
theorem isDNACodeR_sup_allOnesCodeR {n : ℕ} {C₁ : Submodule Z4Omega (Fin n → Z4Omega)}
    (h₁ : IsRCodeR C₁) : IsDNACodeR (C₁ ⊔ allOnesCodeR n) := by
  rw [isDNACodeR_iff_isRCodeR_and_allOnes_mem]
  exact ⟨isRCodeR_sup h₁ (isRCodeR_allOnesCodeR n),
    Submodule.mem_sup_right (allOnesVecR_mem_allOnesCodeR n)⟩

/-! ### 5. Self-reciprocal polynomials over $\mathbb{Z}_4$ and polynomial Gray-reverse identities
for Theorems 5 & 6 -/

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 4))
    (i : ℕ) : (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp

/-- The reciprocal polynomial $f^*(x) = \sum_{i=0}^{\deg f} f_i x^{\deg f - i}$ of a polynomial
$f(x) \in \mathbb{Z}_4[x]$ (Section 4, line 317). -/
noncomputable def reciprocalPolyZ4 (f : Polynomial (ZMod 4)) : Polynomial (ZMod 4) :=
  ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial (f.natDegree - i) (f.coeff i)

/-- A polynomial $f(x) \in \mathbb{Z}_4[x]$ is self-reciprocal if $f^*(x) = f(x)$
(Section 4, line 317). -/
def IsSelfReciprocalZ4 (f : Polynomial (ZMod 4)) : Prop := reciprocalPolyZ4 f = f

/-- For $i \le \deg f$, the $i$-th coefficient of $f^*(x)$ is $f_{\deg f - i}$. -/
theorem coeff_reciprocalPolyZ4 (f : Polynomial (ZMod 4)) {i : ℕ} (hi : i ≤ f.natDegree) :
    (reciprocalPolyZ4 f).coeff i = f.coeff (f.natDegree - i) := by
  rw [reciprocalPolyZ4, poly_coeff_sum, Finset.sum_eq_single (f.natDegree - i)]
  · simp [Polynomial.coeff_monomial, Nat.sub_sub_self hi]
  · intro j hj hne; rw [Finset.mem_range] at hj
    simp [Polynomial.coeff_monomial, show f.natDegree - j ≠ i by omega]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

/-- For $i > \deg f$, the $i$-th coefficient of $f^*(x)$ vanishes. -/
theorem coeff_reciprocalPolyZ4_of_gt (f : Polynomial (ZMod 4)) {i : ℕ} (hi : f.natDegree < i) :
    (reciprocalPolyZ4 f).coeff i = 0 := by
  rw [reciprocalPolyZ4, poly_coeff_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [Polynomial.coeff_monomial, show f.natDegree - j ≠ i by omega]

/-- A polynomial $f(x) \in \mathbb{Z}_4[x]$ is self-reciprocal if and only if
$f_{\deg f - i} = f_i$ for all $i \le \deg f$ (Condition 1 of Theorems 5 & 6, lines 322 & 428). -/
theorem isSelfReciprocalZ4_iff_coeff (f : Polynomial (ZMod 4)) :
    IsSelfReciprocalZ4 f ↔ ∀ i ≤ f.natDegree, f.coeff (f.natDegree - i) = f.coeff i := by
  rw [IsSelfReciprocalZ4]; constructor
  · intro h i hi; rw [← coeff_reciprocalPolyZ4 f hi, h]
  · intro h; ext i
    by_cases hi : i ≤ f.natDegree
    · rw [coeff_reciprocalPolyZ4 f hi, h i hi]
    · have hgt : f.natDegree < i := Nat.lt_of_not_ge hi
      rw [coeff_reciprocalPolyZ4_of_gt f hgt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Shifted self-reciprocity characterization (Condition 2 of Theorems 5 & 6, lines 323 & 429):
for $g_2 \in \mathbb{Z}_4[x]$ with $\deg g_2 \le m$, we have
$g_2^*(x) x^{m - \deg g_2} = g_2(x)$ if and only if $(g_2)_{m - i} = (g_2)_i$ for all
$i \le m$. -/
theorem reciprocalPolyZ4_mul_X_pow_eq_iff (g₂ : Polynomial (ZMod 4)) {m : ℕ}
    (hm : g₂.natDegree ≤ m) :
    reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂ ↔
      ∀ i ≤ m, g₂.coeff (m - i) = g₂.coeff i := by
  have hsum : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) =
      ∑ j ∈ Finset.range (g₂.natDegree + 1), Polynomial.monomial (m - j) (g₂.coeff j) := by
    rw [reciprocalPolyZ4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hdeg_eq : g₂.natDegree - j + (m - g₂.natDegree) = m - j := by omega
    rw [Polynomial.monomial_mul_X_pow, hdeg_eq]
  have hcoeff_le : ∀ i ≤ m,
      (reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree)).coeff i = g₂.coeff (m - i) := by
    intro i hi; rw [hsum, poly_coeff_sum]
    by_cases hmi : m - i ≤ g₂.natDegree
    · rw [Finset.sum_eq_single (m - i)]
      · simp [Polynomial.coeff_monomial, show m - (m - i) = i by omega]
      · intro j hj hne; rw [Finset.mem_range] at hj
        simp [Polynomial.coeff_monomial, show m - j ≠ i by omega]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have hgt : g₂.natDegree < m - i := Nat.lt_of_not_ge hmi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [Polynomial.coeff_monomial, show m - j ≠ i by omega]
  have hcoeff_gt : ∀ i, m < i →
      (reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree)).coeff i = 0 := by
    intro i hi; rw [hsum, poly_coeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Polynomial.coeff_monomial, show m - j ≠ i by omega]
  constructor
  · intro h i hi; rw [← hcoeff_le i hi, h]
  · intro h; ext i
    by_cases hi : i ≤ m
    · rw [hcoeff_le i hi, h i hi]
    · have hgt : m < i := Nat.lt_of_not_ge hi
      rw [hcoeff_gt i hgt, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hm hgt)]

section SkewPolyIdentities

variable {α : Z4Omega} {hα : IsValidAlpha α}

private theorem ore_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewPoly α hα)
    (i : ℕ) : OreExtension.coeff (∑ x ∈ s, f x) i = ∑ x ∈ s, OreExtension.coeff (f x) i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Embedding of a polynomial $f(x) \in \mathbb{Z}_4[x]$ into the skew polynomial ring
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ via `ofZ4 : ZMod 4 →+* Z4Omega`. -/
noncomputable def ofZ4SkewPoly (f : Polynomial (ZMod 4)) : SkewPoly α hα :=
  ∑ i ∈ Finset.range (f.natDegree + 1), OreExtension.monomial i (ofZ4 (f.coeff i))

@[simp, grind =]
theorem coeff_ofZ4SkewPoly (f : Polynomial (ZMod 4)) (i : ℕ) :
    OreExtension.coeff (ofZ4SkewPoly (α := α) (hα := hα) f) i = ofZ4 (f.coeff i) := by
  rw [ofZ4SkewPoly, ore_coeff_sum]
  by_cases hi : i ≤ f.natDegree
  · rw [Finset.sum_eq_single i]
    · rw [OreExtension.coeff_monomial, ite_eq_left rfl]
    · intro j _ hne; rw [OreExtension.coeff_monomial, ite_eq_right hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · have hgt : f.natDegree < i := Nat.lt_of_not_ge hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [OreExtension.coeff_monomial, ite_eq_right (by omega)]

/-- Every polynomial $f(x) \in \mathbb{Z}_4[x]$ commutes with $x^n$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem X_pow_mul_ofZ4SkewPoly (n : ℕ) (f : Polynomial (ZMod 4)) :
    (OreExtension.X : SkewPoly α hα) ^ n * ofZ4SkewPoly f =
      ofZ4SkewPoly f * (OreExtension.X : SkewPoly α hα) ^ n := by
  rw [ofZ4SkewPoly, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc, X_pow_mul_C_ofZ4, mul_assoc,
    ← pow_add, add_comm n i, pow_add, ← mul_assoc]

/-- Right multiplication by `OreExtension.X ^ d` shifts coefficients by `d`. -/
theorem coeff_mul_X_pow_skewPoly (p : SkewPoly α hα) (d k : ℕ) :
    OreExtension.coeff (p * (OreExtension.X : SkewPoly α hα) ^ d) k =
      if d ≤ k then OreExtension.coeff p (k - d) else 0 := by
  induction p using OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    have hmon : (OreExtension.monomial m a : SkewPoly α hα) *
        (OreExtension.X : SkewPoly α hα) ^ d = OreExtension.monomial (m + d) a := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
        OreExtension.C_mul_X_pow_eq_monomial]
    rw [add_mul, OreExtension.coeff_add, ih, hmon, OreExtension.coeff_monomial,
      OreExtension.coeff_add, OreExtension.coeff_monomial]
    by_cases hdk : d ≤ k
    · simp only [hdk, ↓reduceIte]
      by_cases hm : m + d = k
      · rw [ite_eq_left hm, ite_eq_left (by omega)]
      · rw [ite_eq_right hm, ite_eq_right (by omega)]
    · simp only [hdk, ↓reduceIte]; rw [ite_eq_right (by omega), add_zero]

/-- Since $\mathfrak{d}(\omega) \in \mathbb{Z}_4 \subseteq \mathfrak{R}$, `C (skewDeriv α hα ω)`
commutes with every power of `X` in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
theorem X_pow_mul_C_skewDeriv_omega (n : ℕ) :
    (OreExtension.X : SkewPoly α hα) ^ n * OreExtension.C (skewDeriv α hα ω) =
      OreExtension.C (skewDeriv α hα ω) * (OreExtension.X : SkewPoly α hα) ^ n := by
  have heq : skewDeriv α hα ω = ofZ4 (skewDeriv α hα ω).a := by
    ext <;> [rfl; exact skewDeriv_omega_b α hα]
  rw [heq, X_pow_mul_C_ofZ4]

/-- The polynomial Gray-reverse operator
$\textfrak{c}^R(x) = \sum_{t=0}^{n-1} \text{\textbaro}(\textfrak{c}_t) x^{n-1-t}$ of length $n$ on
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ (Theorems 5 & 6, lines 348–359 & 385–397). -/
noncomputable def skewPolyGrayRev (n : ℕ) (p : SkewPoly α hα) : SkewPoly α hα :=
  ∑ t : Fin n, OreExtension.monomial (n - 1 - t.1) (thetaAlgHom (OreExtension.coeff p t.1))

/-- Coefficient formula for `skewPolyGrayRev n p`. -/
theorem coeff_skewPolyGrayRev (n : ℕ) (p : SkewPoly α hα) (k : ℕ) :
    OreExtension.coeff (skewPolyGrayRev n p) k =
      if k < n then thetaAlgHom (OreExtension.coeff p (n - 1 - k)) else 0 := by
  rw [skewPolyGrayRev, ore_coeff_sum]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨n - 1 - k, by omega⟩]
    · dsimp only; rw [OreExtension.coeff_monomial, ite_eq_left (by omega)]
    · intro j _ hne; rw [OreExtension.coeff_monomial, ite_eq_right]
      intro heq; apply hne; ext; dsimp; omega
    · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [OreExtension.coeff_monomial, ite_eq_right (by omega)]

/-- `skewPolyGrayRev n` is additive. -/
theorem skewPolyGrayRev_add (n : ℕ) (p q : SkewPoly α hα) :
    skewPolyGrayRev n (p + q) = skewPolyGrayRev n p + skewPolyGrayRev n q := by
  apply OreExtension.ext; intro k
  simp only [OreExtension.coeff_add, coeff_skewPolyGrayRev]; split_ifs <;> simp

/-- `skewPolyGrayRev n` is $\text{\textbaro}$-semilinear with respect to left multiplication by
constants `OreExtension.C r`. -/
theorem skewPolyGrayRev_C_mul (n : ℕ) (r : Z4Omega) (p : SkewPoly α hα) :
    skewPolyGrayRev n (OreExtension.C r * p) =
      OreExtension.C (thetaAlgHom r) * skewPolyGrayRev n p := by
  apply OreExtension.ext; intro k
  rw [OreExtension.coeff_C_mul, coeff_skewPolyGrayRev, coeff_skewPolyGrayRev]
  split_ifs with hk <;> [rw [OreExtension.coeff_C_mul, map_mul]; rw [mul_zero]]

/-- Core reversal lemma for $\mathbb{Z}_4$-polynomials shifted by $x^d$: if $f \in \mathbb{Z}_4[x]$
has $\deg f \le m$ and satisfies $f_{m - j} = f_j$ for all $j \le m$, then for any $d < n - m$,
$\text{skewPolyGrayRev } n (x^d f(x)) = x^{n - m - 1 - d} f(x)$. -/
theorem skewPolyGrayRev_X_pow_mul_ofZ4SkewPoly {n m d : ℕ} {f : Polynomial (ZMod 4)}
    (hdeg : f.natDegree ≤ m) (hsym : ∀ j ≤ m, f.coeff (m - j) = f.coeff j) (hd : d < n - m) :
    skewPolyGrayRev (α := α) (hα := hα) n
        ((OreExtension.X : SkewPoly α hα) ^ d * ofZ4SkewPoly f) =
      (OreExtension.X : SkewPoly α hα) ^ (n - m - 1 - d) * ofZ4SkewPoly f := by
  rw [X_pow_mul_ofZ4SkewPoly d f, X_pow_mul_ofZ4SkewPoly (n - m - 1 - d) f]
  apply OreExtension.ext; intro k
  rw [coeff_skewPolyGrayRev, coeff_mul_X_pow_skewPoly, coeff_mul_X_pow_skewPoly]
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    by_cases h1 : d ≤ n - 1 - k
    · rw [ite_eq_left h1, coeff_ofZ4SkewPoly, thetaAlgHom_ofZ4]
      by_cases h2 : n - m - 1 - d ≤ k
      · rw [ite_eq_left h2, coeff_ofZ4SkewPoly,
          show n - 1 - k - d = m - (k - (n - m - 1 - d)) by omega, hsym _ (by omega)]
      · rw [ite_eq_right h2, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · rw [ite_eq_right h1, map_zero, ite_eq_left (by omega), coeff_ofZ4SkewPoly,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · rw [ite_eq_right hk, ite_eq_left (by omega), coeff_ofZ4SkewPoly,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

private theorem skewPolyGrayRev_term_of_even {n m i : ℕ}
    {g₁ g₂ : Polynomial (ZMod 4)} (hg₁ : g₁.natDegree = m) (hg₂ : g₂.natDegree ≤ m)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂)
    (hi_lt : i < n - m) (hi : Even i) :
    skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i *
        (ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) =
      (OreExtension.X : SkewPoly α hα) ^ (n - m - 1 - i) * ofZ4SkewPoly g₁ +
        OreExtension.C (thetaAlgHom ω) *
          ((OreExtension.X : SkewPoly α hα) ^ (n - m - 1 - i) * ofZ4SkewPoly g₂) := by
  have hsym₁ : ∀ j ≤ m, g₁.coeff (m - j) = g₁.coeff j := by
    simpa [hg₁] using (isSelfReciprocalZ4_iff_coeff g₁).mp hrec₁
  have hsym₂ := (reciprocalPolyZ4_mul_X_pow_eq_iff g₂ hg₂).mp hrec₂
  rw [mul_add, ← mul_assoc, X_pow_mul_C_of_even hi ω, mul_assoc, skewPolyGrayRev_add,
    skewPolyGrayRev_C_mul, skewPolyGrayRev_X_pow_mul_ofZ4SkewPoly (le_of_eq hg₁) hsym₁ hi_lt,
    skewPolyGrayRev_X_pow_mul_ofZ4SkewPoly hg₂ hsym₂ hi_lt]

private theorem skewPolyGrayRev_term_of_odd {n m i : ℕ}
    {g₁ g₂ : Polynomial (ZMod 4)} (hg₁ : g₁.natDegree = m) (hg₂ : g₂.natDegree ≤ m)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂)
    (hi_lt : i < n - m) (hi : Odd i) :
    skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i *
        (ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂)) =
      (OreExtension.X : SkewPoly α hα) ^ (n - m - 1 - i) * ofZ4SkewPoly g₁ +
        (OreExtension.C ω *
            ((OreExtension.X : SkewPoly α hα) ^ (n - m - 1 - i) * ofZ4SkewPoly g₂) +
          OreExtension.C (skewDeriv α hα ω) *
            ((OreExtension.X : SkewPoly α hα) ^ (n - m - 1 - i + 1) * ofZ4SkewPoly g₂)) := by
  have hsym₁ : ∀ j ≤ m, g₁.coeff (m - j) = g₁.coeff j := by
    simpa [hg₁] using (isSelfReciprocalZ4_iff_coeff g₁).mp hrec₁
  have hsym₂ := (reciprocalPolyZ4_mul_X_pow_eq_iff g₂ hg₂).mp hrec₂
  obtain ⟨r, hr⟩ := hi
  have hi1 : i - 1 + 1 = i := by omega
  have hi1_lt : i - 1 < n - m := by omega
  have hp1 : n - m - 1 - (i - 1) = n - m - 1 - i + 1 := by omega
  rw [mul_add, ← mul_assoc, X_pow_mul_C_of_odd ⟨r, hr⟩ ω, add_mul, mul_assoc, ← pow_succ', hi1,
    add_mul, mul_assoc, mul_assoc, skewPolyGrayRev_add, skewPolyGrayRev_add,
    skewPolyGrayRev_C_mul, skewPolyGrayRev_C_mul, thetaAlgHom_apply_thetaAlgHom,
    thetaAlgHom_skewDeriv, skewPolyGrayRev_X_pow_mul_ofZ4SkewPoly (le_of_eq hg₁) hsym₁ hi_lt,
    skewPolyGrayRev_X_pow_mul_ofZ4SkewPoly hg₂ hsym₂ hi_lt,
    skewPolyGrayRev_X_pow_mul_ofZ4SkewPoly hg₂ hsym₂ hi1_lt, hp1]

/-- **Theorems 5 & 6 termwise Gray-reverse identity, Case A.1 (`Even (n - m)` and `Even i`)**
(lines 350–374 & 424–437):
let $g(x) = g_1(x) + \omega g_2(x)$ with $\deg g_1 = m$, $\deg g_2 \le m$, $g_1^* = g_1$, and
$g_2^*(x) x^{m - \deg g_2} = g_2(x)$. When $n - m$ is even and $i < n - m$ is even, with
$p = n - m - 1 - i$, $(x^i g(x))^R = x^p g(x) - x^{p - 1} (\mathfrak{d}(\omega) g_2(x))$. -/
theorem skewPolyGrayRev_term_of_even_sub_of_even {n m i : ℕ}
    {g₁ g₂ : Polynomial (ZMod 4)} (hg₁ : g₁.natDegree = m) (hg₂ : g₂.natDegree ≤ m)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂)
    (hi_lt : i < n - m) (hnm : Even (n - m)) (hi : Even i) :
    let p := n - m - 1 - i
    let g : SkewPoly α hα := ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂
    skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i * g) =
      (OreExtension.X : SkewPoly α hα) ^ p * g -
        (OreExtension.X : SkewPoly α hα) ^ (p - 1) *
          (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly g₂) := by
  intro p g
  have hp_odd : Odd p := by
    rcases hnm with ⟨k₁, hk₁⟩; rcases hi with ⟨k₂, rfl⟩; exact ⟨k₁ - k₂ - 1, by omega⟩
  dsimp only [g]
  rw [skewPolyGrayRev_term_of_even hg₁ hg₂ hrec₁ hrec₂ hi_lt hi]
  change (OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₁ +
      OreExtension.C (thetaAlgHom ω) * ((OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₂) = _
  obtain ⟨r, hr⟩ := hp_odd
  have hp1 : p - 1 + 1 = p := by omega
  rw [mul_add, ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ p),
    X_pow_mul_C_of_odd ⟨r, hr⟩ ω, add_mul, mul_assoc, ← pow_succ', hp1, add_mul,
    mul_assoc (OreExtension.C (thetaAlgHom ω)),
    ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ (p - 1)), X_pow_mul_C_skewDeriv_omega,
    ← add_assoc, add_sub_cancel_right]

/-- **Theorems 5 & 6 termwise Gray-reverse identity, Case A.2 (`Even (n - m)` and `Odd i`)**
(lines 351–374 & 424–437):
when $n - m$ is even and $i < n - m$ is odd, with $p = n - m - 1 - i$,
$(x^i g(x))^R = x^p g(x) + x^{p + 1} (\mathfrak{d}(\omega) g_2(x))$. -/
theorem skewPolyGrayRev_term_of_even_sub_of_odd {n m i : ℕ}
    {g₁ g₂ : Polynomial (ZMod 4)} (hg₁ : g₁.natDegree = m) (hg₂ : g₂.natDegree ≤ m)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂)
    (hi_lt : i < n - m) (hnm : Even (n - m)) (hi : Odd i) :
    let p := n - m - 1 - i
    let g : SkewPoly α hα := ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂
    skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i * g) =
      (OreExtension.X : SkewPoly α hα) ^ p * g +
        (OreExtension.X : SkewPoly α hα) ^ (p + 1) *
          (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly g₂) := by
  intro p g
  have hp_even : Even p := by
    rcases hnm with ⟨k₁, hk₁⟩; rcases hi with ⟨k₂, rfl⟩; exact ⟨k₁ - k₂ - 1, by omega⟩
  dsimp only [g]
  rw [skewPolyGrayRev_term_of_odd hg₁ hg₂ hrec₁ hrec₂ hi_lt hi]
  change (OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₁ +
      (OreExtension.C ω * ((OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₂) +
        OreExtension.C (skewDeriv α hα ω) *
          ((OreExtension.X : SkewPoly α hα) ^ (p + 1) * ofZ4SkewPoly g₂)) = _
  rw [mul_add, ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ p), X_pow_mul_C_of_even hp_even ω,
    mul_assoc, ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ (p + 1)),
    X_pow_mul_C_skewDeriv_omega, mul_assoc, add_assoc]

/-- **Theorems 5 & 6 termwise Gray-reverse identity, Case B.1 (`Odd (n - m)` and `Even i`)**
(lines 387–418 & 424–437):
when $n - m$ is odd and $i < n - m$ is even, with $p = n - m - 1 - i$,
$(x^i g(x))^R = x^p g(x) + x^p ((1 + 2\omega) g_2(x))$. -/
theorem skewPolyGrayRev_term_of_odd_sub_of_even {n m i : ℕ}
    {g₁ g₂ : Polynomial (ZMod 4)} (hg₁ : g₁.natDegree = m) (hg₂ : g₂.natDegree ≤ m)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂)
    (hi_lt : i < n - m) (hnm : Odd (n - m)) (hi : Even i) :
    let p := n - m - 1 - i
    let g : SkewPoly α hα := ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂
    skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i * g) =
      (OreExtension.X : SkewPoly α hα) ^ p * g +
        (OreExtension.X : SkewPoly α hα) ^ p *
          (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly g₂) := by
  intro p g
  have hp_even : Even p := by
    rcases hnm with ⟨k₁, hk₁⟩; rcases hi with ⟨k₂, rfl⟩; exact ⟨k₁ - k₂, by omega⟩
  have htheta_omega : thetaAlgHom ω = ω + (1 + 2 * ω) := by decide
  dsimp only [g]
  rw [skewPolyGrayRev_term_of_even hg₁ hg₂ hrec₁ hrec₂ hi_lt hi]
  change (OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₁ +
      OreExtension.C (thetaAlgHom ω) * ((OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₂) = _
  rw [htheta_omega, map_add OreExtension.C, add_mul, ← add_assoc, mul_add,
    ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ p), X_pow_mul_C_of_even hp_even ω, mul_assoc,
    ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ p), X_pow_mul_C_of_even hp_even (1 + 2 * ω),
    mul_assoc]

/-- **Theorems 5 & 6 termwise Gray-reverse identity, Case B.2 (`Odd (n - m)` and `Odd i`)**
(lines 388–419 & 424–437):
when $n - m$ is odd and $i < n - m$ is odd, with $p = n - m - 1 - i$,
$(x^i g(x))^R = x^p g(x) + x^p ((1 + 2\omega) g_2(x)) +
x^{p - 1} (\mathfrak{d}(\omega) g_2(x)) + x^{p + 1} (\mathfrak{d}(\omega) g_2(x))$. -/
theorem skewPolyGrayRev_term_of_odd_sub_of_odd {n m i : ℕ}
    {g₁ g₂ : Polynomial (ZMod 4)} (hg₁ : g₁.natDegree = m) (hg₂ : g₂.natDegree ≤ m)
    (hrec₁ : IsSelfReciprocalZ4 g₁)
    (hrec₂ : reciprocalPolyZ4 g₂ * Polynomial.X ^ (m - g₂.natDegree) = g₂)
    (hi_lt : i < n - m) (hnm : Odd (n - m)) (hi : Odd i) :
    let p := n - m - 1 - i
    let g : SkewPoly α hα := ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂
    skewPolyGrayRev n ((OreExtension.X : SkewPoly α hα) ^ i * g) =
      (OreExtension.X : SkewPoly α hα) ^ p * g +
        (OreExtension.X : SkewPoly α hα) ^ p *
          (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly g₂) +
        (OreExtension.X : SkewPoly α hα) ^ (p - 1) *
          (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly g₂) +
        (OreExtension.X : SkewPoly α hα) ^ (p + 1) *
          (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly g₂) := by
  intro p g
  have hp_odd : Odd p := by
    rcases hnm with ⟨k₁, hk₁⟩; rcases hi with ⟨k₂, rfl⟩; exact ⟨k₁ - k₂ - 1, by omega⟩
  obtain ⟨s, hs⟩ := hp_odd
  have hp1_sub : p - 1 + 1 = p := by omega
  have hsum_omega : ω + (1 + 2 * ω) = thetaAlgHom ω := by decide
  dsimp only [g]
  rw [skewPolyGrayRev_term_of_odd hg₁ hg₂ hrec₁ hrec₂ hi_lt hi]
  change (OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₁ +
      (OreExtension.C ω * ((OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₂) +
        OreExtension.C (skewDeriv α hα ω) *
          ((OreExtension.X : SkewPoly α hα) ^ (p + 1) * ofZ4SkewPoly g₂)) = _
  have hmid :
      (OreExtension.X : SkewPoly α hα) ^ p *
          (ofZ4SkewPoly g₁ + OreExtension.C ω * ofZ4SkewPoly g₂) +
        (OreExtension.X : SkewPoly α hα) ^ p *
          (OreExtension.C (1 + 2 * ω) * ofZ4SkewPoly g₂) +
        (OreExtension.X : SkewPoly α hα) ^ (p - 1) *
          (OreExtension.C (skewDeriv α hα ω) * ofZ4SkewPoly g₂) =
      (OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₁ +
        OreExtension.C ω * ((OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₂) := by
    rw [mul_add, add_assoc ((OreExtension.X : SkewPoly α hα) ^ p * ofZ4SkewPoly g₁),
      ← mul_add ((OreExtension.X : SkewPoly α hα) ^ p), ← add_mul, ← map_add OreExtension.C,
      hsum_omega, ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ p),
      X_pow_mul_C_of_odd ⟨s, hs⟩ (thetaAlgHom ω), thetaAlgHom_apply_thetaAlgHom,
      skewDeriv_thetaAlgHom, map_neg, add_mul, mul_assoc, ← pow_succ', hp1_sub, add_mul,
      mul_assoc, ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ (p - 1)),
      X_pow_mul_C_skewDeriv_omega, mul_assoc, add_assoc, neg_mul,
      mul_assoc (OreExtension.C (skewDeriv α hα ω)), neg_add_cancel_right]
  rw [hmid, ← mul_assoc ((OreExtension.X : SkewPoly α hα) ^ (p + 1)),
    X_pow_mul_C_skewDeriv_omega, mul_assoc, add_assoc]

end SkewPolyIdentities

end Z4Omega

end Papers.arxiv_2412_10212
