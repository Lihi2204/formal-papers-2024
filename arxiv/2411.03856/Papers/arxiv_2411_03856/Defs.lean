module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut, Andreea Baias, "Remarks
   regarding some special matrices", arXiv:2411.03856, https://arxiv.org/abs/2411.03856v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Octonion.CayleyDickson.Ladder
public import PaperLib.Algebra.Quaternion.SplitQuaternion

/-!
# Generalized Quaternion and Octonion Algebras, Matrix Representations, and $k$-Potent Elements

This module formalizes the foundational definitions, canonical algebraic carriers, multiplication
tables, quadratic algebra identities, left and right matrix representations (Equations (1)–(4)),
and nilpotent / $k$-potent definitions (Definition 4) of Cristina Flaut and Andreea Baias,
*Remarks regarding some special matrices*, `arXiv:2411.03856v1`, Section 2 (`main.tex:79-330`,
`main.tex:403-412`).

## Main definitions and results

* Generalized quaternion algebra $\mathbb{H}(a,b) = (\frac{a,b}{K})$ on Mathlib's canonical
  carrier `ℍ[K,a,0,b]` (`QuaternionAlgebra K a 0 b`):
  - Basis elements `quatF1`, `quatF2`, `quatF3` and multiplication table (`main.tex:87-99`).
  - Trace `quatTrace` (`QuaternionAlgebra.reducedTrace a 0 b`), norm `quatNorm`
    (`QuaternionAlgebra.normForm a 0 b`), and quadratic identity
    `quat_sq_sub_trace_smul_add_norm` (`main.tex:101-129`).
  - Anisotropic division vs. split predicates `IsQuatDivisionAlgebra` and `IsQuatSplitAlgebra`,
    with proof `isQuatDivisionAlgebra_real_neg_one` that $\mathbb{H}(-1,-1)$ over $\mathbb{R}$ is a
    division algebra (`main.tex:131-137`) and `isQuatSplitAlgebra_real_neg_one_one` that
    $\mathbb{H}(-1,1)$ over $\mathbb{R}$ is a split algebra (`main.tex:212-213`).
* Generalized octonion algebra $\mathbb{O}(a,b,c)$ on the canonical parameterized Cayley–Dickson
  carrier `GenOctonion K a b c` (`TauCeti.CayleyDickson.Double K ℍ[K,a,0,b] c`), canonically
  isomorphic to `TauCeti.CayleyDickson.Tower K 3 ![a, b, c]` via `genOctonionEquivTower`:
  - Basis elements `octBasisVec` and multiplication table (`main.tex:139-169`).
  - Alternativity, flexibility, power-associativity, non-commutativity, and non-associativity
    (`main.tex:171-173`).
  - Trace `octTrace`, norm `octNorm`, explicit 8-coordinate norm formula `octNorm_eq_coords`, and
    quadratic identity `oct_sq_sub_trace_smul_add_norm` (`main.tex:175-203`).
  - Division criterion and real division octonion witness
    `isOctDivisionAlgebra_real_neg_one` (`main.tex:205-215`).
* Left and right matrix representations (`main.tex:222-329`):
  - `quatLeftRepr` ($\varphi : \mathbb{H}(a,b) \to \mathcal{M}_4(K)$, Equation (1)) and
    `quatRightRepr` ($\rho : \mathbb{H}(a,b) \to \mathcal{M}_4(K)$, Equation (2)).
  - `diagE4` ($E_4 = \mathrm{diag}(1, -1, -1, -1)$), `octLeftRepr`
    ($\Phi : \mathbb{O}(a,b,c) \to \mathcal{M}_8(K)$, Equation (3)), and `octRightRepr`
    ($\Psi : \mathbb{O}(a,b,c) \to \mathcal{M}_8(K)$, Equation (4)), together with their
    coordinate regular-representation bridges (`octCoordEquiv_mul_eq_octLeftRepr_mulVec`,
    `octCoordEquiv_mul_eq_octRightRepr_mulVec`).
* Nilpotent and $k$-potent elements (`main.tex:403-412`, Definition 4):
  - `IsNilpotentWithIndex`, `IsWeakKPotent`, and `IsKPotent` (smallest $k > 1$ with $x^k = x$).
-/

public section

namespace Papers.arxiv_2411_03856

open Matrix PaperLib.CayleyDickson
open scoped Quaternion

/-! ### 1. Generalized quaternion algebra $\mathbb{H}(a,b)$ (`main.tex:83-138`) -/

section GeneralizedQuaternion

variable {K : Type*} [CommRing K] (a b : K)

/-- Basis element $f_1 = \langle 0, 1, 0, 0 \rangle$ in $\mathbb{H}(a,b) = \mathbb{H}[K,a,0,b]$
(`main.tex:89`). -/
def quatF1 : ℍ[K,a,0,b] := ⟨0, 1, 0, 0⟩

/-- Basis element $f_2 = \langle 0, 0, 1, 0 \rangle$ in $\mathbb{H}(a,b) = \mathbb{H}[K,a,0,b]$
(`main.tex:89`). -/
def quatF2 : ℍ[K,a,0,b] := ⟨0, 0, 1, 0⟩

/-- Basis element $f_3 = \langle 0, 0, 0, 1 \rangle$ in $\mathbb{H}(a,b) = \mathbb{H}[K,a,0,b]$
(`main.tex:89`). -/
def quatF3 : ℍ[K,a,0,b] := ⟨0, 0, 0, 1⟩

theorem quatF1_def : quatF1 a b = (⟨0, 1, 0, 0⟩ : ℍ[K,a,0,b]) := by rfl
theorem quatF2_def : quatF2 a b = (⟨0, 0, 1, 0⟩ : ℍ[K,a,0,b]) := by rfl
theorem quatF3_def : quatF3 a b = (⟨0, 0, 0, 1⟩ : ℍ[K,a,0,b]) := by rfl

@[simp] theorem re_quatF1 : (quatF1 a b).re = 0 := by rfl
@[simp] theorem imI_quatF1 : (quatF1 a b).imI = 1 := by rfl
@[simp] theorem imJ_quatF1 : (quatF1 a b).imJ = 0 := by rfl
@[simp] theorem imK_quatF1 : (quatF1 a b).imK = 0 := by rfl

@[simp] theorem re_quatF2 : (quatF2 a b).re = 0 := by rfl
@[simp] theorem imI_quatF2 : (quatF2 a b).imI = 0 := by rfl
@[simp] theorem imJ_quatF2 : (quatF2 a b).imJ = 1 := by rfl
@[simp] theorem imK_quatF2 : (quatF2 a b).imK = 0 := by rfl

@[simp] theorem re_quatF3 : (quatF3 a b).re = 0 := by rfl
@[simp] theorem imI_quatF3 : (quatF3 a b).imI = 0 := by rfl
@[simp] theorem imJ_quatF3 : (quatF3 a b).imJ = 0 := by rfl
@[simp] theorem imK_quatF3 : (quatF3 a b).imK = 1 := by rfl

/-- Coordinate decomposition $q = q_0 + q_1 f_1 + q_2 f_2 + q_3 f_3$ in $\mathbb{H}(a,b)$
(`main.tex:101`). -/
theorem quat_eq_coords (q : ℍ[K,a,0,b]) :
    q = q.re • (1 : ℍ[K,a,0,b]) + q.imI • quatF1 a b + q.imJ • quatF2 a b +
      q.imK • quatF3 a b := by
  ext <;> simp [quatF1, quatF2, quatF3]

/-- Multiplication table of $\mathbb{H}(a,b)$ (`main.tex:91-99`):
$f_1^2 = a$, $f_2^2 = b$, $f_3^2 = -a b$, $f_1 f_2 = f_3 = -f_2 f_1$,
$f_1 f_3 = a f_2 = -f_3 f_1$, and $f_2 f_3 = -b f_1 = -f_3 f_2$. -/
theorem quat_basis_mul_table :
    quatF1 a b * quatF1 a b = a • (1 : ℍ[K,a,0,b]) ∧
    quatF2 a b * quatF2 a b = b • (1 : ℍ[K,a,0,b]) ∧
    quatF3 a b * quatF3 a b = (-(a * b)) • (1 : ℍ[K,a,0,b]) ∧
    quatF1 a b * quatF2 a b = quatF3 a b ∧
    quatF2 a b * quatF1 a b = -quatF3 a b ∧
    quatF1 a b * quatF3 a b = a • quatF2 a b ∧
    quatF3 a b * quatF1 a b = -(a • quatF2 a b) ∧
    quatF2 a b * quatF3 a b = -(b • quatF1 a b) ∧
    quatF3 a b * quatF2 a b = b • quatF1 a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [quatF1, quatF2, quatF3])

/-- Trace $\mathbf{t}(q) = 2 q_0 \in K$ of $q \in \mathbb{H}(a,b)$ (`main.tex:109`). -/
def quatTrace (q : ℍ[K,a,0,b]) : K :=
  QuaternionAlgebra.reducedTrace a 0 b q

theorem quatTrace_def (q : ℍ[K,a,0,b]) :
    quatTrace a b q = QuaternionAlgebra.reducedTrace a 0 b q := by rfl

@[simp] theorem quatTrace_apply (q : ℍ[K,a,0,b]) :
    quatTrace a b q = 2 * q.re := by
  simp [quatTrace]

/-- Norm $\mathbf{n}(q) = q_0^2 - a q_1^2 - b q_2^2 + a b q_3^2 \in K$ of $q \in \mathbb{H}(a,b)$
(`main.tex:114-115`). -/
def quatNorm (q : ℍ[K,a,0,b]) : K :=
  QuaternionAlgebra.normForm a 0 b q

theorem quatNorm_def (q : ℍ[K,a,0,b]) :
    quatNorm a b q = QuaternionAlgebra.normForm a 0 b q := by rfl

@[simp] theorem quatNorm_apply (q : ℍ[K,a,0,b]) :
    quatNorm a b q = q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2 := by
  simp [quatNorm, QuaternionAlgebra.normForm_apply_coordinates]

/-- In $\mathbb{H}(a,b)$, $q + \overline{q} = \mathbf{t}(q) \cdot 1$ and
$q \overline{q} = \overline{q} q = \mathbf{n}(q) \cdot 1$ (`main.tex:109-123`). -/
theorem quat_add_and_mul_star (q : ℍ[K,a,0,b]) :
    q + star q = quatTrace a b q • (1 : ℍ[K,a,0,b]) ∧
    q * star q = quatNorm a b q • (1 : ℍ[K,a,0,b]) ∧
    star q * q = quatNorm a b q • (1 : ℍ[K,a,0,b]) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [quatTrace_apply, two_mul]
  · ext <;> simp [quatNorm_apply] <;> ring
  · ext <;> simp [quatNorm_apply] <;> ring

/-- Quadratic algebra identity $(q + \overline{q}) q = q^2 + \mathbf{n}(q) \cdot 1$ and
$q^2 - \mathbf{t}(q) q + \mathbf{n}(q) \cdot 1 = 0$ on $\mathbb{H}(a,b)$ (`main.tex:120-129`). -/
theorem quat_sq_sub_trace_smul_add_norm (q : ℍ[K,a,0,b]) :
    (q + star q) * q = q ^ 2 + quatNorm a b q • (1 : ℍ[K,a,0,b]) ∧
    q ^ 2 - quatTrace a b q • q + quatNorm a b q • (1 : ℍ[K,a,0,b]) = 0 := by
  obtain ⟨ht, _, hsq⟩ := quat_add_and_mul_star a b q
  refine ⟨?_, ?_⟩
  · rw [add_mul, sq, hsq]
  · have h1 : (q + star q) * q = quatTrace a b q • q := by
      rw [ht, smul_mul_assoc, one_mul]
    rw [add_mul, ← sq, hsq] at h1
    rw [← h1]
    abel

/-- Following `main.tex:131-134`, $\mathbb{H}(a,b)$ is a division algebra in the norm-anisotropic
sense if $\mathbf{n}(x) = 0 \implies x = 0$. -/
def IsQuatDivisionAlgebra : Prop :=
  ∀ x : ℍ[K,a,0,b], quatNorm a b x = 0 → x = 0

/-- Following `main.tex:133-134`, a quaternion non-division algebra is called a split algebra. -/
def IsQuatSplitAlgebra : Prop :=
  ¬ IsQuatDivisionAlgebra a b

@[simp] theorem isQuatDivisionAlgebra_iff :
    IsQuatDivisionAlgebra a b ↔ ∀ x : ℍ[K,a,0,b], quatNorm a b x = 0 → x = 0 := by rfl

@[simp] theorem isQuatSplitAlgebra_iff :
    IsQuatSplitAlgebra a b ↔ ∃ x : ℍ[K,a,0,b], quatNorm a b x = 0 ∧ x ≠ 0 := by
  simp [IsQuatSplitAlgebra, IsQuatDivisionAlgebra]

/-- Over $\mathbb{R}$, $\mathbb{H}(-1,-1)$ has positive-definite norm
$q_0^2 + q_1^2 + q_2^2 + q_3^2$ and is a division algebra (`main.tex:136-137`). -/
theorem isQuatDivisionAlgebra_real_neg_one :
    IsQuatDivisionAlgebra (-1 : ℝ) (-1 : ℝ) := by
  intro x hx
  have hsum : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 = 0 := by
    have h := quatNorm_apply (-1 : ℝ) (-1 : ℝ) x
    linarith
  have h0 : x.re = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK = 0 := by
    nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> simp [h0, h1, h2, h3]

/-- Over $\mathbb{R}$, $\mathbb{H}(-1,1)$ is a split quaternion algebra (`main.tex:212-213`). -/
theorem isQuatSplitAlgebra_real_neg_one_one :
    IsQuatSplitAlgebra (-1 : ℝ) (1 : ℝ) := by
  rw [isQuatSplitAlgebra_iff]
  refine ⟨⟨1, 0, 1, 0⟩, ?_, ?_⟩
  · simp [quatNorm_apply]
  · intro h
    have hre : (1 : ℝ) = 0 := congrArg QuaternionAlgebra.re h
    norm_num at hre

end GeneralizedQuaternion

/-! ### 2. Generalized octonion algebra $\mathbb{O}(a,b,c)$ (`main.tex:139-215`) -/

section GeneralizedOctonion

/-- The generalized octonion algebra $\mathbb{O}(a,b,c)$ over $K$, constructed by the
Cayley–Dickson doubling process $x = x' + x'' f$ with $x', x'' \in \mathbb{H}(a,b)$ and $f^2 = c$
(`main.tex:139-142`, `main.tex:274-277`), on the canonical parameterized Cayley–Dickson carrier
`TauCeti.CayleyDickson.Double K ℍ[K,a,0,b] c`. -/
abbrev GenOctonion (K : Type*) [CommRing K] (a b c : K) : Type _ :=
  PaperLib.CayleyDickson.Double K ℍ[K,a,0,b] c

variable {K : Type*} [CommRing K] (a b c : K)

/-- Canonical star-preserving ring equivalence between the 3-step Cayley–Dickson tower
`PaperLib.CayleyDickson.Tower K 3 ![a, b, c]` and `GenOctonion K a b c`. -/
def genOctonionEquivTower :
    GenOctonion K a b c ≃+* PaperLib.CayleyDickson.Tower K 3 ![a, b, c] :=
  (PaperLib.CayleyDickson.Tower.threeEquivDoubleQuat K ![a, b, c]).symm

/-- Canonical `K`-linear coordinate equivalence `GenOctonion K a b c ≃ₗ[K] (Fin 8 → K)`
extracting $(x_0, x_1, x_2, x_3, x_4, x_5, x_6, x_7)$ (`main.tex:175-177`). -/
def octCoordEquiv : GenOctonion K a b c ≃ₗ[K] (Fin 8 → K) where
  toFun x := ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK,
    x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK]
  invFun v := ⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩⟩
  left_inv x := by rcases x with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

@[simp] theorem octCoordEquiv_apply (x : GenOctonion K a b c) :
    octCoordEquiv a b c x =
      ![x.fst.re, x.fst.imI, x.fst.imJ, x.fst.imK,
        x.snd.re, x.snd.imI, x.snd.imJ, x.snd.imK] := by rfl

@[simp] theorem octCoordEquiv_symm_apply (v : Fin 8 → K) :
    (octCoordEquiv a b c).symm v =
      (⟨⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩⟩ : GenOctonion K a b c) := by rfl

/-- The 8 canonical basis elements $\{1, f_1, \dots, f_7\}$ of $\mathbb{O}(a,b,c)$ indexed by
`Fin 8` (`main.tex:141`). -/
def octBasisVec (i : Fin 8) : GenOctonion K a b c :=
  (octCoordEquiv a b c).symm (Pi.single i 1)

theorem octBasisVec_def (i : Fin 8) :
    octBasisVec a b c i = (octCoordEquiv a b c).symm (Pi.single i 1) := by rfl

@[simp] theorem octBasisVec_zero :
    octBasisVec a b c 0 = (1 : GenOctonion K a b c) := by
  ext <;> simp [octBasisVec]

/-- Trace $\mathbf{t}(x) = 2 x_0 \in K$ of $x \in \mathbb{O}(a,b,c)$ (`main.tex:183`). -/
def octTrace (x : GenOctonion K a b c) : K :=
  quatTrace a b x.fst

theorem octTrace_def (x : GenOctonion K a b c) :
    octTrace a b c x = quatTrace a b x.fst := by rfl

@[simp] theorem octTrace_apply (x : GenOctonion K a b c) :
    octTrace a b c x = 2 * x.fst.re := by
  simp [octTrace]

/-- Norm $\mathbf{n}(x) = x_0^2 - a x_1^2 - b x_2^2 + a b x_3^2 - c x_4^2 + a c x_5^2 +
b c x_6^2 - a b c x_7^2 \in K$ of $x \in \mathbb{O}(a,b,c)$ (`main.tex:187-189`). -/
def octNorm (x : GenOctonion K a b c) : K :=
  quatNorm a b x.fst - c * quatNorm a b x.snd

theorem octNorm_def (x : GenOctonion K a b c) :
    octNorm a b c x = quatNorm a b x.fst - c * quatNorm a b x.snd := by rfl

/-- Coordinate expansion of the octonion norm $\mathbf{n}(x)$ (`main.tex:187-188`). -/
@[simp] theorem octNorm_eq_coords (x : GenOctonion K a b c) :
    octNorm a b c x =
      x.fst.re ^ 2 - a * x.fst.imI ^ 2 - b * x.fst.imJ ^ 2 + a * b * x.fst.imK ^ 2 -
        c * x.snd.re ^ 2 + a * c * x.snd.imI ^ 2 + b * c * x.snd.imJ ^ 2 -
        a * b * c * x.snd.imK ^ 2 := by
  simp only [octNorm, quatNorm_apply]
  ring

/-- In $\mathbb{O}(a,b,c)$, $x + \overline{x} = \mathbf{t}(x) \cdot 1$ and
$x \overline{x} = \overline{x} x = \mathbf{n}(x) \cdot 1$ (`main.tex:183-196`). -/
theorem oct_add_and_mul_star (x : GenOctonion K a b c) :
    x + star x = octTrace a b c x • (1 : GenOctonion K a b c) ∧
    x * star x = octNorm a b c x • (1 : GenOctonion K a b c) ∧
    star x * x = octNorm a b c x • (1 : GenOctonion K a b c) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [octTrace_apply, two_mul]
  · ext <;> simp [octNorm_eq_coords] <;> ring
  · ext <;> simp [octNorm_eq_coords] <;> ring

/-- Quadratic algebra identity $(x + \overline{x}) x = x^2 + \mathbf{n}(x) \cdot 1$ and
$x^2 - \mathbf{t}(x) x + \mathbf{n}(x) \cdot 1 = 0$ in $\mathbb{O}(a,b,c)$ (`main.tex:193-203`). -/
theorem oct_sq_sub_trace_smul_add_norm (x : GenOctonion K a b c) :
    (x + star x) * x = x * x + octNorm a b c x • (1 : GenOctonion K a b c) ∧
    x * x - octTrace a b c x • x + octNorm a b c x • (1 : GenOctonion K a b c) = 0 := by
  obtain ⟨ht, _, hxn⟩ := oct_add_and_mul_star a b c x
  refine ⟨?_, ?_⟩
  · rw [add_mul, hxn]
  · have h1 : (x + star x) * x = octTrace a b c x • x := by
      rw [ht, smul_mul_assoc, one_mul]
    rw [add_mul, hxn] at h1
    rw [← h1]
    abel

/-- Every generalized octonion algebra $\mathbb{O}(a,b,c)$ is alternative, flexible, and
power-associative (`main.tex:171-173`). -/
theorem oct_isAlternative_flexible_powerAssociative :
    IsAlternative (GenOctonion K a b c) ∧
    IsFlexible (GenOctonion K a b c) ∧
    IsPowerAssociative (GenOctonion K a b c) :=
  ⟨PaperLib.CayleyDickson.double_isAlternative_of_ring c, inferInstance, inferInstance⟩

/-- Norm multiplicativity $\mathbf{n}(x y) = \mathbf{n}(x) \mathbf{n}(y)$ on $\mathbb{O}(a,b,c)$. -/
theorem octNorm_mul (x y : GenOctonion K a b c) :
    octNorm a b c (x * y) = octNorm a b c x * octNorm a b c y := by
  simp only [octNorm_eq_coords, Double.mul_fst, Double.mul_snd,
    QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
    QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, smul_eq_mul]
  ring

/-- Norm of powers: $\mathbf{n}(x^m) = \mathbf{n}(x)^m$ for all $m \in \mathbb{N}$ in
$\mathbb{O}(a,b,c)$. -/
theorem octNorm_unitalMulPow (x : GenOctonion K a b c) (m : ℕ) :
    octNorm a b c (unitalMulPow x m) = octNorm a b c x ^ m := by
  cases m with
  | zero =>
    rw [unitalMulPow_zero, octNorm_eq_coords]
    simp
  | succ n =>
    rw [unitalMulPow_succ]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [rightMulPow_succ, octNorm_mul, ih, pow_succ' (octNorm a b c x) (k + 1)]

/-- Following `main.tex:205-207`, $\mathbb{O}(a,b,c)$ is a division algebra in the
norm-anisotropic sense if $\mathbf{n}(x) = 0 \implies x = 0$. -/
def IsOctDivisionAlgebra : Prop :=
  ∀ x : GenOctonion K a b c, octNorm a b c x = 0 → x = 0

/-- Following `main.tex:597`, a non-division generalized octonion algebra is called a split
octonion algebra. -/
def IsOctSplitAlgebra : Prop :=
  ¬ IsOctDivisionAlgebra a b c

@[simp] theorem isOctDivisionAlgebra_iff :
    IsOctDivisionAlgebra a b c ↔ ∀ x : GenOctonion K a b c, octNorm a b c x = 0 → x = 0 := by rfl

@[simp] theorem isOctSplitAlgebra_iff :
    IsOctSplitAlgebra a b c ↔ ∃ x : GenOctonion K a b c, octNorm a b c x = 0 ∧ x ≠ 0 := by
  simp [IsOctSplitAlgebra, IsOctDivisionAlgebra]

/-- Over $\mathbb{R}$, $\mathbb{O}(-1,-1,-1)$ has positive-definite norm $\sum_{i=0}^7 x_i^2$ and
is a division algebra (`main.tex:209-212`). -/
theorem isOctDivisionAlgebra_real_neg_one :
    IsOctDivisionAlgebra (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) := by
  intro x hx
  have hsum :
      x.fst.re ^ 2 + x.fst.imI ^ 2 + x.fst.imJ ^ 2 + x.fst.imK ^ 2 +
        x.snd.re ^ 2 + x.snd.imI ^ 2 + x.snd.imJ ^ 2 + x.snd.imK ^ 2 = 0 := by
    have h := octNorm_eq_coords (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) x
    linarith
  have hfst : x.fst = 0 := by
    apply isQuatDivisionAlgebra_real_neg_one
    rw [quatNorm_apply]
    nlinarith [sq_nonneg x.fst.re, sq_nonneg x.fst.imI, sq_nonneg x.fst.imJ, sq_nonneg x.fst.imK,
      sq_nonneg x.snd.re, sq_nonneg x.snd.imI, sq_nonneg x.snd.imJ, sq_nonneg x.snd.imK]
  have hsnd : x.snd = 0 := by
    apply isQuatDivisionAlgebra_real_neg_one
    rw [quatNorm_apply]
    nlinarith [sq_nonneg x.fst.re, sq_nonneg x.fst.imI, sq_nonneg x.fst.imJ, sq_nonneg x.fst.imK,
      sq_nonneg x.snd.re, sq_nonneg x.snd.imI, sq_nonneg x.snd.imJ, sq_nonneg x.snd.imK]
  exact Double.ext hfst hsnd

/-- Over $\mathbb{R}$, $\mathbb{O}(-1,-1,1)$ is a split octonion algebra (`main.tex:597`),
witnessed by $x = 1 + f_4$ which has $\mathbf{n}(x) = 1 - 1 = 0$. -/
theorem isOctSplitAlgebra_real_neg_one_neg_one_one :
    IsOctSplitAlgebra (-1 : ℝ) (-1 : ℝ) (1 : ℝ) := by
  rw [isOctSplitAlgebra_iff]
  refine ⟨⟨1, 1⟩, ?_, ?_⟩
  · simp [octNorm_eq_coords]
  · intro h
    have hre : (1 : ℝ) = 0 := congrArg (fun y : GenOctonion ℝ (-1) (-1) 1 ↦ y.fst.re) h
    norm_num at hre

private theorem octBasisVec_1 : octBasisVec a b c 1 = ⟨⟨0, 1, 0, 0⟩, 0⟩ := by
  ext <;> simp [octBasisVec]
private theorem octBasisVec_2 : octBasisVec a b c 2 = ⟨⟨0, 0, 1, 0⟩, 0⟩ := by
  ext <;> simp [octBasisVec]
private theorem octBasisVec_3 : octBasisVec a b c 3 = ⟨⟨0, 0, 0, 1⟩, 0⟩ := by
  ext <;> simp [octBasisVec]
private theorem octBasisVec_4 : octBasisVec a b c 4 = ⟨0, ⟨1, 0, 0, 0⟩⟩ := by
  ext <;> simp [octBasisVec]
private theorem octBasisVec_5 : octBasisVec a b c 5 = ⟨0, ⟨0, 1, 0, 0⟩⟩ := by
  ext <;> simp [octBasisVec]
private theorem octBasisVec_6 : octBasisVec a b c 6 = ⟨0, ⟨0, 0, 1, 0⟩⟩ := by
  ext <;> simp [octBasisVec]
private theorem octBasisVec_7 : octBasisVec a b c 7 = ⟨0, ⟨0, 0, 0, 1⟩⟩ := by
  ext <;> simp [octBasisVec]

/-- Full multiplication table of the basis $\{1, f_1, \dots, f_7\}$ of $\mathbb{O}(a,b,c)$
(`main.tex:144-169`). -/
theorem oct_basis_mul_table :
    let e := octBasisVec a b c
    (e 1 * e 1 = a • e 0 ∧ e 1 * e 2 = e 3 ∧ e 1 * e 3 = a • e 2 ∧ e 1 * e 4 = e 5 ∧
      e 1 * e 5 = a • e 4 ∧ e 1 * e 6 = -e 7 ∧ e 1 * e 7 = -(a • e 6)) ∧
    (e 2 * e 1 = -e 3 ∧ e 2 * e 2 = b • e 0 ∧ e 2 * e 3 = -(b • e 1) ∧ e 2 * e 4 = e 6 ∧
      e 2 * e 5 = e 7 ∧ e 2 * e 6 = b • e 4 ∧ e 2 * e 7 = b • e 5) ∧
    (e 3 * e 1 = -(a • e 2) ∧ e 3 * e 2 = b • e 1 ∧ e 3 * e 3 = (-(a * b)) • e 0 ∧
      e 3 * e 4 = e 7 ∧ e 3 * e 5 = a • e 6 ∧ e 3 * e 6 = -(b • e 5) ∧
      e 3 * e 7 = (-(a * b)) • e 4) ∧
    (e 4 * e 1 = -e 5 ∧ e 4 * e 2 = -e 6 ∧ e 4 * e 3 = -e 7 ∧ e 4 * e 4 = c • e 0 ∧
      e 4 * e 5 = -(c • e 1) ∧ e 4 * e 6 = -(c • e 2) ∧ e 4 * e 7 = -(c • e 3)) ∧
    (e 5 * e 1 = -(a • e 4) ∧ e 5 * e 2 = -e 7 ∧ e 5 * e 3 = -(a • e 6) ∧
      e 5 * e 4 = c • e 1 ∧ e 5 * e 5 = (-(a * c)) • e 0 ∧ e 5 * e 6 = c • e 3 ∧
      e 5 * e 7 = (a * c) • e 2) ∧
    (e 6 * e 1 = e 7 ∧ e 6 * e 2 = -(b • e 4) ∧ e 6 * e 3 = b • e 5 ∧
      e 6 * e 4 = c • e 2 ∧ e 6 * e 5 = -(c • e 3) ∧ e 6 * e 6 = (-(b * c)) • e 0 ∧
      e 6 * e 7 = (-(b * c)) • e 1) ∧
    (e 7 * e 1 = a • e 6 ∧ e 7 * e 2 = -(b • e 5) ∧ e 7 * e 3 = (a * b) • e 4 ∧
      e 7 * e 4 = c • e 3 ∧ e 7 * e 5 = (-(a * c)) • e 2 ∧ e 7 * e 6 = (b * c) • e 1 ∧
      e 7 * e 7 = (a * b * c) • e 0) := by
  dsimp only
  simp only [octBasisVec_zero, octBasisVec_1, octBasisVec_2, octBasisVec_3,
    octBasisVec_4, octBasisVec_5, octBasisVec_6, octBasisVec_7]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (ext <;>
      simp only [Double.mul_fst, Double.mul_snd, Double.neg_fst, Double.neg_snd,
        Double.smul_fst, Double.smul_snd, Double.one_fst, Double.one_snd,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
        QuaternionAlgebra.imK_star, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
        QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, QuaternionAlgebra.re_smul,
        QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
        QuaternionAlgebra.imK_one, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, smul_eq_mul] <;>
      ring)

/-- The real octonion algebra $\mathbb{O}(-1,-1,-1)$ is non-commutative (`main.tex:171-172`):
$f_1 f_2 = f_3 \neq -f_3 = f_2 f_1$. -/
theorem oct_not_comm_real_neg_one :
    octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 1 * octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 2 ≠
      octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 2 * octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 1 := by
  intro h
  have hk := congrArg (fun y : GenOctonion ℝ (-1) (-1) (-1) ↦ y.fst.imK) h
  simp [octBasisVec_1, octBasisVec_2] at hk
  norm_num at hk

/-- The real octonion algebra $\mathbb{O}(-1,-1,-1)$ is non-associative (`main.tex:171-172`):
$(f_1 f_2) f_4 = f_7 \neq -f_7 = f_1 (f_2 f_4)$. -/
theorem oct_not_assoc_real_neg_one :
    (octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 1 * octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 2) *
        octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 4 ≠
      octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 1 *
        (octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 2 *
          octBasisVec (-1 : ℝ) (-1 : ℝ) (-1 : ℝ) 4) := by
  intro h
  have hk := congrArg (fun y : GenOctonion ℝ (-1) (-1) (-1) ↦ y.snd.imK) h
  simp [octBasisVec_1, octBasisVec_2, octBasisVec_4] at hk
  norm_num at hk

end GeneralizedOctonion

/-! ### 3. Left and right matrix representations $\varphi, \rho, \Phi, \Psi$ (`main.tex:222-329`) -/

section MatrixRepresentations

/-- Diagonal matrix $E_4 = \mathrm{diag}(1, -1, -1, -1) \in \mathcal{M}_4(K)$ (`main.tex:293`). -/
def diagE4 (K : Type*) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![1, -1, -1, -1]

theorem diagE4_def (K : Type*) [CommRing K] :
    diagE4 K = Matrix.diagonal ![(1 : K), -1, -1, -1] := by rfl

variable {K : Type*} [CommRing K] (a b c : K)

/-- Left quaternion matrix representation $\varphi : \mathbb{H}(a,b) \to \mathcal{M}_4(K)$
(`main.tex:228-237`, Equation (1)). -/
def quatLeftRepr (q : ℍ[K,a,0,b]) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![q.re, a * q.imI, b * q.imJ, -(a * b * q.imK)],
    ![q.imI, q.re, b * q.imK, -(b * q.imJ)],
    ![q.imJ, -(a * q.imK), q.re, a * q.imI],
    ![q.imK, -q.imJ, q.imI, q.re]]

theorem quatLeftRepr_def (q : ℍ[K,a,0,b]) :
    quatLeftRepr a b q =
      Matrix.of ![![q.re, a * q.imI, b * q.imJ, -(a * b * q.imK)],
        ![q.imI, q.re, b * q.imK, -(b * q.imJ)],
        ![q.imJ, -(a * q.imK), q.re, a * q.imI],
        ![q.imK, -q.imJ, q.imI, q.re]] := by rfl

/-- Right quaternion matrix representation $\rho : \mathbb{H}(a,b) \to \mathcal{M}_4(K)$
(`main.tex:243-252`, Equation (2)). -/
def quatRightRepr (q : ℍ[K,a,0,b]) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![q.re, a * q.imI, b * q.imJ, -(a * b * q.imK)],
    ![q.imI, q.re, -(b * q.imK), b * q.imJ],
    ![q.imJ, a * q.imK, q.re, -(a * q.imI)],
    ![q.imK, q.imJ, -q.imI, q.re]]

theorem quatRightRepr_def (q : ℍ[K,a,0,b]) :
    quatRightRepr a b q =
      Matrix.of ![![q.re, a * q.imI, b * q.imJ, -(a * b * q.imK)],
        ![q.imI, q.re, -(b * q.imK), b * q.imJ],
        ![q.imJ, a * q.imK, q.re, -(a * q.imI)],
        ![q.imK, q.imJ, -q.imI, q.re]] := by rfl

/-- Left octonion matrix representation $\Phi : \mathbb{O}(a,b,c) \to \mathcal{M}_8(K)$
(`main.tex:299-313`, Equation (3)). -/
def octLeftRepr (x : GenOctonion K a b c) : Matrix (Fin 8) (Fin 8) K :=
  let x0 := x.fst.re
  let x1 := x.fst.imI
  let x2 := x.fst.imJ
  let x3 := x.fst.imK
  let x4 := x.snd.re
  let x5 := x.snd.imI
  let x6 := x.snd.imJ
  let x7 := x.snd.imK
  Matrix.of
    ![![x0, a * x1, b * x2, -(a * b * x3), c * x4, -(a * c * x5), -(b * c * x6), a * b * c * x7],
      ![x1, x0, b * x3, -(b * x2), c * x5, -(c * x4), b * c * x7, -(b * c * x6)],
      ![x2, -(a * x3), x0, a * x1, c * x6, -(a * c * x7), -(c * x4), a * c * x5],
      ![x3, -x2, x1, x0, c * x7, -(c * x6), c * x5, -(c * x4)],
      ![x4, -(a * x5), -(b * x6), a * b * x7, x0, a * x1, b * x2, -(a * b * x3)],
      ![x5, -x4, -(b * x7), b * x6, x1, x0, -(b * x3), b * x2],
      ![x6, a * x7, -x4, -(a * x5), x2, a * x3, x0, -(a * x1)],
      ![x7, x6, -x5, -x4, x3, x2, -x1, x0]]

/-- Right octonion matrix representation $\Psi : \mathbb{O}(a,b,c) \to \mathcal{M}_8(K)$
(`main.tex:315-329`, Equation (4)). -/
def octRightRepr (x : GenOctonion K a b c) : Matrix (Fin 8) (Fin 8) K :=
  let x0 := x.fst.re
  let x1 := x.fst.imI
  let x2 := x.fst.imJ
  let x3 := x.fst.imK
  let x4 := x.snd.re
  let x5 := x.snd.imI
  let x6 := x.snd.imJ
  let x7 := x.snd.imK
  Matrix.of
    ![![x0, a * x1, b * x2, -(a * b * x3), c * x4, -(a * c * x5), -(b * c * x6), a * b * c * x7],
      ![x1, x0, -(b * x3), b * x2, -(c * x5), c * x4, -(b * c * x7), b * c * x6],
      ![x2, a * x3, x0, -(a * x1), -(c * x6), a * c * x7, c * x4, -(a * c * x5)],
      ![x3, x2, -x1, x0, -(c * x7), c * x6, -(c * x5), c * x4],
      ![x4, a * x5, b * x6, -(a * b * x7), x0, -(a * x1), -(b * x2), a * b * x3],
      ![x5, x4, b * x7, -(b * x6), -x1, x0, b * x3, -(b * x2)],
      ![x6, -(a * x7), x4, a * x5, -x2, -(a * x3), x0, a * x1],
      ![x7, -x6, x5, x4, -x3, -x2, x1, x0]]

private theorem vec4_0 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (0 : Fin 4) = v0 := rfl
private theorem vec4_1 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (1 : Fin 4) = v1 := rfl
private theorem vec4_2 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (2 : Fin 4) = v2 := rfl
private theorem vec4_3 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (3 : Fin 4) = v3 := rfl

private theorem vec8_0 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (0 : Fin 8) = v0 := rfl
private theorem vec8_1 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (1 : Fin 8) = v1 := rfl
private theorem vec8_2 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (2 : Fin 8) = v2 := rfl
private theorem vec8_3 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (3 : Fin 8) = v3 := rfl
private theorem vec8_4 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (4 : Fin 8) = v4 := rfl
private theorem vec8_5 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (5 : Fin 8) = v5 := rfl
private theorem vec8_6 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (6 : Fin 8) = v6 := rfl
private theorem vec8_7 {α : Type*} (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    ![v0, v1, v2, v3, v4, v5, v6, v7] (7 : Fin 8) = v7 := rfl

/-- Bridge between `quatLeftRepr` (Equation (1)) and Mathlib's `Algebra.leftMulMatrix` in the
canonical basis `QuaternionAlgebra.basisOneIJK a 0 b`. -/
theorem quatLeftRepr_eq_leftMulMatrix (q : ℍ[K,a,0,b]) :
    quatLeftRepr a b q = Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK a 0 b) q := by
  rw [QuaternionAlgebra.leftMulMatrix_basisOneIJK]
  ext i j
  (fin_cases i <;> fin_cases j <;> dsimp [quatLeftRepr, vec4_0, vec4_1, vec4_2, vec4_3]) <;>
    ring

/-- Canonical `K`-linear coordinate equivalence `ℍ[K,a,0,b] ≃ₗ[K] (Fin 4 → K)` extracting
$(q_0, q_1, q_2, q_3)$ (`main.tex:101`). -/
def quatCoordEquiv : ℍ[K,a,0,b] ≃ₗ[K] (Fin 4 → K) where
  toFun q := ![q.re, q.imI, q.imJ, q.imK]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv q := by rcases q with ⟨_, _, _, _⟩; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' r q := by ext i; fin_cases i <;> rfl

@[simp] theorem quatCoordEquiv_apply (q : ℍ[K,a,0,b]) :
    quatCoordEquiv a b q = ![q.re, q.imI, q.imJ, q.imK] := by rfl

/-- Action of $\rho(q)$ (`quatRightRepr`, Equation (2)) on quaternion coordinate vectors equals
right multiplication $p \mapsto p q$ in $\mathbb{H}(a,b)$ (`main.tex:241-254`). -/
theorem quatCoordEquiv_mul_eq_quatRightRepr_mulVec (p q : ℍ[K,a,0,b]) :
    quatCoordEquiv a b (p * q) = (quatRightRepr a b q).mulVec (quatCoordEquiv a b p) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    (dsimp [quatCoordEquiv, quatRightRepr, vec4_0, vec4_1, vec4_2, vec4_3]; ring)

/-- Action of $\Phi(x)$ (`octLeftRepr`) on octonion coordinate vectors equals left multiplication
$y \mapsto x y$ in $\mathbb{O}(a,b,c)$ (`main.tex:299-313`). -/
theorem octCoordEquiv_mul_eq_octLeftRepr_mulVec (x y : GenOctonion K a b c) :
    octCoordEquiv a b c (x * y) = (octLeftRepr a b c x).mulVec (octCoordEquiv a b c y) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  fin_cases i <;>
    (dsimp [octCoordEquiv, octLeftRepr, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
       vec8_7]
     ring)

/-- Action of $\Psi(x)$ (`octRightRepr`) on octonion coordinate vectors equals right multiplication
$y \mapsto y x$ in $\mathbb{O}(a,b,c)$ (`main.tex:315-329`). -/
theorem octCoordEquiv_mul_eq_octRightRepr_mulVec (x y : GenOctonion K a b c) :
    octCoordEquiv a b c (y * x) = (octRightRepr a b c x).mulVec (octCoordEquiv a b c y) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  fin_cases i <;>
    (dsimp [octCoordEquiv, octRightRepr, vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6,
       vec8_7]
     ring)

end MatrixRepresentations

/-! ### 4. Nilpotent and $k$-potent elements (`main.tex:403-412`, Definition 4) -/

section Definition4

variable {A : Type*} [Mul A] [One A]

/-- Definition 4 i) (`main.tex:405-407`): an element $x$ in a ring/algebra with zero is nilpotent
with nilpotency index $n$ if $n \ge 1$ is the smallest positive integer such that $x^n = 0$. -/
def IsNilpotentWithIndex [Zero A] (x : A) (n : ℕ) : Prop :=
  0 < n ∧ unitalMulPow x n = 0 ∧ ∀ m : ℕ, 0 < m → m < n → unitalMulPow x m ≠ 0

@[simp] theorem isNilpotentWithIndex_iff [Zero A] (x : A) (n : ℕ) :
    IsNilpotentWithIndex x n ↔
      0 < n ∧ unitalMulPow x n = 0 ∧ ∀ m : ℕ, 0 < m → m < n → unitalMulPow x m ≠ 0 := by rfl

/-- An element $x$ satisfies the $k$-potency equation $x^k = x$ for an integer $k > 1$
(`main.tex:408-410`). -/
def IsWeakKPotent (x : A) (k : ℕ) : Prop :=
  1 < k ∧ unitalMulPow x k = x

@[simp] theorem isWeakKPotent_iff (x : A) (k : ℕ) :
    IsWeakKPotent x k ↔ 1 < k ∧ unitalMulPow x k = x := by rfl

/-- Definition 4 ii) (`main.tex:407-412`): an element $x$ is $k$-potent (with $k$-potency index
$k$) if $k > 1$ is the smallest integer greater than $1$ such that $x^k = x$. -/
def IsKPotent (x : A) (k : ℕ) : Prop :=
  1 < k ∧ unitalMulPow x k = x ∧ ∀ m : ℕ, 1 < m → m < k → unitalMulPow x m ≠ x

@[simp] theorem isKPotent_iff (x : A) (k : ℕ) :
    IsKPotent x k ↔
      1 < k ∧ unitalMulPow x k = x ∧ ∀ m : ℕ, 1 < m → m < k → unitalMulPow x m ≠ x := by rfl

theorem IsKPotent.isWeakKPotent {x : A} {k : ℕ} (h : IsKPotent x k) :
    IsWeakKPotent x k :=
  ⟨h.1, h.2.1⟩

/-- Uniqueness of the $k$-potency index $k$ in Definition 4 ii). -/
theorem IsKPotent.unique {x : A} {k₁ k₂ : ℕ} (h₁ : IsKPotent x k₁) (h₂ : IsKPotent x k₂) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact h₂.2.2 k₁ h₁.1 hlt h₁.2.1
  · exact hne rfl
  · exact h₁.2.2 k₂ h₂.1 hgt h₂.2.1

/-- Uniqueness of the nilpotency index $n$ in Definition 4 i). -/
theorem IsNilpotentWithIndex.unique [Zero A] {x : A} {n₁ n₂ : ℕ}
    (h₁ : IsNilpotentWithIndex x n₁) (h₂ : IsNilpotentWithIndex x n₂) :
    n₁ = n₂ := by
  by_contra hne
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact h₂.2.2 n₁ h₁.1 hlt h₁.2.1
  · exact hne rfl
  · exact h₁.2.2 n₂ h₂.1 hgt h₂.2.1

/-- For $k = 2$, $2$-potency coincides with idempotence $x^2 = x$ (`main.tex:410-411`). -/
theorem isKPotent_two_iff (x : A) :
    IsKPotent x 2 ↔ x * x = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨by decide, ?_, fun m hm1 hm2 ↦ by omega⟩⟩
  · simpa using h.2.1
  · simpa using h

/-- For $k = 3$, $3$-potency (strict tripotence) means $x^3 = x$ and $x^2 \neq x$
(`main.tex:411-412`). -/
theorem isKPotent_three_iff (x : A) :
    IsKPotent x 3 ↔ x * (x * x) = x ∧ x * x ≠ x := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h3, h2⟩ ↦ ⟨by decide, ?_, ?_⟩⟩
  · simpa using h.2.1
  · have hne := h.2.2 2 (by decide) (by decide)
    simpa using hne
  · simpa using h3
  · intro m hm1 hm2
    have hm : m = 2 := by omega
    subst hm
    simpa using h2

end Definition4

end Papers.arxiv_2411_03856
