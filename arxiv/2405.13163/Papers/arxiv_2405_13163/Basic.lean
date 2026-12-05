module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Işıl Arda Kösal, Murat
   Tosun, "Padovan and Perrin Hyperbolic Spinors", arXiv:2405.13163 (v1),
   https://arxiv.org/abs/2405.13163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import PaperLib.Algebra.Quaternion.SplitQuaternion

/-!
# Basic Definitions, Split-Quaternion Isomorphism, and Recurrence Relations

This module establishes the foundational definitions and basic theorems from Sections 2 and 3 of
İşbilir, Kösal, and Tosun (*Padovan and Perrin Hyperbolic Spinors*, `arXiv:2405.13163v1`):

* Split quaternions `SplitQuaternion R := QuaternionAlgebra R (-1) 0 1` (from
  `PaperLib.Algebra.Quaternion.SplitQuaternion`) with their multiplication laws, conjugation
  `star`, and norm `normForm (-1) 0 1`.
* Hyperbolic spinors `HyperbolicSpinor R := Fin 2 → SplitComplex R` over the hyperbolic number
  algebra `SplitComplex R := QuadraticAlgebra R 1 0`, together with conjugation, mate, Cartan
  conjugation, spinor matrices `ς₁, ς₂, ς₃`, and the Section 2.1 algebraic identities.
* The `R`-linear isomorphism `splitQuatToSpinor : SplitQuaternion R ≃ₗ[R] HyperbolicSpinor R`
  (Equation (5)) and its compatibility with conjugation and norm.
* Two-sided integer Padovan (`Pₙ`) and Perrin (`Rₙ`) recurrence sequences, including
  negative-index values and Padovan–Perrin linear relations.
* Padovan and Perrin split quaternions (`P̆ₙ`, `R̆ₙ`), Padovan and Perrin hyperbolic spinors
  (`ψₙ`, `φₙ`), their recurrence relations (Theorem 1), initial values, conjugates/mates
  (Definition 2), and norm identities (Definition 3).
-/

@[expose] public section

namespace Papers.arxiv_2405_13163

/-- A two-component hyperbolic spinor $\psi = [\psi_1, \psi_2]^t$ over the hyperbolic
number ring `SplitComplex R`. -/
abbrev HyperbolicSpinor (R : Type*) [CommRing R] :=
  Fin 2 → SplitComplex R

end Papers.arxiv_2405_13163

end

public section

namespace Papers.arxiv_2405_13163

open Matrix

/-! ### 1. Split Quaternions (`PaperLib.Algebra.Quaternion.SplitQuaternion`) -/

section SplitQuaternionAPI

variable {R : Type*} [CommRing R]

lemma splitQuat_i_mul_j_mul_k :
    (SplitQuaternion.i : SplitQuaternion R) * SplitQuaternion.j * SplitQuaternion.k = 1 := by
  ext <;> simp

/-- The split quaternion norm $N_q = q_0^2 + q_1^2 - q_2^2 - q_3^2$. -/
def splitQuatNorm (q : SplitQuaternion R) : R :=
  QuaternionAlgebra.normForm (-1 : R) (0 : R) (1 : R) q

lemma splitQuatNorm_apply (q : SplitQuaternion R) :
    splitQuatNorm q = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 :=
  SplitQuaternion.normForm_apply_eq q

lemma splitQuatNorm_mk (q₀ q₁ q₂ q₃ : R) :
    splitQuatNorm (⟨q₀, q₁, q₂, q₃⟩ : SplitQuaternion R) =
      q₀ ^ 2 + q₁ ^ 2 - q₂ ^ 2 - q₃ ^ 2 := by
  simp only [splitQuatNorm_apply]

lemma mul_star_eq_splitQuatNorm (q : SplitQuaternion R) :
    q * star q = algebraMap R (SplitQuaternion R) (splitQuatNorm q) :=
  QuaternionAlgebra.self_mul_star (-1 : R) (0 : R) (1 : R) q

end SplitQuaternionAPI

/-! ### 2. Hyperbolic Numbers and Hyperbolic Spinors -/

section HyperbolicSpinorAPI

variable {R : Type*} [CommRing R]

/-- The hyperbolic imaginary unit $j \in \mathrm{SplitComplex}\,R$ satisfying $j^2 = 1$. -/
def hypJ : SplitComplex R := QuadraticAlgebra.omega

@[simp]
lemma hypJ_re : (hypJ : SplitComplex R).re = 0 := by simp [hypJ]

@[simp]
lemma hypJ_im : (hypJ : SplitComplex R).im = 1 := by simp [hypJ]

@[simp]
lemma hypJ_mul_hypJ : (hypJ : SplitComplex R) * hypJ = 1 :=
  SplitComplex.omega_mul_omega

@[simp]
lemma hypJ_sq : (hypJ : SplitComplex R) ^ 2 = 1 :=
  SplitComplex.omega_sq

@[simp]
lemma star_hypJ : star (hypJ : SplitComplex R) = -hypJ := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [hypJ]

/-- Construct a hyperbolic number $a + b j \in \mathrm{SplitComplex}\,R$. -/
def mkHyp (a b : R) : SplitComplex R := ⟨a, b⟩

@[simp]
lemma mkHyp_re (a b : R) : (mkHyp a b).re = a := by simp [mkHyp]

@[simp]
lemma mkHyp_im (a b : R) : (mkHyp a b).im = b := by simp [mkHyp]

@[simp]
lemma star_mkHyp (a b : R) : star (mkHyp a b) = mkHyp a (-b) :=
  SplitComplex.star_mk a b

@[simp]
lemma mkHyp_add (a₁ b₁ a₂ b₂ : R) :
    mkHyp a₁ b₁ + mkHyp a₂ b₂ = mkHyp (a₁ + a₂) (b₁ + b₂) := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

@[simp]
lemma mkHyp_sub (a₁ b₁ a₂ b₂ : R) :
    mkHyp a₁ b₁ - mkHyp a₂ b₂ = mkHyp (a₁ - a₂) (b₁ - b₂) := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

@[simp]
lemma neg_mkHyp (a b : R) : -(mkHyp a b) = mkHyp (-a) (-b) := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

@[simp]
lemma rsmul_mkHyp (r a b : R) : r • mkHyp a b = mkHyp (r * a) (r * b) := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

@[simp]
lemma hypJ_mul_mkHyp (a b : R) : (hypJ : SplitComplex R) * mkHyp a b = mkHyp b a := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp, hypJ]

lemma mkHyp_ext {a₁ b₁ a₂ b₂ : R} (h1 : a₁ = a₂) (h2 : b₁ = b₂) :
    mkHyp a₁ b₁ = mkHyp a₂ b₂ := by
  rw [h1, h2]

lemma mkHyp_zero : mkHyp (0 : R) 0 = 0 := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

lemma mkHyp_eq_add_mul_hypJ (a b : R) :
    mkHyp a b = algebraMap R (SplitComplex R) a + algebraMap R (SplitComplex R) b * hypJ := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp, hypJ]

/-- Construct a two-component hyperbolic spinor $\begin{bmatrix} z_1 \\ z_2 \end{bmatrix}$. -/
def mkSpinor (z₁ z₂ : SplitComplex R) : HyperbolicSpinor R := ![z₁, z₂]

@[simp]
lemma mkSpinor_zero (z₁ z₂ : SplitComplex R) : mkSpinor z₁ z₂ 0 = z₁ := by simp [mkSpinor]

@[simp]
lemma mkSpinor_one (z₁ z₂ : SplitComplex R) : mkSpinor z₁ z₂ 1 = z₂ := by simp [mkSpinor]

@[simp]
lemma mkSpinor_add (u₁ u₂ v₁ v₂ : SplitComplex R) :
    mkSpinor u₁ u₂ + mkSpinor v₁ v₂ = mkSpinor (u₁ + v₁) (u₂ + v₂) := by
  funext i; fin_cases i <;> simp [mkSpinor]

@[simp]
lemma mkSpinor_sub (u₁ u₂ v₁ v₂ : SplitComplex R) :
    mkSpinor u₁ u₂ - mkSpinor v₁ v₂ = mkSpinor (u₁ - v₁) (u₂ - v₂) := by
  funext i; fin_cases i <;> simp [mkSpinor]

@[simp]
lemma smul_mkSpinor (c : SplitComplex R) (z₁ z₂ : SplitComplex R) :
    c • mkSpinor z₁ z₂ = mkSpinor (c * z₁) (c * z₂) := by
  funext i; fin_cases i <;> simp [mkSpinor]

@[simp]
lemma rsmul_mkSpinor (r : R) (z₁ z₂ : SplitComplex R) :
    r • mkSpinor z₁ z₂ = mkSpinor (r • z₁) (r • z₂) := by
  funext i; fin_cases i <;> simp [mkSpinor]

lemma mkSpinor_ext {u₁ u₂ v₁ v₂ : SplitComplex R} (h1 : u₁ = v₁) (h2 : u₂ = v₂) :
    mkSpinor u₁ u₂ = mkSpinor v₁ v₂ := by
  rw [h1, h2]

/-- The symplectic spinor matrix $C = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
def spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  !![0, 1; -1, 0]

@[simp]
lemma spinorC_mulVec (ψ : HyperbolicSpinor R) :
    (spinorC : Matrix (Fin 2) (Fin 2) (SplitComplex R)).mulVec ψ = mkSpinor (ψ 1) (-(ψ 0)) := by
  funext i; fin_cases i <;> simp [spinorC, mkSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Ordinary hyperbolic conjugation $\overline{\psi}$ of a hyperbolic spinor. -/
def conjSpinor (ψ : HyperbolicSpinor R) : HyperbolicSpinor R :=
  fun i => star (ψ i)

@[simp]
lemma conjSpinor_apply (ψ : HyperbolicSpinor R) (i : Fin 2) :
    conjSpinor ψ i = star (ψ i) := by simp [conjSpinor]

lemma conjSpinor_mkSpinor (z₁ z₂ : SplitComplex R) :
    conjSpinor (mkSpinor z₁ z₂) = mkSpinor (star z₁) (star z₂) := by
  funext i; fin_cases i <;> simp [conjSpinor, mkSpinor]

/-- The hyperbolic mate $\check{\psi} = \widehat{\psi} = -C \overline{\psi}$. -/
def mateSpinor (ψ : HyperbolicSpinor R) : HyperbolicSpinor R :=
  -(spinorC.mulVec (conjSpinor ψ))

@[simp]
lemma mateSpinor_apply (ψ : HyperbolicSpinor R) :
    mateSpinor ψ = mkSpinor (-star (ψ 1)) (star (ψ 0)) := by
  funext i; fin_cases i <;> simp [mateSpinor, spinorC, conjSpinor, mkSpinor, dotProduct]

lemma mateSpinor_mkSpinor (z₁ z₂ : SplitComplex R) :
    mateSpinor (mkSpinor z₁ z₂) = mkSpinor (-star z₂) (star z₁) := by
  funext i; fin_cases i <;> simp [mateSpinor, spinorC, conjSpinor, mkSpinor, dotProduct]

/-- The Cartan hyperbolic conjugate $\widetilde{\psi} = j C \overline{\psi}$. -/
def cartanConjSpinor (ψ : HyperbolicSpinor R) : HyperbolicSpinor R :=
  (hypJ : SplitComplex R) • (spinorC.mulVec (conjSpinor ψ))

@[simp]
lemma cartanConjSpinor_apply (ψ : HyperbolicSpinor R) :
    cartanConjSpinor ψ = mkSpinor (hypJ * star (ψ 1)) (-(hypJ * star (ψ 0))) := by
  funext i; fin_cases i <;>
    simp [cartanConjSpinor, spinorC, conjSpinor, mkSpinor, dotProduct]

lemma cartanConjSpinor_mkSpinor (z₁ z₂ : SplitComplex R) :
    cartanConjSpinor (mkSpinor z₁ z₂) =
      mkSpinor (hypJ * star z₂) (-(hypJ * star z₁)) := by
  funext i; fin_cases i <;>
    simp [cartanConjSpinor, spinorC, conjSpinor, mkSpinor, dotProduct]

/-- The spinor norm $N(\psi) = \overline{\psi}^t \psi = \overline{\psi_1}\psi_1 +
\overline{\psi_2}\psi_2$. -/
def spinorNorm (ψ : HyperbolicSpinor R) : SplitComplex R :=
  dotProduct (conjSpinor ψ) ψ

lemma spinorNorm_mkSpinor (z₁ z₂ : SplitComplex R) :
    spinorNorm (mkSpinor z₁ z₂) = star z₁ * z₁ + star z₂ * z₂ := by
  simp [spinorNorm, conjSpinor, mkSpinor, dotProduct, Fin.sum_univ_two]

/-- The $2 \times 2$ hyperbolic symmetric spinor matrices $\varsigma_1, \varsigma_2, \varsigma_3$
from Equation (1) of Section 2.1. -/
def sigmaMat : Fin 3 → Matrix (Fin 2) (Fin 2) (SplitComplex R)
  | 0 => !![1, 0; 0, -1]
  | 1 => !![hypJ, 0; 0, hypJ]
  | 2 => !![0, -1; -1, 0]

lemma sigmaMat_transpose (r : Fin 3) :
    (sigmaMat r : Matrix (Fin 2) (Fin 2) (SplitComplex R))ᵀ = sigmaMat r := by
  fin_cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigmaMat]

/-- Equation (2): $\psi^t \varsigma_r \phi = \phi^t \varsigma_r \psi$ for $r \in \{1, 2, 3\}$. -/
theorem spinor_bilinear_symm (r : Fin 3) (ψ φ : HyperbolicSpinor R) :
    dotProduct ψ ((sigmaMat r).mulVec φ) = dotProduct φ ((sigmaMat r).mulVec ψ) := by
  fin_cases r <;> simp [sigmaMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> ring

/-- Equation (3) of Section 2.1:
$\overline{\psi^t \varsigma_r \phi} = -\widehat{\psi}^t \varsigma_r \widehat{\phi}$. -/
theorem star_spinor_bilinear_eq_neg_mate (r : Fin 3) (ψ φ : HyperbolicSpinor R) :
    star (dotProduct ψ ((sigmaMat r).mulVec φ)) =
      -dotProduct (mateSpinor ψ) ((sigmaMat r).mulVec (mateSpinor φ)) := by
  fin_cases r <;>
    simp [sigmaMat, mateSpinor, spinorC, conjSpinor, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, star_mul] <;>
    ring

/-- Equation (4) of Section 2.1:
$\widehat{\nu_1 \psi + \nu_2 \phi} =
\overline{\nu_1}\widehat{\psi} + \overline{\nu_2}\widehat{\phi}$. -/
theorem mateSpinor_linear (ν₁ ν₂ : SplitComplex R) (ψ φ : HyperbolicSpinor R) :
    mateSpinor (ν₁ • ψ + ν₂ • φ) = star ν₁ • mateSpinor ψ + star ν₂ • mateSpinor φ := by
  funext i; fin_cases i <;>
    simp [mateSpinor, spinorC, conjSpinor, dotProduct, Fin.sum_univ_two, star_mul] <;>
    ring

/-- The $R$-linear isomorphism $f : \mathbb{H}_S \xrightarrow{\sim} \mathbb{S}$ of Equation (5)
mapping $q_0 + q_1 i + q_2 j + q_3 k \mapsto \begin{bmatrix} q_0 + q_3 j \\
-q_1 + q_2 j \end{bmatrix}$. -/
def splitQuatToSpinor : SplitQuaternion R ≃ₗ[R] HyperbolicSpinor R where
  toFun q := mkSpinor (mkHyp q.re q.imK) (mkHyp (-q.imI) q.imJ)
  map_add' p q := by
    funext i; fin_cases i
    · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]
    · (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]); ring
  map_smul' r q := by
    funext i; fin_cases i <;> (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp])
  invFun ψ := ⟨(ψ 0).re, -(ψ 1).re, (ψ 1).im, (ψ 0).im⟩
  left_inv q := by
    ext <;> simp [mkSpinor, mkHyp]
  right_inv ψ := by
    funext i; fin_cases i <;> (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp])

lemma splitQuatToSpinor_apply (q : SplitQuaternion R) :
    splitQuatToSpinor q = mkSpinor (mkHyp q.re q.imK) (mkHyp (-q.imI) q.imJ) := by
  simp [splitQuatToSpinor]

lemma splitQuatToSpinor_mk (q₀ q₁ q₂ q₃ : R) :
    splitQuatToSpinor (⟨q₀, q₁, q₂, q₃⟩ : SplitQuaternion R) =
      mkSpinor (mkHyp q₀ q₃) (mkHyp (-q₁) q₂) := by
  simp [splitQuatToSpinor]

lemma splitQuatToSpinor_star (q : SplitQuaternion R) :
    splitQuatToSpinor (star q) = mkSpinor (mkHyp q.re (-q.imK)) (mkHyp q.imI (-q.imJ)) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [splitQuatToSpinor, mkSpinor, mkHyp])

/-- Compatibility of norms under $f$: $N(f(q)) = \overline{f(q)}^t f(q) = N(q)$ (Definition 3). -/
theorem spinorNorm_splitQuatToSpinor (q : SplitQuaternion R) :
    spinorNorm (splitQuatToSpinor q) = algebraMap R (SplitComplex R) (splitQuatNorm q) := by
  rw [splitQuatToSpinor_apply, spinorNorm_mkSpinor, splitQuatNorm_apply]
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [mkHyp_re, mkHyp_im, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, one_mul, zero_mul, add_zero]
    change q.re * q.re + -q.imK * q.imK + (-q.imI * -q.imI + -q.imJ * q.imJ) =
      q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2
    ring
  · simp only [mkHyp_re, mkHyp_im, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, zero_mul, add_zero]
    change q.re * q.imK + -q.imK * q.re + (-q.imI * q.imJ + -q.imJ * -q.imI) = 0
    ring

end HyperbolicSpinorAPI

/-! ### 3. Two-Sided Padovan and Perrin Sequences -/

/-- Auxiliary forward Padovan recurrence step $(P_n, P_{n+1}, P_{n+2}) \mapsto
(P_{n+1}, P_{n+2}, P_{n+1} + P_n)$. -/
private def padovanStep : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | (a, b, c) => (b, c, b + a)

/-- Auxiliary backward Padovan recurrence step $(P_n, P_{n+1}, P_{n+2}) \mapsto
(P_{n+2} - P_n, P_n, P_{n+1})$. -/
private def padovanPrevStep : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | (a, b, c) => (c - a, a, b)

/-- The two-sided Padovan sequence $P_n$ ($n \in \mathbb{Z}$) with $P_0 = P_1 = P_2 = 1$ and
$P_{n+3} = P_{n+1} + P_n$. -/
def padovanZ : ℤ → ℤ
  | Int.ofNat n => ((padovanStep^[n]) (1, 1, 1)).1
  | Int.negSucc k => ((padovanPrevStep^[k + 1]) (1, 1, 1)).1

/-- The natural-indexed Padovan sequence $P_n$ ($n \in \mathbb{N}$). -/
def padovan (n : ℕ) : ℤ := padovanZ n

/-- The two-sided Perrin sequence $R_n$ ($n \in \mathbb{Z}$) with $R_0 = 3, R_1 = 0, R_2 = 2$ and
$R_{n+3} = R_{n+1} + R_n$. -/
def perrinZ : ℤ → ℤ
  | Int.ofNat n => ((padovanStep^[n]) (3, 0, 2)).1
  | Int.negSucc k => ((padovanPrevStep^[k + 1]) (3, 0, 2)).1

/-- The natural-indexed Perrin sequence $R_n$ ($n \in \mathbb{N}$). -/
def perrin (n : ℕ) : ℤ := perrinZ n

private lemma padovanStep_iterate_triple (init : ℤ × ℤ × ℤ) (n : ℕ) :
    (padovanStep^[n + 1]) init =
      (((padovanStep^[n]) init).2.1, ((padovanStep^[n]) init).2.2,
        ((padovanStep^[n]) init).2.1 + ((padovanStep^[n]) init).1) := by
  rw [Function.iterate_succ_apply']
  rcases (padovanStep^[n]) init with ⟨a, b, c⟩
  rfl

private lemma padovanPrevStep_iterate_triple (init : ℤ × ℤ × ℤ) (k : ℕ) :
    (padovanPrevStep^[k + 1]) init =
      (((padovanPrevStep^[k]) init).2.2 - ((padovanPrevStep^[k]) init).1,
        ((padovanPrevStep^[k]) init).1, ((padovanPrevStep^[k]) init).2.1) := by
  rw [Function.iterate_succ_apply']
  rcases (padovanPrevStep^[k]) init with ⟨a, b, c⟩
  rfl

private lemma padovanStep_ofNat_rec (init : ℤ × ℤ × ℤ) (n : ℕ) :
    ((padovanStep^[n + 3]) init).1 =
      ((padovanStep^[n + 1]) init).1 + ((padovanStep^[n]) init).1 := by
  have h1 := padovanStep_iterate_triple init n
  have h2 := padovanStep_iterate_triple init (n + 1)
  have h3 := padovanStep_iterate_triple init (n + 2)
  simp only [h1, h2, h3]

private lemma padovanPrevStep_negSucc_rec (init : ℤ × ℤ × ℤ) :
    ∀ k : ℕ,
      let seq : ℤ → ℤ := fun
        | Int.ofNat m => ((padovanStep^[m]) init).1
        | Int.negSucc j => ((padovanPrevStep^[j + 1]) init).1
      seq (Int.negSucc k + 3) = seq (Int.negSucc k + 1) + seq (Int.negSucc k)
  | 0 => by
    change ((padovanStep^[2]) init).1 =
      ((padovanStep^[0]) init).1 + ((padovanPrevStep^[1]) init).1
    rcases init with ⟨a, b, c⟩
    simp [padovanStep, padovanPrevStep]
  | 1 => by
    change ((padovanStep^[1]) init).1 =
      ((padovanPrevStep^[1]) init).1 + ((padovanPrevStep^[2]) init).1
    rcases init with ⟨a, b, c⟩
    simp [padovanStep, padovanPrevStep]
  | 2 => by
    change ((padovanStep^[0]) init).1 =
      ((padovanPrevStep^[2]) init).1 + ((padovanPrevStep^[3]) init).1
    rcases init with ⟨a, b, c⟩
    simp [padovanPrevStep]
  | k + 3 => by
    have eq1 : (Int.negSucc (k + 3) : ℤ) + 3 = Int.negSucc k := by omega
    have eq2 : (Int.negSucc (k + 3) : ℤ) + 1 = Int.negSucc (k + 2) := by omega
    simp only [eq1, eq2]
    change ((padovanPrevStep^[k + 1]) init).1 =
      ((padovanPrevStep^[k + 3]) init).1 + ((padovanPrevStep^[k + 4]) init).1
    have h1 := padovanPrevStep_iterate_triple init (k + 1)
    have h2 := padovanPrevStep_iterate_triple init (k + 2)
    have h3 := padovanPrevStep_iterate_triple init (k + 3)
    simp only [h1, h2, h3]
    ring

/-- Two-sided Padovan recurrence $P_{n+3} = P_{n+1} + P_n$ for all $n \in \mathbb{Z}$. -/
theorem padovanZ_recurrence (n : ℤ) :
    padovanZ (n + 3) = padovanZ (n + 1) + padovanZ n := by
  cases n with
  | ofNat m => exact padovanStep_ofNat_rec (1, 1, 1) m
  | negSucc k => exact padovanPrevStep_negSucc_rec (1, 1, 1) k

/-- Two-sided Perrin recurrence $R_{n+3} = R_{n+1} + R_n$ for all $n \in \mathbb{Z}$. -/
theorem perrinZ_recurrence (n : ℤ) :
    perrinZ (n + 3) = perrinZ (n + 1) + perrinZ n := by
  cases n with
  | ofNat m => exact padovanStep_ofNat_rec (3, 0, 2) m
  | negSucc k => exact padovanPrevStep_negSucc_rec (3, 0, 2) k

@[simp] lemma padovan_zero : padovan 0 = 1 := by simp [padovan, padovanZ]
@[simp] lemma padovan_one : padovan 1 = 1 := by simp [padovan, padovanZ, padovanStep]
@[simp] lemma padovan_two : padovan 2 = 1 := by simp [padovan, padovanZ, padovanStep]

lemma padovan_recurrence (n : ℕ) :
    padovan (n + 3) = padovan (n + 1) + padovan n := by
  simpa [padovan, Nat.cast_add] using padovanZ_recurrence (n : ℤ)

@[simp] lemma perrin_zero : perrin 0 = 3 := by simp [perrin, perrinZ]
@[simp] lemma perrin_one : perrin 1 = 0 := by simp [perrin, perrinZ, padovanStep]
@[simp] lemma perrin_two : perrin 2 = 2 := by simp [perrin, perrinZ, padovanStep]

lemma perrin_recurrence (n : ℕ) :
    perrin (n + 3) = perrin (n + 1) + perrin n := by
  simpa [perrin, Nat.cast_add] using perrinZ_recurrence (n : ℤ)

private lemma padovan_type_zero_of_three_init {d : ℤ → ℤ}
    (hd_rec : ∀ k : ℤ, d (k + 3) = d (k + 1) + d k)
    (hd0 : d 0 = 0) (hd1 : d 1 = 0) (hd2 : d 2 = 0) (n : ℤ) : d n = 0 := by
  have hd_prev : ∀ k : ℤ, d k = d (k + 3) - d (k + 1) := fun k => by linarith [hd_rec k]
  have hd_nat : ∀ m : ℕ, d (m : ℤ) = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => exact hd0
      | 1 => exact hd1
      | 2 => exact hd2
      | m' + 3 =>
        have hstep := hd_rec (m' : ℤ)
        have c3 : ((m' + 3 : ℕ) : ℤ) = (m' : ℤ) + 3 := by omega
        have c1 : ((m' + 1 : ℕ) : ℤ) = (m' : ℤ) + 1 := by omega
        rw [c3, hstep, ← c1, ih (m' + 1) (by omega), ih m' (by omega), add_zero]
  have hd_nonpos : ∀ k : ℕ, d (-(k : ℤ)) = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => simpa using hd0
      | 1 =>
        rw [hd_prev (-((1 : ℕ) : ℤ))]
        have a3 : -((1 : ℕ) : ℤ) + 3 = 2 := by omega
        have a1 : -((1 : ℕ) : ℤ) + 1 = 0 := by omega
        rw [a3, a1, hd2, hd0, sub_zero]
      | 2 =>
        rw [hd_prev (-((2 : ℕ) : ℤ))]
        have a3 : -((2 : ℕ) : ℤ) + 3 = 1 := by omega
        have a1 : -((2 : ℕ) : ℤ) + 1 = -((1 : ℕ) : ℤ) := by omega
        rw [a3, a1, hd1, ih 1 (by omega), sub_zero]
      | k' + 3 =>
        rw [hd_prev (-((k' + 3 : ℕ) : ℤ))]
        have a3 : -((k' + 3 : ℕ) : ℤ) + 3 = -(k' : ℤ) := by omega
        have a1 : -((k' + 3 : ℕ) : ℤ) + 1 = -((k' + 2 : ℕ) : ℤ) := by omega
        rw [a3, a1, ih k' (by omega), ih (k' + 2) (by omega), sub_zero]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hd_nat m
  · exact hd_nonpos m

/-- Equation (14): $R_n = 3 P_{n-5} + 2 P_{n-4}$ for all $n \in \mathbb{Z}$. -/
theorem perrinZ_eq_padovanZ (n : ℤ) :
    perrinZ n = 3 * padovanZ (n - 5) + 2 * padovanZ (n - 4) := by
  have hzero := padovan_type_zero_of_three_init
    (d := fun k => perrinZ k - (3 * padovanZ (k - 5) + 2 * padovanZ (k - 4)))
    (fun k => by
      have hp := perrinZ_recurrence k
      have hq1 := padovanZ_recurrence (k - 5)
      have hq2 := padovanZ_recurrence (k - 4)
      have e1 : k - 5 + 3 = k + 3 - 5 := by omega
      have e2 : k - 5 + 1 = k + 1 - 5 := by omega
      have e3 : k - 4 + 3 = k + 3 - 4 := by omega
      have e4 : k - 4 + 1 = k + 1 - 4 := by omega
      rw [e1, e2] at hq1
      rw [e3, e4] at hq2
      linarith)
    (by decide) (by decide) (by decide) n
  exact sub_eq_zero.mp hzero

/-- Equation (15) in cleared-denominator form: $23 P_{n-1} = R_{n-3} + 8 R_{n-2} + 10 R_{n-1}$
for all $n \in \mathbb{Z}$. -/
theorem twentyThree_mul_padovanZ_eq_perrinZ (n : ℤ) :
    23 * padovanZ (n - 1) = perrinZ (n - 3) + 8 * perrinZ (n - 2) + 10 * perrinZ (n - 1) := by
  have h1 := perrinZ_eq_padovanZ (n - 3)
  have h2 := perrinZ_eq_padovanZ (n - 2)
  have h3 := perrinZ_eq_padovanZ (n - 1)
  have r1 := padovanZ_recurrence (n - 8)
  have r2 := padovanZ_recurrence (n - 7)
  have r3 := padovanZ_recurrence (n - 6)
  have r4 := padovanZ_recurrence (n - 5)
  have r5 := padovanZ_recurrence (n - 4)
  have e83 : n - 8 + 3 = n - 5 := by omega
  have e81 : n - 8 + 1 = n - 7 := by omega
  have e73 : n - 7 + 3 = n - 4 := by omega
  have e71 : n - 7 + 1 = n - 6 := by omega
  have e63 : n - 6 + 3 = n - 3 := by omega
  have e61 : n - 6 + 1 = n - 5 := by omega
  have e53 : n - 5 + 3 = n - 2 := by omega
  have e51 : n - 5 + 1 = n - 4 := by omega
  have e43 : n - 4 + 3 = n - 1 := by omega
  have e41 : n - 4 + 1 = n - 3 := by omega
  have s35 : n - 3 - 5 = n - 8 := by omega
  have s34 : n - 3 - 4 = n - 7 := by omega
  have s25 : n - 2 - 5 = n - 7 := by omega
  have s24 : n - 2 - 4 = n - 6 := by omega
  have s15 : n - 1 - 5 = n - 6 := by omega
  have s14 : n - 1 - 4 = n - 5 := by omega
  rw [e83, e81] at r1
  rw [e73, e71] at r2
  rw [e63, e61] at r3
  rw [e53, e51] at r4
  rw [e43, e41] at r5
  rw [s35, s34] at h1
  rw [s25, s24] at h2
  rw [s15, s14] at h3
  linarith

/-! ### 4. Padovan and Perrin Split Quaternions and Hyperbolic Spinors (Section 3) -/

section PadovanPerrinSpinors

variable (R : Type*) [CommRing R]

/-- The $n$-th Padovan split quaternion $\breve{P}_n = P_n + P_{n+1} i + P_{n+2} j + P_{n+3} k$. -/
def padovanSplitQuat (n : ℤ) : SplitQuaternion R :=
  ⟨(padovanZ n : R), (padovanZ (n + 1) : R), (padovanZ (n + 2) : R), (padovanZ (n + 3) : R)⟩

/-- The $n$-th Perrin split quaternion $\breve{R}_n = R_n + R_{n+1} i + R_{n+2} j + R_{n+3} k$. -/
def perrinSplitQuat (n : ℤ) : SplitQuaternion R :=
  ⟨(perrinZ n : R), (perrinZ (n + 1) : R), (perrinZ (n + 2) : R), (perrinZ (n + 3) : R)⟩

/-- Definition 1 (Equation (16)): the two-sided Padovan hyperbolic spinor
$\psi_n = f(\breve{P}_n) = \begin{bmatrix} P_n + P_{n+3} j \\ -P_{n+1} + P_{n+2} j \end{bmatrix}$.
-/
def padovanSpinorZ (n : ℤ) : HyperbolicSpinor R :=
  splitQuatToSpinor (padovanSplitQuat R n)

/-- Definition 1 (Equation (17)): the two-sided Perrin hyperbolic spinor
$\phi_n = f(\breve{R}_n) = \begin{bmatrix} R_n + R_{n+3} j \\ -R_{n+1} + R_{n+2} j \end{bmatrix}$.
-/
def perrinSpinorZ (n : ℤ) : HyperbolicSpinor R :=
  splitQuatToSpinor (perrinSplitQuat R n)

/-- The natural-indexed $n$-th Padovan hyperbolic spinor $\psi_n$ ($n \in \mathbb{N}$). -/
def padovanSpinor (n : ℕ) : HyperbolicSpinor R :=
  padovanSpinorZ R n

/-- The natural-indexed $n$-th Perrin hyperbolic spinor $\phi_n$ ($n \in \mathbb{N}$). -/
def perrinSpinor (n : ℕ) : HyperbolicSpinor R :=
  perrinSpinorZ R n

lemma padovanSpinorZ_eq (n : ℤ) :
    padovanSpinorZ R n =
      mkSpinor (mkHyp (padovanZ n : R) (padovanZ (n + 3) : R))
        (mkHyp (-(padovanZ (n + 1) : R)) (padovanZ (n + 2) : R)) := by
  simp [padovanSpinorZ, padovanSplitQuat, splitQuatToSpinor_apply]

lemma perrinSpinorZ_eq (n : ℤ) :
    perrinSpinorZ R n =
      mkSpinor (mkHyp (perrinZ n : R) (perrinZ (n + 3) : R))
        (mkHyp (-(perrinZ (n + 1) : R)) (perrinZ (n + 2) : R)) := by
  simp [perrinSpinorZ, perrinSplitQuat, splitQuatToSpinor_apply]

lemma padovanSpinor_eq (n : ℕ) :
    padovanSpinor R n =
      mkSpinor (mkHyp (padovan n : R) (padovan (n + 3) : R))
        (mkHyp (-(padovan (n + 1) : R)) (padovan (n + 2) : R)) := by
  simp [padovanSpinor, padovanSpinorZ_eq, padovan, Nat.cast_add]

lemma perrinSpinor_eq (n : ℕ) :
    perrinSpinor R n =
      mkSpinor (mkHyp (perrin n : R) (perrin (n + 3) : R))
        (mkHyp (-(perrin (n + 1) : R)) (perrin (n + 2) : R)) := by
  simp [perrinSpinor, perrinSpinorZ_eq, perrin, Nat.cast_add]

lemma padovanZ_zero : padovanZ 0 = 1 := by simp [padovanZ]
lemma padovanZ_one : padovanZ 1 = 1 := by simp [padovanZ, padovanStep]
lemma padovanZ_two : padovanZ 2 = 1 := by simp [padovanZ, padovanStep]

lemma padovanZ_three : padovanZ 3 = 2 := by
  have h := padovanZ_recurrence 0
  norm_num at h
  rw [h, padovanZ_one, padovanZ_zero]
  norm_num

lemma padovanZ_four : padovanZ 4 = 2 := by
  have h := padovanZ_recurrence 1
  norm_num at h
  rw [h, padovanZ_two, padovanZ_one]
  norm_num

lemma padovanZ_five : padovanZ 5 = 3 := by
  have h := padovanZ_recurrence 2
  norm_num at h
  rw [h, padovanZ_three, padovanZ_two]
  norm_num

lemma padovan_three : padovan 3 = 2 := padovanZ_three
lemma padovan_four : padovan 4 = 2 := padovanZ_four
lemma padovan_five : padovan 5 = 3 := padovanZ_five

lemma perrinZ_zero : perrinZ 0 = 3 := by simp [perrinZ]
lemma perrinZ_one : perrinZ 1 = 0 := by simp [perrinZ, padovanStep]
lemma perrinZ_two : perrinZ 2 = 2 := by simp [perrinZ, padovanStep]

lemma perrinZ_three : perrinZ 3 = 3 := by
  have h := perrinZ_recurrence 0
  norm_num at h
  rw [h, perrinZ_one, perrinZ_zero]
  norm_num

lemma perrinZ_four : perrinZ 4 = 2 := by
  have h := perrinZ_recurrence 1
  norm_num at h
  rw [h, perrinZ_two, perrinZ_one]
  norm_num

lemma perrinZ_five : perrinZ 5 = 5 := by
  have h := perrinZ_recurrence 2
  norm_num at h
  rw [h, perrinZ_three, perrinZ_two]
  norm_num

lemma perrin_three : perrin 3 = 3 := perrinZ_three
lemma perrin_four : perrin 4 = 2 := perrinZ_four
lemma perrin_five : perrin 5 = 5 := perrinZ_five

/-- Addition and subtraction of Padovan hyperbolic spinors (Section 3, p. 6). -/
theorem padovanSpinor_add (n m : ℕ) :
    padovanSpinor R n + padovanSpinor R m =
      mkSpinor
        (mkHyp ((padovan n : R) + padovan m) ((padovan (n + 3) : R) + padovan (m + 3)))
        (mkHyp (-((padovan (n + 1) : R) + padovan (m + 1)))
          ((padovan (n + 2) : R) + padovan (m + 2))) := by
  rw [padovanSpinor_eq, padovanSpinor_eq, mkSpinor_add]
  funext i; fin_cases i
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]
  · (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]); ring

theorem padovanSpinor_sub (n m : ℕ) :
    padovanSpinor R n - padovanSpinor R m =
      mkSpinor
        (mkHyp ((padovan n : R) - padovan m) ((padovan (n + 3) : R) - padovan (m + 3)))
        (mkHyp (-((padovan (n + 1) : R) - padovan (m + 1)))
          ((padovan (n + 2) : R) - padovan (m + 2))) := by
  rw [padovanSpinor_eq, padovanSpinor_eq, mkSpinor_sub]
  funext i; fin_cases i
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]
  · (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]); ring

/-- Scalar multiplication of Padovan hyperbolic spinors (Section 3, p. 6). -/
theorem rsmul_padovanSpinor (r : R) (n : ℕ) :
    r • padovanSpinor R n =
      mkSpinor (mkHyp (r * padovan n) (r * padovan (n + 3)))
        (mkHyp (-(r * padovan (n + 1))) (r * padovan (n + 2))) := by
  rw [padovanSpinor_eq, rsmul_mkSpinor]
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp])

/-- Addition and subtraction of Perrin hyperbolic spinors (Section 3, p. 6). -/
theorem perrinSpinor_add (n m : ℕ) :
    perrinSpinor R n + perrinSpinor R m =
      mkSpinor
        (mkHyp ((perrin n : R) + perrin m) ((perrin (n + 3) : R) + perrin (m + 3)))
        (mkHyp (-((perrin (n + 1) : R) + perrin (m + 1)))
          ((perrin (n + 2) : R) + perrin (m + 2))) := by
  rw [perrinSpinor_eq, perrinSpinor_eq, mkSpinor_add]
  funext i; fin_cases i
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]
  · (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]); ring

theorem perrinSpinor_sub (n m : ℕ) :
    perrinSpinor R n - perrinSpinor R m =
      mkSpinor
        (mkHyp ((perrin n : R) - perrin m) ((perrin (n + 3) : R) - perrin (m + 3)))
        (mkHyp (-((perrin (n + 1) : R) - perrin (m + 1)))
          ((perrin (n + 2) : R) - perrin (m + 2))) := by
  rw [perrinSpinor_eq, perrinSpinor_eq, mkSpinor_sub]
  funext i; fin_cases i
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]
  · (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp]); ring

/-- Scalar multiplication of Perrin hyperbolic spinors (Section 3, p. 6). -/
theorem rsmul_perrinSpinor (r : R) (n : ℕ) :
    r • perrinSpinor R n =
      mkSpinor (mkHyp (r * perrin n) (r * perrin (n + 3)))
        (mkHyp (-(r * perrin (n + 1))) (r * perrin (n + 2))) := by
  rw [perrinSpinor_eq, rsmul_mkSpinor]
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkSpinor, mkHyp])

/-- Theorem 1 (Equation (18)): recurrence relation $\psi_{n+3} = \psi_{n+1} + \psi_n$. -/
theorem padovanSpinorZ_recurrence (n : ℤ) :
    padovanSpinorZ R (n + 3) = padovanSpinorZ R (n + 1) + padovanSpinorZ R n := by
  funext i; fin_cases i
  · refine QuadraticAlgebra.ext ?_ ?_
    · simp only [padovanSpinorZ_eq, mkSpinor, mkHyp, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Pi.add_apply, QuadraticAlgebra.re_add]
      rw [padovanZ_recurrence n]; push_cast; rfl
    · simp only [padovanSpinorZ_eq, mkSpinor, mkHyp, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Pi.add_apply, QuadraticAlgebra.im_add]
      have h := padovanZ_recurrence (n + 3)
      have e2 : n + 3 + 1 = n + 1 + 3 := by omega
      rw [e2] at h
      rw [h]; push_cast; rfl
  · refine QuadraticAlgebra.ext ?_ ?_
    · simp only [padovanSpinorZ_eq, mkSpinor, mkHyp, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, QuadraticAlgebra.re_add]
      have h := padovanZ_recurrence (n + 1)
      have e1 : n + 1 + 3 = n + 3 + 1 := by omega
      rw [e1] at h
      rw [h]; push_cast; ring
    · simp only [padovanSpinorZ_eq, mkSpinor, mkHyp, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, QuadraticAlgebra.im_add]
      have h := padovanZ_recurrence (n + 2)
      have e1 : n + 2 + 3 = n + 3 + 2 := by omega
      have e2 : n + 2 + 1 = n + 1 + 2 := by omega
      rw [e1, e2] at h
      rw [h]; push_cast; rfl

/-- Theorem 1 (Equation (19)): recurrence relation $\phi_{n+3} = \phi_{n+1} + \phi_n$. -/
theorem perrinSpinorZ_recurrence (n : ℤ) :
    perrinSpinorZ R (n + 3) = perrinSpinorZ R (n + 1) + perrinSpinorZ R n := by
  funext i; fin_cases i
  · refine QuadraticAlgebra.ext ?_ ?_
    · simp only [perrinSpinorZ_eq, mkSpinor, mkHyp, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Pi.add_apply, QuadraticAlgebra.re_add]
      rw [perrinZ_recurrence n]; push_cast; rfl
    · simp only [perrinSpinorZ_eq, mkSpinor, mkHyp, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Pi.add_apply, QuadraticAlgebra.im_add]
      have h := perrinZ_recurrence (n + 3)
      have e2 : n + 3 + 1 = n + 1 + 3 := by omega
      rw [e2] at h
      rw [h]; push_cast; rfl
  · refine QuadraticAlgebra.ext ?_ ?_
    · simp only [perrinSpinorZ_eq, mkSpinor, mkHyp, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, QuadraticAlgebra.re_add]
      have h := perrinZ_recurrence (n + 1)
      have e1 : n + 1 + 3 = n + 3 + 1 := by omega
      rw [e1] at h
      rw [h]; push_cast; ring
    · simp only [perrinSpinorZ_eq, mkSpinor, mkHyp, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, QuadraticAlgebra.im_add]
      have h := perrinZ_recurrence (n + 2)
      have e1 : n + 2 + 3 = n + 3 + 2 := by omega
      have e2 : n + 2 + 1 = n + 1 + 2 := by omega
      rw [e1, e2] at h
      rw [h]; push_cast; rfl

theorem padovanSpinor_recurrence (n : ℕ) :
    padovanSpinor R (n + 3) = padovanSpinor R (n + 1) + padovanSpinor R n := by
  simpa [padovanSpinor, Nat.cast_add] using padovanSpinorZ_recurrence R (n : ℤ)

theorem perrinSpinor_recurrence (n : ℕ) :
    perrinSpinor R (n + 3) = perrinSpinor R (n + 1) + perrinSpinor R n := by
  simpa [perrinSpinor, Nat.cast_add] using perrinSpinorZ_recurrence R (n : ℤ)

/-- Initial values $\psi_0, \psi_1, \psi_2$ from Equation (20). -/
lemma padovanSpinor_zero : padovanSpinor R 0 = mkSpinor (mkHyp 1 2) (mkHyp (-1) 1) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [padovanSpinor, padovanSpinorZ_eq, padovanZ, padovanStep, Function.iterate_succ,
        mkSpinor, mkHyp])

lemma padovanSpinor_one : padovanSpinor R 1 = mkSpinor (mkHyp 1 2) (mkHyp (-1) 2) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [padovanSpinor, padovanSpinorZ_eq, padovanZ, padovanStep, Function.iterate_succ,
        mkSpinor, mkHyp])

lemma padovanSpinor_two : padovanSpinor R 2 = mkSpinor (mkHyp 1 3) (mkHyp (-2) 2) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [padovanSpinor, padovanSpinorZ_eq, padovanZ, padovanStep, Function.iterate_succ,
        mkSpinor, mkHyp])

/-- Initial values $\phi_0, \phi_1, \phi_2$ from Equation (21). -/
lemma perrinSpinor_zero : perrinSpinor R 0 = mkSpinor (mkHyp 3 3) (mkHyp 0 2) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [perrinSpinor, perrinSpinorZ_eq, perrinZ, padovanStep, Function.iterate_succ,
        mkSpinor, mkHyp])

lemma perrinSpinor_one : perrinSpinor R 1 = mkSpinor (mkHyp 0 2) (mkHyp (-2) 3) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [perrinSpinor, perrinSpinorZ_eq, perrinZ, padovanStep, Function.iterate_succ,
        mkSpinor, mkHyp])

lemma perrinSpinor_two : perrinSpinor R 2 = mkSpinor (mkHyp 2 5) (mkHyp (-3) 2) := by
  funext i; fin_cases i <;>
    (refine QuadraticAlgebra.ext ?_ ?_ <;>
      simp [perrinSpinor, perrinSpinorZ_eq, perrinZ, padovanStep, Function.iterate_succ,
        mkSpinor, mkHyp])

/-- Definition 2: spinors $\psi_n^* = f(\breve{P}_n^*)$ and $\phi_n^* = f(\breve{R}_n^*)$
corresponding to the split quaternion conjugates. -/
def padovanSpinorQuatConjZ (n : ℤ) : HyperbolicSpinor R :=
  splitQuatToSpinor (star (padovanSplitQuat R n))

/-- Definition 2: two-sided Perrin hyperbolic spinor $\phi_n^* = f(\breve{R}_n^*)$
corresponding to the split quaternion conjugate. -/
def perrinSpinorQuatConjZ (n : ℤ) : HyperbolicSpinor R :=
  splitQuatToSpinor (star (perrinSplitQuat R n))

/-- Definition 2: $n$-th Padovan hyperbolic spinor $\psi_n^* = f(\breve{P}_n^*)$
($n \in \mathbb{N}$). -/
def padovanSpinorQuatConj (n : ℕ) : HyperbolicSpinor R :=
  padovanSpinorQuatConjZ R n

/-- Definition 2: $n$-th Perrin hyperbolic spinor $\phi_n^* = f(\breve{R}_n^*)$
($n \in \mathbb{N}$). -/
def perrinSpinorQuatConj (n : ℕ) : HyperbolicSpinor R :=
  perrinSpinorQuatConjZ R n

lemma padovanSpinorQuatConjZ_eq (n : ℤ) :
    padovanSpinorQuatConjZ R n =
      mkSpinor (mkHyp (padovanZ n : R) (-(padovanZ (n + 3) : R)))
        (mkHyp (padovanZ (n + 1) : R) (-(padovanZ (n + 2) : R))) := by
  rw [padovanSpinorQuatConjZ, splitQuatToSpinor_star]
  simp [padovanSplitQuat]

lemma perrinSpinorQuatConjZ_eq (n : ℤ) :
    perrinSpinorQuatConjZ R n =
      mkSpinor (mkHyp (perrinZ n : R) (-(perrinZ (n + 3) : R)))
        (mkHyp (perrinZ (n + 1) : R) (-(perrinZ (n + 2) : R))) := by
  rw [perrinSpinorQuatConjZ, splitQuatToSpinor_star]
  simp [perrinSplitQuat]

lemma conjSpinor_padovanSpinorZ (n : ℤ) :
    conjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (padovanZ n : R) (-(padovanZ (n + 3) : R)))
        (mkHyp (-(padovanZ (n + 1) : R)) (-(padovanZ (n + 2) : R))) := by
  rw [padovanSpinorZ_eq, conjSpinor_mkSpinor, star_mkHyp, star_mkHyp]

lemma conjSpinor_perrinSpinorZ (n : ℤ) :
    conjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (perrinZ n : R) (-(perrinZ (n + 3) : R)))
        (mkHyp (-(perrinZ (n + 1) : R)) (-(perrinZ (n + 2) : R))) := by
  rw [perrinSpinorZ_eq, conjSpinor_mkSpinor, star_mkHyp, star_mkHyp]

lemma cartanConjSpinor_padovanSpinorZ (n : ℤ) :
    cartanConjSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (-(padovanZ (n + 2) : R)) (-(padovanZ (n + 1) : R)))
        (mkHyp (padovanZ (n + 3) : R) (-(padovanZ n : R))) := by
  rw [padovanSpinorZ_eq, cartanConjSpinor_mkSpinor]
  congr 1
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp, hypJ]
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp, hypJ]

lemma cartanConjSpinor_perrinSpinorZ (n : ℤ) :
    cartanConjSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (-(perrinZ (n + 2) : R)) (-(perrinZ (n + 1) : R)))
        (mkHyp (perrinZ (n + 3) : R) (-(perrinZ n : R))) := by
  rw [perrinSpinorZ_eq, cartanConjSpinor_mkSpinor]
  congr 1
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp, hypJ]
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp, hypJ]

lemma mateSpinor_padovanSpinorZ (n : ℤ) :
    mateSpinor (padovanSpinorZ R n) =
      mkSpinor (mkHyp (padovanZ (n + 1) : R) (padovanZ (n + 2) : R))
        (mkHyp (padovanZ n : R) (-(padovanZ (n + 3) : R))) := by
  rw [padovanSpinorZ_eq, mateSpinor_mkSpinor]
  congr 1
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

lemma mateSpinor_perrinSpinorZ (n : ℤ) :
    mateSpinor (perrinSpinorZ R n) =
      mkSpinor (mkHyp (perrinZ (n + 1) : R) (perrinZ (n + 2) : R))
        (mkHyp (perrinZ n : R) (-(perrinZ (n + 3) : R))) := by
  rw [perrinSpinorZ_eq, mateSpinor_mkSpinor]
  congr 1
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]
  · refine QuadraticAlgebra.ext ?_ ?_ <;> simp [mkHyp]

/-- Definition 3: the norm of the $n$-th Padovan and Perrin split quaternions equals the norm
of the associated Padovan and Perrin hyperbolic spinors. -/
theorem spinorNorm_padovanSpinorZ (n : ℤ) :
    spinorNorm (padovanSpinorZ R n) =
      algebraMap R (SplitComplex R) (splitQuatNorm (padovanSplitQuat R n)) :=
  spinorNorm_splitQuatToSpinor (padovanSplitQuat R n)

theorem spinorNorm_perrinSpinorZ (n : ℤ) :
    spinorNorm (perrinSpinorZ R n) =
      algebraMap R (SplitComplex R) (splitQuatNorm (perrinSplitQuat R n)) :=
  spinorNorm_splitQuatToSpinor (perrinSplitQuat R n)

end PadovanPerrinSpinors

end Papers.arxiv_2405_13163
