module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "On some Properties
   of Generalized Tribonacci Spinors", arXiv:2404.11620 (v1), https://arxiv.org/abs/2404.11620v1,
   DOI: https://doi.org/10.32513/asetmj/1932200825016. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Spinors, Quaternions, and the Vivarelli Correspondence

Formalizes Section 1.1 of Gamaliel Cerda-Morales, *On some Properties of Generalized Tribonacci
Spinors* (`arXiv:2404.11620v1`): Cartan's parameterization of complex isotropic vectors in
$\mathbb{C}^3$ by two-component complex spinors, Cartan's spinor conjugate and mate, real
quaternions on `Quaternion ℝ`, and Vivarelli's linear correspondence $\sigma : \mathbb{H} \to
\mathbb{C}^2$ with its matrix product identity.

## Main declarations

- `Papers.arxiv_2404_11620.Spinor`: two-component complex spinor space $\mathrm{S}_p =
  \mathrm{Fin}\ 2 \to \mathbb{C}$.
- `Papers.arxiv_2404_11620.cartanIsotropic`: Cartan's isotropic vector in $\mathbb{C}^3$
  associated to a spinor (`eq:1`).
- `Papers.arxiv_2404_11620.cartanC`, `spinorConj`, `cartanSpinorConj`, `spinorMate`: spinor
  conjugation and mate operations (`eq:2`, `eq:3`).
- `Papers.arxiv_2404_11620.vivarelliMap`, `vivarelliMat`: Vivarelli's $\mathbb{R}$-linear
  spinor-quaternion map $\sigma$ and $2 \times 2$ complex matrix representation (`eq:4`, `prod`).
- `Papers.arxiv_2404_11620.vivarelliMap_mul`, `vivarelliMap_mul_mul`: Vivarelli's binary and
  ternary quaternion product identities in spinor form (`prod`).

## Source correspondence

- `main.tex`, Section 1.1 (`\label{sec:1}`, lines 64–103),
  equations `eq:1`, `eq:2`, `eq:3`, `eq:4`, and `prod`.

## Formalization Notes

None in Section 1.1.
-/

namespace Papers.arxiv_2404_11620

public section

open Complex Matrix

/-- Two-component complex spinor space $\mathrm{S}_p \cong \mathbb{C}^2$ (`eq:1`). -/
abbrev Spinor : Type := Fin 2 → ℂ

/-- Construct a two-component spinor from its upper and lower complex entries. -/
@[expose] def mkSpinor (z₁ z₂ : ℂ) : Spinor :=
  fun i ↦ match i with
  | 0 => z₁
  | 1 => z₂

@[simp]
theorem mkSpinor_zero (z₁ z₂ : ℂ) : mkSpinor z₁ z₂ 0 = z₁ := rfl

@[simp]
theorem mkSpinor_one (z₁ z₂ : ℂ) : mkSpinor z₁ z₂ 1 = z₂ := rfl

theorem spinor_ext {μ ν : Spinor} (h₀ : μ 0 = ν 0) (h₁ : μ 1 = ν 1) : μ = ν := by
  ext i
  fin_cases i <;> assumption

/-- Construct a $2 \times 2$ complex matrix from its four entries. -/
@[expose] def mkMat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

@[simp]
theorem mkMat2_zero_zero (a b c d : ℂ) : mkMat2 a b c d 0 0 = a := rfl

@[simp]
theorem mkMat2_zero_one (a b c d : ℂ) : mkMat2 a b c d 0 1 = b := rfl

@[simp]
theorem mkMat2_one_zero (a b c d : ℂ) : mkMat2 a b c d 1 0 = c := rfl

@[simp]
theorem mkMat2_one_one (a b c d : ℂ) : mkMat2 a b c d 1 1 = d := rfl

/-- Cartan's parameterization of a three-dimensional complex isotropic vector
$(a_1, a_2, a_3) \in \mathbb{C}^3$ by a spinor $\mu = (\mu_1, \mu_2) \in \mathrm{S}_p$
(`main.tex:66`). -/
def cartanIsotropic (μ : Spinor) : Fin 3 → ℂ :=
  fun k ↦ match k with
  | 0 => μ 0 ^ 2 - μ 1 ^ 2
  | 1 => I * (μ 0 ^ 2 + μ 1 ^ 2)
  | 2 => -2 * μ 0 * μ 1

@[simp]
theorem cartanIsotropic_zero (μ : Spinor) : cartanIsotropic μ 0 = μ 0 ^ 2 - μ 1 ^ 2 := by
  unfold cartanIsotropic; rfl

@[simp]
theorem cartanIsotropic_one (μ : Spinor) : cartanIsotropic μ 1 = I * (μ 0 ^ 2 + μ 1 ^ 2) := by
  unfold cartanIsotropic; rfl

@[simp]
theorem cartanIsotropic_two (μ : Spinor) : cartanIsotropic μ 2 = -2 * μ 0 * μ 1 := by
  unfold cartanIsotropic; rfl

/-- Cartan's parameterized vector is isotropic in $\mathbb{C}^3$:
$a_1^2 + a_2^2 + a_3^2 = 0$ (`main.tex:66`). -/
theorem cartanIsotropic_sum_sq (μ : Spinor) :
    cartanIsotropic μ 0 ^ 2 + cartanIsotropic μ 1 ^ 2 + cartanIsotropic μ 2 ^ 2 = 0 := by
  simp only [cartanIsotropic_zero, cartanIsotropic_one, cartanIsotropic_two]
  calc
    (μ 0 ^ 2 - μ 1 ^ 2) ^ 2 + (I * (μ 0 ^ 2 + μ 1 ^ 2)) ^ 2 + (-2 * μ 0 * μ 1) ^ 2
      = (μ 0 ^ 2 - μ 1 ^ 2) ^ 2 + I ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2) ^ 2 + (-2 * μ 0 * μ 1) ^ 2 := by
          ring
    _ = (μ 0 ^ 2 - μ 1 ^ 2) ^ 2 + (-1) * (μ 0 ^ 2 + μ 1 ^ 2) ^ 2 + (-2 * μ 0 * μ 1) ^ 2 := by
          rw [I_sq]
    _ = 0 := by ring

/-- Opposite spinors $\mu$ and $-\mu$ represent the same isotropic vector (`main.tex:66`). -/
theorem cartanIsotropic_neg (μ : Spinor) : cartanIsotropic (-μ) = cartanIsotropic μ := by
  ext k
  fin_cases k <;> simp

/-- Quadratic recovery of $\mu_1^2 = (a_1 - i a_2)/2$ from `cartanIsotropic μ` (`main.tex:66`). -/
theorem cartanIsotropic_sq_fst (μ : Spinor) :
    (cartanIsotropic μ 0 - I * cartanIsotropic μ 1) / 2 = μ 0 ^ 2 := by
  simp only [cartanIsotropic_zero, cartanIsotropic_one]
  calc
    (μ 0 ^ 2 - μ 1 ^ 2 - I * (I * (μ 0 ^ 2 + μ 1 ^ 2))) / 2
      = (μ 0 ^ 2 - μ 1 ^ 2 - I ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2)) / 2 := by ring
    _ = (μ 0 ^ 2 - μ 1 ^ 2 - (-1) * (μ 0 ^ 2 + μ 1 ^ 2)) / 2 := by rw [I_sq]
    _ = μ 0 ^ 2 := by ring

/-- Quadratic recovery of $\mu_2^2 = (-a_1 - i a_2)/2$ from `cartanIsotropic μ` (`main.tex:66`). -/
theorem cartanIsotropic_sq_snd (μ : Spinor) :
    (-cartanIsotropic μ 0 - I * cartanIsotropic μ 1) / 2 = μ 1 ^ 2 := by
  simp only [cartanIsotropic_zero, cartanIsotropic_one]
  calc
    (-(μ 0 ^ 2 - μ 1 ^ 2) - I * (I * (μ 0 ^ 2 + μ 1 ^ 2))) / 2
      = (-(μ 0 ^ 2 - μ 1 ^ 2) - I ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2)) / 2 := by ring
    _ = (-(μ 0 ^ 2 - μ 1 ^ 2) - (-1) * (μ 0 ^ 2 + μ 1 ^ 2)) / 2 := by rw [I_sq]
    _ = μ 1 ^ 2 := by ring

/-- The symplectic spinor matrix $\mathrm{C} = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$
(`eq:2`). -/
def cartanC : Matrix (Fin 2) (Fin 2) ℂ :=
  mkMat2 0 1 (-1) 0

@[simp]
theorem cartanC_apply_zero_zero : cartanC 0 0 = 0 := by
  unfold cartanC; rfl

@[simp]
theorem cartanC_apply_zero_one : cartanC 0 1 = 1 := by
  unfold cartanC; rfl

@[simp]
theorem cartanC_apply_one_zero : cartanC 1 0 = -1 := by
  unfold cartanC; rfl

@[simp]
theorem cartanC_apply_one_one : cartanC 1 1 = 0 := by
  unfold cartanC; rfl

/-- Note that $\mathrm{C}^T = -\mathrm{C}$ (skew-symmetry of $\mathrm{C}$). -/
theorem transpose_cartanC : cartanCᵀ = -cartanC := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Componentwise complex conjugate $\overline{\mu}$ of a spinor (`main.tex:72`). -/
def spinorConj (μ : Spinor) : Spinor :=
  fun i ↦ star (μ i)

@[simp]
theorem spinorConj_apply (μ : Spinor) (i : Fin 2) : spinorConj μ i = star (μ i) := by
  unfold spinorConj; rfl

/-- Cartan's spinor conjugate $\widetilde{\mu} = i \mathrm{C} \overline{\mu}$ (`eq:2`). -/
def cartanSpinorConj (μ : Spinor) : Spinor :=
  I • (cartanC *ᵥ spinorConj μ)

theorem cartanSpinorConj_eq_mkSpinor (μ : Spinor) :
    cartanSpinorConj μ = mkSpinor (I * star (μ 1)) (-I * star (μ 0)) := by
  unfold cartanSpinorConj
  apply spinor_ext
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Spinor mate $\widehat{\mu} = -\mathrm{C} \overline{\mu}$ (`eq:3`). -/
def spinorMate (μ : Spinor) : Spinor :=
  -(cartanC *ᵥ spinorConj μ)

theorem spinorMate_eq_mkSpinor (μ : Spinor) :
    spinorMate μ = mkSpinor (-star (μ 1)) (star (μ 0)) := by
  unfold spinorMate
  apply spinor_ext <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Unit quaternion predicate $Nr(\mathrm{q}) = 1$ on `Quaternion ℝ` (`main.tex:87`). -/
def isUnitQuaternion (q : Quaternion ℝ) : Prop :=
  q.normSq = 1

/-- A real quaternion is unit iff the sum of squares of its four components equals $1$
(`main.tex:87`). -/
theorem isUnitQuaternion_iff_sum_sq (q : Quaternion ℝ) :
    isUnitQuaternion q ↔ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  unfold isUnitQuaternion
  simp [Quaternion.normSq_def, sq]

/-- Vivarelli's $\mathbb{R}$-linear spinor-quaternion correspondence $\sigma : \mathbb{H} \to
\mathrm{S}_p$, $\sigma(q_0 + q_1\mathrm{e}_1 + q_2\mathrm{e}_2 + q_3\mathrm{e}_3) =
[q_3 + i q_0, q_1 + i q_2]^T$ (`eq:4`). -/
def vivarelliMap : Quaternion ℝ →ₗ[ℝ] Spinor where
  toFun q := mkSpinor ((q.imK : ℂ) + I * (q.re : ℂ)) ((q.imI : ℂ) + I * (q.imJ : ℂ))
  map_add' p q := by
    apply spinor_ext <;> (simp; ring)
  map_smul' c q := by
    apply spinor_ext <;> (simp [Complex.real_smul]; ring)

@[simp]
theorem vivarelliMap_zero_coord (q : Quaternion ℝ) :
    vivarelliMap q 0 = (q.imK : ℂ) + I * (q.re : ℂ) := by
  unfold vivarelliMap; rfl

@[simp]
theorem vivarelliMap_one_coord (q : Quaternion ℝ) :
    vivarelliMap q 1 = (q.imI : ℂ) + I * (q.imJ : ℂ) := by
  unfold vivarelliMap; rfl

/-- Vivarelli's map $\sigma$ is injective (`main.tex:96`). -/
theorem vivarelliMap_injective : Function.Injective vivarelliMap := by
  intro p q h
  have h₀ : (p.imK : ℂ) + I * (p.re : ℂ) = (q.imK : ℂ) + I * (q.re : ℂ) := by
    simpa using congr_fun h 0
  have h₁ : (p.imI : ℂ) + I * (p.imJ : ℂ) = (q.imI : ℂ) + I * (q.imJ : ℂ) := by
    simpa using congr_fun h 1
  have hre : p.re = q.re := by
    have := congr_arg Complex.im h₀
    simpa using this
  have himK : p.imK = q.imK := by
    have := congr_arg Complex.re h₀
    simpa using this
  have himI : p.imI = q.imI := by
    have := congr_arg Complex.re h₁
    simpa using this
  have himJ : p.imJ = q.imJ := by
    have := congr_arg Complex.im h₁
    simpa using this
  ext <;> assumption

/-- Kernel of Vivarelli's map $\sigma$ is trivial: $\ker(\sigma) = \{0\}$ (`main.tex:96`). -/
theorem ker_vivarelliMap : LinearMap.ker vivarelliMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr vivarelliMap_injective

/-- Spinor associated to the conjugate quaternion $\mathrm{q}^*$ (`main.tex:96`). -/
theorem vivarelliMap_star (q : Quaternion ℝ) :
    vivarelliMap (star q) =
      mkSpinor (-(q.imK : ℂ) + I * (q.re : ℂ)) (-(q.imI : ℂ) - I * (q.imJ : ℂ)) := by
  apply spinor_ext
  · simp
  · simp [sub_eq_add_neg]

/-- The $2 \times 2$ complex matrix $\breve{P}$ associated to a quaternion $\mathrm{p} \in
\mathbb{H}$ in Vivarelli's product identity (`eq:prod`). -/
def vivarelliMat (p : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mkMat2 ((p.imK : ℂ) + I * (p.re : ℂ)) ((p.imI : ℂ) - I * (p.imJ : ℂ))
         ((p.imI : ℂ) + I * (p.imJ : ℂ)) (-(p.imK : ℂ) + I * (p.re : ℂ))

@[simp]
theorem vivarelliMat_zero_zero (p : Quaternion ℝ) :
    vivarelliMat p 0 0 = (p.imK : ℂ) + I * (p.re : ℂ) := by
  unfold vivarelliMat; rfl

@[simp]
theorem vivarelliMat_zero_one (p : Quaternion ℝ) :
    vivarelliMat p 0 1 = (p.imI : ℂ) - I * (p.imJ : ℂ) := by
  unfold vivarelliMat; rfl

@[simp]
theorem vivarelliMat_one_zero (p : Quaternion ℝ) :
    vivarelliMat p 1 0 = (p.imI : ℂ) + I * (p.imJ : ℂ) := by
  unfold vivarelliMat; rfl

@[simp]
theorem vivarelliMat_one_one (p : Quaternion ℝ) :
    vivarelliMat p 1 1 = -(p.imK : ℂ) + I * (p.re : ℂ) := by
  unfold vivarelliMat; rfl

theorem vivarelliMat_add (p q : Quaternion ℝ) :
    vivarelliMat (p + q) = vivarelliMat p + vivarelliMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp; ring)

theorem vivarelliMat_smul (c : ℝ) (p : Quaternion ℝ) :
    vivarelliMat (c • p) = (c : ℂ) • vivarelliMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp; ring)

/-- Vivarelli's binary quaternion product identity: $\sigma(\mathrm{p}\mathrm{q}) = -i \breve{P}
\sigma(\mathrm{q})$ (`eq:prod`). -/
theorem vivarelliMap_mul (p q : Quaternion ℝ) :
    vivarelliMap (p * q) = -I • (vivarelliMat p *ᵥ vivarelliMap q) := by
  apply spinor_ext <;> apply Complex.ext <;>
    (simp [mulVec, dotProduct, Fin.sum_univ_two]; ring)

/-- Iterated Vivarelli identity for triple quaternion products:
$\sigma(\mathrm{p}\mathrm{q}\mathrm{r}) = -\breve{P}\breve{Q}\sigma(\mathrm{r})$
(`main.tex:263`). -/
theorem vivarelliMap_mul_mul (p q r : Quaternion ℝ) :
    vivarelliMap (p * q * r) = -((vivarelliMat p * vivarelliMat q) *ᵥ vivarelliMap r) := by
  rw [mul_assoc, vivarelliMap_mul, vivarelliMap_mul]
  apply spinor_ext
  · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply]
    calc
      -I * (vivarelliMat p 0 0 * (-I * (vivarelliMat q 0 0 * vivarelliMap r 0 +
          vivarelliMat q 0 1 * vivarelliMap r 1)) +
        vivarelliMat p 0 1 * (-I * (vivarelliMat q 1 0 * vivarelliMap r 0 +
          vivarelliMat q 1 1 * vivarelliMap r 1)))
        = -((vivarelliMat p 0 0 * vivarelliMat q 0 0 +
              vivarelliMat p 0 1 * vivarelliMat q 1 0) * vivarelliMap r 0 +
            (vivarelliMat p 0 0 * vivarelliMat q 0 1 +
              vivarelliMat p 0 1 * vivarelliMat q 1 1) * vivarelliMap r 1) +
          (vivarelliMat p 0 0 * (vivarelliMat q 0 0 * vivarelliMap r 0 +
              vivarelliMat q 0 1 * vivarelliMap r 1) +
            vivarelliMat p 0 1 * (vivarelliMat q 1 0 * vivarelliMap r 0 +
              vivarelliMat q 1 1 * vivarelliMap r 1)) * (I ^ 2 + 1) := by ring
      _ = -((vivarelliMat p 0 0 * vivarelliMat q 0 0 +
              vivarelliMat p 0 1 * vivarelliMat q 1 0) * vivarelliMap r 0 +
            (vivarelliMat p 0 0 * vivarelliMat q 0 1 +
              vivarelliMat p 0 1 * vivarelliMat q 1 1) * vivarelliMap r 1) := by
          rw [I_sq]; ring
  · simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply]
    calc
      -I * (vivarelliMat p 1 0 * (-I * (vivarelliMat q 0 0 * vivarelliMap r 0 +
          vivarelliMat q 0 1 * vivarelliMap r 1)) +
        vivarelliMat p 1 1 * (-I * (vivarelliMat q 1 0 * vivarelliMap r 0 +
          vivarelliMat q 1 1 * vivarelliMap r 1)))
        = -((vivarelliMat p 1 0 * vivarelliMat q 0 0 +
              vivarelliMat p 1 1 * vivarelliMat q 1 0) * vivarelliMap r 0 +
            (vivarelliMat p 1 0 * vivarelliMat q 0 1 +
              vivarelliMat p 1 1 * vivarelliMat q 1 1) * vivarelliMap r 1) +
          (vivarelliMat p 1 0 * (vivarelliMat q 0 0 * vivarelliMap r 0 +
              vivarelliMat q 0 1 * vivarelliMap r 1) +
            vivarelliMat p 1 1 * (vivarelliMat q 1 0 * vivarelliMap r 0 +
              vivarelliMat q 1 1 * vivarelliMap r 1)) * (I ^ 2 + 1) := by ring
      _ = -((vivarelliMat p 1 0 * vivarelliMat q 0 0 +
              vivarelliMat p 1 1 * vivarelliMat q 1 0) * vivarelliMap r 0 +
            (vivarelliMat p 1 0 * vivarelliMat q 0 1 +
              vivarelliMat p 1 1 * vivarelliMat q 1 1) * vivarelliMap r 1) := by
          rw [I_sq]; ring

/-- The $n$-th generalized Tribonacci number $V_n(V_0, V_1, V_2; r, s, t)$ defined by
$V_n = r V_{n-1} + s V_{n-2} + t V_{n-3}$ for $n \ge 3$ (`eq:5`). -/
def genTribonacci (V₀ V₁ V₂ r s t : ℝ) : ℕ → ℝ
  | 0 => V₀
  | 1 => V₁
  | 2 => V₂
  | n + 3 =>
      r * genTribonacci V₀ V₁ V₂ r s t (n + 2) +
        s * genTribonacci V₀ V₁ V₂ r s t (n + 1) +
        t * genTribonacci V₀ V₁ V₂ r s t n

@[simp]
theorem genTribonacci_zero (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacci V₀ V₁ V₂ r s t 0 = V₀ := by
  unfold genTribonacci; rfl

@[simp]
theorem genTribonacci_one (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacci V₀ V₁ V₂ r s t 1 = V₁ := by
  unfold genTribonacci; rfl

@[simp]
theorem genTribonacci_two (V₀ V₁ V₂ r s t : ℝ) :
    genTribonacci V₀ V₁ V₂ r s t 2 = V₂ := by
  unfold genTribonacci; rfl

theorem genTribonacci_add_three (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacci V₀ V₁ V₂ r s t (n + 3) =
      r * genTribonacci V₀ V₁ V₂ r s t (n + 2) +
        s * genTribonacci V₀ V₁ V₂ r s t (n + 1) +
        t * genTribonacci V₀ V₁ V₂ r s t n := by
  conv_lhs => unfold genTribonacci

/-- Classic Tribonacci sequence $V_n(0, 1, 1; 1, 1, 1)$ used in the paper (`main.tex:218`). -/
def tribonacciSeq : ℕ → ℝ :=
  genTribonacci 0 1 1 1 1 1

theorem tribonacciSeq_def (n : ℕ) :
    tribonacciSeq n = genTribonacci 0 1 1 1 1 1 n := by
  unfold tribonacciSeq; rfl

@[simp] theorem tribonacciSeq_zero : tribonacciSeq 0 = 0 := by simp [tribonacciSeq_def]
@[simp] theorem tribonacciSeq_one : tribonacciSeq 1 = 1 := by simp [tribonacciSeq_def]
@[simp] theorem tribonacciSeq_two : tribonacciSeq 2 = 1 := by simp [tribonacciSeq_def]
@[simp] theorem tribonacciSeq_three : tribonacciSeq 3 = 2 := by
  rw [tribonacciSeq_def, genTribonacci_add_three]; norm_num
@[simp] theorem tribonacciSeq_four : tribonacciSeq 4 = 4 := by
  rw [tribonacciSeq_def, genTribonacci_add_three, ← tribonacciSeq_def, ← tribonacciSeq_def,
    ← tribonacciSeq_def]
  simp; norm_num
@[simp] theorem tribonacciSeq_five : tribonacciSeq 5 = 7 := by
  rw [tribonacciSeq_def, genTribonacci_add_three, ← tribonacciSeq_def, ← tribonacciSeq_def,
    ← tribonacciSeq_def]
  simp; norm_num

/-- The $n$-th generalized Tribonacci quaternion
$Q_{v,n} = V_n + V_{n+1}\mathrm{e}_1 + V_{n+2}\mathrm{e}_2 + V_{n+3}\mathrm{e}_3$
(`main.tex:106`). -/
def genTribonacciQuat (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Quaternion ℝ :=
  ⟨genTribonacci V₀ V₁ V₂ r s t n, genTribonacci V₀ V₁ V₂ r s t (n + 1),
    genTribonacci V₀ V₁ V₂ r s t (n + 2), genTribonacci V₀ V₁ V₂ r s t (n + 3)⟩

@[simp]
theorem genTribonacciQuat_re (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    (genTribonacciQuat V₀ V₁ V₂ r s t n).re = genTribonacci V₀ V₁ V₂ r s t n := by
  unfold genTribonacciQuat; rfl

@[simp]
theorem genTribonacciQuat_imI (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    (genTribonacciQuat V₀ V₁ V₂ r s t n).imI = genTribonacci V₀ V₁ V₂ r s t (n + 1) := by
  unfold genTribonacciQuat; rfl

@[simp]
theorem genTribonacciQuat_imJ (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    (genTribonacciQuat V₀ V₁ V₂ r s t n).imJ = genTribonacci V₀ V₁ V₂ r s t (n + 2) := by
  unfold genTribonacciQuat; rfl

@[simp]
theorem genTribonacciQuat_imK (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    (genTribonacciQuat V₀ V₁ V₂ r s t n).imK = genTribonacci V₀ V₁ V₂ r s t (n + 3) := by
  unfold genTribonacciQuat; rfl

/-- Third-order linear recurrence for generalized Tribonacci quaternions (`eq:6`). -/
theorem genTribonacciQuat_add_three (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciQuat V₀ V₁ V₂ r s t (n + 3) =
      r • genTribonacciQuat V₀ V₁ V₂ r s t (n + 2) +
        s • genTribonacciQuat V₀ V₁ V₂ r s t (n + 1) +
        t • genTribonacciQuat V₀ V₁ V₂ r s t n := by
  ext <;> simp [genTribonacci_add_three]

/-- The $n$-th generalized Tribonacci spinor $\mathrm{A}_{v,n} = \sigma(Q_{v,n}) =
[V_{n+3} + i V_n, V_{n+1} + i V_{n+2}]^T$ (`eq:tri`). -/
def genTribonacciSpinor (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) : Spinor :=
  vivarelliMap (genTribonacciQuat V₀ V₁ V₂ r s t n)

@[simp]
theorem genTribonacciSpinor_zero_coord (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinor V₀ V₁ V₂ r s t n 0 =
      (genTribonacci V₀ V₁ V₂ r s t (n + 3) : ℂ) +
        I * (genTribonacci V₀ V₁ V₂ r s t n : ℂ) := by
  unfold genTribonacciSpinor; simp

@[simp]
theorem genTribonacciSpinor_one_coord (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinor V₀ V₁ V₂ r s t n 1 =
      (genTribonacci V₀ V₁ V₂ r s t (n + 1) : ℂ) +
        I * (genTribonacci V₀ V₁ V₂ r s t (n + 2) : ℂ) := by
  unfold genTribonacciSpinor; simp

/-- Third-order linear recurrence for generalized Tribonacci spinors (`eq:8`). -/
theorem genTribonacciSpinor_add_three (V₀ V₁ V₂ r s t : ℝ) (n : ℕ) :
    genTribonacciSpinor V₀ V₁ V₂ r s t (n + 3) =
      r • genTribonacciSpinor V₀ V₁ V₂ r s t (n + 2) +
        s • genTribonacciSpinor V₀ V₁ V₂ r s t (n + 1) +
        t • genTribonacciSpinor V₀ V₁ V₂ r s t n := by
  unfold genTribonacciSpinor
  rw [genTribonacciQuat_add_three, map_add, map_add, map_smul, map_smul, map_smul]

/-- Classic Tribonacci quaternion $Q_n$ (`V_0 = 0, V_1 = 1, V_2 = 1, r = s = t = 1`). -/
def tribonacciQuat (n : ℕ) : Quaternion ℝ :=
  genTribonacciQuat 0 1 1 1 1 1 n

theorem tribonacciQuat_def (n : ℕ) : tribonacciQuat n = genTribonacciQuat 0 1 1 1 1 1 n := by
  unfold tribonacciQuat; rfl

/-- Classic Tribonacci spinor $\mathrm{T}_n = \mathrm{A}_{v,n}$ with $V_n = V_n(0, 1, 1; 1, 1, 1)$
(`main.tex:218`). -/
def tribonacciSpinor (n : ℕ) : Spinor :=
  genTribonacciSpinor 0 1 1 1 1 1 n

theorem tribonacciSpinor_def (n : ℕ) :
    tribonacciSpinor n = genTribonacciSpinor 0 1 1 1 1 1 n := by
  unfold tribonacciSpinor; rfl

end

end Papers.arxiv_2404_11620
