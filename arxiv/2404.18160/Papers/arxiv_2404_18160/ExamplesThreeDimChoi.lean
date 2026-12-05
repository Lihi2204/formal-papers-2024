module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.ExamplesThreeDim

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Choi's $3 \otimes 3$ PPT-Entangled State and $(U_3 \otimes U_3)$-Entangled State

Formalization of the second part of Section 7 Item 3 (`\label{sec6}`, lines 955–1012) of Bag,
Rohilla, and Trivedi, *Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Choi's $3 \otimes 3$ PPT-entangled state $C$ (`choiEntangledMatrix`, lines 955–982)**:
   - $C$ is a quantum state ($C \ge 0$ and $\mathrm{Tr}(C) = 1$,
     `isQuantumState_choiEntangledMatrix`).
   - $C$ has positive partial transpose ($C^{\tau} \ge 0$,
     `partialTransposeLeft_choiEntangledMatrix`).
   - $C$ is genuinely entangled (`isEntangled_choiEntangledMatrix`, proved via Choi's biquadratic
     sum-of-squares entanglement witness).
2. **Bound-entangled $(U_3 \otimes U_3)$-state $A_{\mathrm{ent}} = (U_3 \otimes U_3) C$
   (`u3EntangledState`, lines 983–1012)**:
   - Explicit $9 \times 9$ matrix formulas for $U_3 \otimes U_3$ (`unitaryKron_u3_eq`) and
     $A_{\mathrm{ent}}$ (`u3EntangledState_eq`).
   - $A_{\mathrm{ent}}$ is a quantum $(U_3 \otimes U_3)$-state
     (`isQuantumUState_u3EntangledState`) that is $(U_3 \otimes U_3)$-PPT
     (`isUPPTState_u3EntangledState`) yet $(U_3 \otimes U_3)$-entangled
     (`isUEntangled_u3EntangledState`).

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.choiEntangledMatrix`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumState_choiEntangledMatrix`,
  `Papers.«arxiv-2404.18160».Mat.partialTransposeLeft_choiEntangledMatrix`,
  `Papers.«arxiv-2404.18160».Mat.isEntangled_choiEntangledMatrix`.
- `Papers.«arxiv-2404.18160».Mat.unitaryKron_u3_eq`,
  `Papers.«arxiv-2404.18160».Mat.u3EntangledState`,
  `Papers.«arxiv-2404.18160».Mat.u3EntangledState_eq`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_u3EntangledState`,
  `Papers.«arxiv-2404.18160».Mat.isUPPTState_u3EntangledState`,
  `Papers.«arxiv-2404.18160».Mat.isUEntangled_u3EntangledState`.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Section 7 Item 3 ($3 \otimes 3$ Choi bound-entangled example, lines 955–1012):
  `choiEntangledMatrix`, `isQuantumState_choiEntangledMatrix`,
  `partialTransposeLeft_choiEntangledMatrix`, `isEntangled_choiEntangledMatrix`,
  `unitaryKron_u3_eq`, `u3EntangledState`, `u3EntangledState_eq`,
  `isQuantumUState_u3EntangledState`, `isUPPTState_u3EntangledState`,
  `isUEntangled_u3EntangledState`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

section ExampleU3Choi

private lemma sum_fin3_prod (f : Fin 3 × Fin 3 → ℂ) :
    ∑ p : Fin 3 × Fin 3, f p =
      f (0, 0) + f (0, 1) + f (0, 2) + f (1, 0) + f (1, 1) + f (1, 2) +
        f (2, 0) + f (2, 1) + f (2, 2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

private def fin3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2

@[simp]
private lemma fin3_zero {α : Type*} (a0 a1 a2 : α) : fin3 a0 a1 a2 0 = a0 := rfl

@[simp]
private lemma fin3_one {α : Type*} (a0 a1 a2 : α) : fin3 a0 a1 a2 1 = a1 := rfl

@[simp]
private lemma fin3_two {α : Type*} (a0 a1 a2 : α) : fin3 a0 a1 a2 2 = a2 := rfl

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private def choiRaw (p q : Fin 3 × Fin 3) : ℂ :=
  ((2 / 21 : ℝ) : ℂ) *
    fin3
      (fin3
        (fin3 (fin3 1 0 0) (fin3 0 1 0) (fin3 0 0 1))
        (fin3 (fin3 0 2 0) (fin3 1 0 0) (fin3 0 0 0))
        (fin3 (fin3 0 0 ((1 / 2 : ℝ) : ℂ)) (fin3 0 0 0) (fin3 1 0 0)))
      (fin3
        (fin3 (fin3 0 1 0) (fin3 ((1 / 2 : ℝ) : ℂ) 0 0) (fin3 0 0 0))
        (fin3 (fin3 1 0 0) (fin3 0 1 0) (fin3 0 0 1))
        (fin3 (fin3 0 0 0) (fin3 0 0 2) (fin3 0 1 0)))
      (fin3
        (fin3 (fin3 0 0 1) (fin3 0 0 0) (fin3 2 0 0))
        (fin3 (fin3 0 0 0) (fin3 0 0 1) (fin3 0 ((1 / 2 : ℝ) : ℂ) 0))
        (fin3 (fin3 1 0 0) (fin3 0 1 0) (fin3 0 0 1)))
      p.1 p.2 q.1 q.2

/-- Choi's $3 \otimes 3$ PPT-entangled state $C$ (lines 971–981). -/
def choiEntangledMatrix : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of choiRaw)

private lemma choiEntangledMatrix_eq_raw (p q : Fin 3 × Fin 3) :
    choiEntangledMatrix p q = choiRaw p q :=
  rfl

/-- Entrywise evaluation of `choiEntangledMatrix`. -/
@[simp, grind =]
theorem choiEntangledMatrix_apply (p q : Fin 3 × Fin 3) :
    choiEntangledMatrix p q =
      ((2 / 21 : ℝ) : ℂ) *
        match p.1, p.2, q.1, q.2 with
        | 0, 0, 0, 0 => (1 : ℂ) | 0, 0, 1, 1 => 1 | 0, 0, 2, 2 => 1
        | 0, 1, 0, 1 => 2 | 0, 1, 1, 0 => 1
        | 0, 2, 0, 2 => ((1 / 2 : ℝ) : ℂ) | 0, 2, 2, 0 => 1
        | 1, 0, 0, 1 => 1 | 1, 0, 1, 0 => ((1 / 2 : ℝ) : ℂ)
        | 1, 1, 0, 0 => 1 | 1, 1, 1, 1 => 1 | 1, 1, 2, 2 => 1
        | 1, 2, 1, 2 => 2 | 1, 2, 2, 1 => 1
        | 2, 0, 0, 2 => 1 | 2, 0, 2, 0 => 2
        | 2, 1, 1, 2 => 1 | 2, 1, 2, 1 => ((1 / 2 : ℝ) : ℂ)
        | 2, 2, 0, 0 => 1 | 2, 2, 1, 1 => 1 | 2, 2, 2, 2 => 1
        | _, _, _, _ => 0 := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    induction q1 using fin3_cases <;> induction q2 using fin3_cases <;> rfl

private lemma choiEntangledMatrix_mulVec (x : Fin 3 × Fin 3 → ℂ) (p : Fin 3 × Fin 3) :
    (CStarMatrix.ofMatrix.symm choiEntangledMatrix).mulVec x p =
      ((2 / 21 : ℝ) : ℂ) *
        match p.1, p.2 with
        | 0, 0 => x (0, 0) + x (1, 1) + x (2, 2)
        | 0, 1 => 2 * x (0, 1) + x (1, 0)
        | 0, 2 => ((1 / 2 : ℝ) : ℂ) * x (0, 2) + x (2, 0)
        | 1, 0 => x (0, 1) + ((1 / 2 : ℝ) : ℂ) * x (1, 0)
        | 1, 1 => x (0, 0) + x (1, 1) + x (2, 2)
        | 1, 2 => 2 * x (1, 2) + x (2, 1)
        | 2, 0 => x (0, 2) + 2 * x (2, 0)
        | 2, 1 => x (1, 2) + ((1 / 2 : ℝ) : ℂ) * x (2, 1)
        | 2, 2 => x (0, 0) + x (1, 1) + x (2, 2) := by
  rcases p with ⟨p1, p2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    (simp only [Matrix.mulVec, dotProduct, sum_fin3_prod, CStarMatrix.ofMatrix_symm_apply,
      choiEntangledMatrix_eq_raw, choiRaw, fin3_zero, fin3_one, fin3_two];
     ring)

private lemma partialTransposeLeft_choiEntangledMatrix_mulVec (x : Fin 3 × Fin 3 → ℂ)
    (p : Fin 3 × Fin 3) :
    (CStarMatrix.ofMatrix.symm (partialTransposeLeft choiEntangledMatrix)).mulVec x p =
      ((2 / 21 : ℝ) : ℂ) *
        match p.1, p.2 with
        | 0, 0 => x (0, 0) + x (1, 1) + x (2, 2)
        | 0, 1 => 2 * x (0, 1) + x (1, 0)
        | 0, 2 => ((1 / 2 : ℝ) : ℂ) * x (0, 2) + x (2, 0)
        | 1, 0 => x (0, 1) + ((1 / 2 : ℝ) : ℂ) * x (1, 0)
        | 1, 1 => x (0, 0) + x (1, 1) + x (2, 2)
        | 1, 2 => 2 * x (1, 2) + x (2, 1)
        | 2, 0 => x (0, 2) + 2 * x (2, 0)
        | 2, 1 => x (1, 2) + ((1 / 2 : ℝ) : ℂ) * x (2, 1)
        | 2, 2 => x (0, 0) + x (1, 1) + x (2, 2) := by
  rcases p with ⟨p1, p2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    (simp only [Matrix.mulVec, dotProduct, sum_fin3_prod, CStarMatrix.ofMatrix_symm_apply,
      partialTransposeLeft_apply, choiEntangledMatrix_eq_raw, choiRaw,
      fin3_zero, fin3_one, fin3_two];
     ring)

private lemma choiEntangledMatrix_isHermitian :
    (CStarMatrix.ofMatrix.symm choiEntangledMatrix).IsHermitian := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  induction i1 using fin3_cases <;> induction i2 using fin3_cases <;>
    induction j1 using fin3_cases <;> induction j2 using fin3_cases <;>
    simp only [Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
      choiEntangledMatrix_eq_raw, choiRaw, fin3_zero, fin3_one, fin3_two,
      Complex.star_def, map_mul, Complex.conj_ofReal, map_zero, map_one, map_ofNat]

/-- Choi's matrix $C$ is a quantum state ($C \ge 0$ and $\mathrm{Tr}(C) = 1$, lines 955–981). -/
theorem isQuantumState_choiEntangledMatrix : IsQuantumState choiEntangledMatrix := by
  rw [isQuantumState_iff, CStarMatrix.nonneg_iff_posSemidef,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨choiEntangledMatrix_isHermitian, ?_⟩, ?_⟩
  · intro x
    have hid : star x ⬝ᵥ (CStarMatrix.ofMatrix.symm choiEntangledMatrix).mulVec x =
        ((2 / 21 : ℝ) : ℂ) *
          ((x (0, 0) + x (1, 1) + x (2, 2)) * star (x (0, 0) + x (1, 1) + x (2, 2)) +
           ((1 / 2 : ℝ) : ℂ) * ((2 * x (0, 1) + x (1, 0)) * star (2 * x (0, 1) + x (1, 0)) +
             (2 * x (1, 2) + x (2, 1)) * star (2 * x (1, 2) + x (2, 1)) +
             (2 * x (2, 0) + x (0, 2)) * star (2 * x (2, 0) + x (0, 2)))) := by
      rw [dotProduct, sum_fin3_prod]
      simp only [choiEntangledMatrix_mulVec, Pi.star_apply, star_add, star_mul,
        Complex.star_def, map_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
      ring
    rw [hid]
    have hns : ∀ z : ℂ, (0 : ℂ) ≤ z * star z := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩
    have hc1 : (0 : ℂ) ≤ ((2 / 21 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    have hc2 : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    exact mul_nonneg hc1 (add_nonneg (hns _) (mul_nonneg hc2
      (add_nonneg (add_nonneg (hns _) (hns _)) (hns _))))
  · rw [cstarTrace_def, sum_fin3_prod]
    simp only [choiEntangledMatrix_eq_raw, choiRaw, fin3_zero, fin3_one, fin3_two]
    norm_num

/-- Choi's matrix $C$ has positive partial transpose ($C^{\tau} \ge 0$, line 955). -/
theorem partialTransposeLeft_choiEntangledMatrix :
    0 ≤ partialTransposeLeft choiEntangledMatrix := by
  rw [CStarMatrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    have hherm := congrArg (fun M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ ↦
      M (j1, i2) (i1, j2)) choiEntangledMatrix_isHermitian
    simpa only [Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
      partialTransposeLeft_apply] using hherm
  · intro x
    have hid : star x ⬝ᵥ
        (CStarMatrix.ofMatrix.symm (partialTransposeLeft choiEntangledMatrix)).mulVec x =
        ((2 / 21 : ℝ) : ℂ) *
          ((x (0, 0) + x (1, 1) + x (2, 2)) * star (x (0, 0) + x (1, 1) + x (2, 2)) +
           ((1 / 2 : ℝ) : ℂ) * ((2 * x (0, 1) + x (1, 0)) * star (2 * x (0, 1) + x (1, 0)) +
             (2 * x (1, 2) + x (2, 1)) * star (2 * x (1, 2) + x (2, 1)) +
             (2 * x (2, 0) + x (0, 2)) * star (2 * x (2, 0) + x (0, 2)))) := by
      rw [dotProduct, sum_fin3_prod]
      simp only [partialTransposeLeft_choiEntangledMatrix_mulVec, Pi.star_apply,
        star_add, star_mul, Complex.star_def, map_ofNat, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_one]
      ring
    rw [hid]
    have hns : ∀ z : ℂ, (0 : ℂ) ≤ z * star z := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj]
      exact Complex.nonneg_iff.mpr ⟨by simp [Complex.normSq_nonneg], by simp⟩
    have hc1 : (0 : ℂ) ≤ ((2 / 21 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    have hc2 : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    exact mul_nonneg hc1 (add_nonneg (hns _) (mul_nonneg hc2
      (add_nonneg (add_nonneg (hns _) (hns _)) (hns _))))

private def witnessRaw (p q : Fin 3 × Fin 3) : ℂ :=
  fin3
    (fin3
      (fin3 (fin3 1 0 0) (fin3 0 (-1) 0) (fin3 0 0 (-1)))
      (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 0 0 0))
      (fin3 (fin3 0 0 1) (fin3 0 0 0) (fin3 0 0 0)))
    (fin3
      (fin3 (fin3 0 0 0) (fin3 1 0 0) (fin3 0 0 0))
      (fin3 (fin3 (-1) 0 0) (fin3 0 1 0) (fin3 0 0 (-1)))
      (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 0 0 0)))
    (fin3
      (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 0 0 0))
      (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 0 1 0))
      (fin3 (fin3 (-1) 0 0) (fin3 0 (-1) 0) (fin3 0 0 1)))
    p.1 p.2 q.1 q.2

private def choiEntanglementWitness : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of witnessRaw)

private lemma cstarTrace_choiEntanglementWitness_mul
    (M : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    cstarTrace (choiEntanglementWitness * M) =
      M (0, 0) (0, 0) + M (1, 1) (1, 1) + M (2, 2) (2, 2) +
        M (0, 2) (0, 2) + M (1, 0) (1, 0) + M (2, 1) (2, 1) -
        (M (1, 1) (0, 0) + M (0, 0) (1, 1)) -
        (M (2, 2) (1, 1) + M (1, 1) (2, 2)) -
        (M (2, 2) (0, 0) + M (0, 0) (2, 2)) := by
  have hrow : ∀ p : Fin 3 × Fin 3, (choiEntanglementWitness * M) p p =
      match p.1, p.2 with
      | 0, 0 => M (0, 0) (0, 0) - M (1, 1) (0, 0) - M (2, 2) (0, 0)
      | 0, 1 => 0
      | 0, 2 => M (0, 2) (0, 2)
      | 1, 0 => M (1, 0) (1, 0)
      | 1, 1 => -M (0, 0) (1, 1) + M (1, 1) (1, 1) - M (2, 2) (1, 1)
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => M (2, 1) (2, 1)
      | 2, 2 => -M (0, 0) (2, 2) - M (1, 1) (2, 2) + M (2, 2) (2, 2) := fun p ↦ by
    rcases p with ⟨p1, p2⟩
    induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
      (simp only [CStarMatrix.mul_apply, sum_fin3_prod, choiEntanglementWitness,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply, witnessRaw,
        fin3_zero, fin3_one, fin3_two];
       ring)
  rw [cstarTrace_def, sum_fin3_prod]
  simp only [hrow]
  ring

private lemma am_gm_three_nonneg {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    3 * p * q * r ≤ p ^ 2 * r + p * q ^ 2 + q * r ^ 2 := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity
  let a := p ^ 2 * r / (p * q * r)
  let b := p * q ^ 2 / (p * q * r)
  let c := q * r ^ 2 / (p * q * r)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have habc : a * b * c = 1 := by
    dsimp [a, b, c]
    field_simp [hp_pos.ne', hq_pos.ne', hr_pos.ne']
  have hlog : Real.log a + Real.log b + Real.log c = 0 := by
    rw [← Real.log_mul ha_pos.ne' hb_pos.ne', ← Real.log_mul (mul_pos ha_pos hb_pos).ne' hc_pos.ne',
      habc, Real.log_one]
  have h1 := Real.log_le_sub_one_of_pos ha_pos
  have h2 := Real.log_le_sub_one_of_pos hb_pos
  have h3 := Real.log_le_sub_one_of_pos hc_pos
  have hsum : 3 ≤ a + b + c := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_pos (mul_pos hp_pos hq_pos) hr_pos).le
  dsimp [a, b, c] at hmul
  have hrew : (p * q * r) * (p ^ 2 * r / (p * q * r) + p * q ^ 2 / (p * q * r) +
      q * r ^ 2 / (p * q * r)) = p ^ 2 * r + p * q ^ 2 + q * r ^ 2 := by
    field_simp [hp_pos.ne', hq_pos.ne', hr_pos.ne']
  linarith

private lemma biquadratic_choi_real_nonneg (u0 u1 u2 v0 v1 v2 : ℝ) :
    0 ≤ u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2 + u2 ^ 2 * v2 ^ 2 +
      u0 ^ 2 * v2 ^ 2 + u1 ^ 2 * v0 ^ 2 + u2 ^ 2 * v1 ^ 2 -
      2 * (u0 * v0 * u1 * v1 + u1 * v1 * u2 * v2 + u2 * v2 * u0 * v0) := by
  let P := u0 ^ 2 * v0 ^ 2 + u1 ^ 2 * v1 ^ 2 + u2 ^ 2 * v2 ^ 2 +
    u0 ^ 2 * v2 ^ 2 + u1 ^ 2 * v0 ^ 2 + u2 ^ 2 * v1 ^ 2 -
    2 * (u0 * v0 * u1 * v1 + u1 * v1 * u2 * v2 + u2 * v2 * u0 * v0)
  let A := u0 ^ 2 + u1 ^ 2
  let B := u1 ^ 4 + u1 ^ 2 * u2 ^ 2 + u0 ^ 2 * u2 ^ 2
  let D := 2 * u0 ^ 2 * u1 * u2 + u1 ^ 3 * u2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hu0 : u0 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    have hu1 : u1 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1]
    change 0 ≤ P
    dsimp [P]
    rw [hu0, hu1]
    nlinarith [sq_nonneg u2, sq_nonneg v1, sq_nonneg v2]
  rcases eq_or_lt_of_le hB with hB0 | hB_pos
  · have hu1_4 : u1 ^ 4 ≤ 0 := by
      dsimp [B] at hB0
      have h12 : 0 ≤ u1 ^ 2 * u2 ^ 2 := mul_nonneg (sq_nonneg u1) (sq_nonneg u2)
      have h02 : 0 ≤ u0 ^ 2 * u2 ^ 2 := mul_nonneg (sq_nonneg u0) (sq_nonneg u2)
      linarith
    have hu1_sq : u1 ^ 2 = 0 := by
      have : (u1 ^ 2) ^ 2 ≤ 0 := by linarith [show (u1 ^ 2) ^ 2 = u1 ^ 4 by ring]
      exact le_antisymm (by nlinarith [sq_nonneg (u1 ^ 2)]) (sq_nonneg u1)
    have hu1 : u1 = 0 := sq_eq_zero_iff.mp hu1_sq
    have hu0_ne : u0 ≠ 0 := by
      intro h0
      dsimp [A] at hA_pos
      rw [h0, hu1] at hA_pos
      linarith
    have hu2 : u2 = 0 := by
      have h02 : u0 ^ 2 * u2 ^ 2 ≤ 0 := by
        dsimp [B] at hB0
        rw [hu1] at hB0
        linarith
      have hsq : (u0 * u2) ^ 2 ≤ 0 := by linarith [show (u0 * u2) ^ 2 = u0 ^ 2 * u2 ^ 2 by ring]
      have h0 : u0 * u2 = 0 := le_antisymm (by nlinarith [sq_nonneg (u0 * u2)])
        (by nlinarith [sq_nonneg (u0 * u2)])
      exact (mul_eq_zero.mp h0).resolve_left hu0_ne
    change 0 ≤ P
    dsimp [P]
    rw [hu1, hu2]
    nlinarith [sq_nonneg u0, sq_nonneg v0, sq_nonneg v2]
  have ham : 3 * u0 ^ 2 * u1 ^ 2 * u2 ^ 2 ≤
      u0 ^ 4 * u2 ^ 2 + u0 ^ 2 * u1 ^ 4 + u1 ^ 2 * u2 ^ 4 := by
    have h := am_gm_three_nonneg (sq_nonneg u0) (sq_nonneg u1) (sq_nonneg u2)
    linarith
  have hid : A * B * P =
      B * (A * v0 - u0 * u1 * v1 - u0 * u2 * v2) ^ 2 +
      (B * v1 - D * v2) ^ 2 +
      A * (u0 ^ 4 * u2 ^ 2 + u0 ^ 2 * u1 ^ 4 + u1 ^ 2 * u2 ^ 4 -
        3 * u0 ^ 2 * u1 ^ 2 * u2 ^ 2) * v2 ^ 2 := by
    dsimp [P, A, B, D]
    ring
  have hrhs : 0 ≤ B * (A * v0 - u0 * u1 * v1 - u0 * u2 * v2) ^ 2 +
      (B * v1 - D * v2) ^ 2 +
      A * (u0 ^ 4 * u2 ^ 2 + u0 ^ 2 * u1 ^ 4 + u1 ^ 2 * u2 ^ 4 -
        3 * u0 ^ 2 * u1 ^ 2 * u2 ^ 2) * v2 ^ 2 := by
    refine add_nonneg (add_nonneg (mul_nonneg hB (sq_nonneg _)) (sq_nonneg _)) ?_
    exact mul_nonneg (mul_nonneg hA (by linarith)) (sq_nonneg _)
  rw [← hid] at hrhs
  exact nonneg_of_mul_nonneg_right hrhs (mul_pos hA_pos hB_pos)

private lemma cstarTrace_choiEntanglementWitness_mul_kron_nonneg
    (x y : Fin 3 → ℂ) :
    0 ≤ (cstarTrace (choiEntanglementWitness *
      kronCStar (CStarMatrix.ofMatrix (Matrix.vecMulVec x (star x)))
        (CStarMatrix.ofMatrix (Matrix.vecMulVec y (star y))))).re := by
  have htr :
      (cstarTrace (choiEntanglementWitness *
        kronCStar (CStarMatrix.ofMatrix (Matrix.vecMulVec x (star x)))
          (CStarMatrix.ofMatrix (Matrix.vecMulVec y (star y))))).re =
        ‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2 + ‖x 2‖ ^ 2 * ‖y 2‖ ^ 2 +
          ‖x 0‖ ^ 2 * ‖y 2‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 2‖ ^ 2 * ‖y 1‖ ^ 2 -
          2 * ((star (x 0) * star (y 0) * (x 1 * y 1)).re +
            (star (x 1) * star (y 1) * (x 2 * y 2)).re +
            (star (x 2) * star (y 2) * (x 0 * y 0)).re) := by
    have hns : ∀ a b : ℂ, (a * b * (star a * star b)).re = ‖a‖ ^ 2 * ‖b‖ ^ 2 := fun a b ↦ by
      have heq : a * b * (star a * star b) = (a * star a) * (b * star b) := by ring
      rw [heq, Complex.star_def, Complex.mul_conj, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    have hcross : ∀ a b c d : ℂ,
        (a * b * (star c * star d) + c * d * (star a * star b)).re =
          2 * (star a * star b * (c * d)).re := fun a b c d ↦ by
      have heq : a * b * (star c * star d) + c * d * (star a * star b) =
          (star a * star b * (c * d)) + star (star a * star b * (c * d)) := by
        simp only [star_mul, star_star]; ring
      rw [heq]
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hexp :
        cstarTrace (choiEntanglementWitness *
          kronCStar (CStarMatrix.ofMatrix (Matrix.vecMulVec x (star x)))
            (CStarMatrix.ofMatrix (Matrix.vecMulVec y (star y)))) =
          x 0 * y 0 * (star (x 0) * star (y 0)) + x 1 * y 1 * (star (x 1) * star (y 1)) +
            x 2 * y 2 * (star (x 2) * star (y 2)) + x 0 * y 2 * (star (x 0) * star (y 2)) +
            x 1 * y 0 * (star (x 1) * star (y 0)) + x 2 * y 1 * (star (x 2) * star (y 1)) -
            (x 0 * y 0 * (star (x 1) * star (y 1)) + x 1 * y 1 * (star (x 0) * star (y 0))) -
            (x 1 * y 1 * (star (x 2) * star (y 2)) + x 2 * y 2 * (star (x 1) * star (y 1))) -
            (x 2 * y 2 * (star (x 0) * star (y 0)) + x 0 * y 0 * (star (x 2) * star (y 2))) := by
      rw [cstarTrace_choiEntanglementWitness_mul]
      simp only [kronCStar_apply, CStarMatrix.ofMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      ring
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, hns, hcross]
    ring
  rw [htr]
  have hbnd :
      (star (x 0) * star (y 0) * (x 1 * y 1)).re +
        (star (x 1) * star (y 1) * (x 2 * y 2)).re +
        (star (x 2) * star (y 2) * (x 0 * y 0)).re ≤
      ‖x 0‖ * ‖y 0‖ * ‖x 1‖ * ‖y 1‖ +
        ‖x 1‖ * ‖y 1‖ * ‖x 2‖ * ‖y 2‖ +
        ‖x 2‖ * ‖y 2‖ * ‖x 0‖ * ‖y 0‖ := by
    have h1 : (star (x 0) * star (y 0) * (x 1 * y 1)).re ≤
        ‖x 0‖ * ‖y 0‖ * ‖x 1‖ * ‖y 1‖ := by
      calc (star (x 0) * star (y 0) * (x 1 * y 1)).re ≤
          ‖star (x 0) * star (y 0) * (x 1 * y 1)‖ := Complex.re_le_norm _
        _ = ‖x 0‖ * ‖y 0‖ * ‖x 1‖ * ‖y 1‖ := by simp; ring
    have h2 : (star (x 1) * star (y 1) * (x 2 * y 2)).re ≤
        ‖x 1‖ * ‖y 1‖ * ‖x 2‖ * ‖y 2‖ := by
      calc (star (x 1) * star (y 1) * (x 2 * y 2)).re ≤
          ‖star (x 1) * star (y 1) * (x 2 * y 2)‖ := Complex.re_le_norm _
        _ = ‖x 1‖ * ‖y 1‖ * ‖x 2‖ * ‖y 2‖ := by simp; ring
    have h3 : (star (x 2) * star (y 2) * (x 0 * y 0)).re ≤
        ‖x 2‖ * ‖y 2‖ * ‖x 0‖ * ‖y 0‖ := by
      calc (star (x 2) * star (y 2) * (x 0 * y 0)).re ≤
          ‖star (x 2) * star (y 2) * (x 0 * y 0)‖ := Complex.re_le_norm _
        _ = ‖x 2‖ * ‖y 2‖ * ‖x 0‖ * ‖y 0‖ := by simp; ring
    linarith
  have hreal := biquadratic_choi_real_nonneg ‖x 0‖ ‖x 1‖ ‖x 2‖ ‖y 0‖ ‖y 1‖ ‖y 2‖
  linarith

private lemma cstarTrace_choiEntanglementWitness_mul_nonneg_of_nonneg
    {A B : CStarMatrix (Fin 3) (Fin 3) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (cstarTrace (choiEntanglementWitness * kronCStar A B)).re := by
  obtain ⟨RA, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨RB, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  have hdecomp : ∀ (R : CStarMatrix (Fin 3) (Fin 3) ℂ),
      star R * R = ∑ i : Fin 3,
        CStarMatrix.ofMatrix (Matrix.vecMulVec (fun j ↦ star (R i j)) (fun j ↦ R i j)) := by
    intro R
    ext a b
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.sum_apply,
      Matrix.vecMulVec_apply]
  rw [hdecomp RA, hdecomp RB]
  have hkron :
      kronCStar
          (∑ i : Fin 3,
            CStarMatrix.ofMatrix (Matrix.vecMulVec (fun j ↦ star (RA i j)) (fun j ↦ RA i j)))
          (∑ k : Fin 3,
            CStarMatrix.ofMatrix (Matrix.vecMulVec (fun l ↦ star (RB k l)) (fun l ↦ RB k l))) =
        ∑ i : Fin 3, ∑ k : Fin 3,
          kronCStar
            (CStarMatrix.ofMatrix (Matrix.vecMulVec (fun j ↦ star (RA i j)) (fun j ↦ RA i j)))
            (CStarMatrix.ofMatrix (Matrix.vecMulVec (fun l ↦ star (RB k l)) (fun l ↦ RB k l))) := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [kronCStar_apply, CStarMatrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hkron, Finset.mul_sum, cstarTrace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.mul_sum, cstarTrace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hst : ∀ (R : CStarMatrix (Fin 3) (Fin 3) ℂ) (i : Fin 3),
      (fun j ↦ R i j) = star (fun j ↦ star (R i j)) := fun R i ↦ by
    ext j; simp
  have h := cstarTrace_choiEntanglementWitness_mul_kron_nonneg
    (fun j ↦ star (RA i j)) (fun l ↦ star (RB k l))
  simpa only [← hst] using h

/-- Choi's $3 \otimes 3$ state $C$ is entangled (`¬ IsSeparable choiEntangledMatrix`, line 955). -/
theorem isEntangled_choiEntangledMatrix : IsEntangled choiEntangledMatrix := by
  rw [isEntangled_iff, isSeparable_iff]
  rintro ⟨l, p, ρ_A, ρ_B, hp, _, hA, hB, heq⟩
  have hnonneg : 0 ≤ (cstarTrace (choiEntanglementWitness * choiEntangledMatrix)).re := by
    rw [heq, Finset.mul_sum, cstarTrace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_smul_comm, cstarTrace_smul, Complex.re_ofReal_mul]
    exact mul_nonneg (hp i) (cstarTrace_choiEntanglementWitness_mul_nonneg_of_nonneg (hA i) (hB i))
  have hval : (cstarTrace (choiEntanglementWitness * choiEntangledMatrix)).re = -(1 / 7 : ℝ) := by
    have htr : cstarTrace (choiEntanglementWitness * choiEntangledMatrix) =
        -(((1 / 7 : ℝ) : ℂ)) := by
      rw [cstarTrace_choiEntanglementWitness_mul]
      simp only [choiEntangledMatrix_eq_raw, choiRaw, fin3_zero, fin3_one, fin3_two]
      norm_num
    rw [htr, Complex.neg_re, Complex.ofReal_re]
  linarith

private def unitaryU3Raw (i j : Fin 3) : ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
    fin3
      (fin3 (1 : ℂ) (-1) 0)
      (fin3 (1 : ℂ) 1 0)
      (fin3 (0 : ℂ) 0 ((Real.sqrt 2 : ℝ) : ℂ))
      i j

private lemma unitaryU3_eq_raw (i j : Fin 3) :
    (unitaryU3 : CStarMatrix (Fin 3) (Fin 3) ℂ) i j = unitaryU3Raw i j := by
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp only [unitaryU3_apply, unitaryU3Raw, fin3_zero, fin3_one, fin3_two]

private def unitaryKronU3Raw (p q : Fin 3 × Fin 3) : ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) *
    fin3
      (fin3
        (fin3 (fin3 (1 : ℂ) (-1) 0) (fin3 (-1) 1 0) (fin3 0 0 0))
        (fin3 (fin3 (1 : ℂ) 1 0) (fin3 (-1) (-1) 0) (fin3 0 0 0))
        (fin3 (fin3 0 0 ((Real.sqrt 2 : ℝ) : ℂ)) (fin3 0 0 (-((Real.sqrt 2 : ℝ) : ℂ)))
          (fin3 0 0 0)))
      (fin3
        (fin3 (fin3 (1 : ℂ) (-1) 0) (fin3 1 (-1) 0) (fin3 0 0 0))
        (fin3 (fin3 (1 : ℂ) 1 0) (fin3 1 1 0) (fin3 0 0 0))
        (fin3 (fin3 0 0 ((Real.sqrt 2 : ℝ) : ℂ)) (fin3 0 0 ((Real.sqrt 2 : ℝ) : ℂ))
          (fin3 0 0 0)))
      (fin3
        (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 ((Real.sqrt 2 : ℝ) : ℂ) (-((Real.sqrt 2 : ℝ) : ℂ)) 0))
        (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 ((Real.sqrt 2 : ℝ) : ℂ) ((Real.sqrt 2 : ℝ) : ℂ) 0))
        (fin3 (fin3 0 0 0) (fin3 0 0 0) (fin3 0 0 2)))
      p.1 p.2 q.1 q.2

private lemma unitaryKron_u3_eq_raw (p q : Fin 3 × Fin 3) :
    (unitaryKron unitaryU3 unitaryU3 : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      unitaryKronU3Raw p q := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_one : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have h_two : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    induction q1 using fin3_cases <;> induction q2 using fin3_cases <;>
    (simp only [coe_unitaryKron, kronCStar_apply, unitaryU3_eq_raw, unitaryU3Raw,
      unitaryKronU3Raw, fin3_zero, fin3_one, fin3_two, Complex.ofReal_ofNat];
     ring_nf;
     first | done | (simp only [hs, h_two]; first | done | ring))

/-- Explicit $9 \times 9$ matrix formula for $U_3 \otimes U_3$ (lines 984–996). -/
theorem unitaryKron_u3_eq (p q : Fin 3 × Fin 3) :
    (unitaryKron unitaryU3 unitaryU3 : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) p q =
      ((2 : ℝ)⁻¹ : ℂ) *
        match p.1.val, p.2.val, q.1.val, q.2.val with
        | 0, 0, 0, 0 => (1 : ℂ) | 0, 0, 0, 1 => -1 | 0, 0, 1, 0 => -1 | 0, 0, 1, 1 => 1
        | 0, 1, 0, 0 => 1 | 0, 1, 0, 1 => 1 | 0, 1, 1, 0 => -1 | 0, 1, 1, 1 => -1
        | 0, 2, 0, 2 => ((Real.sqrt 2 : ℝ) : ℂ) | 0, 2, 1, 2 => -((Real.sqrt 2 : ℝ) : ℂ)
        | 1, 0, 0, 0 => 1 | 1, 0, 0, 1 => -1 | 1, 0, 1, 0 => 1 | 1, 0, 1, 1 => -1
        | 1, 1, 0, 0 => 1 | 1, 1, 0, 1 => 1 | 1, 1, 1, 0 => 1 | 1, 1, 1, 1 => 1
        | 1, 2, 0, 2 => ((Real.sqrt 2 : ℝ) : ℂ) | 1, 2, 1, 2 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 0, 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ) | 2, 0, 2, 1 => -((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 1, 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ) | 2, 1, 2, 1 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 2, 2, 2 => 2
        | _, _, _, _ => 0 := by
  rw [unitaryKron_u3_eq_raw]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    induction q1 using fin3_cases <;> induction q2 using fin3_cases <;> rfl

/-- The $3 \otimes 3$ matrix $A_{\mathrm{ent}} = (U_3 \otimes U_3) C$ (lines 998–1010). -/
def u3EntangledState : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (unitaryKron unitaryU3 unitaryU3 : CStarMatrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) *
    choiEntangledMatrix

private def u3EntangledRaw (p q : Fin 3 × Fin 3) : ℂ :=
  ((21 : ℝ)⁻¹ : ℂ) *
    fin3
      (fin3
        (fin3 (fin3 (2 : ℂ) (-3) 0) (fin3 (-((3 / 2 : ℝ) : ℂ)) 2 0) (fin3 0 0 2))
        (fin3 (fin3 0 1 0) (fin3 ((1 / 2 : ℝ) : ℂ) 0 0) (fin3 0 0 0))
        (fin3 (fin3 0 0 ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) (fin3 0 0 (-2 * ((Real.sqrt 2 : ℝ) : ℂ)))
          (fin3 ((Real.sqrt 2 : ℝ) : ℂ) (-((Real.sqrt 2 : ℝ) : ℂ)) 0)))
      (fin3
        (fin3 (fin3 0 (-1) 0) (fin3 (-((1 / 2 : ℝ) : ℂ)) 0 0) (fin3 0 0 0))
        (fin3 (fin3 2 3 0) (fin3 ((3 / 2 : ℝ) : ℂ) 2 0) (fin3 0 0 2))
        (fin3 (fin3 0 0 ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) (fin3 0 0 (2 * ((Real.sqrt 2 : ℝ) : ℂ)))
          (fin3 ((Real.sqrt 2 : ℝ) : ℂ) ((Real.sqrt 2 : ℝ) : ℂ) 0)))
      (fin3
        (fin3 (fin3 0 0 ((Real.sqrt 2 : ℝ) : ℂ)) (fin3 0 0 (-((Real.sqrt 2 : ℝ) : ℂ)))
          (fin3 (2 * ((Real.sqrt 2 : ℝ) : ℂ)) (-((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) 0))
        (fin3 (fin3 0 0 ((Real.sqrt 2 : ℝ) : ℂ)) (fin3 0 0 ((Real.sqrt 2 : ℝ) : ℂ))
          (fin3 (2 * ((Real.sqrt 2 : ℝ) : ℂ)) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) 0))
        (fin3 (fin3 2 0 0) (fin3 0 2 0) (fin3 0 0 2)))
      p.1 p.2 q.1 q.2

private lemma u3EntangledState_eq_raw (p q : Fin 3 × Fin 3) :
    u3EntangledState p q = u3EntangledRaw p q := by
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_id : ((Real.sqrt 2 : ℝ) : ℂ) * (1 / 42 : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 / 21 : ℂ) := by
    have hr : Real.sqrt 2 * (1 / 42) = (Real.sqrt 2)⁻¹ * (1 / 21) := by
      field_simp [hs_ne]; norm_num [Real.sq_sqrt]
    have hc := congrArg Complex.ofReal hr
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using hc
  have hs_id_neg : ((Real.sqrt 2 : ℝ) : ℂ) * (-1 / 42 : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 / 21 : ℂ) := by
    linear_combination -1 * hs_id
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    induction q1 using fin3_cases <;> induction q2 using fin3_cases <;>
    (simp only [u3EntangledState, CStarMatrix.mul_apply, sum_fin3_prod, unitaryKron_u3_eq_raw,
      unitaryKronU3Raw, choiEntangledMatrix_eq_raw, choiRaw, u3EntangledRaw,
      fin3_zero, fin3_one, fin3_two, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one];
     ring_nf;
     first | done | simp only [hs_id, hs_id_neg])

/-- Explicit $9 \times 9$ matrix formula for $A_{\mathrm{ent}} = (U_3 \otimes U_3) C$
(lines 999–1010). -/
theorem u3EntangledState_eq (p q : Fin 3 × Fin 3) :
    u3EntangledState p q =
      ((21 : ℝ)⁻¹ : ℂ) *
        match p.1.val, p.2.val, q.1.val, q.2.val with
        | 0, 0, 0, 0 => (2 : ℂ) | 0, 0, 0, 1 => -3 | 0, 0, 1, 0 => -((3 / 2 : ℝ) : ℂ)
        | 0, 0, 1, 1 => 2 | 0, 0, 2, 2 => 2 | 0, 1, 0, 1 => 1 | 0, 1, 1, 0 => ((1 / 2 : ℝ) : ℂ)
        | 0, 2, 0, 2 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) | 0, 2, 1, 2 => -2 * ((Real.sqrt 2 : ℝ) : ℂ)
        | 0, 2, 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ) | 0, 2, 2, 1 => -((Real.sqrt 2 : ℝ) : ℂ)
        | 1, 0, 0, 1 => -1 | 1, 0, 1, 0 => -((1 / 2 : ℝ) : ℂ) | 1, 1, 0, 0 => 2 | 1, 1, 0, 1 => 3
        | 1, 1, 1, 0 => ((3 / 2 : ℝ) : ℂ) | 1, 1, 1, 1 => 2 | 1, 1, 2, 2 => 2
        | 1, 2, 0, 2 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) | 1, 2, 1, 2 => 2 * ((Real.sqrt 2 : ℝ) : ℂ)
        | 1, 2, 2, 0 => ((Real.sqrt 2 : ℝ) : ℂ) | 1, 2, 2, 1 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 0, 0, 2 => ((Real.sqrt 2 : ℝ) : ℂ) | 2, 0, 1, 2 => -((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 0, 2, 0 => 2 * ((Real.sqrt 2 : ℝ) : ℂ) | 2, 0, 2, 1 => -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        | 2, 1, 0, 2 => ((Real.sqrt 2 : ℝ) : ℂ) | 2, 1, 1, 2 => ((Real.sqrt 2 : ℝ) : ℂ)
        | 2, 1, 2, 0 => 2 * ((Real.sqrt 2 : ℝ) : ℂ) | 2, 1, 2, 1 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        | 2, 2, 0, 0 => 2 | 2, 2, 1, 1 => 2 | 2, 2, 2, 2 => 2
        | _, _, _, _ => 0 := by
  rw [u3EntangledState_eq_raw]
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  induction p1 using fin3_cases <;> induction p2 using fin3_cases <;>
    induction q1 using fin3_cases <;> induction q2 using fin3_cases <;> rfl

/-- $A_{\mathrm{ent}} = (U_3 \otimes U_3) C$ is a quantum $(U_3 \otimes U_3)$-state. -/
theorem isQuantumUState_u3EntangledState :
    IsQuantumUState (unitaryKron unitaryU3 unitaryU3) u3EntangledState := by
  rw [u3EntangledState, isQuantumUState_unitary_mul_iff]
  exact isQuantumState_choiEntangledMatrix

/-- $A_{\mathrm{ent}} = (U_3 \otimes U_3) C$ is $(U_3 \otimes U_3)$-PPT. -/
theorem isUPPTState_u3EntangledState :
    IsUPPTState unitaryU3 unitaryU3 u3EntangledState := by
  rw [u3EntangledState, isUPPTState_unitaryKron_mul_iff]
  exact partialTransposeLeft_choiEntangledMatrix

/-- $A_{\mathrm{ent}} = (U_3 \otimes U_3) C$ is $(U_3 \otimes U_3)$-entangled (line 1011). -/
theorem isUEntangled_u3EntangledState :
    IsUEntangled unitaryU3 unitaryU3 u3EntangledState := by
  rw [isUEntangled_iff, isUSeparable_iff_isSeparable_mul, u3EntangledState, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul, ← isEntangled_iff]
  exact isEntangled_choiEntangledMatrix

end ExampleU3Choi

end Mat

end Papers.arxiv_2404_18160
