module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.AlgebraHelpers
public import Papers.arxiv_2410_12251.ETSparseCore
import Papers.arxiv_2410_12251.PrelimsBounds
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebraic Core of Homogeneous $\mathrm{ETsparse}$ (Theorem 1(2))

This module formalizes the homogeneous polynomial construction and algebraic analysis of
Baraskar–Dewan–Saha–Sinha (`ETSparse_NPhard.tex` §3.4, §3.5.3–3.5.4, and `Appendix.tex` §C.11):

- **Variable layout & homogeneous polynomial**: `homIdxX0`, `homIdxY0`, `homIdxY`, `homIdxX`,
  `etHomQ1`, `etHomQ2`, `etHomQ3`, `etHomQ`, `etHomR`, `etHomCore`, `etHomPoly`, and homogeneity
  (`etHomPoly_isHomogeneous`, `etHomPoly_eq_X0_Y0_mul`).
- **Pivot variable rigidity (`Lemma 3.4` / §C.11)**: `HomPivotBound` and `etHom_x0_y0_fixed`,
  covering both characteristic `0` (via Claim 2.1, `polySparsity_ge_of_linearForm_pow_dvd`) and
  positive characteristic `p` (via Frobenius multiplicativity,
  `polySparsity_pow_prime_pow_mul_of_totalDegree_lt`).
- **Variable-degree separation (`Lemma 3.5`)**: `etHom_sparsity_sum_of_x0_y0_fixed`.
- **Forward direction (`Propositions 3.3 & 3.7`)**: `etHomFwdMatrix`, `etHomFwdMatrix_det`, and
  `etHom_fwd_sparsity_le`.
- **Variable-gadget analysis (`Lemmas 3.6 & 3.9`)**: `etHom_qi_sparsity_analysis` and
  `pairwise_distinct_of_linearSubst_homTriangular`.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial

/-! ### Variable indexing for homogeneous $\mathrm{ETsparse}$ -/

section HomVarIndexing

/-- Index of $x_0$ in `Fin (2 * n + 2)`. -/
@[expose] def homIdxX0 (n : ℕ) : Fin (2 * n + 2) := ⟨0, by omega⟩

/-- Index of $y_0$ in `Fin (2 * n + 2)`. -/
@[expose] def homIdxY0 (n : ℕ) : Fin (2 * n + 2) := ⟨1, by omega⟩

/-- Index of $y_i$ (`0 ≤ i < n`) in `Fin (2 * n + 2)`. -/
@[expose] def homIdxY (n : ℕ) (i : Fin n) : Fin (2 * n + 2) := ⟨2 * i.1 + 2, by omega⟩

/-- Index of $x_i$ (`0 ≤ i < n`) in `Fin (2 * n + 2)`. -/
@[expose] def homIdxX (n : ℕ) (i : Fin n) : Fin (2 * n + 2) := ⟨2 * i.1 + 3, by omega⟩

theorem homIdxX0_val (n : ℕ) : (homIdxX0 n).1 = 0 := rfl

theorem homIdxY0_val (n : ℕ) : (homIdxY0 n).1 = 1 := rfl

theorem homIdxY_val (n : ℕ) (i : Fin n) : (homIdxY n i).1 = 2 * i.1 + 2 := rfl

theorem homIdxX_val (n : ℕ) (i : Fin n) : (homIdxX n i).1 = 2 * i.1 + 3 := rfl

theorem homIdxX0_ne_homIdxY0 (n : ℕ) : homIdxX0 n ≠ homIdxY0 n := by
  intro h; have := congrArg Fin.val h; dsimp only [homIdxX0, homIdxY0] at this; omega

theorem homIdxX0_ne_homIdxY (n : ℕ) (i : Fin n) : homIdxX0 n ≠ homIdxY n i := by
  intro h; have := congrArg Fin.val h; dsimp only [homIdxX0, homIdxY] at this; omega

theorem homIdxX0_ne_homIdxX (n : ℕ) (i : Fin n) : homIdxX0 n ≠ homIdxX n i := by
  intro h; have := congrArg Fin.val h; dsimp only [homIdxX0, homIdxX] at this; omega

theorem homIdxY0_ne_homIdxY (n : ℕ) (i : Fin n) : homIdxY0 n ≠ homIdxY n i := by
  intro h; have := congrArg Fin.val h; dsimp only [homIdxY0, homIdxY] at this; omega

theorem homIdxY0_ne_homIdxX (n : ℕ) (i : Fin n) : homIdxY0 n ≠ homIdxX n i := by
  intro h; have := congrArg Fin.val h; dsimp only [homIdxY0, homIdxX] at this; omega

theorem homIdxY_ne_homIdxX (n : ℕ) (i j : Fin n) : homIdxY n i ≠ homIdxX n j := by
  intro h; have := congrArg Fin.val h; dsimp only [homIdxY, homIdxX] at this; omega

theorem homIdxY_injective (n : ℕ) : Function.Injective (homIdxY n) := by
  intro i j h
  have := congrArg Fin.val h; dsimp only [homIdxY] at this
  exact Fin.ext (by omega)

theorem homIdxX_injective (n : ℕ) : Function.Injective (homIdxX n) := by
  intro i j h
  have := congrArg Fin.val h; dsimp only [homIdxX] at this
  exact Fin.ext (by omega)

theorem homVarCases {n : ℕ} (v : Fin (2 * n + 2)) :
    v = homIdxX0 n ∨ v = homIdxY0 n ∨
    (∃ i : Fin n, v = homIdxY n i) ∨ (∃ i : Fin n, v = homIdxX n i) := by
  rcases v with ⟨k, hk⟩
  by_cases h0 : k = 0
  · subst h0; left; rfl
  · by_cases h1 : k = 1
    · subst h1; right; left; rfl
    · by_cases heven : k % 2 = 0
      · right; right; left
        exact ⟨⟨(k - 2) / 2, by omega⟩, Fin.ext (by dsimp only [homIdxY]; omega)⟩
      · right; right; right
        exact ⟨⟨(k - 3) / 2, by omega⟩, Fin.ext (by dsimp only [homIdxX]; omega)⟩

end HomVarIndexing

/-! ### Homogeneous polynomial definitions (`ETSparse_NPhard.tex` §3.4 & §3.5.3) -/

section HomPolyDefs

variable {R : Type*} [CommRing R]

/-- Clause literal linear form $y_j + (-1)^{a} x_j$ (`isChar2 = false`) or $y_j + a x_j$
(`isChar2 = true`) in `Fin (2 * n + 2)`. -/
noncomputable def etHomLitForm (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    MvPolynomial (Fin (2 * n + 2)) R :=
  if isChar2 then
    X (homIdxY n j) + (if a then (1 : MvPolynomial (Fin (2 * n + 2)) R) else 0) * X (homIdxX n j)
  else
    X (homIdxY n j) + (if a then (-1 : MvPolynomial (Fin (2 * n + 2)) R) else 1) * X (homIdxX n j)

/-- Homogeneous variable gadget summand $Q_{i,1}$ (0-based `i : Fin n`). -/
noncomputable def etHomQ1 (n m d₁ d₂ d₃ : ℕ) (i : Fin n) : MvPolynomial (Fin (2 * n + 2)) R :=
  X (homIdxX0 n) ^ (d₁ + (3 * i.1 + 1) * (d₃ + 1)) *
    X (homIdxY0 n) ^ (d₂ + (3 * n + m - 3 * i.1) * (d₃ + 1) - d₃) *
    X (homIdxX n i) ^ d₃

/-- Homogeneous variable gadget summand $Q_{i,2}$ (0-based `i : Fin n`). -/
noncomputable def etHomQ2 (n m d₁ d₂ d₃ d₄ : ℕ) (i : Fin n) : MvPolynomial (Fin (2 * n + 2)) R :=
  X (homIdxX0 n) ^ (d₁ + (3 * i.1 + 2) * (d₃ + 1)) *
    X (homIdxY0 n) ^ (d₂ + (3 * n + m - 3 * i.1 - 1) * (d₃ + 1) - d₄) *
    (X (homIdxY n i) + X (homIdxX n i)) ^ d₄

/-- Homogeneous variable gadget summand $Q_{i,3}$ (0-based `i : Fin n`). -/
noncomputable def etHomQ3 (isChar2 : Bool) (n m d₁ d₂ d₃ d₄ : ℕ) (i : Fin n) :
    MvPolynomial (Fin (2 * n + 2)) R :=
  X (homIdxX0 n) ^ (d₁ + (3 * i.1 + 3) * (d₃ + 1)) *
    X (homIdxY0 n) ^ (d₂ + (3 * n + m - 3 * i.1 - 2) * (d₃ + 1) - d₄) *
    (if isChar2 then X (homIdxY n i) else X (homIdxY n i) - X (homIdxX n i)) ^ d₄

/-- Homogeneous variable gadget $Q_i = Q_{i,1} + Q_{i,2} + Q_{i,3}$. -/
noncomputable def etHomQ (isChar2 : Bool) (n m d₁ d₂ d₃ d₄ : ℕ) (i : Fin n) :
    MvPolynomial (Fin (2 * n + 2)) R :=
  etHomQ1 n m d₁ d₂ d₃ i + etHomQ2 n m d₁ d₂ d₃ d₄ i + etHomQ3 isChar2 n m d₁ d₂ d₃ d₄ i

/-- Homogeneous clause gadget $R_k$ (0-based `k < m`). -/
noncomputable def etHomR (isChar2 : Bool) (n m d₁ d₂ d₃ d₅ : ℕ) (k : ℕ) (c : Norm3Clause)
    (hc : c.WellFormed n) : MvPolynomial (Fin (2 * n + 2)) R :=
  X (homIdxX0 n) ^ (d₁ + (3 * n + k + 1) * (d₃ + 1)) *
    X (homIdxY0 n) ^ (d₂ + (m - k) * (d₃ + 1) - 3 * d₅) *
    (etHomLitForm isChar2 n ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2 ^ d₅ *
     etHomLitForm isChar2 n ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2 ^ d₅ *
     etHomLitForm isChar2 n ⟨c.l3.1, hc.2.2⟩ c.l3.2 ^ d₅)

/-- Full homogeneous polynomial $f(\mathbf{z})$ of degree $d_1 + d_2 + (3n + m + 1)(d_3 + 1)$
(`ETSparse_NPhard.tex` §3.4 & §3.5.3). -/
noncomputable def etHomPoly (isChar2 : Bool) (d₁ d₂ d₃ d₄ d₅ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + 2)) R :=
  X (homIdxX0 ψ.numVars) ^ d₁ *
    X (homIdxY0 ψ.numVars) ^ (d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)) +
    (∑ i : Fin ψ.numVars, etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i) +
    (∑ k : Fin ψ.clauses.length,
      etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
        (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))

/-- The degree-$(3n + m + 1)(d_3 + 1)$ core polynomial $g(\mathbf{z})$ satisfying
`etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ = X x₀ ^ d₁ * X y₀ ^ d₂ * g`. -/
noncomputable def etHomCore (isChar2 : Bool) (d₃ d₄ d₅ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + 2)) R :=
  etHomPoly isChar2 0 0 d₃ d₄ d₅ ψ hψ

theorem etHomLitForm_eq (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    etHomLitForm (R := R) isChar2 n j a =
      if isChar2 then
        X (homIdxY n j) +
          (if a then (1 : MvPolynomial (Fin (2 * n + 2)) R) else 0) * X (homIdxX n j)
      else
        X (homIdxY n j) +
          (if a then (-1 : MvPolynomial (Fin (2 * n + 2)) R) else 1) * X (homIdxX n j) := by rfl

theorem etHomQ1_eq (n m d₁ d₂ d₃ : ℕ) (i : Fin n) :
    etHomQ1 (R := R) n m d₁ d₂ d₃ i =
      X (homIdxX0 n) ^ (d₁ + (3 * i.1 + 1) * (d₃ + 1)) *
        X (homIdxY0 n) ^ (d₂ + (3 * n + m - 3 * i.1) * (d₃ + 1) - d₃) *
        X (homIdxX n i) ^ d₃ := by rfl

theorem etHomQ2_eq (n m d₁ d₂ d₃ d₄ : ℕ) (i : Fin n) :
    etHomQ2 (R := R) n m d₁ d₂ d₃ d₄ i =
      X (homIdxX0 n) ^ (d₁ + (3 * i.1 + 2) * (d₃ + 1)) *
        X (homIdxY0 n) ^ (d₂ + (3 * n + m - 3 * i.1 - 1) * (d₃ + 1) - d₄) *
        (X (homIdxY n i) + X (homIdxX n i)) ^ d₄ := by rfl

theorem etHomQ3_eq (isChar2 : Bool) (n m d₁ d₂ d₃ d₄ : ℕ) (i : Fin n) :
    etHomQ3 (R := R) isChar2 n m d₁ d₂ d₃ d₄ i =
      X (homIdxX0 n) ^ (d₁ + (3 * i.1 + 3) * (d₃ + 1)) *
        X (homIdxY0 n) ^ (d₂ + (3 * n + m - 3 * i.1 - 2) * (d₃ + 1) - d₄) *
        (if isChar2 then X (homIdxY n i) else X (homIdxY n i) - X (homIdxX n i)) ^ d₄ := by rfl

theorem etHomQ_eq (isChar2 : Bool) (n m d₁ d₂ d₃ d₄ : ℕ) (i : Fin n) :
    etHomQ (R := R) isChar2 n m d₁ d₂ d₃ d₄ i =
      etHomQ1 n m d₁ d₂ d₃ i + etHomQ2 n m d₁ d₂ d₃ d₄ i + etHomQ3 isChar2 n m d₁ d₂ d₃ d₄ i := by
  rfl

theorem etHomR_eq (isChar2 : Bool) (n m d₁ d₂ d₃ d₅ : ℕ) (k : ℕ) (c : Norm3Clause)
    (hc : c.WellFormed n) :
    etHomR (R := R) isChar2 n m d₁ d₂ d₃ d₅ k c hc =
      X (homIdxX0 n) ^ (d₁ + (3 * n + k + 1) * (d₃ + 1)) *
        X (homIdxY0 n) ^ (d₂ + (m - k) * (d₃ + 1) - 3 * d₅) *
        (etHomLitForm isChar2 n ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩ c.l1.2 ^ d₅ *
         etHomLitForm isChar2 n ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩ c.l2.2 ^ d₅ *
         etHomLitForm isChar2 n ⟨c.l3.1, hc.2.2⟩ c.l3.2 ^ d₅) := by rfl

theorem etHomPoly_eq (isChar2 : Bool) (d₁ d₂ d₃ d₄ d₅ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    etHomPoly (R := R) isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ =
      X (homIdxX0 ψ.numVars) ^ d₁ *
        X (homIdxY0 ψ.numVars) ^ (d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)) +
        (∑ i : Fin ψ.numVars, etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i) +
        (∑ k : Fin ψ.clauses.length,
          etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
            (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2))) := by rfl

theorem etHomCore_eq (isChar2 : Bool) (d₃ d₄ d₅ : ℕ) (ψ : Norm3CNF)
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    etHomCore (R := R) isChar2 d₃ d₄ d₅ ψ hψ = etHomPoly isChar2 0 0 d₃ d₄ d₅ ψ hψ := by rfl

/-- `etHomLitForm` is homogeneous of degree `1`. -/
theorem etHomLitForm_isHomogeneous (isChar2 : Bool) (n : ℕ) (j : Fin n) (a : Bool) :
    (etHomLitForm (R := R) isChar2 n j a).IsHomogeneous 1 := by
  rw [etHomLitForm_eq]
  split_ifs
  · rw [one_mul]; exact (MvPolynomial.isHomogeneous_X R _).add (MvPolynomial.isHomogeneous_X R _)
  · rw [zero_mul, add_zero]; exact MvPolynomial.isHomogeneous_X R _
  · rw [neg_one_mul]
    exact (MvPolynomial.isHomogeneous_X R _).add (MvPolynomial.isHomogeneous_X R _).neg
  · rw [one_mul]; exact (MvPolynomial.isHomogeneous_X R _).add (MvPolynomial.isHomogeneous_X R _)

/-- `etHomPoly` is homogeneous of degree `d₁ + d₂ + (3 * n + m + 1) * (d₃ + 1)` whenever
`d₄ ≤ d₃` and (if `m > 0`) `3 * d₅ ≤ d₃`. -/
theorem etHomPoly_isHomogeneous (isChar2 : Bool) {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hd4_le : d₄ ≤ d₃)
    (hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃) :
    (etHomPoly (R := R) isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ).IsHomogeneous
      (d₁ + d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)) := by
  have hXpow : ∀ (v : Fin (2 * ψ.numVars + 2)) (e : ℕ),
      (X v ^ e : MvPolynomial (Fin (2 * ψ.numVars + 2)) R).IsHomogeneous e := fun v e => by
    simpa using (MvPolynomial.isHomogeneous_X R v).pow e
  rw [etHomPoly_eq]
  refine MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_
  · have h := (hXpow (homIdxX0 ψ.numVars) d₁).mul
      (hXpow (homIdxY0 ψ.numVars) (d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)))
    rwa [← add_assoc] at h
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    rw [etHomQ_eq]
    have hi : i.1 < ψ.numVars := i.2
    refine MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_
    · rw [etHomQ1_eq]
      have hsub : d₃ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1) * (d₃ + 1) := by
        have h1 : 1 ≤ 3 * ψ.numVars + ψ.clauses.length - 3 * i.1 := by omega
        calc d₃ ≤ 1 * (d₃ + 1) := by omega
          _ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1) * (d₃ + 1) :=
              Nat.mul_le_mul_right _ h1
      have hdeg : (d₁ + (3 * i.1 + 1) * (d₃ + 1)) +
          (d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i.1) * (d₃ + 1) - d₃) + d₃ =
          d₁ + d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
        have hsum : (3 * i.1 + 1) * (d₃ + 1) +
            (3 * ψ.numVars + ψ.clauses.length - 3 * i.1) * (d₃ + 1) =
            (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [← hdeg]
      exact ((hXpow _ _).mul (hXpow _ _)).mul (hXpow _ _)
    · rw [etHomQ2_eq]
      have hsub : d₄ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1) * (d₃ + 1) := by
        have h1 : 1 ≤ 3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1 := by omega
        calc d₄ ≤ 1 * (d₃ + 1) := by omega
          _ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1) * (d₃ + 1) :=
              Nat.mul_le_mul_right _ h1
      have hdeg : (d₁ + (3 * i.1 + 2) * (d₃ + 1)) +
          (d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1) * (d₃ + 1) - d₄) + d₄ =
          d₁ + d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
        have hsum : (3 * i.1 + 2) * (d₃ + 1) +
            (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1) * (d₃ + 1) =
            (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [← hdeg]
      have hlin : (X (homIdxY ψ.numVars i) + X (homIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 2)) R).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X R _).add (MvPolynomial.isHomogeneous_X R _)
      exact ((hXpow _ _).mul (hXpow _ _)).mul (by simpa using hlin.pow d₄)
    · rw [etHomQ3_eq]
      have hsub : d₄ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2) * (d₃ + 1) := by
        have h1 : 1 ≤ 3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2 := by omega
        calc d₄ ≤ 1 * (d₃ + 1) := by omega
          _ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2) * (d₃ + 1) :=
              Nat.mul_le_mul_right _ h1
      have hdeg : (d₁ + (3 * i.1 + 3) * (d₃ + 1)) +
          (d₂ + (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2) * (d₃ + 1) - d₄) + d₄ =
          d₁ + d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
        have hsum : (3 * i.1 + 3) * (d₃ + 1) +
            (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2) * (d₃ + 1) =
            (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [← hdeg]
      have hlin : (if isChar2 then (X (homIdxY ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 2)) R)
          else X (homIdxY ψ.numVars i) - X (homIdxX ψ.numVars i)).IsHomogeneous 1 := by
        split_ifs
        · exact MvPolynomial.isHomogeneous_X R _
        · rw [sub_eq_add_neg]
          exact (MvPolynomial.isHomogeneous_X R _).add (MvPolynomial.isHomogeneous_X R _).neg
      exact ((hXpow _ _).mul (hXpow _ _)).mul (by simpa using hlin.pow d₄)
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
    rw [etHomR_eq]
    have hk : k.1 < ψ.clauses.length := k.2
    have h3d5 : 3 * d₅ ≤ d₃ := hd5_le (by omega)
    have hsub : 3 * d₅ ≤ (ψ.clauses.length - k.1) * (d₃ + 1) := by
      have h1 : 1 ≤ ψ.clauses.length - k.1 := by omega
      calc 3 * d₅ ≤ 1 * (d₃ + 1) := by omega
        _ ≤ (ψ.clauses.length - k.1) * (d₃ + 1) := Nat.mul_le_mul_right _ h1
    have hdeg : (d₁ + (3 * ψ.numVars + k.1 + 1) * (d₃ + 1)) +
        (d₂ + (ψ.clauses.length - k.1) * (d₃ + 1) - 3 * d₅) + (d₅ + d₅ + d₅) =
        d₁ + d₂ + (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
      have hsum : (3 * ψ.numVars + k.1 + 1) * (d₃ + 1) + (ψ.clauses.length - k.1) * (d₃ + 1) =
          (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [← hdeg]
    have hwf := hψ _ (List.getElem_mem k.2)
    let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hwf.1 (lt_trans hwf.2.1 hwf.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hwf.2.1 hwf.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l3.1, hwf.2.2⟩
    have h1 : (etHomLitForm (R := R) isChar2 ψ.numVars j₁
        (ψ.clauses[k.1]'k.2).l1.2 ^ d₅).IsHomogeneous d₅ := by
      simpa using (etHomLitForm_isHomogeneous (R := R) isChar2 ψ.numVars j₁
        (ψ.clauses[k.1]'k.2).l1.2).pow d₅
    have h2 : (etHomLitForm (R := R) isChar2 ψ.numVars j₂
        (ψ.clauses[k.1]'k.2).l2.2 ^ d₅).IsHomogeneous d₅ := by
      simpa using (etHomLitForm_isHomogeneous (R := R) isChar2 ψ.numVars j₂
        (ψ.clauses[k.1]'k.2).l2.2).pow d₅
    have h3 : (etHomLitForm (R := R) isChar2 ψ.numVars j₃
        (ψ.clauses[k.1]'k.2).l3.2 ^ d₅).IsHomogeneous d₅ := by
      simpa using (etHomLitForm_isHomogeneous (R := R) isChar2 ψ.numVars j₃
        (ψ.clauses[k.1]'k.2).l3.2).pow d₅
    exact ((hXpow _ _).mul (hXpow _ _)).mul ((h1.mul h2).mul h3)

/-- Exact divisibility factorization: `etHomPoly` equals `X x₀ ^ d₁ * X y₀ ^ d₂ * etHomCore`. -/
theorem etHomPoly_eq_X0_Y0_mul (isChar2 : Bool) {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hd4_le : d₄ ≤ d₃)
    (hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃) :
    etHomPoly (R := R) isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ =
      X (homIdxX0 ψ.numVars) ^ d₁ * X (homIdxY0 ψ.numVars) ^ d₂ *
        etHomCore isChar2 d₃ d₄ d₅ ψ hψ := by
  rw [etHomPoly_eq, etHomCore_eq, etHomPoly_eq,
    mul_add (X (homIdxX0 ψ.numVars) ^ d₁ * X (homIdxY0 ψ.numVars) ^ d₂),
    mul_add (X (homIdxX0 ψ.numVars) ^ d₁ * X (homIdxY0 ψ.numVars) ^ d₂),
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · simp only [pow_zero, one_mul, zero_add, pow_add]; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.1 < ψ.numVars := i.2
      rw [etHomQ_eq, etHomQ_eq, mul_add, mul_add]
      congr 1
      · congr 1
        · rw [etHomQ1_eq, etHomQ1_eq]
          have hsub : d₃ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1) * (d₃ + 1) := by
            have h1 : 1 ≤ 3 * ψ.numVars + ψ.clauses.length - 3 * i.1 := by omega
            calc d₃ ≤ 1 * (d₃ + 1) := by omega
              _ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1) * (d₃ + 1) :=
                  Nat.mul_le_mul_right _ h1
          rw [zero_add, zero_add, Nat.add_sub_assoc hsub, pow_add, pow_add]; ring
        · rw [etHomQ2_eq, etHomQ2_eq]
          have hsub : d₄ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1) * (d₃ + 1) := by
            have h1 : 1 ≤ 3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1 := by omega
            calc d₄ ≤ 1 * (d₃ + 1) := by omega
              _ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 1) * (d₃ + 1) :=
                  Nat.mul_le_mul_right _ h1
          rw [zero_add, zero_add, Nat.add_sub_assoc hsub, pow_add, pow_add]; ring
      · rw [etHomQ3_eq, etHomQ3_eq]
        have hsub : d₄ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2) * (d₃ + 1) := by
          have h1 : 1 ≤ 3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2 := by omega
          calc d₄ ≤ 1 * (d₃ + 1) := by omega
            _ ≤ (3 * ψ.numVars + ψ.clauses.length - 3 * i.1 - 2) * (d₃ + 1) :=
                Nat.mul_le_mul_right _ h1
        rw [zero_add, zero_add, Nat.add_sub_assoc hsub, pow_add, pow_add]; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : k.1 < ψ.clauses.length := k.2
    have h3d5 : 3 * d₅ ≤ d₃ := hd5_le (by omega)
    have hsub : 3 * d₅ ≤ (ψ.clauses.length - k.1) * (d₃ + 1) := by
      have h1 : 1 ≤ ψ.clauses.length - k.1 := by omega
      calc 3 * d₅ ≤ 1 * (d₃ + 1) := by omega
        _ ≤ (ψ.clauses.length - k.1) * (d₃ + 1) := Nat.mul_le_mul_right _ h1
    rw [etHomR_eq, etHomR_eq, zero_add, zero_add, Nat.add_sub_assoc hsub, pow_add, pow_add]; ring

/-- `etHomCore` is nonzero over any nontrivial commutative ring (the pure `y₀^D` monomial has
coefficient `1` since every `Q_i` and `R_k` term is divisible by `X x₀ ^ (d₃ + 1)`). -/
theorem etHomCore_ne_zero [Nontrivial R] (isChar2 : Bool) {d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars) :
    etHomCore (R := R) isChar2 d₃ d₄ d₅ ψ hψ ≠ 0 := by
  intro h0
  let D := (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)
  let target : Fin (2 * ψ.numVars + 2) →₀ ℕ := Finsupp.single (homIdxY0 ψ.numVars) D
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (2 * ψ.numVars + 2)) R => p.coeff target) h0
  have hx0_zero : ∀ (e : ℕ) (g : MvPolynomial (Fin (2 * ψ.numVars + 2)) R),
      1 ≤ e → (X (homIdxX0 ψ.numVars) ^ e * g).coeff target = 0 := by
    intro e g he
    by_contra hne
    have hmem : target ∈ (X (homIdxX0 ψ.numVars) ^ e * g).support :=
      MvPolynomial.mem_support_iff.2 hne
    rw [show (X (homIdxX0 ψ.numVars) : MvPolynomial (Fin (2 * ψ.numVars + 2)) R) ^ e =
      (C (1 : R) * X (homIdxX0 ψ.numVars)) ^ e by rw [map_one, one_mul]] at hmem
    have hbd := (mem_support_X_pow_mul_varDeg_bounds (homIdxX0 ψ.numVars) (1 : R) e g hmem).1
    have hzero : target (homIdxX0 ψ.numVars) = 0 :=
      Finsupp.single_eq_of_ne (homIdxX0_ne_homIdxY0 ψ.numVars)
    omega
  rw [etHomCore_eq, etHomPoly_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
  have hQ0 : ∑ i : Fin ψ.numVars,
      (etHomQ (R := R) isChar2 ψ.numVars ψ.clauses.length 0 0 d₃ d₄ i).coeff target = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [etHomQ_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, etHomQ1_eq, etHomQ2_eq, etHomQ3_eq,
      mul_assoc, mul_assoc, mul_assoc,
      hx0_zero _ _ (by nlinarith), hx0_zero _ _ (by nlinarith), hx0_zero _ _ (by nlinarith),
      add_zero, add_zero]
  have hR0 : ∑ k : Fin ψ.clauses.length,
      (etHomR (R := R) isChar2 ψ.numVars ψ.clauses.length 0 0 d₃ d₅ k.1
        (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2))).coeff target = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [etHomR_eq, mul_assoc, hx0_zero _ _ (by nlinarith)]
  rw [hQ0, hR0, add_zero, add_zero, pow_zero, one_mul, zero_add,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hcoeff
  simp only [target, D, ↓reduceIte] at hcoeff
  exact one_ne_zero hcoeff

/-- Upper bound on the total degree of `etHomCore`. -/
theorem etHomCore_totalDegree_le (isChar2 : Bool) {d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hd4_le : d₄ ≤ d₃)
    (hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃) :
    (etHomCore (R := R) isChar2 d₃ d₄ d₅ ψ hψ).totalDegree ≤
      (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1) := by
  have hhom : (etHomCore (R := R) isChar2 d₃ d₄ d₅ ψ hψ).IsHomogeneous
      ((3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)) := by
    simpa only [etHomCore_eq, zero_add] using
      etHomPoly_isHomogeneous (R := R) isChar2 (d₁ := 0) (d₂ := 0) hψ hd4_le hd5_le
  exact hhom.totalDegree_le

end HomPolyDefs

/-! ### Pivot variable rigidity, degree separation, forward transform, and $Q_i$ analysis -/

section HomReductionAnalysis

variable {F : Type*} [Field F]

/-- Every monomial in `(C c₀ * X v₀)^e₀ * (C c₁ * X v₁)^e₁ * h` (with `v₀ ≠ v₁`) has
`v₀`-degree in `[e₀, e₀ + h.totalDegree]`. -/
theorem mem_support_two_X_pow_mul_varDeg_bounds {N : ℕ} {v₀ v₁ : Fin N} (hv : v₀ ≠ v₁)
    (c₀ c₁ : F) (e₀ e₁ : ℕ) (h : MvPolynomial (Fin N) F) {m : Fin N →₀ ℕ}
    (hm : m ∈ ((C c₀ * X v₀) ^ e₀ * (C c₁ * X v₁) ^ e₁ * h).support) :
    e₀ ≤ m v₀ ∧ m v₀ ≤ e₀ + h.totalDegree := by
  have hpow : (C c₀ * X v₀) ^ e₀ * (C c₁ * X v₁) ^ e₁ =
      monomial (Finsupp.single v₀ e₀ + Finsupp.single v₁ e₁) (c₀ ^ e₀ * c₁ ^ e₁) := by
    rw [mul_pow, mul_pow, ← map_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
      mul_one, mul_one, MvPolynomial.monomial_mul_monomial]
  rw [hpow] at hm
  have hsub := MvPolynomial.support_mul _ _ hm
  rw [Finset.mem_add] at hsub
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hsub
  have hm₁_eq : m₁ = Finsupp.single v₀ e₀ + Finsupp.single v₁ e₁ :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm₁)
  subst hm₁_eq
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv, add_zero]
  refine ⟨Nat.le_add_right e₀ _, Nat.add_le_add_left ?_ e₀⟩
  exact apply_le_totalDegree_of_mem_support hm₂ v₀

end HomReductionAnalysis

/-- Pivot-degree specification for homogeneous $\mathrm{ETsparse}$ and
$\mathrm{Gap\text{-}ETsparse}$: guarantees that if either `A(x₀)` or `A(y₀)` has sparsity `≥ 2`,
then `polySparsity (f(Az)) ≥ B`. -/
@[expose] def HomPivotBound (F : Type*) [Field F] (B D d₁ d₂ : ℕ) : Prop :=
  (CharZero F ∧ B ≤ d₁ + 1 ∧ B ≤ d₂ + 1) ∨
  ∃ (p : ℕ) (_ : CharP F p) (_ : p.Prime) (k₁ k₂ k₃ : ℕ),
    B ≤ p ^ k₁ ∧ D < p ^ k₂ ∧ d₂ + D < p ^ k₃ ∧
    d₁ = p ^ k₃ * (p ^ k₁ - 1) ∧ d₂ = p ^ k₂ * (p ^ k₁ - 1)

theorem homPivotBound_iff (F : Type*) [Field F] (B D d₁ d₂ : ℕ) :
    HomPivotBound F B D d₁ d₂ ↔
      (CharZero F ∧ B ≤ d₁ + 1 ∧ B ≤ d₂ + 1) ∨
      ∃ (p : ℕ) (_ : CharP F p) (_ : p.Prime) (k₁ k₂ k₃ : ℕ),
        B ≤ p ^ k₁ ∧ D < p ^ k₂ ∧ d₂ + D < p ^ k₃ ∧
        d₁ = p ^ k₃ * (p ^ k₁ - 1) ∧ d₂ = p ^ k₂ * (p ^ k₁ - 1) := Iff.rfl

section HomReductionAnalysis

variable {F : Type*} [Field F]

/-- **Lemma 3.4 & Appendix §C.11 (`Lemma: y0,x0 fixed homogeneous`)**: under
`HomPivotBound F B D d₁ d₂` (where `D = (3n + m + 1)(d₃ + 1)`), if either `A(x₀)` or `A(y₀)` has
sparsity `≥ 2`, then `polySparsity (linearSubst A (etHomPoly ...)) ≥ B`. -/
theorem etHom_x0_y0_fixed_or_large_sparsity {isChar2 : Bool} {B d₁ d₂ d₃ d₄ d₅ : ℕ}
    {ψ : Norm3CNF} (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hd4_le : d₄ ≤ d₃)
    (hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃)
    (hpivot : HomPivotBound F B ((3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)) d₁ d₂)
    {A : Matrix (Fin (2 * ψ.numVars + 2)) (Fin (2 * ψ.numVars + 2)) F} (hA : IsUnit A.det) :
    (2 ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars))) ∨
      2 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)))) →
      B ≤ polySparsity (linearSubst A (etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ)) := by
  intro hnt
  let D := (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)
  have hfac : linearSubst A (etHomPoly (R := F) isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ) =
      linearSubst A (X (homIdxX0 ψ.numVars)) ^ d₁ *
        linearSubst A (X (homIdxY0 ψ.numVars)) ^ d₂ *
        linearSubst A (etHomCore isChar2 d₃ d₄ d₅ ψ hψ) := by
    rw [etHomPoly_eq_X0_Y0_mul isChar2 hψ hd4_le hd5_le, map_mul, map_mul, map_pow, map_pow]
  have hℓx0 : IsLinearForm (linearSubst A (X (homIdxX0 ψ.numVars))) :=
    isLinearForm_linearSubst_X A _
  have hℓy0 : IsLinearForm (linearSubst A (X (homIdxY0 ψ.numVars))) :=
    isLinearForm_linearSubst_X A _
  have hli := linearIndependent_linearSubst_X hA
  have hx0_ne : linearSubst A (X (homIdxX0 ψ.numVars)) ≠ 0 := hli.ne_zero (homIdxX0 ψ.numVars)
  have hy0_ne : linearSubst A (X (homIdxY0 ψ.numVars)) ≠ 0 := hli.ne_zero (homIdxY0 ψ.numVars)
  have hcore_ne : linearSubst A (etHomCore (R := F) isChar2 d₃ d₄ d₅ ψ hψ) ≠ 0 := by
    intro h0
    have := linearSubst_injective hA (h0.trans (map_zero (linearSubst A)).symm)
    exact etHomCore_ne_zero isChar2 hψ this
  rw [hfac]
  rcases hpivot with ⟨hcz, hB1, hB2⟩ | ⟨p, hcp, hp, k₁, k₂, k₃, hB, hD2, hD3, hd1_eq, hd2_eq⟩
  · -- Characteristic 0: apply Claim 2.1 (`polySparsity_ge_of_linearForm_pow_dvd`).
    have : CharZero F := hcz
    rcases hnt with hx0_sp | hy0_sp
    · have hrest_ne : linearSubst A (X (homIdxY0 ψ.numVars)) ^ d₂ *
          linearSubst A (etHomCore isChar2 d₃ d₄ d₅ ψ hψ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero d₂ hy0_ne) hcore_ne
      rw [mul_assoc]
      have hge := polySparsity_ge_of_linearForm_pow_dvd (Or.inl hcz)
        (mul_ne_zero (pow_ne_zero d₁ hx0_ne) hrest_ne) hℓx0
        (hℓx0.polySparsity_eq_card_vars ▸ hx0_sp) ⟨_, rfl⟩
      omega
    · have hrest_ne : linearSubst A (X (homIdxX0 ψ.numVars)) ^ d₁ *
          linearSubst A (etHomCore isChar2 d₃ d₄ d₅ ψ hψ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero d₁ hx0_ne) hcore_ne
      have hrearr : linearSubst A (X (homIdxX0 ψ.numVars)) ^ d₁ *
          linearSubst A (X (homIdxY0 ψ.numVars)) ^ d₂ *
          linearSubst A (etHomCore isChar2 d₃ d₄ d₅ ψ hψ) =
          linearSubst A (X (homIdxY0 ψ.numVars)) ^ d₂ *
            (linearSubst A (X (homIdxX0 ψ.numVars)) ^ d₁ *
              linearSubst A (etHomCore isChar2 d₃ d₄ d₅ ψ hψ)) := by ring
      rw [hrearr]
      have hge := polySparsity_ge_of_linearForm_pow_dvd (Or.inl hcz)
        (mul_ne_zero (pow_ne_zero d₂ hy0_ne) hrest_ne) hℓy0
        (hℓy0.polySparsity_eq_card_vars ▸ hy0_sp) ⟨_, rfl⟩
      omega
  · -- Characteristic `p`: Frobenius sparsity multiplicativity splits all 3 factors cleanly.
    have : Fact p.Prime := ⟨hp⟩
    have hcore_deg : (linearSubst A (etHomCore (R := F) isChar2 d₃ d₄ d₅ ψ hψ)).totalDegree ≤ D :=
      (totalDegree_linearSubst_le A _).trans (etHomCore_totalDegree_le isChar2 hψ hd4_le hd5_le)
    have hy0_core_deg : (linearSubst A (X (homIdxY0 ψ.numVars)) ^ d₂ *
        linearSubst A (etHomCore (R := F) isChar2 d₃ d₄ d₅ ψ hψ)).totalDegree ≤ d₂ + D := by
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ hcore_deg)
      have h1 := MvPolynomial.totalDegree_pow (linearSubst A (X (homIdxY0 ψ.numVars))) d₂
      have h2 : (linearSubst A (X (homIdxY0 ψ.numVars))).totalDegree ≤ 1 :=
        (totalDegree_linearSubst_le A _).trans (totalDegree_X_le_one _)
      nlinarith
    have hpow1 : linearSubst A (X (homIdxX0 ψ.numVars)) ^ d₁ =
        (linearSubst A (X (homIdxX0 ψ.numVars)) ^ (p ^ k₁ - 1)) ^ (p ^ k₃) := by
      rw [← pow_mul]; congr 1; rw [hd1_eq, mul_comm]
    have hpow2 : linearSubst A (X (homIdxY0 ψ.numVars)) ^ d₂ =
        (linearSubst A (X (homIdxY0 ψ.numVars)) ^ (p ^ k₁ - 1)) ^ (p ^ k₂) := by
      rw [← pow_mul]; congr 1; rw [hd2_eq, mul_comm]
    rw [mul_assoc, hpow1,
      polySparsity_pow_prime_pow_mul_of_totalDegree_lt _ _ k₃ (lt_of_le_of_lt hy0_core_deg hD3),
      hpow2,
      polySparsity_pow_prime_pow_mul_of_totalDegree_lt _ _ k₂ (lt_of_le_of_lt hcore_deg hD2)]
    have hgd : GoodBinomDeg F (p ^ k₁ - 1) := Or.inr ⟨p, hcp, hp, Or.inr ⟨k₁, rfl⟩⟩
    have hx_pos : 1 ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars)) ^ (p ^ k₁ - 1)) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (pow_ne_zero _ hx0_ne))
    have hy_pos : 1 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)) ^ (p ^ k₁ - 1)) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (pow_ne_zero _ hy0_ne))
    have hc_pos : 1 ≤ polySparsity (linearSubst A (etHomCore (R := F) isChar2 d₃ d₄ d₅ ψ hψ)) := by
      rw [polySparsity_eq_card_support]
      exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hcore_ne)
    have hpk1_pos : 1 ≤ p ^ k₁ := Nat.one_le_pow k₁ p hp.pos
    rcases hnt with hx0_sp | hy0_sp
    · have hge := polySparsity_linearForm_ge_two_pow hℓx0
        (hℓx0.polySparsity_eq_card_vars ▸ hx0_sp) hgd
      have hge' : p ^ k₁ ≤
        polySparsity (linearSubst A (X (homIdxX0 ψ.numVars)) ^ (p ^ k₁ - 1)) := by
        omega
      have hmul : 1 ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)) ^ (p ^ k₁ - 1)) *
          polySparsity (linearSubst A (etHomCore (R := F) isChar2 d₃ d₄ d₅ ψ hψ)) := by nlinarith
      calc B ≤ p ^ k₁ := hB
        _ ≤ polySparsity (linearSubst A (X (homIdxX0 ψ.numVars)) ^ (p ^ k₁ - 1)) := hge'
        _ ≤ _ := Nat.le_mul_of_pos_right _ hmul
    · have hge := polySparsity_linearForm_ge_two_pow hℓy0
        (hℓy0.polySparsity_eq_card_vars ▸ hy0_sp) hgd
      have hge' : p ^ k₁ ≤
        polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)) ^ (p ^ k₁ - 1)) := by
        omega
      calc B ≤ p ^ k₁ := hB
        _ ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)) ^ (p ^ k₁ - 1)) := hge'
        _ ≤ polySparsity (linearSubst A (X (homIdxY0 ψ.numVars)) ^ (p ^ k₁ - 1)) *
            polySparsity (linearSubst A (etHomCore (R := F) isChar2 d₃ d₄ d₅ ψ hψ)) :=
            Nat.le_mul_of_pos_right _ hc_pos
        _ ≤ _ := Nat.le_mul_of_pos_left _ hx_pos

/-- **Lemma 3.5 (`ETSparse_NPhard.tex:183-189`, `Lemma: y0 separated`)**: when
`A(x₀) = C c₀ * X v₀` and `A(y₀) = C c₁ * X v₁` with `v₀ ≠ v₁` and `c₀, c₁ ≠ 0`, all summands of
`etHomPoly` are degree-separated in `v₀`, so their sparsities add up exactly. -/
theorem etHom_sparsity_sum_of_x0_y0_fixed {isChar2 : Bool} {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hd4_le : d₄ ≤ d₃)
    (hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃)
    {A : Matrix (Fin (2 * ψ.numVars + 2)) (Fin (2 * ψ.numVars + 2)) F}
    {v₀ v₁ : Fin (2 * ψ.numVars + 2)} {c₀ c₁ : F}
    (hv : v₀ ≠ v₁) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hx0 : linearSubst A (X (homIdxX0 ψ.numVars)) = C c₀ * X v₀)
    (hy0 : linearSubst A (X (homIdxY0 ψ.numVars)) = C c₁ * X v₁) :
    polySparsity (linearSubst A (etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ)) =
      1 +
      (∑ i : Fin ψ.numVars,
        (polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
         polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
         polySparsity (linearSubst A (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)))) +
      (∑ k : Fin ψ.clauses.length,
        polySparsity (linearSubst A
          (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
            (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2))))) := by
  have hlit_deg : ∀ (j : Fin ψ.numVars) (a : Bool),
      (etHomLitForm (R := F) isChar2 ψ.numVars j a).totalDegree ≤ 1 := fun j a =>
    (etHomLitForm_isHomogeneous isChar2 ψ.numVars j a).totalDegree_le
  have hq1_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 2) →₀ ℕ),
      mon ∈ (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)).support →
      d₁ + (3 * i.1 + 1) * (d₃ + 1) ≤ mon v₀ ∧
      mon v₀ ≤ d₁ + (3 * i.1 + 1) * (d₃ + 1) + d₃ := by
    intro i mon hmon
    rw [etHomQ1_eq, map_mul, map_mul, map_pow, map_pow, hx0, hy0] at hmon
    have hb := mem_support_two_X_pow_mul_varDeg_bounds hv c₀ c₁ _ _
      (linearSubst A (X (homIdxX ψ.numVars i) ^ d₃)) hmon
    have htd : (linearSubst A (X (homIdxX ψ.numVars i) ^ d₃)).totalDegree ≤ d₃ := by
      refine (totalDegree_linearSubst_le A _).trans ?_
      have h1 := MvPolynomial.totalDegree_pow (X (homIdxX ψ.numVars i) :
        MvPolynomial (Fin (2 * ψ.numVars + 2)) F) d₃
      have h2 := totalDegree_X_le_one (R := F) (homIdxX ψ.numVars i)
      nlinarith
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hq2_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 2) →₀ ℕ),
      mon ∈ (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support →
      d₁ + (3 * i.1 + 2) * (d₃ + 1) ≤ mon v₀ ∧
      mon v₀ ≤ d₁ + (3 * i.1 + 2) * (d₃ + 1) + d₃ := by
    intro i mon hmon
    rw [etHomQ2_eq, map_mul, map_mul, map_pow, map_pow, hx0, hy0] at hmon
    have hb := mem_support_two_X_pow_mul_varDeg_bounds hv c₀ c₁ _ _
      (linearSubst A ((X (homIdxY ψ.numVars i) + X (homIdxX ψ.numVars i)) ^ d₄)) hmon
    have htd : (linearSubst A
        ((X (homIdxY ψ.numVars i) + X (homIdxX ψ.numVars i)) ^ d₄)).totalDegree ≤ d₃ := by
      refine (totalDegree_linearSubst_le A _).trans ?_
      have h0 := MvPolynomial.totalDegree_pow
        (X (homIdxY ψ.numVars i) + X (homIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 2)) F) d₄
      have h1 : (X (homIdxY ψ.numVars i) + X (homIdxX ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 2)) F).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans
          (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      nlinarith
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hq3_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 2) →₀ ℕ),
      mon ∈ (linearSubst A (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support →
      d₁ + (3 * i.1 + 3) * (d₃ + 1) ≤ mon v₀ ∧
      mon v₀ ≤ d₁ + (3 * i.1 + 3) * (d₃ + 1) + d₃ := by
    intro i mon hmon
    rw [etHomQ3_eq, map_mul, map_mul, map_pow, map_pow, hx0, hy0] at hmon
    have hb := mem_support_two_X_pow_mul_varDeg_bounds hv c₀ c₁ _ _
      (linearSubst A ((if isChar2 then X (homIdxY ψ.numVars i)
        else X (homIdxY ψ.numVars i) - X (homIdxX ψ.numVars i)) ^ d₄)) hmon
    have htd : (linearSubst A ((if isChar2 then X (homIdxY ψ.numVars i)
        else X (homIdxY ψ.numVars i) - X (homIdxX ψ.numVars i)) ^ d₄)).totalDegree ≤ d₃ := by
      refine (totalDegree_linearSubst_le A _).trans ?_
      have h0 := MvPolynomial.totalDegree_pow
        (if isChar2 then (X (homIdxY ψ.numVars i) : MvPolynomial (Fin (2 * ψ.numVars + 2)) F)
         else X (homIdxY ψ.numVars i) - X (homIdxX ψ.numVars i)) d₄
      have h1 : (if isChar2 then (X (homIdxY ψ.numVars i) :
          MvPolynomial (Fin (2 * ψ.numVars + 2)) F)
          else X (homIdxY ψ.numVars i) - X (homIdxX ψ.numVars i)).totalDegree ≤ 1 := by
        split_ifs
        · exact totalDegree_X_le_one _
        · rw [sub_eq_add_neg]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
          rw [MvPolynomial.totalDegree_neg]
          exact totalDegree_X_le_one _
      nlinarith
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  have hr_deg : ∀ (k : Fin ψ.clauses.length) (mon : Fin (2 * ψ.numVars + 2) →₀ ℕ),
      mon ∈ (linearSubst A (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
        (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))).support →
      d₁ + (3 * ψ.numVars + k.1 + 1) * (d₃ + 1) ≤ mon v₀ ∧
      mon v₀ ≤ d₁ + (3 * ψ.numVars + k.1 + 1) * (d₃ + 1) + d₃ := by
    intro k mon hmon
    have hck : (ψ.clauses[k.1]'k.2).WellFormed ψ.numVars := hψ _ (List.getElem_mem k.2)
    have h3d5 : 3 * d₅ ≤ d₃ := hd5_le (by have := k.2; omega)
    let j₁ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l1.1, lt_trans hck.1 (lt_trans hck.2.1 hck.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l2.1, lt_trans hck.2.1 hck.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨(ψ.clauses[k.1]'k.2).l3.1, hck.2.2⟩
    let rest : MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
      etHomLitForm isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₅ *
      etHomLitForm isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₅ *
      etHomLitForm isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₅
    rw [etHomR_eq, map_mul, map_mul, map_pow, map_pow, hx0, hy0] at hmon
    have hb := mem_support_two_X_pow_mul_varDeg_bounds hv c₀ c₁ _ _ (linearSubst A rest) hmon
    have htd : (linearSubst A rest).totalDegree ≤ d₃ := by
      refine (totalDegree_linearSubst_le A _).trans ?_
      dsimp only [rest]
      have h1 : (etHomLitForm (R := F) isChar2 ψ.numVars j₁
          (ψ.clauses[k.1]'k.2).l1.2 ^ d₅).totalDegree ≤ d₅ := by
        have := MvPolynomial.totalDegree_pow
          (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2) d₅
        have := hlit_deg j₁ (ψ.clauses[k.1]'k.2).l1.2; nlinarith
      have h2 : (etHomLitForm (R := F) isChar2 ψ.numVars j₂
          (ψ.clauses[k.1]'k.2).l2.2 ^ d₅).totalDegree ≤ d₅ := by
        have := MvPolynomial.totalDegree_pow
          (etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2) d₅
        have := hlit_deg j₂ (ψ.clauses[k.1]'k.2).l2.2; nlinarith
      have h3 : (etHomLitForm (R := F) isChar2 ψ.numVars j₃
          (ψ.clauses[k.1]'k.2).l3.2 ^ d₅).totalDegree ≤ d₅ := by
        have := MvPolynomial.totalDegree_pow
          (etHomLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2) d₅
        have := hlit_deg j₃ (ψ.clauses[k.1]'k.2).l3.2; nlinarith
      have hm1 := MvPolynomial.totalDegree_mul
        (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₅)
        (etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₅)
      have hm2 := MvPolynomial.totalDegree_mul
        (etHomLitForm (R := F) isChar2 ψ.numVars j₁ (ψ.clauses[k.1]'k.2).l1.2 ^ d₅ *
          etHomLitForm (R := F) isChar2 ψ.numVars j₂ (ψ.clauses[k.1]'k.2).l2.2 ^ d₅)
        (etHomLitForm (R := F) isChar2 ψ.numVars j₃ (ψ.clauses[k.1]'k.2).l3.2 ^ d₅)
      omega
    exact ⟨hb.1, hb.2.trans (Nat.add_le_add_left htd _)⟩
  let D := (3 * ψ.numVars + ψ.clauses.length + 1) * (d₃ + 1)
  have hlead_eq : linearSubst A (X (homIdxX0 ψ.numVars) ^ d₁ *
      X (homIdxY0 ψ.numVars) ^ (d₂ + D)) =
      monomial (Finsupp.single v₀ d₁ + Finsupp.single v₁ (d₂ + D))
        (c₀ ^ d₁ * c₁ ^ (d₂ + D)) := by
    rw [map_mul, map_pow, map_pow, hx0, hy0, mul_pow, mul_pow, ← map_pow, ← map_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
      MvPolynomial.monomial_mul_monomial]
  have hlead_deg : ∀ mon : Fin (2 * ψ.numVars + 2) →₀ ℕ,
      mon ∈ (linearSubst A (X (homIdxX0 ψ.numVars) ^ d₁ *
        X (homIdxY0 ψ.numVars) ^ (d₂ + D))).support → mon v₀ = d₁ := by
    intro mon hmon
    rw [hlead_eq] at hmon
    have hmeq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hmon)
    subst hmeq
    simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv]
  have hlead_sp : polySparsity (linearSubst A (X (homIdxX0 ψ.numVars) ^ d₁ *
      X (homIdxY0 ψ.numVars) ^ (d₂ + D))) = 1 := by
    rw [hlead_eq, polySparsity_monomial_of_ne_zero _
      (mul_ne_zero (pow_ne_zero _ hc₀) (pow_ne_zero _ hc₁))]
  have hqi_deg : ∀ (i : Fin ψ.numVars) (mon : Fin (2 * ψ.numVars + 2) →₀ ℕ),
      mon ∈ (linearSubst A (etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support →
      d₁ + (3 * i.1 + 1) * (d₃ + 1) ≤ mon v₀ ∧
      mon v₀ ≤ d₁ + (3 * i.1 + 3) * (d₃ + 1) + d₃ := by
    intro i mon hmon
    rw [etHomQ_eq, map_add, map_add] at hmon
    rcases Finset.mem_union.1 (MvPolynomial.support_add hmon) with h12 | h3
    · rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
      · have h := hq1_deg i mon h1
        exact ⟨h.1, h.2.trans (by nlinarith)⟩
      · have h := hq2_deg i mon h2
        exact ⟨le_trans (by nlinarith) h.1, h.2.trans (by nlinarith)⟩
    · have h := hq3_deg i mon h3
      exact ⟨le_trans (by nlinarith) h.1, h.2⟩
  have hqi_sp : ∀ i : Fin ψ.numVars,
      polySparsity (linearSubst A (etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) =
        polySparsity (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
        polySparsity (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
        polySparsity (linearSubst A (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i))
          := by
    intro i
    rw [etHomQ_eq, map_add, map_add]
    have hd12 : Disjoint (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)).support
        (linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support := by
      rw [Finset.disjoint_left]
      intro mon h1 h2
      have := hq1_deg i mon h1; have := hq2_deg i mon h2; nlinarith
    have hd12_3 : Disjoint
        (linearSubst A (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i) +
          linearSubst A (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support
        (linearSubst A (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support := by
      rw [Finset.disjoint_left]
      intro mon h12 h3
      have := hq3_deg i mon h3
      rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
      · have := hq1_deg i mon h1; nlinarith
      · have := hq2_deg i mon h2; nlinarith
    rw [polySparsity_add_of_disjoint_support hd12_3, polySparsity_add_of_disjoint_support hd12]
  have hQ_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ψ.numVars)))
      (fun i => (linearSubst A (etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support)
        := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro mon hi hj
    have := hqi_deg i mon hi; have := hqi_deg j mon hj
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 3 * i.1 + 3 < 3 * j.1 + 1 := by omega
      nlinarith
    · have : 3 * j.1 + 3 < 3 * i.1 + 1 := by omega
      nlinarith
  have hR_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ψ.clauses.length)))
      (fun k : Fin ψ.clauses.length =>
        (linearSubst A (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
          (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))).support) := by
    intro k _ l _ hkl
    rw [Function.onFun, Finset.disjoint_left]
    intro mon hk hl
    have := hr_deg k mon hk; have := hr_deg l mon hl
    have hne : k.1 ≠ l.1 := fun h => hkl (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hQ_deg_all : ∀ mon ∈ (∑ i : Fin ψ.numVars,
      linearSubst A (etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support,
      d₁ + (d₃ + 1) ≤ mon v₀ ∧ mon v₀ ≤ d₁ + 3 * ψ.numVars * (d₃ + 1) + d₃ := by
    intro mon hmon
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmon)
    have h := hqi_deg i mon hi
    have h1 : 1 ≤ 3 * i.1 + 1 := by omega
    have h2 : 3 * i.1 + 3 ≤ 3 * ψ.numVars := by omega
    exact ⟨le_trans (by nlinarith) h.1, h.2.trans (by nlinarith)⟩
  have hR_deg_all : ∀ mon ∈ (∑ k : Fin ψ.clauses.length,
      linearSubst A (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
        (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))).support,
      d₁ + (3 * ψ.numVars + 1) * (d₃ + 1) ≤ mon v₀ := by
    intro mon hmon
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hmon)
    have h := hr_deg k mon hk
    have hk1 : 3 * ψ.numVars + 1 ≤ 3 * ψ.numVars + k.1 + 1 := by omega
    exact le_trans (by nlinarith) h.1
  have hd_lead_Q : Disjoint
      (linearSubst A (X (homIdxX0 ψ.numVars) ^ d₁ * X (homIdxY0 ψ.numVars) ^ (d₂ + D))).support
      (∑ i : Fin ψ.numVars,
        linearSubst A (etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support := by
    rw [Finset.disjoint_left]
    intro mon h1 h2
    have := hlead_deg mon h1; have := hQ_deg_all mon h2; omega
  have hd_leadQ_R : Disjoint
      (linearSubst A (X (homIdxX0 ψ.numVars) ^ d₁ * X (homIdxY0 ψ.numVars) ^ (d₂ + D)) +
        ∑ i : Fin ψ.numVars,
          linearSubst A (etHomQ isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)).support
      (∑ k : Fin ψ.clauses.length,
        linearSubst A (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
          (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))).support := by
    rw [Finset.disjoint_left]
    intro mon h12 h3
    have hR := hR_deg_all mon h3
    rcases Finset.mem_union.1 (MvPolynomial.support_add h12) with h1 | h2
    · have := hlead_deg mon h1; nlinarith
    · have := hQ_deg_all mon h2; nlinarith
  rw [etHomPoly_eq, map_add, map_add, map_sum, map_sum,
    polySparsity_add_of_disjoint_support hd_leadQ_R,
    polySparsity_add_of_disjoint_support hd_lead_Q, hlead_sp,
    polySparsity_sum_of_pairwise_disjoint Finset.univ _ hQ_disj,
    polySparsity_sum_of_pairwise_disjoint Finset.univ _ hR_disj]
  congr 2
  exact Finset.sum_congr rfl fun i _ => hqi_sp i

/-- **Forward matrix `etHomFwdMatrix`** (`ETSparse_NPhard.tex:172` & `336`): fixes $x_0, y_0, x_i$
and sends $y_i \mapsto y_i + c_i x_i$. Upper-triangular with `1`s on the diagonal, so `det = 1`. -/
def etHomFwdMatrix (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F :=
  Matrix.of fun r c =>
    if r = c then 1
    else if h : 2 ≤ r.1 ∧ r.1 % 2 = 0 ∧ c.1 = r.1 + 1 then
      let i : Fin n := ⟨(r.1 - 2) / 2, by omega⟩
      if isChar2 then (if u i then 0 else 1) else (if u i then -1 else 1)
    else 0

theorem etHomFwdMatrix_det (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    (etHomFwdMatrix (F := F) isChar2 u).det = 1 := by
  have htri : (etHomFwdMatrix (F := F) isChar2 u).BlockTriangular id := by
    intro r c hrc
    simp only [etHomFwdMatrix, Matrix.of_apply]
    have hne : r ≠ c := ne_of_gt hrc
    have hlt : c.1 < r.1 := hrc
    simp only [hne, ↓reduceIte]
    have hnot : ¬ (2 ≤ r.1 ∧ r.1 % 2 = 0 ∧ c.1 = r.1 + 1) := by omega
    simp [hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun r _ => ?_
  simp [etHomFwdMatrix]

theorem linearSubst_etHomFwdMatrix_X0 (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    linearSubst (etHomFwdMatrix (F := F) isChar2 u) (X (homIdxX0 n)) = X (homIdxX0 n) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (homIdxX0 n)]
  · simp [etHomFwdMatrix]
  · intro j _ hne
    have h0 : ¬ (2 ≤ (homIdxX0 n).1) := by simp [homIdxX0]
    simp [etHomFwdMatrix, hne.symm, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etHomFwdMatrix_Y0 (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) :
    linearSubst (etHomFwdMatrix (F := F) isChar2 u) (X (homIdxY0 n)) = X (homIdxY0 n) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (homIdxY0 n)]
  · simp [etHomFwdMatrix]
  · intro j _ hne
    have h0 : ¬ (2 ≤ (homIdxY0 n).1) := by simp [homIdxY0]
    simp [etHomFwdMatrix, hne.symm, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etHomFwdMatrix_X (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    linearSubst (etHomFwdMatrix (F := F) isChar2 u) (X (homIdxX n i)) = X (homIdxX n i) := by
  rw [linearSubst_X_eq, Finset.sum_eq_single (homIdxX n i)]
  · simp [etHomFwdMatrix]
  · intro j _ hne
    have h0 : ¬ ((homIdxX n i).1 % 2 = 0) := by dsimp only [homIdxX]; omega
    simp [etHomFwdMatrix, hne.symm, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_etHomFwdMatrix_Y (isChar2 : Bool) {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    linearSubst (etHomFwdMatrix (F := F) isChar2 u) (X (homIdxY n i)) =
      X (homIdxY n i) +
        C (if isChar2 then (if u i then (0 : F) else 1) else (if u i then -1 else 1)) *
          X (homIdxX n i) := by
  rw [linearSubst_X_eq]
  have hne_yx : homIdxY n i ≠ homIdxX n i := homIdxY_ne_homIdxX n i i
  rw [← Finset.sum_subset (Finset.subset_univ ({homIdxY n i, homIdxX n i} : Finset _))]
  · rw [Finset.sum_pair hne_yx]
    have h0 : 2 ≤ (homIdxY n i).1 := by dsimp only [homIdxY]; omega
    have h1 : (homIdxY n i).1 % 2 = 0 := by dsimp only [homIdxY]; omega
    have h2 : (homIdxX n i).1 = (homIdxY n i).1 + 1 := rfl
    have hi : (⟨((homIdxY n i).1 - 2) / 2, by dsimp only [homIdxY]; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp only [homIdxY]; omega)
    simp [etHomFwdMatrix, hne_yx, h0, h1, h2, hi]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hne1 : homIdxY n i ≠ j := Ne.symm hj.1
    have hne2 : j.1 ≠ (homIdxY n i).1 + 1 := by
      intro h; apply hj.2; apply Fin.ext; dsimp only [homIdxY, homIdxX] at h ⊢; omega
    simp [etHomFwdMatrix, hne1, hne2]

/-- **Forward direction (Propositions 3.3 & 3.7)**: if `ψ` is satisfiable, then
`polySparsity (linearSubst (etHomFwdMatrix isChar2 u) f) ≤ 1 + n(d₄ + 3) + m(d₅ + 1)²`. -/
theorem etHom_fwd_sparsity_le {isChar2 : Bool} {d₁ d₂ d₃ d₄ d₅ : ℕ} {ψ : Norm3CNF}
    (hψ : ∀ c ∈ ψ.clauses, c.WellFormed ψ.numVars)
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd4_le : d₄ ≤ d₃)
    (hd5_le : ψ.clauses.length ≠ 0 → 3 * d₅ ≤ d₃)
    (hg4 : GoodBinomDeg F d₄) (hg5 : GoodBinomDeg F d₅)
    {u : Fin ψ.numVars → Bool} (hu : ψ.eval u) :
    polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
      (etHomPoly isChar2 d₁ d₂ d₃ d₄ d₅ ψ hψ)) ≤
      etTargetS ψ.numVars ψ.clauses.length d₄ d₅ := by
  classical
  have hx0 : linearSubst (etHomFwdMatrix (F := F) isChar2 u) (X (homIdxX0 ψ.numVars)) =
      C (1 : F) * X (homIdxX0 ψ.numVars) := by
    rw [linearSubst_etHomFwdMatrix_X0, map_one, one_mul]
  have hy0 : linearSubst (etHomFwdMatrix (F := F) isChar2 u) (X (homIdxY0 ψ.numVars)) =
      C (1 : F) * X (homIdxY0 ψ.numVars) := by
    rw [linearSubst_etHomFwdMatrix_Y0, map_one, one_mul]
  rw [etHom_sparsity_sum_of_x0_y0_fixed hψ hd4_le hd5_le
    (homIdxX0_ne_homIdxY0 ψ.numVars) one_ne_zero one_ne_zero hx0 hy0]
  have hstrip : ∀ (e₀ e₁ : ℕ) (g : MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
      polySparsity (X (homIdxX0 ψ.numVars) ^ e₀ * X (homIdxY0 ψ.numVars) ^ e₁ * g) =
        polySparsity g := by
    intro e₀ e₁ g
    rw [mul_assoc, polySparsity_X_pow_mul, polySparsity_X_pow_mul]
  have hlin2_le : ∀ (v₁ v₂ : Fin (2 * ψ.numVars + 2)) (c₁ c₂ : F) (d : ℕ),
      v₁ ≠ v₂ → GoodBinomDeg F d →
      polySparsity ((C c₁ * X v₁ + C c₂ * X v₂) ^ d) ≤ d + 1 := by
    intro v₁ v₂ c₁ c₂ d hne hgd
    by_cases hc1 : c₁ = 0
    · subst hc1; simp only [map_zero, zero_mul, zero_add, mul_pow, ← map_pow]
      by_cases hc2 : c₂ = 0
      · subst hc2
        by_cases hd0 : d = 0
        · subst hd0; simp [polySparsity_one]
        · rw [zero_pow hd0, map_zero, zero_mul]; simp [polySparsity_zero]
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          polySparsity_monomial_of_ne_zero _ (pow_ne_zero _ hc2)]
        omega
    · by_cases hc2 : c₂ = 0
      · subst hc2; simp only [map_zero, zero_mul, add_zero, mul_pow, ← map_pow,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          polySparsity_monomial_of_ne_zero _ (pow_ne_zero _ hc1)]
        omega
      · have hℓ : IsLinearForm (C c₁ * X v₁ + C c₂ * X v₂) := by
          have : C c₁ * X v₁ + C c₂ * X v₂ =
              ∑ v ∈ ({v₁, v₂} : Finset _), C (if v = v₁ then c₁ else c₂) * X v := by
            rw [Finset.sum_pair hne]; simp [hne.symm]
          rw [this]; exact isLinearForm_sum_C_mul_X _ _
        have hsp : polySparsity (C c₁ * X v₁ + C c₂ * X v₂) = 2 := by
          have hdisj : Disjoint (C c₁ * X v₁ : MvPolynomial (Fin (2 * ψ.numVars + 2)) F).support
              (C c₂ * X v₂).support := by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
              MvPolynomial.C_mul_monomial, mul_one, mul_one, MvPolynomial.support_monomial,
              MvPolynomial.support_monomial]
            simp only [hc1, hc2, ↓reduceIte, Finset.disjoint_singleton]
            intro h
            have := congrArg (fun f : Fin (2 * ψ.numVars + 2) →₀ ℕ => f v₁) h
            simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
          rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
            MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
            polySparsity_monomial_of_ne_zero _ hc1, polySparsity_monomial_of_ne_zero _ hc2]
        exact (polySparsity_linearForm_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp) hgd).le
  have hQ_le : ∀ i : Fin ψ.numVars,
      polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
      polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
      polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) ≤ d₄ + 3 := by
    intro i
    have hq1 : polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) = 1 := by
      rw [etHomQ1_eq, map_mul, map_mul, map_pow, map_pow, map_pow,
        linearSubst_etHomFwdMatrix_X0, linearSubst_etHomFwdMatrix_Y0,
        linearSubst_etHomFwdMatrix_X, hstrip, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    have hq2_eq : polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) =
        polySparsity ((C (1 : F) * X (homIdxY ψ.numVars i) +
          C ((if isChar2 then (if u i then (0 : F) else 1) else (if u i then -1 else 1)) + 1) *
            X (homIdxX ψ.numVars i)) ^ d₄) := by
      rw [etHomQ2_eq, map_mul, map_mul, map_pow, map_pow, map_pow, map_add,
        linearSubst_etHomFwdMatrix_X0, linearSubst_etHomFwdMatrix_Y0,
        linearSubst_etHomFwdMatrix_Y, linearSubst_etHomFwdMatrix_X, hstrip]
      congr 2; rw [map_one, one_mul, map_add, map_one]; ring
    have hq3_eq : polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) =
        polySparsity ((C (1 : F) * X (homIdxY ψ.numVars i) +
          C ((if isChar2 then (if u i then (0 : F) else 1) else (if u i then -1 else 1)) -
            (if isChar2 then 0 else 1)) * X (homIdxX ψ.numVars i)) ^ d₄) := by
      rw [etHomQ3_eq, map_mul, map_mul, map_pow, map_pow, map_pow,
        linearSubst_etHomFwdMatrix_X0, linearSubst_etHomFwdMatrix_Y0, hstrip]
      congr 2
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_sub, linearSubst_etHomFwdMatrix_Y,
          linearSubst_etHomFwdMatrix_X, map_one, one_mul, map_sub]
        ring
      · simp only [↓reduceIte, linearSubst_etHomFwdMatrix_Y, map_one, one_mul, sub_zero]
    rw [hq1, hq2_eq, hq3_eq]
    have h1X : polySparsity ((C (1 : F) * X (homIdxY ψ.numVars i) +
        C (0 : F) * X (homIdxX ψ.numVars i)) ^ d₄) = 1 := by
      simp only [map_one, one_mul, map_zero, zero_mul, add_zero, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    cases h2 : isChar2 <;> cases hui : u i
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self]; rw [h1X]
      have := hlin2_le (homIdxY ψ.numVars i) (homIdxX ψ.numVars i) 1 (1 + 1) d₄
        (homIdxY_ne_homIdxX ψ.numVars i i) hg4
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_add_cancel]; rw [h1X]
      have := hlin2_le (homIdxY ψ.numVars i) (homIdxX ψ.numVars i) 1 (-1 - 1) d₄
        (homIdxY_ne_homIdxX ψ.numVars i i) hg4
      omega
    · simp only [h2, ↓reduceIte] at hchar
      have h11 : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using hchar
      simp only [Bool.false_eq_true, ↓reduceIte, h11, sub_zero]; rw [h1X]
      have := hlin2_le (homIdxY ψ.numVars i) (homIdxX ψ.numVars i) 1 1 d₄
        (homIdxY_ne_homIdxX ψ.numVars i i) hg4
      omega
    · simp only [↓reduceIte, sub_zero]; rw [h1X]
      have := hlin2_le (homIdxY ψ.numVars i) (homIdxX ψ.numVars i) 1 (0 + 1) d₄
        (homIdxY_ne_homIdxX ψ.numVars i i) hg4
      omega
  have hR_le : ∀ k : Fin ψ.clauses.length,
      polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
          (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))) ≤ (d₅ + 1) ^ 2 := by
    intro k
    set c := ψ.clauses[k.1]'k.2
    have hc : c.WellFormed ψ.numVars := hψ c (List.getElem_mem k.2)
    let j₁ : Fin ψ.numVars := ⟨c.l1.1, lt_trans hc.1 (lt_trans hc.2.1 hc.2.2)⟩
    let j₂ : Fin ψ.numVars := ⟨c.l2.1, lt_trans hc.2.1 hc.2.2⟩
    let j₃ : Fin ψ.numVars := ⟨c.l3.1, hc.2.2⟩
    have hj12 : j₁ ≠ j₂ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; have := hc.1; omega
    have hj13 : j₁ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₁, j₃] at this; have := hc.1; have := hc.2.1; omega
    have hj23 : j₂ ≠ j₃ := fun h => by
      have := congrArg Fin.val h; dsimp only [j₂, j₃] at this; have := hc.2.1; omega
    have hlit_act : ∀ (j : Fin ψ.numVars) (a : Bool),
        linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j a) =
          C (1 : F) * X (homIdxY ψ.numVars j) +
            C ((if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
                else (if u j then -1 else 1) + (if a then -1 else 1))) *
              X (homIdxX ψ.numVars j) := by
      intro j a
      rw [etHomLitForm_eq]
      cases isChar2
      · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_mul, linearSubst_etHomFwdMatrix_Y,
          linearSubst_etHomFwdMatrix_X, map_one, one_mul]
        have ha : (if a = true then (-1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) else 1) =
            C (if a = true then (-1 : F) else 1) := by cases a <;> simp
        rw [ha, MvPolynomial.algHom_C, algebraMap_eq]; ring
      · simp only [↓reduceIte, map_add, map_mul, linearSubst_etHomFwdMatrix_Y,
          linearSubst_etHomFwdMatrix_X, map_one, one_mul]
        have ha : (if a = true then (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) else 0) =
            C (if a = true then (1 : F) else 0) := by cases a <;> simp
        rw [ha, MvPolynomial.algHom_C, algebraMap_eq]; ring
    have hlit_vars : ∀ (j : Fin ψ.numVars) (a : Bool),
        (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)).vars ⊆
          {homIdxY ψ.numVars j, homIdxX ψ.numVars j} := by
      intro j a v hv
      rw [map_pow, hlit_act] at hv
      have hsub := (MvPolynomial.vars_pow _ _).trans (MvPolynomial.vars_add_subset _ _) hv
      rcases Finset.mem_union.1 hsub with h1 | h2
      · have := MvPolynomial.vars_mul _ _ h1
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this
        simp [this]
      · have := MvPolynomial.vars_mul _ _ h2
        simp only [MvPolynomial.vars_C, Finset.empty_union, MvPolynomial.vars_X,
          Finset.mem_singleton] at this
        simp [this]
    have hlit_le : ∀ (j : Fin ψ.numVars) (a : Bool),
        polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)) ≤ d₅ + 1 := by
      intro j a; rw [map_pow, hlit_act]
      exact hlin2_le _ _ _ _ d₅ (homIdxY_ne_homIdxX ψ.numVars j j) hg5
    have hlit_one : ∀ (j : Fin ψ.numVars) (a : Bool), u j ≠ a →
        polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j a ^ d₅)) = 1 := by
      intro j a hne
      rw [map_pow, hlit_act]
      have hcoeff0 : (if isChar2 then (if u j then (0 : F) else 1) + (if a then 1 else 0)
          else (if u j then -1 else 1) + (if a then -1 else 1)) = 0 := by
        cases h2 : isChar2 <;> cases huj : u j <;> cases ha : a
        · exact absurd (huj.trans ha.symm) hne
        · simp
        · simp
        · exact absurd (huj.trans ha.symm) hne
        · exact absurd (huj.trans ha.symm) hne
        · simp only [h2, ↓reduceIte] at hchar; simpa [one_add_one_eq_two] using hchar
        · simp
        · exact absurd (huj.trans ha.symm) hne
      rw [hcoeff0, map_zero, zero_mul, add_zero, map_one, one_mul, MvPolynomial.X_pow_eq_monomial,
        polySparsity_monomial_of_ne_zero _ one_ne_zero]
    have hdisj12 : Disjoint
        (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j₁ c.l1.2 ^ d₅)).vars
        (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j₂ c.l2.2 ^ d₅)).vars := by
      refine Disjoint.mono (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2) ?_
      simp [Finset.disjoint_iff_ne, homIdxY_ne_homIdxX, (homIdxY_ne_homIdxX ψ.numVars _ _).symm,
        (homIdxY_injective ψ.numVars).ne hj12, (homIdxX_injective ψ.numVars).ne hj12]
    have hdisj12_3 : Disjoint
        (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j₁ c.l1.2 ^ d₅) *
          linearSubst (etHomFwdMatrix (F := F) isChar2 u)
            (etHomLitForm (R := F) isChar2 ψ.numVars j₂ c.l2.2 ^ d₅)).vars
        (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomLitForm (R := F) isChar2 ψ.numVars j₃ c.l3.2 ^ d₅)).vars := by
      refine Disjoint.mono
        ((MvPolynomial.vars_mul _ _).trans
          (Finset.union_subset_union (hlit_vars j₁ c.l1.2) (hlit_vars j₂ c.l2.2)))
        (hlit_vars j₃ c.l3.2) ?_
      simp [Finset.disjoint_iff_ne, homIdxY_ne_homIdxX, (homIdxY_ne_homIdxX ψ.numVars _ _).symm,
        (homIdxY_injective ψ.numVars).ne hj13, (homIdxX_injective ψ.numVars).ne hj13,
        (homIdxY_injective ψ.numVars).ne hj23, (homIdxX_injective ψ.numVars).ne hj23]
    rw [etHomR_eq, map_mul, map_mul, map_pow, map_pow,
      linearSubst_etHomFwdMatrix_X0, linearSubst_etHomFwdMatrix_Y0, hstrip,
      map_mul, map_mul, polySparsity_mul_of_disjoint_vars hdisj12_3,
      polySparsity_mul_of_disjoint_vars hdisj12]
    have hev := hu c (List.getElem_mem k.2)
    have h1 := hlit_le j₁ c.l1.2
    have h2 := hlit_le j₂ c.l2.2
    have h3 := hlit_le j₃ c.l3.2
    rcases hev with ⟨_, hsat⟩ | ⟨_, hsat⟩ | ⟨_, hsat⟩
    · rw [hlit_one j₁ c.l1.2 hsat, one_mul]; nlinarith
    · rw [hlit_one j₂ c.l2.2 hsat, mul_one]; nlinarith
    · rw [hlit_one j₃ c.l3.2 hsat, mul_one]; nlinarith
  have hsumQ : ∑ i : Fin ψ.numVars,
      (polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomQ1 ψ.numVars ψ.clauses.length d₁ d₂ d₃ i)) +
       polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomQ2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i)) +
       polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
          (etHomQ3 isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₄ i))) ≤ ψ.numVars * (d₄ + 3) := by
    calc _ ≤ ∑ _i : Fin ψ.numVars, (d₄ + 3) := Finset.sum_le_sum fun i _ => hQ_le i
      _ = ψ.numVars * (d₄ + 3) := by simp
  have hsumR : ∑ k : Fin ψ.clauses.length,
      polySparsity (linearSubst (etHomFwdMatrix (F := F) isChar2 u)
        (etHomR isChar2 ψ.numVars ψ.clauses.length d₁ d₂ d₃ d₅ k.1
          (ψ.clauses[k.1]'k.2) (hψ _ (List.getElem_mem k.2)))) ≤
      ψ.clauses.length * (d₅ + 1) ^ 2 := by
    calc _ ≤ ∑ _k : Fin ψ.clauses.length, (d₅ + 1) ^ 2 := Finset.sum_le_sum fun k _ => hR_le k
      _ = ψ.clauses.length * (d₅ + 1) ^ 2 := by simp
  rw [etTargetS_eq]
  omega

/-- **Variable-gadget sparsity analysis for homogeneous $\mathrm{ETsparse}$ (Lemmas 3.6 & 3.9)**:
when `A(x₀) = C c₀ * X v₀` and `A(y₀) = C c₁ * X v₁`, each `Q_i(Az)` has sparsity `≥ d₄ + 3`, and
if `< 2 d₄ + 3` then `A(xᵢ) = α X_v` and `A(yᵢ) = β X_w + c(uᵢ) · α X_v`. -/
theorem etHom_qi_sparsity_analysis {isChar2 : Bool} {n m d₁ d₂ d₃ d₄ : ℕ}
    (hchar : if isChar2 then (2 : F) = 0 else (2 : F) ≠ 0)
    (hd3 : 2 * d₄ ≤ d₃) (hg3 : GoodBinomDeg F d₃) (hg4 : GoodBinomDeg F d₄)
    {A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F} (hA : IsUnit A.det)
    {v₀ v₁ : Fin (2 * n + 2)} {c₀ c₁ : F} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hx0 : linearSubst A (X (homIdxX0 n)) = C c₀ * X v₀)
    (hy0 : linearSubst A (X (homIdxY0 n)) = C c₁ * X v₁)
    (i : Fin n) :
    d₄ + 3 ≤
      polySparsity (linearSubst A (etHomQ1 n m d₁ d₂ d₃ i)) +
      polySparsity (linearSubst A (etHomQ2 n m d₁ d₂ d₃ d₄ i)) +
      polySparsity (linearSubst A (etHomQ3 isChar2 n m d₁ d₂ d₃ d₄ i)) ∧
    (polySparsity (linearSubst A (etHomQ1 n m d₁ d₂ d₃ i)) +
      polySparsity (linearSubst A (etHomQ2 n m d₁ d₂ d₃ d₄ i)) +
      polySparsity (linearSubst A (etHomQ3 isChar2 n m d₁ d₂ d₃ d₄ i)) < 2 * d₄ + 3 →
      ∃ (v w : Fin (2 * n + 2)) (α β : F) (ui : Bool),
        α ≠ 0 ∧ β ≠ 0 ∧
        linearSubst A (X (homIdxX n i)) = C α * X v ∧
        linearSubst A (X (homIdxY n i)) =
          C β * X w +
            C (if isChar2 then (if ui then (0 : F) else 1) else (if ui then -1 else 1)) *
              (C α * X v)) := by
  classical
  have hstrip : ∀ (e₀ e₁ : ℕ) (g : MvPolynomial (Fin (2 * n + 2)) F),
      polySparsity (linearSubst A (X (homIdxX0 n) ^ e₀ * X (homIdxY0 n) ^ e₁ * g)) =
        polySparsity (linearSubst A g) := by
    intro e₀ e₁ g
    rw [map_mul, map_mul, map_pow, map_pow, hx0, hy0, mul_pow, mul_pow, ← map_pow, ← map_pow,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
      MvPolynomial.monomial_mul_monomial]
    exact polySparsity_monomial_mul _ (mul_ne_zero (pow_ne_zero e₀ hc₀) (pow_ne_zero e₁ hc₁)) _
  set ℓx := linearSubst A (X (homIdxX n i))
  set ℓy := linearSubst A (X (homIdxY n i))
  set ℓ2 := linearSubst A (X (homIdxY n i) + X (homIdxX n i))
  set ℓ3 := linearSubst A (if isChar2 then X (homIdxY n i) else X (homIdxY n i) - X (homIdxX n i))
  have hq1_eq : polySparsity (linearSubst A (etHomQ1 n m d₁ d₂ d₃ i)) =
      polySparsity (ℓx ^ d₃) := by rw [etHomQ1_eq, hstrip, map_pow]
  have hq2_eq : polySparsity (linearSubst A (etHomQ2 n m d₁ d₂ d₃ d₄ i)) =
      polySparsity (ℓ2 ^ d₄) := by rw [etHomQ2_eq, hstrip, map_pow]
  have hq3_eq : polySparsity (linearSubst A (etHomQ3 isChar2 n m d₁ d₂ d₃ d₄ i)) =
      polySparsity (ℓ3 ^ d₄) := by rw [etHomQ3_eq, hstrip, map_pow]
  have hℓx_lin : IsLinearForm ℓx := isLinearForm_linearSubst_X A _
  have hℓy_lin : IsLinearForm ℓy := isLinearForm_linearSubst_X A _
  have hℓ2_lin : IsLinearForm ℓ2 := by
    rw [show ℓ2 = ℓy + ℓx by simp [ℓ2, ℓy, ℓx]]
    exact (isLinearForm_iff_isHomogeneous _).2
      (((isLinearForm_iff_isHomogeneous _).1 hℓy_lin).add
        ((isLinearForm_iff_isHomogeneous _).1 hℓx_lin))
  have hℓ3_lin : IsLinearForm ℓ3 := by
    dsimp only [ℓ3]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
      exact (isLinearForm_iff_isHomogeneous _).2
        (((isLinearForm_iff_isHomogeneous _).1 hℓy_lin).sub
          ((isLinearForm_iff_isHomogeneous _).1 hℓx_lin))
    · simp only [↓reduceIte]; exact hℓy_lin
  have hli := linearIndependent_linearSubst_X hA
  have hℓx_ne : ℓx ≠ 0 := hli.ne_zero (homIdxX n i)
  have hℓy_ne : ℓy ≠ 0 := hli.ne_zero (homIdxY n i)
  have hℓ2_ne : ℓ2 ≠ 0 := by
    intro h0
    have heq : ℓy + ℓx = 0 := by simpa [ℓ2, ℓy, ℓx] using h0
    have := (Fintype.linearIndependent_iff.1 hli)
      (fun j => if j = homIdxY n i ∨ j = homIdxX n i then 1 else 0) (by
        rw [← Finset.sum_subset (Finset.subset_univ ({homIdxY n i, homIdxX n i} : Finset _))]
        · rw [Finset.sum_pair (homIdxY_ne_homIdxX n i i)]; simpa using heq
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]) (homIdxY n i)
    simp at this
  have hℓ3_ne : ℓ3 ≠ 0 := by
    dsimp only [ℓ3]
    cases isChar2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
      intro h0
      have := (Fintype.linearIndependent_iff.1 hli)
        (fun j => if j = homIdxY n i then 1 else if j = homIdxX n i then -1 else 0) (by
          rw [← Finset.sum_subset (Finset.subset_univ ({homIdxY n i, homIdxX n i} : Finset _))]
          · rw [Finset.sum_pair (homIdxY_ne_homIdxX n i i)]
            simp only [(homIdxY_ne_homIdxX n i i).symm, ↓reduceIte, one_smul, neg_smul]
            rw [← sub_eq_add_neg]; exact h0
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hj.1, hj.2]) (homIdxY n i)
      simp at this
    · simp only [↓reduceIte]; exact hℓy_ne
  have hpow_ge1 : ∀ (ℓ : MvPolynomial (Fin (2 * n + 2)) F) (d : ℕ),
      ℓ ≠ 0 → 1 ≤ polySparsity (ℓ ^ d) := fun ℓ d hne => by
    rw [polySparsity_eq_card_support]
    exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 (pow_ne_zero d hne))
  have hq1_pos := hpow_ge1 ℓx d₃ hℓx_ne
  have hq2_pos := hpow_ge1 ℓ2 d₄ hℓ2_ne
  have hq3_pos := hpow_ge1 ℓ3 d₄ hℓ3_ne
  rw [hq1_eq, hq2_eq, hq3_eq]
  by_cases hx_nt : 2 ≤ polySparsity ℓx
  · have h1 := polySparsity_linearForm_ge_two_pow hℓx_lin
      (hℓx_lin.polySparsity_eq_card_vars ▸ hx_nt) hg3
    exact ⟨by omega, fun hlt => by omega⟩
  · push Not at hx_nt
    have hℓx_sp1 : polySparsity ℓx = 1 := by
      have : 1 ≤ polySparsity ℓx := by
        rw [polySparsity_eq_card_support]
        exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓx_ne)
      omega
    obtain ⟨v, α, hα, hℓx_eq⟩ := hℓx_lin.eq_C_mul_X_of_polySparsity_eq_one hℓx_sp1
    by_cases h23_nt : 2 ≤ polySparsity ℓ2 ∧ 2 ≤ polySparsity ℓ3
    · have h2 := polySparsity_linearForm_ge_two_pow hℓ2_lin
        (hℓ2_lin.polySparsity_eq_card_vars ▸ h23_nt.1) hg4
      have h3 := polySparsity_linearForm_ge_two_pow hℓ3_lin
        (hℓ3_lin.polySparsity_eq_card_vars ▸ h23_nt.2) hg4
      exact ⟨by omega, fun hlt => by omega⟩
    · have h2_or_3 : polySparsity ℓ2 = 1 ∨ polySparsity ℓ3 = 1 := by
        rw [not_and_or] at h23_nt
        rcases h23_nt with h2 | h3
        · left
          have : 1 ≤ polySparsity ℓ2 := by
            rw [polySparsity_eq_card_support]
            exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓ2_ne)
          omega
        · right
          have : 1 ≤ polySparsity ℓ3 := by
            rw [polySparsity_eq_card_support]
            exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓ3_ne)
          omega
      have hsp_pair : ∀ (w : Fin (2 * n + 2)) (β γ : F), β ≠ 0 → γ ≠ 0 → w ≠ v →
          polySparsity (C β * X w + C γ * (C α * X v)) = 2 := by
        intro w β γ hβ hγ hwv
        rw [← mul_assoc, ← map_mul]
        have hdisj : Disjoint (C β * X w : MvPolynomial (Fin (2 * n + 2)) F).support
            (C (γ * α) * X v).support := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            MvPolynomial.C_mul_monomial, mul_one, mul_one,
            MvPolynomial.support_monomial, MvPolynomial.support_monomial]
          simp only [hβ, mul_ne_zero hγ hα, ↓reduceIte, Finset.disjoint_singleton]
          intro h
          have := congrArg (fun f : Fin (2 * n + 2) →₀ ℕ => f w) h
          simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hwv] at this
        rw [polySparsity_add_of_disjoint_support hdisj, MvPolynomial.X, MvPolynomial.X,
          MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
          polySparsity_monomial_of_ne_zero _ hβ,
          polySparsity_monomial_of_ne_zero _ (mul_ne_zero hγ hα)]
      rcases h2_or_3 with hsp2 | hsp3
      · obtain ⟨w, β, hβ, hℓ2_eq⟩ := hℓ2_lin.eq_C_mul_X_of_polySparsity_eq_one hsp2
        have hℓy_eq : ℓy = C β * X w - C α * X v := by
          have : ℓy + ℓx = ℓ2 := by simp [ℓ2, ℓy, ℓx]
          rw [hℓx_eq, hℓ2_eq] at this; exact eq_sub_of_add_eq this
        have hwv : w ≠ v := by
          intro heq; subst heq
          have hdep : (α : F) • ℓy + (α - β) • ℓx = 0 := by
            rw [hℓy_eq, hℓx_eq]
            simp only [Algebra.smul_def, algebraMap_eq, map_sub]; ring
          have := (Fintype.linearIndependent_iff.1 hli)
            (fun j => if j = homIdxY n i then α else if j = homIdxX n i then α - β else 0) (by
              rw [← Finset.sum_subset (Finset.subset_univ ({homIdxY n i, homIdxX n i} : Finset _))]
              · rw [Finset.sum_pair (homIdxY_ne_homIdxX n i i)]
                simpa [homIdxY_ne_homIdxX, (homIdxY_ne_homIdxX n i i).symm] using hdep
              · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                simp [hj.1, hj.2]) (homIdxY n i)
          simp [hα] at this
        have hℓ3_sp2 : 2 ≤ polySparsity ℓ3 := by
          cases h2 : isChar2
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar
            have hℓ3_form : ℓ3 = C β * X w + C (-2 : F) * (C α * X v) := by
              dsimp only [ℓ3]
              simp only [h2, Bool.false_eq_true, ↓reduceIte, map_sub]
              change ℓy - ℓx = _; rw [hℓy_eq, hℓx_eq, map_neg, map_ofNat]; ring
            rw [hℓ3_form, hsp_pair w β (-2) hβ (neg_ne_zero.2 hchar) hwv]
          · have hℓ3_form : ℓ3 = C β * X w + C (-1 : F) * (C α * X v) := by
              dsimp only [ℓ3]; simp only [h2, ↓reduceIte]
              change ℓy = _; rw [hℓy_eq, map_neg, map_one]; ring
            rw [hℓ3_form, hsp_pair w β (-1) hβ (neg_ne_zero.2 one_ne_zero) hwv]
        have h3 := polySparsity_linearForm_ge_two_pow hℓ3_lin
          (hℓ3_lin.polySparsity_eq_card_vars ▸ hℓ3_sp2) hg4
        refine ⟨by omega, fun _ => ⟨v, w, α, β, !isChar2, hα, hβ, hℓx_eq, ?_⟩⟩
        cases h2 : isChar2
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, map_neg, map_one]
          rw [hℓy_eq]; ring
        · simp only [h2, ↓reduceIte] at hchar
          have hneg1 : (-1 : F) = 1 := by
            have h11 : (1 : F) + 1 = 0 := by simpa [one_add_one_eq_two] using hchar
            exact eq_of_sub_eq_zero (by linear_combination -h11)
          have hneg1P : (-1 : MvPolynomial (Fin (2 * n + 2)) F) = 1 := by
            rw [← map_one C, ← map_neg C, hneg1, map_one]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_one, one_mul]
          rw [hℓy_eq, sub_eq_add_neg, ← neg_one_mul, hneg1P, one_mul]
      · obtain ⟨w, β, hβ, hℓ3_eq⟩ := hℓ3_lin.eq_C_mul_X_of_polySparsity_eq_one hsp3
        have hℓy_eq : ℓy = C β * X w +
            C (if isChar2 then (0 : F) else 1) * (C α * X v) := by
          dsimp only [ℓ3] at hℓ3_eq
          cases h2 : isChar2
          · simp only [h2, Bool.false_eq_true, ↓reduceIte, map_sub] at hℓ3_eq ⊢
            change ℓy - ℓx = _ at hℓ3_eq
            rw [hℓx_eq] at hℓ3_eq; rw [map_one, one_mul]; exact eq_add_of_sub_eq hℓ3_eq
          · simp only [h2, ↓reduceIte] at hℓ3_eq ⊢
            rw [map_zero, zero_mul, add_zero]; exact hℓ3_eq
        have hwv : w ≠ v := by
          intro heq; subst heq
          have hdep : (α : F) • ℓy - (β + (if isChar2 then (0 : F) else 1) * α) • ℓx = 0 := by
            rw [hℓy_eq, hℓx_eq]
            simp only [Algebra.smul_def, algebraMap_eq, map_add, map_mul]; ring
          have := (Fintype.linearIndependent_iff.1 hli)
            (fun j => if j = homIdxY n i then α
              else if j = homIdxX n i then -(β + (if isChar2 then (0 : F) else 1) * α) else 0) (by
              rw [← Finset.sum_subset (Finset.subset_univ ({homIdxY n i, homIdxX n i} : Finset _))]
              · rw [Finset.sum_pair (homIdxY_ne_homIdxX n i i)]
                simp only [(homIdxY_ne_homIdxX n i i).symm, ↓reduceIte, neg_smul]
                simpa [sub_eq_add_neg] using hdep
              · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                simp [hj.1, hj.2]) (homIdxY n i)
          simp [hα] at this
        have hℓ2_sp2 : 2 ≤ polySparsity ℓ2 := by
          have hℓ2_form : ℓ2 = C β * X w +
              C (if isChar2 then (1 : F) else 2) * (C α * X v) := by
            have h2add : ℓ2 = ℓy + ℓx := by simp [ℓ2, ℓy, ℓx]
            rw [h2add, hℓy_eq, hℓx_eq]
            cases isChar2 <;> simp [map_ofNat]; ring
          have hγ : (if isChar2 then (1 : F) else 2) ≠ 0 := by
            cases h2 : isChar2
            · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchar ⊢; exact hchar
            · simp
          rw [hℓ2_form, hsp_pair w β _ hβ hγ hwv]
        have h2 := polySparsity_linearForm_ge_two_pow hℓ2_lin
          (hℓ2_lin.polySparsity_eq_card_vars ▸ hℓ2_sp2) hg4
        refine ⟨by omega, fun _ => ⟨v, w, α, β, isChar2, hα, hβ, hℓx_eq, ?_⟩⟩
        cases h2 : isChar2 <;> simp [h2, hℓy_eq]

/-- Pairwise distinctness of the `2n + 2` transformed variables `v₀, v₁, v i, w i` in the
homogeneous reduction. -/
theorem pairwise_distinct_of_linearSubst_homTriangular {n : ℕ}
    {A : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F} (hA : IsUnit A.det)
    {v₀ v₁ : Fin (2 * n + 2)} {v w : Fin n → Fin (2 * n + 2)}
    (hx0 : linearSubst A (X (homIdxX0 n)) ∈ Submodule.span F {X v₀})
    (hy0 : linearSubst A (X (homIdxY0 n)) ∈ Submodule.span F {X v₁})
    (hx : ∀ i : Fin n, linearSubst A (X (homIdxX n i)) ∈ Submodule.span F {X (v i)})
    (hy : ∀ i : Fin n, linearSubst A (X (homIdxY n i)) ∈ Submodule.span F {X (w i), X (v i)}) :
    (∀ i j, v i ≠ w j) ∧ Function.Injective v ∧ Function.Injective w := by
  classical
  let g : Fin (2 * n + 2) → Fin (2 * n + 2) := fun idx =>
    if h0 : idx.1 = 0 then v₀
    else if h1 : idx.1 = 1 then v₁
    else if h2 : idx.1 % 2 = 0 then w ⟨(idx.1 - 2) / 2, by omega⟩
    else v ⟨(idx.1 - 3) / 2, by omega⟩
  have hg_x0 : g (homIdxX0 n) = v₀ := by simp [g, homIdxX0]
  have hg_y0 : g (homIdxY0 n) = v₁ := by simp [g, homIdxY0]
  have hg_y : ∀ i : Fin n, g (homIdxY n i) = w i := by
    intro i
    have h0 : (homIdxY n i).1 ≠ 0 := by dsimp only [homIdxY]; omega
    have h1 : (homIdxY n i).1 ≠ 1 := by dsimp only [homIdxY]; omega
    have h2 : (homIdxY n i).1 % 2 = 0 := by dsimp only [homIdxY]; omega
    simp only [g, h0, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only [homIdxY]; omega
  have hg_x : ∀ i : Fin n, g (homIdxX n i) = v i := by
    intro i
    have h0 : (homIdxX n i).1 ≠ 0 := by dsimp only [homIdxX]; omega
    have h1 : (homIdxX n i).1 ≠ 1 := by dsimp only [homIdxX]; omega
    have h2 : ¬ (homIdxX n i).1 % 2 = 0 := by dsimp only [homIdxX]; omega
    simp only [g, h0, h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only [homIdxX]; omega
  have hginj : Function.Injective g := injective_of_linearSubst_span hA g fun idx => by
    rcases homVarCases idx with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine Submodule.span_mono ?_ hx0
      rw [Set.singleton_subset_iff]
      exact ⟨homIdxX0 n, congrArg X hg_x0⟩
    · refine Submodule.span_mono ?_ hy0
      rw [Set.singleton_subset_iff]
      exact ⟨homIdxY0 n, congrArg X hg_y0⟩
    · refine Submodule.span_mono ?_ (hy i)
      intro p hp
      rcases hp with rfl | rfl
      · exact ⟨homIdxY n i, congrArg X (hg_y i)⟩
      · exact ⟨homIdxX n i, congrArg X (hg_x i)⟩
    · refine Submodule.span_mono ?_ (hx i)
      rw [Set.singleton_subset_iff]
      exact ⟨homIdxX n i, congrArg X (hg_x i)⟩
  refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · exact homIdxY_ne_homIdxX n j i (hginj (by rw [hg_y, hg_x, h]))
  · exact homIdxX_injective n (hginj (by rw [hg_x, hg_x, h]))
  · exact homIdxY_injective n (hginj (by rw [hg_y, hg_y, h]))

end HomReductionAnalysis

end Papers.arxiv_2410_12251

end
