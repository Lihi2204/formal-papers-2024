module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.ETsparseBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous `ETsparse` Gadget, Homogeneity, Divisibility, and Forward Completeness

This module formalizes the homogeneous gadget polynomial and its basic properties from Section 3.4
of `lipics-icalp-2024-16`:

* `HomETSparseParams`, variables `homVarX0`/`homVarY0`/`homVarX`/`homVarY`, and the homogeneous
  gadget polynomial `homEtSparsePoly` of degree `D = (3n + m + 4) d₁`, divisible by
  `x₀^{d₁}` and `y₀^{d₁}`.
* `homEtSparsePoly_isHomogeneous`, `homEtSparsePoly_dvd_X_pow`, `homEtSparsePoly_forward`
  (Proposition 36), and `homEtSparsePoly_sparsity_bounds` (Observation 35).
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial Turing.MultiTapeTM

/-! ### Homogeneous Gadget Polynomials and Parameters -/

section HomGadgets

/-- Degree parameters for the homogeneous `HomETsparse` and `HomGapETsparse` reductions. -/
@[ext]
structure HomETSparseParams where
  /-- Degree step separating consecutive variable/clause gadgets and divisibility threshold. -/
  d1 : ℕ
  /-- Exponent of `xᵢ^{d₂}` in `Q_{i,1}`. -/
  d2 : ℕ
  /-- Exponent of `yᵢ^{d₃}` and `(yᵢ + xᵢ)^{d₃}` in `Q_{i,2}, Q_{i,3}`. -/
  d3 : ℕ
  /-- Exponent of each literal factor `(y_{j_r} + a_{k,j_r} x_{j_r})^{d₄}` in `R_k`. -/
  d4 : ℕ
  deriving DecidableEq

/-- Variable index for `x₀` in `Fin (2 * n + 2)`. -/
@[expose] def homVarX0 (n : ℕ) : Fin (2 * n + 2) := ⟨0, by omega⟩

/-- Variable index for `y₀` in `Fin (2 * n + 2)`. -/
@[expose] def homVarY0 (n : ℕ) : Fin (2 * n + 2) := ⟨1, by omega⟩

/-- Variable index for `xᵢ` (`i : Fin n`) in `Fin (2 * n + 2)`. -/
@[expose] def homVarX {n : ℕ} (i : Fin n) : Fin (2 * n + 2) := ⟨2 + i.1, by omega⟩

/-- Variable index for `yᵢ` (`i : Fin n`) in `Fin (2 * n + 2)`. -/
@[expose] def homVarY {n : ℕ} (i : Fin n) : Fin (2 * n + 2) := ⟨2 + n + i.1, by omega⟩

theorem homVarX0_ne_homVarY0 (n : ℕ) : homVarX0 n ≠ homVarY0 n := by
  simp only [homVarX0, homVarY0, Fin.ext_iff, ne_eq]; omega

theorem homVarX0_ne_homVarX {n : ℕ} (i : Fin n) : homVarX0 n ≠ homVarX i := by
  simp only [homVarX0, homVarX, Fin.ext_iff, ne_eq]; omega

theorem homVarX0_ne_homVarY {n : ℕ} (i : Fin n) : homVarX0 n ≠ homVarY i := by
  simp only [homVarX0, homVarY, Fin.ext_iff, ne_eq]; omega

theorem homVarY0_ne_homVarX {n : ℕ} (i : Fin n) : homVarY0 n ≠ homVarX i := by
  simp only [homVarY0, homVarX, Fin.ext_iff, ne_eq]; omega

theorem homVarY0_ne_homVarY {n : ℕ} (i : Fin n) : homVarY0 n ≠ homVarY i := by
  simp only [homVarY0, homVarY, Fin.ext_iff, ne_eq]; omega

theorem homVarX_ne_homVarY {n : ℕ} (i j : Fin n) : homVarX i ≠ homVarY j := by
  simp only [homVarX, homVarY, Fin.ext_iff, ne_eq]; omega

theorem homVarX_injective {n : ℕ} : Function.Injective (homVarX (n := n)) := by
  intro i j h; simp only [homVarX, Fin.ext_iff] at h; exact Fin.ext (by omega)

theorem homVarY_injective {n : ℕ} : Function.Injective (homVarY (n := n)) := by
  intro i j h; simp only [homVarY, Fin.ext_iff] at h; exact Fin.ext (by omega)

/-- Homogeneous total degree `D = (3n + m + 4) d₁`. -/
@[expose] def homTotalDeg (ψ : Normalized3CNF) (p : HomETSparseParams) : ℕ :=
  (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1

/-- Leading top term `x₀^{d₁} y₀^{D - d₁}`. -/
@[expose] noncomputable def homTopTerm (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) : MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
  X (homVarX0 ψ.numVars) ^ p.d1 *
    X (homVarY0 ψ.numVars) ^ (homTotalDeg ψ p - p.d1)

/-- Homogeneous variable gadget `Q_{i,1} = x₀^{D - (3i+2)d₁ - d₂} y₀^{(3i+2)d₁} xᵢ^{d₂}`. -/
@[expose] noncomputable def homQ1 (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) (i : Fin ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
  X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ p - (3 * i.1 + 2) * p.d1 - p.d2) *
    X (homVarY0 ψ.numVars) ^ ((3 * i.1 + 2) * p.d1) *
    X (homVarX i) ^ p.d2

/-- Homogeneous variable gadget `Q_{i,2} = x₀^{D - (3i+3)d₁ - d₃} y₀^{(3i+3)d₁} yᵢ^{d₃}`. -/
@[expose] noncomputable def homQ2 (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) (i : Fin ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
  X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ p - (3 * i.1 + 3) * p.d1 - p.d3) *
    X (homVarY0 ψ.numVars) ^ ((3 * i.1 + 3) * p.d1) *
    X (homVarY i) ^ p.d3

/-- Homogeneous variable gadget `Q_{i,3} = x₀^{D - (3i+4)d₁ - d₃} y₀^{(3i+4)d₁} (yᵢ + xᵢ)^{d₃}`. -/
@[expose] noncomputable def homQ3 (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) (i : Fin ψ.numVars) :
    MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
  X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ p - (3 * i.1 + 4) * p.d1 - p.d3) *
    X (homVarY0 ψ.numVars) ^ ((3 * i.1 + 4) * p.d1) *
    (X (homVarY i) + X (homVarX i)) ^ p.d3

/-- Homogeneous clause gadget
`R_k = x₀^{D - (3n+k+2)d₁ - 3d₄} y₀^{(3n+k+2)d₁} ∏_{r=1}^3 (y_{j_r} + a_{k,j_r} x_{j_r})^{d₄}`. -/
@[expose] noncomputable def homClausePoly (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) (k : ℕ) (c : Clause3) :
    MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
  if h : ψ.numVars = 0 then 0 else
  let n := ψ.numVars
  let j1 : Fin n := ⟨min c.l1.1 (n - 1), by omega⟩
  let j2 : Fin n := ⟨min c.l2.1 (n - 1), by omega⟩
  let j3 : Fin n := ⟨min c.l3.1 (n - 1), by omega⟩
  X (homVarX0 n) ^ (homTotalDeg ψ p - (3 * n + k + 2) * p.d1 - 3 * p.d4) *
    X (homVarY0 n) ^ ((3 * n + k + 2) * p.d1) *
    ((X (homVarY j1) + C (literalCoeff F c.l1.2) * X (homVarX j1)) ^ p.d4 *
     (X (homVarY j2) + C (literalCoeff F c.l2.2) * X (homVarX j2)) ^ p.d4 *
     (X (homVarY j3) + C (literalCoeff F c.l3.2) * X (homVarX j3)) ^ p.d4)

/-- Homogeneous gadget polynomial
`f = homTopTerm + ∑ i, (homQ1 + homQ2 + homQ3) + ∑ k, homClausePoly`. -/
@[expose] noncomputable def homEtSparsePoly (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) : MvPolynomial (Fin (2 * ψ.numVars + 2)) F :=
  homTopTerm F ψ p +
    (∑ i : Fin ψ.numVars, (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)) +
    ∑ k ∈ Finset.range ψ.clauses.length,
      homClausePoly F ψ p k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)

/-- Target sparsity bound `1 + n (d₃ + 3) + m (d₄ + 1)^2` for `HomETsparse` and `HomGapETsparse`. -/
@[expose] def homEtTargetSparsity (ψ : Normalized3CNF) (p : HomETSparseParams) : ℕ :=
  1 + ψ.numVars * (p.d3 + 3) + ψ.clauses.length * (p.d4 + 1) ^ 2

/-- Defining equation for `homVarX0`. -/
theorem homVarX0_spec (n : ℕ) : homVarX0 n = ⟨0, by omega⟩ := rfl

/-- Defining equation for `homVarY0`. -/
theorem homVarY0_spec (n : ℕ) : homVarY0 n = ⟨1, by omega⟩ := rfl

/-- Defining equation for `homVarX`. -/
theorem homVarX_spec {n : ℕ} (i : Fin n) : homVarX i = ⟨2 + i.1, by omega⟩ := rfl

/-- Defining equation for `homVarY`. -/
theorem homVarY_spec {n : ℕ} (i : Fin n) : homVarY i = ⟨2 + n + i.1, by omega⟩ := rfl

/-- Defining equation for `homTotalDeg`. -/
theorem homTotalDeg_spec (ψ : Normalized3CNF) (p : HomETSparseParams) :
    homTotalDeg ψ p = (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 := rfl

/-- Defining equation for `homTopTerm`. -/
theorem homTopTerm_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF) (p : HomETSparseParams) :
    homTopTerm F ψ p =
      X (homVarX0 ψ.numVars) ^ p.d1 * X (homVarY0 ψ.numVars) ^ (homTotalDeg ψ p - p.d1) := rfl

/-- Defining equation for `homQ1`. -/
theorem homQ1_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF) (p : HomETSparseParams)
    (i : Fin ψ.numVars) :
    homQ1 F ψ p i =
      X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ p - (3 * i.1 + 2) * p.d1 - p.d2) *
        X (homVarY0 ψ.numVars) ^ ((3 * i.1 + 2) * p.d1) * X (homVarX i) ^ p.d2 := rfl

/-- Defining equation for `homQ2`. -/
theorem homQ2_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF) (p : HomETSparseParams)
    (i : Fin ψ.numVars) :
    homQ2 F ψ p i =
      X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ p - (3 * i.1 + 3) * p.d1 - p.d3) *
        X (homVarY0 ψ.numVars) ^ ((3 * i.1 + 3) * p.d1) * X (homVarY i) ^ p.d3 := rfl

/-- Defining equation for `homQ3`. -/
theorem homQ3_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF) (p : HomETSparseParams)
    (i : Fin ψ.numVars) :
    homQ3 F ψ p i =
      X (homVarX0 ψ.numVars) ^ (homTotalDeg ψ p - (3 * i.1 + 4) * p.d1 - p.d3) *
        X (homVarY0 ψ.numVars) ^ ((3 * i.1 + 4) * p.d1) *
        (X (homVarY i) + X (homVarX i)) ^ p.d3 := rfl

/-- Defining equation for `homClausePoly`. -/
theorem homClausePoly_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF) (p : HomETSparseParams)
    (k : ℕ) (c : Clause3) :
    homClausePoly F ψ p k c =
      if h : ψ.numVars = 0 then 0 else
      let n := ψ.numVars
      let j1 : Fin n := ⟨min c.l1.1 (n - 1), by omega⟩
      let j2 : Fin n := ⟨min c.l2.1 (n - 1), by omega⟩
      let j3 : Fin n := ⟨min c.l3.1 (n - 1), by omega⟩
      X (homVarX0 n) ^ (homTotalDeg ψ p - (3 * n + k + 2) * p.d1 - 3 * p.d4) *
        X (homVarY0 n) ^ ((3 * n + k + 2) * p.d1) *
        ((X (homVarY j1) + C (literalCoeff F c.l1.2) * X (homVarX j1)) ^ p.d4 *
         (X (homVarY j2) + C (literalCoeff F c.l2.2) * X (homVarX j2)) ^ p.d4 *
         (X (homVarY j3) + C (literalCoeff F c.l3.2) * X (homVarX j3)) ^ p.d4) := rfl

/-- Defining equation for `homEtSparsePoly`. -/
theorem homEtSparsePoly_spec (F : Type*) [CommRing F] (ψ : Normalized3CNF)
    (p : HomETSparseParams) :
    homEtSparsePoly F ψ p =
      homTopTerm F ψ p +
        (∑ i : Fin ψ.numVars, (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)) +
        ∑ k ∈ Finset.range ψ.clauses.length,
          homClausePoly F ψ p k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩) := rfl

/-- Defining equation for `homEtTargetSparsity`. -/
theorem homEtTargetSparsity_spec (ψ : Normalized3CNF) (p : HomETSparseParams) :
    homEtTargetSparsity ψ p =
      1 + ψ.numVars * (p.d3 + 3) + ψ.clauses.length * (p.d4 + 1) ^ 2 := rfl

/-- Parameter validity conditions for `homEtSparsePoly`. -/
structure ValidHomETSparseParams (ψ : Normalized3CNF) (p : HomETSparseParams) : Prop where
  /-- `d₂ + 1 ≤ d₁`. -/
  d2_lt_d1 : p.d2 + 1 ≤ p.d1
  /-- `d₃ + 1 ≤ d₁`. -/
  d3_lt_d1 : p.d3 + 1 ≤ p.d1
  /-- `3 d₄ + 1 ≤ d₁`. -/
  three_d4_lt_d1 : 3 * p.d4 + 1 ≤ p.d1
  /-- `2 d₃ ≤ d₂`. -/
  two_d3_le_d2 : 2 * p.d3 ≤ p.d2
  /-- `m (d₄ + 1)^2 + 1 ≤ d₃`. -/
  d3_ge : ψ.clauses.length * (p.d4 + 1) ^ 2 + 1 ≤ p.d3
  /-- `m ≤ d₄`. -/
  d4_ge : ψ.clauses.length ≤ p.d4

end HomGadgets

/-! ### Homogeneity, Divisibility, Sparsity Bounds, Forward and Reverse Trichotomy -/

section HomProperties

variable (F : Type*) [Field F]

/-- Degree bounds on `v₀` for `(C α₀ * X u₀) ^ a * (C β₀ * X v₀) ^ b * g` when `u₀ ≠ v₀`. -/
theorem hom_degree_bounds_of_two_pows {σ : Type*} {u₀ v₀ : σ} (huv : u₀ ≠ v₀)
    {α₀ β₀ : F} (_hα₀ : α₀ ≠ 0) (_hβ₀ : β₀ ≠ 0) {a b D : ℕ} {g : MvPolynomial σ F}
    (hg : g.totalDegree ≤ D) :
    ∀ m ∈ ((C α₀ * X u₀) ^ a * (C β₀ * X v₀) ^ b * g).support,
      b ≤ m v₀ ∧ m v₀ ≤ b + D := by
  classical
  have hrewrite : (C α₀ * X u₀) ^ a * (C β₀ * X v₀) ^ b * g =
      C (β₀ ^ b) * X v₀ ^ b * (C (α₀ ^ a) * X u₀ ^ a * g) := by
    simp only [mul_pow, ← C_pow]; ring
  intro m hm
  rw [hrewrite] at hm
  have hm_sum := support_mul _ _ hm
  rcases Finset.mem_add.mp hm_sum with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have hm₁' := Finset.mem_singleton.mp (support_monomial_subset (by
    rwa [X_pow_eq_monomial, C_mul_monomial, mul_one] at hm₁))
  subst hm₁'
  have hm₂_sum := support_mul _ _ hm₂
  rcases Finset.mem_add.mp hm₂_sum with ⟨m₃, hm₃, m₄, hm₄, rfl⟩
  have hm₃' := Finset.mem_singleton.mp (support_monomial_subset (by
    rwa [X_pow_eq_monomial, C_mul_monomial, mul_one] at hm₃))
  subst hm₃'
  simp only [Finsupp.add_apply, Finsupp.single_apply, huv, ↓reduceIte, zero_add]
  have hm₄v : m₄ v₀ ≤ D := by
    have h1 : m₄.degree ≤ g.totalDegree := le_totalDegree hm₄
    have h2 : m₄ v₀ ≤ m₄.degree := by
      by_cases h0 : m₄ v₀ = 0
      · exact h0 ▸ Nat.zero_le _
      · rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    exact (h2.trans h1).trans hg
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left hm₄v _⟩

/-- Sparsity is preserved under multiplication by `(C α₀ * X u₀) ^ a * (C β₀ * X v₀) ^ b`. -/
theorem sparsity_two_pows_mul {σ : Type*} {u₀ v₀ : σ}
    {α₀ β₀ : F} (hα₀ : α₀ ≠ 0) (hβ₀ : β₀ ≠ 0) (a b : ℕ) (g : MvPolynomial σ F) :
    sparsity ((C α₀ * X u₀) ^ a * (C β₀ * X v₀) ^ b * g) = sparsity g := by
  have hrewrite : (C α₀ * X u₀) ^ a * (C β₀ * X v₀) ^ b * g =
      monomial (Finsupp.single u₀ a + Finsupp.single v₀ b) (α₀ ^ a * β₀ ^ b) * g := by
    rw [mul_pow, mul_pow, ← C_pow, ← C_pow, X_pow_eq_monomial, X_pow_eq_monomial,
      C_mul_monomial, C_mul_monomial, mul_one, mul_one, monomial_mul_monomial]
  rw [hrewrite]
  exact sparsity_monomial_mul _ (mul_ne_zero (pow_ne_zero a hα₀) (pow_ne_zero b hβ₀)) g

/-- `homEtSparsePoly F ψ p` is homogeneous of degree `homTotalDeg ψ p`. -/
theorem homEtSparsePoly_isHomogeneous {ψ : Normalized3CNF} {p : HomETSparseParams}
    (hwf : ψ.WellFormed 3) (hv : ValidHomETSparseParams ψ p) :
    (homEtSparsePoly F ψ p).IsHomogeneous (homTotalDeg ψ p) := by
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hd2 : p.d2 ≤ p.d1 := by have := hv.d2_lt_d1; omega
  have hd3 : p.d3 ≤ p.d1 := by have := hv.d3_lt_d1; omega
  have hd4 : 3 * p.d4 ≤ p.d1 := by have := hv.three_d4_lt_d1; omega
  have hXpow : ∀ (v : Fin (2 * ψ.numVars + 2)) (e : ℕ),
      ((X v : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) ^ e).IsHomogeneous e := fun v e ↦ by
    simpa [one_mul] using (isHomogeneous_X F v).pow e
  have cast_hom : ∀ {g : MvPolynomial (Fin (2 * ψ.numVars + 2)) F} {a b : ℕ},
      a = b → g.IsHomogeneous a → g.IsHomogeneous b := fun hab hg ↦ hab ▸ hg
  have hD_top : p.d1 + (homTotalDeg ψ p - p.d1) = homTotalDeg ψ p := by
    dsimp only [homTotalDeg]
    have : 1 * p.d1 ≤ (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
  · dsimp only [homTopTerm]
    exact cast_hom hD_top ((hXpow _ p.d1).mul (hXpow _ _))
  · refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    have hi_mul : (3 * i.1 + 4) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
      Nat.mul_le_mul_right _ (by omega)
    have hD_big : (3 * ψ.numVars + 1) * p.d1 + p.d1 ≤ homTotalDeg ψ p := by
      dsimp only [homTotalDeg]
      rw [show (3 * ψ.numVars + 1) * p.d1 + p.d1 = (3 * ψ.numVars + 2) * p.d1 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h32 : (3 * i.1 + 2) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
      Nat.mul_le_mul_right _ (by omega)
    have h33 : (3 * i.1 + 3) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
      Nat.mul_le_mul_right _ (by omega)
    refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
    · dsimp only [homQ1]
      have hdeg : homTotalDeg ψ p - (3 * i.1 + 2) * p.d1 - p.d2 + (3 * i.1 + 2) * p.d1 + p.d2 =
          homTotalDeg ψ p := by omega
      exact cast_hom hdeg (((hXpow _ _).mul (hXpow _ _)).mul (hXpow _ _))
    · dsimp only [homQ2]
      have hdeg : homTotalDeg ψ p - (3 * i.1 + 3) * p.d1 - p.d3 + (3 * i.1 + 3) * p.d1 + p.d3 =
          homTotalDeg ψ p := by omega
      exact cast_hom hdeg (((hXpow _ _).mul (hXpow _ _)).mul (hXpow _ _))
    · dsimp only [homQ3]
      have hdeg : homTotalDeg ψ p - (3 * i.1 + 4) * p.d1 - p.d3 + (3 * i.1 + 4) * p.d1 + p.d3 =
          homTotalDeg ψ p := by omega
      have hlin : IsLinearForm (X (homVarY i) + X (homVarX i) : MvPolynomial _ F) :=
        (isHomogeneous_X F _).add (isHomogeneous_X F _)
      exact cast_hom hdeg (((hXpow _ _).mul (hXpow _ _)).mul
        (by simpa [one_mul] using hlin.pow p.d3))
  · refine IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    dsimp only [homClausePoly]
    split_ifs with hn0
    · exact isHomogeneous_zero _ _ _
    · have hk_mul : (3 * ψ.numVars + k + 2) * p.d1 ≤
          (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
        Nat.mul_le_mul_right _ (by omega)
      have hD_big : (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4 ≤
          homTotalDeg ψ p := by
        dsimp only [homTotalDeg]
        have hmul : (3 * ψ.numVars + ψ.clauses.length + 2) * p.d1 ≤
            (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hdeg : homTotalDeg ψ p - (3 * ψ.numVars + k + 2) * p.d1 - 3 * p.d4 +
          (3 * ψ.numVars + k + 2) * p.d1 + (p.d4 + p.d4 + p.d4) = homTotalDeg ψ p := by omega
      have hfac : ∀ (j : Fin ψ.numVars) (pol : Bool),
          ((X (homVarY j) + C (literalCoeff F pol) * X (homVarX j) : MvPolynomial _ F) ^
            p.d4).IsHomogeneous p.d4 := by
        intro j pol
        have hlin : IsLinearForm
            (X (homVarY j) + C (literalCoeff F pol) * X (homVarX j) : MvPolynomial _ F) :=
          (isHomogeneous_X F _).add (isHomogeneous_C_mul (isHomogeneous_X F _) _)
        simpa [one_mul] using hlin.pow p.d4
      exact cast_hom hdeg (((hXpow _ _).mul (hXpow _ _)).mul
        (((hfac _ _).mul (hfac _ _)).mul (hfac _ _)))

/-- Divisibility of `homEtSparsePoly F ψ p` by `X x₀ ^ d₁` and `X y₀ ^ d₁`. -/
theorem homEtSparsePoly_dvd_X_pow {ψ : Normalized3CNF} {p : HomETSparseParams}
    (hwf : ψ.WellFormed 3) (hv : ValidHomETSparseParams ψ p) :
    X (homVarX0 ψ.numVars) ^ p.d1 ∣ homEtSparsePoly F ψ p ∧
      X (homVarY0 ψ.numVars) ^ p.d1 ∣ homEtSparsePoly F ψ p := by
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hd2 : p.d2 ≤ p.d1 := by have := hv.d2_lt_d1; omega
  have hd3 : p.d3 ≤ p.d1 := by have := hv.d3_lt_d1; omega
  have hd4 : 3 * p.d4 ≤ p.d1 := by have := hv.three_d4_lt_d1; omega
  have hy0_top : p.d1 ≤ homTotalDeg ψ p - p.d1 := by
    dsimp only [homTotalDeg]
    have : 2 * p.d1 ≤ (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  constructor
  · refine dvd_add (dvd_add ?_ ?_) ?_
    · exact dvd_mul_of_dvd_left dvd_rfl _
    · refine Finset.dvd_sum fun i _ ↦ ?_
      have hi_mul : (3 * i.1 + 4) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
        Nat.mul_le_mul_right _ (by omega)
      have hD_big : (3 * ψ.numVars + 1) * p.d1 + 3 * p.d1 ≤ homTotalDeg ψ p := by
        dsimp only [homTotalDeg]
        rw [← add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have h32 : (3 * i.1 + 2) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
        Nat.mul_le_mul_right _ (by omega)
      have h33 : (3 * i.1 + 3) * p.d1 ≤ (3 * i.1 + 4) * p.d1 :=
        Nat.mul_le_mul_right _ (by omega)
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    · refine Finset.dvd_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      dsimp only [homClausePoly]
      split_ifs with hn0
      · exact dvd_zero _
      · have hk_mul : (3 * ψ.numVars + k + 2) * p.d1 ≤
            (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have hD_big : (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d1 ≤
            homTotalDeg ψ p := by
          dsimp only [homTotalDeg]
          rw [← add_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  · refine dvd_add (dvd_add ?_ ?_) ?_
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ hy0_top) _
    · refine Finset.dvd_sum fun i _ ↦ ?_
      have h12 : p.d1 ≤ (3 * i.1 + 2) * p.d1 := Nat.le_mul_of_pos_left _ (by omega)
      have h13 : p.d1 ≤ (3 * i.1 + 3) * p.d1 := Nat.le_mul_of_pos_left _ (by omega)
      have h14 : p.d1 ≤ (3 * i.1 + 4) * p.d1 := Nat.le_mul_of_pos_left _ (by omega)
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ h12) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ h13) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ h14) _) _
    · refine Finset.dvd_sum fun k _ ↦ ?_
      dsimp only [homClausePoly]
      split_ifs with hn0
      · exact dvd_zero _
      · have hk_ge : p.d1 ≤ (3 * ψ.numVars + k + 2) * p.d1 :=
          Nat.le_mul_of_pos_left _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hk_ge) _) _

/-- Invertible linear map `A_u` of Proposition 36:
`x₀ ↦ x₀`, `y₀ ↦ y₀`, `xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ - uᵢ xᵢ`. -/
noncomputable def homForwardMatrix (n : ℕ) (u : ℕ → Bool) :
    Matrix.GeneralLinearGroup (Fin (2 * n + 2)) F :=
  let M : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F :=
    fun r c ↦ if r = c then 1
      else if 2 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 2 + n ∧ u (c.1 - 2) then -1 else 0
  let Minv : Matrix (Fin (2 * n + 2)) (Fin (2 * n + 2)) F :=
    fun r c ↦ if r = c then 1
      else if 2 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 2 + n ∧ u (c.1 - 2) then 1 else 0
  have hmul1 : M * Minv = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single r]
      · simp [M, Minv]
      · intro k _ hkr
        dsimp only [M, Minv]
        by_cases hk1 : k.1 < 2 + n
        · have hkr' : k ≠ r := hkr
          have hMinv : (if k = r then (1 : F) else if 2 + n ≤ k.1 ∧ k.1 - n = r.1 ∧
              r.1 < 2 + n ∧ u (r.1 - 2) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr'),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hMinv, mul_zero]
        · have hrk : r ≠ k := hkr.symm
          have hM : (if r = k then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 2 + n ∧ u (k.1 - 2) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hM, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc)]
      by_cases hc : 2 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 2 + n ∧ u (c.1 - 2) = true
      · have hne : c ≠ r := Ne.symm hrc
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)]
        have h1 : M r r * Minv r c = 1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have h2 : M r c * Minv c c = -1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have hrest : ∑ k ∈ (Finset.univ.erase r).erase c, M r k * Minv k c = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
          have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp only [M, Minv]
          have hMrk : (if r = k then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 2 + n ∧ u (k.1 - 2) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm), ite_eq_right_iff]
            rintro ⟨_, h2', _, _⟩
            exact False.elim (hkc (Fin.ext (by omega)))
          rw [hMrk, zero_mul]
        rw [h1, h2, hrest]; ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [M, Minv]
        by_cases hrk : r = k
        · subst hrk
          have hMinv : (if r = c then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = c.1 ∧
              c.1 < 2 + n ∧ u (c.1 - 2) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          rw [hMinv, mul_zero]
        · have hdisj : (if r = k then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 2 + n ∧ u (k.1 - 2) then -1 else 0) = 0 ∨
            (if k = c then (1 : F) else if 2 + n ≤ k.1 ∧ k.1 - n = c.1 ∧
              c.1 < 2 + n ∧ u (c.1 - 2) then 1 else 0) = 0 := by
            by_cases hkc : k = c
            · subst hkc
              left
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
            · by_cases hk1 : k.1 < 2 + n
              · right
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkc),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
              · left
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rcases hdisj with h0 | h0 <;> simp [h0]
  have hmul2 : Minv * M = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single r]
      · simp [M, Minv]
      · intro k _ hkr
        dsimp only [M, Minv]
        by_cases hk1 : k.1 < 2 + n
        · have hM : (if k = r then (1 : F) else if 2 + n ≤ k.1 ∧ k.1 - n = r.1 ∧
              r.1 < 2 + n ∧ u (r.1 - 2) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hM, mul_zero]
        · have hMinv : (if r = k then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 2 + n ∧ u (k.1 - 2) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm),
              ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hMinv, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc)]
      by_cases hc : 2 + n ≤ r.1 ∧ r.1 - n = c.1 ∧ c.1 < 2 + n ∧ u (c.1 - 2) = true
      · have hne : c ≠ r := Ne.symm hrc
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)]
        have h1 : Minv r r * M r c = -1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have h2 : Minv r c * M c c = 1 := by dsimp only [M, Minv]; simp [hrc, hc]
        have hrest : ∑ k ∈ (Finset.univ.erase r).erase c, Minv r k * M k c = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkc : k ≠ c := (Finset.mem_erase.mp hk).1
          have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp only [M, Minv]
          have hMinvrk : (if r = k then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 2 + n ∧ u (k.1 - 2) then 1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm), ite_eq_right_iff]
            rintro ⟨_, h2', _, _⟩
            exact False.elim (hkc (Fin.ext (by omega)))
          rw [hMinvrk, zero_mul]
        rw [h1, h2, hrest]; ring
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        dsimp only [M, Minv]
        by_cases hrk : r = k
        · subst hrk
          have hM : (if r = c then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = c.1 ∧
              c.1 < 2 + n ∧ u (c.1 - 2) then -1 else 0) = 0 := by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrc),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
          rw [hM, mul_zero]
        · have hdisj : (if r = k then (1 : F) else if 2 + n ≤ r.1 ∧ r.1 - n = k.1 ∧
              k.1 < 2 + n ∧ u (k.1 - 2) then 1 else 0) = 0 ∨
            (if k = c then (1 : F) else if 2 + n ≤ k.1 ∧ k.1 - n = c.1 ∧
              c.1 < 2 + n ∧ u (c.1 - 2) then -1 else 0) = 0 := by
            by_cases hkc : k = c
            · subst hkc
              left
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
            · by_cases hk1 : k.1 < 2 + n
              · right
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkc),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
              · left
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
                  ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rcases hdisj with h0 | h0 <;> simp [h0]
  ⟨M, Minv, hmul1, hmul2⟩

/-- Action of `homForwardMatrix F n u` on `homVarX0`, `homVarY0`, `homVarX`, and `homVarY`. -/
theorem linearSubst_homForwardMatrix_var (n : ℕ) (u : ℕ → Bool) :
    linearSubst (homForwardMatrix F n u).1 (X (homVarX0 n)) = X (homVarX0 n) ∧
    linearSubst (homForwardMatrix F n u).1 (X (homVarY0 n)) = X (homVarY0 n) ∧
    (∀ i : Fin n, linearSubst (homForwardMatrix F n u).1 (X (homVarX i)) = X (homVarX i)) ∧
    (∀ i : Fin n, linearSubst (homForwardMatrix F n u).1 (X (homVarY i)) =
      X (homVarY i) - (if u i.1 then 1 else 0) * X (homVarX i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [linearSubst, aeval_X, homForwardMatrix, homVarX0]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have h0 : ¬ ((⟨0, by omega⟩ : Fin (2 * n + 2)) = j) := hj.symm
      have hnot : ¬ (2 + n ≤ 0 ∧ (0 : ℕ) - n = j.1 ∧ j.1 < 2 + n ∧ u (j.1 - 2) = true) := by
        omega
      simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [linearSubst, aeval_X, homForwardMatrix, homVarY0]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro j _ hj
      have h0 : ¬ ((⟨1, by omega⟩ : Fin (2 * n + 2)) = j) := hj.symm
      have hnot : ¬ (2 + n ≤ 1 ∧ (1 : ℕ) - n = j.1 ∧ j.1 < 2 + n ∧ u (j.1 - 2) = true) := by
        omega
      simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i
    simp only [linearSubst, aeval_X, homForwardMatrix, homVarX]
    rw [Finset.sum_eq_single ⟨2 + i.1, by omega⟩]
    · simp
    · intro j _ hj
      have h0 : ¬ ((⟨2 + i.1, by omega⟩ : Fin (2 * n + 2)) = j) := hj.symm
      have hnot : ¬ (2 + n ≤ 2 + i.1 ∧ (2 + i.1) - n = j.1 ∧ j.1 < 2 + n ∧
          u (j.1 - 2) = true) := by omega
      simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i
    simp only [linearSubst, aeval_X, homForwardMatrix, homVarY, homVarX]
    by_cases hui : u i.1
    · simp only [hui, ↓reduceIte, one_mul, sub_eq_add_neg]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨2 + n + i.1, by omega⟩ :
          Fin (2 * n + 2)))]
      have hne : (⟨2 + i.1, by omega⟩ : Fin (2 * n + 2)) ≠ ⟨2 + n + i.1, by omega⟩ := by
        simp only [Fin.ext_iff, ne_eq]; omega
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ (⟨2 + i.1, by omega⟩ : Fin (2 * n + 2))⟩)]
      have hself : (if (⟨2 + n + i.1, by omega⟩ : Fin (2 * n + 2)) = ⟨2 + n + i.1, by omega⟩
          then (1 : F) else if 2 + n ≤ 2 + n + i.1 ∧ 2 + n + i.1 - n = 2 + n + i.1 ∧
            2 + n + i.1 < 2 + n ∧ u (2 + n + i.1 - 2) then -1 else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hxi : (if (⟨2 + n + i.1, by omega⟩ : Fin (2 * n + 2)) = ⟨2 + i.1, by omega⟩
          then (1 : F) else if 2 + n ≤ 2 + n + i.1 ∧ 2 + n + i.1 - n = 2 + i.1 ∧
            2 + i.1 < 2 + n ∧ u (2 + i.1 - 2) then -1 else 0) = -1 := by
        have hcond : 2 + n ≤ 2 + n + i.1 ∧ 2 + n + i.1 - n = 2 + i.1 ∧
            2 + i.1 < 2 + n ∧ u (2 + i.1 - 2) = true :=
          ⟨by omega, by omega, by omega, by simpa using hui⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne.symm),
          ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      have hrest : ∑ j ∈ (Finset.univ.erase ⟨2 + n + i.1, by omega⟩).erase
            ⟨2 + i.1, by omega⟩,
          C (if (⟨2 + n + i.1, by omega⟩ : Fin (2 * n + 2)) = j then (1 : F)
            else if 2 + n ≤ 2 + n + i.1 ∧ 2 + n + i.1 - n = j.1 ∧ j.1 < 2 + n ∧
              u (j.1 - 2) then -1 else 0) * X j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ ⟨2 + i.1, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hj2 : j ≠ ⟨2 + n + i.1, by omega⟩ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h0 : ¬ ((⟨2 + n + i.1, by omega⟩ : Fin (2 * n + 2)) = j) := hj2.symm
        have hnot : ¬ (2 + n ≤ 2 + n + i.1 ∧ 2 + n + i.1 - n = j.1 ∧ j.1 < 2 + n ∧
            u (j.1 - 2) = true) := by
          rintro ⟨_, h1, _, _⟩
          rw [show 2 + n + i.1 - n = 2 + i.1 by omega] at h1
          exact hj1 (Fin.ext h1.symm)
        simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
      rw [hself, hxi, hrest, map_one, one_mul, map_neg, map_one, neg_one_mul, add_zero]
    · simp only [hui, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
      rw [Finset.sum_eq_single ⟨2 + n + i.1, by omega⟩]
      · simp
      · intro j _ hj
        have h0 : ¬ ((⟨2 + n + i.1, by omega⟩ : Fin (2 * n + 2)) = j) := hj.symm
        have hnot : ¬ (2 + n ≤ 2 + n + i.1 ∧ 2 + n + i.1 - n = j.1 ∧ j.1 < 2 + n ∧
            u (j.1 - 2) = true) := by
          rintro ⟨_, h1, _, h4⟩
          have hjx : j.1 - 2 = i.1 := by omega
          rw [hjx] at h4; exact hui h4
        simp only [h0, hnot, ↓reduceIte, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Proposition 36 (Homogeneous forward completeness): if `ψ` is well-formed and satisfied by `u`,
then `affineSubst (homForwardMatrix F ψ.numVars u).1 0 (homEtSparsePoly F ψ p)` has sparsity
at most `homEtTargetSparsity ψ p`. -/
theorem homEtSparsePoly_forward {ψ : Normalized3CNF} {p : HomETSparseParams}
    (hwf : ψ.WellFormed 3) {u : ℕ → Bool} (hsat : ψ.eval u = true) :
    sparsity (affineSubst (homForwardMatrix F ψ.numVars u).1 0 (homEtSparsePoly F ψ p)) ≤
      homEtTargetSparsity ψ p := by
  classical
  let A := homForwardMatrix F ψ.numVars u
  rw [affineSubst_zero]
  obtain ⟨hAx0, hAy0, hAx, hAy⟩ := linearSubst_homForwardMatrix_var F ψ.numVars u
  change linearSubst A.1 (X (homVarX0 ψ.numVars)) = X (homVarX0 ψ.numVars) at hAx0
  change linearSubst A.1 (X (homVarY0 ψ.numVars)) = X (homVarY0 ψ.numVars) at hAy0
  change ∀ i : Fin ψ.numVars, linearSubst A.1 (X (homVarX i)) = X (homVarX i) at hAx
  change ∀ i : Fin ψ.numVars, linearSubst A.1 (X (homVarY i)) =
    X (homVarY i) - (if u i.1 then 1 else 0) * X (homVarX i) at hAy
  have hmul_sp : ∀ (a b : ℕ) (g : MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
      sparsity (X (homVarX0 ψ.numVars) ^ a * X (homVarY0 ψ.numVars) ^ b * g) = sparsity g := by
    intro a b g
    have h1 : (X (homVarX0 ψ.numVars) : MvPolynomial _ F) ^ a * X (homVarY0 ψ.numVars) ^ b * g =
        monomial (Finsupp.single (homVarX0 ψ.numVars) a +
          Finsupp.single (homVarY0 ψ.numVars) b) (1 : F) * g := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [h1]
    exact sparsity_monomial_mul _ one_ne_zero g
  have hterm_top : sparsity (linearSubst A.1 (homTopTerm F ψ p)) ≤ 1 := by
    dsimp only [homTopTerm]
    rw [map_mul, map_pow, map_pow, hAx0, hAy0, ← mul_one (X (homVarX0 _) ^ _ * X (homVarY0 _) ^ _),
      hmul_sp, show (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) = monomial 0 1 from rfl,
      sparsity_monomial one_ne_zero]
  have hQ_sp : ∀ i : Fin ψ.numVars,
      sparsity (linearSubst A.1 (homQ1 F ψ p i)) ≤ 1 ∧
      sparsity (linearSubst A.1 (homQ2 F ψ p i) + linearSubst A.1 (homQ3 F ψ p i)) ≤
        p.d3 + 2 := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp only [homQ1]
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, hAx0, hAy0, hAx i, hmul_sp]
      exact sparsity_X_pow_le _ _
    · refine (sparsity_add_le _ _).trans ?_
      dsimp only [homQ2, homQ3]
      simp only [map_mul, map_pow, map_add, hAx0, hAy0, hAx i, hAy i, hmul_sp]
      by_cases hui : u i.1
      · simp only [hui, ↓reduceIte, one_mul]
        have hlin3 : X (homVarY i) - X (homVarX i) + X (homVarX i) =
            (X (homVarY i) : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) := by ring
        rw [hlin3]
        have h2 : sparsity ((X (homVarY i) - X (homVarX i) : MvPolynomial _ F) ^ p.d3) ≤
            p.d3 + 1 := by
          simpa [C_1, C_neg, sub_eq_add_neg] using
            sparsity_two_var_pow_le (F := F) (1 : F) (-1 : F)
              (v₁ := homVarY i) (v₂ := homVarX i) (d := p.d3)
        have h3 := sparsity_X_pow_le (R := F) (homVarY i) p.d3
        omega
      · simp only [hui, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero]
        have h2 := sparsity_X_pow_le (R := F) (homVarY i) p.d3
        have h3 : sparsity ((X (homVarY i) + X (homVarX i) : MvPolynomial _ F) ^ p.d3) ≤
            p.d3 + 1 := by
          simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F) (1 : F)
            (v₁ := homVarY i) (v₂ := homVarX i) (d := p.d3)
        omega
  have hR_sp : ∀ k ∈ Finset.range ψ.clauses.length,
      sparsity (linearSubst A.1 (homClausePoly F ψ p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))) ≤ (p.d4 + 1) ^ 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
    have hc_mem : c ∈ ψ.clauses := by
      dsimp only [c]
      rw [list_getD_eq_getElem _ _ _ hk]
      exact List.getElem_mem hk
    have hn3 : 3 ≤ ψ.numVars := hwf.2.1
    have hn0 : ψ.numVars ≠ 0 := by omega
    have hc_wf := hwf.2.2.2.1 c hc_mem
    let j1 : Fin ψ.numVars := ⟨min c.l1.1 (ψ.numVars - 1), by omega⟩
    let j2 : Fin ψ.numVars := ⟨min c.l2.1 (ψ.numVars - 1), by omega⟩
    let j3 : Fin ψ.numVars := ⟨min c.l3.1 (ψ.numVars - 1), by omega⟩
    have hj1 : j1.1 = c.l1.1 := Nat.min_eq_left (by omega)
    have hj2 : j2.1 = c.l2.1 := Nat.min_eq_left (by omega)
    have hj3 : j3.1 = c.l3.1 := Nat.min_eq_left (by omega)
    have hsat_k : c.eval u = true := by
      rw [Normalized3CNF.eval_spec, List.all_eq_true] at hsat
      exact hsat c hc_mem
    have hfac_rw : ∀ (j : Fin ψ.numVars) (pol : Bool),
        linearSubst A.1 ((X (homVarY j) + C (literalCoeff F pol) * X (homVarX j)) ^ p.d4) =
          (X (homVarY j) + C (literalCoeff F pol - if u j.1 then 1 else 0) * X (homVarX j)) ^
            p.d4 := by
      intro j pol
      rw [map_pow, map_add, map_mul, algHom_C, algebraMap_eq, hAx j, hAy j, map_sub]
      by_cases hu : u j.1
      · simp only [hu, ↓reduceIte, map_one, one_mul]; ring
      · simp only [hu, Bool.false_eq_true, ↓reduceIte, zero_mul, map_zero, sub_zero]
    have hfac_sp : ∀ (j : Fin ψ.numVars) (pol : Bool),
        sparsity ((X (homVarY j) + C (literalCoeff F pol - if u j.1 then 1 else 0) *
          X (homVarX j)) ^ p.d4) ≤ p.d4 + 1 := by
      intro j pol
      simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F)
        (literalCoeff F pol - if u j.1 then 1 else 0) (v₁ := homVarY j) (v₂ := homVarX j)
        (d := p.d4)
    have hfac_zero : ∀ (j : Fin ψ.numVars) (pol : Bool), u j.1 = pol →
        sparsity ((X (homVarY j) + C (literalCoeff F pol - if u j.1 then 1 else 0) *
          X (homVarX j)) ^ p.d4) ≤ 1 := by
      intro j pol heq
      have h0 : literalCoeff F pol - (if u j.1 then (1 : F) else 0) = 0 := by
        rw [heq]; cases pol <;> simp [literalCoeff_spec]
      rw [h0, map_zero, zero_mul, add_zero]
      exact sparsity_X_pow_le _ _
    dsimp only [c, homClausePoly]
    split_ifs with hzero
    · exfalso; exact hn0 hzero
    · rw [map_mul, map_mul, map_pow, map_pow, hAx0, hAy0, hmul_sp, map_mul, map_mul,
        hfac_rw, hfac_rw, hfac_rw]
      simp only [Clause3.eval_spec, Bool.or_eq_true, beq_iff_eq] at hsat_k
      rcases hsat_k with (h1 | h2) | h3
      · have hs1 := hfac_zero j1 c.l1.2 (by rw [hj1]; exact h1)
        have hs2 := hfac_sp j2 c.l2.2
        have hs3 := hfac_sp j3 c.l3.2
        calc sparsity (_ * _ * _)
            ≤ (sparsity _ * sparsity _) * sparsity _ :=
              (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
          _ ≤ (1 * (p.d4 + 1)) * (p.d4 + 1) := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
          _ = (p.d4 + 1) ^ 2 := by ring
      · have hs1 := hfac_sp j1 c.l1.2
        have hs2 := hfac_zero j2 c.l2.2 (by rw [hj2]; exact h2)
        have hs3 := hfac_sp j3 c.l3.2
        calc sparsity (_ * _ * _)
            ≤ (sparsity _ * sparsity _) * sparsity _ :=
              (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
          _ ≤ ((p.d4 + 1) * 1) * (p.d4 + 1) := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
          _ = (p.d4 + 1) ^ 2 := by ring
      · have hs1 := hfac_sp j1 c.l1.2
        have hs2 := hfac_sp j2 c.l2.2
        have hs3 := hfac_zero j3 c.l3.2 (by rw [hj3]; exact h3)
        calc sparsity (_ * _ * _)
            ≤ (sparsity _ * sparsity _) * sparsity _ :=
              (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
          _ ≤ ((p.d4 + 1) * (p.d4 + 1)) * 1 := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
          _ = (p.d4 + 1) ^ 2 := by ring
  dsimp only [homEtSparsePoly, homEtTargetSparsity]
  rw [map_add, map_add, map_sum, map_sum]
  have hsum_q : sparsity (∑ i : Fin ψ.numVars,
      linearSubst A.1 (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)) ≤
      ψ.numVars * (p.d3 + 3) := by
    refine (sparsity_sum_le _ _).trans ?_
    calc ∑ i : Fin ψ.numVars,
          sparsity (linearSubst A.1
            (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i))
        ≤ ∑ _i : Fin ψ.numVars, (p.d3 + 3) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_add, map_add, add_assoc]
          refine (sparsity_add_le _ _).trans ?_
          have := (hQ_sp i).1
          have := (hQ_sp i).2
          omega
      _ = ψ.numVars * (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
  have hsum_r : sparsity (∑ k ∈ Finset.range ψ.clauses.length,
      linearSubst A.1 (homClausePoly F ψ p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))) ≤
      ψ.clauses.length * (p.d4 + 1) ^ 2 := by
    refine (sparsity_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range ψ.clauses.length, _
        ≤ ∑ _k ∈ Finset.range ψ.clauses.length, (p.d4 + 1) ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ hR_sp k hk
      _ = ψ.clauses.length * (p.d4 + 1) ^ 2 := by simp [Finset.sum_const, smul_eq_mul]
  exact ((sparsity_add_le _ _).trans (Nat.add_le_add_right (sparsity_add_le _ _) _)).trans
    (Nat.add_le_add (Nat.add_le_add hterm_top hsum_q) hsum_r)

/-- Observation 35 (Homogeneous input sparsity bounds) and `homEtSparsePoly F ψ p ≠ 0`. -/
theorem homEtSparsePoly_sparsity_bounds {ψ : Normalized3CNF} {p : HomETSparseParams}
    (hwf : ψ.WellFormed 3) (hv : ValidHomETSparseParams ψ p) :
    homEtSparsePoly F ψ p ≠ 0 ∧
      2 ≤ sparsity (homEtSparsePoly F ψ p) ∧
      sparsity (homEtSparsePoly F ψ p) ≤
        1 + ψ.numVars * (p.d3 + 3) + ψ.clauses.length * (p.d4 + 1) ^ 3 := by
  classical
  have hn : 3 ≤ ψ.numVars := hwf.2.1
  have hm : 1 ≤ ψ.clauses.length := hwf.2.2.1
  have hmul_sp : ∀ (a b : ℕ) (g : MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
      sparsity (X (homVarX0 ψ.numVars) ^ a * X (homVarY0 ψ.numVars) ^ b * g) = sparsity g := by
    intro a b g
    have h1 : (X (homVarX0 ψ.numVars) : MvPolynomial _ F) ^ a * X (homVarY0 ψ.numVars) ^ b * g =
        monomial (Finsupp.single (homVarX0 ψ.numVars) a +
          Finsupp.single (homVarY0 ψ.numVars) b) (1 : F) * g := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [h1]
    exact sparsity_monomial_mul _ one_ne_zero g
  let m₀ : Fin (2 * ψ.numVars + 2) →₀ ℕ :=
    Finsupp.single (homVarX0 ψ.numVars) p.d1 +
      Finsupp.single (homVarY0 ψ.numVars) (homTotalDeg ψ p - p.d1)
  let i0 : Fin ψ.numVars := ⟨0, by omega⟩
  let m₁ : Fin (2 * ψ.numVars + 2) →₀ ℕ :=
    Finsupp.single (homVarX0 ψ.numVars) (homTotalDeg ψ p - 2 * p.d1 - p.d2) +
      Finsupp.single (homVarY0 ψ.numVars) (2 * p.d1) +
      Finsupp.single (homVarX i0) p.d2
  have hd_pos : 0 < p.d1 := by have := hv.three_d4_lt_d1; omega
  have hD_min : 4 * p.d1 ≤ homTotalDeg ψ p := by
    dsimp only [homTotalDeg]; exact Nat.mul_le_mul_right _ (by omega)
  have hne01 : m₀ ≠ m₁ := by
    intro h
    have hy := Finsupp.ext_iff.mp h (homVarY0 ψ.numVars)
    have hx0 : homVarX0 ψ.numVars ≠ homVarY0 ψ.numVars := homVarX0_ne_homVarY0 _
    have hxi0 : homVarX i0 ≠ homVarY0 ψ.numVars := (homVarY0_ne_homVarX i0).symm
    simp only [m₀, m₁, Finsupp.add_apply, Finsupp.single_apply, hx0, hxi0, ↓reduceIte,
      zero_add, add_zero] at hy
    dsimp only [homTotalDeg] at hy
    have hge : 14 * p.d1 ≤ (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcoeff_add : ∀ (p q : MvPolynomial (Fin (2 * ψ.numVars + 2)) F)
      (m : Fin (2 * ψ.numVars + 2) →₀ ℕ), (p + q).coeff m = p.coeff m + q.coeff m :=
    fun p q m ↦ DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
  have hm₀_mem : m₀ ∈ (homEtSparsePoly F ψ p).support := by
    have hdeg_lt : ∀ m ∈ ((∑ i : Fin ψ.numVars,
        (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)) +
        ∑ k ∈ Finset.range ψ.clauses.length,
          homClausePoly F ψ p k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)).support,
        m (homVarY0 ψ.numVars) ≤ (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 + 3 * p.d4 := by
      intro m hm_s
      have hdeg_lin : ∀ (ℓ : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) (d : ℕ),
          IsLinearForm ℓ → (ℓ ^ d).totalDegree ≤ d := fun ℓ d hℓ ↦ by
        simpa [mul_one] using (hℓ.pow d).totalDegree_le
      rcases Finset.mem_union.mp (support_add hm_s) with hq | hr
      · rcases Finset.mem_biUnion.mp (support_sum hq) with ⟨i, _, hi⟩
        have hy_q1 : ∀ m' ∈ (homQ1 F ψ p i).support, m' (homVarY0 ψ.numVars) ≤
            (3 * i.1 + 2) * p.d1 + p.d2 := fun m' hm' ↦
          (hom_degree_bounds_of_two_pows F (homVarX0_ne_homVarY0 _) one_ne_zero one_ne_zero
            (hdeg_lin _ p.d2 (isHomogeneous_X F (homVarX i))) m'
            (by simpa [homQ1] using hm')).2
        have hy_q2 : ∀ m' ∈ (homQ2 F ψ p i).support, m' (homVarY0 ψ.numVars) ≤
            (3 * i.1 + 3) * p.d1 + p.d3 := fun m' hm' ↦
          (hom_degree_bounds_of_two_pows F (homVarX0_ne_homVarY0 _) one_ne_zero one_ne_zero
            (hdeg_lin _ p.d3 (isHomogeneous_X F (homVarY i))) m'
            (by simpa [homQ2] using hm')).2
        have hy_q3 : ∀ m' ∈ (homQ3 F ψ p i).support, m' (homVarY0 ψ.numVars) ≤
            (3 * i.1 + 4) * p.d1 + p.d3 := fun m' hm' ↦
          (hom_degree_bounds_of_two_pows F (homVarX0_ne_homVarY0 _) one_ne_zero one_ne_zero
            (hdeg_lin _ p.d3 ((isHomogeneous_X F (homVarY i)).add
              (isHomogeneous_X F (homVarX i)))) m'
            (by simpa [homQ3] using hm')).2
        have hmul1 : (3 * i.1 + 2) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul2 : (3 * i.1 + 3) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul3 : (3 * i.1 + 4) * p.d1 ≤ (3 * ψ.numVars + 1) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        have hm_step : (3 * ψ.numVars + 1) * p.d1 + p.d1 ≤
            (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 := by nlinarith
        have := hv.d2_lt_d1; have := hv.d3_lt_d1
        rcases Finset.mem_union.mp (support_add hi) with h12 | h3
        · rcases Finset.mem_union.mp (support_add h12) with h1 | h2
          · have := hy_q1 m h1; omega
          · have := hy_q2 m h2; omega
        · have := hy_q3 m h3; omega
      · rcases Finset.mem_biUnion.mp (support_sum hr) with ⟨k, hk, hmk⟩
        rw [Finset.mem_range] at hk
        let clamp : ℕ → Fin ψ.numVars := fun idx ↦
          ⟨min idx (ψ.numVars - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)⟩
        dsimp only [homClausePoly] at hmk
        split_ifs at hmk with hn0
        · simp at hmk
        · have hlin_deg : ∀ (j : Fin ψ.numVars) (pol : Bool),
              ((X (homVarY j) + C (literalCoeff F pol) * X (homVarX j) :
                MvPolynomial _ F) ^ p.d4).totalDegree ≤ p.d4 := fun j pol ↦ by
            simpa [mul_one] using (((isHomogeneous_X F _).add
              (isHomogeneous_C_mul (isHomogeneous_X F _) _)).pow p.d4).totalDegree_le
          have hy_r : m (homVarY0 ψ.numVars) ≤ (3 * ψ.numVars + k + 2) * p.d1 + 3 * p.d4 := by
            let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
            have hdeg3 :
                (((X (homVarY (clamp c.l1.1)) + C (literalCoeff F c.l1.2) *
                    X (homVarX (clamp c.l1.1))) ^ p.d4 *
                  (X (homVarY (clamp c.l2.1)) + C (literalCoeff F c.l2.2) *
                    X (homVarX (clamp c.l2.1))) ^ p.d4 *
                  (X (homVarY (clamp c.l3.1)) + C (literalCoeff F c.l3.2) *
                    X (homVarX (clamp c.l3.1))) ^ p.d4 : MvPolynomial _ F)).totalDegree ≤
                  3 * p.d4 := by
              have h1 := hlin_deg (clamp c.l1.1) c.l1.2
              have h2 := hlin_deg (clamp c.l2.1) c.l2.2
              have h3 := hlin_deg (clamp c.l3.1) c.l3.2
              exact (totalDegree_mul _ _).trans ((Nat.add_le_add
                ((totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)) h3).trans (by omega))
            exact (hom_degree_bounds_of_two_pows F (homVarX0_ne_homVarY0 _) one_ne_zero
              one_ne_zero hdeg3 m (by simpa [c, clamp] using hmk)).2
          have hmul : (3 * ψ.numVars + k + 2) * p.d1 ≤
              (3 * ψ.numVars + ψ.clauses.length + 1) * p.d1 := Nat.mul_le_mul_right _ (by omega)
          omega
    have hm0_y0 : m₀ (homVarY0 ψ.numVars) = homTotalDeg ψ p - p.d1 := by
      simp [m₀, homVarX0_ne_homVarY0]
    have hrest0 : ((∑ i : Fin ψ.numVars,
        (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)) +
        ∑ k ∈ Finset.range ψ.clauses.length,
          homClausePoly F ψ p k (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)).coeff m₀ =
        0 := by
      by_contra hne
      have h1 := hdeg_lt m₀ (mem_support_iff.mpr hne)
      rw [hm0_y0] at h1
      dsimp only [homTotalDeg] at h1
      have := hv.three_d4_lt_d1
      have hmul : (3 * ψ.numVars + ψ.clauses.length + 2) * p.d1 ≤
          (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 - p.d1 := by
        have hsub : (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 - p.d1 =
            (3 * ψ.numVars + ψ.clauses.length + 3) * p.d1 := by
          have : (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 =
              (3 * ψ.numVars + ψ.clauses.length + 3) * p.d1 + p.d1 := by ring
          omega
        rw [hsub]
        exact Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have htop_c : (homTopTerm F ψ p).coeff m₀ = 1 := by
      dsimp only [homTopTerm]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial,
        ite_eq_left_iff]
      intro hne; exact absurd rfl hne
    rw [mem_support_iff, homEtSparsePoly, add_assoc, hcoeff_add, htop_c, hrest0, add_zero]
    exact one_ne_zero
  have hm₁_mem : m₁ ∈ (homEtSparsePoly F ψ p).support := by
    have hy0_gt : ∀ {a E : ℕ} (g : MvPolynomial (Fin (2 * ψ.numVars + 2)) F),
        2 * p.d1 < E →
          (X (homVarX0 ψ.numVars) ^ a * X (homVarY0 ψ.numVars) ^ E * g).coeff m₁ = 0 := by
      intro a E g hE
      by_contra hne
      have hlo := (hom_degree_bounds_of_two_pows F (homVarX0_ne_homVarY0 _) one_ne_zero
        one_ne_zero (le_rfl : g.totalDegree ≤ g.totalDegree) m₁
        (by simpa using mem_support_iff.mpr hne)).1
      have hm1_y0 : m₁ (homVarY0 ψ.numVars) = 2 * p.d1 := by
        have hx0 : homVarX0 ψ.numVars ≠ homVarY0 ψ.numVars := homVarX0_ne_homVarY0 _
        have hxi0 : homVarX i0 ≠ homVarY0 ψ.numVars := (homVarY0_ne_homVarX i0).symm
        simp [m₁, hx0, hxi0]
      omega
    have htop0 : (homTopTerm F ψ p).coeff m₁ = 0 := by
      dsimp only [homTopTerm]
      have hgt : 2 * p.d1 < homTotalDeg ψ p - p.d1 := by
        dsimp only [homTotalDeg]
        have h13 : 13 * p.d1 ≤ (3 * ψ.numVars + ψ.clauses.length + 4) * p.d1 :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      simpa using hy0_gt (a := p.d1) (1 : MvPolynomial _ F) hgt
    have hq1_i0 : (homQ1 F ψ p i0).coeff m₁ = 1 := by
      have hsub : homQ1 F ψ p i0 = monomial m₁ (1 : F) := by
        dsimp only [homQ1, m₁, i0]
        rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
          monomial_mul_monomial, one_mul, one_mul]
      rw [hsub, coeff_monomial, ite_eq_left_iff]
      intro hne; exact absurd rfl hne
    have hq_sum : (∑ i : Fin ψ.numVars,
        (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)).coeff m₁ = 1 := by
      rw [coeff_sum, Finset.sum_eq_single i0]
      · have h2 : (homQ2 F ψ p i0).coeff m₁ = 0 := by
          dsimp only [homQ2]; exact hy0_gt _ (by dsimp [i0]; omega)
        have h3 : (homQ3 F ψ p i0).coeff m₁ = 0 := by
          dsimp only [homQ3]; exact hy0_gt _ (by dsimp [i0]; omega)
        rw [hcoeff_add, hcoeff_add, hq1_i0, h2, h3, add_zero, add_zero]
      · intro i _ hi
        have hi0 : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
        have h1 : (homQ1 F ψ p i).coeff m₁ = 0 := by
          dsimp only [homQ1]; exact hy0_gt _ (by nlinarith)
        have h2 : (homQ2 F ψ p i).coeff m₁ = 0 := by
          dsimp only [homQ2]; exact hy0_gt _ (by nlinarith)
        have h3 : (homQ3 F ψ p i).coeff m₁ = 0 := by
          dsimp only [homQ3]; exact hy0_gt _ (by nlinarith)
        rw [hcoeff_add, hcoeff_add, h1, h2, h3, add_zero, add_zero]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hr_sum : (∑ k ∈ Finset.range ψ.clauses.length, homClausePoly F ψ p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)).coeff m₁ = 0 := by
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      dsimp only [homClausePoly]
      split_ifs with hn0
      · simp
      · exact hy0_gt _ (by nlinarith)
    rw [mem_support_iff, homEtSparsePoly, hcoeff_add, hcoeff_add, htop0, hq_sum, hr_sum,
      zero_add, add_zero]
    exact one_ne_zero
  refine ⟨fun h0 ↦ by simp [h0] at hm₀_mem, ?_, ?_⟩
  · have hsub2 : ({m₀, m₁} : Finset (Fin (2 * ψ.numVars + 2) →₀ ℕ)) ⊆
        (homEtSparsePoly F ψ p).support :=
      Finset.insert_subset hm₀_mem (Finset.singleton_subset_iff.mpr hm₁_mem)
    calc 2 = ({m₀, m₁} : Finset (Fin (2 * ψ.numVars + 2) →₀ ℕ)).card :=
          (Finset.card_pair hne01).symm
      _ ≤ sparsity (homEtSparsePoly F ψ p) := Finset.card_le_card hsub2
  · have htop_sp : sparsity (homTopTerm F ψ p) ≤ 1 := by
      dsimp only [homTopTerm]
      rw [← mul_one (X (homVarX0 _) ^ _ * X (homVarY0 _) ^ _), hmul_sp,
        show (1 : MvPolynomial (Fin (2 * ψ.numVars + 2)) F) = monomial 0 1 from rfl,
        sparsity_monomial one_ne_zero]
    have hsum_q : sparsity (∑ i : Fin ψ.numVars,
        (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)) ≤
        ψ.numVars * (p.d3 + 3) := by
      refine (sparsity_sum_le _ _).trans ?_
      calc ∑ i : Fin ψ.numVars,
            sparsity (homQ1 F ψ p i + homQ2 F ψ p i + homQ3 F ψ p i)
          ≤ ∑ _i : Fin ψ.numVars, (p.d3 + 3) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hs1 : sparsity (homQ1 F ψ p i) ≤ 1 := by
              rw [homQ1, hmul_sp]; exact sparsity_X_pow_le _ _
            have hs2 : sparsity (homQ2 F ψ p i) ≤ 1 := by
              rw [homQ2, hmul_sp]; exact sparsity_X_pow_le _ _
            have hs3 : sparsity (homQ3 F ψ p i) ≤ p.d3 + 1 := by
              rw [homQ3, hmul_sp]
              simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F) (1 : F)
                (v₁ := homVarY i) (v₂ := homVarX i) (d := p.d3)
            have h12 := (sparsity_add_le _ _).trans (Nat.add_le_add hs1 hs2)
            exact ((sparsity_add_le _ _).trans (Nat.add_le_add h12 hs3)).trans (by omega)
        _ = ψ.numVars * (p.d3 + 3) := by simp [Finset.sum_const, smul_eq_mul]
    have hsum_r : sparsity (∑ k ∈ Finset.range ψ.clauses.length, homClausePoly F ψ p k
        (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩)) ≤
        ψ.clauses.length * (p.d4 + 1) ^ 3 := by
      refine (sparsity_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.range ψ.clauses.length,
            sparsity (homClausePoly F ψ p k
              (ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩))
          ≤ ∑ _k ∈ Finset.range ψ.clauses.length, (p.d4 + 1) ^ 3 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            dsimp only [homClausePoly]
            split_ifs with hn0
            · simp
            · rw [hmul_sp]
              have hfac : ∀ (a b : Fin (2 * ψ.numVars + 2)) (c : F),
                  sparsity ((X a + C c * X b : MvPolynomial _ F) ^ p.d4) ≤ p.d4 + 1 := by
                intro a b c
                simpa [C_1] using sparsity_two_var_pow_le (F := F) (1 : F) c
                  (v₁ := a) (v₂ := b) (d := p.d4)
              calc sparsity (_ * _ * _)
                  ≤ (sparsity _ * sparsity _) * sparsity _ :=
                    (sparsity_mul_le _ _).trans (Nat.mul_le_mul_right _ (sparsity_mul_le _ _))
                _ ≤ ((p.d4 + 1) * (p.d4 + 1)) * (p.d4 + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (hfac _ _ _) (hfac _ _ _)) (hfac _ _ _)
                _ = (p.d4 + 1) ^ 3 := by ring
        _ = ψ.clauses.length * (p.d4 + 1) ^ 3 := by simp [Finset.sum_const, smul_eq_mul]
    exact ((sparsity_add_le _ _).trans (Nat.add_le_add_right (sparsity_add_le _ _) _)).trans
      (Nat.add_le_add (Nat.add_le_add htop_sp hsum_q) hsum_r)

end HomProperties

end Papers.lipics_icalp_2024_16
