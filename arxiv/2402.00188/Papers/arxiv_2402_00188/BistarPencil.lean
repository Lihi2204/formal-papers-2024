module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2402_00188.BirootedAlgebra
public import Papers.arxiv_2402_00188.Defs
public import Papers.arxiv_2402_00188.TootsieRollDensities

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bistar Matrix Pencil and Two-Hop Moore–Penrose Extension

Formalizes the symmetric-polynomial birooted matrix pencil method for recovering the block
connection probability matrix `B` of `SBM(π, B)` from Section 4.2 and Section 4.3 of
`arXiv:2402.00188v1`:

- `SymPair`, `card_symPair`, `symBasisVal`, `symVandermonde`, `isUnit_symVandermonde_of_injective`:
  unordered block pairs `(k, k')` with `k ≤ k'` of cardinality `K + choose K 2` and the
  invertible symmetric-polynomial Vandermonde matrix for degree-separated blocks.
- `symTootsieMatrix`, `bistarBaseMatrix`, `bistarEdgeMatrix`, `symTootsieMatrix_eq_vandermonde`:
  factorization of `C_oo` and `C^B` via `symVandermonde (blockDegree π B)`.
- `bistarPencil_eq_conj_diagonal`, `charpoly_bistarPencil`, `hasEigenvalue_bistarPencil_iff`,
  `bistarPencil_mulVec_eigenvector`, `bistarPencil_rayleigh_recovery`: eigendecomposition and
  Rayleigh-quotient entry recovery `B_{k,k'}`.
- `bistarExtBaseMatrix`, `bistarExtEdgeMatrix`, `bistarExtPencil_eq_conj_diagonal`,
  `bistarExtPencil_eq_bistarPencil`, `bistarExtPencil_rayleigh_recovery`: two-hop extended
  rectangular pencil using `Matrix.pinv`.
- `bistarDensities_determine_connectivity`: identifiability of `B` from bistar densities of
  maximum degree at most `K` (Remark 2).
- `oversizedBistarBaseMatrix`, `exponent_le_K_oversized_rank_K2`: verification of the Section 4.2
  exponent-bound note (`exponent at most K` vs `K - 1`).

## Source correspondence

- `060themethodSubgraphToSBM.tex:577-732`: bistar pencil `C_oo`, `C^B`,
  Rayleigh recovery, and Remark 2 identifiability.
- `060themethodSubgraphToSBM.tex:762-849`: two-hop Moore–Penrose extension.

## Formalization notes

- `060themethodSubgraphToSBM.tex:626` states "symmetric polynomials, with exponent at most $K$,
  in the two variables"; for `K` blocks indexed by `0, …, K - 1`, the exponent in each variable
  is at most `K - 1` (as in Equations (20)–(22) for `K = 2`), whereas exponent at most `K`
  yields `6` pairs for `K = 2` and a singular `6 × 6` matrix of rank at most `3`
  (`exponent_le_K_oversized_rank_K2`).
-/

public section

namespace Papers.arxiv_2402_00188

open SimpleGraph
open scoped Matrix

/-! ### Symmetric unordered pairs and symmetric Vandermonde matrix -/

section SymPairs

/-- Ordered pairs `(i, j)` in `Fin K × Fin K` with `i ≤ j`, representing unordered pairs of
blocks. -/
abbrev SymPair (K : ℕ) := { p : Fin K × Fin K // p.1 ≤ p.2 }

private def symPairSuccEquiv (K : ℕ) : SymPair (K + 1) ≃ SymPair K ⊕ Fin (K + 1) where
  toFun p :=
    if h : p.1.2.1 < K then
      Sum.inl
        ⟨(⟨p.1.1.1, Nat.lt_of_le_of_lt (Fin.val_le_of_le p.2) h⟩, ⟨p.1.2.1, h⟩), p.2⟩
    else
      Sum.inr p.1.1
  invFun
    | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
    | Sum.inr i => ⟨(i, Fin.last K), Fin.le_last i⟩
  left_inv p := by
    by_cases h : p.1.2.1 < K
    · simp only [h, ↓reduceDIte]
      ext <;> rfl
    · have hlast : p.1.2 = Fin.last K :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ p.1.2.isLt) (Nat.le_of_not_lt h))
      simp only [h, ↓reduceDIte]
      ext
      · rfl
      · exact congrArg Fin.val hlast.symm
  right_inv := by
    rintro (q | i)
    · have h : q.1.2.castSucc.1 < K := q.1.2.isLt
      simp only [h, ↓reduceDIte]
      congr 1
    · have h : ¬ (Fin.last K).1 < K := by simp
      simp only [h, ↓reduceDIte]

/-- The cardinality of `SymPair K` is `K + Nat.choose K 2`. -/
theorem card_symPair (K : ℕ) : Fintype.card (SymPair K) = K + Nat.choose K 2 := by
  induction K with
  | zero =>
    have hempty : IsEmpty (SymPair 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ K ih =>
    rw [Fintype.card_congr (symPairSuccEquiv K), Fintype.card_sum, Fintype.card_fin, ih,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- The orbit `{(p.1.1, p.1.2), (p.1.2, p.1.1)}` of a symmetric pair `p : SymPair K` in
`Fin K × Fin K`. -/
def symOrb {K : ℕ} (p : SymPair K) : Finset (Fin K × Fin K) :=
  {(p.1.1, p.1.2), (p.1.2, p.1.1)}

/-- Definitional unfolding of `symOrb`. -/
theorem symOrb_def {K : ℕ} (p : SymPair K) :
    symOrb p = {(p.1.1, p.1.2), (p.1.2, p.1.1)} := (rfl)

/-- Membership characterization for `symOrb`. -/
@[simp]
theorem mem_symOrb {K : ℕ} (p : SymPair K) (q : Fin K × Fin K) :
    q ∈ symOrb p ↔ q = (p.1.1, p.1.2) ∨ q = (p.1.2, p.1.1) := by
  rw [symOrb_def]
  simp

/-- Summing a function over the orbit `symOrb p` when `p` lies on the diagonal `p.1.1 = p.1.2`. -/
theorem sum_symOrb_of_eq {K : ℕ} {M : Type*} [AddCommMonoid M]
    (p : SymPair K) (hp : p.1.1 = p.1.2) (f : Fin K × Fin K → M) :
    ∑ q ∈ symOrb p, f q = f (p.1.1, p.1.2) := by
  rw [symOrb_def]
  have hpair : (p.1.2, p.1.1) = (p.1.1, p.1.2) := Prod.ext hp.symm hp
  rw [hpair, Finset.pair_eq_singleton, Finset.sum_singleton]

/-- Summing a function over the orbit `symOrb p` when `p` is strictly off-diagonal
`p.1.1 < p.1.2`. -/
theorem sum_symOrb_of_lt {K : ℕ} {M : Type*} [AddCommMonoid M]
    (p : SymPair K) (hp : p.1.1 < p.1.2) (f : Fin K × Fin K → M) :
    ∑ q ∈ symOrb p, f q = f (p.1.1, p.1.2) + f (p.1.2, p.1.1) := by
  rw [symOrb_def, Finset.sum_pair]
  intro h
  exact hp.ne (congrArg Prod.fst h)

private def toSymPair {K : ℕ} (q : Fin K × Fin K) : SymPair K :=
  if h : q.1 ≤ q.2 then ⟨(q.1, q.2), h⟩ else ⟨(q.2, q.1), le_of_not_ge h⟩

private lemma toSymPair_eq_iff_mem_symOrb {K : ℕ} (q : Fin K × Fin K) (p : SymPair K) :
    toSymPair q = p ↔ q ∈ symOrb p := by
  rw [mem_symOrb, toSymPair]
  split_ifs with h
  · constructor
    · rintro rfl
      exact Or.inl rfl
    · rintro (hq | hq)
      · exact Subtype.ext hq
      · have h1 : q.1 = p.1.2 := congrArg Prod.fst hq
        have h2 : q.2 = p.1.1 := congrArg Prod.snd hq
        have heq : p.1.1 = p.1.2 := le_antisymm p.2 (h1 ▸ h2 ▸ h)
        exact Subtype.ext (hq.trans (Prod.ext heq.symm heq))
  · constructor
    · rintro rfl
      exact Or.inr rfl
    · rintro (hq | hq)
      · exfalso
        have h1 : q.1 = p.1.1 := congrArg Prod.fst hq
        have h2 : q.2 = p.1.2 := congrArg Prod.snd hq
        exact h (h1 ▸ h2 ▸ p.2)
      · exact Subtype.ext (Prod.ext (congrArg Prod.snd hq) (congrArg Prod.fst hq))

private lemma sum_finProd_eq_sum_symPair {K : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin K × Fin K → M) :
    ∑ q : Fin K × Fin K, f q = ∑ p : SymPair K, ∑ q ∈ symOrb p, f q := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin K × Fin K)))
    (t := (Finset.univ : Finset (SymPair K)))
    (g := toSymPair) (fun _ _ ↦ Finset.mem_univ _) f
  rw [← hfib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  ext q
  simp [toSymPair_eq_iff_mem_symOrb]

/-- Symmetric monomial basis value `∑ q ∈ symOrb a, d p.1.1 ^ q.1 * d p.1.2 ^ q.2` indexed by
symmetric pairs `a, p : SymPair K`. -/
def symBasisVal {K : ℕ} (d : Fin K → ℝ) (a p : SymPair K) : ℝ :=
  ∑ q ∈ symOrb a, d p.1.1 ^ (q.1 : ℕ) * d p.1.2 ^ (q.2 : ℕ)

/-- Definitional unfolding of `symBasisVal`. -/
theorem symBasisVal_def {K : ℕ} (d : Fin K → ℝ) (a p : SymPair K) :
    symBasisVal d a p = ∑ q ∈ symOrb a, d p.1.1 ^ (q.1 : ℕ) * d p.1.2 ^ (q.2 : ℕ) := (rfl)

/-- On diagonal index pairs `a.1.1 = a.1.2`, `symBasisVal d a p` equals
`d p.1.1 ^ a.1.1 * d p.1.2 ^ a.1.2`. -/
theorem symBasisVal_of_eq {K : ℕ} (d : Fin K → ℝ) {a : SymPair K} (ha : a.1.1 = a.1.2)
    (p : SymPair K) :
    symBasisVal d a p = d p.1.1 ^ (a.1.1 : ℕ) * d p.1.2 ^ (a.1.2 : ℕ) := by
  rw [symBasisVal_def, sum_symOrb_of_eq a ha]

/-- On strictly off-diagonal index pairs `a.1.1 < a.1.2`, `symBasisVal d a p` equals
`d p.1.1 ^ a.1.1 * d p.1.2 ^ a.1.2 + d p.1.1 ^ a.1.2 * d p.1.2 ^ a.1.1`. -/
theorem symBasisVal_of_lt {K : ℕ} (d : Fin K → ℝ) {a : SymPair K} (ha : a.1.1 < a.1.2)
    (p : SymPair K) :
    symBasisVal d a p =
      d p.1.1 ^ (a.1.1 : ℕ) * d p.1.2 ^ (a.1.2 : ℕ) +
        d p.1.1 ^ (a.1.2 : ℕ) * d p.1.2 ^ (a.1.1 : ℕ) := by
  rw [symBasisVal_def, sum_symOrb_of_lt a ha]

private lemma sum_symOrb_pow_eq_symBasisVal {K : ℕ} (d : Fin K → ℝ) (a : SymPair K)
    (i j : Fin K) :
    (∑ q ∈ symOrb a, d i ^ (q.1 : ℕ) * d j ^ (q.2 : ℕ)) =
      symBasisVal d a (toSymPair (i, j)) := by
  rcases lt_or_eq_of_le a.2 with ha | ha
  · rw [sum_symOrb_of_lt a ha, symBasisVal_of_lt d ha, toSymPair]
    split_ifs
    · rfl
    · dsimp only; ring
  · rw [sum_symOrb_of_eq a ha, symBasisVal_of_eq d ha, toSymPair]
    by_cases hij : i ≤ j
    · simp [hij, ha]
    · simp [hij, ha, mul_comm]

private lemma sum_symOrb_pow_comm {K M : ℕ} (d : Fin K → ℝ) (a : SymPair M) (i j : Fin K) :
    (∑ q ∈ symOrb a, d i ^ (q.1 : ℕ) * d j ^ (q.2 : ℕ)) =
      ∑ q ∈ symOrb a, d j ^ (q.1 : ℕ) * d i ^ (q.2 : ℕ) := by
  rcases lt_or_eq_of_le a.2 with ha | ha
  · rw [sum_symOrb_of_lt a ha, sum_symOrb_of_lt a ha]
    ring
  · rw [sum_symOrb_of_eq a ha, sum_symOrb_of_eq a ha, ha, mul_comm]

/-- The symmetric-polynomial Vandermonde matrix indexed by `SymPair K × SymPair K`. -/
def symVandermonde {K : ℕ} (d : Fin K → ℝ) : Matrix (SymPair K) (SymPair K) ℝ :=
  Matrix.of (symBasisVal d)

/-- Definitional unfolding of `symVandermonde`. -/
theorem symVandermonde_def {K : ℕ} (d : Fin K → ℝ) :
    symVandermonde d = Matrix.of (symBasisVal d) := (rfl)

/-- Entrywise evaluation of `symVandermonde`. -/
@[simp]
theorem symVandermonde_apply {K : ℕ} (d : Fin K → ℝ) (a p : SymPair K) :
    symVandermonde d a p = symBasisVal d a p := (rfl)

/-- When the node vector `d : Fin K → ℝ` is injective (degree-separated blocks),
`symVandermonde d` is invertible. -/
theorem isUnit_symVandermonde_of_injective {K : ℕ} {d : Fin K → ℝ}
    (hd : Function.Injective d) :
    IsUnit (symVandermonde d) := by
  refine (Matrix.vecMul_injective_iff_isUnit (A := symVandermonde d)).mp ?_
  intro c₁ c₂ hc₁₂
  change c₁ ᵥ* symVandermonde d = c₂ ᵥ* symVandermonde d at hc₁₂
  rw [← sub_eq_zero]
  set c := c₁ - c₂
  have hc : c ᵥ* symVandermonde d = 0 := by
    rw [Matrix.sub_vecMul, hc₁₂, sub_self]
  let C : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦ c (toSymPair (i, j))
  have hprod : Matrix.vandermonde d * C * (Matrix.vandermonde d)ᵀ = 0 := by
    ext k k'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.of_apply, C, Matrix.zero_apply]
    have hsum :
        (∑ x : Fin K, (∑ x_1 : Fin K, d k ^ (x_1 : ℕ) * c (toSymPair (x_1, x))) *
          d k' ^ (x : ℕ)) =
          ∑ q : Fin K × Fin K, c (toSymPair q) * (d k ^ (q.1 : ℕ) * d k' ^ (q.2 : ℕ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, sum_finProd_eq_sum_symPair]
    have hterm : ∀ a : SymPair K,
        (∑ q ∈ symOrb a, c (toSymPair q) * (d k ^ (q.1 : ℕ) * d k' ^ (q.2 : ℕ))) =
          c a * symBasisVal d a (toSymPair (k, k')) := by
      intro a
      rw [← sum_symOrb_pow_eq_symBasisVal d a k k', Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(toSymPair_eq_iff_mem_symOrb q a).mpr hq]
    simp_rw [hterm]
    have hc' := congrFun hc (toSymPair (k, k'))
    simpa [Matrix.vecMul, dotProduct] using hc'
  have hVdet : (Matrix.vandermonde d).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr (hd.ne (Finset.mem_Ioi.mp hj).ne')
  have hV : IsUnit (Matrix.vandermonde d) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hVdet.isUnit
  have hVT : IsUnit (Matrix.vandermonde d)ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa using hVdet.isUnit)
  rw [Matrix.mul_assoc] at hprod
  have hC : C = 0 := hVT.mul_right_cancel (hV.mul_left_cancel (by simpa using hprod))
  ext p
  have hp := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M p.1.1 p.1.2) hC
  simpa [C, toSymPair, p.2] using hp

/-- Orbit-multiplicity weight `pairWeight π p` for an unordered pair `p : SymPair K`:
`π p.1.1 * π p.1.2` on the diagonal `p.1.1 = p.1.2` and `2 * π p.1.1 * π p.1.2` off-diagonal. -/
def pairWeight {K : ℕ} (π : Fin K → ℝ) (p : SymPair K) : ℝ :=
  if p.1.1 = p.1.2 then π p.1.1 * π p.1.2 else 2 * π p.1.1 * π p.1.2

/-- Definitional unfolding of `pairWeight`. -/
theorem pairWeight_def {K : ℕ} (π : Fin K → ℝ) (p : SymPair K) :
    pairWeight π p =
      if p.1.1 = p.1.2 then π p.1.1 * π p.1.2 else 2 * π p.1.1 * π p.1.2 := (rfl)

/-- If every block probability `π k` is nonzero, then `pairWeight π p` is nonzero for every
`p : SymPair K`. -/
theorem pairWeight_ne_zero {K : ℕ} {π : Fin K → ℝ} (hπ : ∀ k, π k ≠ 0) (p : SymPair K) :
    pairWeight π p ≠ 0 := by
  rw [pairWeight_def]
  split_ifs
  · exact mul_ne_zero (hπ p.1.1) (hπ p.1.2)
  · exact mul_ne_zero (mul_ne_zero two_ne_zero (hπ p.1.1)) (hπ p.1.2)

/-- If every block probability `π k` is positive, then `pairWeight π p` is positive for every
`p : SymPair K`. -/
theorem pairWeight_pos {K : ℕ} {π : Fin K → ℝ} (hπ : ∀ k, 0 < π k) (p : SymPair K) :
    0 < pairWeight π p := by
  rw [pairWeight_def]
  split_ifs
  · exact mul_pos (hπ p.1.1) (hπ p.1.2)
  · exact mul_pos (mul_pos zero_lt_two (hπ p.1.1)) (hπ p.1.2)

/-- Right eigenvector `symEigenvector d p` of the bistar pencil associated with unordered pair
`p : SymPair K`. -/
def symEigenvector {K : ℕ} (d : Fin K → ℝ) (p : SymPair K) : SymPair K → ℝ :=
  fun a ↦ symBasisVal d a p

/-- Definitional unfolding of `symEigenvector`. -/
theorem symEigenvector_def {K : ℕ} (d : Fin K → ℝ) (p : SymPair K) :
    symEigenvector d p = fun a ↦ symBasisVal d a p := (rfl)

/-- Entrywise evaluation of `symEigenvector`. -/
@[simp]
theorem symEigenvector_apply {K : ℕ} (d : Fin K → ℝ) (p a : SymPair K) :
    symEigenvector d p a = symBasisVal d a p := (rfl)

/-- For `K ≥ 1` (`[NeZero K]`), `symEigenvector d p` is nonzero (its `(0, 0)` entry equals `1`). -/
theorem symEigenvector_ne_zero {K : ℕ} [NeZero K] (d : Fin K → ℝ) (p : SymPair K) :
    symEigenvector d p ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨(0, 0), le_rfl⟩
  simp [symBasisVal_of_eq] at h0

/-- For `K ≥ 1` (`[NeZero K]`), the squared Euclidean norm
`symEigenvector d p ⬝ᵥ symEigenvector d p` is strictly positive (in fact at least `1`). -/
theorem symEigenvector_dotProduct_pos {K : ℕ} [NeZero K] (d : Fin K → ℝ) (p : SymPair K) :
    0 < symEigenvector d p ⬝ᵥ symEigenvector d p := by
  let a₀ : SymPair K := ⟨(0, 0), le_rfl⟩
  have ha₀ : symEigenvector d p a₀ = 1 := by
    simp [a₀, symBasisVal_of_eq]
  have hle : (1 : ℝ) ≤ ∑ a : SymPair K, symEigenvector d p a * symEigenvector d p a := by
    calc (1 : ℝ) = symEigenvector d p a₀ * symEigenvector d p a₀ := by rw [ha₀, mul_one]
      _ ≤ ∑ a : SymPair K, symEigenvector d p a * symEigenvector d p a :=
          Finset.single_le_sum (fun a _ ↦ mul_self_nonneg (symEigenvector d p a))
            (Finset.mem_univ a₀)
  exact lt_of_lt_of_le zero_lt_one hle

end SymPairs

/-! ### Bistar pencil matrices `C_oo` and `C^B` -/

section BistarMatrices

/-- General symmetric-polynomial birooted tootsie-roll matrix indexed by `SymPair K × SymPair K`
with central-edge flag `hasEdge` and `c` common two-hop neighbors. -/
def symTootsieMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (hasEdge : Bool) (c : ℕ) : Matrix (SymPair K) (SymPair K) ℝ :=
  Matrix.of fun a a' ↦
    ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
      sbmHomDensity π B hB (tootsieRollGraph hasEdge (q.1.1 + q'.1.1) c (q.2.1 + q'.2.1))

/-- Definitional unfolding of `symTootsieMatrix`. -/
theorem symTootsieMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (hasEdge : Bool) (c : ℕ) :
    symTootsieMatrix π B hB hasEdge c = Matrix.of fun a a' ↦
      ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
        sbmHomDensity π B hB
          (tootsieRollGraph hasEdge (q.1.1 + q'.1.1) c (q.2.1 + q'.2.1)) := (rfl)

/-- Entrywise evaluation of `symTootsieMatrix`. -/
@[simp]
theorem symTootsieMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (hasEdge : Bool) (c : ℕ) (a a' : SymPair K) :
    symTootsieMatrix π B hB hasEdge c a a' =
      ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
        sbmHomDensity π B hB
          (tootsieRollGraph hasEdge (q.1.1 + q'.1.1) c (q.2.1 + q'.2.1)) := (rfl)

/-- Unrooted bistar base matrix `C_oo = symTootsieMatrix π B hB false 0`. -/
def bistarBaseMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (SymPair K) (SymPair K) ℝ :=
  symTootsieMatrix π B hB false 0

/-- Definitional unfolding of `bistarBaseMatrix`. -/
theorem bistarBaseMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    bistarBaseMatrix π B hB = symTootsieMatrix π B hB false 0 := (rfl)

/-- Entrywise evaluation of `bistarBaseMatrix`. -/
@[simp]
theorem bistarBaseMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarBaseMatrix π B hB a a' = symTootsieMatrix π B hB false 0 a a' := (rfl)

/-- Shifted bistar matrix `C^B = symTootsieMatrix π B hB true 0` with a central edge. -/
def bistarEdgeMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (SymPair K) (SymPair K) ℝ :=
  symTootsieMatrix π B hB true 0

/-- Definitional unfolding of `bistarEdgeMatrix`. -/
theorem bistarEdgeMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    bistarEdgeMatrix π B hB = symTootsieMatrix π B hB true 0 := (rfl)

/-- Entrywise evaluation of `bistarEdgeMatrix`. -/
@[simp]
theorem bistarEdgeMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarEdgeMatrix π B hB a a' = symTootsieMatrix π B hB true 0 a a' := (rfl)

/-- Entrywise characterization of `bistarEdgeMatrix` directly in terms of `bistarPattern`. -/
theorem bistarEdgeMatrix_apply_eq_bistarPattern {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (a a' : SymPair K) :
    bistarEdgeMatrix π B hB a a' =
      ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
        sbmHomDensity π B hB (bistarPattern (q.1.1 + q'.1.1) (q.2.1 + q'.2.1)) := by
  simp only [bistarEdgeMatrix_apply, symTootsieMatrix_apply, bistarPattern_def]

/-- Two-hop unrooted base block `symTootsieMatrix π B hB false 1`. -/
def bistarTwoHopBaseMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (SymPair K) (SymPair K) ℝ :=
  symTootsieMatrix π B hB false 1

/-- Definitional unfolding of `bistarTwoHopBaseMatrix`. -/
theorem bistarTwoHopBaseMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    bistarTwoHopBaseMatrix π B hB = symTootsieMatrix π B hB false 1 := (rfl)

/-- Entrywise evaluation of `bistarTwoHopBaseMatrix`. -/
@[simp]
theorem bistarTwoHopBaseMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarTwoHopBaseMatrix π B hB a a' = symTootsieMatrix π B hB false 1 a a' := (rfl)

/-- Two-hop shifted edge block `symTootsieMatrix π B hB true 1`. -/
def bistarTwoHopEdgeMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (SymPair K) (SymPair K) ℝ :=
  symTootsieMatrix π B hB true 1

/-- Definitional unfolding of `bistarTwoHopEdgeMatrix`. -/
theorem bistarTwoHopEdgeMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    bistarTwoHopEdgeMatrix π B hB = symTootsieMatrix π B hB true 1 := (rfl)

/-- Entrywise evaluation of `bistarTwoHopEdgeMatrix`. -/
@[simp]
theorem bistarTwoHopEdgeMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarTwoHopEdgeMatrix π B hB a a' = symTootsieMatrix π B hB true 1 a a' := (rfl)

private lemma sum_symOrb_tootsie_eq {K M₁ M₂ : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (hasEdge : Bool) (c : ℕ)
    (a : SymPair M₁) (a' : SymPair M₂) :
    (∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
      sbmHomDensity π B hB
        (tootsieRollGraph hasEdge (q.1.1 + q'.1.1) c (q.2.1 + q'.2.1))) =
      ∑ p : SymPair K,
        (∑ q ∈ symOrb a, blockDegree π B p.1.1 ^ (q.1 : ℕ) *
            blockDegree π B p.1.2 ^ (q.2 : ℕ)) *
          (pairWeight π p * (if hasEdge then B p.1.1 p.1.2 else 1) *
            (sbmTwoHopMatrix π B p.1.1 p.1.2) ^ c) *
          (∑ q' ∈ symOrb a', blockDegree π B p.1.1 ^ (q'.1 : ℕ) *
            blockDegree π B p.1.2 ^ (q'.2 : ℕ)) := by
  let d := blockDegree π B
  let M : Fin K → Fin K → ℝ := fun i j ↦
    (if hasEdge then B i j else 1) * (sbmTwoHopMatrix π B i j) ^ c
  have hMsymm : ∀ i j, M j i = M i j := by
    intro i j
    simp only [M, hB.apply j i, (isSymm_sbmTwoHopMatrix π B hB).apply j i]
  have h1 : (∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
      sbmHomDensity π B hB
        (tootsieRollGraph hasEdge (q.1.1 + q'.1.1) c (q.2.1 + q'.2.1))) =
      ∑ r : Fin K × Fin K,
        (π r.1 * π r.2 * M r.1 r.2) *
          (∑ q ∈ symOrb a, d r.1 ^ (q.1 : ℕ) * d r.2 ^ (q.2 : ℕ)) *
          (∑ q' ∈ symOrb a', d r.1 ^ (q'.1 : ℕ) * d r.2 ^ (q'.2 : ℕ)) := by
    simp_rw [sbmHomDensity_tootsieRollGraph]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_comm (s := symOrb a') (t := Finset.univ)]
    simp_rw [Finset.sum_comm (s := symOrb a) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    symm
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
    simp only [M, d, pow_add]
    ring
  rw [h1, sum_finProd_eq_sum_symPair]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let f : Fin K × Fin K → ℝ := fun r ↦
    (π r.1 * π r.2 * M r.1 r.2) *
      (∑ q ∈ symOrb a, d r.1 ^ (q.1 : ℕ) * d r.2 ^ (q.2 : ℕ)) *
      (∑ q' ∈ symOrb a', d r.1 ^ (q'.1 : ℕ) * d r.2 ^ (q'.2 : ℕ))
  change ∑ r ∈ symOrb p, f r = _
  have hfcomm : f (p.1.2, p.1.1) = f (p.1.1, p.1.2) := by
    simp only [f, hMsymm p.1.1 p.1.2, sum_symOrb_pow_comm d a p.1.1 p.1.2,
      sum_symOrb_pow_comm d a' p.1.1 p.1.2]
    ring
  rcases lt_or_eq_of_le p.2 with hp | hp
  · rw [sum_symOrb_of_lt p hp f, hfcomm]
    have hpw : pairWeight π p = 2 * π p.1.1 * π p.1.2 := by
      simp [pairWeight_def, hp.ne]
    simp only [f, hpw, M, d]
    ring
  · rw [sum_symOrb_of_eq p hp f]
    have hpw : pairWeight π p = π p.1.1 * π p.1.2 := by
      simp [pairWeight_def, hp]
    simp only [f, hpw, M, d]
    ring

/-- **Master Vandermonde factorization** for all symmetric-polynomial birooted tootsie-roll
matrices:
`symTootsieMatrix π B hB hasEdge c = W * diagonal (w_p * B_p? * Λ_p^c) * Wᵀ` where
`W = symVandermonde (blockDegree π B)`. -/
theorem symTootsieMatrix_eq_vandermonde {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (hasEdge : Bool) (c : ℕ) :
    symTootsieMatrix π B hB hasEdge c =
      symVandermonde (blockDegree π B) *
        Matrix.diagonal (fun p : SymPair K ↦
          pairWeight π p * (if hasEdge then B p.1.1 p.1.2 else 1) *
            (sbmTwoHopMatrix π B p.1.1 p.1.2) ^ c) *
        (symVandermonde (blockDegree π B))ᵀ := by
  ext a a'
  rw [symTootsieMatrix_apply, sum_symOrb_tootsie_eq]
  simp [Matrix.mul_apply, Matrix.diagonal_apply, symVandermonde_apply, symBasisVal_def]

/-- When `∀ k, π k ≠ 0` and `blockDegree π B` is injective, the unrooted bistar base matrix
`bistarBaseMatrix π B hB` is invertible. -/
theorem isUnit_bistarBaseMatrix {K : ℕ} {π : Fin K → ℝ} {B : Matrix (Fin K) (Fin K) ℝ}
    (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) :
    IsUnit (bistarBaseMatrix π B hB) := by
  rw [bistarBaseMatrix_def, symTootsieMatrix_eq_vandermonde]
  have hW : IsUnit (symVandermonde (blockDegree π B)) :=
    isUnit_symVandermonde_of_injective hd
  have hWdet : IsUnit (symVandermonde (blockDegree π B)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hW
  have hWT : IsUnit (symVandermonde (blockDegree π B))ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simpa using hWdet)
  have hD : IsUnit (Matrix.diagonal (fun p : SymPair K ↦
      pairWeight π p * (if false = true then B p.1.1 p.1.2 else 1) *
        (sbmTwoHopMatrix π B p.1.1 p.1.2) ^ 0)) := by
    refine Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun p ↦ ?_)
    simpa using (pairWeight_ne_zero hπ p).isUnit
  exact (hW.mul hD).mul hWT

/-- **Bistar matrix pencil diagonalization**:
`C^B * (C_oo)⁻¹ = W * diagonal (fun p ↦ B p.1.1 p.1.2) * W⁻¹` where
`W = symVandermonde (blockDegree π B)`. -/
theorem bistarPencil_eq_conj_diagonal {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) :
    bistarEdgeMatrix π B hB * (bistarBaseMatrix π B hB)⁻¹ =
      symVandermonde (blockDegree π B) *
        Matrix.diagonal (fun p : SymPair K ↦ B p.1.1 p.1.2) *
        (symVandermonde (blockDegree π B))⁻¹ := by
  let W := symVandermonde (blockDegree π B)
  have hW : IsUnit W := isUnit_symVandermonde_of_injective hd
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hWTdet : IsUnit Wᵀ.det := by simpa using hWdet
  have hD0 : IsUnit (Matrix.diagonal (pairWeight π)) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun p ↦ (pairWeight_ne_zero hπ p).isUnit)
  have hD0det : IsUnit (Matrix.diagonal (pairWeight π)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hD0
  have hBase : bistarBaseMatrix π B hB = W * Matrix.diagonal (pairWeight π) * Wᵀ := by
    rw [bistarBaseMatrix_def, symTootsieMatrix_eq_vandermonde]
    simp [W]
  have hEdge : bistarEdgeMatrix π B hB =
      W * Matrix.diagonal (fun p : SymPair K ↦ pairWeight π p * B p.1.1 p.1.2) * Wᵀ := by
    rw [bistarEdgeMatrix_def, symTootsieMatrix_eq_vandermonde]
    simp [W]
  have hInv : (bistarBaseMatrix π B hB)⁻¹ =
      (Wᵀ)⁻¹ * (Matrix.diagonal (pairWeight π))⁻¹ * W⁻¹ := by
    rw [hBase]
    refine Matrix.inv_eq_right_inv ?_
    calc (W * Matrix.diagonal (pairWeight π) * Wᵀ) *
            ((Wᵀ)⁻¹ * (Matrix.diagonal (pairWeight π))⁻¹ * W⁻¹)
        = W * Matrix.diagonal (pairWeight π) * (Wᵀ * (Wᵀ)⁻¹) *
            (Matrix.diagonal (pairWeight π))⁻¹ * W⁻¹ := by simp only [Matrix.mul_assoc]
      _ = W * (Matrix.diagonal (pairWeight π) * (Matrix.diagonal (pairWeight π))⁻¹) *
            W⁻¹ := by
          rw [Wᵀ.mul_nonsing_inv hWTdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = W * W⁻¹ := by rw [(Matrix.diagonal (pairWeight π)).mul_nonsing_inv hD0det, Matrix.mul_one]
      _ = 1 := W.mul_nonsing_inv hWdet
  have hDinv : (Matrix.diagonal (pairWeight π))⁻¹ =
      Matrix.diagonal (fun p : SymPair K ↦ (pairWeight π p)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [mul_inv_cancel₀ (pairWeight_ne_zero hπ p)]
    · simp [hpq]
  have hDiag : Matrix.diagonal (fun p : SymPair K ↦ pairWeight π p * B p.1.1 p.1.2) *
      (Matrix.diagonal (pairWeight π))⁻¹ =
      Matrix.diagonal (fun p : SymPair K ↦ B p.1.1 p.1.2) := by
    rw [hDinv]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_assoc, mul_comm (B _ _), ← mul_assoc,
        mul_inv_cancel₀ (pairWeight_ne_zero hπ p), one_mul]
    · simp [hpq]
  rw [hEdge, hInv]
  calc (W * Matrix.diagonal (fun p : SymPair K ↦ pairWeight π p * B p.1.1 p.1.2) * Wᵀ) *
          ((Wᵀ)⁻¹ * (Matrix.diagonal (pairWeight π))⁻¹ * W⁻¹)
      = W * Matrix.diagonal (fun p : SymPair K ↦ pairWeight π p * B p.1.1 p.1.2) *
          (Wᵀ * (Wᵀ)⁻¹) * (Matrix.diagonal (pairWeight π))⁻¹ * W⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = W * (Matrix.diagonal (fun p : SymPair K ↦ pairWeight π p * B p.1.1 p.1.2) *
          (Matrix.diagonal (pairWeight π))⁻¹) * W⁻¹ := by
        rw [Wᵀ.mul_nonsing_inv hWTdet, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun p : SymPair K ↦ B p.1.1 p.1.2) * W⁻¹ := by rw [hDiag]

/-- Characteristic polynomial of the bistar matrix pencil `C^B * (C_oo)⁻¹`. -/
theorem charpoly_bistarPencil {K : ℕ} {π : Fin K → ℝ} {B : Matrix (Fin K) (Fin K) ℝ}
    (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) :
    (bistarEdgeMatrix π B hB * (bistarBaseMatrix π B hB)⁻¹).charpoly =
      ∏ p : SymPair K, (Polynomial.X - Polynomial.C (B p.1.1 p.1.2)) := by
  rw [bistarPencil_eq_conj_diagonal hB hπ hd]
  let W := symVandermonde (blockDegree π B)
  have hWdet : IsUnit W.det :=
    (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_symVandermonde_of_injective hd)
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, W.nonsing_inv_mul hWdet, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- The eigenvalues of `C^B * (C_oo)⁻¹` are precisely the entries
`{B p.1.1 p.1.2 | p : SymPair K}`. -/
theorem hasEigenvalue_bistarPencil_iff {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) (μ : ℝ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (bistarEdgeMatrix π B hB * (bistarBaseMatrix π B hB)⁻¹)) μ ↔
      ∃ p : SymPair K, B p.1.1 p.1.2 = μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_bistarPencil hB hπ hd, Polynomial.isRoot_prod]
  simp [sub_eq_zero, eq_comm]

/-- For every unordered pair `p : SymPair K`, `symEigenvector (blockDegree π B) p` is a right
eigenvector of `C^B * (C_oo)⁻¹` with eigenvalue `B p.1.1 p.1.2`. -/
theorem bistarPencil_mulVec_eigenvector {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) (p : SymPair K) :
    (bistarEdgeMatrix π B hB * (bistarBaseMatrix π B hB)⁻¹) *ᵥ
        symEigenvector (blockDegree π B) p =
      B p.1.1 p.1.2 • symEigenvector (blockDegree π B) p := by
  rw [bistarPencil_eq_conj_diagonal hB hπ hd]
  let W := symVandermonde (blockDegree π B)
  have hWdet : IsUnit W.det :=
    (Matrix.isUnit_iff_isUnit_det W).mp (isUnit_symVandermonde_of_injective hd)
  have hv : symEigenvector (blockDegree π B) p = W *ᵥ Pi.single p 1 := by
    ext a
    simp [W, Matrix.mulVec_single]
  rw [hv]
  change (W * Matrix.diagonal (fun q : SymPair K ↦ B q.1.1 q.1.2) * W⁻¹) *ᵥ
      (W *ᵥ Pi.single p 1) =
    B p.1.1 p.1.2 • (W *ᵥ Pi.single p 1)
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_assoc (W * Matrix.diagonal (fun q : SymPair K ↦ B q.1.1 q.1.2)),
    W.nonsing_inv_mul hWdet, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hdiag : Matrix.diagonal (fun q : SymPair K ↦ B q.1.1 q.1.2) *ᵥ Pi.single p (1 : ℝ) =
      B p.1.1 p.1.2 • Pi.single p (1 : ℝ) := by
    ext q
    by_cases hqp : q = p
    · subst hqp
      simp
    · simp [hqp]
  rw [hdiag, Matrix.mulVec_smul]

/-- **Rayleigh-quotient entry recovery**: for `K ≥ 1` (`[NeZero K]`), evaluating the Rayleigh
quotient of `C^B * (C_oo)⁻¹` on `symEigenvector (blockDegree π B) p` recovers `B p.1.1 p.1.2`. -/
theorem bistarPencil_rayleigh_recovery {K : ℕ} [NeZero K] {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) (p : SymPair K) :
    (symEigenvector (blockDegree π B) p ⬝ᵥ
        ((bistarEdgeMatrix π B hB * (bistarBaseMatrix π B hB)⁻¹) *ᵥ
          symEigenvector (blockDegree π B) p)) /
      (symEigenvector (blockDegree π B) p ⬝ᵥ symEigenvector (blockDegree π B) p) =
      B p.1.1 p.1.2 := by
  rw [bistarPencil_mulVec_eigenvector hB hπ hd p, dotProduct_smul, smul_eq_mul]
  exact mul_div_cancel_right₀ _ (symEigenvector_dotProduct_pos (blockDegree π B) p).ne'

end BistarMatrices

/-! ### Explicit `K = 2` verification -/

section K2Verification

private lemma sbmHomDensity_tootsie_noEdge_comm {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (ℓ r : ℕ) :
    sbmHomDensity π B hB (tootsieRollGraph false ℓ 0 r) =
      sbmHomDensity π B hB (tootsieRollGraph false r 0 ℓ) := by
  simp_rw [sbmHomDensity_tootsieRollGraph]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, one_mul]
  ring

private lemma sbmHomDensity_tootsie_congr {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (hasEdge : Bool)
    {ℓ₁ ℓ₂ c₁ c₂ r₁ r₂ : ℕ} (hℓ : ℓ₁ = ℓ₂) (hc : c₁ = c₂) (hr : r₁ = r₂) :
    sbmHomDensity π B hB (tootsieRollGraph hasEdge ℓ₁ c₁ r₁) =
      sbmHomDensity π B hB (tootsieRollGraph hasEdge ℓ₂ c₂ r₂) := by
  subst hℓ hc hr
  rfl

/-- Explicit entries of the `3 × 3` unrooted base matrix `C_oo` for `K = 2`. -/
theorem bistarBaseMatrix_K2_entries (π : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.IsSymm) :
    let p₀₀ : SymPair 2 := ⟨(0, 0), by decide⟩
    let p₀₁ : SymPair 2 := ⟨(0, 1), by decide⟩
    let p₁₁ : SymPair 2 := ⟨(1, 1), by decide⟩
    let μ₀ : ℕ → ℕ → ℝ := fun ℓ r ↦ sbmHomDensity π B hB (tootsieRollGraph false ℓ 0 r)
    bistarBaseMatrix π B hB p₀₀ p₀₀ = μ₀ 0 0 ∧
    bistarBaseMatrix π B hB p₀₀ p₀₁ = 2 * μ₀ 1 0 ∧
    bistarBaseMatrix π B hB p₀₀ p₁₁ = μ₀ 1 1 ∧
    bistarBaseMatrix π B hB p₀₁ p₀₀ = 2 * μ₀ 1 0 ∧
    bistarBaseMatrix π B hB p₀₁ p₀₁ = 2 * μ₀ 2 0 + 2 * μ₀ 1 1 ∧
    bistarBaseMatrix π B hB p₀₁ p₁₁ = 2 * μ₀ 2 1 ∧
    bistarBaseMatrix π B hB p₁₁ p₀₀ = μ₀ 1 1 ∧
    bistarBaseMatrix π B hB p₁₁ p₀₁ = 2 * μ₀ 2 1 ∧
    bistarBaseMatrix π B hB p₁₁ p₁₁ = μ₀ 2 2 := by
  intro p₀₀ p₀₁ p₁₁ μ₀
  have h01 : symOrb p₀₁ = {(0, 1), (1, 0)} := rfl
  have h00 : symOrb p₀₀ = {(0, 0)} := by
    rw [symOrb_def]
    simp [p₀₀]
  have h11 : symOrb p₁₁ = {(1, 1)} := by
    rw [symOrb_def]
    simp [p₁₁]
  have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
  have hcomm10 := sbmHomDensity_tootsie_noEdge_comm π B hB 0 1
  have hcomm02 := sbmHomDensity_tootsie_noEdge_comm π B hB 0 2
  have hcomm12 := sbmHomDensity_tootsie_noEdge_comm π B hB 1 2
  simp only [bistarBaseMatrix_apply, symTootsieMatrix_apply, h00, h01, h11,
    Finset.sum_singleton, Finset.sum_pair hne, Fin.val_zero, Fin.val_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sbmHomDensity_tootsie_congr π B hB false rfl rfl rfl
  · rw [sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 0) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 1) (c₂ := 0) (r₂ := 0) rfl rfl rfl,
      hcomm10]
    dsimp only [μ₀]; ring
  · exact sbmHomDensity_tootsie_congr π B hB false rfl rfl rfl
  · rw [sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 1) (c₂ := 0) (r₂ := 0) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 0) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      hcomm10]
    dsimp only [μ₀]; ring
  · rw [sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 0) (c₂ := 0) (r₂ := 2) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 1) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 2) (c₂ := 0) (r₂ := 0) rfl rfl rfl,
      hcomm02]
    dsimp only [μ₀]; ring
  · rw [sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 1) (c₂ := 0) (r₂ := 2) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 2) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      hcomm12]
    dsimp only [μ₀]; ring
  · exact sbmHomDensity_tootsie_congr π B hB false rfl rfl rfl
  · rw [sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 2) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB false (ℓ₂ := 1) (c₂ := 0) (r₂ := 2) rfl rfl rfl,
      hcomm12]
    dsimp only [μ₀]; ring
  · exact sbmHomDensity_tootsie_congr π B hB false rfl rfl rfl

private lemma sbmHomDensity_bistar_eq_tootsie {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (a b : ℕ) :
    sbmHomDensity π B hB (bistarPattern a b) =
      sbmHomDensity π B hB (tootsieRollGraph true a 0 b) :=
  sbmHomDensity_eq_of_iso π B hB ⟨Equiv.refl _, fun {x y} ↦ (bistarPattern_adj a b x y).symm⟩

/-- Explicit entries of the `3 × 3` shifted bistar matrix `C^B` for `K = 2`. -/
theorem bistarEdgeMatrix_K2_entries (π : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.IsSymm) :
    let p₀₀ : SymPair 2 := ⟨(0, 0), by decide⟩
    let p₀₁ : SymPair 2 := ⟨(0, 1), by decide⟩
    let p₁₁ : SymPair 2 := ⟨(1, 1), by decide⟩
    let μ : ℕ → ℕ → ℝ := fun a b ↦ sbmHomDensity π B hB (bistarPattern a b)
    bistarEdgeMatrix π B hB p₀₀ p₀₀ = μ 0 0 ∧
    bistarEdgeMatrix π B hB p₀₀ p₀₁ = 2 * μ 1 0 ∧
    bistarEdgeMatrix π B hB p₀₀ p₁₁ = μ 1 1 ∧
    bistarEdgeMatrix π B hB p₀₁ p₀₀ = 2 * μ 1 0 ∧
    bistarEdgeMatrix π B hB p₀₁ p₀₁ = 2 * μ 2 0 + 2 * μ 1 1 ∧
    bistarEdgeMatrix π B hB p₀₁ p₁₁ = 2 * μ 2 1 ∧
    bistarEdgeMatrix π B hB p₁₁ p₀₀ = μ 1 1 ∧
    bistarEdgeMatrix π B hB p₁₁ p₀₁ = 2 * μ 2 1 ∧
    bistarEdgeMatrix π B hB p₁₁ p₁₁ = μ 2 2 := by
  intro p₀₀ p₀₁ p₁₁ μ
  have h01 : symOrb p₀₁ = {(0, 1), (1, 0)} := rfl
  have h00 : symOrb p₀₀ = {(0, 0)} := by
    rw [symOrb_def]
    simp [p₀₀]
  have h11 : symOrb p₁₁ = {(1, 1)} := by
    rw [symOrb_def]
    simp [p₁₁]
  have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
  have hcomm10 := sbmHomDensity_bistarPattern_comm π B hB 0 1
  have hcomm02 := sbmHomDensity_bistarPattern_comm π B hB 0 2
  have hcomm12 := sbmHomDensity_bistarPattern_comm π B hB 1 2
  simp only [bistarEdgeMatrix_apply, symTootsieMatrix_apply, h00, h01, h11,
    Finset.sum_singleton, Finset.sum_pair hne, Fin.val_zero, Fin.val_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [μ]; rw [sbmHomDensity_bistar_eq_tootsie]
  · rw [sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 0) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 1) (c₂ := 0) (r₂ := 0) rfl rfl rfl]
    simp only [← sbmHomDensity_bistar_eq_tootsie]
    rw [hcomm10]
    dsimp only [μ]; ring
  · dsimp only [μ]; rw [sbmHomDensity_bistar_eq_tootsie]
  · rw [sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 1) (c₂ := 0) (r₂ := 0) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 0) (c₂ := 0) (r₂ := 1) rfl rfl rfl]
    simp only [← sbmHomDensity_bistar_eq_tootsie]
    rw [hcomm10]
    dsimp only [μ]; ring
  · rw [sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 0) (c₂ := 0) (r₂ := 2) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 1) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 2) (c₂ := 0) (r₂ := 0) rfl rfl rfl]
    simp only [← sbmHomDensity_bistar_eq_tootsie]
    rw [hcomm02]
    dsimp only [μ]; ring
  · rw [sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 1) (c₂ := 0) (r₂ := 2) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 2) (c₂ := 0) (r₂ := 1) rfl rfl rfl]
    simp only [← sbmHomDensity_bistar_eq_tootsie]
    rw [hcomm12]
    dsimp only [μ]; ring
  · dsimp only [μ]; rw [sbmHomDensity_bistar_eq_tootsie]
  · rw [sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 2) (c₂ := 0) (r₂ := 1) rfl rfl rfl,
      sbmHomDensity_tootsie_congr π B hB true (ℓ₂ := 1) (c₂ := 0) (r₂ := 2) rfl rfl rfl]
    simp only [← sbmHomDensity_bistar_eq_tootsie]
    rw [hcomm12]
    dsimp only [μ]; ring
  · dsimp only [μ]; rw [sbmHomDensity_bistar_eq_tootsie]

/-- Explicit coordinates `[1, d k + d k', d k * d k']` of `symEigenvector d p` for `K = 2`. -/
theorem symEigenvector_K2 (d : Fin 2 → ℝ) (p : SymPair 2) :
    let p₀₀ : SymPair 2 := ⟨(0, 0), by decide⟩
    let p₀₁ : SymPair 2 := ⟨(0, 1), by decide⟩
    let p₁₁ : SymPair 2 := ⟨(1, 1), by decide⟩
    symEigenvector d p p₀₀ = 1 ∧
    symEigenvector d p p₀₁ = d p.1.1 + d p.1.2 ∧
    symEigenvector d p p₁₁ = d p.1.1 * d p.1.2 := by
  intro p₀₀ p₀₁ p₁₁
  refine ⟨?_, ?_, ?_⟩
  · rw [symEigenvector_apply, symBasisVal_of_eq d (by rfl)]
    simp [p₀₀]
  · rw [symEigenvector_apply, symBasisVal_of_lt d (by decide)]
    simp only [p₀₁, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, one_mul]
    ring
  · rw [symEigenvector_apply, symBasisVal_of_eq d (by rfl)]
    simp [p₁₁]

end K2Verification

/-! ### Two-hop extended pencil with Moore–Penrose pseudoinverse -/

section TwoHopExtension

/-- Two-hop extended base matrix `[C_oo | C_oo^(2)]` of size
`SymPair K × (SymPair K ⊕ SymPair K)`. -/
def bistarExtBaseMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (SymPair K) (SymPair K ⊕ SymPair K) ℝ :=
  Matrix.fromCols (bistarBaseMatrix π B hB) (bistarTwoHopBaseMatrix π B hB)

/-- Definitional unfolding of `bistarExtBaseMatrix`. -/
theorem bistarExtBaseMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    bistarExtBaseMatrix π B hB =
      Matrix.fromCols (bistarBaseMatrix π B hB) (bistarTwoHopBaseMatrix π B hB) := (rfl)

/-- Left-block entry evaluation of `bistarExtBaseMatrix`. -/
@[simp]
theorem bistarExtBaseMatrix_apply_inl {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarExtBaseMatrix π B hB a (Sum.inl a') = bistarBaseMatrix π B hB a a' :=
  Matrix.fromCols_apply_inl _ _ a a'

/-- Right-block entry evaluation of `bistarExtBaseMatrix`. -/
@[simp]
theorem bistarExtBaseMatrix_apply_inr {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarExtBaseMatrix π B hB a (Sum.inr a') = bistarTwoHopBaseMatrix π B hB a a' :=
  Matrix.fromCols_apply_inr _ _ a a'

/-- Two-hop extended edge matrix `[C^B | C^{B,(2)}]` of size
`SymPair K × (SymPair K ⊕ SymPair K)`. -/
def bistarExtEdgeMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (SymPair K) (SymPair K ⊕ SymPair K) ℝ :=
  Matrix.fromCols (bistarEdgeMatrix π B hB) (bistarTwoHopEdgeMatrix π B hB)

/-- Definitional unfolding of `bistarExtEdgeMatrix`. -/
theorem bistarExtEdgeMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    bistarExtEdgeMatrix π B hB =
      Matrix.fromCols (bistarEdgeMatrix π B hB) (bistarTwoHopEdgeMatrix π B hB) := (rfl)

/-- Left-block entry evaluation of `bistarExtEdgeMatrix`. -/
@[simp]
theorem bistarExtEdgeMatrix_apply_inl {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarExtEdgeMatrix π B hB a (Sum.inl a') = bistarEdgeMatrix π B hB a a' :=
  Matrix.fromCols_apply_inl _ _ a a'

/-- Right-block entry evaluation of `bistarExtEdgeMatrix`. -/
@[simp]
theorem bistarExtEdgeMatrix_apply_inr {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (a a' : SymPair K) :
    bistarExtEdgeMatrix π B hB a (Sum.inr a') = bistarTwoHopEdgeMatrix π B hB a a' :=
  Matrix.fromCols_apply_inr _ _ a a'

/-- When `∀ k, π k ≠ 0` and `blockDegree π B` is injective, `bistarExtBaseMatrix π B hB` has
full row rank (injective `vecMul`). -/
theorem vecMul_bistarExtBaseMatrix_injective {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) :
    Function.Injective (bistarExtBaseMatrix π B hB).vecMul := by
  intro v₁ v₂ hv₁₂
  change v₁ ᵥ* bistarExtBaseMatrix π B hB = v₂ ᵥ* bistarExtBaseMatrix π B hB at hv₁₂
  rw [← sub_eq_zero]
  set v := v₁ - v₂
  have hv : v ᵥ* bistarExtBaseMatrix π B hB = 0 := by
    rw [Matrix.sub_vecMul, hv₁₂, sub_self]
  have hL : v ᵥ* bistarBaseMatrix π B hB = 0 := by
    ext a'
    have ha' := congrFun hv (Sum.inl a')
    simpa [Matrix.vecMul, dotProduct] using ha'
  have hinj :=
    (Matrix.vecMul_injective_iff_isUnit (A := bistarBaseMatrix π B hB)).mpr
      (isUnit_bistarBaseMatrix hB hπ hd)
  exact hinj (hL.trans (Matrix.zero_vecMul _).symm)

/-- **Two-hop extended pencil diagonalization**:
`C^{B,ext} * (C_oo^ext).pinv = W * diagonal (fun p ↦ B p.1.1 p.1.2) * W⁻¹` where
`W = symVandermonde (blockDegree π B)`. -/
theorem bistarExtPencil_eq_conj_diagonal {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) :
    bistarExtEdgeMatrix π B hB * (bistarExtBaseMatrix π B hB).pinv =
      symVandermonde (blockDegree π B) *
        Matrix.diagonal (fun p : SymPair K ↦ B p.1.1 p.1.2) *
        (symVandermonde (blockDegree π B))⁻¹ := by
  let W := symVandermonde (blockDegree π B)
  let D₀ := Matrix.diagonal (pairWeight π)
  let D_B := Matrix.diagonal (fun p : SymPair K ↦ B p.1.1 p.1.2)
  let D_Λ := Matrix.diagonal (fun p : SymPair K ↦
    pairWeight π p * sbmTwoHopMatrix π B p.1.1 p.1.2)
  let R₀ : Matrix (SymPair K) (SymPair K ⊕ SymPair K) ℝ :=
    Matrix.fromCols (D₀ * Wᵀ) (D_Λ * Wᵀ)
  have hBase : bistarExtBaseMatrix π B hB = W * R₀ := by
    rw [bistarExtBaseMatrix_def, Matrix.mul_fromCols]
    congr 1
    · rw [bistarBaseMatrix_def, symTootsieMatrix_eq_vandermonde, Matrix.mul_assoc]
      simp [W, D₀]
    · rw [bistarTwoHopBaseMatrix_def, symTootsieMatrix_eq_vandermonde, Matrix.mul_assoc]
      simp [W, D_Λ]
  have hEdge : bistarExtEdgeMatrix π B hB = W * D_B * R₀ := by
    rw [bistarExtEdgeMatrix_def, Matrix.mul_fromCols, Matrix.fromCols_ext_iff]
    refine ⟨?_, ?_⟩
    · rw [bistarEdgeMatrix_def, symTootsieMatrix_eq_vandermonde]
      have h1 : W * D_B * (D₀ * Wᵀ) = W * (D_B * D₀) * Wᵀ := by
        simp only [Matrix.mul_assoc]
      rw [h1]
      congr 2
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp [D_B, D₀]; ring
      · simp [D_B, D₀, hpq]
    · rw [bistarTwoHopEdgeMatrix_def, symTootsieMatrix_eq_vandermonde]
      have h2 : W * D_B * (D_Λ * Wᵀ) = W * (D_B * D_Λ) * Wᵀ := by
        simp only [Matrix.mul_assoc]
      rw [h2]
      congr 2
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp [D_B, D_Λ]; ring
      · simp [D_B, D_Λ, hpq]
  have hW : IsUnit W := isUnit_symVandermonde_of_injective hd
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hWTdet : IsUnit Wᵀ.det := by simpa using hWdet
  have hWT : IsUnit Wᵀ := (Matrix.isUnit_iff_isUnit_det Wᵀ).mpr hWTdet
  have hR₀inj : Function.Injective R₀.vecMul := by
    intro v₁ v₂ hv₁₂
    change v₁ ᵥ* R₀ = v₂ ᵥ* R₀ at hv₁₂
    rw [← sub_eq_zero]
    set v := v₁ - v₂
    have hv : v ᵥ* R₀ = 0 := by
      rw [Matrix.sub_vecMul, hv₁₂, sub_self]
    have hL : v ᵥ* (D₀ * Wᵀ) = 0 := by
      ext a'
      have ha' := congrFun hv (Sum.inl a')
      simpa [R₀, Matrix.vecMul, dotProduct] using ha'
    have hD₀ : IsUnit D₀ :=
      Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun p ↦ (pairWeight_ne_zero hπ p).isUnit)
    have hinj := (Matrix.vecMul_injective_iff_isUnit (A := D₀ * Wᵀ)).mpr (hD₀.mul hWT)
    exact hinj (hL.trans (Matrix.zero_vecMul _).symm)
  have hR₀gram : IsUnit (R₀ * R₀ᵀ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective R₀).mpr hR₀inj
  have hR₀det : IsUnit (R₀ * R₀ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hR₀gram
  have hpinv_ext : (bistarExtBaseMatrix π B hB).pinv =
      (bistarExtBaseMatrix π B hB)ᵀ *
        ((bistarExtBaseMatrix π B hB) * (bistarExtBaseMatrix π B hB)ᵀ)⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective (vecMul_bistarExtBaseMatrix_injective hB hπ hd)
  have hGramInv : (W * (R₀ * R₀ᵀ) * Wᵀ)⁻¹ = (Wᵀ)⁻¹ * (R₀ * R₀ᵀ)⁻¹ * W⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (W * (R₀ * R₀ᵀ) * Wᵀ) * ((Wᵀ)⁻¹ * (R₀ * R₀ᵀ)⁻¹ * W⁻¹)
        = W * (R₀ * R₀ᵀ) * (Wᵀ * (Wᵀ)⁻¹) * (R₀ * R₀ᵀ)⁻¹ * W⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = W * ((R₀ * R₀ᵀ) * (R₀ * R₀ᵀ)⁻¹) * W⁻¹ := by
          rw [Wᵀ.mul_nonsing_inv hWTdet, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = W * W⁻¹ := by rw [(R₀ * R₀ᵀ).mul_nonsing_inv hR₀det, Matrix.mul_one]
      _ = 1 := W.mul_nonsing_inv hWdet
  have hpinv_simp : (bistarExtBaseMatrix π B hB).pinv = R₀ᵀ * (R₀ * R₀ᵀ)⁻¹ * W⁻¹ := by
    rw [hpinv_ext, hBase, Matrix.transpose_mul]
    have hmulT : (W * R₀) * (R₀ᵀ * Wᵀ) = W * (R₀ * R₀ᵀ) * Wᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmulT, hGramInv]
    calc (R₀ᵀ * Wᵀ) * ((Wᵀ)⁻¹ * (R₀ * R₀ᵀ)⁻¹ * W⁻¹)
        = R₀ᵀ * (Wᵀ * (Wᵀ)⁻¹) * (R₀ * R₀ᵀ)⁻¹ * W⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R₀ᵀ * (R₀ * R₀ᵀ)⁻¹ * W⁻¹ := by rw [Wᵀ.mul_nonsing_inv hWTdet, Matrix.mul_one]
  rw [hEdge, hpinv_simp]
  calc (W * D_B * R₀) * (R₀ᵀ * (R₀ * R₀ᵀ)⁻¹ * W⁻¹)
      = W * D_B * ((R₀ * R₀ᵀ) * (R₀ * R₀ᵀ)⁻¹) * W⁻¹ := by simp only [Matrix.mul_assoc]
    _ = W * D_B * W⁻¹ := by rw [(R₀ * R₀ᵀ).mul_nonsing_inv hR₀det, Matrix.mul_one]

/-- The two-hop extended Moore–Penrose pencil equals the basic bistar pencil `C^B * (C_oo)⁻¹`. -/
theorem bistarExtPencil_eq_bistarPencil {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) :
    bistarExtEdgeMatrix π B hB * (bistarExtBaseMatrix π B hB).pinv =
      bistarEdgeMatrix π B hB * (bistarBaseMatrix π B hB)⁻¹ := by
  rw [bistarExtPencil_eq_conj_diagonal hB hπ hd, bistarPencil_eq_conj_diagonal hB hπ hd]

/-- Rayleigh-quotient entry recovery `B p.1.1 p.1.2` for the two-hop extended Moore–Penrose
pencil. -/
theorem bistarExtPencil_rayleigh_recovery {K : ℕ} [NeZero K] {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm) (hπ : ∀ k, π k ≠ 0)
    (hd : Function.Injective (blockDegree π B)) (p : SymPair K) :
    (symEigenvector (blockDegree π B) p ⬝ᵥ
        ((bistarExtEdgeMatrix π B hB * (bistarExtBaseMatrix π B hB).pinv) *ᵥ
          symEigenvector (blockDegree π B) p)) /
      (symEigenvector (blockDegree π B) p ⬝ᵥ symEigenvector (blockDegree π B) p) =
      B p.1.1 p.1.2 := by
  rw [bistarExtPencil_eq_bistarPencil hB hπ hd]
  exact bistarPencil_rayleigh_recovery hB hπ hd p

end TwoHopExtension

/-! ### Bistar identifiability (Remark 2) -/

section Identifiability

/-- **Bistar identifiability (Remark 2)**: for two `K`-block SBMs `(π, B₁)` and `(π, B₂)` with
nonzero block weights `∀ k, π k ≠ 0` and identical injective block degree vectors
`blockDegree π B₁ = blockDegree π B₂`, equality of all bistar homomorphism densities
`bistarPattern a b` of maximum vertex degree at most `K` (`max a b + 1 ≤ K`) implies `B₁ = B₂`. -/
theorem bistarDensities_determine_connectivity {K : ℕ} {π : Fin K → ℝ}
    {B₁ B₂ : Matrix (Fin K) (Fin K) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd_eq : blockDegree π B₁ = blockDegree π B₂)
    (hd : Function.Injective (blockDegree π B₁))
    (hbistars : ∀ a b : ℕ, max a b + 1 ≤ K →
      sbmHomDensity π B₁ hB₁ (bistarPattern a b) =
        sbmHomDensity π B₂ hB₂ (bistarPattern a b)) :
    B₁ = B₂ := by
  let d := blockDegree π B₁
  let V := Matrix.vandermonde d
  have hquad : ∀ (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (a b : Fin K),
      ((Matrix.vandermonde (blockDegree π B))ᵀ * Matrix.diagonal π * B *
        Matrix.diagonal π * Matrix.vandermonde (blockDegree π B)) a b =
        sbmHomDensity π B hB (bistarPattern a.1 b.1) := by
    intro B hB a b
    rw [sbmHomDensity_bistarPattern]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hmat : Vᵀ * Matrix.diagonal π * B₁ * Matrix.diagonal π * V =
      Vᵀ * Matrix.diagonal π * B₂ * Matrix.diagonal π * V := by
    ext a b
    have h1 := hquad B₁ hB₁ a b
    have h2 := hquad B₂ hB₂ a b
    have hd2 : Matrix.vandermonde (blockDegree π B₂) = V := by
      simp [V, d, hd_eq]
    rw [hd2] at h2
    rw [h1, h2]
    exact hbistars a.1 b.1 (by omega)
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr (hd.ne (Finset.mem_Ioi.mp hj).ne')
  have hV : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hVdet.isUnit
  have hVT : IsUnit Vᵀ := (Matrix.isUnit_iff_isUnit_det Vᵀ).mpr (by simpa using hVdet.isUnit)
  have hDπ : IsUnit (Matrix.diagonal π) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun k ↦ (hπ k).isUnit)
  have hL : IsUnit (Vᵀ * Matrix.diagonal π) := hVT.mul hDπ
  have hR : IsUnit (Matrix.diagonal π * V) := hDπ.mul hV
  have hmat' : (Vᵀ * Matrix.diagonal π) * (B₁ * (Matrix.diagonal π * V)) =
      (Vᵀ * Matrix.diagonal π) * (B₂ * (Matrix.diagonal π * V)) := by
    simpa only [Matrix.mul_assoc] using hmat
  exact hR.mul_right_cancel (hL.mul_left_cancel hmat')

end Identifiability

/-! ### Exponent-bound note verification (`exponent ≤ K` vs `K - 1`) -/

section ExponentBoundNote

/-- Unrooted symmetric-monomial matrix `C_oo` indexed by `SymPair (M + 1)` (exponents at most `M`
in each variable). For `K` blocks, the exact basis uses `M = K - 1` (`SymPair K`), whereas taking
exponents at most `K` (`M = K`, `SymPair (K + 1)`) yields an oversized singular matrix of rank at
most `K + Nat.choose K 2`. -/
def oversizedBistarBaseMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (M : ℕ) : Matrix (SymPair (M + 1)) (SymPair (M + 1)) ℝ :=
  Matrix.of fun a a' ↦
    ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
      sbmHomDensity π B hB (tootsieRollGraph false (q.1.1 + q'.1.1) 0 (q.2.1 + q'.2.1))

/-- Definitional unfolding of `oversizedBistarBaseMatrix`. -/
theorem oversizedBistarBaseMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (M : ℕ) :
    oversizedBistarBaseMatrix π B hB M = Matrix.of fun a a' ↦
      ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
        sbmHomDensity π B hB
          (tootsieRollGraph false (q.1.1 + q'.1.1) 0 (q.2.1 + q'.2.1)) := (rfl)

/-- Entrywise evaluation of `oversizedBistarBaseMatrix`. -/
@[simp]
theorem oversizedBistarBaseMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (M : ℕ) (a a' : SymPair (M + 1)) :
    oversizedBistarBaseMatrix π B hB M a a' =
      ∑ q ∈ symOrb a, ∑ q' ∈ symOrb a',
        sbmHomDensity π B hB
          (tootsieRollGraph false (q.1.1 + q'.1.1) 0 (q.2.1 + q'.2.1)) := (rfl)

private def rectSymVandermonde {K : ℕ} (M : ℕ) (d : Fin K → ℝ) :
    Matrix (SymPair (M + 1)) (SymPair K) ℝ :=
  Matrix.of fun a p ↦ ∑ q ∈ symOrb a, d p.1.1 ^ (q.1 : ℕ) * d p.1.2 ^ (q.2 : ℕ)

/-- For any `K` and any exponent bound `M`, `oversizedBistarBaseMatrix π B hB M` factors through
`SymPair K` and therefore has rank at most `Fintype.card (SymPair K)`. -/
theorem rank_oversizedBistarBaseMatrix_le {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (M : ℕ) :
    (oversizedBistarBaseMatrix π B hB M).rank ≤ Fintype.card (SymPair K) := by
  let W := rectSymVandermonde M (blockDegree π B)
  have hfac : oversizedBistarBaseMatrix π B hB M =
      W * Matrix.diagonal (pairWeight π) * Wᵀ := by
    ext a a'
    rw [oversizedBistarBaseMatrix_apply, sum_symOrb_tootsie_eq]
    simp [W, rectSymVandermonde, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le_left _ _)
    (le_trans (Matrix.rank_mul_le_left _ _) W.rank_le_card_width)

/-- **Section 4.2 exponent-bound note (`060themethodSubgraphToSBM.tex` "exponent at most K")**:
for `K = 2`, the index set `SymPair 3` of symmetric pairs with exponents at most `K = 2` has
cardinality `6 > 3 = Fintype.card (SymPair 2)`, and the resulting `6 × 6` unrooted matrix
`oversizedBistarBaseMatrix π B hB 2` has rank at most `3`, determinant `0`, and is not a unit. -/
theorem exponent_le_K_oversized_rank_K2 (π : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.IsSymm) :
    Fintype.card (SymPair 2) = 3 ∧
    Fintype.card (SymPair 3) = 6 ∧
    (oversizedBistarBaseMatrix π B hB 2).rank ≤ 3 ∧
    (oversizedBistarBaseMatrix π B hB 2).det = 0 ∧
    ¬ IsUnit (oversizedBistarBaseMatrix π B hB 2) := by
  have hc2 : Fintype.card (SymPair 2) = 3 := by
    rw [card_symPair]
    norm_num
  have hc3 : Fintype.card (SymPair 3) = 6 := by
    rw [card_symPair]
    norm_num
  have hrank : (oversizedBistarBaseMatrix π B hB 2).rank ≤ 3 := by
    simpa [hc2] using rank_oversizedBistarBaseMatrix_le π B hB 2
  have hnotUnit : ¬ IsUnit (oversizedBistarBaseMatrix π B hB 2) := by
    intro hu
    have hfull : (oversizedBistarBaseMatrix π B hB 2).rank = Fintype.card (SymPair 3) := by
      have hdet : IsUnit (oversizedBistarBaseMatrix π B hB 2).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hu
      have h1 : (1 : Matrix (SymPair 3) (SymPair 3) ℝ).rank =
          (oversizedBistarBaseMatrix π B hB 2 *
            (oversizedBistarBaseMatrix π B hB 2)⁻¹).rank := by
        rw [(oversizedBistarBaseMatrix π B hB 2).mul_nonsing_inv hdet]
      have hle : Fintype.card (SymPair 3) ≤ (oversizedBistarBaseMatrix π B hB 2).rank := by
        simpa [Matrix.rank_one] using h1.trans_le (Matrix.rank_mul_le_left _ _)
      exact le_antisymm (oversizedBistarBaseMatrix π B hB 2).rank_le_card_height hle
    omega
  have hdet : (oversizedBistarBaseMatrix π B hB 2).det = 0 := by
    by_contra hne
    exact hnotUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  exact ⟨hc2, hc3, hrank, hdet, hnotUnit⟩

end ExponentBoundNote

end Papers.arxiv_2402_00188
