module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

/-!
# Tensor-Train Quadrature, Hadamard Squaring, and Gauss–Legendre Exactness

Formalization of tensor-train quadrature (`\eqref{eq:tpq}`), rank-1 factorized densities,
Hadamard product / elementwise squaring, and the Gauss–Legendre tensor-product quadrature bridge
on `[-1, 1]^d` from Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to
uncertain optimization problems with shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17`
staged revision, Sections 2.2, 3.1, and 4.1), proved under standard Lean axioms.

## Main declarations

- **Backward TT quadrature & factorized densities**: `ttQuadSuffixMat`, `ttExpectation`,
  `ttExpectation_eq_sum_prod`, `rankOne_factorized_density`, `admitsTTWithRanks_factorized_density`.
- **Hadamard product, elementwise square & quadrature**: `sqFinEquiv`, `ttHadamardMul`,
  `eval_ttHadamardMul`, `ttHadamardSq`, `eval_ttHadamardSq`, `admitsTTWithRanks_sq`,
  `ttExpectation_ttHadamardSq`.
- **Gauss–Legendre exactness bridge on `[-1, 1]^d`**: `gaussLegendreSymmetricNodes`,
  `sum_gaussLegendre_mul_eval_symmetric_eq`, `ttExpectation_gaussLegendre_factorized`,
  `ttExpectation_gaussLegendre_sum_factorized`,
  `ttExpectation_ttHadamardSq_gaussLegendre_factorized`,
  `exists_ttExpectation_gaussLegendre_d2_witness`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 397, 595–639 (`\eqref{eq:tpq}`, `\eqref{eq:tt0}`), 798, 846: `ttQuadSuffixMat`,
  `ttExpectation`, `rankOne_factorized_density`, `ttHadamardSq`, `ttExpectation_ttHadamardSq`,
  `ttExpectation_gaussLegendre_factorized`, `ttExpectation_gaussLegendre_sum_factorized`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03989

open TensorTrain Quadrature
open scoped Polynomial

/-! ### 1. Shared induction and direct-sum bond helpers -/

section DirectSumHelpers

/-- Backward induction on `k ≤ d` from `k = d` down to `k = 0`. -/
theorem suffix_induction {d : ℕ} (P : (k : ℕ) → k ≤ d → Prop) (hd : P d le_rfl)
    (hstep : ∀ k (hk : k < d), P (k + 1) hk → P k hk.le) (k : ℕ) (hk : k ≤ d) : P k hk := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero => obtain rfl : k = d := by omega
            exact hd
  | succ m ih => have hlt : k < d := by omega
                 exact hstep k hlt (ih (k + 1) hlt (by omega))

/-- Left-summand bond index projection for TT direct sums with unit boundary ranks. -/
def ttBondLeft {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr10 : r₁ 0 = 1)
    (hr1d : r₁ (Fin.last d) = 1) (k : Fin (d + 1)) (x : Fin (sumRank r₁ r₂ k)) :
    Option (Fin (r₁ k)) :=
  if h0 : k.1 = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr10]; omega⟩
  else if hd : k.1 = d then
    some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr1d]; omega⟩
  else if hx : x.1 < r₁ k then some ⟨x.1, hx⟩ else none

theorem ttBondLeft_def {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr10 : r₁ 0 = 1)
    (hr1d : r₁ (Fin.last d) = 1) : ttBondLeft r₁ r₂ hr10 hr1d = fun k x ↦
      if h0 : k.1 = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr10]; omega⟩
      else if hd : k.1 = d then
        some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr1d]; omega⟩
      else if hx : x.1 < r₁ k then some ⟨x.1, hx⟩ else none := by rfl

theorem ttBondLeft_apply {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr10 : r₁ 0 = 1)
    (hr1d : r₁ (Fin.last d) = 1) (k : Fin (d + 1)) (x : Fin (sumRank r₁ r₂ k)) :
    ttBondLeft r₁ r₂ hr10 hr1d k x =
      if h0 : k.1 = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr10]; omega⟩
      else if hd : k.1 = d then
        some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr1d]; omega⟩
      else if hx : x.1 < r₁ k then some ⟨x.1, hx⟩ else none := by rfl

@[simp, grind =] theorem ttBondLeft_zero {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr10 : r₁ 0 = 1)
    (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)} (hk : k.1 = 0) (x : Fin (sumRank r₁ r₂ k)) :
    ttBondLeft r₁ r₂ hr10 hr1d k x =
      some ⟨0, by have hk0 : k = 0 := Fin.ext hk; rw [hk0, hr10]; omega⟩ := by
  simp [ttBondLeft_apply, hk]
@[simp, grind =] theorem ttBondLeft_last {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr10 : r₁ 0 = 1)
    (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)} (hk : k.1 = d) (x : Fin (sumRank r₁ r₂ k)) :
    ttBondLeft r₁ r₂ hr10 hr1d k x =
      some ⟨0, by have hkd : k = Fin.last d := Fin.ext hk; rw [hkd, hr1d]; omega⟩ := by
  rw [ttBondLeft_apply]; split_ifs <;> rfl
@[simp, grind =] theorem ttBondLeft_interior_lt {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : x.1 < r₁ k) :
    ttBondLeft r₁ r₂ hr10 hr1d k x = some ⟨x.1, hx⟩ := by simp [ttBondLeft_apply, hk0, hkd, hx]
@[simp, grind =] theorem ttBondLeft_interior_ge {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1) {k : Fin (d + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : r₁ k ≤ x.1) :
    ttBondLeft r₁ r₂ hr10 hr1d k x = none := by
  simp [ttBondLeft_apply, hk0, hkd, Nat.not_lt_of_ge hx]

/-- Right-summand bond index projection for TT direct sums with unit boundary ranks. -/
def ttBondRight {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr20 : r₂ 0 = 1)
    (hr2d : r₂ (Fin.last d) = 1) (k : Fin (d + 1)) (x : Fin (sumRank r₁ r₂ k)) :
    Option (Fin (r₂ k)) :=
  if h0 : k.1 = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr20]; omega⟩
  else if hd : k.1 = d then
    some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr2d]; omega⟩
  else if hx : x.1 < r₁ k then none
  else some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ h0 hd; have := x.2; omega⟩

theorem ttBondRight_def {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr20 : r₂ 0 = 1)
    (hr2d : r₂ (Fin.last d) = 1) : ttBondRight r₁ r₂ hr20 hr2d = fun k x ↦
      if h0 : k.1 = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr20]; omega⟩
      else if hd : k.1 = d then
        some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr2d]; omega⟩
      else if hx : x.1 < r₁ k then none
      else some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ h0 hd; have := x.2; omega⟩ := by rfl

theorem ttBondRight_apply {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr20 : r₂ 0 = 1)
    (hr2d : r₂ (Fin.last d) = 1) (k : Fin (d + 1)) (x : Fin (sumRank r₁ r₂ k)) :
    ttBondRight r₁ r₂ hr20 hr2d k x =
      if h0 : k.1 = 0 then some ⟨0, by have hk : k = 0 := Fin.ext h0; rw [hk, hr20]; omega⟩
      else if hd : k.1 = d then
        some ⟨0, by have hk : k = Fin.last d := Fin.ext hd; rw [hk, hr2d]; omega⟩
      else if hx : x.1 < r₁ k then none
      else some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ h0 hd; have := x.2; omega⟩ := by rfl

@[simp, grind =] theorem ttBondRight_zero {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr20 : r₂ 0 = 1)
    (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)} (hk : k.1 = 0) (x : Fin (sumRank r₁ r₂ k)) :
    ttBondRight r₁ r₂ hr20 hr2d k x =
      some ⟨0, by have hk0 : k = 0 := Fin.ext hk; rw [hk0, hr20]; omega⟩ := by
  simp [ttBondRight_apply, hk]
@[simp, grind =] theorem ttBondRight_last {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (hr20 : r₂ 0 = 1)
    (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)} (hk : k.1 = d) (x : Fin (sumRank r₁ r₂ k)) :
    ttBondRight r₁ r₂ hr20 hr2d k x =
      some ⟨0, by have hkd : k = Fin.last d := Fin.ext hk; rw [hkd, hr2d]; omega⟩ := by
  rw [ttBondRight_apply]; split_ifs <;> rfl
@[simp, grind =] theorem ttBondRight_interior_lt {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : x.1 < r₁ k) :
    ttBondRight r₁ r₂ hr20 hr2d k x = none := by simp [ttBondRight_apply, hk0, hkd, hx]
@[simp, grind =] theorem ttBondRight_interior_ge {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) {k : Fin (d + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 ≠ d) {x : Fin (sumRank r₁ r₂ k)} (hx : r₁ k ≤ x.1) :
    ttBondRight r₁ r₂ hr20 hr2d k x =
      some ⟨x.1 - r₁ k, by have := sumRank_interior r₁ r₂ hk0 hkd; have := x.2; omega⟩ := by
  simp [ttBondRight_apply, hk0, hkd, Nat.not_lt_of_ge hx]

/-- Direct-sum evaluation identity for any `TTDecomposition` `TS` whose cores have block-diagonal
structure indexed by `ttBondLeft` and `ttBondRight`. -/
theorem eval_add_of_cores {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [Semiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)]
    [NeZero (r₂ (Fin.last d))] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (TS : TTDecomposition d n (sumRank r₁ r₂) R) (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) (hd : 0 < d)
    (hcore : ∀ (p : Fin d) (α : Fin (sumRank r₁ r₂ p.castSucc)) (s : Fin (n p))
      (β : Fin (sumRank r₁ r₂ p.succ)), TS.cores p α s β =
        (match ttBondLeft r₁ r₂ hr10 hr1d p.castSucc α,
            ttBondLeft r₁ r₂ hr10 hr1d p.succ β with
          | some α₁, some β₁ => T₁.cores p α₁ s β₁ | _, _ => 0) +
        (match ttBondRight r₁ r₂ hr20 hr2d p.castSucc α,
            ttBondRight r₁ r₂ hr20 hr2d p.succ β with
          | some α₂, some β₂ => T₂.cores p α₂ s β₂ | _, _ => 0)) :
    TS.eval = T₁.eval + T₂.eval := by
  have h0s : 0 < sumRank r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (sumRank r₁ r₂ 0)
  have h01 : 0 < r₁ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r₁ 0)
  have h02 : 0 < r₂ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r₂ 0)
  have hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ d) (idx : (p : Fin d) → Fin (n p))
      (β : Fin (sumRank r₁ r₂ ⟨m, Nat.lt_succ_of_le hm⟩)),
      TS.prefixMat m hm idx ⟨0, h0s⟩ β =
        (match ttBondLeft r₁ r₂ hr10 hr1d ⟨m, Nat.lt_succ_of_le hm⟩ β with
          | some β₁ => T₁.prefixMat m hm idx ⟨0, h01⟩ β₁ | none => 0) +
        (match ttBondRight r₁ r₂ hr20 hr2d ⟨m, Nat.lt_succ_of_le hm⟩ β with
          | some β₂ => T₂.prefixMat m hm idx ⟨0, h02⟩ β₂ | none => 0) := by
    intro m hm1 hm idx; induction m with
    | zero => omega
    | succ m ih =>
      intro β; by_cases hm0 : m = 0
      · subst hm0; rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero,
          Matrix.one_mul, TTDecomposition.slice_apply, hcore,
          ttBondLeft_zero r₁ r₂ hr10 hr1d (k := (⟨0, hm⟩ : Fin d).castSucc) rfl _,
          ttBondRight_zero r₁ r₂ hr20 hr2d (k := (⟨0, hm⟩ : Fin d).castSucc) rfl _]
        congr 1
        · cases h1 : ttBondLeft r₁ r₂ hr10 hr1d (⟨0, hm⟩ : Fin d).succ β with
          | none => rw [show ttBondLeft r₁ r₂ hr10 hr1d ⟨1, _⟩ β = none from h1]
          | some β₁ =>
            rw [show ttBondLeft r₁ r₂ hr10 hr1d ⟨1, _⟩ β = some β₁ from h1]; dsimp only
            rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
              TTDecomposition.slice_apply]
        · cases h2 : ttBondRight r₁ r₂ hr20 hr2d (⟨0, hm⟩ : Fin d).succ β with
          | none => rw [show ttBondRight r₁ r₂ hr20 hr2d ⟨1, _⟩ β = none from h2]
          | some β₂ =>
            rw [show ttBondRight r₁ r₂ hr20 hr2d ⟨1, _⟩ β = some β₂ from h2]; dsimp only
            rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero, Matrix.one_mul,
              TTDecomposition.slice_apply]
      · have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0; have hmlt : m < d := hm
        let km : Fin (d + 1) := ⟨m, Nat.lt_succ_of_le hmlt.le⟩
        have hrsum : sumRank r₁ r₂ km = r₁ km + r₂ km :=
          sumRank_interior r₁ r₂ (k := km) hm0 (Nat.ne_of_lt hmlt)
        have hleft (x : Fin (r₁ km)) :
            ttBondLeft r₁ r₂ hr10 hr1d km ((finCongr hrsum).symm (Fin.castAdd _ x)) = some x ∧
            ttBondRight r₁ r₂ hr20 hr2d km ((finCongr hrsum).symm (Fin.castAdd _ x)) = none :=
          ⟨ttBondLeft_interior_lt r₁ r₂ hr10 hr1d hm0 (Nat.ne_of_lt hmlt) (by simp [x.2]),
           ttBondRight_interior_lt r₁ r₂ hr20 hr2d hm0 (Nat.ne_of_lt hmlt) (by simp [x.2])⟩
        have hright (y : Fin (r₂ km)) :
            ttBondLeft r₁ r₂ hr10 hr1d km ((finCongr hrsum).symm (Fin.natAdd _ y)) = none ∧
            ttBondRight r₁ r₂ hr20 hr2d km ((finCongr hrsum).symm (Fin.natAdd _ y)) = some y := by
          have hge : r₁ km ≤ ((finCongr hrsum).symm (Fin.natAdd _ y)).1 := by simp
          exact ⟨ttBondLeft_interior_ge r₁ r₂ hr10 hr1d hm0 (Nat.ne_of_lt hmlt) hge,
            by simpa using ttBondRight_interior_ge r₁ r₂ hr20 hr2d hm0 (Nat.ne_of_lt hmlt) hge⟩
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← (finCongr hrsum).symm.sum_comp,
          Fin.sum_univ_add]
        congr 1
        · cases h1 : ttBondLeft r₁ r₂ hr10 hr1d (⟨m, hm⟩ : Fin d).succ β with
          | none =>
            rw [show ttBondLeft r₁ r₂ hr10 hr1d ⟨m + 1, _⟩ β = none from h1]
            refine Finset.sum_eq_zero fun x _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hleft x
            rw [TTDecomposition.slice_apply, hcore,
              show ttBondLeft r₁ r₂ hr10 hr1d (⟨m, hm⟩ : Fin d).castSucc _ = some x from hγ1,
              show ttBondRight r₁ r₂ hr20 hr2d (⟨m, hm⟩ : Fin d).castSucc _ = none from hγ2,
              h1, add_zero, mul_zero]
          | some β₁ =>
            rw [show ttBondLeft r₁ r₂ hr10 hr1d ⟨m + 1, _⟩ β = some β₁ from h1]; dsimp only
            rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hleft x
            rw [ih hmpos hmlt.le _, hγ1, hγ2, add_zero, TTDecomposition.slice_apply, hcore,
              show ttBondLeft r₁ r₂ hr10 hr1d (⟨m, hm⟩ : Fin d).castSucc _ = some x from hγ1,
              show ttBondRight r₁ r₂ hr20 hr2d (⟨m, hm⟩ : Fin d).castSucc _ = none from hγ2,
              h1, add_zero, TTDecomposition.slice_apply]
        · cases h2 : ttBondRight r₁ r₂ hr20 hr2d (⟨m, hm⟩ : Fin d).succ β with
          | none =>
            rw [show ttBondRight r₁ r₂ hr20 hr2d ⟨m + 1, _⟩ β = none from h2]
            refine Finset.sum_eq_zero fun y _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hright y
            rw [TTDecomposition.slice_apply, hcore,
              show ttBondLeft r₁ r₂ hr10 hr1d (⟨m, hm⟩ : Fin d).castSucc _ = none from hγ1,
              show ttBondRight r₁ r₂ hr20 hr2d (⟨m, hm⟩ : Fin d).castSucc _ = some y from hγ2,
              h2, zero_add, mul_zero]
          | some β₂ =>
            rw [show ttBondRight r₁ r₂ hr20 hr2d ⟨m + 1, _⟩ β = some β₂ from h2]; dsimp only
            rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun y _ ↦ ?_; obtain ⟨hγ1, hγ2⟩ := hright y
            rw [ih hmpos hmlt.le _, hγ1, hγ2, zero_add, TTDecomposition.slice_apply, hcore,
              show ttBondLeft r₁ r₂ hr10 hr1d (⟨m, hm⟩ : Fin d).castSucc _ = none from hγ1,
              show ttBondRight r₁ r₂ hr20 hr2d (⟨m, hm⟩ : Fin d).castSucc _ = some y from hγ2,
              h2, zero_add, TTDecomposition.slice_apply]
  ext idx
  rw [Pi.add_apply, TTDecomposition.eval_def, TTDecomposition.eval_def, TTDecomposition.eval_def,
    hpref d hd le_rfl idx ⟨0, NeZero.pos (sumRank r₁ r₂ (Fin.last d))⟩,
    ttBondLeft_last r₁ r₂ hr10 hr1d (k := ⟨d, Nat.lt_succ_self d⟩) rfl _,
    ttBondRight_last r₁ r₂ hr20 hr2d (k := ⟨d, Nat.lt_succ_self d⟩) rfl _]

end DirectSumHelpers

/-! ### 2. Backward TT quadrature and factorized densities (`\eqref{eq:tpq}`, lines 598–639) -/

section Quadrature

/-- Backward suffix quadrature matrix `E^{(k)}` of `T` with weights `w` for `k ≤ d`. -/
def ttQuadSuffixMat {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (w : (p : Fin d) → Fin (n p) → R) (k : ℕ) (hk : k ≤ d) :
    Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) (Fin (r ⟨d, Nat.lt_succ_self d⟩)) R :=
  if hlt : k < d then
    (∑ j : Fin (n ⟨k, hlt⟩), w ⟨k, hlt⟩ j • T.slice ⟨k, hlt⟩ j) * ttQuadSuffixMat T w (k + 1) hlt
  else Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0
termination_by d - k
decreasing_by omega

/-- Base case `k = d` of `ttQuadSuffixMat`: the identity matrix. -/
@[simp, grind =] theorem ttQuadSuffixMat_last {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] (T : TTDecomposition d n r R) (w : (p : Fin d) → Fin (n p) → R) :
    ttQuadSuffixMat T w d le_rfl = 1 := by
  rw [ttQuadSuffixMat]; ext α β; simp [Matrix.one_apply, Fin.ext_iff]

/-- Backward recursion step of `ttQuadSuffixMat` for `k < d`. -/
@[simp, grind =] theorem ttQuadSuffixMat_of_lt {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] (T : TTDecomposition d n r R) (w : (p : Fin d) → Fin (n p) → R)
    (k : ℕ) (hk : k < d) :
    ttQuadSuffixMat T w k hk.le =
      (∑ j : Fin (n ⟨k, hk⟩), w ⟨k, hk⟩ j • T.slice ⟨k, hk⟩ j) *
        ttQuadSuffixMat T w (k + 1) hk := by rw [ttQuadSuffixMat]; simp [hk]

/-- Backward tensor-train expectation `E^{(1)}_{0,0}` computed via `ttQuadSuffixMat T w 0`. -/
def ttExpectation {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (w : (p : Fin d) → Fin (n p) → R) : R :=
  ttQuadSuffixMat T w 0 (Nat.zero_le d) ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩

theorem ttExpectation_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (w : (p : Fin d) → Fin (n p) → R) :
    ttExpectation T w = ttQuadSuffixMat T w 0 (Nat.zero_le d)
      ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by rfl

private lemma ttQuadSuffixMat_eq_zero_of_isEmpty {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Semiring R] (T : TTDecomposition d n r R) (w : (p : Fin d) → Fin (n p) → R)
    {p : Fin d} (hp : IsEmpty (Fin (n p))) (k : ℕ) (hk : k ≤ p.1) :
    ttQuadSuffixMat T w k (hk.trans p.2.le) = 0 := by
  generalize hm : p.1 - k = m
  induction m generalizing k with
  | zero => obtain rfl : k = p.1 := by omega
            rw [ttQuadSuffixMat_of_lt T w p.1 p.2, Fintype.sum_empty, Matrix.zero_mul]
  | succ m ih =>
    have hlt : k < p.1 := by omega
    rw [ttQuadSuffixMat_of_lt T w k (lt_trans hlt p.2), ih (k + 1) hlt (by omega), Matrix.mul_zero]

/-- Backward TT quadrature `ttExpectation T w` equals `∑ idx, (∏ p, w p (idx p)) * T.eval idx`. -/
theorem ttExpectation_eq_sum_prod {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R)
    (w : (p : Fin d) → Fin (n p) → R) :
    ttExpectation T w =
      ∑ idx : (p : Fin d) → Fin (n p), (∏ p : Fin d, w p (idx p)) * T.eval idx := by
  by_cases hne : Nonempty ((p : Fin d) → Fin (n p))
  · obtain ⟨i₀⟩ := hne
    have hsuf : ∀ (k : ℕ) (hk : k ≤ d), ttQuadSuffixMat T w k hk =
        ∑ u : (q : {q : Fin d // k ≤ q.1}) → Fin (n q.1),
          (∏ q : {q : Fin d // k ≤ q.1}, w q.1 (u q)) •
            T.suffixMat k hk (fun q ↦ if hq : k ≤ q.1 then u ⟨q, hq⟩ else i₀ q) := by
      refine suffix_induction (fun k hk ↦ ttQuadSuffixMat T w k hk = _) ?_ ?_
      · rw [ttQuadSuffixMat_last]
        have : IsEmpty {q : Fin d // d ≤ q.1} := ⟨fun q ↦ Nat.not_lt_of_ge q.2 q.1.2⟩
        rw [Fintype.sum_unique]; simp
      · intro k hlt ih
        have hnk : ¬ (k + 1 ≤ k) := by omega
        rw [ttQuadSuffixMat_of_lt T w k hlt, ih, Matrix.sum_mul]
        simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        let e : (Fin (n ⟨k, hlt⟩) × ((q : {q : Fin d // k + 1 ≤ q.1}) → Fin (n q.1))) ≃
            ((q : {q : Fin d // k ≤ q.1}) → Fin (n q.1)) :=
          { toFun := fun p q ↦
              if h : k + 1 ≤ q.1.1 then p.2 ⟨q.1, h⟩
              else Fin.cast (congr_arg n (Fin.ext (by dsimp; have := q.2; omega))) p.1
            invFun := fun u ↦ (u ⟨⟨k, hlt⟩, le_rfl⟩, fun q ↦ u ⟨q.1, Nat.le_of_lt q.2⟩)
            left_inv := fun p ↦ Prod.ext (by dsimp; split_ifs; rfl)
              (funext fun q ↦ by have := q.2; dsimp; split_ifs; rfl)
            right_inv := fun u ↦ funext fun q ↦ by
              dsimp; split_ifs with h
              · rfl
              · obtain rfl : q = ⟨⟨k, hlt⟩, le_rfl⟩ :=
                  Subtype.ext (Fin.ext (by dsimp; have := q.2; omega)); rfl }
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        · let eIdx : Option {q : Fin d // k + 1 ≤ q.1} ≃ {q : Fin d // k ≤ q.1} :=
            { toFun := fun o ↦ match o with
                | none => ⟨⟨k, hlt⟩, le_rfl⟩ | some q => ⟨q.1, Nat.le_of_lt q.2⟩
              invFun := fun q ↦ if h : k + 1 ≤ q.1.1 then some ⟨q.1, h⟩ else none
              left_inv := fun o ↦ by
                cases o with
                | none => dsimp; split_ifs; rfl
                | some q => have := q.2; dsimp; split_ifs; rfl
              right_inv := fun q ↦ by
                dsimp; split_ifs with h
                · rfl
                · exact Subtype.ext (Fin.ext (by dsimp; have := q.2; omega)) }
          rw [← eIdx.prod_comp, Fintype.prod_option]; simp only [e, eIdx, Equiv.coe_fn_mk]
          refine congr_arg₂ (· * ·) (by split_ifs; rfl) (Finset.prod_congr rfl fun q _ ↦ ?_)
          have := q.2; split_ifs; rfl
        · rw [T.suffixMat_eq_slice_mul k hlt]
          have hj : (if h : k ≤ (⟨k, hlt⟩ : Fin d).1 then
              e (j, v) ⟨⟨k, hlt⟩, h⟩ else i₀ ⟨k, hlt⟩) = j := by
            have : k ≤ k := le_rfl; simp only [e, Equiv.coe_fn_mk]; split_ifs; rfl
          rw [hj]; congr 1
          refine T.suffixMat_eq_of_eq_ge (k + 1) hlt fun q hq ↦ ?_
          have : k ≤ q.1 := Nat.le_of_lt hq; simp only [e, Equiv.coe_fn_mk]; split_ifs; rfl
    let e0 : ((q : {q : Fin d // 0 ≤ q.1}) → Fin (n q.1)) ≃ ((p : Fin d) → Fin (n p)) :=
      ⟨fun u p ↦ u ⟨p, Nat.zero_le p.1⟩, fun idx q ↦ idx q.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eSub : {q : Fin d // 0 ≤ q.1} ≃ Fin d :=
      ⟨fun q ↦ q.1, fun p ↦ ⟨p, Nat.zero_le p.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [ttExpectation_def, hsuf 0 (Nat.zero_le d), ← e0.sum_comp, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, T.eval_eq_prefixMat_mul_suffixMat 0 (Nat.zero_le d) (e0 u),
      T.prefixMat_zero, Matrix.one_mul]
    refine congr_arg₂ (· * ·) (by rw [← eSub.prod_comp]; rfl) ?_
    exact congr_fun (congr_fun (T.suffixMat_eq_of_eq_ge 0 (Nat.zero_le d) fun q _ ↦ by
      have : 0 ≤ q.1 := Nat.zero_le q.1; simp only [e0, Equiv.coe_fn_mk]; split_ifs; rfl) _) _
  · obtain ⟨p, hp⟩ : ∃ p : Fin d, IsEmpty (Fin (n p)) := by
      by_contra! hall; exact hne ⟨fun p ↦ Classical.arbitrary (Fin (n p))⟩
    rw [ttExpectation_def, ttQuadSuffixMat_eq_zero_of_isEmpty T w hp 0 (Nat.zero_le p.1)]
    have : IsEmpty ((p : Fin d) → Fin (n p)) := ⟨fun f ↦ hp.false (f p)⟩
    simp

/-- Evaluating `TTDecomposition.ofOuterProd` on discretized marginal densities
`p j ↦ ρ p (ξ p j)` reproduces the factorized joint density `∏ p, ρ p (ξ p (idx p))`. -/
theorem rankOne_factorized_density {d : ℕ} {n : Fin d → ℕ} {X : Fin d → Type*} {R : Type*}
    [CommSemiring R] (ρ : (p : Fin d) → X p → R) (ξ : (p : Fin d) → Fin (n p) → X p) :
    (TTDecomposition.ofOuterProd (fun p j ↦ ρ p (ξ p j))).eval =
      fun idx ↦ ∏ p : Fin d, ρ p (ξ p (idx p)) := by
  ext idx; rw [TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]

/-- Factorized probability densities sampled on a Cartesian grid admit exact rank-1 TT
representations (`AdmitsTTWithRanks (fun _ ↦ 1)`). -/
theorem admitsTTWithRanks_factorized_density {d : ℕ} {n : Fin d → ℕ} {X : Fin d → Type*}
    {R : Type*} [CommSemiring R] (ρ : (p : Fin d) → X p → R)
    (ξ : (p : Fin d) → Fin (n p) → X p) :
    AdmitsTTWithRanks (fun _ ↦ 1) (fun idx ↦ ∏ p : Fin d, ρ p (ξ p (idx p))) := by
  have h := admitsTTWithRanks_outerProd (fun p j ↦ ρ p (ξ p j))
  rwa [show Matrix.outerProd (fun p j ↦ ρ p (ξ p j)) = fun idx ↦ ∏ p : Fin d, ρ p (ξ p (idx p))
    from funext fun idx ↦ Matrix.outerProd_apply _ idx] at h

end Quadrature

/-! ### 3. Hadamard product, elementwise square, and quadrature (line 846) -/

section Hadamard

/-- Equivalence `Fin m × Fin m ≃ Fin (m ^ 2)` for Hadamard-square bond ranks. -/
def sqFinEquiv (m : ℕ) : Fin m × Fin m ≃ Fin (m ^ 2) :=
  finProdFinEquiv.trans (finCongr (pow_two m).symm)
theorem sqFinEquiv_def (m : ℕ) :
    sqFinEquiv m = finProdFinEquiv.trans (finCongr (pow_two m).symm) := by rfl
@[simp, grind =] theorem sqFinEquiv_apply (m : ℕ) (x : Fin m × Fin m) :
    (sqFinEquiv m x).1 = x.2.1 + m * x.1.1 := by rfl
@[simp, grind =] theorem sqFinEquiv_symm_apply (m : ℕ) (k : Fin (m ^ 2)) :
    (sqFinEquiv m).symm k =
      ((Fin.cast (pow_two m) k).divNat, (Fin.cast (pow_two m) k).modNat) := by rfl
@[simp, grind =] theorem sqFinEquiv_zero_zero {m : ℕ} (hm : 0 < m) :
    sqFinEquiv m (⟨0, hm⟩, ⟨0, hm⟩) = ⟨0, pow_pos hm 2⟩ := by ext; simp

/-- Elementwise Hadamard product of two TT decompositions with bond ranks `k ↦ r₁ k * r₂ k`. -/
def ttHadamardMul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    TTDecomposition d n (fun k ↦ r₁ k * r₂ k) R where
  cores p α s β :=
    let a := finProdFinEquiv.symm α; let b := finProdFinEquiv.symm β
    T₁.cores p a.1 s b.1 * T₂.cores p a.2 s b.2

theorem ttHadamardMul_cores {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) (p : Fin d)
    (α : Fin (r₁ p.castSucc * r₂ p.castSucc)) (s : Fin (n p)) (β : Fin (r₁ p.succ * r₂ p.succ)) :
    (ttHadamardMul T₁ T₂).cores p α s β =
      T₁.cores p (finProdFinEquiv.symm α).1 s (finProdFinEquiv.symm β).1 *
        T₂.cores p (finProdFinEquiv.symm α).2 s (finProdFinEquiv.symm β).2 := by rfl

@[simp, grind =] theorem cores_ttHadamardMul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    {R : Type*} [Mul R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (p : Fin d) (α₁ : Fin (r₁ p.castSucc)) (α₂ : Fin (r₂ p.castSucc)) (s : Fin (n p))
    (β₁ : Fin (r₁ p.succ)) (β₂ : Fin (r₂ p.succ)) :
    (ttHadamardMul T₁ T₂).cores p (finProdFinEquiv (α₁, α₂)) s (finProdFinEquiv (β₁, β₂)) =
      T₁.cores p α₁ s β₁ * T₂.cores p α₂ s β₂ := by
  simp only [ttHadamardMul_cores, Equiv.symm_apply_apply]

/-- Prefix matrix factorization of `ttHadamardMul T₁ T₂`. -/
theorem prefixMat_ttHadamardMul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
    (α₁ : Fin (r₁ ⟨0, Nat.zero_lt_succ d⟩)) (α₂ : Fin (r₂ ⟨0, Nat.zero_lt_succ d⟩))
    (β₁ : Fin (r₁ ⟨k, Nat.lt_succ_of_le hk⟩)) (β₂ : Fin (r₂ ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (ttHadamardMul T₁ T₂).prefixMat k hk i (finProdFinEquiv (α₁, α₂))
        (finProdFinEquiv (β₁, β₂)) =
      T₁.prefixMat k hk i α₁ β₁ * T₂.prefixMat k hk i α₂ β₂ := by
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero,
      TTDecomposition.prefixMat_zero, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and]; split_ifs <;> ring
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    have h1 := ih (Nat.le_of_succ_le hk) γ₁ γ₂
    have h2 : (ttHadamardMul T₁ T₂).slice ⟨k, hk⟩ (i ⟨k, hk⟩)
          (finProdFinEquiv (γ₁, γ₂)) (finProdFinEquiv (β₁, β₂)) =
        T₁.slice ⟨k, hk⟩ (i ⟨k, hk⟩) γ₁ β₁ * T₂.slice ⟨k, hk⟩ (i ⟨k, hk⟩) γ₂ β₂ := by
      rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      exact cores_ttHadamardMul T₁ T₂ ⟨k, hk⟩ γ₁ γ₂ (i ⟨k, hk⟩) β₁ β₂
    rw [h1, h2]; ring

/-- Evaluating `ttHadamardMul T₁ T₂` multiplies `T₁.eval` and `T₂.eval` entrywise. -/
theorem eval_ttHadamardMul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)]
    [NeZero (r₂ (Fin.last d))] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    (ttHadamardMul T₁ T₂).eval = fun idx ↦ T₁.eval idx * T₂.eval idx := by
  ext idx
  have h01 : 0 < r₁ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r₁ 0)
  have h02 : 0 < r₂ ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r₂ 0)
  have h1d : 0 < r₁ ⟨d, Nat.lt_succ_self d⟩ := NeZero.pos (r₁ (Fin.last d))
  have h2d : 0 < r₂ ⟨d, Nat.lt_succ_self d⟩ := NeZero.pos (r₂ (Fin.last d))
  have hz0 : finProdFinEquiv (⟨0, h01⟩, ⟨0, h02⟩) =
      ⟨0, NeZero.pos ((fun k ↦ r₁ k * r₂ k) 0)⟩ := Fin.ext (by change 0 + _ * 0 = 0; simp)
  have hzd : finProdFinEquiv (⟨0, h1d⟩, ⟨0, h2d⟩) =
      ⟨0, NeZero.pos ((fun k ↦ r₁ k * r₂ k) (Fin.last d))⟩ :=
    Fin.ext (by change 0 + _ * 0 = 0; simp)
  rw [TTDecomposition.eval_def, TTDecomposition.eval_def, TTDecomposition.eval_def, ← hz0, ← hzd]
  exact prefixMat_ttHadamardMul T₁ T₂ d le_rfl idx ⟨0, h01⟩ ⟨0, h02⟩ ⟨0, h1d⟩ ⟨0, h2d⟩

/-- Elementwise Hadamard square of `T` with exact bond ranks `k ↦ r k ^ 2`. -/
def ttHadamardSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (T : TTDecomposition d n r R) : TTDecomposition d n (fun k ↦ r k ^ 2) R where
  cores p α s β :=
    let a := (sqFinEquiv (r p.castSucc)).symm α; let b := (sqFinEquiv (r p.succ)).symm β
    T.cores p a.1 s b.1 * T.cores p a.2 s b.2
theorem ttHadamardSq_cores {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (T : TTDecomposition d n r R) (p : Fin d) (α : Fin (r p.castSucc ^ 2)) (s : Fin (n p))
    (β : Fin (r p.succ ^ 2)) : (ttHadamardSq T).cores p α s β =
      T.cores p ((sqFinEquiv (r p.castSucc)).symm α).1 s ((sqFinEquiv (r p.succ)).symm β).1 *
        T.cores p ((sqFinEquiv (r p.castSucc)).symm α).2 s
          ((sqFinEquiv (r p.succ)).symm β).2 := by rfl
@[simp, grind =] theorem cores_ttHadamardSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {R : Type*} [Mul R] (T : TTDecomposition d n r R) (p : Fin d)
    (α₁ α₂ : Fin (r p.castSucc)) (s : Fin (n p)) (β₁ β₂ : Fin (r p.succ)) :
    (ttHadamardSq T).cores p (sqFinEquiv (r p.castSucc) (α₁, α₂)) s
        (sqFinEquiv (r p.succ) (β₁, β₂)) =
      T.cores p α₁ s β₁ * T.cores p α₂ s β₂ := by
  simp only [ttHadamardSq_cores, Equiv.symm_apply_apply]

private lemma prefixMat_ttHadamardSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] (T : TTDecomposition d n r R) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (n p)) (α₁ α₂ : Fin (r ⟨0, Nat.zero_lt_succ d⟩))
    (β₁ β₂ : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (ttHadamardSq T).prefixMat k hk i (sqFinEquiv (r ⟨0, Nat.zero_lt_succ d⟩) (α₁, α₂))
        (sqFinEquiv (r ⟨k, Nat.lt_succ_of_le hk⟩) (β₁, β₂)) =
      T.prefixMat k hk i α₁ β₁ * T.prefixMat k hk i α₂ β₂ := by
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero,
      Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_and]; split_ifs <;> ring
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← (sqFinEquiv _).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    have h1 := ih (Nat.le_of_succ_le hk) γ₁ γ₂
    have h2 : (ttHadamardSq T).slice ⟨k, hk⟩ (i ⟨k, hk⟩)
          (sqFinEquiv (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) (γ₁, γ₂))
          (sqFinEquiv (r ⟨k + 1, Nat.lt_succ_of_le hk⟩) (β₁, β₂)) =
        T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) γ₁ β₁ * T.slice ⟨k, hk⟩ (i ⟨k, hk⟩) γ₂ β₂ := by
      rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      exact cores_ttHadamardSq T ⟨k, hk⟩ γ₁ γ₂ (i ⟨k, hk⟩) β₁ β₂
    rw [h1, h2]; ring

/-- Evaluating `ttHadamardSq T` squares `T.eval` entrywise. -/
theorem eval_ttHadamardSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d n r R) :
    (ttHadamardSq T).eval = fun idx ↦ T.eval idx ^ 2 := by
  ext idx
  have h0 : 0 < r ⟨0, Nat.zero_lt_succ d⟩ := NeZero.pos (r 0)
  have hd : 0 < r ⟨d, Nat.lt_succ_self d⟩ := NeZero.pos (r (Fin.last d))
  have hz0 : sqFinEquiv (r ⟨0, Nat.zero_lt_succ d⟩) (⟨0, h0⟩, ⟨0, h0⟩) =
      ⟨0, NeZero.pos ((fun k ↦ r k ^ 2) 0)⟩ := Fin.ext (by change 0 + _ * 0 = 0; simp)
  have hzd : sqFinEquiv (r ⟨d, Nat.lt_succ_self d⟩) (⟨0, hd⟩, ⟨0, hd⟩) =
      ⟨0, NeZero.pos ((fun k ↦ r k ^ 2) (Fin.last d))⟩ := Fin.ext (by change 0 + _ * 0 = 0; simp)
  rw [sq, TTDecomposition.eval_def, TTDecomposition.eval_def, ← hz0, ← hzd]
  exact prefixMat_ttHadamardSq T d le_rfl idx ⟨0, h0⟩ ⟨0, h0⟩ ⟨0, hd⟩ ⟨0, hd⟩

/-- Elementwise squaring preserves TT representability, squaring bond ranks `k ↦ r k ^ 2`. -/
theorem admitsTTWithRanks_sq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] {X : ((p : Fin d) → Fin (n p)) → R} (hX : AdmitsTTWithRanks r X) :
    AdmitsTTWithRanks (fun k ↦ r k ^ 2) (fun idx ↦ X idx ^ 2) := by
  have hX' := hX; rw [admitsTTWithRanks_def] at hX'; obtain ⟨hr0, hrd, _, _⟩ := hX'
  have : NeZero (r 0) := ⟨by omega⟩; have : NeZero (r (Fin.last d)) := ⟨by omega⟩
  have : NeZero (r 0 ^ 2) := ⟨by simp [hr0]⟩; have : NeZero (r (Fin.last d) ^ 2) := ⟨by simp [hrd]⟩
  obtain ⟨_, _, T, rfl⟩ := (admitsTTWithRanks_iff_eval r X).mp hX
  exact (admitsTTWithRanks_iff_eval (fun k ↦ r k ^ 2) _).mpr
    ⟨by simp [hr0], by simp [hrd], ttHadamardSq T, eval_ttHadamardSq T⟩

/-- Exact quadrature of the squared tensor in TT format. -/
theorem ttExpectation_ttHadamardSq {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (w : (p : Fin d) → Fin (n p) → R) :
    ttExpectation (ttHadamardSq T) w =
      ∑ idx : (p : Fin d) → Fin (n p), (∏ p : Fin d, w p (idx p)) * T.eval idx ^ 2 := by
  rw [ttExpectation_eq_sum_prod, eval_ttHadamardSq]

end Hadamard

/-! ### 4. Gauss–Legendre univariate and tensor-product exactness (lines 397, 596–600, 798) -/

section GaussLegendreBridge

/-- The `(M + 1)` Gauss–Legendre quadrature nodes on `[-1, 1]` shifted affinely from `[0, 1]`. -/
noncomputable def gaussLegendreSymmetricNodes (M : ℕ) : Fin (M + 1) → ℝ :=
  fun j ↦ -1 + 2 * gaussLegendreUnitNodes M j
theorem gaussLegendreSymmetricNodes_def (M : ℕ) :
    gaussLegendreSymmetricNodes M = fun j ↦ -1 + 2 * gaussLegendreUnitNodes M j := by rfl
@[simp, grind =] theorem gaussLegendreSymmetricNodes_apply (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreSymmetricNodes M j = -1 + 2 * gaussLegendreUnitNodes M j := by rfl

/-- The symmetric Gauss–Legendre nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_gaussLegendreSymmetricNodes (M : ℕ) :
    StrictMono (gaussLegendreSymmetricNodes M) := fun _ _ h ↦ by
  simp only [gaussLegendreSymmetricNodes_apply]; linarith [strictMono_gaussLegendreUnitNodes M h]
/-- The symmetric Gauss–Legendre nodes on `[-1, 1]` are pairwise distinct. -/
theorem injective_gaussLegendreSymmetricNodes (M : ℕ) :
    Function.Injective (gaussLegendreSymmetricNodes M) :=
  (strictMono_gaussLegendreSymmetricNodes M).injective
/-- Every symmetric Gauss–Legendre node lies in the open interval `(-1, 1)`. -/
theorem gaussLegendreSymmetricNodes_mem_Ioo (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreSymmetricNodes M j ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := gaussLegendreUnitNodes_mem_Ioo M j
  rw [Set.mem_Ioo, gaussLegendreSymmetricNodes_apply]; exact ⟨by linarith, by linarith⟩
/-- Every symmetric Gauss–Legendre node lies in the closed interval `[-1, 1]`. -/
theorem gaussLegendreSymmetricNodes_mem_Icc (M : ℕ) (j : Fin (M + 1)) :
    gaussLegendreSymmetricNodes M j ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreSymmetricNodes_mem_Ioo M j)

/-- Univariate Gauss–Legendre exactness on `[-1, 1]` with uniform probability density `1 / 2`. -/
theorem sum_gaussLegendre_mul_eval_symmetric_eq {M : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ 2 * M + 1) :
    ∑ j : Fin (M + 1), (gaussLegendreUnitRule M).weights j *
      P.eval (gaussLegendreSymmetricNodes M j) = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, P.eval t := by
  have hex := (isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly (-1) 2 hP
  have h12 : (-1 : ℝ) + 2 = 1 := by norm_num
  rw [UnitRule.evalInterval_apply, gaussLegendreUnitRule_nodes, h12] at hex
  simp only [smul_eq_mul, ← gaussLegendreSymmetricNodes_apply] at hex; linarith

/-- Product factorization of `ttExpectation` on rank-1 outer products. -/
theorem ttExpectation_ofOuterProd {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (u w : (p : Fin d) → Fin (n p) → R) : ttExpectation (TTDecomposition.ofOuterProd u) w =
      ∏ p : Fin d, ∑ j : Fin (n p), w p j * u p j := by
  rw [ttExpectation_eq_sum_prod, TTDecomposition.eval_ofOuterProd]
  simp_rw [Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun p j ↦ w p j * u p j).symm

/-- **Tensor-product Gauss–Legendre exactness bridge**: for any TT decomposition `T` evaluating on
the Cartesian `(M p + 1)`-point symmetric Gauss–Legendre grid to a factorized polynomial
`∏ p, (P p).eval` with `(P p).natDegree ≤ 2 * M p + 1`, `ttExpectation` recovers the exact
`[-1, 1]^d` uniform expectation `∏ p, (1 / 2) * ∫_{-1}^1 P p`. -/
theorem ttExpectation_gaussLegendre_factorized {d : ℕ} (M : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun p ↦ M p + 1) r ℝ)
    (P : Fin d → ℝ[X]) (hdeg : ∀ p : Fin d, (P p).natDegree ≤ 2 * M p + 1)
    (heval : T.eval = fun idx ↦
      ∏ p : Fin d, (P p).eval (gaussLegendreSymmetricNodes (M p) (idx p))) :
    ttExpectation T (fun p ↦ (gaussLegendreUnitRule (M p)).weights) =
      ∏ p : Fin d, (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (P p).eval t := by
  rw [ttExpectation_eq_sum_prod, heval]; simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun p j ↦
    (gaussLegendreUnitRule (M p)).weights j * (P p).eval (gaussLegendreSymmetricNodes (M p) j)]
  exact Finset.prod_congr rfl fun p _ ↦ sum_gaussLegendre_mul_eval_symmetric_eq (hdeg p)

/-- Specialization of `ttExpectation_gaussLegendre_factorized` to `TTDecomposition.ofOuterProd`,
explicitly exhibiting the `2⁻¹ ^ d` uniform density factor. -/
theorem ttExpectation_gaussLegendre_ofOuterProd {d : ℕ} (M : Fin d → ℕ) (P : Fin d → ℝ[X])
    (hdeg : ∀ p : Fin d, (P p).natDegree ≤ 2 * M p + 1) :
    ttExpectation
        (TTDecomposition.ofOuterProd fun p j ↦ (P p).eval (gaussLegendreSymmetricNodes (M p) j))
        (fun p ↦ (gaussLegendreUnitRule (M p)).weights) =
      (2 : ℝ)⁻¹ ^ d * ∏ p : Fin d, ∫ t in (-1 : ℝ)..1, (P p).eval t := by
  have h := ttExpectation_gaussLegendre_factorized M
    (TTDecomposition.ofOuterProd fun p j ↦ (P p).eval (gaussLegendreSymmetricNodes (M p) j)) P
    hdeg (rankOne_factorized_density (fun p x ↦ (P p).eval x)
      (fun p j ↦ gaussLegendreSymmetricNodes (M p) j))
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num

/-- **Multi-term tensor-product Gauss–Legendre exactness**: linearity extends exactness from
single factorized polynomials to arbitrary finite sums `∑ α ∈ s, c α * ∏ p, (P α p).eval`. -/
theorem ttExpectation_gaussLegendre_sum_factorized {d : ℕ} (M : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun p ↦ M p + 1) r ℝ)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (P : ι → Fin d → ℝ[X])
    (hdeg : ∀ α ∈ s, ∀ p : Fin d, (P α p).natDegree ≤ 2 * M p + 1)
    (heval : T.eval = fun idx ↦
      ∑ α ∈ s, c α * ∏ p : Fin d, (P α p).eval (gaussLegendreSymmetricNodes (M p) (idx p))) :
    ttExpectation T (fun p ↦ (gaussLegendreUnitRule (M p)).weights) =
      ∑ α ∈ s, c α * ∏ p : Fin d, (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (P α p).eval t := by
  rw [ttExpectation_eq_sum_prod, heval]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hterm : (∑ idx : (p : Fin d) → Fin (M p + 1),
      (∏ p : Fin d, (gaussLegendreUnitRule (M p)).weights (idx p)) *
        (c α * ∏ p : Fin d, (P α p).eval (gaussLegendreSymmetricNodes (M p) (idx p)))) =
      c α * ∑ idx : (p : Fin d) → Fin (M p + 1),
        ∏ p : Fin d, (gaussLegendreUnitRule (M p)).weights (idx p) *
          (P α p).eval (gaussLegendreSymmetricNodes (M p) (idx p)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
  rw [hterm, ← Fintype.prod_sum fun p j ↦
    (gaussLegendreUnitRule (M p)).weights j * (P α p).eval (gaussLegendreSymmetricNodes (M p) j)]
  exact congr_arg (c α * ·) (Finset.prod_congr rfl fun p _ ↦
    sum_gaussLegendre_mul_eval_symmetric_eq (hdeg α hα p))

/-- Positivity preservation of tensor-product Gauss–Legendre `ttExpectation`. -/
theorem ttExpectation_gaussLegendre_nonneg {d : ℕ} (M : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun p ↦ M p + 1) r ℝ)
    (hnonneg : ∀ idx, 0 ≤ T.eval idx) :
    0 ≤ ttExpectation T (fun p ↦ (gaussLegendreUnitRule (M p)).weights) := by
  rw [ttExpectation_eq_sum_prod]
  refine Finset.sum_nonneg fun idx _ ↦ mul_nonneg ?_ (hnonneg idx)
  exact Finset.prod_nonneg fun p _ ↦ (isPositive_gaussLegendreUnitRule (M p) (idx p)).le

/-- Stability bound for tensor-product Gauss–Legendre `ttExpectation` via unit `ℓ¹` weight norm. -/
theorem abs_ttExpectation_gaussLegendre_le {d : ℕ} (M : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))] (T : TTDecomposition d (fun p ↦ M p + 1) r ℝ)
    {C : ℝ} (hbound : ∀ idx, |T.eval idx| ≤ C) :
    |ttExpectation T (fun p ↦ (gaussLegendreUnitRule (M p)).weights)| ≤ C := by
  rw [ttExpectation_eq_sum_prod]
  have hsum_abs : ∑ idx : (p : Fin d) → Fin (M p + 1),
      |∏ p : Fin d, (gaussLegendreUnitRule (M p)).weights (idx p)| = 1 := by
    simp_rw [Finset.abs_prod]
    rw [← Fintype.prod_sum fun p j ↦ |(gaussLegendreUnitRule (M p)).weights j|]
    exact Finset.prod_eq_one fun p _ ↦ by
      rw [← UnitRule.weightNorm_apply, weightNorm_gaussLegendreUnitRule]
  calc |∑ idx : (p : Fin d) → Fin (M p + 1),
        (∏ p : Fin d, (gaussLegendreUnitRule (M p)).weights (idx p)) * T.eval idx|
      ≤ ∑ idx, |(∏ p, (gaussLegendreUnitRule (M p)).weights (idx p)) * T.eval idx| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx, |∏ p, (gaussLegendreUnitRule (M p)).weights (idx p)| * C :=
        Finset.sum_le_sum fun idx _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound idx) (abs_nonneg _)
    _ = C := by rw [← Finset.sum_mul, hsum_abs, one_mul]

/-- Exact Gauss–Legendre quadrature of `ttHadamardSq T` for factorized polynomials of
coordinatewise degree `≤ M p`. -/
theorem ttExpectation_ttHadamardSq_gaussLegendre_factorized {d : ℕ} (M : Fin d → ℕ)
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d (fun p ↦ M p + 1) r ℝ) (P : Fin d → ℝ[X])
    (hdeg : ∀ p : Fin d, (P p).natDegree ≤ M p)
    (heval : T.eval = fun idx ↦
      ∏ p : Fin d, (P p).eval (gaussLegendreSymmetricNodes (M p) (idx p))) :
    ttExpectation (ttHadamardSq T) (fun p ↦ (gaussLegendreUnitRule (M p)).weights) =
      ∏ p : Fin d, (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (P p).eval t ^ 2 := by
  have hsq : (ttHadamardSq T).eval = fun idx ↦
      ∏ p : Fin d, (P p ^ 2).eval (gaussLegendreSymmetricNodes (M p) (idx p)) := by
    ext idx; rw [eval_ttHadamardSq, heval]; dsimp only; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ ↦ by simp [Polynomial.eval_pow]
  have hdeg2 : ∀ p : Fin d, (P p ^ 2).natDegree ≤ 2 * M p + 1 := fun p ↦
    (Polynomial.natDegree_pow_le).trans (by have := hdeg p; omega)
  refine (ttExpectation_gaussLegendre_factorized M (ttHadamardSq T) (fun p ↦ P p ^ 2)
    hdeg2 hsq).trans (Finset.prod_congr rfl fun p _ ↦ ?_)
  simp [Polynomial.eval_pow]

/-- Concrete `d = 2`, `(M = 1)` Gauss–Legendre non-vacuity witness verifying exactness for
`T.eval` and `ttHadamardSq T` against exact integrals over `[-1, 1]^2`. -/
theorem exists_ttExpectation_gaussLegendre_d2_witness :
    ∃ (T : TTDecomposition 2 (fun _ ↦ 2) (fun _ ↦ 1) ℝ) (P : Fin 2 → ℝ[X]),
      (∀ p : Fin 2, (P p).natDegree ≤ 1) ∧
      (∀ idx : Fin 2 → Fin 2,
        T.eval idx = ∏ p : Fin 2, (P p).eval (gaussLegendreSymmetricNodes 1 (idx p))) ∧
      ttExpectation T (fun _ ↦ (gaussLegendreUnitRule 1).weights) =
        ∏ p : Fin 2, (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (P p).eval t ∧
      ttExpectation (ttHadamardSq T) (fun _ ↦ (gaussLegendreUnitRule 1).weights) =
        ∏ p : Fin 2, (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, (P p).eval t ^ 2 := by
  let P : Fin 2 → ℝ[X] := fun p ↦ if p = 0 then Polynomial.X + 1 else 2 * Polynomial.X
  let T := TTDecomposition.ofOuterProd fun p j ↦ (P p).eval (gaussLegendreSymmetricNodes 1 j)
  have hdeg : ∀ p : Fin 2, (P p).natDegree ≤ 1 := fun p ↦ by
    fin_cases p <;> dsimp [P] <;> compute_degree!
  have hev : T.eval =
      fun idx ↦ ∏ p : Fin 2, (P p).eval (gaussLegendreSymmetricNodes 1 (idx p)) :=
    rankOne_factorized_density (fun p x ↦ (P p).eval x) (fun _ ↦ gaussLegendreSymmetricNodes 1)
  exact ⟨T, P, hdeg, fun idx ↦ congr_fun hev idx,
    ttExpectation_gaussLegendre_factorized (fun _ ↦ 1) T P
      (fun p ↦ (hdeg p).trans (by omega)) hev,
    ttExpectation_ttHadamardSq_gaussLegendre_factorized (fun _ ↦ 1) T P hdeg hev⟩

end GaussLegendreBridge

end Papers.arxiv_2411_03989
