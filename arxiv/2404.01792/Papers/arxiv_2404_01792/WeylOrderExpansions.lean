module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.WeylRealization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Order-1 and Order-2 Weyl Expansions, 4D Realization, and Similarity Transformations

Formalization of Section 3 (lines 376–423) of Martinić-Bilać, Meljanac, and Mignemi,
"Realizations and star-product of doubly $\kappa$-deformed Yang models" (`arXiv:2404.01792v1`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem cancel_two_smul' (R : Type*) {M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x : M} (hx : x = -x) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by rw [two_smul]; nth_rw 2 [hx]; exact add_neg_cancel _
  simpa [smul_smul] using congrArg (fun y => ⅟(2 : R) • y) h2

private theorem assoc_mul_lie' {A : Type*} [Ring A] (x y z : A) :
    ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

private theorem assoc_lie_mul' {A : Type*} [Ring A] (x y z : A) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-! ### 1. First- and second-order Weyl expansions -/

section OrderDefs
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
  (g : Matrix (Fin 6) (Fin 6) R)

/-- First-order Weyl realization $\tilde{M}_{\mu\nu}^{(1)} = X_{\mu\nu} + \frac{1}{2}
\sum_\alpha (X_{\mu\alpha} K_\nu^{\ \alpha} - X_{\nu\alpha} K_\mu^{\ \alpha})$. -/
def weylOrder1M (X K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A := X μ ν +
  ⅟(2 : R) • ∑ α : Fin 6, (X μ α * lowerFirstIndex g K ν α - X ν α * lowerFirstIndex g K μ α)
theorem weylOrder1M_def (X K : Fin 6 → Fin 6 → A) : weylOrder1M g X K = fun μ ν => X μ ν +
    ⅟(2 : R) • ∑ α : Fin 6, (X μ α * lowerFirstIndex g K ν α - X ν α * lowerFirstIndex g K μ α) :=
  by funext μ ν; rw [weylOrder1M]
@[simp] theorem weylOrder1M_apply (X K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    weylOrder1M g X K μ ν = X μ ν + ⅟(2 : R) • ∑ α : Fin 6,
      (X μ α * lowerFirstIndex g K ν α - X ν α * lowerFirstIndex g K μ α) := by rw [weylOrder1M]
theorem weylOrder1M_antisymm {X : Fin 6 → Fin 6 → A} (hX : ∀ μ ν : Fin 6, X μ ν = -X ν μ)
    (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : weylOrder1M g X K μ ν = -weylOrder1M g X K ν μ := by
  simp only [weylOrder1M_apply]
  rw [hX μ ν, show ∑ α : Fin 6, (X μ α * lowerFirstIndex g K ν α - X ν α * lowerFirstIndex g K μ α)
      = -∑ α : Fin 6, (X ν α * lowerFirstIndex g K μ α - X μ α * lowerFirstIndex g K ν α) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by abel, smul_neg]; abel
theorem weylOrder1M_diag {X : Fin 6 → Fin 6 → A} (hX : ∀ μ : Fin 6, X μ μ = 0)
    (K : Fin 6 → Fin 6 → A) (μ : Fin 6) : weylOrder1M g X K μ μ = 0 := by
  simp [weylOrder1M_apply, hX μ]
end OrderDefs

/-- Equivalence between `weylOrder1M` and the $\mathcal{C}$-matrix form. -/
theorem weylOrder1M_eq_weylCMat {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) {X K : Fin 6 → Fin 6 → A}
    (hX : ∀ μ ν : Fin 6, X μ ν = -X ν μ) (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (μ ν : Fin 6) :
    weylOrder1M g X K μ ν =
      X μ ν + ⅟(2 : R) • ∑ α : Fin 6, ∑ β : Fin 6, X α β * weylCMat g K μ ν α β := by
  let L := lowerFirstIndex g K
  have hin (α β : Fin 6) : X α β * weylCMat g K μ ν α β = ⅟(2 : R) • (
      (if μ = α then X α β * L ν β else 0) + (if ν = β then X α β * L μ α else 0) -
      (if μ = β then X α β * L ν α else 0) - (if ν = α then X α β * L μ β else 0)) := by
    rw [weylCMat_eq_lowerFirstIndex hg hK μ ν α β, Algebra.mul_smul_comm]
    simp only [mul_add, mul_sub, mul_ite, mul_zero, L]
  have h1 (u v : Fin 6) : (∑ α : Fin 6, ∑ β : Fin 6, if u = α then X α β * L v β else 0) =
      ∑ β : Fin 6, X u β * L v β := by simp
  have h2 (u v : Fin 6) : (∑ α : Fin 6, ∑ β : Fin 6, if u = β then X α β * L v α else 0) =
      -∑ α : Fin 6, X u α * L v α := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [hX α u, neg_mul]
  rw [weylOrder1M_apply]; congr 2
  simp_rw [hin, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1 μ ν, h2 ν μ, h2 μ ν, h1 ν μ, show (∑ β, X μ β * L ν β) + (-∑ α, X ν α * L μ α) -
    (-∑ α, X μ α * L ν α) - (∑ β, X ν β * L μ β) =
      (2 : R) • ((∑ α, X μ α * L ν α) - ∑ α, X ν α * L μ α) by rw [two_smul]; abel,
    smul_smul, invOf_mul_self, one_smul]

section Order2Defs
variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)] [Ring A] [Algebra R A]
  (g : Matrix (Fin 6) (Fin 6) R)

/-- Second-order Weyl realization $\tilde{M}_{\mu\nu}^{(2)}$ including the $\frac{1}{12}
X_{\alpha\beta} (\mathcal{C}^2)_{\mu\nu}^{\quad\alpha\beta}$ term. -/
def weylOrder2M (X K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A := weylOrder1M g X K μ ν +
  algebraMap ℚ R (1 / 12 : ℚ) • ∑ α : Fin 6, ∑ β : Fin 6, X α β * weylCMatSq g K μ ν α β
theorem weylOrder2M_def (X K : Fin 6 → Fin 6 → A) : weylOrder2M g X K = fun μ ν =>
    weylOrder1M g X K μ ν + algebraMap ℚ R (1 / 12 : ℚ) • ∑ α : Fin 6, ∑ β : Fin 6,
      X α β * weylCMatSq g K μ ν α β := by funext μ ν; rw [weylOrder2M]
@[simp] theorem weylOrder2M_apply (X K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    weylOrder2M g X K μ ν = weylOrder1M g X K μ ν + algebraMap ℚ R (1 / 12 : ℚ) •
      ∑ α : Fin 6, ∑ β : Fin 6, X α β * weylCMatSq g K μ ν α β := by rw [weylOrder2M]
theorem weylOrder2M_antisymm {X : Fin 6 → Fin 6 → A} (hX : ∀ μ ν : Fin 6, X μ ν = -X ν μ)
    (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : weylOrder2M g X K μ ν = -weylOrder2M g X K ν μ := by
  simp only [weylOrder2M_apply]
  rw [weylOrder1M_antisymm g hX K μ ν, show ∑ α : Fin 6, ∑ β : Fin 6,
      X α β * weylCMatSq g K μ ν α β = -∑ α : Fin 6, ∑ β : Fin 6,
        X α β * weylCMatSq g K ν μ α β by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rw [weylCMatSq_antisymm_fst g K μ ν α β, mul_neg], smul_neg, neg_add]
theorem weylOrder2M_diag {X : Fin 6 → Fin 6 → A} (hX : ∀ μ ν : Fin 6, X μ ν = -X ν μ)
    (K : Fin 6 → Fin 6 → A) (μ : Fin 6) : weylOrder2M g X K μ μ = 0 :=
  cancel_two_smul' R (weylOrder2M_antisymm g hX K μ μ)
end Order2Defs

/-- Degree-1 Duhamel truncation equals `weylOrder1M` on `MvPolynomial Pair6 R`. -/
theorem weylOrder1M_duhamel_trunc1 {R : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    (i : R) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) (q : MvPolynomial Pair6 R) :
    (∑ m ∈ Finset.range 2, algebraMap ℚ R (bernoulli' m / (m.factorial : ℚ)) • ∑ α : Fin 6,
      ∑ β : Fin 6, (polyDiffHeisX R α β * weylCMatPow g (polyDiffHeisK R i) m μ ν α β) q) =
      weylOrder1M g (polyDiffHeisX R) (polyDiffHeisK R i) μ ν q := by
  have hXK := polyDiffHeis_isHeisenbergPair (R := R) i
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [bernoulli'_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_smul,
    bernoulli'_one, Nat.factorial_one]
  rw [show ∑ α : Fin 6, ∑ β : Fin 6, (polyDiffHeisX R α β *
      weylCMatPow g (polyDiffHeisK R i) 0 μ ν α β) q = polyDiffHeisX R μ ν q by
    simp_rw [← LinearMap.sum_apply]; exact congrArg (· q) (weylCMatPow_zero_contract g
      (polyDiffHeisX R) (polyDiffHeisK R i) hXK.x_antisymm μ ν)]
  simp_rw [weylCMatPow_one, ← LinearMap.sum_apply]
  rw [← show ⅟(2 : R) = algebraMap ℚ R (1 / 2 : ℚ) by
      apply invOf_eq_right_inv; rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num,
    ← LinearMap.smul_apply, ← LinearMap.add_apply,
    ← weylOrder1M_eq_weylCMat hg hXK.x_antisymm hXK.k_antisymm μ ν]

/-- Degree-2 Duhamel truncation equals `weylOrder2M` on `MvPolynomial Pair6 R`. -/
theorem weylOrder2M_duhamel_trunc2 {R : Type*} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)]
    (i : R) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) (q : MvPolynomial Pair6 R) :
    (∑ m ∈ Finset.range 3, algebraMap ℚ R (bernoulli' m / (m.factorial : ℚ)) • ∑ α : Fin 6,
      ∑ β : Fin 6, (polyDiffHeisX R α β * weylCMatPow g (polyDiffHeisK R i) m μ ν α β) q) =
      weylOrder2M g (polyDiffHeisX R) (polyDiffHeisK R i) μ ν q := by
  rw [Finset.sum_range_succ, weylOrder1M_duhamel_trunc1 i hg μ ν q,
    show bernoulli' 2 / ((2 : ℕ).factorial : ℚ) = 1 / 12 by rw [bernoulli'_two]; norm_num]
  simp_rw [weylCMatPow_two, ← LinearMap.sum_apply]
  rw [← LinearMap.smul_apply, ← LinearMap.add_apply, weylOrder2M_apply]

private theorem weylCMat_eq_zero_of_deg0 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (i : R) (μ ν α β : Fin 6) {q : MvPolynomial Pair6 R}
    (hq : q.totalDegree = 0) : weylCMat g (polyDiffHeisK R i) μ ν α β q = 0 := by
  have hK (ρ σ : Fin 6) : polyDiffHeisK R i ρ σ q = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq]
    rcases lt_trichotomy ρ σ with h | rfl | h
    · simp [polyDiffHeisK_apply_lt R i h]
    · simp [(polyDiffHeis_isHeisenbergPair (R := R) i).k_diag ρ]
    · simp [(polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm ρ σ, polyDiffHeisK_apply_lt R i h]
  simp only [weylCMat_apply, LinearMap.smul_apply, LinearMap.sum_apply, hK, smul_zero,
    Finset.sum_const_zero]

private theorem weylCMatSq_eq_zero_of_deg_le_one {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g : Matrix (Fin 6) (Fin 6) R) (i : R) (μ ν α β : Fin 6) {q : MvPolynomial Pair6 R}
    (hq : q.totalDegree ≤ 1) : weylCMatSq g (polyDiffHeisK R i) μ ν α β q = 0 := by
  have hK (ρ σ : Fin 6) : (polyDiffHeisK R i ρ σ q).totalDegree ≤ q.totalDegree - 1 := by
    rcases lt_trichotomy ρ σ with h | rfl | h
    · rw [polyDiffHeisK_apply_lt R i h]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_pderiv_le _ q)
    · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_diag ρ]; simp
    · rw [(polyDiffHeis_isHeisenbergPair (R := R) i).k_antisymm ρ σ, LinearMap.neg_apply,
        polyDiffHeisK_apply_lt R i h, MvPolynomial.totalDegree_neg]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_pderiv_le _ q)
  have hC (ρ σ : Fin 6) : (weylCMat g (polyDiffHeisK R i) ρ σ α β q).totalDegree ≤
      q.totalDegree - 1 := by
    simp only [weylCMat_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_finsetSum_le
      fun a _ => MvPolynomial.totalDegree_finsetSum_le fun b _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (hK a b))
  simp only [weylCMatSq_apply, LinearMap.sum_apply, mul_apply_eq_comp]
  exact Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun σ _ => weylCMat_eq_zero_of_deg0 g i
    μ ν ρ σ (Nat.eq_zero_of_le_zero ((hC ρ σ).trans (Nat.sub_le_sub_right hq 1)))

/-- For linear polynomials (`totalDegree ≤ 1`), `yangWeylM` reduces to `weylOrder1M`. -/
theorem weylOrder1M_yangWeylM_of_totalDegree_le_one {R : Type*} [CommRing R] [Algebra ℚ R]
    [Invertible (2 : R)] {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g)
    [Invertible g] (μ ν : Fin 6) {q : MvPolynomial Pair6 R} (hq : q.totalDegree ≤ 1) :
    yangWeylM (so15DeformedBasis g hg) i hi μ ν q =
      weylOrder1M g (polyDiffHeisX R) (polyDiffHeisK R i) μ ν q := by
  rw [yangWeylOp_eq_duhamel_weylCMat hi hg μ ν q, ← weylOrder1M_duhamel_trunc1 i hg μ ν q]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
  · have hz : ∀ α β : Fin 6, (polyDiffHeisX R α β *
        weylCMatPow g (polyDiffHeisK R i) 1 μ ν α β) q = 0 := fun α β => by
      rw [mul_apply_eq_comp, weylCMatPow_one, weylCMat_eq_zero_of_deg0 g i μ ν α β h0, map_zero]
    rw [h0, Finset.range_one, Finset.sum_singleton, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton]; simp [hz]
  · rw [h1]

/-- For quadratic polynomials (`totalDegree ≤ 2`), `yangWeylM` reduces to `weylOrder2M`. -/
theorem weylOrder2M_yangWeylM_of_totalDegree_le_two {R : Type*} [CommRing R] [Algebra ℚ R]
    [Invertible (2 : R)] {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g)
    [Invertible g] (μ ν : Fin 6) {q : MvPolynomial Pair6 R} (hq : q.totalDegree ≤ 2) :
    yangWeylM (so15DeformedBasis g hg) i hi μ ν q =
      weylOrder2M g (polyDiffHeisX R) (polyDiffHeisK R i) μ ν q := by
  rcases Nat.lt_or_eq_of_le hq with hlt | h2
  · have hle1 : q.totalDegree ≤ 1 := Nat.lt_succ_iff.mp hlt
    rw [weylOrder1M_yangWeylM_of_totalDegree_le_one hi hg μ ν hle1, weylOrder2M_apply,
      LinearMap.add_apply, LinearMap.smul_apply]
    simp_rw [LinearMap.sum_apply, mul_apply_eq_comp,
      weylCMatSq_eq_zero_of_deg_le_one g i _ _ _ _ hle1, map_zero, Finset.sum_const_zero,
      smul_zero, add_zero]
  · rw [yangWeylOp_eq_duhamel_weylCMat hi hg μ ν q, h2, weylOrder2M_duhamel_trunc2 i hg μ ν q]

/-! ### 2. Exact commutator $[\tilde{M}_{\mu\nu}^{(1)}, K^{\rho\sigma}]$ -/

/-- Exact commutator $[\tilde{M}_{\mu\nu}^{(1)}, K^{\rho\sigma}]$. -/
theorem weylOrder1M_heisK_bracket {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν ρ σ : Fin 6) :
    ⁅weylOrder1M g X K μ ν, K ρ σ⁆ =
      i0 • (((if μ = ρ ∧ ν = σ then 1 else 0) - (if μ = σ ∧ ν = ρ then 1 else 0)) : A) +
      (i0 * ⅟(2 : R)) • ((if μ = ρ then lowerFirstIndex g K ν σ else 0) -
        (if ν = ρ then lowerFirstIndex g K μ σ else 0) +
        (if ν = σ then lowerFirstIndex g K μ ρ else 0) -
        (if μ = σ then lowerFirstIndex g K ν ρ else 0)) := by
  have hsum (f : Fin 6 → A) : ⁅∑ α : Fin 6, f α, K ρ σ⁆ = ∑ α : Fin 6, ⁅f α, K ρ σ⁆ :=
    map_sum (AddMonoidHom.mk' (fun z : A => ⁅z, K ρ σ⁆) fun _ _ => add_lie _ _ _) f _
  have hLK (a b : Fin 6) : ⁅lowerFirstIndex g K a b, K ρ σ⁆ = 0 := by
    rw [lowerFirstIndex_apply, hsum]; exact Finset.sum_eq_zero fun τ _ => by
      rw [smul_lie, hXK.k_comm, smul_zero]
  have hbr (u v : Fin 6) : (∑ α : Fin 6, ⁅X u α * lowerFirstIndex g K v α, K ρ σ⁆) = i0 •
      ((if u = ρ then lowerFirstIndex g K v σ else 0) -
       (if u = σ then lowerFirstIndex g K v ρ else 0)) := by
    have ht (α : Fin 6) : ⁅X u α * lowerFirstIndex g K v α, K ρ σ⁆ = i0 • ((if u = ρ ∧ α = σ
        then lowerFirstIndex g K v α else 0) - (if u = σ ∧ α = ρ then lowerFirstIndex g K v α
        else 0)) := by rw [assoc_mul_lie', hLK, mul_zero, zero_add, hXK.xk_comm,
          Algebra.smul_mul_assoc, sub_mul, ite_mul, ite_mul, one_mul, zero_mul]
    have hδ (a b : Fin 6) : (∑ α : Fin 6, if u = a ∧ α = b then lowerFirstIndex g K v α else 0) =
        if u = a then lowerFirstIndex g K v b else 0 := by by_cases h : u = a <;> simp [h]
    simp_rw [ht, ← Finset.smul_sum, Finset.sum_sub_distrib, hδ ρ σ, hδ σ ρ]
  rw [weylOrder1M_apply, add_lie, hXK.xk_comm, smul_lie, hsum]; simp_rw [sub_lie]
  rw [Finset.sum_sub_distrib, hbr μ ν, hbr ν μ, ← smul_sub, smul_smul, mul_comm (⅟(2 : R)) i0]
  congr 2; abel

/-! ### 3. 4D components of `weylOrder1M` and errata -/

section MetricComponents
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {i0 A0 B0 r α αInv β βInv : R} {a b : Fin 4 → R} {X K : Fin 6 → Fin 6 → A}

private theorem heisK_cast4 (K : Fin 6 → Fin 6 → A) (hβ : β * βInv = 1) (j : Fin 4) :
    K (j.castAdd 2) 4 = β • heisQ βInv K j := by rw [heisQ_apply, smul_smul, hβ, one_smul]
private theorem heisK_cast5 (K : Fin 6 → Fin 6 → A) (hα : α * αInv = 1) (j : Fin 4) :
    K (j.castAdd 2) 5 = α • heisY αInv K j := by rw [heisY_apply, smul_smul, hα, one_smul]
private theorem heisK_45 (K : Fin 6 → Fin 6 → A) (hα : α * αInv = 1) (hβ : β * βInv = 1) :
    K 4 5 = (α * β) • heisW αInv βInv K := by rw [heisW_apply, smul_smul,
  show α * β * (αInv * βInv) = α * αInv * (β * βInv) by ring, hα, hβ, mul_one, one_smul]
private theorem heisX_cast4 (X : Fin 6 → Fin 6 → A) (hβ : β * βInv = 1) (i : Fin 4) :
    X (i.castAdd 2) 4 = βInv • yangX β X i := by
  rw [yangX_def, smul_smul, mul_comm βInv β, hβ, one_smul]
private theorem heisX_cast5 (X : Fin 6 → Fin 6 → A) (hα : α * αInv = 1) (i : Fin 4) :
    X (i.castAdd 2) 5 = αInv • yangP α X i := by
  rw [yangP_def, smul_smul, mul_comm αInv α, hα, one_smul]
private theorem heisX_45 (X : Fin 6 → Fin 6 → A) (hα : α * αInv = 1) (hβ : β * βInv = 1) :
    X 4 5 = (αInv * βInv) • yangH α β X := by rw [yangH_def, smul_smul,
  show αInv * βInv * (α * β) = α * αInv * (β * βInv) by ring, hα, hβ, mul_one, one_smul]

private theorem lower_row_castAdd (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) {g : Matrix (Fin 6) (Fin 6) R} {r0 : Fin 6} {c : Fin 4 → R} {d4 d5 : R}
    (hc : ∀ k : Fin 4, g r0 (k.castAdd 2) = c k) (hd4 : g r0 4 = d4) (hd5 : g r0 5 = d5)
    (j : Fin 4) : lowerFirstIndex g K r0 (j.castAdd 2) = -((∑ k : Fin 4, c k • yangM K j k) +
      (β * d4) • heisQ βInv K j + (α * d5) • heisY αInv K j) := by
  have hsum : (∑ k : Fin 4, c k • K (k.castAdd 2) (j.castAdd 2)) =
      -∑ k : Fin 4, c k • yangM K j k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hXK.k_antisymm (k.castAdd 2) (j.castAdd 2), smul_neg, yangM_def]
  rw [lowerFirstIndex_apply, sum_fin6_split]
  simp_rw [hc]
  rw [hd4, hd5, hXK.k_antisymm 4 (j.castAdd 2), hXK.k_antisymm 5 (j.castAdd 2),
    heisK_cast4 K hβ j, heisK_cast5 K hα j, hsum]
  simp only [smul_neg, smul_smul, mul_comm d4 β, mul_comm d5 α]
  module

private theorem lower_row_four (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) {g : Matrix (Fin 6) (Fin 6) R} {r0 : Fin 6} {c : Fin 4 → R} {d5 : R}
    (hc : ∀ k : Fin 4, g r0 (k.castAdd 2) = c k) (hd5 : g r0 5 = d5) :
    lowerFirstIndex g K r0 4 =
      β • ((∑ j : Fin 4, c j • heisQ βInv K j) - (α * d5) • heisW αInv βInv K) := by
  rw [lowerFirstIndex_apply, sum_fin6_split]; simp_rw [hc]
  rw [hd5, hXK.k_diag 4, hXK.k_antisymm 5 4, smul_zero, add_zero]
  simp only [heisK_cast4 K hβ, heisK_45 K hα hβ, smul_sub, smul_neg, smul_smul, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun j _ => by rw [mul_comm (c j) β],
    show d5 * (α * β) = β * (α * d5) by ring]; abel

private theorem lower_row_five (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) {g : Matrix (Fin 6) (Fin 6) R} {r0 : Fin 6} {c : Fin 4 → R} {d4 : R}
    (hc : ∀ k : Fin 4, g r0 (k.castAdd 2) = c k) (hd4 : g r0 4 = d4) :
    lowerFirstIndex g K r0 5 =
      α • ((∑ j : Fin 4, c j • heisY αInv K j) + (β * d4) • heisW αInv βInv K) := by
  rw [lowerFirstIndex_apply, sum_fin6_split]; simp_rw [hc]
  rw [hd4, hXK.k_diag 5, smul_zero, add_zero]
  simp only [heisK_cast5 K hα, heisK_45 K hα hβ, smul_add, smul_smul, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun j _ => by rw [mul_comm (c j) α],
    show d4 * (α * β) = α * (β * d4) by ring]

private theorem lower_cc (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) (i j : Fin 4) :
    lowerFirstIndex (deformedMetric A0 B0 r a b) K (i.castAdd 2) (j.castAdd 2) =
      lower4 (fun l => yangM K l j) i - (β * a i) • heisQ βInv K j -
        (α * b i) • heisY αInv K j := by
  rw [lower_row_castAdd hXK hα hβ (deformedMetric_apply_castAdd A0 B0 r a b i)
      (deformedMetric_apply_castAdd_four A0 B0 r a b i)
      (deformedMetric_apply_castAdd_five A0 B0 r a b i),
    neg_add, neg_add, lower4_eq_sum_eta4 R (fun l => yangM K l j) i,
    show -(∑ k : Fin 4, eta4 R i k • yangM K j k) = ∑ k : Fin 4, eta4 R i k • yangM K k j by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by
        rw [yangM_def, yangM_def, hXK.k_antisymm (j.castAdd 2), smul_neg, neg_neg]]; abel

private theorem lower_c4 (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) (j : Fin 4) :
    lowerFirstIndex (deformedMetric A0 B0 r a b) K (j.castAdd 2) 4 =
      β • (lower4 (heisQ βInv K) j - (α * b j) • heisW αInv βInv K) := by
  rw [lower_row_four hXK hα hβ (deformedMetric_apply_castAdd A0 B0 r a b j)
    (deformedMetric_apply_castAdd_five A0 B0 r a b j), lower4_eq_sum_eta4 R]

private theorem lower_c5 (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) (j : Fin 4) :
    lowerFirstIndex (deformedMetric A0 B0 r a b) K (j.castAdd 2) 5 =
      α • (lower4 (heisY αInv K) j + (β * a j) • heisW αInv βInv K) := by
  rw [lower_row_five hXK hα hβ (deformedMetric_apply_castAdd A0 B0 r a b j)
    (deformedMetric_apply_castAdd_four A0 B0 r a b j), lower4_eq_sum_eta4 R]
end MetricComponents

section FourDExpansions
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]
variable {i0 A0 B0 r α αInv β βInv : R} {a b : Fin 4 → R}
variable {g : Matrix (Fin 6) (Fin 6) R} {X K : Fin 6 → Fin 6 → A}

/-- First-order $4\mathrm{D}$ Lorentz realization $\tilde{M}_{ij}^{(1)}$. -/
theorem weylOrder1M_ij (hXK : IsHeisenbergPair i0 X K) (hg : g = deformedMetric A0 B0 r a b)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) (i j : Fin 4) :
    let X4 := yangX β X; let P4 := yangP α X; let Xij := yangM X; let Kij := yangM K
    let Q := heisQ βInv K; let Y := heisY αInv K; let W := heisW αInv βInv K
    weylOrder1M g X K (i.castAdd 2) (j.castAdd 2) = Xij i j + ⅟(2 : R) • (
      (∑ k : Fin 4, Xij i k * (lower4 (fun l => Kij l k) j - (β * a j) • Q k -
        (α * b j) • Y k)) + X4 i * (lower4 Q j - (α * b j) • W) +
      P4 i * (lower4 Y j + (β * a j) • W) -
      ((∑ k : Fin 4, Xij j k * (lower4 (fun l => Kij l k) i - (β * a i) • Q k -
        (α * b i) • Y k)) + X4 j * (lower4 Q i - (α * b i) • W) +
      P4 j * (lower4 Y i + (β * a i) • W))) := by
  subst hg; rw [weylOrder1M_apply]; simp only [Finset.sum_sub_distrib, sum_fin6_split]
  simp_rw [lower_cc (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ]
  rw [lower_c4 (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ j,
    lower_c4 (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ i,
    lower_c5 (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ j,
    lower_c5 (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ i,
    heisX_cast4 X hβ i, heisX_cast4 X hβ j, heisX_cast5 X hα i, heisX_cast5 X hα j]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hβ, hα, one_smul, yangM_def]

/-- First-order $4\mathrm{D}$ position realization $\tilde{X}_i^{(1)}$. -/
theorem weylOrder1M_X (hXK : IsHeisenbergPair i0 X K) (hg : g = deformedMetric A0 B0 r a b)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) (i : Fin 4) :
    let X4 := yangX β X; let P4 := yangP α X; let H4 := yangH α β X
    let Xij := yangM X; let Kij := yangM K; let Q := heisQ βInv K
    let Y := heisY αInv K; let W := heisW αInv βInv K
    β • weylOrder1M g X K (i.castAdd 2) 4 = X4 i + ⅟(2 : R) • (
      -β • (∑ j : Fin 4, Xij i j * ((∑ k : Fin 4, a k • Kij j k) +
        (β * aTilde A0 a) • Q j + (α * rhoTilde A0 B0 r a b) • Y j)) +
      β • (X4 i * ((∑ j : Fin 4, a j • Q j) - (α * rhoTilde A0 B0 r a b) • W)) +
      ∑ j : Fin 4, X4 j * (lower4 (fun l => Kij l j) i - (β * a i) • Q j - (α * b i) • Y j) +
      β • (P4 i * ((∑ j : Fin 4, a j • Y j) + (β * aTilde A0 a) • W)) -
      H4 * (lower4 Y i + (β * a i) • W)) := by
  subst hg; rw [weylOrder1M_apply, smul_add, smul_comm β (⅟(2 : R))]; congr 2
  simp only [Finset.sum_sub_distrib, sum_fin6_split, smul_sub, smul_add]
  simp_rw [lower_row_castAdd hXK hα hβ (deformedMetric_apply_four_castAdd A0 B0 r a b)
      (deformedMetric_apply_four_four A0 B0 r a b) (deformedMetric_apply_four_five A0 B0 r a b),
    lower_cc (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ,
    fun k : Fin 4 => hXK.x_antisymm 4 (k.castAdd 2), heisX_cast4 X hβ, heisX_cast5 X hα,
    heisX_45 X hα hβ, hXK.x_diag 4, zero_mul, smul_zero, add_zero]
  rw [lower_row_four hXK hα hβ (deformedMetric_apply_four_castAdd A0 B0 r a b)
      (deformedMetric_apply_four_five A0 B0 r a b),
    lower_row_five hXK hα hβ (deformedMetric_apply_four_castAdd A0 B0 r a b)
      (deformedMetric_apply_four_four A0 B0 r a b),
    lower_c5 (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ i]
  simp only [neg_mul, mul_neg, neg_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    hβ, hα, show β * (α * (αInv * βInv)) = 1 by rw [← mul_assoc α, hα, one_mul, hβ], one_smul]
  simp only [mul_add, mul_sub, smul_add, smul_sub, smul_neg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul, hβ, one_smul,
    yangM_def]; abel

/-- Repaired first-order $4\mathrm{D}$ momentum realization $\tilde{P}_i^{(1)}$ (removing the
spurious $\beta$ multiplying $b_j Q^j$). -/
theorem weylOrder1M_P (hXK : IsHeisenbergPair i0 X K) (hg : g = deformedMetric A0 B0 r a b)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) (i : Fin 4) :
    let X4 := yangX β X; let P4 := yangP α X; let H4 := yangH α β X
    let Xij := yangM X; let Kij := yangM K; let Q := heisQ βInv K
    let Y := heisY αInv K; let W := heisW αInv βInv K
    α • weylOrder1M g X K (i.castAdd 2) 5 = P4 i + ⅟(2 : R) • (
      -α • (∑ j : Fin 4, Xij i j * ((∑ k : Fin 4, b k • Kij j k) +
        (α * bTilde B0 b) • Y j + (β * rhoTilde A0 B0 r a b) • Q j)) +
      α • (P4 i * ((∑ j : Fin 4, b j • Y j) + (β * rhoTilde A0 B0 r a b) • W)) +
      ∑ j : Fin 4, P4 j * (lower4 (fun l => Kij l j) i - (α * b i) • Y j - (β * a i) • Q j) +
      α • (X4 i * ((∑ j : Fin 4, b j • Q j) - (α * bTilde B0 b) • W)) +
      H4 * (lower4 Q i - (α * b i) • W)) := by
  subst hg; rw [weylOrder1M_apply, smul_add, smul_comm α (⅟(2 : R))]; congr 2
  simp only [Finset.sum_sub_distrib, sum_fin6_split, smul_sub, smul_add]
  simp_rw [lower_row_castAdd hXK hα hβ (deformedMetric_apply_five_castAdd A0 B0 r a b)
      (deformedMetric_apply_five_four A0 B0 r a b) (deformedMetric_apply_five_five A0 B0 r a b),
    lower_cc (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ,
    fun k : Fin 4 => hXK.x_antisymm 5 (k.castAdd 2), hXK.x_antisymm 5 4, heisX_cast4 X hβ,
    heisX_cast5 X hα, heisX_45 X hα hβ, hXK.x_diag 5, zero_mul, smul_zero, add_zero]
  rw [lower_row_four hXK hα hβ (deformedMetric_apply_five_castAdd A0 B0 r a b)
      (deformedMetric_apply_five_five A0 B0 r a b),
    lower_row_five hXK hα hβ (deformedMetric_apply_five_castAdd A0 B0 r a b)
      (deformedMetric_apply_five_four A0 B0 r a b),
    lower_c4 (A0 := A0) (B0 := B0) (r := r) (a := a) (b := b) hXK hα hβ i]
  simp only [neg_mul, mul_neg, neg_smul, smul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, hβ, hα, show α * (β * (αInv * βInv)) = 1 by
      rw [show α * (β * (αInv * βInv)) = α * αInv * (β * βInv) by ring, hα, hβ, mul_one], one_smul]
  simp only [mul_add, mul_sub, smul_add, smul_sub, smul_neg, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul, hα, one_smul,
    yangM_def]; abel

/-- Repaired first-order $4\mathrm{D}$ generator $\tilde{H}^{(1)}$ (fixing the sign
$-\beta\tilde{\rho} Q^i$ to $+\beta\tilde{\rho} Q^i$). -/
theorem weylOrder1M_H (hXK : IsHeisenbergPair i0 X K) (hg : g = deformedMetric A0 B0 r a b)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) :
    let X4 := yangX β X; let P4 := yangP α X; let H4 := yangH α β X
    let Q := heisQ βInv K; let Y := heisY αInv K; let Kij := yangM K
    (α * β) • weylOrder1M g X K 4 5 = H4 + ⅟(2 : R) • (
      α • (∑ i : Fin 4, X4 i * ((α * bTilde B0 b) • Y i +
        (β * rhoTilde A0 B0 r a b) • Q i + ∑ j : Fin 4, b j • Kij i j)) -
      β • (∑ i : Fin 4, P4 i * ((β * aTilde A0 a) • Q i +
        (α * rhoTilde A0 B0 r a b) • Y i + ∑ j : Fin 4, a j • Kij i j)) +
      H4 * ((∑ i : Fin 4, (β * a i) • Q i) + (∑ i : Fin 4, (α * b i) • Y i))) := by
  subst hg; rw [weylOrder1M_apply, smul_add, smul_comm (α * β) (⅟(2 : R))]; congr 2
  simp only [Finset.sum_sub_distrib, sum_fin6_split, smul_sub, smul_add]
  simp_rw [lower_row_castAdd hXK hα hβ (deformedMetric_apply_five_castAdd A0 B0 r a b)
      (deformedMetric_apply_five_four A0 B0 r a b) (deformedMetric_apply_five_five A0 B0 r a b),
    lower_row_castAdd hXK hα hβ (deformedMetric_apply_four_castAdd A0 B0 r a b)
      (deformedMetric_apply_four_four A0 B0 r a b) (deformedMetric_apply_four_five A0 B0 r a b),
    fun k : Fin 4 => hXK.x_antisymm 4 (k.castAdd 2),
    fun k : Fin 4 => hXK.x_antisymm 5 (k.castAdd 2), hXK.x_antisymm 5 4, heisX_cast4 X hβ,
    heisX_cast5 X hα, heisX_45 X hα hβ, hXK.x_diag 4, hXK.x_diag 5, zero_mul, smul_zero, add_zero]
  rw [lower_row_five hXK hα hβ (deformedMetric_apply_five_castAdd A0 B0 r a b)
      (deformedMetric_apply_five_four A0 B0 r a b),
    lower_row_four hXK hα hβ (deformedMetric_apply_four_castAdd A0 B0 r a b)
      (deformedMetric_apply_four_five A0 B0 r a b)]
  have hc1 : α * (β * (α * (αInv * βInv))) = α := by rw [show α * (β * (α * (αInv * βInv))) =
    α * αInv * (β * βInv) * α by ring, hα, hβ, one_mul, one_mul]
  have hc2 : α * (β * (β * (αInv * βInv))) = β := by rw [show α * (β * (β * (αInv * βInv))) =
    α * αInv * (β * βInv) * β by ring, hα, hβ, one_mul, one_mul]
  have hc3 : α * (β * βInv) = α := by rw [hβ, mul_one]
  have hc4 : α * (β * αInv) = β := by rw [mul_left_comm, hα, mul_one]
  simp only [neg_mul, mul_neg, smul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    mul_assoc, hc1, hc2, neg_neg]
  simp only [mul_add, mul_sub, smul_add, smul_sub, Finset.sum_add_distrib, Finset.smul_sum,
    Finset.mul_sum]
  simp only [smul_smul, mul_assoc, hc3, hc4]; simp only [Algebra.mul_smul_comm, smul_smul]
  rw [show α * (β * rhoTilde A0 B0 r a b) = β * (α * rhoTilde A0 B0 r a b) by ring]; abel

private noncomputable def eval04Im (T : WeylAlgebra ℂ Pair6) : ℝ :=
  (MvPolynomial.constantCoeff (MvPolynomial.pderiv ⟨(0, 4), by decide⟩
    ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T) (MvPolynomial.X ⟨(0, 4), by decide⟩)))).im

private theorem eval04Im_add (x y : WeylAlgebra ℂ Pair6) :
    eval04Im (x + y) = eval04Im x + eval04Im y := by simp [eval04Im]

private theorem yangX_mul_heisQ_eval_im (β βInv : ℂ) (hβ : β * βInv = 1) (j : Fin 4) :
    eval04Im (yangX β (weylHeisX ℂ) j * heisQ βInv (weylHeisK ℂ Complex.I) j) =
      if j = 0 then -1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have hq : (WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6
        (heisQ βInv (weylHeisK ℂ Complex.I) 0)) (MvPolynomial.X ⟨(0, 4), by decide⟩) =
        (βInv * -Complex.I) • (1 : MvPolynomial Pair6 ℂ) := by simp [heisQ_apply, smul_smul]
    have hx : (WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 (yangX β (weylHeisX ℂ) 0 *
        heisQ βInv (weylHeisK ℂ Complex.I) 0)) (MvPolynomial.X ⟨(0, 4), by decide⟩) =
        (-Complex.I) • MvPolynomial.X ⟨(0, 4), by decide⟩ := by
      rw [map_mul, mul_apply_eq_comp, hq, map_smul, yangX_def, map_smul,
        LinearMap.smul_apply, weylHeisX_apply_lt ℂ (by decide : ((0 : Fin 4).castAdd 2) < 4),
        WeylAlgebra.toPolynomialEndAlgHom_X, MvPolynomial.weylMulX_apply, mul_one, smul_smul,
        show (βInv * -Complex.I) * β = -(β * βInv) * Complex.I by ring, hβ, neg_one_mul]; rfl
    rw [eval04Im, hx]; simp
  · have hlt : j.castAdd 2 < 4 := j.isLt
    have hne : (⟨(0, 4), by decide⟩ : Pair6) ≠ ⟨(j.castAdd 2, 4), hlt⟩ := fun h =>
      hj (Fin.ext (by simpa using (congrArg (fun q : Pair6 => q.1.1.1) h).symm))
    have hq : (WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6
        (heisQ βInv (weylHeisK ℂ Complex.I) j)) (MvPolynomial.X ⟨(0, 4), by decide⟩) = 0 := by
      rw [heisQ_apply, weylHeisK_apply_lt ℂ Complex.I hlt, map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, WeylAlgebra.toPolynomialEndAlgHom_D,
        MvPolynomial.weylPderiv_apply, MvPolynomial.pderiv_X_of_ne hne, smul_zero, smul_zero]
    rw [eval04Im, map_mul, mul_apply_eq_comp, hq]; simp [hj]

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6` to the spurious $\beta$ multiplying
$b_j Q^j$ in the momentum expansion of `arXiv:2404.01792v1`. -/
theorem weylOrder1M_P_eq409_paper_counterexample :
    let b : Fin 4 → ℂ := ![1, 0, 0, 0]; let g := deformedMetric (1 : ℂ) 1 0 0 b
    let x := weylHeisX ℂ; let k := weylHeisK ℂ Complex.I; let X4 := yangX (2 : ℂ) x
    let P4 := yangP (1 : ℂ) x; let H4 := yangH (1 : ℂ) 2 x; let Xij := yangM x
    let Q := heisQ (2 : ℂ)⁻¹ k; let Y := heisY (1 : ℂ) k; let W := heisW (1 : ℂ) (2 : ℂ)⁻¹ k
    let Kij := yangM k
    IsHeisenbergPair Complex.I x k ∧ (1 : ℂ) • weylOrder1M g x k ((0 : Fin 4).castAdd 2) 5 ≠
      P4 0 + ⅟(2 : ℂ) • (-(1 : ℂ) • (∑ j : Fin 4, Xij 0 j * ((∑ l : Fin 4, b l • Kij j l) +
          (1 * bTilde (1 : ℂ) b) • Y j + (2 * rhoTilde (1 : ℂ) 1 0 0 b) • Q j)) +
        (1 : ℂ) • (P4 0 * ((∑ j : Fin 4, b j • Y j) + (2 * rhoTilde (1 : ℂ) 1 0 0 b) • W)) +
        ∑ j : Fin 4, P4 j * (lower4 (fun l => Kij l j) 0 - (1 * b 0) • Y j -
          (2 * (0 : Fin 4 → ℂ) 0) • Q j) +
        (1 : ℂ) • (X4 0 * ((2 : ℂ) • (∑ j : Fin 4, b j • Q j) - (1 * bTilde (1 : ℂ) b) • W)) +
        H4 * (lower4 Q 0 - (1 * b 0) • W)) := by
  let b : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun heq => ?_⟩
  rw [weylOrder1M_P hk rfl (α := 1) (αInv := 1) (β := 2) (βInv := (2 : ℂ)⁻¹) (by norm_num)
    (by norm_num) 0] at heq
  have h1 := congrArg (fun T => (2 : ℂ) • T) (add_left_cancel heq)
  simp only [smul_smul, show (2 : ℂ) * ⅟(2 : ℂ) = 1 by norm_num, one_smul] at h1
  have h2 := add_left_cancel (add_right_cancel h1)
  rw [mul_sub, mul_sub] at h2; simp only [sub_eq_add_neg] at h2
  have h3 := add_right_cancel h2; rw [two_smul, mul_add] at h3
  have h4 : yangX (2 : ℂ) (weylHeisX ℂ) 0 *
      (∑ j : Fin 4, b j • heisQ (2 : ℂ)⁻¹ (weylHeisK ℂ Complex.I) j) = 0 :=
    (add_left_cancel (by simpa only [add_zero] using h3)).symm
  have hev := congrArg eval04Im (show yangX (2 : ℂ) (weylHeisX ℂ) 0 *
    heisQ (2 : ℂ)⁻¹ (weylHeisK ℂ Complex.I) 0 = 0 by simpa [b, Fin.sum_univ_four] using h4)
  rw [yangX_mul_heisQ_eval_im 2 (2 : ℂ)⁻¹ (by norm_num) 0] at hev; simp [eval04Im] at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6` to the wrong sign
$-\beta\tilde{\rho} Q^i$ in the $\tilde{H}$ expansion of `arXiv:2404.01792v1`, using the
non-singular metric $A = 5/3, B = 1, r = 3/5$ ($\tilde{\rho} = 1$, $\det g = -16/9 \ne 0$). -/
theorem weylOrder1M_H_eq411_paper_counterexample :
    let g := deformedMetric (5 / 3 : ℂ) 1 (3 / 5) 0 0; let x := weylHeisX ℂ
    let k := weylHeisK ℂ Complex.I; let X4 := yangX (1 : ℂ) x; let P4 := yangP (1 : ℂ) x
    let H4 := yangH (1 : ℂ) 1 x; let Q := heisQ (1 : ℂ) k; let Y := heisY (1 : ℂ) k
    let Kij := yangM k
    g.det ≠ 0 ∧ IsHeisenbergPair Complex.I x k ∧ ((1 : ℂ) * 1) • weylOrder1M g x k 4 5 ≠
      H4 + ⅟(2 : ℂ) • ((1 : ℂ) • (∑ i : Fin 4, X4 i * ((1 * bTilde (1 : ℂ) 0) • Y i -
          (1 * rhoTilde (5 / 3 : ℂ) 1 (3 / 5) 0 0) • Q i +
          ∑ j : Fin 4, (0 : Fin 4 → ℂ) j • Kij i j)) -
        (1 : ℂ) • (∑ i : Fin 4, P4 i * ((1 * aTilde (5 / 3 : ℂ) 0) • Q i +
          (1 * rhoTilde (5 / 3 : ℂ) 1 (3 / 5) 0 0) • Y i +
          ∑ j : Fin 4, (0 : Fin 4 → ℂ) j • Kij i j)) +
        H4 * ((∑ i : Fin 4, (1 * (0 : Fin 4 → ℂ) i) • Q i) +
          (∑ i : Fin 4, (1 * (0 : Fin 4 → ℂ) i) • Y i))) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  have hdet : (deformedMetric (5 / 3 : ℂ) 1 (3 / 5) 0 0).det ≠ 0 := by
    rw [det_deformedMetric 0 0 (by norm_num : (3 / 5 : ℂ) ^ 2 + (4 / 5 : ℂ) ^ 2 = 1)]; norm_num
  refine ⟨hdet, hk, fun heq => ?_⟩
  rw [weylOrder1M_H hk rfl (α := 1) (αInv := 1) (β := 1) (βInv := 1) (by norm_num)
    (by norm_num)] at heq
  have h1 := congrArg (fun T => (2 : ℂ) • T) (add_left_cancel heq)
  simp only [smul_smul, show (2 : ℂ) * ⅟(2 : ℂ) = 1 by norm_num, one_smul] at h1
  have h2 := add_right_cancel h1; simp only [sub_eq_add_neg] at h2
  have h3 := add_right_cancel h2
  have hrho : rhoTilde (5 / 3 : ℂ) 1 (3 / 5) 0 0 = 1 := by simp [rhoTilde_def, lorentzDot_def]
  simp only [hrho, one_smul, one_mul, mul_one, zero_smul, Pi.zero_apply, Finset.sum_const_zero,
    add_zero, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib] at h3
  have hev := congrArg eval04Im (cancel_two_smul' ℂ (add_left_cancel h3))
  rw [Fin.sum_univ_four, eval04Im_add, eval04Im_add, eval04Im_add] at hev
  simp only [yangX_mul_heisQ_eval_im 1 1 (by norm_num)] at hev; simp [eval04Im] at hev
end FourDExpansions

/-! ### 4. Similarity transformations $S \tilde{M} S^{-1}$ -/

/-- Conjugation by a unit $S \in A^\times$ preserves `IsSo15gGenerators i g`. -/
theorem IsSo15gGenerators.conj_unit {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {i : R} {g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → A}
    (hM : IsSo15gGenerators i g M) (S : Aˣ) :
    IsSo15gGenerators i g (fun μ ν => (S : A) * M μ ν * (S⁻¹ : Aˣ)) where
  antisymm μ ν := by rw [hM.antisymm μ ν, mul_neg, neg_mul]
  diag_zero μ := by rw [hM.diag_zero μ, mul_zero, zero_mul]
  bracket μ ν ρ σ := by
    have h1 (x y : A) : (S : A) * x * (S⁻¹ : Aˣ) * ((S : A) * y * (S⁻¹ : Aˣ)) =
        (S : A) * (x * y) * (S⁻¹ : Aˣ) := by
      calc (S : A) * x * (S⁻¹ : Aˣ) * ((S : A) * y * (S⁻¹ : Aˣ))
          = (S : A) * (x * (((S⁻¹ : Aˣ) * (S : A)) * y)) * (S⁻¹ : Aˣ) := by simp only [mul_assoc]
        _ = (S : A) * (x * y) * (S⁻¹ : Aˣ) := by rw [Units.inv_mul, one_mul]
    rw [show ⁅(S : A) * M μ ν * (S⁻¹ : Aˣ), (S : A) * M ρ σ * (S⁻¹ : Aˣ)⁆ =
        (S : A) * ⁅M μ ν, M ρ σ⁆ * (S⁻¹ : Aˣ) by
      simp only [Ring.lie_def, h1, ← mul_sub, ← sub_mul], hM.bracket]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul]

/-- Conjugation by $\exp(G)$ for nilpotent $G$ preserves `IsSo15gGenerators i g`. -/
theorem IsSo15gGenerators.conj_exp {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Module ℚ A]
    {i : R} {g : Matrix (Fin 6) (Fin 6) R} {M : Fin 6 → Fin 6 → A}
    (hM : IsSo15gGenerators i g M) {G : A} (hG : IsNilpotent G) :
    IsSo15gGenerators i g (fun μ ν => IsNilpotent.exp G * M μ ν * IsNilpotent.exp (-G)) :=
  hM.conj_unit ⟨IsNilpotent.exp G, IsNilpotent.exp (-G),
    IsNilpotent.exp_mul_exp_neg_self hG, IsNilpotent.exp_neg_mul_exp_self hG⟩

section SimSubmodule
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {i0 : R} {X K : Fin 6 → Fin 6 → A}

/-- Commutative $R$-subalgebra generated by the momenta $K^{\mu\nu}$. -/
def heisKSubalgebra (_hXK : IsHeisenbergPair i0 X K) : Subalgebra R A :=
  Algebra.adjoin R (Set.range fun p : Pair6 => K p.1.1 p.1.2)
theorem heisKSubalgebra_def (hXK : IsHeisenbergPair i0 X K) : heisKSubalgebra hXK =
    Algebra.adjoin R (Set.range fun p : Pair6 => K p.1.1 p.1.2) := by rw [heisKSubalgebra]

theorem mem_heisKSubalgebra_K (hXK : IsHeisenbergPair i0 X K) (μ ν : Fin 6) :
    K μ ν ∈ heisKSubalgebra hXK := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · exact Algebra.subset_adjoin ⟨⟨(μ, ν), h⟩, rfl⟩
  · rw [hXK.k_diag]; exact (heisKSubalgebra hXK).zero_mem
  · rw [hXK.k_antisymm]; exact (heisKSubalgebra hXK).neg_mem
      (Algebra.subset_adjoin ⟨⟨(ν, μ), h⟩, rfl⟩)

theorem heisKSubalgebra_comm (hXK : IsHeisenbergPair i0 X K) {f g : A}
    (hf : f ∈ heisKSubalgebra hXK) (hg : g ∈ heisKSubalgebra hXK) : Commute f g := by
  have hgen (q : Pair6) : ∀ a ∈ heisKSubalgebra hXK, Commute a (K q.1.1 q.1.2) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem _ hp =>
      obtain ⟨p, rfl⟩ := hp
      exact sub_eq_zero.mp (by simpa [Ring.lie_def] using hXK.k_comm p.1.1 p.1.2 q.1.1 q.1.2)
    | algebraMap r => exact Algebra.commutes r _
    | add _ _ _ _ h1 h2 => exact h1.add_left h2
    | mul _ _ _ _ h1 h2 => exact h1.mul_left h2
  induction hg using Algebra.adjoin_induction with
  | mem _ hq => obtain ⟨q, rfl⟩ := hq; exact hgen q f hf
  | algebraMap r => exact (Algebra.commutes r f).symm
  | add _ _ _ _ h1 h2 => exact h1.add_right h2
  | mul _ _ _ _ h1 h2 => exact h1.mul_right h2

theorem lowerFirstIndex_mem_heisKSubalgebra (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    lowerFirstIndex g K μ ν ∈ heisKSubalgebra hXK := by
  rw [lowerFirstIndex_apply]; exact (heisKSubalgebra hXK).sum_mem fun τ _ =>
    (heisKSubalgebra hXK).smul_mem (mem_heisKSubalgebra_K hXK τ ν) _

theorem weylCMat_mem_heisKSubalgebra [Invertible (2 : R)] (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν α β : Fin 6) :
    weylCMat g K μ ν α β ∈ heisKSubalgebra hXK := by
  let S := heisKSubalgebra hXK
  rw [weylCMat_apply]; exact S.smul_mem (S.sum_mem fun ρ _ => S.sum_mem fun σ _ =>
    S.smul_mem (mem_heisKSubalgebra_K hXK ρ σ) _) _

theorem weylCMatSq_mem_heisKSubalgebra [Invertible (2 : R)] (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν α β : Fin 6) :
    weylCMatSq g K μ ν α β ∈ heisKSubalgebra hXK := by
  let S := heisKSubalgebra hXK
  rw [weylCMatSq_apply]; exact S.sum_mem fun ρ _ => S.sum_mem fun σ _ => S.mul_mem
    (weylCMat_mem_heisKSubalgebra hXK g μ ν ρ σ) (weylCMat_mem_heisKSubalgebra hXK g ρ σ α β)

/-- $R$-submodule of operators linear in $X$ with right coefficients in `heisKSubalgebra hXK`. -/
def heisLinearInXSubmodule (hXK : IsHeisenbergPair i0 X K) : Submodule R A :=
  Submodule.span R {a : A | ∃ x ∈ Set.range (fun p : Pair6 => X p.1.1 p.1.2),
    ∃ f ∈ heisKSubalgebra hXK, a = x * f}
theorem heisLinearInXSubmodule_def (hXK : IsHeisenbergPair i0 X K) : heisLinearInXSubmodule hXK =
    Submodule.span R {a : A | ∃ x ∈ Set.range (fun p : Pair6 => X p.1.1 p.1.2),
      ∃ f ∈ heisKSubalgebra hXK, a = x * f} := by rw [heisLinearInXSubmodule]

theorem X_mul_mem_heisLinearInXSubmodule (hXK : IsHeisenbergPair i0 X K)
    (μ ν : Fin 6) {f : A} (hf : f ∈ heisKSubalgebra hXK) :
    X μ ν * f ∈ heisLinearInXSubmodule hXK := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · exact Submodule.subset_span ⟨X μ ν, ⟨⟨(μ, ν), h⟩, rfl⟩, f, hf, rfl⟩
  · rw [hXK.x_diag, zero_mul]; exact (heisLinearInXSubmodule hXK).zero_mem
  · rw [hXK.x_antisymm, neg_mul]; exact (heisLinearInXSubmodule hXK).neg_mem
      (Submodule.subset_span ⟨X ν μ, ⟨⟨(ν, μ), h⟩, rfl⟩, f, hf, rfl⟩)

theorem weylOrder1M_mem_heisLinearInXSubmodule [Invertible (2 : R)] (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    weylOrder1M g X K μ ν ∈ heisLinearInXSubmodule hXK := by
  let L := heisLinearInXSubmodule hXK
  rw [weylOrder1M_apply]; refine L.add_mem ?_ (L.smul_mem _ (L.sum_mem fun α _ => L.sub_mem
    (X_mul_mem_heisLinearInXSubmodule hXK μ α (lowerFirstIndex_mem_heisKSubalgebra hXK g ν α))
    (X_mul_mem_heisLinearInXSubmodule hXK ν α (lowerFirstIndex_mem_heisKSubalgebra hXK g μ α))))
  simpa using X_mul_mem_heisLinearInXSubmodule hXK μ ν (heisKSubalgebra hXK).one_mem

theorem weylOrder2M_mem_heisLinearInXSubmodule [Algebra ℚ R] [Invertible (2 : R)]
    (hXK : IsHeisenbergPair i0 X K) (g : Matrix (Fin 6) (Fin 6) R) (μ ν : Fin 6) :
    weylOrder2M g X K μ ν ∈ heisLinearInXSubmodule hXK := by
  let L := heisLinearInXSubmodule hXK
  rw [weylOrder2M_apply]; exact L.add_mem (weylOrder1M_mem_heisLinearInXSubmodule hXK g μ ν)
    (L.smul_mem _ (L.sum_mem fun α _ => L.sum_mem fun β _ =>
      X_mul_mem_heisLinearInXSubmodule hXK α β (weylCMatSq_mem_heisKSubalgebra hXK g μ ν α β)))

private theorem lie_X_mem_heisKSubalgebra (hXK : IsHeisenbergPair i0 X K) (p : Pair6)
    {f : A} (hf : f ∈ heisKSubalgebra hXK) : ⁅X p.1.1 p.1.2, f⁆ ∈ heisKSubalgebra hXK := by
  let S := heisKSubalgebra hXK
  induction hf using Algebra.adjoin_induction with
  | mem _ hq =>
    obtain ⟨q, rfl⟩ := hq
    rw [hXK.xk_comm]
    refine S.smul_mem
      (S.sub_mem (by split_ifs <;> first | exact S.one_mem | exact S.zero_mem)
        (by split_ifs <;> first | exact S.one_mem | exact S.zero_mem)) i0
  | algebraMap r => rw [Ring.lie_def, Algebra.commutes, sub_self]; exact S.zero_mem
  | add _ _ _ _ h1 h2 => rw [lie_add]; exact S.add_mem h1 h2
  | mul _ _ hx hy h1 h2 => rw [assoc_lie_mul']; exact S.add_mem (S.mul_mem h1 hy) (S.mul_mem hx h2)

/-- `heisLinearInXSubmodule hXK` is closed under the Lie bracket `⁅·, ·⁆`. -/
theorem heisLinearInXSubmodule_lie_mem (hXK : IsHeisenbergPair i0 X K) {u v : A}
    (hu : u ∈ heisLinearInXSubmodule hXK) (hv : v ∈ heisLinearInXSubmodule hXK) :
    ⁅u, v⁆ ∈ heisLinearInXSubmodule hXK := by
  let S := heisKSubalgebra hXK; let L := heisLinearInXSubmodule hXK
  have hgen : ∀ a ∈ L, ∀ y ∈ Set.range (fun p : Pair6 => X p.1.1 p.1.2),
      ∀ g ∈ S, ⁅a, y * g⁆ ∈ L := by
    intro a ha y hy g hg; induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, f, hf, rfl⟩ := h; obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
      have hfg : ⁅f, g⁆ = 0 := by rw [Ring.lie_def, (heisKSubalgebra_comm hXK hf hg).eq, sub_self]
      rw [show ⁅X p.1.1 p.1.2 * f, X q.1.1 q.1.2 * g⁆ = X p.1.1 p.1.2 * ((-⁅X q.1.1 q.1.2, f⁆) * g)
          + X q.1.1 q.1.2 * (⁅X p.1.1 p.1.2, g⁆ * f) by
        rw [assoc_mul_lie', assoc_lie_mul', hfg, mul_zero, add_zero, assoc_lie_mul', hXK.x_comm,
          zero_mul, zero_add, (lie_skew _ _).symm, mul_assoc]]
      exact L.add_mem (X_mul_mem_heisLinearInXSubmodule hXK p.1.1 p.1.2 (S.mul_mem (S.neg_mem
        (lie_X_mem_heisKSubalgebra hXK q hf)) hg)) (X_mul_mem_heisLinearInXSubmodule hXK q.1.1
        q.1.2 (S.mul_mem (lie_X_mem_heisKSubalgebra hXK p hg) hf))
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_lie]; exact L.add_mem h1 h2
    | smul r _ _ h1 => rw [smul_lie]; exact L.smul_mem r h1
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨y, hy, g, hg, rfl⟩ := h; exact hgen u hu y hy g hg
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [lie_add]; exact L.add_mem h1 h2
  | smul r _ _ h1 => rw [lie_smul]; exact L.smul_mem r h1

/-- Conjugation by $\exp(G)$ with nilpotent $G \in \mathrm{heisLinearInXSubmodule}$ preserves
linearity in $X$. -/
theorem heisLinearInXSubmodule_conj_exp_mem [Algebra ℚ R] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (hXK : IsHeisenbergPair i0 X K) {G M : A} (hGmem : G ∈ heisLinearInXSubmodule hXK)
    (hGnil : IsNilpotent G) (hM : M ∈ heisLinearInXSubmodule hXK) :
    IsNilpotent.exp G * M * IsNilpotent.exp (-G) ∈ heisLinearInXSubmodule hXK := by
  let Lset := heisLinearInXSubmodule hXK
  let L : Module.End ℚ A := LinearMap.mulLeft ℚ G
  let Rop : Module.End ℚ A := LinearMap.mulRight ℚ (-G)
  have hcomm : Commute L Rop := LinearMap.ext fun a => by simp [L, Rop, mul_assoc]
  have hLnil : IsNilpotent L :=
    let ⟨k, hk⟩ := hGnil; ⟨k, by ext a; simp [L, LinearMap.pow_mulLeft, hk]⟩
  have hRnil : IsNilpotent Rop :=
    let ⟨k, hk⟩ := hGnil.neg; ⟨k, by ext a; simp [Rop, LinearMap.pow_mulRight, hk]⟩
  have hpow (n : ℕ) : ((L + Rop) ^ n) M ∈ Lset := by
    induction n with
    | zero => simpa using hM
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.add_apply,
        show L (((L + Rop) ^ n) M) + Rop (((L + Rop) ^ n) M) = ⁅G, ((L + Rop) ^ n) M⁆ by
          simp [L, Rop, Ring.lie_def, sub_eq_add_neg]]
      exact heisLinearInXSubmodule_lie_mem hXK hGmem ih
  obtain ⟨k, hk⟩ := hcomm.isNilpotent_add hLnil hRnil
  rw [show IsNilpotent.exp G * M * IsNilpotent.exp (-G) = IsNilpotent.exp (L + Rop) M by
    rw [IsNilpotent.exp_add_of_commute hcomm hLnil hRnil, mul_apply_eq_comp,
      IsNilpotent.exp_mulRight_apply hGnil.neg, IsNilpotent.exp_mulLeft_apply hGnil, mul_assoc],
    IsNilpotent.exp_eq_sum hk, LinearMap.sum_apply]
  refine Lset.sum_mem fun n _ => ?_
  rw [LinearMap.smul_apply, ← IsScalarTower.algebraMap_smul R]; exact Lset.smul_mem _ (hpow n)

/-- Similarity transformation of `weylOrder1M` by $\exp(G)$ with nilpotent
$G \in \mathrm{heisLinearInXSubmodule}$ remains linear in $X$. -/
theorem weylOrder1M_conj_exp_mem_heisLinearInXSubmodule [Algebra ℚ R] [Invertible (2 : R)]
    [Algebra ℚ A] [IsScalarTower ℚ R A] (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) {G : A} (hGmem : G ∈ heisLinearInXSubmodule hXK)
    (hGnil : IsNilpotent G) (μ ν : Fin 6) :
    IsNilpotent.exp G * weylOrder1M g X K μ ν * IsNilpotent.exp (-G) ∈
      heisLinearInXSubmodule hXK :=
  heisLinearInXSubmodule_conj_exp_mem hXK hGmem hGnil
    (weylOrder1M_mem_heisLinearInXSubmodule hXK g μ ν)

end SimSubmodule
end Papers.arxiv_2404_01792
