module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Rodríguez-Aldavero, Paula
   García-Molina, Luca Tagliacozzo, Juan José García-Ripoll, "Approximation and composition of
   functions in quantized tensor trains via orthogonal polynomial expansions", arXiv:2407.09609
   (v3), https://arxiv.org/abs/2407.09609v3, DOI: https://doi.org/10.1016/j.laa.2026.08.022.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09609.QuanticsEncoding

/-!
# Finite-Precision MPS Non-Linear Algebra and Tensor Products

This module formalizes Section II.B of `arXiv:2407.09609v3`:

1. **Variational linear-combination objective**: squared $\ell^2$ objective `variationalSumErrorSq`
   over bond-dimension-bounded MPS `mpsMaxBondSet`.
2. **Element-wise Hadamard product and constant MPS**: `hadamardTT`, `constOneTT`, `constZeroTT`,
   and multiplicative bond-rank bounds.
3. **Serial and interleaved MPS tensor products**: `serialTensorProdTT` and
   `interleavedTensorProdTT` implementing $\mathbf{A} \otimes \mathbf{B}$ in both digit orders.

## Main declarations

* `Papers.arxiv_2407_09609.variationalSumErrorSq`, `Papers.arxiv_2407_09609.mpsMaxBondSet`,
  `Papers.arxiv_2407_09609.exists_mem_mpsMaxBondSet_variationalSumErrorSq_eq_zero`.
* `Papers.arxiv_2407_09609.hadamardRank`, `Papers.arxiv_2407_09609.hadamardTT`,
  `Papers.arxiv_2407_09609.eval_hadamardTT`, `Papers.arxiv_2407_09609.admitsTTWithRanks_mul`,
  `Papers.arxiv_2407_09609.constOneTT`, `Papers.arxiv_2407_09609.constZeroTT`.
* `Papers.arxiv_2407_09609.serialMode`, `Papers.arxiv_2407_09609.serialRank`,
  `Papers.arxiv_2407_09609.serialTensorProdTT`,
  `Papers.arxiv_2407_09609.eval_serialTensorProdTT`,
  `Papers.arxiv_2407_09609.interleavedMode`, `Papers.arxiv_2407_09609.interleavedRank`,
  `Papers.arxiv_2407_09609.interleavedTensorProdTT`,
  `Papers.arxiv_2407_09609.eval_interleavedTensorProdTT`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.09609v3`):
* Section `\label{sec:2_qtt_framework_algebra}`,
  lines 120--150: `variationalSumErrorSq`, `mpsMaxBondSet`, `hadamardTT`, `constOneTT`,
  `constZeroTT`, `serialTensorProdTT`, `interleavedTensorProdTT`.
-/

public section

namespace Papers.arxiv_2407_09609

open TensorTrain

/-! ### 1. Variational linear-combination objective and bounded-bond-rank MPS class -/

section VariationalSum

/-- Squared $\ell^2$ error objective $\left\|\ket{\phi} - \sum_j \alpha_j \ket{\psi_j}\right\|_2^2$
for variational MPS linear-combination approximation. -/
def variationalSumErrorSq {d : ℕ} {n : Fin d → ℕ} (φ : ((p : Fin d) → Fin (n p)) → ℝ) (L : ℕ)
    (α : Fin L → ℝ) (ψ : Fin L → ((p : Fin d) → Fin (n p)) → ℝ) : ℝ :=
  ∑ s : (p : Fin d) → Fin (n p), (φ s - ∑ j : Fin L, α j * ψ j s) ^ 2

/-- Definitional expansion of `variationalSumErrorSq`. -/
theorem variationalSumErrorSq_def {d : ℕ} {n : Fin d → ℕ} (φ : ((p : Fin d) → Fin (n p)) → ℝ)
    (L : ℕ) (α : Fin L → ℝ) (ψ : Fin L → ((p : Fin d) → Fin (n p)) → ℝ) :
    variationalSumErrorSq φ L α ψ =
      ∑ s : (p : Fin d) → Fin (n p), (φ s - ∑ j : Fin L, α j * ψ j s) ^ 2 := by rfl

/-- The variational linear-combination objective is non-negative. -/
theorem variationalSumErrorSq_nonneg {d : ℕ} {n : Fin d → ℕ} (φ : ((p : Fin d) → Fin (n p)) → ℝ)
    (L : ℕ) (α : Fin L → ℝ) (ψ : Fin L → ((p : Fin d) → Fin (n p)) → ℝ) :
    0 ≤ variationalSumErrorSq φ L α ψ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `variationalSumErrorSq` vanishes iff $\phi$ equals $\sum_j \alpha_j \psi_j$ pointwise. -/
theorem variationalSumErrorSq_eq_zero_iff {d : ℕ} {n : Fin d → ℕ}
    (φ : ((p : Fin d) → Fin (n p)) → ℝ) (L : ℕ) (α : Fin L → ℝ)
    (ψ : Fin L → ((p : Fin d) → Fin (n p)) → ℝ) :
    variationalSumErrorSq φ L α ψ = 0 ↔ ∀ s, φ s = ∑ j : Fin L, α j * ψ j s := by
  rw [variationalSumErrorSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Set of $d$-mode tensors representable as an MPS with maximal bond dimension at most $\chi$. -/
def mpsMaxBondSet (d : ℕ) (n : Fin d → ℕ) (χ : ℕ) : Set (((p : Fin d) → Fin (n p)) → ℝ) :=
  {φ | ∃ r : Fin (d + 1) → ℕ, mpsMaxBond r ≤ χ ∧ AdmitsTTWithRanks r φ}

@[simp, grind =] theorem mem_mpsMaxBondSet_iff {d : ℕ} {n : Fin d → ℕ} {χ : ℕ}
    {φ : ((p : Fin d) → Fin (n p)) → ℝ} :
    φ ∈ mpsMaxBondSet d n χ ↔
      ∃ r : Fin (d + 1) → ℕ, mpsMaxBond r ≤ χ ∧ AdmitsTTWithRanks r φ := by rfl

/-- Whenever $\sum_j \alpha_j \psi_j$ admits a TT decomposition of maximal bond dimension at most
$\chi$, the variational objective over `mpsMaxBondSet d n χ` attains its global minimum $0$. -/
theorem exists_mem_mpsMaxBondSet_variationalSumErrorSq_eq_zero {d : ℕ} {n : Fin d → ℕ} {χ L : ℕ}
    (α : Fin L → ℝ) (ψ : Fin L → ((p : Fin d) → Fin (n p)) → ℝ) {r : Fin (d + 1) → ℕ}
    (hr : mpsMaxBond r ≤ χ) (htarget : AdmitsTTWithRanks r (fun s ↦ ∑ j : Fin L, α j * ψ j s)) :
    ∃ φ ∈ mpsMaxBondSet d n χ, variationalSumErrorSq φ L α ψ = 0 :=
  ⟨fun s ↦ ∑ j : Fin L, α j * ψ j s, ⟨r, hr, htarget⟩,
    (variationalSumErrorSq_eq_zero_iff _ L α ψ).mpr fun _ ↦ rfl⟩

end VariationalSum

/-! ### 2. Element-wise (Hadamard) product and constant MPS primitives -/

section HadamardAndConstants

/-- Bond-rank profile $(r_1 \odot r_2)(k) = r_1(k) \cdot r_2(k)$ for the Hadamard MPS product. -/
def hadamardRank {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) : ℕ := r₁ k * r₂ k

theorem hadamardRank_def {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    hadamardRank r₁ r₂ k = r₁ k * r₂ k := by rfl

@[simp, grind =] theorem hadamardRank_apply {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    hadamardRank r₁ r₂ k = r₁ k * r₂ k := by rfl

theorem hadamardRank_zero_of_eq_one {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (hr₁ : r₁ 0 = 1) (hr₂ : r₂ 0 = 1) : hadamardRank r₁ r₂ 0 = 1 := by simp [hr₁, hr₂]

theorem hadamardRank_last_of_eq_one {d : ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    (hr₁ : r₁ (Fin.last d) = 1) (hr₂ : r₂ (Fin.last d) = 1) :
    hadamardRank r₁ r₂ (Fin.last d) = 1 := by simp [hr₁, hr₂]

/-- Maximal bond dimension of `hadamardRank r₁ r₂` is at most `mpsMaxBond r₁ * mpsMaxBond r₂`. -/
theorem mpsMaxBond_hadamardRank_le {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) :
    mpsMaxBond (hadamardRank r₁ r₂) ≤ mpsMaxBond r₁ * mpsMaxBond r₂ := by
  rw [mpsMaxBond_le_iff]; exact fun k ↦ Nat.mul_le_mul (le_mpsMaxBond r₁ k) (le_mpsMaxBond r₂ k)

instance instNeZeroHadamardRank {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1))
    [NeZero (r₁ k)] [NeZero (r₂ k)] : NeZero (hadamardRank r₁ r₂ k) :=
  ⟨Nat.mul_ne_zero (NeZero.ne (r₁ k)) (NeZero.ne (r₂ k))⟩

/-- Equivalence between virtual bond index pairs and `Fin (hadamardRank r₁ r₂ k)`. -/
def hadamardBondEquiv {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1)) :
    Fin (r₁ k) × Fin (r₂ k) ≃ Fin (hadamardRank r₁ r₂ k) := finProdFinEquiv

/-- Element-wise (Hadamard) product $\ket{u} \cdot \ket{v}$ of two MPS decompositions. -/
def hadamardTT {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    TTDecomposition d n (hadamardRank r₁ r₂) R where
  cores p α s β :=
    T₁.cores p ((hadamardBondEquiv r₁ r₂ p.castSucc).symm α).1 s
        ((hadamardBondEquiv r₁ r₂ p.succ).symm β).1 *
      T₂.cores p ((hadamardBondEquiv r₁ r₂ p.castSucc).symm α).2 s
        ((hadamardBondEquiv r₁ r₂ p.succ).symm β).2

/-- Definitional expansion of `hadamardTT`. -/
theorem hadamardTT_def {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*} [Mul R]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) :
    hadamardTT T₁ T₂ = ⟨fun p α s β ↦
      T₁.cores p ((hadamardBondEquiv r₁ r₂ p.castSucc).symm α).1 s
          ((hadamardBondEquiv r₁ r₂ p.succ).symm β).1 *
        T₂.cores p ((hadamardBondEquiv r₁ r₂ p.castSucc).symm α).2 s
          ((hadamardBondEquiv r₁ r₂ p.succ).symm β).2⟩ := by rfl

@[simp, grind =] theorem cores_hadamardTT {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    {R : Type*} [Mul R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) (p : Fin d)
    (α : Fin (hadamardRank r₁ r₂ p.castSucc)) (s : Fin (n p))
    (β : Fin (hadamardRank r₁ r₂ p.succ)) :
    (hadamardTT T₁ T₂).cores p α s β =
      T₁.cores p ((hadamardBondEquiv r₁ r₂ p.castSucc).symm α).1 s
          ((hadamardBondEquiv r₁ r₂ p.succ).symm β).1 *
        T₂.cores p ((hadamardBondEquiv r₁ r₂ p.castSucc).symm α).2 s
          ((hadamardBondEquiv r₁ r₂ p.succ).symm β).2 := by rfl

/-- Prefix-matrix factorization of `hadamardTT T₁ T₂` under `hadamardBondEquiv`. -/
theorem prefixMat_hadamardTT {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R) (k : ℕ)
    (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
    (α : Fin (hadamardRank r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩))
    (β : Fin (hadamardRank r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (hadamardTT T₁ T₂).prefixMat k hk i α β =
      T₁.prefixMat k hk i ((hadamardBondEquiv r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩).symm α).1
        ((hadamardBondEquiv r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩).symm β).1 *
      T₂.prefixMat k hk i ((hadamardBondEquiv r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩).symm α).2
        ((hadamardBondEquiv r₁ r₂ ⟨k, Nat.lt_succ_of_le hk⟩).symm β).2 := by
  revert β; induction k with
  | zero =>
    intro (β : Fin (hadamardRank r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩))
    rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero,
      TTDecomposition.prefixMat_zero, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    set e := hadamardBondEquiv r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩
    by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte, mul_one]
    · have hpair : e.symm α ≠ e.symm β := fun h ↦ hαβ (e.symm.injective h)
      by_cases h1 : (e.symm α).1 = (e.symm β).1
      · have h2 : (e.symm α).2 ≠ (e.symm β).2 := fun h ↦ hpair (Prod.ext h1 h)
        simp only [hαβ, ↓reduceIte, h1, h2, mul_zero]
      · simp only [hαβ, ↓reduceIte, h1, zero_mul]
  | succ k ih =>
    intro β
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
      ← (hadamardBondEquiv r₁ r₂ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).sum_comp,
      Fintype.sum_prod_type]
    simp only [TTDecomposition.slice_apply, cores_hadamardTT]
    rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk)
      (hadamardBondEquiv r₁ r₂ ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ (γ₁, γ₂))]
    simp only [Fin.castSucc_mk, Fin.succ_mk, Equiv.symm_apply_apply, TTDecomposition.slice_apply]
    ring

private lemma hadamardBondEquiv_symm_zero {d : ℕ} (r₁ r₂ : Fin (d + 1) → ℕ) (k : Fin (d + 1))
    (h0 : 0 < hadamardRank r₁ r₂ k) (h1 : 0 < r₁ k) (h2 : 0 < r₂ k) :
    (hadamardBondEquiv r₁ r₂ k).symm ⟨0, h0⟩ = (⟨0, h1⟩, ⟨0, h2⟩) := by
  apply (hadamardBondEquiv r₁ r₂ k).injective; rw [Equiv.apply_symm_apply]; ext; rfl

/-- Evaluating `hadamardTT T₁ T₂` yields the pointwise product `T₁.eval i * T₂.eval i`. -/
@[simp, grind =] theorem eval_hadamardTT {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ}
    {R : Type*} [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))] [NeZero (r₂ 0)]
    [NeZero (r₂ (Fin.last d))] (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (i : (p : Fin d) → Fin (n p)) : (hadamardTT T₁ T₂).eval i = T₁.eval i * T₂.eval i := by
  have : NeZero (r₁ ⟨0, Nat.zero_lt_succ d⟩) := ‹NeZero (r₁ 0)›
  have : NeZero (r₂ ⟨0, Nat.zero_lt_succ d⟩) := ‹NeZero (r₂ 0)›
  have : NeZero (r₁ ⟨d, Nat.lt_succ_self d⟩) := ‹NeZero (r₁ (Fin.last d))›
  have : NeZero (r₂ ⟨d, Nat.lt_succ_self d⟩) := ‹NeZero (r₂ (Fin.last d))›
  have h := prefixMat_hadamardTT T₁ T₂ d le_rfl i
    ⟨0, NeZero.pos (hadamardRank r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩)⟩
    ⟨0, NeZero.pos (hadamardRank r₁ r₂ ⟨d, Nat.lt_succ_self d⟩)⟩
  rw [hadamardBondEquiv_symm_zero r₁ r₂ ⟨0, Nat.zero_lt_succ d⟩ _
      (NeZero.pos (r₁ ⟨0, Nat.zero_lt_succ d⟩)) (NeZero.pos (r₂ ⟨0, Nat.zero_lt_succ d⟩)),
    hadamardBondEquiv_symm_zero r₁ r₂ ⟨d, Nat.lt_succ_self d⟩ _
      (NeZero.pos (r₁ ⟨d, Nat.lt_succ_self d⟩)) (NeZero.pos (r₂ ⟨d, Nat.lt_succ_self d⟩))] at h
  rw [TTDecomposition.eval_def, TTDecomposition.eval_def, TTDecomposition.eval_def]; exact h

/-- Pointwise multiplication of tensors with TT bond ranks `r₁` and `r₂` admits TT bond rank
`hadamardRank r₁ r₂`. -/
theorem admitsTTWithRanks_mul {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {R : Type*}
    [CommSemiring R] {X₁ X₂ : ((p : Fin d) → Fin (n p)) → R} (hX₁ : AdmitsTTWithRanks r₁ X₁)
    (hX₂ : AdmitsTTWithRanks r₂ X₂) : AdmitsTTWithRanks (hadamardRank r₁ r₂) (X₁ * X₂) := by
  rw [admitsTTWithRanks_def] at hX₁ hX₂ ⊢
  obtain ⟨hr10, hr1d, T₁, hT₁⟩ := hX₁; obtain ⟨hr20, hr2d, T₂, hT₂⟩ := hX₂
  have : NeZero (r₁ 0) := ⟨by omega⟩; have : NeZero (r₁ (Fin.last d)) := ⟨by omega⟩
  have : NeZero (r₂ 0) := ⟨by omega⟩; have : NeZero (r₂ (Fin.last d)) := ⟨by omega⟩
  refine ⟨hadamardRank_zero_of_eq_one hr10 hr20, hadamardRank_last_of_eq_one hr1d hr2d,
    hadamardTT T₁ T₂, fun i ↦ ?_⟩
  rw [← TTDecomposition.eval_def, eval_hadamardTT,
    TTDecomposition.eval_def, TTDecomposition.eval_def, hT₁ i, hT₂ i, Pi.mul_apply]

/-- The bond-rank-$1$ constant-$1$ MPS $\ket{\mathbf{I}}$. -/
def constOneTT (d : ℕ) (n : Fin d → ℕ) (R : Type*) [One R] : TTDecomposition d n (fun _ ↦ 1) R :=
  TTDecomposition.ofOuterProd fun _ _ ↦ 1

theorem constOneTT_def (d : ℕ) (n : Fin d → ℕ) (R : Type*) [One R] :
    constOneTT d n R = TTDecomposition.ofOuterProd (fun _ _ ↦ 1) := by rfl

@[simp, grind =] theorem eval_constOneTT {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (i : (p : Fin d) → Fin (n p)) : (constOneTT d n R).eval i = 1 := by
  rw [constOneTT_def,
    congr_fun (TTDecomposition.eval_ofOuterProd (fun (_ : Fin d) (_ : Fin (n _)) ↦ (1 : R))) i,
    Matrix.outerProd_apply]; simp

/-- The constant-$1$ tensor admits a bond-rank-$1$ TT decomposition. -/
theorem admitsTTWithRanks_constOne {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R] :
    AdmitsTTWithRanks (fun _ ↦ 1) (fun (_ : (p : Fin d) → Fin (n p)) ↦ (1 : R)) := by
  rw [admitsTTWithRanks_def]
  exact ⟨rfl, rfl, constOneTT d n R, fun i ↦ by rw [← TTDecomposition.eval_def, eval_constOneTT]⟩

/-- The bond-rank-$1$ zero MPS $\ket{0}$ with all core entries equal to $0$. -/
def constZeroTT (d : ℕ) (n : Fin d → ℕ) (R : Type*) [Zero R] : TTDecomposition d n (fun _ ↦ 1) R :=
  TTDecomposition.ofOuterProd fun _ _ ↦ 0

theorem constZeroTT_def (d : ℕ) (n : Fin d → ℕ) (R : Type*) [Zero R] :
    constZeroTT d n R = TTDecomposition.ofOuterProd (fun _ _ ↦ 0) := by rfl

/-- Evaluating `constZeroTT` at any multi-index yields $0$ when $d > 0$. -/
theorem eval_constZeroTT {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R] (hd : 0 < d)
    (i : (p : Fin d) → Fin (n p)) : (constZeroTT d n R).eval i = 0 := by
  rw [constZeroTT_def,
    congr_fun (TTDecomposition.eval_ofOuterProd (fun (_ : Fin d) (_ : Fin (n _)) ↦ (0 : R))) i,
    Matrix.outerProd_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) rfl

/-- The constant-$0$ tensor admits a bond-rank-$1$ TT decomposition when $d > 0$. -/
theorem admitsTTWithRanks_constZero {d : ℕ} {n : Fin d → ℕ} {R : Type*} [CommSemiring R]
    (hd : 0 < d) : AdmitsTTWithRanks (fun _ ↦ 1) (fun (_ : (p : Fin d) → Fin (n p)) ↦ (0 : R)) := by
  rw [admitsTTWithRanks_def]
  exact ⟨rfl, rfl, constZeroTT d n R,
    fun i ↦ by rw [← TTDecomposition.eval_def, eval_constZeroTT hd]⟩

end HadamardAndConstants

/-! ### 3. Serial and interleaved MPS tensor products (Equation 9, Figure 2) -/

section TensorProducts

private lemma cores_congr {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    (T : TTDecomposition d n r R) {q₁ q₂ : Fin d} (hq : q₁ = q₂)
    {a₁ : Fin (r q₁.castSucc)} {a₂ : Fin (r q₂.castSucc)} (ha : a₁.1 = a₂.1)
    {s₁ : Fin (n q₁)} {s₂ : Fin (n q₂)} (hs : s₁.1 = s₂.1)
    {b₁ : Fin (r q₁.succ)} {b₂ : Fin (r q₂.succ)} (hb : b₁.1 = b₂.1) :
    T.cores q₁ a₁ s₁ b₁ = T.cores q₂ a₂ s₂ b₂ := by
  subst hq; rw [Fin.ext ha, Fin.ext hs, Fin.ext hb]

/-- Concatenated mode profile for the serial tensor product of a $d_1$-mode and $d_2$-mode MPS. -/
def serialMode {d₁ d₂ : ℕ} (n₁ : Fin d₁ → ℕ) (n₂ : Fin d₂ → ℕ) (p : Fin (d₁ + d₂)) : ℕ :=
  if h : p.1 < d₁ then n₁ ⟨p.1, h⟩ else n₂ ⟨p.1 - d₁, by omega⟩

theorem serialMode_def {d₁ d₂ : ℕ} (n₁ : Fin d₁ → ℕ) (n₂ : Fin d₂ → ℕ) (p : Fin (d₁ + d₂)) :
    serialMode n₁ n₂ p = if h : p.1 < d₁ then n₁ ⟨p.1, h⟩ else n₂ ⟨p.1 - d₁, by omega⟩ := by rfl

/-- Concatenated bond-rank profile for the serial MPS tensor product. -/
def serialRank {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    (k : Fin (d₁ + d₂ + 1)) : ℕ :=
  if h : k.1 ≤ d₁ then r₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else r₂ ⟨k.1 - d₁, by omega⟩

theorem serialRank_def {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    (k : Fin (d₁ + d₂ + 1)) : serialRank r₁ r₂ k =
      if h : k.1 ≤ d₁ then r₁ ⟨k.1, Nat.lt_succ_of_le h⟩ else r₂ ⟨k.1 - d₁, by omega⟩ := by rfl

@[simp, grind =] theorem serialRank_zero {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ)
    (r₂ : Fin (d₂ + 1) → ℕ) : serialRank r₁ r₂ 0 = r₁ 0 := by simp [serialRank]

theorem serialRank_of_le {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    {k : Fin (d₁ + d₂ + 1)} (hk : k.1 ≤ d₁) :
    serialRank r₁ r₂ k = r₁ ⟨k.1, Nat.lt_succ_of_le hk⟩ := by simp [serialRank, hk]

theorem serialRank_of_ge {d₁ d₂ : ℕ} {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ}
    (hr₁ : r₁ (Fin.last d₁) = 1) (hr₂ : r₂ 0 = 1) {k : Fin (d₁ + d₂ + 1)} (hk : d₁ ≤ k.1) :
    serialRank r₁ r₂ k = r₂ ⟨k.1 - d₁, by omega⟩ := by
  by_cases hle : k.1 ≤ d₁
  · have hkeq : k.1 = d₁ := Nat.le_antisymm hle hk
    rw [serialRank_of_le r₁ r₂ hle]
    have h1 : (⟨k.1, Nat.lt_succ_of_le hle⟩ : Fin (d₁ + 1)) = Fin.last d₁ := Fin.ext hkeq
    have h2 : (⟨k.1 - d₁, by omega⟩ : Fin (d₂ + 1)) = 0 := Fin.ext (by simp [hkeq])
    rw [h1, h2, hr₁, hr₂]
  · simp [serialRank, hle]

theorem serialRank_last {d₁ d₂ : ℕ} {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ}
    (hr₁ : r₁ (Fin.last d₁) = 1) (hr₂ : r₂ 0 = 1) :
    serialRank r₁ r₂ (Fin.last (d₁ + d₂)) = r₂ (Fin.last d₂) := by
  rw [serialRank_of_ge hr₁ hr₂ (Nat.le_add_right d₁ d₂)]
  congr 1; ext; simp

/-- Maximal bond dimension of `serialRank r₁ r₂` is bounded by
`max (mpsMaxBond r₁) (mpsMaxBond r₂)`. -/
theorem mpsMaxBond_serialRank_le {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ) :
    mpsMaxBond (serialRank r₁ r₂) ≤ max (mpsMaxBond r₁) (mpsMaxBond r₂) := by
  rw [mpsMaxBond_le_iff]; intro k; dsimp only [serialRank]; split_ifs with h
  · exact (le_mpsMaxBond r₁ _).trans (le_max_left _ _)
  · exact (le_mpsMaxBond r₂ _).trans (le_max_right _ _)

instance instNeZeroSerialRankZero {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    [NeZero (r₁ 0)] : NeZero (serialRank r₁ r₂ 0) :=
  ⟨by rw [serialRank_zero]; exact NeZero.ne (r₁ 0)⟩

instance instNeZeroSerialRankLast {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ) (r₂ : Fin (d₂ + 1) → ℕ)
    [NeZero (r₁ (Fin.last d₁))] [NeZero (r₂ (Fin.last d₂))] :
    NeZero (serialRank r₁ r₂ (Fin.last (d₁ + d₂))) :=
  ⟨by
    dsimp [serialRank]; split_ifs with h
    · have hd2 : d₂ = 0 := by omega
      subst hd2; simpa [Fin.last] using NeZero.ne (r₁ (Fin.last d₁))
    · have hidx : (⟨d₁ + d₂ - d₁, by omega⟩ : Fin (d₂ + 1)) = Fin.last d₂ := by
        ext; simp
      rw [hidx]; exact NeZero.ne (r₂ (Fin.last d₂))⟩

/-- Left restriction of a serial multi-index to the first `d₁` modes. -/
def serialIndexLeft {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (i : (p : Fin (d₁ + d₂)) → Fin (serialMode n₁ n₂ p)) (p : Fin d₁) : Fin (n₁ p) :=
  Fin.cast (by simp [serialMode, p.2]) (i ⟨p.1, by omega⟩)

@[simp, grind =] theorem val_serialIndexLeft {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (i : (p : Fin (d₁ + d₂)) → Fin (serialMode n₁ n₂ p)) (p : Fin d₁) :
    (serialIndexLeft i p).1 = (i ⟨p.1, by omega⟩).1 := by rfl

/-- Right restriction of a serial multi-index to the last `d₂` modes. -/
def serialIndexRight {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (i : (p : Fin (d₁ + d₂)) → Fin (serialMode n₁ n₂ p)) (q : Fin d₂) : Fin (n₂ q) :=
  Fin.cast (by
    have hnot : ¬ (d₁ + q.1 < d₁) := by omega
    dsimp [serialMode]; simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (Nat.add_sub_cancel_left d₁ q.1))
    (i ⟨d₁ + q.1, by omega⟩)

@[simp, grind =] theorem val_serialIndexRight {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    (i : (p : Fin (d₁ + d₂)) → Fin (serialMode n₁ n₂ p)) (q : Fin d₂) :
    (serialIndexRight i q).1 = (i ⟨d₁ + q.1, by omega⟩).1 := by rfl

private lemma serialRank_castSucc_of_lt {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ)
    (r₂ : Fin (d₂ + 1) → ℕ) {p : Fin (d₁ + d₂)} (hp : p.1 < d₁) :
    serialRank r₁ r₂ p.castSucc = r₁ (⟨p.1, hp⟩ : Fin d₁).castSucc :=
  serialRank_of_le r₁ r₂ (by simp [Nat.le_of_lt hp])

private lemma serialRank_succ_of_lt {d₁ d₂ : ℕ} (r₁ : Fin (d₁ + 1) → ℕ)
    (r₂ : Fin (d₂ + 1) → ℕ) {p : Fin (d₁ + d₂)} (hp : p.1 < d₁) :
    serialRank r₁ r₂ p.succ = r₁ (⟨p.1, hp⟩ : Fin d₁).succ :=
  serialRank_of_le r₁ r₂ (by simp [hp])

private lemma serialRank_castSucc_of_ge {d₁ d₂ : ℕ} {r₁ : Fin (d₁ + 1) → ℕ}
    {r₂ : Fin (d₂ + 1) → ℕ} (hr₁ : r₁ (Fin.last d₁) = 1) (hr₂ : r₂ 0 = 1)
    {p : Fin (d₁ + d₂)} (hp : ¬ p.1 < d₁) :
    serialRank r₁ r₂ p.castSucc = r₂ (⟨p.1 - d₁, by omega⟩ : Fin d₂).castSucc := by
  rw [serialRank_of_ge hr₁ hr₂ (by simp; omega)]; rfl

private lemma serialRank_succ_of_ge {d₁ d₂ : ℕ} {r₁ : Fin (d₁ + 1) → ℕ}
    {r₂ : Fin (d₂ + 1) → ℕ} (hr₁ : r₁ (Fin.last d₁) = 1) (hr₂ : r₂ 0 = 1)
    {p : Fin (d₁ + d₂)} (hp : ¬ p.1 < d₁) :
    serialRank r₁ r₂ p.succ = r₂ (⟨p.1 - d₁, by omega⟩ : Fin d₂).succ := by
  rw [serialRank_of_ge hr₁ hr₂ (by simp; omega)]
  congr 1; ext; simp; omega

/-- Serial MPS tensor product $\ket{x} \otimes_{\mathrm{serial}} \ket{y}$ concatenating `T₁` and
`T₂` across a rank-$1$ boundary bond. -/
def serialTensorProdTT {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ} {R : Type*}
    (T₁ : TTDecomposition d₁ n₁ r₁ R) (T₂ : TTDecomposition d₂ n₂ r₂ R)
    (hr₁ : r₁ (Fin.last d₁) = 1) (hr₂ : r₂ 0 = 1) :
    TTDecomposition (d₁ + d₂) (serialMode n₁ n₂) (serialRank r₁ r₂) R where
  cores p α s β :=
    if h : p.1 < d₁ then
      T₁.cores ⟨p.1, h⟩ (Fin.cast (serialRank_castSucc_of_lt r₁ r₂ h) α)
        (Fin.cast (by simp [serialMode, h]) s) (Fin.cast (serialRank_succ_of_lt r₁ r₂ h) β)
    else
      T₂.cores ⟨p.1 - d₁, by omega⟩ (Fin.cast (serialRank_castSucc_of_ge hr₁ hr₂ h) α)
        (Fin.cast (by simp [serialMode, h]) s) (Fin.cast (serialRank_succ_of_ge hr₁ hr₂ h) β)

/-- Evaluating `serialTensorProdTT T₁ T₂ hr₁ hr₂` yields
`T₁.eval (serialIndexLeft i) * T₂.eval (serialIndexRight i)`. -/
theorem eval_serialTensorProdTT {d₁ d₂ : ℕ} {n₁ : Fin d₁ → ℕ} {n₂ : Fin d₂ → ℕ}
    {r₁ : Fin (d₁ + 1) → ℕ} {r₂ : Fin (d₂ + 1) → ℕ} {R : Type*} [Semiring R]
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d₁))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d₂))]
    (T₁ : TTDecomposition d₁ n₁ r₁ R) (T₂ : TTDecomposition d₂ n₂ r₂ R)
    (hr₁ : r₁ (Fin.last d₁) = 1) (hr₂ : r₂ 0 = 1)
    (i : (p : Fin (d₁ + d₂)) → Fin (serialMode n₁ n₂ p)) :
    (serialTensorProdTT T₁ T₂ hr₁ hr₂).eval i =
      T₁.eval (serialIndexLeft i) * T₂.eval (serialIndexRight i) := by
  let T := serialTensorProdTT T₁ T₂ hr₁ hr₂
  have hd1 : 0 < r₁ ⟨d₁, Nat.lt_succ_self d₁⟩ := NeZero.pos (r₁ (Fin.last d₁))
  have h02 : 0 < r₂ ⟨0, Nat.zero_lt_succ d₂⟩ := NeZero.pos (r₂ 0)
  have hr1' : r₁ ⟨d₁, Nat.lt_succ_self d₁⟩ = 1 := hr₁
  have hpref₁ : ∀ (k : ℕ) (hk : k ≤ d₁)
      (α : Fin (serialRank r₁ r₂ ⟨0, Nat.zero_lt_succ (d₁ + d₂)⟩))
      (β : Fin (serialRank r₁ r₂
        ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk (Nat.le_add_right d₁ d₂))⟩)),
      T.prefixMat k (Nat.le_trans hk (Nat.le_add_right d₁ d₂)) i α β =
        T₁.prefixMat k hk (serialIndexLeft i)
          (Fin.cast (serialRank_of_le r₁ r₂ (Nat.zero_le d₁)) α)
          (Fin.cast (serialRank_of_le r₁ r₂ hk) β) := by
    intro k hk; induction k with
    | zero =>
      intro α β; rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
      simp only [Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
    | succ k ih =>
      intro α β
      have hk_le : k ≤ d₁ := Nat.le_of_succ_le hk
      have hk_lt : k < d₁ := hk
      rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
        Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv (finCongr (serialRank_of_le r₁ r₂ hk_le)) _ _ fun γ ↦ ?_
      rw [ih hk_le α γ]; congr 1
      rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      dsimp only [T, serialTensorProdTT]; simp only [hk_lt, ↓reduceDIte]; rfl
  have hpref₂ : ∀ (m : ℕ) (hm : m ≤ d₂)
      (α : Fin (serialRank r₁ r₂ ⟨0, Nat.zero_lt_succ (d₁ + d₂)⟩))
      (β : Fin (serialRank r₁ r₂ ⟨d₁ + m, Nat.lt_succ_of_le (Nat.add_le_add_left hm d₁)⟩)),
      T.prefixMat (d₁ + m) (Nat.add_le_add_left hm d₁) i α β =
        T₁.prefixMat d₁ le_rfl (serialIndexLeft i)
          (Fin.cast (serialRank_of_le r₁ r₂ (Nat.zero_le d₁)) α) ⟨0, hd1⟩ *
        T₂.prefixMat m hm (serialIndexRight i) ⟨0, h02⟩
          (Fin.cast (by rw [serialRank_of_ge hr₁ hr₂ (Nat.le_add_right d₁ m)]; congr 1; ext; simp)
            β) := by
    intro m hm; induction m with
    | zero =>
      intro α β
      have hsr : serialRank r₁ r₂ ⟨d₁ + 0, Nat.lt_succ_of_le (Nat.add_le_add_left hm d₁)⟩ = 1 := by
        rw [serialRank_of_le r₁ r₂ (by simp)]; exact hr1'
      have hlt : β.1 < 1 := Nat.lt_of_lt_of_eq β.2 hsr
      have hβ1 : (Fin.cast (serialRank_of_le r₁ r₂ le_rfl) β :
          Fin (r₁ ⟨d₁, Nat.lt_succ_self d₁⟩)) = ⟨0, hd1⟩ := by ext; change β.1 = 0; omega
      have hβ2 : (Fin.cast
          (by rw [serialRank_of_ge hr₁ hr₂ (Nat.le_add_right d₁ 0)]; congr 1; ext; simp)
          β : Fin (r₂ ⟨0, Nat.zero_lt_succ d₂⟩)) = ⟨0, h02⟩ := by ext; change β.1 = 0; omega
      have h0 : T.prefixMat (d₁ + 0) (Nat.add_le_add_left hm d₁) i α β =
          T₁.prefixMat d₁ le_rfl (serialIndexLeft i)
            (Fin.cast (serialRank_of_le r₁ r₂ (Nat.zero_le d₁)) α)
            (Fin.cast (serialRank_of_le r₁ r₂ le_rfl) β) :=
        hpref₁ d₁ le_rfl α β
      rw [h0, hβ1, TTDecomposition.prefixMat_zero, hβ2, Matrix.one_apply]
      simp only [↓reduceIte, mul_one]
    | succ m ih =>
      intro α β
      have hm_le : m ≤ d₂ := Nat.le_of_succ_le hm
      have hcast : serialRank r₁ r₂ ⟨d₁ + m, Nat.lt_succ_of_le (Nat.add_le_add_left hm_le d₁)⟩ =
          r₂ ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
        rw [serialRank_of_ge hr₁ hr₂ (Nat.le_add_right d₁ m)]; congr 1; ext; simp
      have hnot : ¬ (d₁ + m < d₁) := by omega
      change T.prefixMat ((d₁ + m) + 1) (Nat.add_le_add_left hm d₁) i α β = _
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        TTDecomposition.prefixMat_succ, Matrix.mul_apply, Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr hcast) _ _ fun γ ↦ ?_
      rw [ih hm_le α γ, mul_assoc]; congr 2
      rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
      dsimp only [T, serialTensorProdTT]; simp only [hnot, ↓reduceDIte]
      exact cores_congr T₂ (q₁ := ⟨d₁ + m - d₁, by omega⟩) (q₂ := ⟨m, hm⟩)
        (Fin.ext (Nat.add_sub_cancel_left d₁ m)) rfl rfl rfl
  rw [TTDecomposition.eval_def,
    hpref₂ d₂ le_rfl ⟨0, NeZero.pos (serialRank r₁ r₂ 0)⟩
      ⟨0, NeZero.pos (serialRank r₁ r₂ (Fin.last (d₁ + d₂)))⟩,
    TTDecomposition.eval_def, TTDecomposition.eval_def]
  rfl

/-- Mode profile for the interleaved MPS tensor product of two $n$-site MPS. -/
def interleavedMode {n : ℕ} (m₁ m₂ : Fin n → ℕ) (p : Fin (2 * n)) : ℕ :=
  if p.1 % 2 = 0 then m₁ ⟨p.1 / 2, by omega⟩ else m₂ ⟨p.1 / 2, by omega⟩

theorem interleavedMode_def {n : ℕ} (m₁ m₂ : Fin n → ℕ) (p : Fin (2 * n)) :
    interleavedMode m₁ m₂ p =
      if p.1 % 2 = 0 then m₁ ⟨p.1 / 2, by omega⟩ else m₂ ⟨p.1 / 2, by omega⟩ := by rfl

/-- Bond-rank profile for the interleaved MPS tensor product of two $n$-site MPS:
$r_1(q) r_2(q)$ at even bonds $2q$, and $r_1(q+1) r_2(q)$ at odd bonds $2q + 1$. -/
def interleavedRank {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ) (k : Fin (2 * n + 1)) : ℕ :=
  if h : k.1 % 2 = 0 then r₁ ⟨k.1 / 2, by omega⟩ * r₂ ⟨k.1 / 2, by omega⟩
  else r₁ ⟨k.1 / 2 + 1, by omega⟩ * r₂ ⟨k.1 / 2, by omega⟩

theorem interleavedRank_def {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ) (k : Fin (2 * n + 1)) :
    interleavedRank r₁ r₂ k =
      if h : k.1 % 2 = 0 then r₁ ⟨k.1 / 2, by omega⟩ * r₂ ⟨k.1 / 2, by omega⟩
      else r₁ ⟨k.1 / 2 + 1, by omega⟩ * r₂ ⟨k.1 / 2, by omega⟩ := by rfl

@[simp, grind =]
theorem interleavedRank_zero {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ) :
    interleavedRank r₁ r₂ 0 = r₁ 0 * r₂ 0 := by simp [interleavedRank]

@[simp, grind =]
theorem interleavedRank_last {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ) :
    interleavedRank r₁ r₂ (Fin.last (2 * n)) = r₁ (Fin.last n) * r₂ (Fin.last n) := by
  dsimp [interleavedRank]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp only [hmod, ↓reduceDIte]
  congr 2 <;> exact Fin.ext hdiv

instance instNeZeroInterleavedRankZero {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ)
    [NeZero (r₁ 0)] [NeZero (r₂ 0)] : NeZero (interleavedRank r₁ r₂ 0) :=
  ⟨by rw [interleavedRank_zero]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

instance instNeZeroInterleavedRankLast {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ)
    [NeZero (r₁ (Fin.last n))] [NeZero (r₂ (Fin.last n))] :
    NeZero (interleavedRank r₁ r₂ (Fin.last (2 * n))) :=
  ⟨by rw [interleavedRank_last]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

/-- Even-site (left-factor) multi-index projection from a $2n$-mode interleaved multi-index. -/
def interleavedIndexLeft {n : ℕ} {m₁ m₂ : Fin n → ℕ}
    (i : (p : Fin (2 * n)) → Fin (interleavedMode m₁ m₂ p)) (q : Fin n) : Fin (m₁ q) :=
  Fin.cast (by
    dsimp [interleavedMode]
    have hm : (2 * q.1) % 2 = 0 := by omega
    have hd : (2 * q.1) / 2 = q.1 := by omega
    simp only [hm, ↓reduceIte]; congr 1; exact Fin.ext hd) (i ⟨2 * q.1, by omega⟩)

@[simp, grind =] theorem val_interleavedIndexLeft {n : ℕ} {m₁ m₂ : Fin n → ℕ}
    (i : (p : Fin (2 * n)) → Fin (interleavedMode m₁ m₂ p)) (q : Fin n) :
    (interleavedIndexLeft i q).1 = (i ⟨2 * q.1, by omega⟩).1 := by rfl

/-- Odd-site (right-factor) multi-index projection from a $2n$-mode interleaved multi-index. -/
def interleavedIndexRight {n : ℕ} {m₁ m₂ : Fin n → ℕ}
    (i : (p : Fin (2 * n)) → Fin (interleavedMode m₁ m₂ p)) (q : Fin n) : Fin (m₂ q) :=
  Fin.cast (by
    dsimp [interleavedMode]
    have hm : (2 * q.1 + 1) % 2 = 1 := by omega
    have hd : (2 * q.1 + 1) / 2 = q.1 := by omega
    simp only [hm, one_ne_zero, ↓reduceIte]; congr 1; exact Fin.ext hd)
    (i ⟨2 * q.1 + 1, by omega⟩)

@[simp, grind =] theorem val_interleavedIndexRight {n : ℕ} {m₁ m₂ : Fin n → ℕ}
    (i : (p : Fin (2 * n)) → Fin (interleavedMode m₁ m₂ p)) (q : Fin n) :
    (interleavedIndexRight i q).1 = (i ⟨2 * q.1 + 1, by omega⟩).1 := by rfl

private lemma interleavedRank_even {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ) {q : ℕ} (hq : q ≤ n) :
    interleavedRank r₁ r₂ ⟨2 * q, by omega⟩ =
      r₁ ⟨q, Nat.lt_succ_of_le hq⟩ * r₂ ⟨q, Nat.lt_succ_of_le hq⟩ := by
  dsimp [interleavedRank]
  have hm : (2 * q) % 2 = 0 := by omega
  have hd : (2 * q) / 2 = q := by omega
  simp only [hm, ↓reduceDIte]; congr 2 <;> exact Fin.ext hd

private lemma interleavedRank_odd {n : ℕ} (r₁ r₂ : Fin (n + 1) → ℕ) {q : ℕ} (hq : q < n) :
    interleavedRank r₁ r₂ ⟨2 * q + 1, by omega⟩ =
      r₁ ⟨q + 1, Nat.succ_lt_succ hq⟩ * r₂ ⟨q, Nat.lt_succ_of_le hq.le⟩ := by
  dsimp [interleavedRank]
  have hm : ¬ ((2 * q + 1) % 2 = 0) := by omega
  have hd : (2 * q + 1) / 2 = q := by omega
  simp only [hm, ↓reduceDIte]
  congr 2
  · exact Fin.ext (by simp [hd])
  · exact Fin.ext hd

/-- Interleaved MPS tensor product $\ket{x} \otimes_{\mathrm{intl}} \ket{y}$ alternating sites of
`T₁` (tensored with identity on `T₂`'s virtual bond) and `T₂` (tensored with identity on `T₁`'s
virtual bond). -/
def interleavedTensorProdTT {n : ℕ} {m₁ m₂ : Fin n → ℕ} {r₁ r₂ : Fin (n + 1) → ℕ}
    {R : Type*} [Zero R] (T₁ : TTDecomposition n m₁ r₁ R) (T₂ : TTDecomposition n m₂ r₂ R) :
    TTDecomposition (2 * n) (interleavedMode m₁ m₂) (interleavedRank r₁ r₂) R where
  cores p α s β :=
    if hp : p.1 % 2 = 0 then
      let q : Fin n := ⟨p.1 / 2, by omega⟩
      let hL : interleavedRank r₁ r₂ p.castSucc = r₁ q.castSucc * r₂ q.castSucc := by
        have hp2 : p.1 = 2 * (p.1 / 2) := by omega
        have hc : p.castSucc = ⟨2 * q.1, by omega⟩ := Fin.ext hp2
        rw [hc, interleavedRank_even r₁ r₂ q.2.le]; rfl
      let hR : interleavedRank r₁ r₂ p.succ = r₁ q.succ * r₂ q.castSucc := by
        have hp2 : p.1 + 1 = 2 * (p.1 / 2) + 1 := by omega
        have hs' : p.succ = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext hp2
        rw [hs', interleavedRank_odd r₁ r₂ q.2]; rfl
      let a := finProdFinEquiv.symm (Fin.cast hL α)
      let b := finProdFinEquiv.symm (Fin.cast hR β)
      if a.2 = b.2 then T₁.cores q a.1 (Fin.cast (by simp [interleavedMode, hp, q]) s) b.1 else 0
    else
      let q : Fin n := ⟨p.1 / 2, by omega⟩
      let hL : interleavedRank r₁ r₂ p.castSucc = r₁ q.succ * r₂ q.castSucc := by
        have hp2 : p.1 = 2 * (p.1 / 2) + 1 := by omega
        have hc : p.castSucc = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext hp2
        rw [hc, interleavedRank_odd r₁ r₂ q.2]; rfl
      let hR : interleavedRank r₁ r₂ p.succ = r₁ q.succ * r₂ q.succ := by
        have hp2 : p.1 + 1 = 2 * (p.1 / 2 + 1) := by omega
        have hs' : p.succ = ⟨2 * (q.1 + 1), by omega⟩ := Fin.ext hp2
        rw [hs', interleavedRank_even r₁ r₂ (Nat.succ_le_of_lt q.2)]; rfl
      let a := finProdFinEquiv.symm (Fin.cast hL α)
      let b := finProdFinEquiv.symm (Fin.cast hR β)
      if a.1 = b.1 then T₂.cores q a.2 (Fin.cast (by simp [interleavedMode, hp, q]) s) b.2 else 0

private lemma finProdFinEquiv_symm_cast_fst {a₁ b₁ a₂ b₂ m : ℕ}
    (h1 : a₁ * b₁ = m) (h2 : m = a₂ * b₂) (p : Fin a₁ × Fin b₁)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (finProdFinEquiv.symm (Fin.cast h2 (Fin.cast h1 (finProdFinEquiv p)))).1.1 = p.1.1 := by
  subst ha hb
  have hc : Fin.cast h2 (Fin.cast h1 (finProdFinEquiv p)) = finProdFinEquiv p := by ext; rfl
  rw [hc, Equiv.symm_apply_apply]

private lemma finProdFinEquiv_symm_cast_snd {a₁ b₁ a₂ b₂ m : ℕ}
    (h1 : a₁ * b₁ = m) (h2 : m = a₂ * b₂) (p : Fin a₁ × Fin b₁)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (finProdFinEquiv.symm (Fin.cast h2 (Fin.cast h1 (finProdFinEquiv p)))).2.1 = p.2.1 := by
  subst ha hb
  have hc : Fin.cast h2 (Fin.cast h1 (finProdFinEquiv p)) = finProdFinEquiv p := by ext; rfl
  rw [hc, Equiv.symm_apply_apply]

/-- Evaluating `interleavedTensorProdTT T₁ T₂` at a $2n$-mode interleaved multi-index `i` yields
`T₁.eval (interleavedIndexLeft i) * T₂.eval (interleavedIndexRight i)`. -/
theorem eval_interleavedTensorProdTT {n : ℕ} {m₁ m₂ : Fin n → ℕ} {r₁ r₂ : Fin (n + 1) → ℕ}
    {R : Type*} [CommSemiring R]
    [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last n))] [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last n))]
    (T₁ : TTDecomposition n m₁ r₁ R) (T₂ : TTDecomposition n m₂ r₂ R)
    (i : (p : Fin (2 * n)) → Fin (interleavedMode m₁ m₂ p)) :
    (interleavedTensorProdTT T₁ T₂).eval i =
      T₁.eval (interleavedIndexLeft i) * T₂.eval (interleavedIndexRight i) := by
  let T := interleavedTensorProdTT T₁ T₂
  let eEven (q : ℕ) (hq : q ≤ n) :
      Fin (r₁ ⟨q, Nat.lt_succ_of_le hq⟩) × Fin (r₂ ⟨q, Nat.lt_succ_of_le hq⟩) ≃
        Fin (interleavedRank r₁ r₂ ⟨2 * q, by omega⟩) :=
    finProdFinEquiv.trans (finCongr (interleavedRank_even r₁ r₂ hq).symm)
  let eOdd (q : ℕ) (hq : q < n) :
      Fin (r₁ ⟨q + 1, Nat.succ_lt_succ hq⟩) × Fin (r₂ ⟨q, Nat.lt_succ_of_le hq.le⟩) ≃
        Fin (interleavedRank r₁ r₂ ⟨2 * q + 1, by omega⟩) :=
    finProdFinEquiv.trans (finCongr (interleavedRank_odd r₁ r₂ hq).symm)
  have hpair : ∀ (q : ℕ) (hq : q ≤ n)
      (α₁ : Fin (r₁ ⟨0, Nat.zero_lt_succ n⟩)) (α₂ : Fin (r₂ ⟨0, Nat.zero_lt_succ n⟩))
      (β₁ : Fin (r₁ ⟨q, Nat.lt_succ_of_le hq⟩)) (β₂ : Fin (r₂ ⟨q, Nat.lt_succ_of_le hq⟩)),
      T.prefixMat (2 * q) (by omega) i (eEven 0 (Nat.zero_le n) (α₁, α₂)) (eEven q hq (β₁, β₂)) =
        T₁.prefixMat q hq (interleavedIndexLeft i) α₁ β₁ *
          T₂.prefixMat q hq (interleavedIndexRight i) α₂ β₂ := by
    intro q hq; induction q with
    | zero =>
      intro α₁ α₂ β₁ β₂
      rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero,
        TTDecomposition.prefixMat_zero, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
      by_cases h1 : α₁ = β₁ <;> by_cases h2 : α₂ = β₂
      · subst h1 h2; simp only [↓reduceIte, mul_one]
      · have hne : eEven 0 (Nat.zero_le n) (α₁, α₂) ≠ eEven 0 hq (β₁, β₂) :=
          fun h ↦ h2 (Prod.ext_iff.mp ((eEven 0 hq).injective h)).2
        simp only [hne, h2, ↓reduceIte, mul_zero]
      · have hne : eEven 0 (Nat.zero_le n) (α₁, α₂) ≠ eEven 0 hq (β₁, β₂) :=
          fun h ↦ h1 (Prod.ext_iff.mp ((eEven 0 hq).injective h)).1
        simp only [hne, h1, ↓reduceIte, zero_mul]
      · have hne : eEven 0 (Nat.zero_le n) (α₁, α₂) ≠ eEven 0 hq (β₁, β₂) :=
          fun h ↦ h1 (Prod.ext_iff.mp ((eEven 0 hq).injective h)).1
        simp only [hne, h1, ↓reduceIte, zero_mul]
    | succ q ih =>
      intro α₁ α₂ β₁ β₂
      have hq_lt : q < n := hq
      have hq_le : q ≤ n := hq_lt.le
      have hmid : ∀ (δ₁ : Fin (r₁ ⟨q + 1, Nat.succ_lt_succ hq_lt⟩))
          (δ₂ : Fin (r₂ ⟨q, Nat.lt_succ_of_le hq_le⟩)),
          T.prefixMat (2 * q + 1) (by omega) i
              (eEven 0 (Nat.zero_le n) (α₁, α₂)) (eOdd q hq_lt (δ₁, δ₂)) =
            T₁.prefixMat (q + 1) hq (interleavedIndexLeft i) α₁ δ₁ *
              T₂.prefixMat q hq_le (interleavedIndexRight i) α₂ δ₂ := by
        intro δ₁ δ₂
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← (eEven q hq_le).sum_comp,
          Fintype.sum_prod_type]
        have hslice_even : ∀ (γ₁ : Fin (r₁ ⟨q, Nat.lt_succ_of_le hq_le⟩))
            (γ₂ : Fin (r₂ ⟨q, Nat.lt_succ_of_le hq_le⟩)),
            T.slice ⟨2 * q, by omega⟩ (i ⟨2 * q, by omega⟩)
                (eEven q hq_le (γ₁, γ₂)) (eOdd q hq_lt (δ₁, δ₂)) =
              if γ₂ = δ₂ then
                T₁.slice ⟨q, hq_lt⟩ (interleavedIndexLeft i ⟨q, hq_lt⟩) γ₁ δ₁
              else 0 := by
          intro γ₁ γ₂
          rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
          dsimp only [T, interleavedTensorProdTT, eEven, eOdd]
          have hm : (2 * q) % 2 = 0 := by omega
          have hd : (2 * q) / 2 = q := by omega
          simp only [hm, ↓reduceDIte, Equiv.trans_apply, finCongr_apply]
          split_ifs with h1 h2 h3
          · refine cores_congr T₁ (q₁ := ⟨(2 * q) / 2, by omega⟩) (q₂ := ⟨q, hq_lt⟩)
              (Fin.ext hd) ?_ (by simp [interleavedIndexLeft]) ?_
            · exact finProdFinEquiv_symm_cast_fst _ _ _
                (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd])
            · exact finProdFinEquiv_symm_cast_fst _ _ _
                (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd])
          · exfalso; apply h2; apply Fin.ext
            have hv := congr_arg Fin.val h1
            rwa [finProdFinEquiv_symm_cast_snd _ _ _
                (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd]),
              finProdFinEquiv_symm_cast_snd _ _ _
                (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd])] at hv
          · exfalso; apply h1; apply Fin.ext
            rw [finProdFinEquiv_symm_cast_snd _ _ _
                (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd]),
              finProdFinEquiv_symm_cast_snd _ _ _
                (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd]), h3]
          · rfl
        simp_rw [hslice_even, ih hq_le α₁ α₂]
        rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
        rw [Finset.sum_eq_single δ₂ (fun γ₂ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ δ₂) h)]
        simp only [↓reduceIte]; ring
      change T.prefixMat ((2 * q + 1) + 1) (by omega) i
          (eEven 0 (Nat.zero_le n) (α₁, α₂)) (eEven (q + 1) hq (β₁, β₂)) = _
      rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← (eOdd q hq_lt).sum_comp,
        Fintype.sum_prod_type]
      have hslice_odd : ∀ (δ₁ : Fin (r₁ ⟨q + 1, Nat.succ_lt_succ hq_lt⟩))
          (δ₂ : Fin (r₂ ⟨q, Nat.lt_succ_of_le hq_le⟩)),
          T.slice ⟨2 * q + 1, by omega⟩ (i ⟨2 * q + 1, by omega⟩)
              (eOdd q hq_lt (δ₁, δ₂)) (eEven (q + 1) hq (β₁, β₂)) =
            if δ₁ = β₁ then
              T₂.slice ⟨q, hq_lt⟩ (interleavedIndexRight i ⟨q, hq_lt⟩) δ₂ β₂
            else 0 := by
        intro δ₁ δ₂
        rw [TTDecomposition.slice_apply, TTDecomposition.slice_apply]
        dsimp only [T, interleavedTensorProdTT, eEven, eOdd]
        have hm : ¬ ((2 * q + 1) % 2 = 0) := by omega
        have hd : (2 * q + 1) / 2 = q := by omega
        simp only [hm, ↓reduceDIte, Equiv.trans_apply, finCongr_apply]
        split_ifs with h1 h2 h3
        · refine cores_congr T₂ (q₁ := ⟨(2 * q + 1) / 2, by omega⟩) (q₂ := ⟨q, hq_lt⟩)
            (Fin.ext hd) ?_ (by simp [interleavedIndexRight]) ?_
          · exact finProdFinEquiv_symm_cast_snd _ _ _
              (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd])
          · exact finProdFinEquiv_symm_cast_snd _ _ _
              (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd])
        · exfalso; apply h2; apply Fin.ext
          have hv := congr_arg Fin.val h1
          rwa [finProdFinEquiv_symm_cast_fst _ _ _
              (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd]),
            finProdFinEquiv_symm_cast_fst _ _ _
              (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd])] at hv
        · exfalso; apply h1; apply Fin.ext
          rw [finProdFinEquiv_symm_cast_fst _ _ _
              (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd]),
            finProdFinEquiv_symm_cast_fst _ _ _
              (by congr 1; ext; simp [hd]) (by congr 1; ext; simp [hd]), h3]
        · rfl
      simp_rw [hslice_odd, hmid]
      rw [TTDecomposition.prefixMat_succ (T := T₂), Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_eq_single β₁ (fun δ₁ _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_univ β₁) h)]
      refine Finset.sum_congr rfl fun δ₂ _ ↦ ?_
      simp only [↓reduceIte]; ring
  have hzeroL : eEven 0 (Nat.zero_le n)
      (⟨0, NeZero.pos (r₁ 0)⟩, ⟨0, NeZero.pos (r₂ 0)⟩) =
      ⟨0, NeZero.pos (interleavedRank r₁ r₂ (0 : Fin (2 * n + 1)))⟩ := by
    apply Fin.ext
    change (finProdFinEquiv (⟨0, NeZero.pos (r₁ 0)⟩, ⟨0, NeZero.pos (r₂ 0)⟩)).1 = 0
    simp [finProdFinEquiv]
  have hzeroR : eEven n le_rfl
      (⟨0, NeZero.pos (r₁ (Fin.last n))⟩, ⟨0, NeZero.pos (r₂ (Fin.last n))⟩) =
      ⟨0, NeZero.pos (interleavedRank r₁ r₂ (Fin.last (2 * n)))⟩ := by
    apply Fin.ext
    change (finProdFinEquiv
      (⟨0, NeZero.pos (r₁ (Fin.last n))⟩, ⟨0, NeZero.pos (r₂ (Fin.last n))⟩)).1 = 0
    simp [finProdFinEquiv]
  have hev := hpair n le_rfl ⟨0, NeZero.pos (r₁ 0)⟩ ⟨0, NeZero.pos (r₂ 0)⟩
    ⟨0, NeZero.pos (r₁ (Fin.last n))⟩ ⟨0, NeZero.pos (r₂ (Fin.last n))⟩
  rw [hzeroL, hzeroR] at hev
  rw [TTDecomposition.eval_def, TTDecomposition.eval_def, TTDecomposition.eval_def]
  exact hev

end TensorProducts

end Papers.arxiv_2407_09609

end
