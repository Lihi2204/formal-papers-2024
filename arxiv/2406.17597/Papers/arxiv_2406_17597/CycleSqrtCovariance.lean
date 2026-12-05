module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Papers.arxiv_2406_17597.NullspacePrior
public import Papers.arxiv_2406_17597.SkewCovariance

/-!
# Sparse Cycle-Orthonormal Covariance Square-Root Construction (`arXiv:2406.17597v1`)

This module formalizes Section 5 (Theorem 5.1, the skew-invariant even-cycle remark, and Example
5.2) of Kim Batselier, *Constructing structured tensor priors for Bayesian inverse problems*,
`arXiv:2406.17597v1` (`ex_article.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_17597.PermCycleOrbit`, `Papers.arxiv_2406_17597.cycleOrbitFinset`,
  `Papers.arxiv_2406_17597.cycleSqrtMatrix`,
  `Papers.arxiv_2406_17597.isOrthonormalCols_cycleSqrtMatrix`,
  `Papers.arxiv_2406_17597.isCovSqrtFactor_cycleSqrtMatrix`,
  `Papers.arxiv_2406_17597.card_nonzero_cycleSqrtMatrix`:
  cycle-orbit quotient type, sparse $|\iota| \times R$ cycle-orthonormal covariance square-root
  matrix $\boldsymbol{V}$, exact eigenspace range, and $|\iota|$-entry sparsity.
* `Papers.arxiv_2406_17597.EvenPermCycleOrbit`,
  `Papers.arxiv_2406_17597.skewCycleSqrtMatrix`,
  `Papers.arxiv_2406_17597.range_skewCycleSqrtMatrix_eq_skewPermInvariant`,
  `Papers.arxiv_2406_17597.isOrthonormalCols_skewCycleSqrtMatrix`,
  `Papers.arxiv_2406_17597.isCovSqrtFactor_skewCycleSqrtMatrix`:
  even-cycle alternating-sign orthonormal basis spanning the skew-$\boldsymbol{P}$-invariant
  eigenspace and factoring `skewPermCovMatrix`.
* `Papers.arxiv_2406_17597.lcm_Icc_one_twenty`, `Papers.arxiv_2406_17597.hankelPerm`,
  `Papers.arxiv_2406_17597.card_permCycleOrbit_hankelPerm_twenty`,
  `Papers.arxiv_2406_17597.permOrder_hankelPerm_twenty`,
  `Papers.arxiv_2406_17597.card_nonzero_cycleSqrtMatrix_hankelPerm_twenty`:
  exact parameters ($400 \times 400$, $K = 232{,}792{,}560$, $400 \times 39$ sparse $\boldsymbol{V}$
  with $400$ nonzeros) for the $20 \times 20$ Hankel matrix example.

## Source correspondence

* Section 5, Theorem 5.1 & skew-cycle remark (`\label{theo:orthcovar}`, `ex_article.tex:684-703`):
  `PermCycleOrbit`, `cycleOrbitFinset`, `cycleSqrtMatrix`, `permMatrix_mul_cycleSqrtMatrix`,
  `range_cycleSqrtMatrix_eq_permInvariant`, `isOrthonormalCols_cycleSqrtMatrix`,
  `permCovMatrix_permMatrix_apply`, `isCovSqrtFactor_cycleSqrtMatrix`,
  `support_multivariateGaussian_cycleSqrtMatrix`, `card_nonzero_cycleSqrtMatrix`,
  `EvenPermCycleOrbit`, `skewCycleSqrtMatrix`, `permMatrix_mul_skewCycleSqrtMatrix`,
  `range_skewCycleSqrtMatrix_eq_skewPermInvariant`, `isOrthonormalCols_skewCycleSqrtMatrix`,
  `isCovSqrtFactor_skewCycleSqrtMatrix`.
* Example 5.2 (`ex_article.tex:682-683, 704-706`) & Example 7.4 (`ex_article.tex:887-900`):
  `lcm_Icc_one_twenty`, `hankelPerm`, `sameCycle_hankelPerm_iff`, `card_fin_twenty_prod`,
  `card_hankelAntiDiagSums_twenty`, `card_permCycleOrbit_hankelPerm_twenty`,
  `permOrder_hankelPerm_twenty`, `card_nonzero_cycleSqrtMatrix_hankelPerm_twenty`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators

private lemma permMatrix_apply_ite {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-! ### 1. Cycle-orbit quotient and sparse `P`-invariant square-root covariance matrix -/

/-- The quotient of index set `ι` by the cycle equivalence relation `Equiv.Perm.SameCycle σ`,
indexing the $R$ disjoint permutation cycles of `σ`. -/
@[expose]
def PermCycleOrbit {ι : Type*} (σ : Equiv.Perm ι) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- Canonical projection mapping an index `i : ι` to its `σ`-cycle orbit in `PermCycleOrbit σ`. -/
@[expose]
def PermCycleOrbit.mk {ι : Type*} (σ : Equiv.Perm ι) (i : ι) : PermCycleOrbit σ :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i

/-- Representative index selected from a `σ`-cycle orbit `c : PermCycleOrbit σ`. -/
noncomputable def PermCycleOrbit.out {ι : Type*} {σ : Equiv.Perm ι} (c : PermCycleOrbit σ) : ι :=
  Quotient.out (s := Equiv.Perm.SameCycle.setoid σ) c

@[simp, grind =]
theorem PermCycleOrbit.mk_eq_mk_iff {ι : Type*} {σ : Equiv.Perm ι} {i j : ι} :
    PermCycleOrbit.mk σ i = PermCycleOrbit.mk σ j ↔ σ.SameCycle i j :=
  Quotient.eq (r := Equiv.Perm.SameCycle.setoid σ)

@[simp, grind =]
theorem PermCycleOrbit.mk_out {ι : Type*} {σ : Equiv.Perm ι} (c : PermCycleOrbit σ) :
    PermCycleOrbit.mk σ c.out = c :=
  Quotient.out_eq (s := Equiv.Perm.SameCycle.setoid σ) c

/-- Finite-type instance on `PermCycleOrbit σ` induced by `Equiv.Perm.instDecidableRelSameCycle`. -/
instance instFintypePermCycleOrbit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : Fintype (PermCycleOrbit σ) :=
  @Quotient.fintype ι _ (Equiv.Perm.SameCycle.setoid σ)
    (Equiv.Perm.instDecidableRelSameCycle σ)

/-- Decidable-equality instance on `PermCycleOrbit σ`. -/
instance instDecidableEqPermCycleOrbit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) : DecidableEq (PermCycleOrbit σ) :=
  @Quotient.decidableEq ι (Equiv.Perm.SameCycle.setoid σ)
    (Equiv.Perm.instDecidableRelSameCycle σ)

section CycleSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set $C_c \subseteq \iota$ of indices belonging to a cycle orbit
`c : PermCycleOrbit σ`. -/
def cycleOrbitFinset (σ : Equiv.Perm ι) (c : PermCycleOrbit σ) : Finset ι :=
  Finset.univ.filter fun i ↦ PermCycleOrbit.mk σ i = c

theorem cycleOrbitFinset_def (σ : Equiv.Perm ι) (c : PermCycleOrbit σ) :
    cycleOrbitFinset σ c =
      Finset.univ.filter fun i ↦ PermCycleOrbit.mk σ i = c := by rfl

@[simp, grind =]
theorem mem_cycleOrbitFinset_iff {σ : Equiv.Perm ι} {c : PermCycleOrbit σ} {i : ι} :
    i ∈ cycleOrbitFinset σ c ↔ PermCycleOrbit.mk σ i = c := by
  rw [cycleOrbitFinset_def, Finset.mem_filter]; simp

/-- The cardinality of `cycleOrbitFinset σ (PermCycleOrbit.mk σ i)` equals `orbitLen σ i`. -/
theorem card_cycleOrbitFinset_mk (σ : Equiv.Perm ι) (i : ι) :
    (cycleOrbitFinset σ (PermCycleOrbit.mk σ i)).card = orbitLen σ i := by
  rw [cycleOrbitFinset_def, orbitLen_def]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PermCycleOrbit.mk_eq_mk_iff]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Every cycle orbit `c : PermCycleOrbit σ` contains at least one index (`1 ≤ |C_c|`). -/
theorem one_le_card_cycleOrbitFinset (σ : Equiv.Perm ι) (c : PermCycleOrbit σ) :
    1 ≤ (cycleOrbitFinset σ c).card := by
  refine Quotient.inductionOn c fun i ↦ ?_
  change 1 ≤ (cycleOrbitFinset σ (PermCycleOrbit.mk σ i)).card
  rw [card_cycleOrbitFinset_mk]; exact one_le_orbitLen σ i

/-- Distinct cycle orbits of `σ` have disjoint index sets. -/
theorem disjoint_cycleOrbitFinset {σ : Equiv.Perm ι} {c₁ c₂ : PermCycleOrbit σ} (h : c₁ ≠ c₂) :
    Disjoint (cycleOrbitFinset σ c₁) (cycleOrbitFinset σ c₂) := by
  rw [Finset.disjoint_left]
  exact fun _ hi₁ hi₂ ↦
    h ((mem_cycleOrbitFinset_iff.mp hi₁).symm.trans (mem_cycleOrbitFinset_iff.mp hi₂))

/-- The disjoint cycle orbits `cycleOrbitFinset σ c` partition `Finset.univ`. -/
theorem biUnion_cycleOrbitFinset (σ : Equiv.Perm ι) :
    Finset.univ.biUnion (cycleOrbitFinset σ) = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_cycleOrbitFinset_iff, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨PermCycleOrbit.mk σ i, rfl⟩⟩

/-- Sparse $|\iota| \times R$ cycle-indicator square-root covariance matrix `cycleSqrtMatrix σ`
with `(i, c)`-entry `(|C_c| : ℝ)⁻¹/²` when `i ∈ C_c` and `0` otherwise. -/
noncomputable def cycleSqrtMatrix (σ : Equiv.Perm ι) : Matrix ι (PermCycleOrbit σ) ℝ :=
  Matrix.of fun i c ↦
    if PermCycleOrbit.mk σ i = c then
      (Real.sqrt ((cycleOrbitFinset σ c).card : ℝ))⁻¹
    else 0

theorem cycleSqrtMatrix_def (σ : Equiv.Perm ι) :
    cycleSqrtMatrix σ =
      Matrix.of fun i c ↦
        if PermCycleOrbit.mk σ i = c then
          (Real.sqrt ((cycleOrbitFinset σ c).card : ℝ))⁻¹
        else 0 := by rfl

@[simp, grind =]
theorem cycleSqrtMatrix_apply (σ : Equiv.Perm ι) (i : ι) (c : PermCycleOrbit σ) :
    cycleSqrtMatrix σ i c =
      if PermCycleOrbit.mk σ i = c then
        (Real.sqrt ((cycleOrbitFinset σ c).card : ℝ))⁻¹
      else 0 := by rfl

/-- Each column of `cycleSqrtMatrix σ` is fixed by `σ.permMatrix ℝ`:
`σ.permMatrix ℝ * cycleSqrtMatrix σ = cycleSqrtMatrix σ`. -/
theorem permMatrix_mul_cycleSqrtMatrix (σ : Equiv.Perm ι) :
    σ.permMatrix ℝ * cycleSqrtMatrix σ = cycleSqrtMatrix σ := by
  ext i c; rw [Matrix.mul_apply]
  have hrow : ∑ j : ι, σ.permMatrix ℝ i j * cycleSqrtMatrix σ j c =
      cycleSqrtMatrix σ (σ i) c := by
    simp_rw [permMatrix_apply_ite]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hmk : PermCycleOrbit.mk σ (σ i) = PermCycleOrbit.mk σ i :=
    PermCycleOrbit.mk_eq_mk_iff.mpr ⟨-1, by simp⟩
  rw [hrow, cycleSqrtMatrix_apply, cycleSqrtMatrix_apply, hmk]

private lemma eq_of_isPermInvariant_of_sameCycle {σ : Equiv.Perm ι} {w : ι → ℝ}
    (hw : IsPermInvariant (σ.permMatrix ℝ) w) {i j : ι} (hij : σ.SameCycle i j) :
    w i = w j := by
  have hstep : ∀ x : ι, w (σ x) = w x := fun x ↦ by
    have hx := congr_fun (isPermInvariant_iff.mp hw) x
    rwa [Matrix.permMatrix_mulVec, Function.comp_apply] at hx
  have hpow : ∀ (n : ℕ) (x : ι), w ((σ ^ n) x) = w x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  obtain ⟨k, rfl⟩ := hij
  cases k with
  | ofNat n => exact (hpow n i).symm
  | negSucc n =>
    have hinv : (σ ^ (n + 1)) ((σ ^ Int.negSucc n) i) = i := by
      change ((σ ^ (n + 1)) * (σ ^ (n + 1))⁻¹) i = i; simp
    rw [← hpow (n + 1) ((σ ^ Int.negSucc n) i), hinv]

/-- The column space (range) of `cycleSqrtMatrix σ` equals the eigenspace
`{w | IsPermInvariant (σ.permMatrix ℝ) w}` corresponding to eigenvalue $\lambda = 1$. -/
theorem range_cycleSqrtMatrix_eq_permInvariant (σ : Equiv.Perm ι) :
    (LinearMap.range (cycleSqrtMatrix σ).mulVecLin : Set (ι → ℝ)) =
      {w | IsPermInvariant (σ.permMatrix ℝ) w} := by
  ext w; simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hw ↦ ⟨fun c ↦ Real.sqrt ((cycleOrbitFinset σ c).card : ℝ) * w c.out, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, isPermInvariant_iff, Matrix.mulVec_mulVec,
      permMatrix_mul_cycleSqrtMatrix]
  · ext i; rw [Matrix.mulVecLin_apply]
    change (∑ c : PermCycleOrbit σ, cycleSqrtMatrix σ i c *
      (Real.sqrt ((cycleOrbitFinset σ c).card : ℝ) * w c.out)) = w i
    simp_rw [cycleSqrtMatrix_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hpos : (0 : ℝ) < ((cycleOrbitFinset σ (PermCycleOrbit.mk σ i)).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_cycleOrbitFinset σ _))
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
    exact eq_of_isPermInvariant_of_sameCycle hw
      (PermCycleOrbit.mk_eq_mk_iff.mp (PermCycleOrbit.mk_out (PermCycleOrbit.mk σ i)))

/-- The columns of `cycleSqrtMatrix σ` are orthonormal:
`((cycleSqrtMatrix σ)ᵀ * cycleSqrtMatrix σ) = 1`. -/
theorem isOrthonormalCols_cycleSqrtMatrix (σ : Equiv.Perm ι) :
    (cycleSqrtMatrix σ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceIte]
    have hterms : ∀ i : ι, (cycleSqrtMatrix σ)ᵀ c₁ i * cycleSqrtMatrix σ i c₁ =
        if i ∈ cycleOrbitFinset σ c₁ then ((cycleOrbitFinset σ c₁).card : ℝ)⁻¹ else 0 :=
      fun i ↦ by
        rw [Matrix.transpose_apply, cycleSqrtMatrix_apply]; simp only [mem_cycleOrbitFinset_iff]
        split_ifs
        · rw [← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · ring
    simp_rw [hterms]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_card_cycleOrbitFinset σ c₁)))
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.transpose_apply, cycleSqrtMatrix_apply, cycleSqrtMatrix_apply]
    split_ifs with h1 h2
    · exact False.elim (hc (h1.symm.trans h2))
    · ring
    · ring
    · ring

/-- Closed-form entry formula for `permCovMatrix (σ.permMatrix ℝ)`: the `(i, j)`-entry equals
`(orbitLen σ i)⁻¹` if `i` and `j` lie in the same `σ`-cycle and `0` otherwise. -/
theorem permCovMatrix_permMatrix_apply (σ : Equiv.Perm ι) (i j : ι) :
    permCovMatrix (σ.permMatrix ℝ) i j =
      if σ.SameCycle i j then (orbitLen σ i : ℝ)⁻¹ else 0 := by
  have hP : (σ.permMatrix ℝ).IsPermutationMatrix :=
    (Matrix.isPermutationMatrix_def _).mpr ⟨σ, rfl⟩
  have hshift : ∀ r : ℕ, (σ.permMatrix ℝ) ^ r * permCovMatrix (σ.permMatrix ℝ) =
      permCovMatrix (σ.permMatrix ℝ) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Matrix.mul_assoc, ih, mul_permCovMatrix hP]
  have hdiag : ∀ x : ι, permCovMatrix (σ.permMatrix ℝ) x x = (orbitLen σ x : ℝ)⁻¹ := fun x ↦ by
    obtain ⟨q, hq1, hKq, hdiag_sum⟩ := sum_Icc_permOrder_pow_diag σ x (fun _ ↦ 1)
    simp only [one_mul] at hdiag_sum
    rw [permCovMatrix_apply, hdiag_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one, hKq, Nat.cast_mul]
    have hLne : (orbitLen σ x : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_orbitLen σ x))
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq1)
    field_simp [hLne, hqne]
  by_cases hij : σ.SameCycle i j
  · simp only [hij, ↓reduceIte]
    obtain ⟨r, -, -, hr⟩ := hij.symm.exists_pow_eq σ
    have hentry : ((σ.permMatrix ℝ) ^ r * permCovMatrix (σ.permMatrix ℝ)) j j =
        permCovMatrix (σ.permMatrix ℝ) ((σ ^ r) j) j := by
      rw [permMatrix_pow, Matrix.mul_apply]; simp_rw [permMatrix_apply_ite]; simp
    rw [hshift r, hr] at hentry
    rw [← hentry, hdiag j, orbitLen_eq_of_sameCycle hij]
  · simp only [hij, ↓reduceIte, permCovMatrix_apply]
    have hzero : ∑ k ∈ Finset.Icc 1 (permOrder (σ.permMatrix ℝ)),
        ((σ.permMatrix ℝ) ^ k) i j = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [permMatrix_pow, permMatrix_apply_ite]
      have hne : (σ ^ k) i ≠ j := fun hpow ↦ hij ⟨k, by simpa using hpow⟩
      simp [hne]
    rw [hzero, mul_zero]

/-- `cycleSqrtMatrix σ` is a rectangular covariance square-root factor of
`permCovMatrix (σ.permMatrix ℝ)`:
`cycleSqrtMatrix σ * (cycleSqrtMatrix σ)ᵀ = permCovMatrix (σ.permMatrix ℝ)`. -/
theorem isCovSqrtFactor_cycleSqrtMatrix (σ : Equiv.Perm ι) :
    IsCovSqrtFactor (permCovMatrix (σ.permMatrix ℝ)) (cycleSqrtMatrix σ) := by
  rw [isCovSqrtFactor_iff]; ext i j; rw [Matrix.mul_apply, permCovMatrix_permMatrix_apply]
  have hsum : ∑ c : PermCycleOrbit σ, cycleSqrtMatrix σ i c * (cycleSqrtMatrix σ)ᵀ c j =
      (Real.sqrt ((cycleOrbitFinset σ (PermCycleOrbit.mk σ i)).card : ℝ))⁻¹ *
        cycleSqrtMatrix σ j (PermCycleOrbit.mk σ i) := by
    simp_rw [Matrix.transpose_apply]
    conv_lhs => arg 2; ext c; rw [cycleSqrtMatrix_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum, cycleSqrtMatrix_apply]
  by_cases hij : σ.SameCycle i j
  · have hmk : PermCycleOrbit.mk σ j = PermCycleOrbit.mk σ i :=
      PermCycleOrbit.mk_eq_mk_iff.mpr hij.symm
    simp only [hij, hmk, ↓reduceIte]
    rw [card_cycleOrbitFinset_mk, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  · have hmk : PermCycleOrbit.mk σ j ≠ PermCycleOrbit.mk σ i :=
      fun heq ↦ hij (PermCycleOrbit.mk_eq_mk_iff.mp heq).symm
    simp [hij, hmk]

/-- Sparse Gaussian prior support characterization: using `cycleSqrtMatrix σ` as covariance
square-root factor yields exact Gaussian support `{w | IsPermInvariant (σ.permMatrix ℝ) w.ofLp}`
if and only if `w₀.ofLp` is `(σ.permMatrix ℝ)`-invariant. -/
theorem support_multivariateGaussian_cycleSqrtMatrix (σ : Equiv.Perm ι)
    (w₀ : EuclideanSpace ℝ ι) :
    (multivariateGaussian w₀ (cycleSqrtMatrix σ * (cycleSqrtMatrix σ)ᵀ)).support =
      {w | IsPermInvariant (σ.permMatrix ℝ) w.ofLp} ↔
      IsPermInvariant (σ.permMatrix ℝ) w₀.ofLp := by
  rw [isCovSqrtFactor_iff.mp (isCovSqrtFactor_cycleSqrtMatrix σ)]
  exact (permInvariant_gaussian_support_iff
    ((Matrix.isPermutationMatrix_def _).mpr ⟨σ, rfl⟩) w₀).1

/-- Exact sparsity of `cycleSqrtMatrix σ`: it has exactly `Fintype.card ι` nonzero entries
(one in each row). -/
theorem card_nonzero_cycleSqrtMatrix (σ : Equiv.Perm ι) :
    (Finset.univ.filter (fun p : ι × PermCycleOrbit σ ↦ cycleSqrtMatrix σ p.1 p.2 ≠ 0)).card =
      Fintype.card ι := by
  have hfilter : Finset.univ.filter
      (fun p : ι × PermCycleOrbit σ ↦ cycleSqrtMatrix σ p.1 p.2 ≠ 0) =
      Finset.univ.map
        ⟨fun i : ι ↦ (i, PermCycleOrbit.mk σ i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleSqrtMatrix_apply,
      Finset.mem_map]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · by_cases hic : PermCycleOrbit.mk σ i = c
      · exact ⟨i, Prod.ext rfl hic⟩
      · simp only [hic, ↓reduceIte] at hne; exact False.elim (hne rfl)
    · rintro ⟨i', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have hpos : (0 : ℝ) < ((cycleOrbitFinset σ (PermCycleOrbit.mk σ i')).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_cycleOrbitFinset σ _))
      exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  rw [hfilter, Finset.card_map, Finset.card_univ]

/-! ### 2. Sparse even-cycle alternating-sign basis for skew-`P`-invariant tensors -/

/-- Subtype of `PermCycleOrbit σ` retaining the permutation cycles of even cardinality. -/
abbrev EvenPermCycleOrbit (σ : Equiv.Perm ι) : Type _ :=
  {c : PermCycleOrbit σ // Even (cycleOrbitFinset σ c).card}

/-- Sparse alternating-sign cycle matrix `skewCycleSqrtMatrix σ` retaining the cycles of even
order and alternating the sign `(-1)^k / √|C_c|` along each even cycle. -/
noncomputable def skewCycleSqrtMatrix (σ : Equiv.Perm ι) : Matrix ι (EvenPermCycleOrbit σ) ℝ :=
  Matrix.of fun i c ↦
    if h : σ.SameCycle c.1.out i then
      (-1 : ℝ) ^ Classical.choose h * (Real.sqrt ((cycleOrbitFinset σ c.1).card : ℝ))⁻¹
    else 0

theorem skewCycleSqrtMatrix_def (σ : Equiv.Perm ι) :
    skewCycleSqrtMatrix σ =
      Matrix.of fun i c ↦
        if h : σ.SameCycle c.1.out i then
          (-1 : ℝ) ^ Classical.choose h * (Real.sqrt ((cycleOrbitFinset σ c.1).card : ℝ))⁻¹
        else 0 := by rfl

private lemma neg_one_zpow_eq_of_emod_two {a b : ℤ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · obtain ⟨qa, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    obtain ⟨qb, rfl⟩ := Int.dvd_of_emod_eq_zero (h.symm.trans h0)
    rw [_root_.zpow_mul, _root_.zpow_mul]; norm_num
  · have hb1 : b % 2 = 1 := h.symm.trans h1
    have ha' : a = 2 * (a / 2) + 1 := by omega
    have hb' : b = 2 * (b / 2) + 1 := by omega
    rw [ha', hb', zpow_add_one₀ (by norm_num), zpow_add_one₀ (by norm_num),
      _root_.zpow_mul, _root_.zpow_mul]; norm_num

private lemma skewCycleSqrtMatrix_zpow (σ : Equiv.Perm ι) (c : EvenPermCycleOrbit σ) (k : ℤ) :
    skewCycleSqrtMatrix σ ((σ ^ k) c.1.out) c =
      (-1 : ℝ) ^ k * (Real.sqrt ((cycleOrbitFinset σ c.1).card : ℝ))⁻¹ := by
  have hcard : (cycleOrbitFinset σ c.1).card = orbitLen σ c.1.out := by
    conv_lhs => rw [← PermCycleOrbit.mk_out c.1, card_cycleOrbitFinset_mk]
  have hσne : σ c.1.out ≠ c.1.out := by
    intro hfix
    have h1 : orbitLen σ c.1.out = 1 := by
      rw [orbitLen_eq_orderOf_cycleOf, (Equiv.Perm.cycleOf_eq_one_iff σ).mpr hfix, orderOf_one]
    have h2 : Even (cycleOrbitFinset σ c.1).card := c.2
    rw [hcard, h1] at h2
    exact absurd h2 (by decide)
  have hsupp_card : (σ.cycleOf c.1.out).support.card = (cycleOrbitFinset σ c.1).card := by
    rw [hcard, orbitLen_eq_orderOf_cycleOf, (Equiv.Perm.isCycle_cycleOf σ hσne).orderOf]
  have hL_even : (2 : ℤ) ∣ ((σ.cycleOf c.1.out).support.card : ℤ) :=
    Int.natCast_dvd_natCast.mpr (even_iff_two_dvd.mp (hsupp_card.symm ▸ c.2))
  have hk : σ.SameCycle c.1.out ((σ ^ k) c.1.out) := ⟨k, rfl⟩
  rw [skewCycleSqrtMatrix_def, Matrix.of_apply]
  simp only [hk, ↓reduceDIte]
  congr 1
  have hmod := (Equiv.Perm.zpow_eq_zpow_on_iff σ hσne).mp (Classical.choose_spec hk)
  refine neg_one_zpow_eq_of_emod_two ?_
  rw [← Int.emod_emod_of_dvd (Classical.choose hk) hL_even, hmod,
    Int.emod_emod_of_dvd k hL_even]

/-- Each column of `skewCycleSqrtMatrix σ` is negated by `σ.permMatrix ℝ`:
`σ.permMatrix ℝ * skewCycleSqrtMatrix σ = -skewCycleSqrtMatrix σ`. -/
theorem permMatrix_mul_skewCycleSqrtMatrix (σ : Equiv.Perm ι) :
    σ.permMatrix ℝ * skewCycleSqrtMatrix σ = -skewCycleSqrtMatrix σ := by
  ext i c; rw [Matrix.mul_apply, Matrix.neg_apply]
  have hrow : ∑ j : ι, σ.permMatrix ℝ i j * skewCycleSqrtMatrix σ j c =
      skewCycleSqrtMatrix σ (σ i) c := by
    simp_rw [permMatrix_apply_ite]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrow]
  by_cases h : σ.SameCycle c.1.out i
  · obtain ⟨k, rfl⟩ := h
    have hstep : σ ((σ ^ k) c.1.out) = (σ ^ (k + 1)) c.1.out := by
      rw [add_comm k 1, _root_.zpow_one_add, Equiv.Perm.mul_apply]
    rw [hstep, skewCycleSqrtMatrix_zpow, skewCycleSqrtMatrix_zpow,
      zpow_add_one₀ (by norm_num)]; ring
  · have h' : ¬ σ.SameCycle c.1.out (σ i) := fun hs ↦ h hs.of_apply_right
    simp [skewCycleSqrtMatrix_def, h, h']

/-- The columns of `skewCycleSqrtMatrix σ` are orthonormal:
`(skewCycleSqrtMatrix σ)ᵀ * skewCycleSqrtMatrix σ = 1`. -/
theorem isOrthonormalCols_skewCycleSqrtMatrix (σ : Equiv.Perm ι) :
    (skewCycleSqrtMatrix σ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceIte]
    have hterms : ∀ i : ι, (skewCycleSqrtMatrix σ)ᵀ c₁ i * skewCycleSqrtMatrix σ i c₁ =
        if i ∈ cycleOrbitFinset σ c₁.1 then ((cycleOrbitFinset σ c₁.1).card : ℝ)⁻¹ else 0 :=
      fun i ↦ by
        have hmem_iff : i ∈ cycleOrbitFinset σ c₁.1 ↔ σ.SameCycle c₁.1.out i := by
          rw [mem_cycleOrbitFinset_iff]
          exact ⟨fun hm ↦ (PermCycleOrbit.mk_eq_mk_iff.mp
              (hm.trans (PermCycleOrbit.mk_out c₁.1).symm)).symm,
            fun hs ↦ (PermCycleOrbit.mk_eq_mk_iff.mpr hs.symm).trans
              (PermCycleOrbit.mk_out c₁.1)⟩
        rw [Matrix.transpose_apply, skewCycleSqrtMatrix_def, Matrix.of_apply]
        by_cases h : σ.SameCycle c₁.1.out i
        · have hmem : i ∈ cycleOrbitFinset σ c₁.1 := hmem_iff.mpr h
          simp only [h, ↓reduceDIte, hmem, ↓reduceIte]
          have hsq1 : ((-1 : ℝ) ^ Classical.choose h) * ((-1 : ℝ) ^ Classical.choose h) = 1 := by
            rw [← _root_.zpow_add₀ (by norm_num), ← two_mul, _root_.zpow_mul]; norm_num
          calc
            ((-1 : ℝ) ^ Classical.choose h * (Real.sqrt ((cycleOrbitFinset σ c₁.1).card : ℝ))⁻¹) *
                ((-1 : ℝ) ^ Classical.choose h *
                  (Real.sqrt ((cycleOrbitFinset σ c₁.1).card : ℝ))⁻¹) =
                ((-1 : ℝ) ^ Classical.choose h * (-1 : ℝ) ^ Classical.choose h) *
                  ((Real.sqrt ((cycleOrbitFinset σ c₁.1).card : ℝ))⁻¹ ^ 2) := by ring
            _ = ((cycleOrbitFinset σ c₁.1).card : ℝ)⁻¹ := by
                rw [hsq1, one_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        · have hmem : i ∉ cycleOrbitFinset σ c₁.1 := fun hm ↦ h (hmem_iff.mp hm)
          simp [h, hmem]
    simp_rw [hterms]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_card_cycleOrbitFinset σ c₁.1)))
  · simp only [hc, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Matrix.transpose_apply, skewCycleSqrtMatrix_def, Matrix.of_apply, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso
      apply hc (Subtype.ext ?_)
      rw [← PermCycleOrbit.mk_out c₁.1, ← PermCycleOrbit.mk_out c₂.1, PermCycleOrbit.mk_eq_mk_iff]
      exact h1.trans h2.symm
    · ring
    · ring
    · ring

private lemma zpow_skewPermInvariant {σ : Equiv.Perm ι} {w : ι → ℝ}
    (hw : IsSkewPermInvariant (σ.permMatrix ℝ) w) (k : ℤ) (x : ι) :
    w ((σ ^ k) x) = (-1 : ℝ) ^ k * w x := by
  have hstep : ∀ y : ι, w (σ y) = -w y := fun y ↦ by
    have hy := congr_fun (isSkewPermInvariant_iff.mp hw) y
    rwa [Matrix.permMatrix_mulVec, Function.comp_apply, Pi.neg_apply] at hy
  have hnat : ∀ (n : ℕ) (y : ι), w ((σ ^ n) y) = (-1 : ℝ) ^ n * w y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => intro y; rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, pow_succ]; ring
  cases k with
  | ofNat n => simpa using hnat n x
  | negSucc n =>
    have hinv : (σ ^ (n + 1)) ((σ ^ Int.negSucc n) x) = x := by
      change ((σ ^ (n + 1)) * (σ ^ (n + 1))⁻¹) x = x; simp
    have h := hnat (n + 1) ((σ ^ Int.negSucc n) x)
    rw [hinv] at h
    have hsign : (-1 : ℝ) ^ Int.negSucc n = (-1 : ℝ) ^ (n + 1) := by
      change ((-1 : ℝ) ^ (n + 1))⁻¹ = (-1 : ℝ) ^ (n + 1)
      rcases Nat.even_or_odd (n + 1) with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]; norm_num
    rw [hsign, h, ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul (n + 1)).neg_one_pow, one_mul]

/-- The column space (range) of `skewCycleSqrtMatrix σ` equals the skew-$\boldsymbol{P}$-invariant
eigenspace `{w | IsSkewPermInvariant (σ.permMatrix ℝ) w}` corresponding to $\lambda = -1$. -/
theorem range_skewCycleSqrtMatrix_eq_skewPermInvariant (σ : Equiv.Perm ι) :
    (LinearMap.range (skewCycleSqrtMatrix σ).mulVecLin : Set (ι → ℝ)) =
      {w | IsSkewPermInvariant (σ.permMatrix ℝ) w} := by
  ext w; simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hw ↦
    ⟨fun c ↦ Real.sqrt ((cycleOrbitFinset σ c.1).card : ℝ) * w c.1.out, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVecLin_apply, isSkewPermInvariant_iff, Matrix.mulVec_mulVec,
      permMatrix_mul_skewCycleSqrtMatrix, Matrix.neg_mulVec]
  · ext i; rw [Matrix.mulVecLin_apply]
    change (∑ c : EvenPermCycleOrbit σ, skewCycleSqrtMatrix σ i c *
      (Real.sqrt ((cycleOrbitFinset σ c.1).card : ℝ) * w c.1.out)) = w i
    let ci := PermCycleOrbit.mk σ i
    have hcard_ci : (cycleOrbitFinset σ ci).card = orbitLen σ i := card_cycleOrbitFinset_mk σ i
    by_cases heven : Even (cycleOrbitFinset σ ci).card
    · let c₀ : EvenPermCycleOrbit σ := ⟨ci, heven⟩
      rw [Finset.sum_eq_single c₀]
      · have hsame : σ.SameCycle c₀.1.out i :=
          PermCycleOrbit.mk_eq_mk_iff.mp (PermCycleOrbit.mk_out ci)
        obtain ⟨k, hk⟩ := hsame
        rw [← hk, skewCycleSqrtMatrix_zpow, zpow_skewPermInvariant hw k c₀.1.out]
        have hpos : (0 : ℝ) < ((cycleOrbitFinset σ c₀.1).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_cycleOrbitFinset σ _))
        have hne : Real.sqrt ((cycleOrbitFinset σ c₀.1).card : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]
      · intro c _ hc
        have hnot : ¬ σ.SameCycle c.1.out i := fun hs ↦ hc <| Subtype.ext <| by
          rw [← PermCycleOrbit.mk_out c.1]
          exact PermCycleOrbit.mk_eq_mk_iff.mpr hs
        simp [skewCycleSqrtMatrix_def, hnot]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ c₀))
    · have hzero_sum : ∑ c : EvenPermCycleOrbit σ, skewCycleSqrtMatrix σ i c *
          (Real.sqrt ((cycleOrbitFinset σ c.1).card : ℝ) * w c.1.out) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hnot : ¬ σ.SameCycle c.1.out i := fun hs ↦ heven <| by
          have heq : c.1 = ci := by
            rw [← PermCycleOrbit.mk_out c.1]
            exact PermCycleOrbit.mk_eq_mk_iff.mpr hs
          exact heq ▸ c.2
        simp [skewCycleSqrtMatrix_def, hnot]
      rw [hzero_sum]
      have hodd : Odd (orbitLen σ i) := Nat.not_even_iff_odd.mp (hcard_ci ▸ heven)
      have hfix : (σ ^ orbitLen σ i) i = i := by
        rw [orbitLen_eq_orderOf_cycleOf, ← Equiv.Perm.cycleOf_pow_apply_self,
          pow_orderOf_eq_one, Equiv.Perm.one_apply]
      have hwi := zpow_skewPermInvariant hw (orbitLen σ i : ℤ) i
      rw [zpow_natCast, hfix, _root_.zpow_natCast, hodd.neg_one_pow] at hwi
      linarith

end CycleSqrt

private lemma eq_of_isSymm_of_idempotent_of_range_eq {ι : Type*} [Fintype ι]
    {M₁ M₂ : Matrix ι ι ℝ} (hs₁ : M₁.IsSymm) (hi₁ : M₁ * M₁ = M₁) (hs₂ : M₂.IsSymm)
    (hi₂ : M₂ * M₂ = M₂) (hr : LinearMap.range M₁.mulVecLin = LinearMap.range M₂.mulVecLin) :
    M₁ = M₂ := by
  classical
  have hmul : ∀ {A B : Matrix ι ι ℝ}, A * A = A →
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin → A * B = B := by
    intro A B hA hBA
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨u, hu⟩ := hBA ⟨Pi.single j 1, rfl⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply B, ← hu, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hA]
  have h12 : M₁ * M₂ = M₂ := hmul hi₁ hr.ge
  have h21 : M₂ * M₁ = M₁ := hmul hi₂ hr.le
  calc
    M₁ = M₂ * M₁ := h21.symm
    _ = M₂ᵀ * M₁ᵀ := by rw [hs₁.eq, hs₂.eq]
    _ = (M₁ * M₂)ᵀ := (Matrix.transpose_mul M₁ M₂).symm
    _ = M₂ := by rw [h12, hs₂.eq]

/-- When `σ` has even order, `skewCycleSqrtMatrix σ` is a rectangular covariance square-root
factor of `skewPermCovMatrix (σ.permMatrix ℝ)`:
`skewCycleSqrtMatrix σ * (skewCycleSqrtMatrix σ)ᵀ = skewPermCovMatrix (σ.permMatrix ℝ)`. -/
theorem isCovSqrtFactor_skewCycleSqrtMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (hEven : Even (permOrder (σ.permMatrix ℝ))) :
    IsCovSqrtFactor (skewPermCovMatrix (σ.permMatrix ℝ)) (skewCycleSqrtMatrix σ) := by
  rw [isCovSqrtFactor_iff]
  set V := skewCycleSqrtMatrix σ
  have hP : (σ.permMatrix ℝ).IsPermutationMatrix :=
    (Matrix.isPermutationMatrix_def _).mpr ⟨σ, rfl⟩
  have hVVT_symm : (V * Vᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hVVT_idem : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    calc
      (V * Vᵀ) * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by
        rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_skewCycleSqrtMatrix σ),
          Matrix.mul_one]
  have hrange : LinearMap.range (V * Vᵀ).mulVecLin =
      LinearMap.range (skewPermCovMatrix (σ.permMatrix ℝ)).mulVecLin := by
    rw [← range_mulVecLin_of_isCovSqrtFactor (isCovSqrtFactor_iff.mpr rfl : IsCovSqrtFactor _ V)]
    exact SetLike.ext' ((range_skewCycleSqrtMatrix_eq_skewPermInvariant σ).trans
      (range_skewPermCovMatrix_eq_skewPermInvariant hP hEven).symm)
  exact eq_of_isSymm_of_idempotent_of_range_eq hVVT_symm hVVT_idem
    (isSymm_skewPermCovMatrix hP hEven)
    (by rw [← sq]; exact skewPermCovMatrix_sq hP hEven) hrange

/-! ### 3. The `20 × 20` Hankel anti-diagonal permutation example -/

/-- The least common multiple of cycle lengths $1, 2, \dots, 20$ equals $232{,}792{,}560$. -/
theorem lcm_Icc_one_twenty : (Finset.Icc 1 20).lcm id = 232792560 := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun k hk ↦ ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    interval_cases k <;> norm_num
  · have hd (m : ℕ) (hm : m ∈ Finset.Icc 1 20) : m ∣ (Finset.Icc 1 20).lcm id :=
      Finset.dvd_lcm hm
    have p1 := (by norm_num : Nat.Coprime 16 9).mul_dvd_of_dvd_of_dvd (hd 16 (by simp))
      (hd 9 (by simp))
    have p2 := (by norm_num : Nat.Coprime 144 5).mul_dvd_of_dvd_of_dvd p1 (hd 5 (by simp))
    have p3 := (by norm_num : Nat.Coprime 720 7).mul_dvd_of_dvd_of_dvd p2 (hd 7 (by simp))
    have p4 := (by norm_num : Nat.Coprime 5040 11).mul_dvd_of_dvd_of_dvd p3 (hd 11 (by simp))
    have p5 := (by norm_num : Nat.Coprime 55440 13).mul_dvd_of_dvd_of_dvd p4 (hd 13 (by simp))
    have p6 := (by norm_num : Nat.Coprime 720720 17).mul_dvd_of_dvd_of_dvd p5 (hd 17 (by simp))
    exact (by norm_num : Nat.Coprime 12252240 19).mul_dvd_of_dvd_of_dvd p6 (hd 19 (by simp))

private def hankelStep (J : ℕ) (p : Fin J × Fin J) : Fin J × Fin J :=
  if h : p.1.1 + 1 < J ∧ 0 < p.2.1 then
    (⟨p.1.1 + 1, h.1⟩, ⟨p.2.1 - 1, by omega⟩)
  else (p.2, p.1)

private def hankelStepInv (J : ℕ) (p : Fin J × Fin J) : Fin J × Fin J :=
  if h : 0 < p.1.1 ∧ p.2.1 + 1 < J then
    (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 + 1, h.2⟩)
  else (p.2, p.1)

/-- Canonical Hankel permutation on `Fin J × Fin J` cyclically permuting each anti-diagonal of
constant coordinate sum `i + j`. -/
def hankelPerm (J : ℕ) : Equiv.Perm (Fin J × Fin J) where
  toFun := hankelStep J
  invFun := hankelStepInv J
  left_inv p := by
    rcases p with ⟨a, b⟩; unfold hankelStep hankelStepInv; dsimp only
    split_ifs with h1 h2 h3
    · exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
    · exfalso; dsimp at h2; omega
    · exfalso; dsimp at h3; omega
    · rfl
  right_inv p := by
    rcases p with ⟨a, b⟩; unfold hankelStepInv hankelStep; dsimp only
    split_ifs with h1 h2 h3
    · exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
    · exfalso; dsimp at h2; omega
    · exfalso; dsimp at h3; omega
    · rfl

private lemma perm_pow_sum_eq {J : ℕ} {τ : Equiv.Perm (Fin J × Fin J)}
    (hτ : ∀ p, (τ p).1.1 + (τ p).2.1 = p.1.1 + p.2.1) (n : ℕ) (p : Fin J × Fin J) :
    ((τ ^ n) p).1.1 + ((τ ^ n) p).2.1 = p.1.1 + p.2.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hτ, ih]

private lemma sameCycle_hankelPerm_of_le (J : ℕ) :
    ∀ (d : ℕ) {p q : Fin J × Fin J},
      p.1.1 + p.2.1 = q.1.1 + q.2.1 → p.1.1 + d = q.1.1 → (hankelPerm J).SameCycle p q := by
  intro d
  induction d with
  | zero =>
    intro p q hsum hd
    have hpq : p = q := by ext <;> omega
    exact hpq ▸ .rfl
  | succ d ih =>
    intro p q hsum hd
    have hcond : p.1.1 + 1 < J ∧ 0 < p.2.1 := ⟨by have := q.1.isLt; omega, by omega⟩
    have hp' : hankelPerm J p = (⟨p.1.1 + 1, hcond.1⟩, ⟨p.2.1 - 1, by omega⟩) := by
      change hankelStep J p = _; unfold hankelStep; split_ifs; rfl
    have hsame_step : (hankelPerm J).SameCycle p (hankelPerm J p) := ⟨1, by simp⟩
    refine hsame_step.trans (ih ?_ ?_) <;> (rw [hp']; dsimp; omega)

/-- Two matrix indices `p, q : Fin J × Fin J` lie in the same cycle of `hankelPerm J` if and
only if they lie on the same anti-diagonal `p.1.1 + p.2.1 = q.1.1 + q.2.1`. -/
theorem sameCycle_hankelPerm_iff (J : ℕ) (p q : Fin J × Fin J) :
    (hankelPerm J).SameCycle p q ↔ p.1.1 + p.2.1 = q.1.1 + q.2.1 := by
  have hstep : ∀ x : Fin J × Fin J,
      (hankelPerm J x).1.1 + (hankelPerm J x).2.1 = x.1.1 + x.2.1 := fun x ↦ by
    change (hankelStep J x).1.1 + (hankelStep J x).2.1 = x.1.1 + x.2.1
    unfold hankelStep; split_ifs <;> dsimp <;> omega
  have hinv : ∀ x : Fin J × Fin J,
      ((hankelPerm J)⁻¹ x).1.1 + ((hankelPerm J)⁻¹ x).2.1 = x.1.1 + x.2.1 := fun x ↦ by
    change (hankelStepInv J x).1.1 + (hankelStepInv J x).2.1 = x.1.1 + x.2.1
    unfold hankelStepInv; split_ifs <;> dsimp <;> omega
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n => exact (perm_pow_sum_eq hstep n p).symm
    | negSucc n =>
      change p.1.1 + p.2.1 = (((hankelPerm J ^ (n + 1))⁻¹) p).1.1 +
        (((hankelPerm J ^ (n + 1))⁻¹) p).2.1
      rw [← inv_pow]; exact (perm_pow_sum_eq hinv (n + 1) p).symm
  · intro hsum
    rcases le_total p.1.1 q.1.1 with hpq | hqp
    · exact sameCycle_hankelPerm_of_le J (q.1.1 - p.1.1) hsum (by omega)
    · exact (sameCycle_hankelPerm_of_le J (p.1.1 - q.1.1) hsum.symm (by omega)).symm

/-- Total entry count of a $20 \times 20$ matrix index grid `Fin 20 × Fin 20` equals $400$. -/
theorem card_fin_twenty_prod : Fintype.card (Fin 20 × Fin 20) = 400 := by simp

/-- The anti-diagonal index-sum partition `i.1.1 + i.2.1 = j.1.1 + j.2.1` on `Fin 20 × Fin 20`
has exactly $39$ anti-diagonal classes. -/
theorem card_hankelAntiDiagSums_twenty :
    (Finset.univ.image (fun i : Fin 20 × Fin 20 ↦ i.1.1 + i.2.1)).card = 39 := by
  have himg : Finset.univ.image (fun i : Fin 20 × Fin 20 ↦ i.1.1 + i.2.1) =
      Finset.range 39 := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨⟨a, b⟩, hs⟩ ↦ by have := a.isLt; have := b.isLt; omega, fun hs ↦ ?_⟩
    by_cases hs20 : s < 20
    · exact ⟨(⟨s, hs20⟩, ⟨0, by omega⟩), by simp⟩
    · exact ⟨(⟨19, by omega⟩, ⟨s - 19, by omega⟩), by dsimp; omega⟩
  rw [himg, Finset.card_range]

/-- `hankelPerm 20` decomposes `Fin 20 × Fin 20` into $R = 39$ disjoint permutation cycles. -/
theorem card_permCycleOrbit_hankelPerm_twenty :
    Fintype.card (PermCycleOrbit (hankelPerm 20)) = 39 := by
  rw [← card_hankelAntiDiagSums_twenty, ← Finset.card_univ]
  refine Finset.card_bij
    (fun c _ ↦ Quotient.liftOn c (fun p : Fin 20 × Fin 20 ↦ p.1.1 + p.2.1)
      (fun _ _ h ↦ (sameCycle_hankelPerm_iff 20 _ _).mp h)) ?_ ?_ ?_
  · exact fun c _ ↦
      Quotient.inductionOn c fun p ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)
  · exact fun c₁ _ c₂ _ ↦ Quotient.inductionOn₂ c₁ c₂ fun p q hpq ↦
      Quotient.sound ((sameCycle_hankelPerm_iff 20 p q).mpr hpq)
  · intro s hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨PermCycleOrbit.mk (hankelPerm 20) p, Finset.mem_univ _, rfl⟩

/-- The $20 \times 20$ Hankel permutation matrix `(hankelPerm 20).permMatrix ℝ` has
multiplicative order $K = 232{,}792{,}560$. -/
theorem permOrder_hankelPerm_twenty :
    permOrder ((hankelPerm 20).permMatrix ℝ) = 232792560 := by
  have hd (k : ℕ) (hk : k ∈ Finset.Icc 1 20) : k ∣ (Finset.Icc 1 20).lcm id := Finset.dvd_lcm hk
  rw [permOrder_permMatrix_eq_lcm_orbitLen, ← lcm_Icc_one_twenty]
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun p _ ↦ hd (orbitLen (hankelPerm 20) p) ?_
    rw [Finset.mem_Icc]
    refine ⟨one_le_orbitLen (hankelPerm 20) p, ?_⟩
    rw [orbitLen_def]
    calc
      (Finset.univ.filter ((hankelPerm 20).SameCycle p)).card =
          ((Finset.univ.filter ((hankelPerm 20).SameCycle p)).image Prod.fst).card := by
        symm; apply Finset.card_image_of_injOn
        intro q₁ hq₁ q₂ hq₂ hfst
        rw [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
        have hs₁ := (sameCycle_hankelPerm_iff 20 p q₁).mp hq₁.2
        have hs₂ := (sameCycle_hankelPerm_iff 20 p q₂).mp hq₂.2
        have hf : q₁.1.1 = q₂.1.1 := congr_arg Fin.val hfst
        ext <;> omega
      _ ≤ (Finset.univ : Finset (Fin 20)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 20 := by simp
  · refine Finset.lcm_dvd fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    let pm : Fin 20 × Fin 20 := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
    have horb : orbitLen (hankelPerm 20) pm = m := by
      rw [orbitLen_def, ← Finset.card_range m]
      refine Finset.card_bij (fun q _ ↦ q.1.1) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, sameCycle_hankelPerm_iff] at hq
        rw [Finset.mem_range]; dsimp [pm] at hq; omega
      · intro q₁ hq₁ q₂ hq₂ hfst
        rw [Finset.mem_filter, sameCycle_hankelPerm_iff] at hq₁ hq₂
        dsimp [pm] at hq₁ hq₂; ext <;> omega
      · intro a ha
        rw [Finset.mem_range] at ha
        refine ⟨(⟨a, by omega⟩, ⟨m - 1 - a, by omega⟩), ?_, rfl⟩
        rw [Finset.mem_filter, sameCycle_hankelPerm_iff]
        exact ⟨Finset.mem_univ _, by dsimp [pm]; omega⟩
    rw [id_eq, ← horb]
    exact Finset.dvd_lcm (Finset.mem_univ pm)

/-- The $400 \times 39$ sparse square-root covariance matrix `cycleSqrtMatrix (hankelPerm 20)`
has exactly $400$ nonzero entries. -/
theorem card_nonzero_cycleSqrtMatrix_hankelPerm_twenty :
    (Finset.univ.filter
      (fun p : (Fin 20 × Fin 20) × PermCycleOrbit (hankelPerm 20) ↦
        cycleSqrtMatrix (hankelPerm 20) p.1 p.2 ≠ 0)).card = 400 := by
  rw [card_nonzero_cycleSqrtMatrix, card_fin_twenty_prod]

end Papers.arxiv_2406_17597
