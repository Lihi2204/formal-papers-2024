module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Ken-ichi Fukui, "On
   uncertainty-penalized Bayesian information criterion", arXiv:2404.16881 (v1),
   https://arxiv.org/abs/2404.16881. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2404_16881.Criteria

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Equivalence of UBIC and Overparameterized BIC

Formalization of the main theorem of `arXiv:2404.16881v1`
(`main.tex`),
constructing the overparameterized regression design matrix $\tilde{\Phi} = (\Phi \mid \tilde{A})$
and coefficient vector $\hat{\xi} = (\xi, \tilde{\xi})$ matching the prediction, support count,
and likelihood of the intercept-augmented model $(\Phi', \xi')$, establishing
$\mathrm{UBIC}_{\Phi'}(\xi', u) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$, quantifying the
rounding error for real uncertainty $U \ge 1$, proving $N \to \infty$ asymptotic indifference, and
providing a concrete non-degenerate `Fin 4` × `Fin 2` witness.

## Main declarations

- `phiPrime`, `xiPrime`, `phiPrime_mulVec_xiPrime`, `supportSize_xiPrime`, `phiPrimeConst`,
  `xiPrimeConst`, `phiPrimeConst_mulVec_xiPrimeConst`, `supportSize_xiPrimeConst`: intercept
  absorption $\hat{u}_t = \Phi \xi + \epsilon = \Phi' \xi'$.
- `overparamBlock`, `overparamCoeff`, `phiTilde`, `xiHat`, `overparamBlock_mulVec`,
  `supportSize_overparamCoeff`, `overparamBlock_not_linearIndependent`, `phiTilde_mulVec_xiHat`,
  `supportSize_xiHat`: overparameterized column block $\tilde{A}$ and coefficients $\tilde{\xi}$
  with identical columns and equal prediction and augmented support size.
- `activePredSet`, `subspaceMinRSS`, `subspaceMinRSS_nonneg`, `subspaceProfileLogLik`,
  `activePredSet_phiTilde_eq_phiPrime`, `subspaceProfileLogLik_phiTilde_eq`: active-support
  prediction set equality and subspace-MLE invariance.
- `modelUbic_eq_modelBic_of_predictionLogLik`, `modelUbic_eq_modelBic_gaussianReg`,
  `modelUbic_eq_modelBic_profileGaussian`, `modelUbic_eq_modelBic_subspaceProfile`,
  `modelUbic_eq_modelBic_constIntercept`: exact
  $\mathrm{UBIC}_{\Phi'}(\xi', u) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$ identities.
- `roundedU`, `one_le_roundedU`, `abs_sub_roundedU_le_half`,
  `modelUbic_roundedU_eq_modelBic_profileGaussian`, `modelUbic_sub_modelBic_unrounded_eq`,
  `abs_modelUbic_sub_modelBic_unrounded_le`: nearest-integer rounding
  $U \leftarrow \lfloor U \rceil$ and exact discrepancy bound for unrounded real $U \ge 1$.
- `tendsto_ubic_sub_bic_div_atTop_unrounded`, `tendsto_ubic_sub_bic_div_atTop_bounded`,
  `tendsto_ubic_div_iff_bic_div_of_bounded`: $N \to \infty$ asymptotic indifference of UBIC and
  BIC.
- `overparam_fin_four_two_witness`: concrete non-degenerate regression witness satisfying all
  hypotheses simultaneously.

## Source correspondence

From `main.tex` (`arXiv:2404.16881v1`):
- Section 2: `phiPrime`, `xiPrime`, `phiPrimeConst`, `xiPrimeConst`.
- Section 2 (`\label{eq:new_estimation}`, overparameterized block equation and likelihood
  equality): `overparamBlock`, `overparamCoeff`, `phiTilde`, `xiHat`,
  `overparamBlock_not_linearIndependent`, `activePredSet_phiTilde_eq_phiPrime`,
  `modelUbic_eq_modelBic_of_predictionLogLik`, `modelUbic_eq_modelBic_gaussianReg`,
  `modelUbic_eq_modelBic_profileGaussian`, `modelUbic_eq_modelBic_subspaceProfile`,
  `roundedU`, `modelUbic_roundedU_eq_modelBic_profileGaussian`.
- Abstract & Section 2 (`N -> \infty` asymptotic indifference):
  `tendsto_ubic_sub_bic_div_atTop_unrounded`, `tendsto_ubic_sub_bic_div_atTop_bounded`.
-/

public section

open scoped Matrix NNReal

namespace Papers.arxiv_2404_16881

/-! ### Compact Intercept Representation -/

section InterceptForm

variable {ι κ : Type*}

/-- Intercept-augmented design matrix $\Phi' = (\Phi \mid \epsilon)$ absorbing an arbitrary
intercept/offset column $\epsilon : \iota \to \mathbb{R}$. -/
def phiPrime (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) : Matrix ι (κ ⊕ Unit) ℝ :=
  Matrix.fromCols Φ (Matrix.replicateCol Unit ε)

/-- Definitional equality for `phiPrime`. -/
lemma phiPrime_def (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) :
    phiPrime Φ ε = Matrix.fromCols Φ (Matrix.replicateCol Unit ε) := by
  rw [phiPrime]

/-- Augmented coefficient vector $\xi' = (\xi, 1)^{\mathsf{T}}$ paired with `phiPrime`. -/
def xiPrime (ξ : κ → ℝ) : κ ⊕ Unit → ℝ :=
  Sum.elim ξ (fun _ : Unit ↦ (1 : ℝ))

/-- Definitional equality for `xiPrime`. -/
lemma xiPrime_def (ξ : κ → ℝ) :
    xiPrime ξ = Sum.elim ξ (fun _ : Unit ↦ (1 : ℝ)) := by
  rw [xiPrime]

/-- The compact form `phiPrime Φ ε *ᵥ xiPrime ξ` equals `Φ *ᵥ ξ + ε`. -/
theorem phiPrime_mulVec_xiPrime [Fintype κ] (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) :
    phiPrime Φ ε *ᵥ xiPrime ξ = Φ *ᵥ ξ + ε := by
  rw [phiPrime_def, xiPrime_def, Matrix.fromCols_mulVec_sumElim]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply]

/-- The support size of `xiPrime ξ` equals `supportSize ξ + 1`. -/
theorem supportSize_xiPrime [Fintype κ] (ξ : κ → ℝ) :
    supportSize (xiPrime ξ) = supportSize ξ + 1 := by
  rw [xiPrime_def, supportSize_sumElim, supportSize_const_one, Fintype.card_unique]

/-- Standard all-ones intercept-augmented design matrix $\Phi' = (\Phi \mid \mathbf{1})$. -/
def phiPrimeConst (Φ : Matrix ι κ ℝ) : Matrix ι (κ ⊕ Unit) ℝ :=
  Matrix.fromCols Φ (Matrix.replicateCol Unit (fun _ : ι ↦ (1 : ℝ)))

/-- Definitional equality for `phiPrimeConst`. -/
lemma phiPrimeConst_def (Φ : Matrix ι κ ℝ) :
    phiPrimeConst Φ = Matrix.fromCols Φ (Matrix.replicateCol Unit (fun _ : ι ↦ (1 : ℝ))) := by
  rw [phiPrimeConst]

/-- Augmented coefficient vector $\xi' = (\xi, \varepsilon_0)^{\mathsf{T}}$ paired with
`phiPrimeConst`. -/
def xiPrimeConst (ξ : κ → ℝ) (ε₀ : ℝ) : κ ⊕ Unit → ℝ :=
  Sum.elim ξ (fun _ : Unit ↦ ε₀)

/-- Definitional equality for `xiPrimeConst`. -/
lemma xiPrimeConst_def (ξ : κ → ℝ) (ε₀ : ℝ) :
    xiPrimeConst ξ ε₀ = Sum.elim ξ (fun _ : Unit ↦ ε₀) := by
  rw [xiPrimeConst]

/-- `phiPrimeConst Φ *ᵥ xiPrimeConst ξ ε₀` equals `Φ *ᵥ ξ + fun _ ↦ ε₀`. -/
theorem phiPrimeConst_mulVec_xiPrimeConst [Fintype κ] (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ)
    (ε₀ : ℝ) :
    phiPrimeConst Φ *ᵥ xiPrimeConst ξ ε₀ = Φ *ᵥ ξ + fun _ : ι ↦ ε₀ := by
  rw [phiPrimeConst_def, xiPrimeConst_def, Matrix.fromCols_mulVec_sumElim]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply]

/-- For a nonzero scalar intercept `ε₀ ≠ 0`,
`supportSize (xiPrimeConst ξ ε₀) = supportSize ξ + 1`. -/
theorem supportSize_xiPrimeConst [Fintype κ] (ξ : κ → ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) :
    supportSize (xiPrimeConst ξ ε₀) = supportSize ξ + 1 := by
  rw [xiPrimeConst_def, supportSize_sumElim, supportSize_const_of_ne_zero hε₀,
    Fintype.card_unique]

end InterceptForm

/-! ### Overparameterized Block Construction -/

section OverparamConstruction

variable {ι κ : Type*}

/-- Overparameterized block $\tilde{A} \in \mathbb{R}^{\iota \times (u + 1)}$ with every column
equal to $\epsilon / (u + 1)$. -/
noncomputable def overparamBlock (ε : ι → ℝ) (u : ℕ) : Matrix ι (Fin (u + 1)) ℝ :=
  Matrix.replicateCol (Fin (u + 1)) (fun i ↦ ε i / ((u : ℝ) + 1))

/-- Definitional equality for `overparamBlock`. -/
lemma overparamBlock_def (ε : ι → ℝ) (u : ℕ) :
    overparamBlock ε u = Matrix.replicateCol (Fin (u + 1)) (fun i ↦ ε i / ((u : ℝ) + 1)) := by
  rw [overparamBlock]

/-- Overparameterized auxiliary coefficient vector $\tilde{\xi} = (1, \dots, 1)^{\mathsf{T}}$ of
length $u + 1$. -/
def overparamCoeff (u : ℕ) : Fin (u + 1) → ℝ :=
  fun _ ↦ 1

/-- Definitional equality for `overparamCoeff`. -/
lemma overparamCoeff_def (u : ℕ) :
    overparamCoeff u = fun _ : Fin (u + 1) ↦ (1 : ℝ) := by
  ext j
  simp [overparamCoeff]

/-- Overparameterized design matrix $\tilde{\Phi} = (\Phi \mid \tilde{A})$. -/
noncomputable def phiTilde (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (u : ℕ) :
    Matrix ι (κ ⊕ Fin (u + 1)) ℝ :=
  Matrix.fromCols Φ (overparamBlock ε u)

/-- Definitional equality for `phiTilde`. -/
lemma phiTilde_def (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (u : ℕ) :
    phiTilde Φ ε u = Matrix.fromCols Φ (overparamBlock ε u) := by
  rw [phiTilde]

/-- Overparameterized coefficient vector $\hat{\xi} = (\xi, \tilde{\xi})$. -/
def xiHat (ξ : κ → ℝ) (u : ℕ) : κ ⊕ Fin (u + 1) → ℝ :=
  Sum.elim ξ (overparamCoeff u)

/-- Definitional equality for `xiHat`. -/
lemma xiHat_def (ξ : κ → ℝ) (u : ℕ) :
    xiHat ξ u = Sum.elim ξ (overparamCoeff u) := by
  rw [xiHat]

/-- Multiplying the overparameterized block by `overparamCoeff u` recovers `ε`:
$\tilde{A}\tilde{\xi} = \epsilon$. -/
theorem overparamBlock_mulVec (ε : ι → ℝ) (u : ℕ) :
    overparamBlock ε u *ᵥ overparamCoeff u = ε := by
  ext i
  have hu : ((u : ℝ) + 1) ≠ 0 := by positivity
  simp only [Matrix.mulVec, dotProduct, overparamBlock_def, overparamCoeff_def,
    Matrix.replicateCol_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hu]

/-- Every entry of `overparamCoeff u` is nonzero, so its support size is `u + 1`. -/
theorem supportSize_overparamCoeff (u : ℕ) :
    supportSize (overparamCoeff u) = u + 1 := by
  rw [overparamCoeff_def, supportSize_const_one, Fintype.card_fin]

/-- For `1 ≤ u`, the auxiliary vector `overparamCoeff u` has support size at least `2`. -/
theorem two_le_supportSize_overparamCoeff {u : ℕ} (hu : 1 ≤ u) :
    2 ≤ supportSize (overparamCoeff u) := by
  rw [supportSize_overparamCoeff]
  omega

/-- For `1 ≤ u`, the columns of `overparamBlock ε u` are linearly dependent (they are all equal,
with at least two columns). -/
theorem overparamBlock_not_linearIndependent (ε : ι → ℝ) {u : ℕ} (hu : 1 ≤ u) :
    ¬ LinearIndependent ℝ (fun j : Fin (u + 1) ↦ fun i : ι ↦ overparamBlock ε u i j) := by
  rw [Fintype.not_linearIndependent_iff]
  let j₁ : Fin (u + 1) := ⟨1, by omega⟩
  let g : Fin (u + 1) → ℝ := fun j ↦ (if j = 0 then (1 : ℝ) else 0) - (if j = j₁ then 1 else 0)
  have h01 : (0 : Fin (u + 1)) ≠ j₁ := by simp [Fin.ext_iff, j₁]
  refine ⟨g, ?_, 0, by simp [g, h01]⟩
  ext i
  rw [Finset.sum_apply]
  have hterm : ∀ j : Fin (u + 1),
      (g j • fun i' : ι ↦ overparamBlock ε u i' j) i =
        ((if j = 0 then (1 : ℝ) else 0) - (if j = j₁ then 1 else 0)) *
          (ε i / ((u : ℝ) + 1)) := by
    intro j
    simp [g, overparamBlock_def, Matrix.replicateCol_apply]
  simp_rw [hterm, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  rfl

/-- The overparameterized model matches the intercept-augmented prediction:
$\tilde{\Phi}\hat{\xi} = \Phi \xi + \epsilon = \Phi'\xi'$. -/
theorem phiTilde_mulVec_xiHat [Fintype κ] (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    phiTilde Φ ε u *ᵥ xiHat ξ u = Φ *ᵥ ξ + ε := by
  rw [phiTilde_def, xiHat_def, Matrix.fromCols_mulVec_sumElim, overparamBlock_mulVec]

/-- Exact prediction equality $\tilde{\Phi}\hat{\xi} = \Phi'\xi'$. -/
theorem phiTilde_mulVec_xiHat_eq_phiPrime [Fintype κ] (Φ : Matrix ι κ ℝ) (ε : ι → ℝ)
    (ξ : κ → ℝ) (u : ℕ) :
    phiTilde Φ ε u *ᵥ xiHat ξ u = phiPrime Φ ε *ᵥ xiPrime ξ := by
  rw [phiTilde_mulVec_xiHat, phiPrime_mulVec_xiPrime]

/-- Support count of $\hat{\xi}$: $\|\hat{\xi}\|_0 = \|\xi'\|_0 + u = \|\xi\|_0 + 1 + u$. -/
theorem supportSize_xiHat [Fintype κ] (ξ : κ → ℝ) (u : ℕ) :
    supportSize (xiHat ξ u) = supportSize (xiPrime ξ) + u := by
  rw [xiHat_def, supportSize_sumElim, supportSize_overparamCoeff, supportSize_xiPrime]
  omega

/-- Expanded support count $\|\hat{\xi}\|_0 = \|\xi\|_0 + 1 + u$. -/
theorem supportSize_xiHat_eq_add [Fintype κ] (ξ : κ → ℝ) (u : ℕ) :
    supportSize (xiHat ξ u) = supportSize ξ + 1 + u := by
  rw [supportSize_xiHat, supportSize_xiPrime]

end OverparamConstruction

/-! ### Likelihood and Active-Subspace MLE Invariance -/

section ActiveSubspacePredSet

variable {ι κ : Type*} [Fintype κ]

/-- Set of linear predictions realizable by parameters supported within the support of `ξ`. -/
def activePredSet {κ' : Type*} [Fintype κ'] (Φ : Matrix ι κ' ℝ) (ξ : κ' → ℝ) : Set (ι → ℝ) :=
  {y : ι → ℝ | ∃ β : κ' → ℝ, (∀ j, ξ j = 0 → β j = 0) ∧ Φ *ᵥ β = y}

/-- Definitional membership characterization for `activePredSet`. -/
lemma mem_activePredSet_iff {κ' : Type*} [Fintype κ'] (Φ : Matrix ι κ' ℝ)
    (ξ : κ' → ℝ) (y : ι → ℝ) :
    y ∈ activePredSet Φ ξ ↔ ∃ β : κ' → ℝ, (∀ j, ξ j = 0 → β j = 0) ∧ Φ *ᵥ β = y := by
  rw [activePredSet]
  rfl

/-- The active-support prediction set of `(phiTilde Φ ε u, xiHat ξ u)` equals that of
`(phiPrime Φ ε, xiPrime ξ)`. -/
theorem activePredSet_phiTilde_eq_phiPrime (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    activePredSet (phiTilde Φ ε u) (xiHat ξ u) = activePredSet (phiPrime Φ ε) (xiPrime ξ) := by
  ext y
  constructor
  · rintro ⟨β, hsupp, rfl⟩
    let c : ℝ := (∑ j : Fin (u + 1), β (Sum.inr j)) / ((u : ℝ) + 1)
    refine ⟨Sum.elim (β ∘ Sum.inl) (fun _ ↦ c), ?_, ?_⟩
    · rintro (j | ⟨⟩) hj
      · exact hsupp (Sum.inl j) hj
      · simp [xiPrime_def] at hj
    · rw [phiPrime_def, phiTilde_def, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec]
      congr 1
      ext i
      simp only [Matrix.mulVec, dotProduct, overparamBlock_def, Matrix.replicateCol_apply,
        Function.comp_apply, Fintype.sum_unique, div_mul_eq_mul_div, ← Finset.sum_div,
        ← Finset.mul_sum, c]
      ring
  · rintro ⟨β, hsupp, rfl⟩
    let c : ℝ := β (Sum.inr ())
    refine ⟨Sum.elim (β ∘ Sum.inl) (fun _ : Fin (u + 1) ↦ c), ?_, ?_⟩
    · rintro (j | j) hj
      · exact hsupp (Sum.inl j) hj
      · simp [xiHat_def, overparamCoeff_def] at hj
    · rw [phiTilde_def, phiPrime_def, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec]
      congr 1
      ext i
      have hu : ((u : ℝ) + 1) ≠ 0 := by positivity
      simp only [Matrix.mulVec, dotProduct, overparamBlock_def, Matrix.replicateCol_apply,
        Function.comp_apply, Fintype.sum_unique, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, c]
      field_simp [hu]

/-- The active-support prediction set of `(phiTilde Φ (fun _ ↦ ε₀) u, xiHat ξ u)` also equals
that of `(phiPrimeConst Φ, xiPrimeConst ξ ε₀)` whenever `ε₀ ≠ 0`. -/
theorem activePredSet_phiTilde_eq_phiPrimeConst (Φ : Matrix ι κ ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0)
    (ξ : κ → ℝ) (u : ℕ) :
    activePredSet (phiTilde Φ (fun _ ↦ ε₀) u) (xiHat ξ u) =
      activePredSet (phiPrimeConst Φ) (xiPrimeConst ξ ε₀) := by
  ext y
  constructor
  · rintro ⟨β, hsupp, rfl⟩
    let c : ℝ := ε₀ * (∑ j : Fin (u + 1), β (Sum.inr j)) / ((u : ℝ) + 1)
    refine ⟨Sum.elim (β ∘ Sum.inl) (fun _ ↦ c), ?_, ?_⟩
    · rintro (j | ⟨⟩) hj
      · exact hsupp (Sum.inl j) hj
      · exact False.elim (hε₀ (by simpa [xiPrimeConst_def] using hj))
    · rw [phiPrimeConst_def, phiTilde_def, Matrix.fromCols_mulVec_sumElim,
        Matrix.fromCols_mulVec]
      congr 1
      ext i
      simp only [Matrix.mulVec, dotProduct, overparamBlock_def, Matrix.replicateCol_apply,
        Function.comp_apply, Fintype.sum_unique, ← Finset.mul_sum, c]
      ring
  · rintro ⟨β, hsupp, rfl⟩
    let c : ℝ := β (Sum.inr ()) / ε₀
    refine ⟨Sum.elim (β ∘ Sum.inl) (fun _ : Fin (u + 1) ↦ c), ?_, ?_⟩
    · rintro (j | j) hj
      · exact hsupp (Sum.inl j) hj
      · simp [xiHat_def, overparamCoeff_def] at hj
    · rw [phiTilde_def, phiPrimeConst_def, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec]
      congr 1
      ext i
      have hu : ((u : ℝ) + 1) ≠ 0 := by positivity
      simp only [Matrix.mulVec, dotProduct, overparamBlock_def, Matrix.replicateCol_apply,
        Function.comp_apply, Fintype.sum_unique, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, c]
      field_simp [hu, hε₀]

end ActiveSubspacePredSet

section LikelihoodInvariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Fixed-variance Gaussian log-likelihood is preserved by the overparameterization
`(phiTilde Φ ε u, xiHat ξ u)`. -/
theorem gaussianRegLogLik_phiTilde_xiHat (uₜ : ι → ℝ) (v : ℝ≥0) (Φ : Matrix ι κ ℝ)
    (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    gaussianRegLogLik uₜ v (phiTilde Φ ε u) (xiHat ξ u) =
      gaussianRegLogLik uₜ v (phiPrime Φ ε) (xiPrime ξ) :=
  gaussianRegLogLik_eq_of_mulVec_eq uₜ v _ _ _ _
    (phiTilde_mulVec_xiHat_eq_phiPrime Φ ε ξ u)

/-- Variance-profiled maximized Gaussian log-likelihood is preserved by the overparameterization
`(phiTilde Φ ε u, xiHat ξ u)`. -/
theorem profileGaussianLogLik_phiTilde_xiHat (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ)
    (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    profileGaussianLogLik uₜ (phiTilde Φ ε u) (xiHat ξ u) =
      profileGaussianLogLik uₜ (phiPrime Φ ε) (xiPrime ξ) :=
  profileGaussianLogLik_eq_of_mulVec_eq uₜ _ _ _ _
    (phiTilde_mulVec_xiHat_eq_phiPrime Φ ε ξ u)

/-- Minimum residual sum of squares over all parameters supported within the support of `ξ`. -/
noncomputable def subspaceMinRSS {κ' : Type*} [Fintype κ'] (uₜ : ι → ℝ)
    (Φ : Matrix ι κ' ℝ) (ξ : κ' → ℝ) : ℝ :=
  sInf ((fun y : ι → ℝ ↦ ∑ i : ι, (uₜ i - y i) ^ 2) '' activePredSet Φ ξ)

/-- Definitional equality for `subspaceMinRSS`. -/
lemma subspaceMinRSS_def {κ' : Type*} [Fintype κ'] (uₜ : ι → ℝ)
    (Φ : Matrix ι κ' ℝ) (ξ : κ' → ℝ) :
    subspaceMinRSS uₜ Φ ξ =
      sInf ((fun y : ι → ℝ ↦ ∑ i : ι, (uₜ i - y i) ^ 2) '' activePredSet Φ ξ) := by
  rw [subspaceMinRSS]

/-- Profiled Gaussian log-likelihood maximized over the active column subspace of `(Φ, ξ)`. -/
noncomputable def subspaceProfileLogLik {κ' : Type*} [Fintype κ'] (uₜ : ι → ℝ)
    (Φ : Matrix ι κ' ℝ) (ξ : κ' → ℝ) : ℝ :=
  -((Fintype.card ι : ℝ) / 2) *
    Real.log (2 * Real.pi * Real.exp 1 * (subspaceMinRSS uₜ Φ ξ / (Fintype.card ι : ℝ)))

/-- Definitional equality for `subspaceProfileLogLik`. -/
lemma subspaceProfileLogLik_def {κ' : Type*} [Fintype κ'] (uₜ : ι → ℝ)
    (Φ : Matrix ι κ' ℝ) (ξ : κ' → ℝ) :
    subspaceProfileLogLik uₜ Φ ξ =
      -((Fintype.card ι : ℝ) / 2) *
        Real.log (2 * Real.pi * Real.exp 1 *
          (subspaceMinRSS uₜ Φ ξ / (Fintype.card ι : ℝ))) := by
  rw [subspaceProfileLogLik]

/-- The active-subspace minimum residual sum of squares is always nonnegative (and taken over a
nonempty set containing `0`). -/
theorem subspaceMinRSS_nonneg (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) :
    0 ≤ subspaceMinRSS uₜ Φ ξ := by
  rw [subspaceMinRSS_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨y, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- The active-subspace minimum residual sum of squares is identical for `(phiTilde Φ ε u,
xiHat ξ u)` and `(phiPrime Φ ε, xiPrime ξ)`. -/
theorem subspaceMinRSS_phiTilde_eq (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ε : ι → ℝ)
    (ξ : κ → ℝ) (u : ℕ) :
    subspaceMinRSS uₜ (phiTilde Φ ε u) (xiHat ξ u) =
      subspaceMinRSS uₜ (phiPrime Φ ε) (xiPrime ξ) := by
  simp only [subspaceMinRSS_def, activePredSet_phiTilde_eq_phiPrime]

/-- The active-subspace maximized Gaussian log-likelihood is identical for
`(phiTilde Φ ε u, xiHat ξ u)` and `(phiPrime Φ ε, xiPrime ξ)`. -/
theorem subspaceProfileLogLik_phiTilde_eq (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ε : ι → ℝ)
    (ξ : κ → ℝ) (u : ℕ) :
    subspaceProfileLogLik uₜ (phiTilde Φ ε u) (xiHat ξ u) =
      subspaceProfileLogLik uₜ (phiPrime Φ ε) (xiPrime ξ) := by
  simp only [subspaceProfileLogLik_def, subspaceMinRSS_phiTilde_eq]

end LikelihoodInvariance

/-! ### Main Equivalence: UBIC equals Overparameterized BIC -/

section MainEquivalence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Main equivalence theorem for any log-likelihood functional factoring through the predicted
time-derivative approximation $\hat{u}_t = \Phi \xi$: for any natural number uncertainty `u`,
$\mathrm{UBIC}_{\Phi'}(\xi', u) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$. -/
theorem modelUbic_eq_modelBic_of_predictionLogLik (L : (ι → ℝ) → ℝ)
    (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    modelUbic (fun M β ↦ L (M *ᵥ β)) (phiPrime Φ ε) (xiPrime ξ) (u : ℝ) =
      modelBic (fun M β ↦ L (M *ᵥ β)) (phiTilde Φ ε u) (xiHat ξ u) := by
  simp only [modelUbic_def, modelBic_def, ubic_nat_eq_bic]
  rw [phiTilde_mulVec_xiHat_eq_phiPrime, supportSize_xiHat]

/-- Main equivalence theorem for the fixed-variance Gaussian linear regression model:
$\mathrm{UBIC}_{\Phi'}(\xi', u) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$. -/
theorem modelUbic_eq_modelBic_gaussianReg (uₜ : ι → ℝ) (v : ℝ≥0)
    (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    modelUbic (gaussianRegLogLik uₜ v) (phiPrime Φ ε) (xiPrime ξ) (u : ℝ) =
      modelBic (gaussianRegLogLik uₜ v) (phiTilde Φ ε u) (xiHat ξ u) := by
  simp only [modelUbic_def, modelBic_def, ubic_nat_eq_bic]
  rw [gaussianRegLogLik_phiTilde_xiHat, supportSize_xiHat]

/-- Main equivalence theorem for the variance-profiled maximized Gaussian regression model:
$\mathrm{UBIC}_{\Phi'}(\xi', u) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$. -/
theorem modelUbic_eq_modelBic_profileGaussian (uₜ : ι → ℝ)
    (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    modelUbic (profileGaussianLogLik uₜ) (phiPrime Φ ε) (xiPrime ξ) (u : ℝ) =
      modelBic (profileGaussianLogLik uₜ) (phiTilde Φ ε u) (xiHat ξ u) := by
  simp only [modelUbic_def, modelBic_def, ubic_nat_eq_bic]
  rw [profileGaussianLogLik_phiTilde_xiHat, supportSize_xiHat]

/-- Main equivalence theorem under active-subspace maximum likelihood:
$\mathrm{UBIC}_{\Phi'}(\xi', u) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$. -/
theorem modelUbic_eq_modelBic_subspaceProfile (uₜ : ι → ℝ)
    (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (u : ℕ) :
    modelUbic (subspaceProfileLogLik uₜ) (phiPrime Φ ε) (xiPrime ξ) (u : ℝ) =
      modelBic (subspaceProfileLogLik uₜ) (phiTilde Φ ε u) (xiHat ξ u) := by
  simp only [modelUbic_def, modelBic_def, ubic_nat_eq_bic]
  rw [subspaceProfileLogLik_phiTilde_eq, supportSize_xiHat]

/-- Main equivalence theorem in the standard all-ones intercept-column form
`phiPrimeConst Φ` / `xiPrimeConst ξ ε₀` for any nonzero scalar intercept `ε₀ ≠ 0`. -/
theorem modelUbic_eq_modelBic_constIntercept (uₜ : ι → ℝ)
    (Φ : Matrix ι κ ℝ) (ξ : κ → ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≠ 0) (u : ℕ) :
    modelUbic (profileGaussianLogLik uₜ) (phiPrimeConst Φ) (xiPrimeConst ξ ε₀) (u : ℝ) =
      modelBic (profileGaussianLogLik uₜ) (phiTilde Φ (fun _ ↦ ε₀) u) (xiHat ξ u) := by
  simp only [modelUbic_def, modelBic_def, ubic_nat_eq_bic]
  have hpred :
      phiTilde Φ (fun _ ↦ ε₀) u *ᵥ xiHat ξ u = phiPrimeConst Φ *ᵥ xiPrimeConst ξ ε₀ := by
    rw [phiTilde_mulVec_xiHat, phiPrimeConst_mulVec_xiPrimeConst]
  have hlik := profileGaussianLogLik_eq_of_mulVec_eq uₜ _ _ _ _ hpred
  have hsupp : supportSize (xiHat ξ u) = supportSize (xiPrimeConst ξ ε₀) + u := by
    rw [supportSize_xiHat_eq_add, supportSize_xiPrimeConst ξ hε₀]
  rw [hlik, hsupp]

end MainEquivalence

/-! ### Nearest-Integer Rounding and Asymptotic Indifference -/

section RoundingAndAsymptotics

/-- Nearest-integer rounding $U \mapsto \lfloor U \rceil \in \mathbb{N}$ used to cast real
uncertainty $U \ge 1$ into an integer overparameterization count. -/
noncomputable def roundedU (U : ℝ) : ℕ :=
  (round U).toNat

/-- Definitional equality for `roundedU`. -/
lemma roundedU_def (U : ℝ) : roundedU U = (round U).toNat := by
  rw [roundedU]

private lemma one_le_round {U : ℝ} (hU : 1 ≤ U) : (1 : ℤ) ≤ round U := by
  rw [round_eq]
  exact Int.le_floor.mpr (by norm_num; linarith)

/-- For `1 ≤ U`, the rounded uncertainty `roundedU U` satisfies `1 ≤ roundedU U`. -/
theorem one_le_roundedU {U : ℝ} (hU : 1 ≤ U) : 1 ≤ roundedU U := by
  have h1 : (1 : ℤ) ≤ round U := one_le_round hU
  rw [roundedU_def]
  omega

/-- For `1 ≤ U`, casting `roundedU U` back to `ℝ` equals `round U : ℝ`. -/
lemma coe_roundedU_eq_round {U : ℝ} (hU : 1 ≤ U) :
    (roundedU U : ℝ) = (round U : ℝ) := by
  have h1 : (1 : ℤ) ≤ round U := one_le_round hU
  have hnonneg : 0 ≤ round U := le_trans (by decide) h1
  rw [roundedU_def]
  exact_mod_cast Int.toNat_of_nonneg hnonneg

/-- For `1 ≤ U`, the rounding discrepancy satisfies $|U - \lfloor U \rceil| \le 1 / 2$. -/
theorem abs_sub_roundedU_le_half {U : ℝ} (hU : 1 ≤ U) :
    |U - (roundedU U : ℝ)| ≤ 1 / 2 := by
  rw [coe_roundedU_eq_round hU]
  exact abs_sub_round U

/-- For `1 ≤ U`, the overparameterized auxiliary vector `overparamCoeff (roundedU U)` has at
least two nonzero entries. -/
theorem two_le_supportSize_overparamCoeff_roundedU {U : ℝ} (hU : 1 ≤ U) :
    2 ≤ supportSize (overparamCoeff (roundedU U)) :=
  two_le_supportSize_overparamCoeff (one_le_roundedU hU)

/-- Exact equivalence for real uncertainty `U ≥ 1` after applying the rounding step
$U \leftarrow \lfloor U \rceil$. -/
theorem modelUbic_roundedU_eq_modelBic_profileGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) {U : ℝ} (_hU : 1 ≤ U) :
    modelUbic (profileGaussianLogLik uₜ) (phiPrime Φ ε) (xiPrime ξ) (roundedU U : ℝ) =
      modelBic (profileGaussianLogLik uₜ) (phiTilde Φ ε (roundedU U)) (xiHat ξ (roundedU U)) :=
  modelUbic_eq_modelBic_profileGaussian uₜ Φ ε ξ (roundedU U)

/-- Exact difference between unrounded UBIC at `U` and overparameterized BIC at `roundedU U`:
$\mathrm{UBIC}_{\Phi'}(\xi', U) - \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})
= (U - \lfloor U \rceil)\log N$. -/
theorem modelUbic_sub_modelBic_unrounded_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) (U : ℝ) :
    modelUbic (profileGaussianLogLik uₜ) (phiPrime Φ ε) (xiPrime ξ) U -
        modelBic (profileGaussianLogLik uₜ) (phiTilde Φ ε (roundedU U))
          (xiHat ξ (roundedU U)) =
      (U - (roundedU U : ℝ)) * Real.log (Fintype.card ι : ℝ) := by
  rw [← modelUbic_eq_modelBic_profileGaussian uₜ Φ ε ξ (roundedU U)]
  simp only [modelUbic_def, ubic_def]
  ring

/-- Rounding error bound: for `1 ≤ U`,
$|\mathrm{UBIC}_{\Phi'}(\xi', U) - \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})|
\le \frac{1}{2}|\log N|$. -/
theorem abs_modelUbic_sub_modelBic_unrounded_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (uₜ : ι → ℝ) (Φ : Matrix ι κ ℝ) (ε : ι → ℝ) (ξ : κ → ℝ) {U : ℝ} (hU : 1 ≤ U) :
    |modelUbic (profileGaussianLogLik uₜ) (phiPrime Φ ε) (xiPrime ξ) U -
        modelBic (profileGaussianLogLik uₜ) (phiTilde Φ ε (roundedU U))
          (xiHat ξ (roundedU U))| ≤
      (1 / 2 : ℝ) * |Real.log (Fintype.card ι : ℝ)| := by
  rw [modelUbic_sub_modelBic_unrounded_eq, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub_roundedU_le_half hU) (abs_nonneg _)

/-- Asymptotic indifference of unrounded UBIC and overparameterized BIC:
for any sequence of models with $U_N \ge 1$, the per-sample difference
$(\mathrm{UBIC}_N - \mathrm{BIC}_N) / N$ converges to $0$ as $N \to \infty$. -/
theorem tendsto_ubic_sub_bic_div_atTop_unrounded (logLik : ℕ → ℝ) (k : ℕ → ℕ)
    (U : ℕ → ℝ) (hU : ∀ N, 1 ≤ U N) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (ubic N (logLik N) (k N + 1) (U N) -
          bic N (logLik N) (k N + 1 + roundedU (U N))) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hnorm : Filter.Tendsto (fun N : ℕ ↦ |Real.log (N : ℝ) / (N : ℝ)|) Filter.atTop (nhds 0) := by
    simpa using hlog.abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) ?_ (by simpa using hnorm.const_mul (1 / 2 : ℝ))
  intro N
  have hdiff : ubic N (logLik N) (k N + 1) (U N) -
      bic N (logLik N) (k N + 1 + roundedU (U N)) =
      (U N - (roundedU (U N) : ℝ)) * Real.log (N : ℝ) := by
    simp only [ubic_def, bic_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, mul_div_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [one_div] using abs_sub_roundedU_le_half (hU N))
    (abs_nonneg _)

/-- Asymptotic indifference against the unaugmented BIC when uncertainty $U_N$ is bounded from
above ($0 \le U_N \le M$): $(\mathrm{UBIC}_N(\xi, U_N) - \mathrm{BIC}_N(\xi)) / N \to 0$ as
$N \to \infty$. -/
theorem tendsto_ubic_sub_bic_div_atTop_bounded (logLik : ℕ → ℝ) (k : ℕ → ℕ)
    (U : ℕ → ℝ) {M : ℝ} (hU0 : ∀ N, 0 ≤ U N) (hUM : ∀ N, U N ≤ M) :
    Filter.Tendsto
      (fun N : ℕ ↦ (ubic N (logLik N) (k N) (U N) - bic N (logLik N) (k N)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hnorm : Filter.Tendsto (fun N : ℕ ↦ |Real.log (N : ℝ) / (N : ℝ)|) Filter.atTop (nhds 0) := by
    simpa using hlog.abs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) ?_ (by simpa using hnorm.const_mul M)
  intro N
  have hdiff : ubic N (logLik N) (k N) (U N) - bic N (logLik N) (k N) =
      U N * Real.log (N : ℝ) := by
    simp only [ubic_def, bic_def]
    ring
  rw [hdiff, mul_div_assoc, abs_mul, abs_of_nonneg (hU0 N)]
  exact mul_le_mul_of_nonneg_right (hUM N) (abs_nonneg _)

/-- Per-sample normalized asymptotic limits of UBIC and BIC coincide whenever $0 \le U_N \le M$
as $N \to \infty$. -/
theorem tendsto_ubic_div_iff_bic_div_of_bounded (logLik : ℕ → ℝ) (k : ℕ → ℕ)
    (U : ℕ → ℝ) {M L : ℝ} (hU0 : ∀ N, 0 ≤ U N) (hUM : ∀ N, U N ≤ M) :
    Filter.Tendsto (fun N : ℕ ↦ ubic N (logLik N) (k N) (U N) / (N : ℝ)) Filter.atTop (nhds L) ↔
      Filter.Tendsto (fun N : ℕ ↦ bic N (logLik N) (k N) / (N : ℝ)) Filter.atTop (nhds L) := by
  have hdiff := tendsto_ubic_sub_bic_div_atTop_bounded logLik k U hU0 hUM
  constructor <;> intro h
  · have hsub := h.sub hdiff
    simpa [sub_div] using hsub
  · have hadd := h.add hdiff
    simpa [sub_div] using hadd

end RoundingAndAsymptotics

/-! ### Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate `Fin 4` × `Fin 2` regression witness jointly realizing:
non-integer uncertainty $U = 3/2 \ge 1$ rounded to $u = 2$, linearly dependent overparameterized
block columns $\tilde{A}$, strictly positive residual sum of squares, preserved predictions and
active-subspace prediction sets, and exact equality $\mathrm{UBIC}_{\Phi'}(\xi', \lfloor U
\rceil) = \mathrm{BIC}_{\tilde{\Phi}}(\hat{\xi})$ under the variance-profiled Gaussian
log-likelihood. -/
theorem overparam_fin_four_two_witness :
    let Φ : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => 1
      | 2, 0 => 1 | 2, 1 => 1
      | 3, 0 => 2 | 3, 1 => -1
    let ξ : Fin 2 → ℝ := fun j ↦ match j with | 0 => 2 | 1 => -1
    let ε : Fin 4 → ℝ := fun _ ↦ 1
    let uₜ : Fin 4 → ℝ := fun i ↦ match i with | 0 => 4 | 1 => 0 | 2 => 2 | 3 => 5
    let U : ℝ := 3 / 2
    let u : ℕ := roundedU U
    1 ≤ U ∧
      u = 2 ∧
      2 ≤ supportSize (overparamCoeff u) ∧
      ¬ LinearIndependent ℝ (fun j : Fin (u + 1) ↦ fun i : Fin 4 ↦ overparamBlock ε u i j) ∧
      0 < ProbabilityTheory.olsObjective (phiPrime Φ ε) uₜ (xiPrime ξ) ∧
      phiTilde Φ ε u *ᵥ xiHat ξ u = phiPrime Φ ε *ᵥ xiPrime ξ ∧
      supportSize (xiHat ξ u) = supportSize (xiPrime ξ) + u ∧
      modelUbic (profileGaussianLogLik uₜ) (phiPrime Φ ε) (xiPrime ξ) (u : ℝ) =
        modelBic (profileGaussianLogLik uₜ) (phiTilde Φ ε u) (xiHat ξ u) := by
  intro Φ ξ ε uₜ U u
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  have hu : u = 2 := by
    have hr : round (3 / 2 : ℝ) = 2 := by
      rw [round_eq, show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
    change roundedU (3 / 2 : ℝ) = 2
    rw [roundedU_def, hr]
    norm_num
  have hobj : 0 < ProbabilityTheory.olsObjective (phiPrime Φ ε) uₜ (xiPrime ξ) := by
    rw [ProbabilityTheory.olsObjective_def]
    simp_rw [phiPrime_mulVec_xiPrime]
    have h0 : (uₜ 0 - (Φ *ᵥ ξ + ε) 0) ^ 2 = 1 := by
      simp [uₜ, Φ, ξ, ε, Matrix.mulVec, dotProduct]
      norm_num
    have hsum_nonneg : ∀ i : Fin 4, 0 ≤ (uₜ i - (Φ *ᵥ ξ + ε) i) ^ 2 := fun _ ↦ sq_nonneg _
    have hge := Finset.single_le_sum (fun i _ ↦ hsum_nonneg i) (Finset.mem_univ (0 : Fin 4))
    linarith
  refine ⟨hU, hu, ?_, ?_, hobj, ?_, ?_, ?_⟩
  · exact two_le_supportSize_overparamCoeff_roundedU hU
  · rw [hu]
    exact overparamBlock_not_linearIndependent ε (by omega)
  · exact phiTilde_mulVec_xiHat_eq_phiPrime Φ ε ξ u
  · exact supportSize_xiHat ξ u
  · exact modelUbic_roundedU_eq_modelBic_profileGaussian uₜ Φ ε ξ hU

end Witness

end Papers.arxiv_2404_16881
