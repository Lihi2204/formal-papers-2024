module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiyoung Choi, Jiawang Nie, Xindong Tang,
   Suhan Zhong, "Generalized Nash equilibrium problems with quasi-linear constraints",
   arXiv:2405.03926, https://arxiv.org/abs/2405.03926. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2405_03926.PartialLME
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Shared Branching Polynomials, Quadratic Feature Space, and POP Carriers

This module formalizes the shared polynomial optimization carriers and positive-definite quadratic
auxiliary infrastructure used in Sections 4 and 5 of `arXiv:2405.03926` for solving quasi-linear
polynomial generalized Nash equilibrium problems, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_03926.AugStrategyIdx`, `Papers.arxiv_2405_03926.augFlatVec`,
  `Papers.arxiv_2405_03926.augStrategyVec`, `Papers.arxiv_2405_03926.augMonomialPoly`,
  `Papers.arxiv_2405_03926.thetaEval`, `Papers.arxiv_2405_03926.thetaPoly`: augmented degree-1
  vector `[x]_1` and quadratic auxiliary objective `θ_Θ(x) = [x]_1ᵀ Θ [x]_1`.
- `Papers.arxiv_2405_03926.QuadCoeffSpace`, `Papers.arxiv_2405_03926.quadFeatureVec`,
  `Papers.arxiv_2405_03926.quadCoeffsOfSymm`, `Papers.arxiv_2405_03926.symmMatOfQuadCoeffs`,
  `Papers.arxiv_2405_03926.quadCoeffsLinearEquiv`,
  `Papers.arxiv_2405_03926.isOpen_posDef_quadCoeffSpace`,
  `Papers.arxiv_2405_03926.volume_posDef_quadCoeffSpace_pos`: continuous linear isomorphism
  between symmetric `(n + 1) × (n + 1)` matrices `Θ` and degree-`≤ 2` coefficient vectors `θ`,
  satisfying `θ_Θ(x) = ⟨θ, [x]_2⟩`, together with openness and positive Lebesgue volume of the
  positive-definite cone.
- `Papers.arxiv_2405_03926.exists_pos_lower_bound_thetaEval_of_posDef`,
  `Papers.arxiv_2405_03926.isCompact_thetaEval_sublevel`,
  `Papers.arxiv_2405_03926.isCompact_kktSlice_inter_thetaEval_le`,
  `Papers.arxiv_2405_03926.exists_isMinOn_thetaEval_of_isClosed`: coercivity, compact sublevel
  sets, and existence of minimizers on nonempty closed sets when `Θ` is positive definite.
- `Papers.arxiv_2405_03926.QuasiLinearGNEP.stationarityPoly`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.complPoly`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.kktSliceEqPolys`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.kktSliceIneqPolys`,
  `Papers.arxiv_2405_03926.mem_kktSlice_iff_eval_kktSlicePolys`: polynomial equality and
  inequality description of each KKT branch slice `𝒦_J`.
- `Papers.arxiv_2405_03926.PolyOptProblem`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.firstKKTPOP`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.branchMinPOP`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.branchMaxPOP`,
  `Papers.arxiv_2405_03926.QuasiLinearGNEP.verifyGNEPOP`: general polynomial optimization
  problems and the four concrete POP instances used in the branching GNE algorithms.

## Source correspondence

- `main.tex`, Section 2 (`[x]d`, `def<f,y>`, lines 504-597).
- `main.tex`, Section 4 (`eq:findfirstKKT`, `eq:verifyGNE`,
  `eq:branch_delta`, `theta>=uj`, `eq:branch_max`, `prop:iso_u`, lines 985-1323).
- `main.tex`, Section 5 (`eq:pop`, lines 1384-1505).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_03926

open Matrix Topology Optimization.SumOfSquares

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => convert continuous_const (y := (0 : ℝ)) using 1; ext; exact Finset.sum_empty
  | @insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext; exact Finset.sum_insert ha

private lemma continuous_prod_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => convert continuous_const (y := (1 : ℝ)) using 1; ext; exact Finset.prod_empty
  | @insert a s ha ih =>
    convert (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
    ext; exact Finset.prod_insert ha

private lemma continuous_strategyCoord {N : ℕ} {n : Fin N → ℕ} (idx : StrategyIdx N n) :
    Continuous (fun x : StrategyProfile N n ↦ x idx.1 idx.2) := by
  have h1 : Continuous (fun x : StrategyProfile N n ↦ x idx.1) := continuous_apply idx.1
  exact (continuous_apply idx.2).comp h1

/-! ### Augmented degree-1 vector `[x]_1` and quadratic auxiliary `θ_Θ(x)` -/

/-- Index type `Option (StrategyIdx N n)` for the augmented degree-1 vector `[x]_1`, where `none`
indexes the constant-`1` entry and `some idx` indexes variable `x_{idx}`. -/
abbrev AugStrategyIdx (N : ℕ) (n : Fin N → ℕ) : Type := Option (StrategyIdx N n)

/-- Augmented degree-1 vector `[z]_1` associated to a flat strategy vector `z`. -/
def augFlatVec {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) : AugStrategyIdx N n → ℝ
  | none => 1
  | some idx => z idx

theorem augFlatVec_def {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) :
    augFlatVec z = fun a ↦ match a with | none => 1 | some idx => z idx := by rfl

@[simp] theorem augFlatVec_none {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) :
    augFlatVec z none = 1 := by rfl

@[simp] theorem augFlatVec_some {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ)
    (idx : StrategyIdx N n) : augFlatVec z (some idx) = z idx := by rfl

theorem augFlatVec_injective {N : ℕ} {n : Fin N → ℕ} :
    Function.Injective (augFlatVec (N := N) (n := n)) :=
  fun _ _ h ↦ funext fun idx ↦ congr_fun h (some idx)

/-- Augmented degree-1 vector `[x]_1` associated to a strategy profile `x`. -/
def augStrategyVec {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) : AugStrategyIdx N n → ℝ :=
  augFlatVec (flatStrategy x)

theorem augStrategyVec_def {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    augStrategyVec x = augFlatVec (flatStrategy x) := by rfl

@[simp] theorem augStrategyVec_none {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    augStrategyVec x none = 1 := by rfl

@[simp] theorem augStrategyVec_some {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n)
    (idx : StrategyIdx N n) : augStrategyVec x (some idx) = x idx.1 idx.2 := by
  simp [augStrategyVec_def]

@[simp] theorem augStrategyVec_unflatStrategy {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ) :
    augStrategyVec (unflatStrategy z) = augFlatVec z := by
  rw [augStrategyVec_def, flatStrategy_unflatStrategy]

theorem augStrategyVec_injective {N : ℕ} {n : Fin N → ℕ} :
    Function.Injective (augStrategyVec (N := N) (n := n)) := by
  intro x y h; ext i j; simpa using congr_fun h (some ⟨i, j⟩)

theorem augStrategyVec_ne_zero {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    augStrategyVec x ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℝ) (by simpa using congr_fun h none)

/-- Degree-`≤ 1` basis polynomial (`1` at `none`, `X idx` at `some idx`) for `[x]_1`. -/
noncomputable def augMonomialPoly {N : ℕ} {n : Fin N → ℕ} :
    AugStrategyIdx N n → MvPolynomial (StrategyIdx N n) ℝ
  | none => 1
  | some idx => MvPolynomial.X idx

theorem augMonomialPoly_def {N : ℕ} {n : Fin N → ℕ} (a : AugStrategyIdx N n) :
    augMonomialPoly a = match a with | none => 1 | some idx => MvPolynomial.X idx := by rfl

@[simp] theorem augMonomialPoly_none {N : ℕ} {n : Fin N → ℕ} :
    augMonomialPoly (N := N) (n := n) none = 1 := by rfl

@[simp] theorem augMonomialPoly_some {N : ℕ} {n : Fin N → ℕ} (idx : StrategyIdx N n) :
    augMonomialPoly (some idx) = MvPolynomial.X idx := by rfl

@[simp] theorem eval_augMonomialPoly {N : ℕ} {n : Fin N → ℕ} (z : StrategyIdx N n → ℝ)
    (a : AugStrategyIdx N n) : MvPolynomial.eval z (augMonomialPoly a) = augFlatVec z a := by
  cases a <;> simp

theorem totalDegree_augMonomialPoly_none {N : ℕ} {n : Fin N → ℕ} :
    (augMonomialPoly (N := N) (n := n) none).totalDegree = 0 := by simp

theorem totalDegree_augMonomialPoly_some {N : ℕ} {n : Fin N → ℕ}
    (idx : StrategyIdx N n) : (augMonomialPoly (some idx)).totalDegree = 1 :=
  MvPolynomial.totalDegree_X idx

theorem totalDegree_augMonomialPoly_le {N : ℕ} {n : Fin N → ℕ} (a : AugStrategyIdx N n) :
    (augMonomialPoly a).totalDegree ≤ 1 := by
  cases a with | none => simp | some idx => exact (MvPolynomial.totalDegree_X idx).le

private noncomputable def augMonomialExp {N : ℕ} {n : Fin N → ℕ} :
    AugStrategyIdx N n → (StrategyIdx N n →₀ ℕ)
  | none => 0
  | some idx => Finsupp.single idx 1

private lemma augMonomialPoly_eq_monomial {N : ℕ} {n : Fin N → ℕ} (a : AugStrategyIdx N n) :
    augMonomialPoly a = MvPolynomial.monomial (augMonomialExp a) 1 := by
  cases a with | none => simp [augMonomialExp] | some _ => rfl

private lemma degree_augMonomialExp_le {N : ℕ} {n : Fin N → ℕ} (a : AugStrategyIdx N n) :
    (augMonomialExp a).degree ≤ 1 := by cases a <;> simp [augMonomialExp]

/-- Quadratic auxiliary function `θ_Θ(x) = [x]_1ᵀ Θ [x]_1` evaluated at a strategy profile `x`. -/
def thetaEval {N : ℕ} {n : Fin N → ℕ} (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (x : StrategyProfile N n) : ℝ :=
  augStrategyVec x ⬝ᵥ (Θ *ᵥ augStrategyVec x)

theorem thetaEval_def {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (x : StrategyProfile N n) :
    thetaEval Θ x = augStrategyVec x ⬝ᵥ (Θ *ᵥ augStrategyVec x) := by rfl

theorem thetaEval_eq_sum {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (x : StrategyProfile N n) :
    thetaEval Θ x = ∑ a, ∑ b, Θ a b * augStrategyVec x a * augStrategyVec x b := by
  simp only [thetaEval_def, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Polynomial representation `θ_Θ(x) = ∑_{a, b} Θ_{a, b} [x]_{1, a} [x]_{1, b}`. -/
noncomputable def thetaPoly {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    MvPolynomial (StrategyIdx N n) ℝ :=
  ∑ a, ∑ b, MvPolynomial.C (Θ a b) * augMonomialPoly a * augMonomialPoly b

theorem thetaPoly_def {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    thetaPoly Θ = ∑ a, ∑ b, MvPolynomial.C (Θ a b) * augMonomialPoly a * augMonomialPoly b := by
  rfl

private lemma thetaPoly_eq_sum_monomial {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    thetaPoly Θ =
      ∑ a, ∑ b, MvPolynomial.monomial (augMonomialExp a + augMonomialExp b) (Θ a b) := by
  rw [thetaPoly_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MvPolynomial.C_apply, augMonomialPoly_eq_monomial, augMonomialPoly_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    zero_add, mul_one, mul_one]

theorem eval_thetaPoly_flat {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (z : StrategyIdx N n → ℝ) :
    MvPolynomial.eval z (thetaPoly Θ) = thetaEval Θ (unflatStrategy z) := by
  rw [thetaPoly_def, thetaEval_eq_sum, augStrategyVec_unflatStrategy]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_augMonomialPoly]

@[simp] theorem eval_thetaPoly {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (x : StrategyProfile N n) :
    MvPolynomial.eval (flatStrategy x) (thetaPoly Θ) = thetaEval Θ x := by
  rw [eval_thetaPoly_flat, unflatStrategy_flatStrategy]

theorem continuous_thetaEval {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    Continuous (thetaEval Θ) := by
  have hcoord : ∀ a : AugStrategyIdx N n,
      Continuous (fun x : StrategyProfile N n ↦ augStrategyVec x a) := by
    rintro (_ | idx)
    · exact continuous_const
    · simpa only [augStrategyVec_some] using continuous_strategyCoord idx
  have heq : thetaEval Θ =
      fun x : StrategyProfile N n ↦ ∑ a, ∑ b, Θ a b * augStrategyVec x a * augStrategyVec x b :=
    funext (thetaEval_eq_sum Θ)
  rw [heq]
  exact continuous_sum_finset _ fun a _ ↦ continuous_sum_finset _ fun b _ ↦
    (continuous_const.mul (hcoord a)).mul (hcoord b)

private lemma totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

theorem totalDegree_thetaPoly_le {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    (thetaPoly Θ).totalDegree ≤ 2 := by
  rw [thetaPoly_eq_sum_monomial]
  refine totalDegree_sum_le _ _ fun a _ ↦ totalDegree_sum_le _ _ fun b _ ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  change (augMonomialExp a + augMonomialExp b).degree ≤ 2
  rw [map_add]
  exact Nat.add_le_add (degree_augMonomialExp_le a) (degree_augMonomialExp_le b)

theorem polyHalfDegree_thetaPoly_le {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    polyHalfDegree (thetaPoly Θ) ≤ 1 :=
  polyHalfDegree_le_iff.mpr (totalDegree_thetaPoly_le Θ)

/-! ### Degree-`≤ 2` Euclidean space `QuadCoeffSpace` and symmetric matrix isomorphism -/

/-- Euclidean space `ℝ^{ℕ^n_2}` of degree-`≤ 2` polynomial coefficient and monomial vectors,
equipped with its canonical inner product, Borel measurable space, and Lebesgue volume. -/
abbrev QuadCoeffSpace (N : ℕ) (n : Fin N → ℕ) : Type :=
  EuclideanSpace ℝ (BoundedDegreeIndex (StrategyIdx N n) 2)

/-- Degree-`≤ 2` monomial feature vector `[x]_2 ∈ QuadCoeffSpace N n` of a strategy profile `x`. -/
noncomputable def quadFeatureVec {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    QuadCoeffSpace N n :=
  WithLp.toLp 2 (monomialVec 2 (flatStrategy x))

theorem quadFeatureVec_def {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n) :
    quadFeatureVec x = WithLp.toLp 2 (monomialVec 2 (flatStrategy x)) := by rfl

@[simp] theorem ofLp_quadFeatureVec {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n)
    (α : BoundedDegreeIndex (StrategyIdx N n) 2) :
    (quadFeatureVec x).ofLp α = monomialVec 2 (flatStrategy x) α := by rfl

theorem continuous_quadFeatureVec {N : ℕ} {n : Fin N → ℕ} :
    Continuous (quadFeatureVec (N := N) (n := n)) := by
  refine (PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp (continuous_pi fun α ↦ ?_)
  simp only [monomialVec_apply, flatStrategy_apply]
  exact continuous_prod_finset _ fun idx _ ↦ (continuous_strategyCoord idx).pow (α.1 idx)

theorem quadFeatureVec_injective {N : ℕ} {n : Fin N → ℕ} :
    Function.Injective (quadFeatureVec (N := N) (n := n)) := by
  intro x y h; ext i j
  have hα := congr_fun (congr_arg WithLp.ofLp h) ⟨Finsupp.single ⟨i, j⟩ 1, by simp⟩
  simp only [ofLp_quadFeatureVec, ← eval_monomial_eq_monomialVec] at hα
  have hX : MvPolynomial.monomial (Finsupp.single (⟨i, j⟩ : StrategyIdx N n) 1) (1 : ℝ) =
      MvPolynomial.X ⟨i, j⟩ := rfl
  simpa [hX] using hα

/-- Extracts the degree-`≤ 2` coefficient vector `θ ∈ QuadCoeffSpace N n` of `thetaPoly Θ`. -/
noncomputable def quadCoeffsOfSymm {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) : QuadCoeffSpace N n :=
  WithLp.toLp 2 (fun α ↦ (thetaPoly Θ).coeff α.1)

theorem quadCoeffsOfSymm_def {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    quadCoeffsOfSymm Θ = WithLp.toLp 2 (fun α ↦ (thetaPoly Θ).coeff α.1) := by rfl

@[simp] theorem ofLp_quadCoeffsOfSymm {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (α : BoundedDegreeIndex (StrategyIdx N n) 2) :
    (quadCoeffsOfSymm Θ).ofLp α = (thetaPoly Θ).coeff α.1 := by rfl

/-- Reconstructs the unique symmetric `(n + 1) × (n + 1)` matrix `Θ` representing a degree-`≤ 2`
coefficient vector `θ ∈ QuadCoeffSpace N n`. -/
noncomputable def symmMatOfQuadCoeffs {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n) :
    Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => θ.ofLp ⟨0, by simp⟩
    | none, some s => (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1, by simp⟩
    | some s, none => (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1, by simp⟩
    | some s, some t =>
        if s = t then θ.ofLp ⟨Finsupp.single s 2, by simp⟩
        else (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1 + Finsupp.single t 1, by rw [map_add]; simp⟩

theorem symmMatOfQuadCoeffs_def {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n) :
    symmMatOfQuadCoeffs θ =
      Matrix.of fun a b ↦
        match a, b with
        | none, none => θ.ofLp ⟨0, by simp⟩
        | none, some s => (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1, by simp⟩
        | some s, none => (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1, by simp⟩
        | some s, some t =>
            if s = t then θ.ofLp ⟨Finsupp.single s 2, by simp⟩
            else (1 / 2 : ℝ) *
              θ.ofLp ⟨Finsupp.single s 1 + Finsupp.single t 1, by rw [map_add]; simp⟩ := by rfl

@[simp] theorem symmMatOfQuadCoeffs_none_none {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n) :
    symmMatOfQuadCoeffs θ none none = θ.ofLp ⟨0, by simp⟩ := by rfl

@[simp] theorem symmMatOfQuadCoeffs_none_some {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n)
    (s : StrategyIdx N n) :
    symmMatOfQuadCoeffs θ none (some s) = (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1, by simp⟩ := by
  rfl

@[simp] theorem symmMatOfQuadCoeffs_some_none {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n)
    (s : StrategyIdx N n) :
    symmMatOfQuadCoeffs θ (some s) none = (1 / 2 : ℝ) * θ.ofLp ⟨Finsupp.single s 1, by simp⟩ := by
  rfl

@[simp] theorem symmMatOfQuadCoeffs_some_some {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n)
    (s t : StrategyIdx N n) :
    symmMatOfQuadCoeffs θ (some s) (some t) =
      if s = t then θ.ofLp ⟨Finsupp.single s 2, by simp⟩
      else (1 / 2 : ℝ) *
        θ.ofLp ⟨Finsupp.single s 1 + Finsupp.single t 1, by rw [map_add]; simp⟩ := by rfl

theorem isSymm_symmMatOfQuadCoeffs {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n) :
    (symmMatOfQuadCoeffs θ).IsSymm := by
  ext (_ | s) (_ | t) <;> simp only [transpose_apply, symmMatOfQuadCoeffs_none_none,
    symmMatOfQuadCoeffs_none_some, symmMatOfQuadCoeffs_some_none, symmMatOfQuadCoeffs_some_some]
  by_cases hst : t = s
  · subst hst; rfl
  · have heq : (⟨Finsupp.single t 1 + Finsupp.single s 1, by rw [map_add]; simp⟩ :
        BoundedDegreeIndex (StrategyIdx N n) 2) =
        ⟨Finsupp.single s 1 + Finsupp.single t 1, by rw [map_add]; simp⟩ :=
      Subtype.ext (add_comm _ _)
    simp only [hst, Ne.symm hst, ↓reduceIte, heq]

private lemma coeff_thetaPoly_eq {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (m : StrategyIdx N n →₀ ℕ) :
    (thetaPoly Θ).coeff m =
      (if (0 : StrategyIdx N n →₀ ℕ) = m then Θ none none else 0) +
      (∑ t, if Finsupp.single t 1 = m then Θ none (some t) else 0) +
      (∑ s, if Finsupp.single s 1 = m then Θ (some s) none else 0) +
      ∑ s, ∑ t, if Finsupp.single s 1 + Finsupp.single t 1 = m then Θ (some s) (some t) else 0 := by
  rw [thetaPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Fintype.sum_option, Fintype.sum_option]
  have hinner : ∀ s : StrategyIdx N n,
      (∑ b : AugStrategyIdx N n,
        if augMonomialExp (some s) + augMonomialExp b = m then Θ (some s) b else 0) =
      (if Finsupp.single s 1 = m then Θ (some s) none else 0) +
        ∑ t : StrategyIdx N n,
          if Finsupp.single s 1 + Finsupp.single t 1 = m then Θ (some s) (some t) else 0 := by
    intro s
    rw [Fintype.sum_option]
    simp only [augMonomialExp, add_zero]
    congr 1
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  simp only [augMonomialExp, zero_add]
  ring

private lemma coeff_thetaPoly_zero {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    (thetaPoly Θ).coeff 0 = Θ none none := by
  rw [coeff_thetaPoly_eq]
  have h1 : ∀ s : StrategyIdx N n, Finsupp.single s (1 : ℕ) ≠ 0 :=
    fun s h ↦ by simpa using congr_arg Finsupp.degree h
  have h2 : ∀ s t : StrategyIdx N n, Finsupp.single s (1 : ℕ) + Finsupp.single t 1 ≠ 0 :=
    fun s t h ↦ by have hd := congr_arg Finsupp.degree h; rw [map_add] at hd; simp at hd
  simp [h1, h2]

private lemma coeff_thetaPoly_single_one {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (k : StrategyIdx N n) :
    (thetaPoly Θ).coeff (Finsupp.single k 1) = Θ none (some k) + Θ (some k) none := by
  rw [coeff_thetaPoly_eq]
  have h0 : (0 : StrategyIdx N n →₀ ℕ) ≠ Finsupp.single k 1 :=
    fun h ↦ by simpa using congr_arg Finsupp.degree h
  have h1 : ∀ s : StrategyIdx N n, Finsupp.single s (1 : ℕ) = Finsupp.single k 1 ↔ s = k := by
    refine fun s ↦ ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
    have hs := Finsupp.ext_iff.mp h s
    rw [Finsupp.single_eq_same, Finsupp.single_apply] at hs
    split_ifs at hs with hks
    exact hks.symm
  have h2 : ∀ s t : StrategyIdx N n,
      Finsupp.single s (1 : ℕ) + Finsupp.single t 1 ≠ Finsupp.single k 1 :=
    fun s t h ↦ by have hd := congr_arg Finsupp.degree h; rw [map_add] at hd; simp at hd
  simp [h0, h1, h2]

private lemma coeff_thetaPoly_single_two {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (k : StrategyIdx N n) :
    (thetaPoly Θ).coeff (Finsupp.single k 2) = Θ (some k) (some k) := by
  rw [coeff_thetaPoly_eq]
  have h0 : (0 : StrategyIdx N n →₀ ℕ) ≠ Finsupp.single k 2 :=
    fun h ↦ by simpa using congr_arg Finsupp.degree h
  have h1 : ∀ s : StrategyIdx N n, Finsupp.single s (1 : ℕ) ≠ Finsupp.single k 2 :=
    fun s h ↦ by simpa using congr_arg Finsupp.degree h
  have h2 : ∀ s t : StrategyIdx N n,
      (if Finsupp.single s (1 : ℕ) + Finsupp.single t 1 = Finsupp.single k 2 then
        Θ (some s) (some t) else 0) =
      if s = k then (if t = k then Θ (some s) (some t) else 0) else 0 := by
    intro s t
    have heq : (Finsupp.single s (1 : ℕ) + Finsupp.single t 1 = Finsupp.single k 2) ↔
        s = k ∧ t = k := by
      refine ⟨fun h ↦ ?_, fun ⟨hs, ht⟩ ↦ by subst hs ht; rw [← Finsupp.single_add]⟩
      have hk := Finsupp.ext_iff.mp h k
      simp [Finsupp.single_apply] at hk
      split_ifs at hk <;> first | exact ⟨‹_›, ‹_›⟩ | contradiction
    simp [heq, ite_and]
  simp [h0, h1, h2]

private lemma coeff_thetaPoly_single_add_single {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    {k l : StrategyIdx N n} (hkl : k ≠ l) :
    (thetaPoly Θ).coeff (Finsupp.single k 1 + Finsupp.single l 1) =
      Θ (some k) (some l) + Θ (some l) (some k) := by
  rw [coeff_thetaPoly_eq]
  have h0 : (0 : StrategyIdx N n →₀ ℕ) ≠ Finsupp.single k 1 + Finsupp.single l 1 :=
    fun h ↦ by have hd := congr_arg Finsupp.degree h; rw [map_add] at hd; simp at hd
  have h1 : ∀ s : StrategyIdx N n,
      Finsupp.single s (1 : ℕ) ≠ Finsupp.single k 1 + Finsupp.single l 1 :=
    fun s h ↦ by have hd := congr_arg Finsupp.degree h; rw [map_add] at hd; simp at hd
  have h2 : ∀ s t : StrategyIdx N n,
      Finsupp.single s (1 : ℕ) + Finsupp.single t 1 = Finsupp.single k 1 + Finsupp.single l 1 ↔
        (s = k ∧ t = l) ∨ (s = l ∧ t = k) := by
    refine fun s t ↦ ⟨fun h ↦ ?_, ?_⟩
    · have hk := Finsupp.ext_iff.mp h k
      have hl := Finsupp.ext_iff.mp h l
      simp [Finsupp.single_apply, hkl, hkl.symm] at hk hl
      by_cases hsk : s = k <;> by_cases htl : t = l <;>
        by_cases hsl : s = l <;> by_cases htk : t = k
      all_goals simp [hsk, htl, hsl, htk, eq_comm] at hk hl
      all_goals first
        | exact Or.inl ⟨hsk, htl⟩
        | exact Or.inr ⟨hsl, htk⟩
        | exact absurd (hsk.symm.trans hsl) hkl
        | exact absurd (htk.symm.trans htl) hkl
        | contradiction
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  simp only [h0, h1, ↓reduceIte, Finset.sum_const_zero, zero_add, h2]
  have hinner : ∀ s : StrategyIdx N n,
      (∑ t : StrategyIdx N n,
        if (s = k ∧ t = l) ∨ (s = l ∧ t = k) then Θ (some s) (some t) else 0) =
      (if s = k then Θ (some k) (some l) else 0) +
        (if s = l then Θ (some l) (some k) else 0) := by
    intro s
    by_cases hsk : s = k
    · subst hsk; simp [hkl]
    · by_cases hsl : s = l
      · subst hsl; simp [hkl.symm]
      · simp [hsk, hsl]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  simp

theorem symmMatOfQuadCoeffs_quadCoeffsOfSymm {N : ℕ} {n : Fin N → ℕ}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.IsSymm) :
    symmMatOfQuadCoeffs (quadCoeffsOfSymm Θ) = Θ := by
  ext (_ | s) (_ | t)
  · simp [coeff_thetaPoly_zero]
  · simp only [symmMatOfQuadCoeffs_none_some, ofLp_quadCoeffsOfSymm, coeff_thetaPoly_single_one,
      hΘ.apply (some t) none]; ring
  · simp only [symmMatOfQuadCoeffs_some_none, ofLp_quadCoeffsOfSymm, coeff_thetaPoly_single_one,
      hΘ.apply none (some s)]; ring
  · simp only [symmMatOfQuadCoeffs_some_some]
    split_ifs with hst
    · subst hst; simp [coeff_thetaPoly_single_two]
    · simp only [ofLp_quadCoeffsOfSymm, coeff_thetaPoly_single_add_single Θ hst,
        hΘ.apply (some t) (some s)]; ring

private lemma degree_le_two_cases {σ : Type*} {m : σ →₀ ℕ} (hm : m.degree ≤ 2) :
    m = 0 ∨ (∃ s, m = Finsupp.single s 1) ∨ (∃ s, m = Finsupp.single s 2) ∨
      ∃ s t, s ≠ t ∧ m = Finsupp.single s 1 + Finsupp.single t 1 := by
  classical
  induction m using Finsupp.induction with
  | zero => exact Or.inl rfl
  | single_add a b f haf hb _ =>
    rw [map_add, Finsupp.degree_single] at hm
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    by_cases hb2 : b = 2
    · subst hb2
      have hf0 : f = 0 := (Finsupp.degree_eq_zero_iff f).mp (by omega)
      subst hf0; exact Or.inr (Or.inr (Or.inl ⟨a, by simp⟩))
    · have hb_eq : b = 1 := by omega
      subst hb_eq
      by_cases hf0 : f = 0
      · subst hf0; exact Or.inr (Or.inl ⟨a, by simp⟩)
      · have hfd : f.degree = 1 := by
          have hfd_ne : f.degree ≠ 0 := fun h ↦ hf0 ((Finsupp.degree_eq_zero_iff f).mp h)
          omega
        induction f using Finsupp.induction with
        | zero => exact absurd rfl hf0
        | single_add c d g _ hd _ =>
          rw [map_add, Finsupp.degree_single] at hfd
          have hd_eq : d = 1 := by have := Nat.one_le_iff_ne_zero.mpr hd; omega
          subst hd_eq
          have hg0 : g = 0 := (Finsupp.degree_eq_zero_iff g).mp (by omega)
          subst hg0; rw [add_zero] at haf ⊢
          exact Or.inr (Or.inr (Or.inr ⟨a, c, fun h ↦ haf (by simp [h]), rfl⟩))

theorem quadCoeffsOfSymm_symmMatOfQuadCoeffs {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n) :
    quadCoeffsOfSymm (symmMatOfQuadCoeffs θ) = θ := by
  ext α
  rw [ofLp_quadCoeffsOfSymm]
  rcases degree_le_two_cases α.2 with h0 | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, t, hst, hst_eq⟩
  · have hα : α = ⟨0, by simp⟩ := Subtype.ext h0
    subst hα; simp [coeff_thetaPoly_zero]
  · have hα : α = ⟨Finsupp.single s 1, by simp⟩ := Subtype.ext hs
    subst hα; simp only [coeff_thetaPoly_single_one, symmMatOfQuadCoeffs_none_some,
      symmMatOfQuadCoeffs_some_none]; ring
  · have hα : α = ⟨Finsupp.single s 2, by simp⟩ := Subtype.ext hs
    subst hα; simp [coeff_thetaPoly_single_two]
  · have hα : α = ⟨Finsupp.single s 1 + Finsupp.single t 1, by rw [map_add]; simp⟩ :=
      Subtype.ext hst_eq
    subst hα
    have heq : (⟨Finsupp.single t 1 + Finsupp.single s 1, by rw [map_add]; simp⟩ :
        BoundedDegreeIndex (StrategyIdx N n) 2) =
        ⟨Finsupp.single s 1 + Finsupp.single t 1, by rw [map_add]; simp⟩ :=
      Subtype.ext (add_comm _ _)
    simp only [coeff_thetaPoly_single_add_single _ hst, symmMatOfQuadCoeffs_some_some,
      hst, hst.symm, ↓reduceIte, heq]
    ring

/-- Continuous `ℝ`-linear equivalence between symmetric `(n + 1) × (n + 1)` matrices
`Matrix.SymmFrobenius (AugStrategyIdx N n)` and `QuadCoeffSpace N n`. -/
noncomputable def quadCoeffsLinearEquiv (N : ℕ) (n : Fin N → ℕ) :
    Matrix.SymmFrobenius (AugStrategyIdx N n) ≃L[ℝ] QuadCoeffSpace N n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X ↦ quadCoeffsOfSymm X.toMatrix
      invFun := fun θ ↦ Matrix.SymmFrobenius.ofIsSymm (symmMatOfQuadCoeffs θ)
        (isSymm_symmMatOfQuadCoeffs θ)
      map_add' := fun X Y ↦ by
        ext α
        have hp : thetaPoly (X.toMatrix + Y.toMatrix) =
            thetaPoly X.toMatrix + thetaPoly Y.toMatrix := by
          simp_rw [thetaPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        change (MvPolynomial.lcoeff ℝ α.1) (thetaPoly (X + Y).toMatrix) =
          (MvPolynomial.lcoeff ℝ α.1) (thetaPoly X.toMatrix) +
            (MvPolynomial.lcoeff ℝ α.1) (thetaPoly Y.toMatrix)
        rw [Matrix.SymmFrobenius.toMatrix.map_add, hp, map_add]
      map_smul' := fun c X ↦ by
        ext α
        have hp : thetaPoly (c • X.toMatrix) = c • thetaPoly X.toMatrix := by
          simp_rw [thetaPoly_def, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul,
            MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc]
        change (MvPolynomial.lcoeff ℝ α.1) (thetaPoly (c • X).toMatrix) =
          c • (MvPolynomial.lcoeff ℝ α.1) (thetaPoly X.toMatrix)
        rw [Matrix.SymmFrobenius.toMatrix.map_smul, hp, map_smul]
      left_inv := fun X ↦ Matrix.SymmFrobenius.toMatrix_injective
        (by simp [symmMatOfQuadCoeffs_quadCoeffsOfSymm X.isSymm_toMatrix])
      right_inv := quadCoeffsOfSymm_symmMatOfQuadCoeffs }

@[simp] theorem quadCoeffsLinearEquiv_apply {N : ℕ} {n : Fin N → ℕ}
    (X : Matrix.SymmFrobenius (AugStrategyIdx N n)) :
    quadCoeffsLinearEquiv N n X = quadCoeffsOfSymm X.toMatrix := by rfl

@[simp] theorem quadCoeffsLinearEquiv_symm_apply {N : ℕ} {n : Fin N → ℕ}
    (θ : QuadCoeffSpace N n) :
    (quadCoeffsLinearEquiv N n).symm θ =
      Matrix.SymmFrobenius.ofIsSymm (symmMatOfQuadCoeffs θ) (isSymm_symmMatOfQuadCoeffs θ) := by
  rfl

theorem toMatrix_quadCoeffsLinearEquiv_symm {N : ℕ} {n : Fin N → ℕ}
    (θ : QuadCoeffSpace N n) :
    ((quadCoeffsLinearEquiv N n).symm θ).toMatrix = symmMatOfQuadCoeffs θ := by rfl

/-- Inner product identity `⟨θ, [x]_2⟩ = θ_Θ(x)` on `QuadCoeffSpace N n`. -/
theorem inner_quadCoeffsOfSymm_quadFeatureVec {N : ℕ} {n : Fin N → ℕ}
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) (x : StrategyProfile N n) :
    inner ℝ (quadCoeffsOfSymm Θ) (quadFeatureVec x) = thetaEval Θ x := by
  rw [PiLp.inner_apply]
  have hterm : ∀ α : BoundedDegreeIndex (StrategyIdx N n) 2,
      inner ℝ ((quadCoeffsOfSymm Θ).ofLp α) ((quadFeatureVec x).ofLp α) =
        (thetaPoly Θ).coeff α.1 *
          MvPolynomial.eval (flatStrategy x) (MvPolynomial.monomial α.1 (1 : ℝ)) := by
    intro α
    rw [RCLike.inner_apply, conj_trivial, ofLp_quadCoeffsOfSymm, ofLp_quadFeatureVec,
      ← eval_monomial_eq_monomialVec]
    ring
  simp_rw [hterm]
  rw [← eval_thetaPoly, MvPolynomial.eval_eq]
  classical
  let S : Finset (StrategyIdx N n →₀ ℕ) :=
    (Finset.univ : Finset (BoundedDegreeIndex (StrategyIdx N n) 2)).image Subtype.val
  have himg :
      (∑ α : BoundedDegreeIndex (StrategyIdx N n) 2,
        (thetaPoly Θ).coeff α.1 *
          MvPolynomial.eval (flatStrategy x) (MvPolynomial.monomial α.1 (1 : ℝ))) =
      ∑ m ∈ S, (thetaPoly Θ).coeff m *
        MvPolynomial.eval (flatStrategy x) (MvPolynomial.monomial m (1 : ℝ)) := by
    symm
    exact Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
  rw [himg]
  symm
  refine (Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hm ↦ ?_)).trans
    (Finset.sum_congr rfl fun m _ ↦ ?_)
  · exact Finset.mem_image.mpr
      ⟨⟨m, (MvPolynomial.le_totalDegree hm).trans (totalDegree_thetaPoly_le Θ)⟩,
        Finset.mem_univ _, rfl⟩
  · rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  · rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]

theorem inner_quadFeatureVec_right {N : ℕ} {n : Fin N → ℕ} (θ : QuadCoeffSpace N n)
    (x : StrategyProfile N n) :
    inner ℝ θ (quadFeatureVec x) = thetaEval (symmMatOfQuadCoeffs θ) x := by
  conv_lhs => rw [← quadCoeffsOfSymm_symmMatOfQuadCoeffs θ]
  exact inner_quadCoeffsOfSymm_quadFeatureVec (symmMatOfQuadCoeffs θ) x

theorem inner_quadFeatureVec_left {N : ℕ} {n : Fin N → ℕ} (x : StrategyProfile N n)
    (θ : QuadCoeffSpace N n) :
    inner ℝ (quadFeatureVec x) θ = thetaEval (symmMatOfQuadCoeffs θ) x := by
  rw [real_inner_comm, inner_quadFeatureVec_right]

/-- The set of `θ ∈ QuadCoeffSpace N n` with `(symmMatOfQuadCoeffs θ).PosDef` is open. -/
theorem isOpen_posDef_quadCoeffSpace {N : ℕ} {n : Fin N → ℕ} :
    IsOpen {θ : QuadCoeffSpace N n | (symmMatOfQuadCoeffs θ).PosDef} := by
  have heq : {θ : QuadCoeffSpace N n | (symmMatOfQuadCoeffs θ).PosDef} =
      (quadCoeffsLinearEquiv N n).symm ⁻¹'
        interior (ProperCone.psdCone (AugStrategyIdx N n) :
          Set (Matrix.SymmFrobenius (AugStrategyIdx N n))) := by
    ext θ; simp [ProperCone.mem_interior_psdCone_iff]
  exact heq ▸ isOpen_interior.preimage (quadCoeffsLinearEquiv N n).symm.continuous

/-- The positive-definite cone in `QuadCoeffSpace N n` is nonempty. -/
theorem nonempty_posDef_quadCoeffSpace {N : ℕ} {n : Fin N → ℕ} :
    {θ : QuadCoeffSpace N n | (symmMatOfQuadCoeffs θ).PosDef}.Nonempty := by
  refine ⟨quadCoeffsOfSymm (1 : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ), ?_⟩
  change (symmMatOfQuadCoeffs (quadCoeffsOfSymm 1)).PosDef
  rw [symmMatOfQuadCoeffs_quadCoeffsOfSymm Matrix.isSymm_one]
  exact Matrix.PosDef.one

/-- The positive-definite cone in `QuadCoeffSpace N n` has strictly positive Lebesgue volume. -/
theorem volume_posDef_quadCoeffSpace_pos {N : ℕ} {n : Fin N → ℕ} :
    0 < MeasureTheory.volume {θ : QuadCoeffSpace N n | (symmMatOfQuadCoeffs θ).PosDef} :=
  isOpen_posDef_quadCoeffSpace.measure_pos MeasureTheory.volume nonempty_posDef_quadCoeffSpace

/-! ### Coercivity, compact sublevel sets, and existence of minimizers for `Θ.PosDef` -/

/-- Every positive-definite `Θ` satisfies `thetaEval Θ x ≥ c * (1 + ‖x‖²)` for some `c > 0`. -/
theorem exists_pos_lower_bound_thetaEval_of_posDef {N : ℕ} {n : Fin N → ℕ}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) :
    ∃ c > 0, ∀ x : StrategyProfile N n,
      c * (1 + ∑ idx : StrategyIdx N n, (flatStrategy x idx) ^ 2) ≤ thetaEval Θ x := by
  let E := EuclideanSpace ℝ (AugStrategyIdx N n)
  let S : Set E := Metric.sphere (0 : E) 1
  let q : E → ℝ := fun v ↦ v.ofLp ⬝ᵥ (Θ *ᵥ v.ofLp)
  have hq_cont : Continuous q := by
    have heq : q = fun v : E ↦ ∑ a, ∑ b, Θ a b * v.ofLp a * v.ofLp b := by
      ext v; simp only [q, dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    exact continuous_sum_finset _ fun a _ ↦ continuous_sum_finset _ fun b _ ↦
      (continuous_const.mul (PiLp.continuous_apply 2 _ a)).mul (PiLp.continuous_apply 2 _ b)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hq_cont.continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [S] using hv₀_mem
    have hv₀_zero : v₀ = 0 := by ext a; exact congr_fun h0 a
    rw [hv₀_zero, norm_zero] at hv₀_norm
    exact zero_ne_one hv₀_norm
  refine ⟨q v₀, hΘ.dotProduct_mulVec_pos hv₀_ne, fun x ↦ ?_⟩
  let v : E := WithLp.toLp 2 (augStrategyVec x)
  have hnorm_pos : 0 < ‖v‖ :=
    norm_pos_iff.mpr fun hv0 ↦ augStrategyVec_ne_zero x (congr_arg WithLp.ofLp hv0)
  have hu_mem : ‖v‖⁻¹ • v ∈ S := by
    simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hmin_u : q v₀ ≤ ‖v‖⁻¹ ^ 2 * thetaEval Θ x := by
    refine (hv₀_min hu_mem).trans_eq ?_
    change (‖v‖⁻¹ • augStrategyVec x) ⬝ᵥ (Θ *ᵥ (‖v‖⁻¹ • augStrategyVec x)) = _
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]
    rfl
  have hnorm_sq : ‖v‖ ^ 2 = 1 + ∑ idx : StrategyIdx N n, (flatStrategy x idx) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_option]
    simp [v]
  calc
    q v₀ * (1 + ∑ idx : StrategyIdx N n, (flatStrategy x idx) ^ 2)
        = q v₀ * ‖v‖ ^ 2 := by rw [hnorm_sq]
    _ ≤ (‖v‖⁻¹ ^ 2 * thetaEval Θ x) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖v‖)
    _ = thetaEval Θ x := by
        rw [inv_pow, mul_comm (‖v‖ ^ 2)⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), mul_one]

/-- Every sublevel set `{x | thetaEval Θ x ≤ B}` is compact when `Θ` is positive definite. -/
theorem isCompact_thetaEval_sublevel {N : ℕ} {n : Fin N → ℕ}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) (B : ℝ) :
    IsCompact {x : StrategyProfile N n | thetaEval Θ x ≤ B} := by
  obtain ⟨c, hc_pos, hcoer⟩ := exists_pos_lower_bound_thetaEval_of_posDef hΘ
  let M : ℝ := √(max 0 (B / c))
  let K : Set (StrategyProfile N n) :=
    Set.pi Set.univ fun i : Fin N ↦ Set.pi Set.univ fun j : Fin (n i) ↦ Set.Icc (-M) M
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hK.of_isClosed_subset
    (isClosed_le (continuous_thetaEval Θ) continuous_const) fun x hx i _ j _ ↦ ?_
  have hle_sum : (flatStrategy x ⟨i, j⟩) ^ 2 ≤
      ∑ idx : StrategyIdx N n, (flatStrategy x idx) ^ 2 :=
    Finset.single_le_sum (f := fun idx : StrategyIdx N n ↦ (flatStrategy x idx) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨i, j⟩ : StrategyIdx N n))
  have hcoord_sq : (x i j) ^ 2 ≤ 1 + ∑ idx : StrategyIdx N n, (flatStrategy x idx) ^ 2 := by
    rw [flatStrategy_apply] at hle_sum; linarith
  have h1 : c * (x i j) ^ 2 ≤ B :=
    (mul_le_mul_of_nonneg_left hcoord_sq hc_pos.le).trans ((hcoer x).trans hx)
  have hdiv : (x i j) ^ 2 ≤ max 0 (B / c) :=
    ((le_div_iff₀ hc_pos).mpr (by linarith)).trans (le_max_right 0 (B / c))
  exact abs_le.mp (Real.sqrt_sq_eq_abs (x i j) ▸ Real.sqrt_le_sqrt hdiv)

/-- Intersecting `𝒦_J` with `thetaEval Θ x ≤ B` yields a compact set when `Θ.PosDef`. -/
theorem isCompact_kktSlice_inter_thetaEval_le {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) (B : ℝ) :
    IsCompact {x ∈ G.kktSlice J | thetaEval Θ x ≤ B} :=
  (isCompact_thetaEval_sublevel hΘ B).of_isClosed_subset
    ((isClosed_kktSlice G J).inter (isClosed_le (continuous_thetaEval Θ) continuous_const))
    fun _ hx ↦ hx.2

/-- Every nonempty closed subset `S` admits a global minimizer of `thetaEval Θ` when `Θ.PosDef`. -/
theorem exists_isMinOn_thetaEval_of_isClosed {N : ℕ} {n : Fin N → ℕ}
    {S : Set (StrategyProfile N n)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} (hΘ : Θ.PosDef) :
    ∃ u ∈ S, ∀ x ∈ S, thetaEval Θ u ≤ thetaEval Θ x := by
  rcases hS_ne with ⟨x₀, hx₀⟩
  let B := thetaEval Θ x₀
  have hS'_compact : IsCompact {x ∈ S | thetaEval Θ x ≤ B} :=
    (isCompact_thetaEval_sublevel hΘ B).of_isClosed_subset
      (hS_closed.inter (isClosed_le (continuous_thetaEval Θ) continuous_const)) fun _ hx ↦ hx.2
  obtain ⟨u, hu_mem, hu_min⟩ :=
    hS'_compact.exists_isMinOn ⟨x₀, hx₀, le_rfl⟩ (continuous_thetaEval Θ).continuousOn
  refine ⟨u, hu_mem.1, fun x hx ↦ ?_⟩
  by_cases hxB : thetaEval Θ x ≤ B
  · exact hu_min ⟨hx, hxB⟩
  · exact hu_mem.2.trans (le_of_not_ge hxB)

/-! ### Polynomial representation of `𝒦_J` and `PolyOptProblem` constructors -/

/-- Stationarity polynomial `∂f_i/∂x_{i, l} - (A_{i, J_i}ᵀ λ_{i, J_i}(x))_l` on branch `J`. -/
noncomputable def QuasiLinearGNEP.stationarityPoly {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) (i : Fin N) (l : Fin (n i)) :
    MvPolynomial (StrategyIdx N n) ℝ :=
  G.partialGradPoly i l - ∑ k : J i, MvPolynomial.C (G.matA i k.1 l) * G.pLMEPoly i (J i) k

theorem stationarityPoly_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (i : Fin N) (l : Fin (n i)) :
    G.stationarityPoly J i l =
      G.partialGradPoly i l -
        ∑ k : J i, MvPolynomial.C (G.matA i k.1 l) * G.pLMEPoly i (J i) k := by
  rfl

@[simp] theorem eval_stationarityPoly {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (i : Fin N) (l : Fin (n i)) (x : StrategyProfile N n) :
    MvPolynomial.eval (flatStrategy x) (G.stationarityPoly J i l) =
      G.partialGrad i x l - ((G.subMatA i (J i))ᵀ *ᵥ G.pLME i (J i) x) l := by
  simp [stationarityPoly_def, mulVec, dotProduct]

/-- Complementarity product polynomial `λ_{i, J_i, k}(x) · g_{i, k}(x)` for `k ∈ J_i`. -/
noncomputable def QuasiLinearGNEP.complPoly {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) (i : Fin N) (k : J i) :
    MvPolynomial (StrategyIdx N n) ℝ :=
  G.pLMEPoly i (J i) k * G.constraintPoly i k.1

theorem complPoly_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (i : Fin N) (k : J i) :
    G.complPoly J i k = G.pLMEPoly i (J i) k * G.constraintPoly i k.1 := by rfl

@[simp] theorem eval_complPoly {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (i : Fin N) (k : J i) (x : StrategyProfile N n) :
    MvPolynomial.eval (flatStrategy x) (G.complPoly J i k) =
      G.pLME i (J i) x k * G.constraintSlack i x k.1 := by
  simp [complPoly_def]

/-- Finite set of equality polynomials defining the KKT branch slice `𝒦_J`. -/
noncomputable def QuasiLinearGNEP.kktSliceEqPolys {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    Finset (MvPolynomial (StrategyIdx N n) ℝ) :=
  @Max.max (Finset _) (@Finset.instMax _ (Classical.decEq _))
    (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
      @Finset.image _ _ (Classical.decEq _) (fun l : Fin (n i) ↦ G.stationarityPoly J i l)
        Finset.univ)
    (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
      @Finset.image _ _ (Classical.decEq _) (fun k : J i ↦ G.complPoly J i k) Finset.univ)

theorem kktSliceEqPolys_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) :
    G.kktSliceEqPolys J =
      @Max.max (Finset _) (@Finset.instMax _ (Classical.decEq _))
        (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
          @Finset.image _ _ (Classical.decEq _) (fun l : Fin (n i) ↦ G.stationarityPoly J i l)
            Finset.univ)
        (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
          @Finset.image _ _ (Classical.decEq _) (fun k : J i ↦ G.complPoly J i k) Finset.univ) := by
  rfl

@[simp] theorem mem_kktSliceEqPolys_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {p : MvPolynomial (StrategyIdx N n) ℝ} :
    p ∈ G.kktSliceEqPolys J ↔
      (∃ (i : Fin N) (l : Fin (n i)), G.stationarityPoly J i l = p) ∨
        (∃ (i : Fin N) (k : J i), G.complPoly J i k = p) := by
  simp only [QuasiLinearGNEP.kktSliceEqPolys, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and]

/-- Finite set of inequality polynomials defining the KKT branch slice `𝒦_J`. -/
noncomputable def QuasiLinearGNEP.kktSliceIneqPolys {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m) :
    Finset (MvPolynomial (StrategyIdx N n) ℝ) :=
  @Max.max (Finset _) (@Finset.instMax _ (Classical.decEq _))
    (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
      @Finset.image _ _ (Classical.decEq _) (fun k : Fin (m i) ↦ G.constraintPoly i k)
        Finset.univ)
    (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
      @Finset.image _ _ (Classical.decEq _) (fun k : J i ↦ G.pLMEPoly i (J i) k) Finset.univ)

theorem kktSliceIneqPolys_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) :
    G.kktSliceIneqPolys J =
      @Max.max (Finset _) (@Finset.instMax _ (Classical.decEq _))
        (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
          @Finset.image _ _ (Classical.decEq _) (fun k : Fin (m i) ↦ G.constraintPoly i k)
            Finset.univ)
        (@Finset.biUnion _ _ (Classical.decEq _) Finset.univ fun i : Fin N ↦
          @Finset.image _ _ (Classical.decEq _) (fun k : J i ↦ G.pLMEPoly i (J i) k)
            Finset.univ) := by
  rfl

@[simp] theorem mem_kktSliceIneqPolys_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {q : MvPolynomial (StrategyIdx N n) ℝ} :
    q ∈ G.kktSliceIneqPolys J ↔
      (∃ (i : Fin N) (k : Fin (m i)), G.constraintPoly i k = q) ∨
        (∃ (i : Fin N) (k : J i), G.pLMEPoly i (J i) k = q) := by
  simp only [QuasiLinearGNEP.kktSliceIneqPolys, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and]

/-- Semialgebraic characterization of `𝒦_J` by polynomial equalities and inequalities. -/
theorem mem_kktSlice_iff_eval_kktSlicePolys {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m} {x : StrategyProfile N n} :
    x ∈ G.kktSlice J ↔
      (∀ p ∈ G.kktSliceEqPolys J, MvPolynomial.eval (flatStrategy x) p = 0) ∧
        (∀ q ∈ G.kktSliceIneqPolys J, 0 ≤ MvPolynomial.eval (flatStrategy x) q) := by
  rw [mem_kktSlice_iff, mem_feasibleSet_iff_constraintSlack_nonneg]
  constructor
  · rintro ⟨hfeas, hkkt⟩
    refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · rcases mem_kktSliceEqPolys_iff.mp hp with ⟨i, l, rfl⟩ | ⟨i, k, rfl⟩
      · simp [(isPlayerPLMEKKTAt_def G i (J i) x).mp (hkkt i) |>.1]
      · rcases (isPlayerPLMEKKTAt_def G i (J i) x).mp (hkkt i) with ⟨-, hp_nn, hs_nn, hperp⟩
        simpa [subConstraintSlack_apply] using
          (isVecPerp_iff_forall_mul_eq_zero hp_nn hs_nn).mp hperp k
    · rcases mem_kktSliceIneqPolys_iff.mp hq with ⟨i, k, rfl⟩ | ⟨i, k, rfl⟩
      · simpa using hfeas i k
      · simpa using ((isPlayerPLMEKKTAt_def G i (J i) x).mp (hkkt i)).2.1 k
  · rintro ⟨heq, hineq⟩
    have hfeas : ∀ i, 0 ≤ G.constraintSlack i x := fun i k ↦ by
      simpa using hineq (G.constraintPoly i k) (mem_kktSliceIneqPolys_iff.mpr (Or.inl ⟨i, k, rfl⟩))
    refine ⟨hfeas, fun i ↦ (isPlayerPLMEKKTAt_def G i (J i) x).mpr ?_⟩
    have hp_nn : 0 ≤ G.pLME i (J i) x := fun k ↦ by
      simpa using
        hineq (G.pLMEPoly i (J i) k) (mem_kktSliceIneqPolys_iff.mpr (Or.inr ⟨i, k, rfl⟩))
    have hs_nn : 0 ≤ G.subConstraintSlack i (J i) x :=
      subConstraintSlack_nonneg_of_mem_playerFeasibleSet
        (self_mem_playerFeasibleSet_iff.mpr (hfeas i)) (J i)
    refine ⟨funext fun l ↦ ?_, hp_nn, hs_nn,
      (isVecPerp_iff_forall_mul_eq_zero hp_nn hs_nn).mpr fun k ↦ ?_⟩
    · have h :=
        heq (G.stationarityPoly J i l) (mem_kktSliceEqPolys_iff.mpr (Or.inl ⟨i, l, rfl⟩))
      rwa [eval_stationarityPoly, sub_eq_zero] at h
    · simpa [subConstraintSlack_apply] using
        heq (G.complPoly J i k) (mem_kktSliceEqPolys_iff.mpr (Or.inr ⟨i, k, rfl⟩))

theorem unflatStrategy_mem_kktSlice_iff_eval_kktSlicePolys {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m} {z : StrategyIdx N n → ℝ} :
    unflatStrategy z ∈ G.kktSlice J ↔
      (∀ p ∈ G.kktSliceEqPolys J, MvPolynomial.eval z p = 0) ∧
        (∀ q ∈ G.kktSliceIneqPolys J, 0 ≤ MvPolynomial.eval z q) := by
  rw [mem_kktSlice_iff_eval_kktSlicePolys, flatStrategy_unflatStrategy]

/-- Constrained polynomial optimization problem (POP)
`min { f(z) : p(z) = 0 (p ∈ Φ), q(z) ≥ 0 (q ∈ Ψ) }` over `σ → ℝ`. -/
@[ext]
structure PolyOptProblem (σ : Type*) where
  /-- Objective polynomial `f`. -/
  obj : MvPolynomial σ ℝ
  /-- Finite set `Φ` of equality constraint polynomials. -/
  eqPolys : Finset (MvPolynomial σ ℝ)
  /-- Finite set `Ψ` of inequality constraint polynomials. -/
  ineqPolys : Finset (MvPolynomial σ ℝ)

namespace PolyOptProblem

/-- Real zero locus `Z(Φ) = {z : ∀ p ∈ Φ, p(z) = 0}` of the equality constraints. -/
def zeroLocus {σ : Type*} (P : PolyOptProblem σ) : Set (σ → ℝ) :=
  {z | ∀ p ∈ P.eqPolys, MvPolynomial.eval z p = 0}

theorem zeroLocus_def {σ : Type*} (P : PolyOptProblem σ) :
    P.zeroLocus = {z | ∀ p ∈ P.eqPolys, MvPolynomial.eval z p = 0} := by rfl

@[simp] theorem mem_zeroLocus_iff {σ : Type*} {P : PolyOptProblem σ} {z : σ → ℝ} :
    z ∈ P.zeroLocus ↔ ∀ p ∈ P.eqPolys, MvPolynomial.eval z p = 0 := by rfl

/-- Basic closed semialgebraic set `S(Ψ) = {z : ∀ q ∈ Ψ, q(z) ≥ 0}` of the inequality constraints.
-/
def semiAlgSet {σ : Type*} (P : PolyOptProblem σ) : Set (σ → ℝ) :=
  {z | ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval z q}

theorem semiAlgSet_def {σ : Type*} (P : PolyOptProblem σ) :
    P.semiAlgSet = {z | ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval z q} := by rfl

@[simp] theorem mem_semiAlgSet_iff {σ : Type*} {P : PolyOptProblem σ} {z : σ → ℝ} :
    z ∈ P.semiAlgSet ↔ ∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval z q := by rfl

/-- Feasible set `Z(Φ) ∩ S(Ψ)` of a polynomial optimization problem. -/
def feasibleSet {σ : Type*} (P : PolyOptProblem σ) : Set (σ → ℝ) :=
  {z | (∀ p ∈ P.eqPolys, MvPolynomial.eval z p = 0) ∧
    (∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval z q)}

theorem feasibleSet_def {σ : Type*} (P : PolyOptProblem σ) :
    P.feasibleSet =
      {z | (∀ p ∈ P.eqPolys, MvPolynomial.eval z p = 0) ∧
        (∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval z q)} := by rfl

@[simp] theorem mem_feasibleSet_iff {σ : Type*} {P : PolyOptProblem σ} {z : σ → ℝ} :
    z ∈ P.feasibleSet ↔
      (∀ p ∈ P.eqPolys, MvPolynomial.eval z p = 0) ∧
        (∀ q ∈ P.ineqPolys, 0 ≤ MvPolynomial.eval z q) := by rfl

theorem feasibleSet_eq_inter {σ : Type*} (P : PolyOptProblem σ) :
    P.feasibleSet = P.zeroLocus ∩ P.semiAlgSet := by rfl

/-- Optimal value `f_min = inf_{z ∈ feasibleSet} f(z)` of a polynomial optimization problem. -/
noncomputable def optVal {σ : Type*} (P : PolyOptProblem σ) : ℝ :=
  sInf ((fun z ↦ MvPolynomial.eval z P.obj) '' P.feasibleSet)

theorem optVal_def {σ : Type*} (P : PolyOptProblem σ) :
    P.optVal = sInf ((fun z ↦ MvPolynomial.eval z P.obj) '' P.feasibleSet) := by rfl

/-- Global minimizer predicate for a polynomial optimization problem `P`. -/
def IsMinimizer {σ : Type*} (P : PolyOptProblem σ) (z : σ → ℝ) : Prop :=
  z ∈ P.feasibleSet ∧ ∀ w ∈ P.feasibleSet, MvPolynomial.eval z P.obj ≤ MvPolynomial.eval w P.obj

theorem isMinimizer_def {σ : Type*} (P : PolyOptProblem σ) (z : σ → ℝ) :
    P.IsMinimizer z =
      (z ∈ P.feasibleSet ∧
        ∀ w ∈ P.feasibleSet, MvPolynomial.eval z P.obj ≤ MvPolynomial.eval w P.obj) := by rfl

@[simp] theorem isMinimizer_iff {σ : Type*} {P : PolyOptProblem σ} {z : σ → ℝ} :
    P.IsMinimizer z ↔
      z ∈ P.feasibleSet ∧
        ∀ w ∈ P.feasibleSet, MvPolynomial.eval z P.obj ≤ MvPolynomial.eval w P.obj := by rfl

theorem IsMinimizer.eval_eq_optVal {σ : Type*} {P : PolyOptProblem σ} {z : σ → ℝ}
    (hz : P.IsMinimizer z) : MvPolynomial.eval z P.obj = P.optVal := by
  rw [optVal_def]
  have hleast : IsLeast ((fun w ↦ MvPolynomial.eval w P.obj) '' P.feasibleSet)
      (MvPolynomial.eval z P.obj) :=
    ⟨⟨z, hz.1, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hz.2 w hw⟩
  exact hleast.csInf_eq.symm

end PolyOptProblem

/-- Initial KKT-finding POP `min { θ_Θ(x) : x ∈ 𝒦_J }`. -/
noncomputable def QuasiLinearGNEP.firstKKTPOP {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    PolyOptProblem (StrategyIdx N n) where
  obj := thetaPoly Θ
  eqPolys := G.kktSliceEqPolys J
  ineqPolys := G.kktSliceIneqPolys J

theorem firstKKTPOP_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    G.firstKKTPOP J Θ = ⟨thetaPoly Θ, G.kktSliceEqPolys J, G.kktSliceIneqPolys J⟩ := by rfl

@[simp] theorem obj_firstKKTPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    (G.firstKKTPOP J Θ).obj = thetaPoly Θ := by rfl

@[simp] theorem eqPolys_firstKKTPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    (G.firstKKTPOP J Θ).eqPolys = G.kktSliceEqPolys J := by rfl

@[simp] theorem ineqPolys_firstKKTPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ) :
    (G.firstKKTPOP J Θ).ineqPolys = G.kktSliceIneqPolys J := by rfl

theorem mem_feasibleSet_firstKKTPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ} {z : StrategyIdx N n → ℝ} :
    z ∈ (G.firstKKTPOP J Θ).feasibleSet ↔ unflatStrategy z ∈ G.kktSlice J := by
  rw [PolyOptProblem.mem_feasibleSet_iff, eqPolys_firstKKTPOP, ineqPolys_firstKKTPOP,
    ← unflatStrategy_mem_kktSlice_iff_eval_kktSlicePolys]

/-- Branching minimization POP `min { θ_Θ(x) : x ∈ 𝒦_J, θ_Θ(x) ≥ θ_Θ(u^{(j)}) + δ }`. -/
noncomputable def QuasiLinearGNEP.branchMinPOP {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    PolyOptProblem (StrategyIdx N n) where
  obj := thetaPoly Θ
  eqPolys := G.kktSliceEqPolys J
  ineqPolys := by
    classical
    exact insert (thetaPoly Θ - MvPolynomial.C (thetaEval Θ uj + δ)) (G.kktSliceIneqPolys J)

@[simp] theorem obj_branchMinPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    (G.branchMinPOP J Θ uj δ).obj = thetaPoly Θ := by rfl

@[simp] theorem eqPolys_branchMinPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    (G.branchMinPOP J Θ uj δ).eqPolys = G.kktSliceEqPolys J := by rfl

@[simp] theorem mem_ineqPolys_branchMinPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {uj : StrategyProfile N n} {δ : ℝ} {q : MvPolynomial (StrategyIdx N n) ℝ} :
    q ∈ (G.branchMinPOP J Θ uj δ).ineqPolys ↔
      q = thetaPoly Θ - MvPolynomial.C (thetaEval Θ uj + δ) ∨ q ∈ G.kktSliceIneqPolys J := by
  simp [QuasiLinearGNEP.branchMinPOP]

theorem mem_feasibleSet_branchMinPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {uj : StrategyProfile N n} {δ : ℝ} {z : StrategyIdx N n → ℝ} :
    z ∈ (G.branchMinPOP J Θ uj δ).feasibleSet ↔
      unflatStrategy z ∈ G.kktSlice J ∧ thetaEval Θ uj + δ ≤ thetaEval Θ (unflatStrategy z) := by
  rw [PolyOptProblem.mem_feasibleSet_iff, unflatStrategy_mem_kktSlice_iff_eval_kktSlicePolys]
  simp only [eqPolys_branchMinPOP, mem_ineqPolys_branchMinPOP_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    have hθ := hineq _ (Or.inl rfl)
    rw [map_sub, eval_thetaPoly_flat, MvPolynomial.eval_C, sub_nonneg] at hθ
    exact ⟨⟨heq, fun q hq ↦ hineq q (Or.inr hq)⟩, hθ⟩
  · rintro ⟨⟨heq, hineq⟩, hθ⟩
    refine ⟨heq, ?_⟩
    rintro q (rfl | hq)
    · rwa [map_sub, eval_thetaPoly_flat, MvPolynomial.eval_C, sub_nonneg]
    · exact hineq q hq

/-- Step-size certification POP encoding `max { θ_Θ(x) : x ∈ 𝒦_J, θ_Θ(x) ≤ θ_Θ(u^{(j)}) + δ }`
in standard minimization form via objective `-θ_Θ(x)`. -/
noncomputable def QuasiLinearGNEP.branchMaxPOP {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (J : LabelTuple N m)
    (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    PolyOptProblem (StrategyIdx N n) where
  obj := -thetaPoly Θ
  eqPolys := G.kktSliceEqPolys J
  ineqPolys := by
    classical
    exact insert (MvPolynomial.C (thetaEval Θ uj + δ) - thetaPoly Θ) (G.kktSliceIneqPolys J)

@[simp] theorem obj_branchMaxPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    (G.branchMaxPOP J Θ uj δ).obj = -thetaPoly Θ := by rfl

@[simp] theorem eqPolys_branchMaxPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (J : LabelTuple N m) (Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ)
    (uj : StrategyProfile N n) (δ : ℝ) :
    (G.branchMaxPOP J Θ uj δ).eqPolys = G.kktSliceEqPolys J := by rfl

@[simp] theorem mem_ineqPolys_branchMaxPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {uj : StrategyProfile N n} {δ : ℝ} {q : MvPolynomial (StrategyIdx N n) ℝ} :
    q ∈ (G.branchMaxPOP J Θ uj δ).ineqPolys ↔
      q = MvPolynomial.C (thetaEval Θ uj + δ) - thetaPoly Θ ∨ q ∈ G.kktSliceIneqPolys J := by
  simp [QuasiLinearGNEP.branchMaxPOP]

theorem mem_feasibleSet_branchMaxPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {J : LabelTuple N m}
    {Θ : Matrix (AugStrategyIdx N n) (AugStrategyIdx N n) ℝ}
    {uj : StrategyProfile N n} {δ : ℝ} {z : StrategyIdx N n → ℝ} :
    z ∈ (G.branchMaxPOP J Θ uj δ).feasibleSet ↔
      unflatStrategy z ∈ G.kktSlice J ∧ thetaEval Θ (unflatStrategy z) ≤ thetaEval Θ uj + δ := by
  rw [PolyOptProblem.mem_feasibleSet_iff, unflatStrategy_mem_kktSlice_iff_eval_kktSlicePolys]
  simp only [eqPolys_branchMaxPOP, mem_ineqPolys_branchMaxPOP_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    have hθ := hineq _ (Or.inl rfl)
    rw [map_sub, MvPolynomial.eval_C, eval_thetaPoly_flat, sub_nonneg] at hθ
    exact ⟨⟨heq, fun q hq ↦ hineq q (Or.inr hq)⟩, hθ⟩
  · rintro ⟨⟨heq, hineq⟩, hθ⟩
    refine ⟨heq, ?_⟩
    rintro q (rfl | hq)
    · rwa [map_sub, MvPolynomial.eval_C, eval_thetaPoly_flat, sub_nonneg]
    · exact hineq q hq

/-- Specialization `ℝ`-algebra homomorphism substituting rival strategies `u_{-i}` into a joint
polynomial to yield a polynomial in player `i`'s own variables `Fin (n i)`. -/
noncomputable def playerPolyHom {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (u : StrategyProfile N n) :
    MvPolynomial (StrategyIdx N n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n i)) ℝ :=
  MvPolynomial.aeval fun ⟨k, l⟩ ↦
    if h : k = i then MvPolynomial.X (h ▸ l) else MvPolynomial.C (u k l)

theorem playerPolyHom_def {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (u : StrategyProfile N n) :
    playerPolyHom i u =
      MvPolynomial.aeval fun ⟨k, l⟩ ↦
        if h : k = i then MvPolynomial.X (h ▸ l) else MvPolynomial.C (u k l) := by rfl

@[simp] theorem eval_playerPolyHom {N : ℕ} {n : Fin N → ℕ} (i : Fin N) (u : StrategyProfile N n)
    (xi : Fin (n i) → ℝ) (p : MvPolynomial (StrategyIdx N n) ℝ) :
    MvPolynomial.eval xi (playerPolyHom i u p) =
      MvPolynomial.eval (flatStrategy (Function.update u i xi)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [playerPolyHom_def]
  | add q r hq hr => simp [map_add, hq, hr]
  | mul_X q idx hq =>
    rcases idx with ⟨k, l⟩
    have hX : MvPolynomial.eval xi (playerPolyHom i u (MvPolynomial.X ⟨k, l⟩)) =
        MvPolynomial.eval (flatStrategy (Function.update u i xi)) (MvPolynomial.X ⟨k, l⟩) := by
      rw [playerPolyHom_def, MvPolynomial.aeval_X]
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    rw [map_mul, map_mul, map_mul, hq, hX]

/-- Linear polynomial `(A_i ξ - b_i(u_{-i}))_k` in player `i`'s own variables `Fin (n i)`. -/
noncomputable def QuasiLinearGNEP.playerConstraintPoly {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (u : StrategyProfile N n) (k : Fin (m i)) :
    MvPolynomial (Fin (n i)) ℝ :=
  (∑ j : Fin (n i), MvPolynomial.C (G.matA i k j) * MvPolynomial.X j) -
    MvPolynomial.C (G.evalRhsB i u k)

theorem playerConstraintPoly_def {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) (k : Fin (m i)) :
    G.playerConstraintPoly i u k =
      (∑ j : Fin (n i), MvPolynomial.C (G.matA i k j) * MvPolynomial.X j) -
        MvPolynomial.C (G.evalRhsB i u k) := by rfl

@[simp] theorem eval_playerConstraintPoly {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) (k : Fin (m i)) (xi : Fin (n i) → ℝ) :
    MvPolynomial.eval xi (G.playerConstraintPoly i u k) = (G.matA i *ᵥ xi - G.evalRhsB i u) k := by
  simp [playerConstraintPoly_def, mulVec, dotProduct]

/-- Player `i`'s GNE verification POP `min { f_i(ξ, u_{-i}) - f_i(u) : ξ ∈ X_i(u_{-i}) }`. -/
noncomputable def QuasiLinearGNEP.verifyGNEPOP {N : ℕ} {n m : Fin N → ℕ}
    (G : QuasiLinearGNEP N n m) (i : Fin N) (u : StrategyProfile N n) :
    PolyOptProblem (Fin (n i)) where
  obj := playerPolyHom i u (G.obj i) - MvPolynomial.C (G.evalObj i u)
  eqPolys := ∅
  ineqPolys := by
    classical
    exact Finset.univ.image fun k : Fin (m i) ↦ G.playerConstraintPoly i u k

@[simp] theorem obj_verifyGNEPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) :
    (G.verifyGNEPOP i u).obj = playerPolyHom i u (G.obj i) - MvPolynomial.C (G.evalObj i u) := by
  rfl

@[simp] theorem eqPolys_verifyGNEPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) :
    (G.verifyGNEPOP i u).eqPolys = ∅ := by rfl

@[simp] theorem mem_ineqPolys_verifyGNEPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {u : StrategyProfile N n}
    {q : MvPolynomial (Fin (n i)) ℝ} :
    q ∈ (G.verifyGNEPOP i u).ineqPolys ↔ ∃ k : Fin (m i), G.playerConstraintPoly i u k = q := by
  simp [QuasiLinearGNEP.verifyGNEPOP]

theorem eval_obj_verifyGNEPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) (xi : Fin (n i) → ℝ) :
    MvPolynomial.eval xi (G.verifyGNEPOP i u).obj = G.verifyGap i u xi := by
  simp [verifyGap_def, evalObj_def]

theorem mem_feasibleSet_verifyGNEPOP_iff {N : ℕ} {n m : Fin N → ℕ}
    {G : QuasiLinearGNEP N n m} {i : Fin N} {u : StrategyProfile N n} {xi : Fin (n i) → ℝ} :
    xi ∈ (G.verifyGNEPOP i u).feasibleSet ↔ xi ∈ G.playerFeasibleSet i u := by
  rw [PolyOptProblem.mem_feasibleSet_iff, mem_playerFeasibleSet_iff_sub_nonneg, Pi.le_def]
  simp

theorem optVal_verifyGNEPOP {N : ℕ} {n m : Fin N → ℕ} (G : QuasiLinearGNEP N n m)
    (i : Fin N) (u : StrategyProfile N n) :
    (G.verifyGNEPOP i u).optVal = G.verifyOptVal i u := by
  rw [PolyOptProblem.optVal_def, verifyOptVal_def]
  congr 1
  ext y
  simp only [Set.mem_image, mem_feasibleSet_verifyGNEPOP_iff, eval_obj_verifyGNEPOP]

end Papers.arxiv_2405_03926
