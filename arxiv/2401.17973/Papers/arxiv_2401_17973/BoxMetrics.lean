module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.IntervalArithmetic.ComplexInterval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Complex.Euclidean.Space

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real Infinity Norm, Representable Boxes, and Hausdorff Box Metrics

Formalizes the real $\infty$-norm on $\mathbb{C}^n \simeq \mathbb{R}^{2n}$, complex matrix
operator norms, representability predicates, and width/magnitude/Hausdorff box metrics from
Sections 3.2 and 3.3 of *Validated numerics for algebraic path tracking* (`arXiv:2401.17973v1`),
building directly on `NumericalAnalysis.RealInterval`, `NumericalAnalysis.ComplexRectInterval`,
and `TauCeti.complexToRealPi`.

## Main declarations

- `Papers.arxiv_2401_17973.realInfNorm`, `Papers.arxiv_2401_17973.complexMatCLM`,
  `Papers.arxiv_2401_17973.realInfMatNorm`: real $\infty$-norm on $\mathbb{C}^n$
  and induced real operator norm on $n \times n$ complex matrices.
- `Papers.arxiv_2401_17973.IsRepReal`, `Papers.arxiv_2401_17973.IsRepComplex`,
  `Papers.arxiv_2401_17973.memVecBox`, `Papers.arxiv_2401_17973.memMatBox`: representability
  and box-membership predicates.
- `Papers.arxiv_2401_17973.boxRealSet`, `Papers.arxiv_2401_17973.vecBoxWidth`,
  `Papers.arxiv_2401_17973.vecBoxNorm`, `Papers.arxiv_2401_17973.vecBoxDist`,
  `Papers.arxiv_2401_17973.vecBoxDist_eq_hausdorffDist`: box width, magnitude, and exact
  identification with `Metric.hausdorffDist`.

## Source correspondence

- `\label{eq:20}` (`path-continuation.tex:464-467`): `realInfNorm`, `realInfNorm_le_iff`,
  `realInfNorm_eq`.
- Sections 3.2--3.3 (`path-continuation.tex:404-480`): `IsRepReal`, `IsRepComplex`,
  `vecBoxWidth`, `vecBoxNorm`, `vecBoxDist`, `vecBoxDist_eq_hausdorffDist`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section RealInfNorm

/-- Real $\infty$-norm on $\mathbb{C}^n \simeq \mathbb{R}^{2n}$, defined via the
canonical isomorphism `TauCeti.complexToRealPi (Fin n) : (Fin n → ℂ) ≃L[ℝ] (Fin n ⊕ Fin n → ℝ)`. -/
@[expose]
def realInfNorm {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ‖TauCeti.complexToRealPi (Fin n) z‖

/-- Definitional expansion of `realInfNorm`. -/
theorem realInfNorm_def {n : ℕ} (z : Fin n → ℂ) :
    realInfNorm z = ‖TauCeti.complexToRealPi (Fin n) z‖ := rfl

/-- Coordinatewise characterization of `realInfNorm z ≤ c` for `0 ≤ c`. -/
theorem realInfNorm_le_iff {n : ℕ} {z : Fin n → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    realInfNorm z ≤ c ↔ ∀ i : Fin n, |(z i).re| ≤ c ∧ |(z i).im| ≤ c := by
  rw [realInfNorm_def, pi_norm_le_iff_of_nonneg hc]
  constructor
  · intro h i
    exact ⟨by simpa using h (Sum.inl i), by simpa using h (Sum.inr i)⟩
  · intro h k
    rcases k with i | i
    · simpa using (h i).1
    · simpa using (h i).2

/-- Explicit supremum formula for `realInfNorm`. -/
theorem realInfNorm_eq {n : ℕ} (z : Fin n → ℂ) :
    realInfNorm z = ((Finset.univ : Finset (Fin n)).sup fun i ↦
      max ‖(z i).re‖₊ ‖(z i).im‖₊ : ℝ≥0) := by
  rw [realInfNorm_def, Pi.norm_def]
  congr 1
  let f1 : Fin n → ℝ≥0 := fun i ↦ max ‖(z i).re‖₊ ‖(z i).im‖₊
  let f2 : Fin n ⊕ Fin n → ℝ≥0 := fun k ↦ ‖TauCeti.complexToRealPi (Fin n) z k‖₊
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · rcases k with i | i
    · have h1 : f2 (Sum.inl i) ≤ f1 i := by
        simp [f1, f2]
      exact h1.trans (Finset.le_sup (f := f1) (Finset.mem_univ i))
    · have h2 : f2 (Sum.inr i) ≤ f1 i := by
        simp [f1, f2]
      exact h2.trans (Finset.le_sup (f := f1) (Finset.mem_univ i))
  · have hl : f2 (Sum.inl i) ≤ Finset.univ.sup f2 :=
      Finset.le_sup (f := f2) (Finset.mem_univ (Sum.inl i))
    have hr : f2 (Sum.inr i) ≤ Finset.univ.sup f2 :=
      Finset.le_sup (f := f2) (Finset.mem_univ (Sum.inr i))
    simpa [f1, f2] using max_le hl hr

/-- Nonnegativity of `realInfNorm`. -/
@[simp]
theorem realInfNorm_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ realInfNorm z :=
  norm_nonneg _

/-- Zero vector has `realInfNorm` equal to `0`. -/
@[simp]
theorem realInfNorm_zero (n : ℕ) : realInfNorm (0 : Fin n → ℂ) = 0 := by
  simp [realInfNorm_def]

/-- `realInfNorm z = 0` iff `z = 0`. -/
@[simp]
theorem realInfNorm_eq_zero {n : ℕ} {z : Fin n → ℂ} : realInfNorm z = 0 ↔ z = 0 := by
  simp [realInfNorm_def]

/-- Negation preserves `realInfNorm`. -/
@[simp]
theorem realInfNorm_neg {n : ℕ} (z : Fin n → ℂ) : realInfNorm (-z) = realInfNorm z := by
  simp [realInfNorm_def]

/-- Symmetry of `realInfNorm (z - w)`. -/
theorem realInfNorm_sub_comm {n : ℕ} (z w : Fin n → ℂ) :
    realInfNorm (z - w) = realInfNorm (w - z) := by
  rw [← realInfNorm_neg (z - w), neg_sub]

/-- Triangle inequality for `realInfNorm`. -/
theorem realInfNorm_add_le {n : ℕ} (z w : Fin n → ℂ) :
    realInfNorm (z + w) ≤ realInfNorm z + realInfNorm w := by
  simpa [realInfNorm_def] using
    norm_add_le (TauCeti.complexToRealPi (Fin n) z) (TauCeti.complexToRealPi (Fin n) w)

/-- Reverse triangle inequality `realInfNorm (z - w) ≤ realInfNorm z + realInfNorm w`. -/
theorem realInfNorm_sub_le {n : ℕ} (z w : Fin n → ℂ) :
    realInfNorm (z - w) ≤ realInfNorm z + realInfNorm w := by
  simpa [sub_eq_add_neg] using realInfNorm_add_le z (-w)

/-- Real scalar homogeneity of `realInfNorm`. -/
theorem realInfNorm_smul {n : ℕ} (r : ℝ) (z : Fin n → ℂ) :
    realInfNorm (r • z) = |r| * realInfNorm z := by
  rw [realInfNorm_def, map_smul, norm_smul, Real.norm_eq_abs, realInfNorm_def]

/-- Real-part coordinate bound by `realInfNorm`. -/
theorem abs_re_le_realInfNorm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    |(z i).re| ≤ realInfNorm z :=
  ((realInfNorm_le_iff (realInfNorm_nonneg z)).mp le_rfl i).1

/-- Imaginary-part coordinate bound by `realInfNorm`. -/
theorem abs_im_le_realInfNorm {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    |(z i).im| ≤ realInfNorm z :=
  ((realInfNorm_le_iff (realInfNorm_nonneg z)).mp le_rfl i).2

/-- Real continuous linear endomorphism of `Fin n ⊕ Fin n → ℝ` induced by a complex matrix
`A : Matrix (Fin n) (Fin n) ℂ` under `TauCeti.complexToRealPi (Fin n)`. -/
def complexMatCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n ⊕ Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  (TauCeti.complexToRealPi (Fin n)).toContinuousLinearMap.comp
    (((Matrix.toLin' A).toContinuousLinearMap.restrictScalars ℝ).comp
      (TauCeti.complexToRealPi (Fin n)).symm.toContinuousLinearMap)

/-- Action of `complexMatCLM A` on `TauCeti.complexToRealPi (Fin n) z`. -/
@[simp]
theorem complexMatCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    complexMatCLM A (TauCeti.complexToRealPi (Fin n) z) =
      TauCeti.complexToRealPi (Fin n) (A *ᵥ z) := by
  simp [complexMatCLM, Matrix.toLin'_apply']

/-- Action of `complexMatCLM A` read back in `Fin n → ℂ`. -/
theorem complexToRealPi_symm_complexMatCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n ⊕ Fin n → ℝ) :
    (TauCeti.complexToRealPi (Fin n)).symm (complexMatCLM A v) =
      A *ᵥ ((TauCeti.complexToRealPi (Fin n)).symm v) := by
  simp [complexMatCLM, Matrix.toLin'_apply']

/-- `complexMatCLM 1` is the identity operator. -/
@[simp]
theorem complexMatCLM_one (n : ℕ) :
    complexMatCLM (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℝ _ := by
  ext v k
  rcases k with i | i <;> simp [complexMatCLM]

/-- `complexMatCLM` preserves matrix multiplication as operator composition. -/
theorem complexMatCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    complexMatCLM (A * B) = (complexMatCLM A).comp (complexMatCLM B) := by
  ext v
  simp [complexMatCLM, Matrix.mulVec_mulVec]

/-- `complexMatCLM` preserves zero. -/
@[simp]
theorem complexMatCLM_zero (n : ℕ) :
    complexMatCLM (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  ext v
  simp [complexMatCLM]

/-- `complexMatCLM` preserves matrix addition. -/
@[simp]
theorem complexMatCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    complexMatCLM (A + B) = complexMatCLM A + complexMatCLM B := by
  ext v
  simp [complexMatCLM]

/-- `complexMatCLM` preserves matrix subtraction. -/
@[simp]
theorem complexMatCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    complexMatCLM (A - B) = complexMatCLM A - complexMatCLM B := by
  ext v
  simp [complexMatCLM]

/-- `complexMatCLM` preserves real scalar multiplication. -/
@[simp]
theorem complexMatCLM_smul {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    complexMatCLM (r • A) = r • complexMatCLM A := by
  ext v
  simp [complexMatCLM, Matrix.smul_mulVec]

/-- Real operator norm induced by the real $\infty$-norm on $\mathbb{C}^n$. -/
@[expose]
def realInfMatNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖complexMatCLM A‖

/-- Definitional expansion of `realInfMatNorm`. -/
theorem realInfMatNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    realInfMatNorm A = ‖complexMatCLM A‖ := rfl

/-- Nonnegativity of `realInfMatNorm`. -/
@[simp]
theorem realInfMatNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ realInfMatNorm A := norm_nonneg _

/-- Submultiplicativity of `realInfMatNorm`. -/
theorem realInfMatNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    realInfMatNorm (A * B) ≤ realInfMatNorm A * realInfMatNorm B := by
  rw [realInfMatNorm_def, complexMatCLM_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Continuity of `complexMatCLM` from `Matrix (Fin n) (Fin n) ℂ`. -/
theorem continuous_complexMatCLM (n : ℕ) :
    Continuous (complexMatCLM (n := n)) := by
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ]
      ((Fin n ⊕ Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin n → ℝ)) :=
    { toFun := complexMatCLM
      map_add' := complexMatCLM_add
      map_smul' := fun r A ↦ complexMatCLM_smul r A }
  exact L.continuous_of_finiteDimensional

/-- Continuity of `realInfMatNorm`. -/
theorem continuous_realInfMatNorm (n : ℕ) : Continuous (realInfMatNorm (n := n)) :=
  continuous_norm.comp (continuous_complexMatCLM n)

/-- Invertibility of `complexMatCLM A` is equivalent to `IsUnit A.det` (`A.det ≠ 0`). -/
theorem complexMatCLM_isInvertible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (complexMatCLM A).IsInvertible ↔ IsUnit A.det := by
  constructor
  · rintro ⟨e, he⟩
    have hbij : Function.Bijective (Matrix.toLin' A) := by
      have he_eq : ∀ v, (TauCeti.complexToRealPi (Fin n)).symm
          (e (TauCeti.complexToRealPi (Fin n) v)) = A *ᵥ v := by
        intro v
        have h1 := congrArg (fun (L : (Fin n ⊕ Fin n → ℝ) →L[ℝ] _) ↦
          (TauCeti.complexToRealPi (Fin n)).symm (L (TauCeti.complexToRealPi (Fin n) v))) he
        simpa using h1
      let F : (Fin n → ℂ) ≃ (Fin n → ℂ) :=
        (TauCeti.complexToRealPi (Fin n)).toEquiv.trans
          (e.toEquiv.trans (TauCeti.complexToRealPi (Fin n)).symm.toEquiv)
      have hfun : (Matrix.toLin' A : (Fin n → ℂ) → (Fin n → ℂ)) = F := by
        ext v i
        exact congrFun (he_eq v).symm i
      rw [hfun]
      exact F.bijective
    let eLin : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' A) hbij
    let B : Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toMatrix' (eLin.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    have hAB : A * B = 1 := by
      ext i j
      have hcol : (A * B) *ᵥ Pi.single j (1 : ℂ) = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec]
        have hBcol : B *ᵥ Pi.single j (1 : ℂ) = eLin.symm (Pi.single j 1) := by
          change Matrix.toLin' B (Pi.single j 1) = eLin.symm (Pi.single j 1)
          rw [show B = LinearMap.toMatrix' (eLin.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) from rfl,
            Matrix.toLin'_toMatrix']
          rfl
        rw [hBcol]
        exact eLin.apply_symm_apply (Pi.single j 1)
      have hi := congrFun hcol i
      simpa [Matrix.mulVec_single, mul_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hi
    have hdet_mul : A.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul)
  · intro hdet
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := complexMatCLM A⁻¹) ?_ ?_
    · rw [← complexMatCLM_mul, Matrix.mul_nonsing_inv A hdet, complexMatCLM_one]
    · rw [← complexMatCLM_mul, Matrix.nonsing_inv_mul A hdet, complexMatCLM_one]

/-- Inverse of `complexMatCLM A` when `IsUnit A.det`. -/
theorem complexMatCLM_inverse {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hdet : IsUnit A.det) :
    (complexMatCLM A).inverse = complexMatCLM A⁻¹ :=
  ContinuousLinearMap.inverse_eq
    (by rw [← complexMatCLM_mul, Matrix.mul_nonsing_inv A hdet, complexMatCLM_one])
    (by rw [← complexMatCLM_mul, Matrix.nonsing_inv_mul A hdet, complexMatCLM_one])

/-- Matrix-vector action bound in `realInfNorm`. -/
theorem realInfNorm_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    realInfNorm (A *ᵥ z) ≤ realInfMatNorm A * realInfNorm z := by
  rw [realInfNorm_def, ← complexMatCLM_apply]
  exact (complexMatCLM A).le_opNorm (TauCeti.complexToRealPi (Fin n) z)

/-- Explicit row-sum bound on `realInfMatNorm A` in terms of entry magnitudes. -/
theorem realInfMatNorm_le_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    realInfMatNorm A ≤ ∑ i : Fin n, ∑ j : Fin n, (|(A i j).re| + |(A i j).im|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity) fun v ↦ ?_
  let z := (TauCeti.complexToRealPi (Fin n)).symm v
  have hz : TauCeti.complexToRealPi (Fin n) z = v :=
    (TauCeti.complexToRealPi (Fin n)).apply_symm_apply v
  rw [← hz, complexMatCLM_apply, ← realInfNorm_def, ← realInfNorm_def]
  rw [realInfNorm_le_iff (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by positivity) (realInfNorm_nonneg z))]
  intro i
  have hre : (A *ᵥ z) i = ∑ j : Fin n, A i j * z j := rfl
  have h1 : |((A *ᵥ z) i).re| ≤ ∑ j : Fin n, (|(A i j).re| + |(A i j).im|) * realInfNorm z := by
    rw [hre, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Complex.mul_re]
    have hjre := abs_re_le_realInfNorm z j
    have hjim := abs_im_le_realInfNorm z j
    calc
      |(A i j).re * (z j).re - (A i j).im * (z j).im|
        ≤ |(A i j).re * (z j).re| + |(A i j).im * (z j).im| := abs_sub _ _
      _ = |(A i j).re| * |(z j).re| + |(A i j).im| * |(z j).im| := by simp [abs_mul]
      _ ≤ |(A i j).re| * realInfNorm z + |(A i j).im| * realInfNorm z := by gcongr
      _ = (|(A i j).re| + |(A i j).im|) * realInfNorm z := by ring
  have h2 : |((A *ᵥ z) i).im| ≤ ∑ j : Fin n, (|(A i j).re| + |(A i j).im|) * realInfNorm z := by
    rw [hre, Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Complex.mul_im]
    have hjre := abs_re_le_realInfNorm z j
    have hjim := abs_im_le_realInfNorm z j
    calc
      |(A i j).re * (z j).im + (A i j).im * (z j).re|
        ≤ |(A i j).re * (z j).im| + |(A i j).im * (z j).re| := abs_add_le _ _
      _ = |(A i j).re| * |(z j).im| + |(A i j).im| * |(z j).re| := by simp [abs_mul]
      _ ≤ |(A i j).re| * realInfNorm z + |(A i j).im| * realInfNorm z := by gcongr
      _ = (|(A i j).re| + |(A i j).im|) * realInfNorm z := by ring
  have hle_sum : ∑ j : Fin n, (|(A i j).re| + |(A i j).im|) * realInfNorm z ≤
      (∑ k : Fin n, ∑ j : Fin n, (|(A k j).re| + |(A k j).im|)) * realInfNorm z := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (realInfNorm_nonneg z)
    exact Finset.single_le_sum (f := fun k ↦ ∑ j : Fin n, (|(A k j).re| + |(A k j).im|))
      (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (Finset.mem_univ i)
  exact ⟨h1.trans hle_sum, h2.trans hle_sum⟩

end RealInfNorm

section RepresentableAndBoxMetrics

/-- Representability predicate for a real closed interval `[I.lo, I.hi]` relative to `F ⊆ ℝ`. -/
@[expose]
def IsRepReal (F : Set ℝ) (I : RealInterval) : Prop :=
  I.lo ∈ F ∧ I.hi ∈ F

/-- Definitional expansion of `IsRepReal`. -/
theorem IsRepReal_def (F : Set ℝ) (I : RealInterval) :
    IsRepReal F I ↔ I.lo ∈ F ∧ I.hi ∈ F := Iff.rfl

/-- Representability predicate for a complex rectangle `Z` relative to `F ⊆ ℝ`. -/
@[expose]
def IsRepComplex (F : Set ℝ) (Z : ComplexRectInterval) : Prop :=
  IsRepReal F Z.re ∧ IsRepReal F Z.im

/-- Definitional expansion of `IsRepComplex`. -/
theorem IsRepComplex_def (F : Set ℝ) (Z : ComplexRectInterval) :
    IsRepComplex F Z ↔ IsRepReal F Z.re ∧ IsRepReal F Z.im := Iff.rfl

/-- Representability predicate for a box vector `X : Fin n → ComplexRectInterval`. -/
@[expose]
def IsRepComplexVec {n : ℕ} (F : Set ℝ) (X : Fin n → ComplexRectInterval) : Prop :=
  ∀ i : Fin n, IsRepComplex F (X i)

/-- Definitional expansion of `IsRepComplexVec`. -/
theorem IsRepComplexVec_def {n : ℕ} (F : Set ℝ) (X : Fin n → ComplexRectInterval) :
    IsRepComplexVec F X ↔ ∀ i : Fin n, IsRepComplex F (X i) := Iff.rfl

/-- Representability predicate for a matrix of complex rectangles. -/
@[expose]
def IsRepComplexMat {n : ℕ} (F : Set ℝ) (M : Matrix (Fin n) (Fin n) ComplexRectInterval) : Prop :=
  ∀ i j : Fin n, IsRepComplex F (M i j)

/-- Definitional expansion of `IsRepComplexMat`. -/
theorem IsRepComplexMat_def {n : ℕ} (F : Set ℝ)
    (M : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    IsRepComplexMat F M ↔ ∀ i j : Fin n, IsRepComplex F (M i j) := Iff.rfl

/-- Representability predicate for a complex scalar `z : ℂ`. -/
@[expose]
def IsRepComplexPt (F : Set ℝ) (z : ℂ) : Prop :=
  z.re ∈ F ∧ z.im ∈ F

/-- Definitional expansion of `IsRepComplexPt`. -/
theorem IsRepComplexPt_def (F : Set ℝ) (z : ℂ) :
    IsRepComplexPt F z ↔ z.re ∈ F ∧ z.im ∈ F := Iff.rfl

/-- Representability predicate for a complex vector `z : Fin n → ℂ`. -/
@[expose]
def IsRepComplexVecPt {n : ℕ} (F : Set ℝ) (z : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, IsRepComplexPt F (z i)

/-- Definitional expansion of `IsRepComplexVecPt`. -/
theorem IsRepComplexVecPt_def {n : ℕ} (F : Set ℝ) (z : Fin n → ℂ) :
    IsRepComplexVecPt F z ↔ ∀ i : Fin n, IsRepComplexPt F (z i) := Iff.rfl

/-- Representability predicate for a complex matrix `A : Matrix (Fin n) (Fin n) ℂ`. -/
@[expose]
def IsRepComplexMatPt {n : ℕ} (F : Set ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, IsRepComplexPt F (A i j)

/-- Definitional expansion of `IsRepComplexMatPt`. -/
theorem IsRepComplexMatPt_def {n : ℕ} (F : Set ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    IsRepComplexMatPt F A ↔ ∀ i j : Fin n, IsRepComplexPt F (A i j) := Iff.rfl

/-- Membership of a vector `z : Fin n → ℂ` in a complex box vector `X`. -/
@[expose]
def memVecBox {n : ℕ} (X : Fin n → ComplexRectInterval) (z : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, (X i).mem (z i)

/-- Definitional expansion of `memVecBox`. -/
theorem memVecBox_def {n : ℕ} (X : Fin n → ComplexRectInterval) (z : Fin n → ℂ) :
    memVecBox X z ↔ ∀ i : Fin n, (X i).mem (z i) := Iff.rfl

/-- Membership of a complex matrix `A` in a complex matrix box `M`. -/
@[expose]
def memMatBox {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval)
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, (M i j).mem (A i j)

/-- Definitional expansion of `memMatBox`. -/
theorem memMatBox_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    memMatBox M A ↔ ∀ i j : Fin n, (M i j).mem (A i j) := Iff.rfl

/-- Unit complex square `[-1, 1] × [-1, 1]`. -/
@[expose]
def unitComplexBox : ComplexRectInterval :=
  ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩

/-- Unit complex box vector in `ℂ^n`, representing the closed unit ball of `realInfNorm`. -/
@[expose]
def unitVecBox (n : ℕ) : Fin n → ComplexRectInterval :=
  fun _ ↦ unitComplexBox

/-- `memVecBox (unitVecBox n) z` is equivalent to `realInfNorm z ≤ 1`. -/
theorem memVecBox_unitVecBox_iff {n : ℕ} (z : Fin n → ℂ) :
    memVecBox (unitVecBox n) z ↔ realInfNorm z ≤ 1 := by
  rw [realInfNorm_le_iff zero_le_one]
  refine forall_congr' fun i ↦ ?_
  simp only [unitVecBox, unitComplexBox, ComplexRectInterval.mem_mk,
    RealInterval.mem_unitInterval_iff_abs]

/-- `r`-scaled unit box around `x : Fin n → ℂ` is representable when `x` and `r` are. -/
theorem complexRectInterval_singleton_rep {F : Set ℝ} {z : ℂ} (hz : IsRepComplexPt F z) :
    IsRepComplex F (ComplexRectInterval.singleton z) :=
  ⟨⟨hz.1, hz.1⟩, ⟨hz.2, hz.2⟩⟩

/-- Real coordinate subset `boxRealSet X ⊆ (Fin n ⊕ Fin n → ℝ)` corresponding to `X`. -/
@[expose]
def boxRealSet {n : ℕ} (X : Fin n → ComplexRectInterval) : Set (Fin n ⊕ Fin n → ℝ) :=
  {v | ∀ i : Fin n, (X i).re.mem (v (Sum.inl i)) ∧ (X i).im.mem (v (Sum.inr i))}

/-- Equivalence between `TauCeti.complexToRealPi (Fin n) z ∈ boxRealSet X` and `memVecBox X z`. -/
@[simp]
theorem complexToRealPi_mem_boxRealSet_iff {n : ℕ} (X : Fin n → ComplexRectInterval)
    (z : Fin n → ℂ) :
    TauCeti.complexToRealPi (Fin n) z ∈ boxRealSet X ↔ memVecBox X z := by
  refine forall_congr' fun i ↦ ?_
  simp [ComplexRectInterval.mem_def]

/-- `boxRealSet X` is nonempty. -/
theorem boxRealSet_nonempty {n : ℕ} (X : Fin n → ComplexRectInterval) :
    (boxRealSet X).Nonempty := by
  refine ⟨fun k ↦ Sum.elim (fun i ↦ (X i).re.lo) (fun i ↦ (X i).im.lo) k, fun i ↦ ?_⟩
  exact ⟨(X i).re.mem_lo, (X i).im.mem_lo⟩

/-- Endpoint metric on `RealInterval`: `max |I.lo - J.lo| |I.hi - J.hi|`. -/
@[expose]
def realIntervalDist (I J : RealInterval) : ℝ :=
  max |I.lo - J.lo| |I.hi - J.hi|

/-- Definitional expansion of `realIntervalDist`. -/
theorem realIntervalDist_def (I J : RealInterval) :
    realIntervalDist I J = max |I.lo - J.lo| |I.hi - J.hi| := rfl

/-- Symmetry of `realIntervalDist`. -/
theorem realIntervalDist_comm (I J : RealInterval) :
    realIntervalDist I J = realIntervalDist J I := by
  simp [realIntervalDist, abs_sub_comm]

/-- Nonnegativity of `realIntervalDist`. -/
@[simp]
theorem realIntervalDist_nonneg (I J : RealInterval) : 0 ≤ realIntervalDist I J :=
  le_max_of_le_left (abs_nonneg _)

/-- Triangle inequality for `realIntervalDist`. -/
theorem realIntervalDist_triangle (I J K : RealInterval) :
    realIntervalDist I K ≤ realIntervalDist I J + realIntervalDist J K := by
  refine max_le ?_ ?_
  · calc
      |I.lo - K.lo| ≤ |I.lo - J.lo| + |J.lo - K.lo| := abs_sub_le _ _ _
      _ ≤ realIntervalDist I J + realIntervalDist J K :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      |I.hi - K.hi| ≤ |I.hi - J.hi| + |J.hi - K.hi| := abs_sub_le _ _ _
      _ ≤ realIntervalDist I J + realIntervalDist J K :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Width of a complex rectangular interval: `max Z.re.wid Z.im.wid`. -/
@[expose]
def complexBoxWidth (Z : ComplexRectInterval) : ℝ :=
  max Z.re.wid Z.im.wid

/-- Definitional expansion of `complexBoxWidth`. -/
theorem complexBoxWidth_def (Z : ComplexRectInterval) :
    complexBoxWidth Z = max Z.re.wid Z.im.wid := rfl

/-- Nonnegativity of `complexBoxWidth`. -/
@[simp]
theorem complexBoxWidth_nonneg (Z : ComplexRectInterval) : 0 ≤ complexBoxWidth Z :=
  le_max_of_le_left Z.re.wid_nonneg

/-- Magnitude of a complex rectangular interval: `max Z.re.abs.hi Z.im.abs.hi`. -/
@[expose]
def complexBoxNorm (Z : ComplexRectInterval) : ℝ :=
  max Z.re.abs.hi Z.im.abs.hi

/-- Definitional expansion of `complexBoxNorm`. -/
theorem complexBoxNorm_def (Z : ComplexRectInterval) :
    complexBoxNorm Z = max Z.re.abs.hi Z.im.abs.hi := rfl

/-- Nonnegativity of `complexBoxNorm`. -/
@[simp]
theorem complexBoxNorm_nonneg (Z : ComplexRectInterval) : 0 ≤ complexBoxNorm Z :=
  le_max_of_le_left (le_trans Z.re.abs_lo_nonneg Z.re.abs.le)

/-- Hausdorff distance between two complex rectangular intervals. -/
@[expose]
def complexBoxDist (Z W : ComplexRectInterval) : ℝ :=
  max (realIntervalDist Z.re W.re) (realIntervalDist Z.im W.im)

/-- Definitional expansion of `complexBoxDist`. -/
theorem complexBoxDist_def (Z W : ComplexRectInterval) :
    complexBoxDist Z W = max (realIntervalDist Z.re W.re) (realIntervalDist Z.im W.im) := rfl

/-- Symmetry of `complexBoxDist`. -/
theorem complexBoxDist_comm (Z W : ComplexRectInterval) :
    complexBoxDist Z W = complexBoxDist W Z := by
  simp [complexBoxDist, realIntervalDist_comm]

/-- Nonnegativity of `complexBoxDist`. -/
@[simp]
theorem complexBoxDist_nonneg (Z W : ComplexRectInterval) : 0 ≤ complexBoxDist Z W :=
  le_max_of_le_left (realIntervalDist_nonneg _ _)

/-- Width of a complex box vector `X : Fin n → ComplexRectInterval`. -/
@[expose]
def vecBoxWidth {n : ℕ} (X : Fin n → ComplexRectInterval) : ℝ :=
  ‖fun i : Fin n ↦ complexBoxWidth (X i)‖

/-- Definitional expansion of `vecBoxWidth`. -/
theorem vecBoxWidth_def {n : ℕ} (X : Fin n → ComplexRectInterval) :
    vecBoxWidth X = ‖fun i : Fin n ↦ complexBoxWidth (X i)‖ := rfl

/-- Magnitude `‖X‖_□` of a complex box vector `X : Fin n → ComplexRectInterval`. -/
@[expose]
def vecBoxNorm {n : ℕ} (X : Fin n → ComplexRectInterval) : ℝ :=
  ‖fun i : Fin n ↦ complexBoxNorm (X i)‖

/-- Definitional expansion of `vecBoxNorm`. -/
theorem vecBoxNorm_def {n : ℕ} (X : Fin n → ComplexRectInterval) :
    vecBoxNorm X = ‖fun i : Fin n ↦ complexBoxNorm (X i)‖ := rfl

/-- Hausdorff distance `dist(X, Y)` between complex box vectors. -/
@[expose]
def vecBoxDist {n : ℕ} (X Y : Fin n → ComplexRectInterval) : ℝ :=
  ‖fun i : Fin n ↦ complexBoxDist (X i) (Y i)‖

/-- Definitional expansion of `vecBoxDist`. -/
theorem vecBoxDist_def {n : ℕ} (X Y : Fin n → ComplexRectInterval) :
    vecBoxDist X Y = ‖fun i : Fin n ↦ complexBoxDist (X i) (Y i)‖ := rfl

/-- Nonnegativity of `vecBoxWidth`. -/
@[simp]
theorem vecBoxWidth_nonneg {n : ℕ} (X : Fin n → ComplexRectInterval) : 0 ≤ vecBoxWidth X :=
  norm_nonneg _

/-- Nonnegativity of `vecBoxNorm`. -/
@[simp]
theorem vecBoxNorm_nonneg {n : ℕ} (X : Fin n → ComplexRectInterval) : 0 ≤ vecBoxNorm X :=
  norm_nonneg _

/-- Nonnegativity of `vecBoxDist`. -/
@[simp]
theorem vecBoxDist_nonneg {n : ℕ} (X Y : Fin n → ComplexRectInterval) : 0 ≤ vecBoxDist X Y :=
  norm_nonneg _

/-- Symmetry of `vecBoxDist`. -/
theorem vecBoxDist_comm {n : ℕ} (X Y : Fin n → ComplexRectInterval) :
    vecBoxDist X Y = vecBoxDist Y X := by
  simp [vecBoxDist, complexBoxDist_comm]

/-- Coordinatewise characterization of `vecBoxWidth X ≤ c` for `0 ≤ c`. -/
theorem vecBoxWidth_le_iff {n : ℕ} {X : Fin n → ComplexRectInterval} {c : ℝ} (hc : 0 ≤ c) :
    vecBoxWidth X ≤ c ↔ ∀ i : Fin n, (X i).re.wid ≤ c ∧ (X i).im.wid ≤ c := by
  rw [vecBoxWidth, pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_of_nonneg (complexBoxWidth_nonneg (X i)), complexBoxWidth, max_le_iff]

/-- Coordinatewise characterization of `vecBoxNorm X ≤ c` for `0 ≤ c`. -/
theorem vecBoxNorm_le_iff {n : ℕ} {X : Fin n → ComplexRectInterval} {c : ℝ} (hc : 0 ≤ c) :
    vecBoxNorm X ≤ c ↔ ∀ i : Fin n, (X i).re.abs.hi ≤ c ∧ (X i).im.abs.hi ≤ c := by
  rw [vecBoxNorm, pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_of_nonneg (complexBoxNorm_nonneg (X i)), complexBoxNorm, max_le_iff]

/-- Coordinatewise characterization of `vecBoxDist X Y ≤ c` for `0 ≤ c`. -/
theorem vecBoxDist_le_iff {n : ℕ} {X Y : Fin n → ComplexRectInterval} {c : ℝ} (hc : 0 ≤ c) :
    vecBoxDist X Y ≤ c ↔ ∀ i : Fin n,
      realIntervalDist (X i).re (Y i).re ≤ c ∧ realIntervalDist (X i).im (Y i).im ≤ c := by
  rw [vecBoxDist, pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_of_nonneg (complexBoxDist_nonneg (X i) (Y i)), complexBoxDist, max_le_iff]

/-- Triangle inequality for `vecBoxDist`. -/
theorem vecBoxDist_triangle {n : ℕ} (X Y Z : Fin n → ComplexRectInterval) :
    vecBoxDist X Z ≤ vecBoxDist X Y + vecBoxDist Y Z := by
  rw [vecBoxDist_le_iff (add_nonneg (vecBoxDist_nonneg X Y) (vecBoxDist_nonneg Y Z))]
  intro i
  have hXY := (vecBoxDist_le_iff (vecBoxDist_nonneg X Y)).mp le_rfl i
  have hYZ := (vecBoxDist_le_iff (vecBoxDist_nonneg Y Z)).mp le_rfl i
  exact ⟨(realIntervalDist_triangle _ _ _).trans (add_le_add hXY.1 hYZ.1),
    (realIntervalDist_triangle _ _ _).trans (add_le_add hXY.2 hYZ.2)⟩

/-- Any two points in `X` are within `vecBoxWidth X` in `realInfNorm`. -/
theorem realInfNorm_sub_le_vecBoxWidth {n : ℕ} {X : Fin n → ComplexRectInterval}
    {z₁ z₂ : Fin n → ℂ} (hz₁ : memVecBox X z₁) (hz₂ : memVecBox X z₂) :
    realInfNorm (z₁ - z₂) ≤ vecBoxWidth X := by
  rw [realInfNorm_le_iff (vecBoxWidth_nonneg X)]
  intro i
  have hw := (vecBoxWidth_le_iff (vecBoxWidth_nonneg X)).mp le_rfl i
  have hre₁ := (hz₁ i).1
  have hre₂ := (hz₂ i).1
  have him₁ := (hz₁ i).2
  have him₂ := (hz₂ i).2
  rw [RealInterval.mem_def] at hre₁ hre₂ him₁ him₂
  simp only [RealInterval.wid_def] at hw
  simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  exact ⟨(abs_le.mpr ⟨by linarith, by linarith⟩).trans hw.1,
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans hw.2⟩

/-- Any point in `X` has `realInfNorm` bounded by `vecBoxNorm X`. -/
theorem realInfNorm_le_vecBoxNorm {n : ℕ} {X : Fin n → ComplexRectInterval}
    {z : Fin n → ℂ} (hz : memVecBox X z) :
    realInfNorm z ≤ vecBoxNorm X := by
  rw [realInfNorm_le_iff (vecBoxNorm_nonneg X)]
  intro i
  have hn := (vecBoxNorm_le_iff (vecBoxNorm_nonneg X)).mp le_rfl i
  exact ⟨(RealInterval.abs_le_of_mem (hz i).1).trans hn.1,
    (RealInterval.abs_le_of_mem (hz i).2).trans hn.2⟩

/-- `vecBoxNorm X` equals `‖z‖ + width(X)`-bounded norm from any member `z ∈ X`. -/
theorem vecBoxNorm_le_realInfNorm_add_vecBoxWidth {n : ℕ} {X : Fin n → ComplexRectInterval}
    {z : Fin n → ℂ} (hz : memVecBox X z) :
    vecBoxNorm X ≤ realInfNorm z + vecBoxWidth X := by
  rw [vecBoxNorm_le_iff (add_nonneg (realInfNorm_nonneg z) (vecBoxWidth_nonneg X))]
  intro i
  have hw := (vecBoxWidth_le_iff (vecBoxWidth_nonneg X)).mp le_rfl i
  have hre := abs_re_le_realInfNorm z i
  have him := abs_im_le_realInfNorm z i
  have hre_mem := (hz i).1
  have him_mem := (hz i).2
  rw [RealInterval.mem_def] at hre_mem him_mem
  simp only [RealInterval.wid_def] at hw
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs]
  constructor
  · exact max_le
      (abs_le.mpr ⟨by linarith [neg_le_abs (z i).re], by linarith [le_abs_self (z i).re]⟩)
      (abs_le.mpr ⟨by linarith [neg_le_abs (z i).re], by linarith [le_abs_self (z i).re]⟩)
  · exact max_le
      (abs_le.mpr ⟨by linarith [neg_le_abs (z i).im], by linarith [le_abs_self (z i).im]⟩)
      (abs_le.mpr ⟨by linarith [neg_le_abs (z i).im], by linarith [le_abs_self (z i).im]⟩)

/-- Corner attainment of `vecBoxNorm`: for any box `X`, there exists `z ∈ X` with
`realInfNorm z = vecBoxNorm X`. -/
theorem exists_memVecBox_realInfNorm_eq {n : ℕ} (X : Fin n → ComplexRectInterval) :
    ∃ z : Fin n → ℂ, memVecBox X z ∧ realInfNorm z = vecBoxNorm X := by
  refine ⟨fun i ↦ ⟨if |(X i).re.lo| ≤ |(X i).re.hi| then (X i).re.hi else (X i).re.lo,
      if |(X i).im.lo| ≤ |(X i).im.hi| then (X i).im.hi else (X i).im.lo⟩, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · dsimp only; split_ifs <;> [exact (X i).re.mem_hi; exact (X i).re.mem_lo]
    · dsimp only; split_ifs <;> [exact (X i).im.mem_hi; exact (X i).im.mem_lo]
  · refine le_antisymm (realInfNorm_le_vecBoxNorm fun i ↦ ?_) ?_
    · refine ⟨?_, ?_⟩
      · dsimp only; split_ifs <;> [exact (X i).re.mem_hi; exact (X i).re.mem_lo]
      · dsimp only; split_ifs <;> [exact (X i).im.mem_hi; exact (X i).im.mem_lo]
    · rw [vecBoxNorm_le_iff (realInfNorm_nonneg _)]
      intro i
      have hre := abs_re_le_realInfNorm (fun i ↦
        (⟨if |(X i).re.lo| ≤ |(X i).re.hi| then (X i).re.hi else (X i).re.lo,
          if |(X i).im.lo| ≤ |(X i).im.hi| then (X i).im.hi else (X i).im.lo⟩ : ℂ)) i
      have him := abs_im_le_realInfNorm (fun i ↦
        (⟨if |(X i).re.lo| ≤ |(X i).re.hi| then (X i).re.hi else (X i).re.lo,
          if |(X i).im.lo| ≤ |(X i).im.hi| then (X i).im.hi else (X i).im.lo⟩ : ℂ)) i
      rw [RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs]
      refine ⟨?_, ?_⟩
      · by_cases h : |(X i).re.lo| ≤ |(X i).re.hi|
        · simpa [h, max_eq_right h] using hre
        · have h' : |(X i).re.hi| ≤ |(X i).re.lo| := le_of_not_ge h
          simpa [h, max_eq_left h'] using hre
      · by_cases h : |(X i).im.lo| ≤ |(X i).im.hi|
        · simpa [h, max_eq_right h] using him
        · have h' : |(X i).im.hi| ≤ |(X i).im.lo| := le_of_not_ge h
          simpa [h, max_eq_left h'] using him

/-- `vecBoxDist` coincides with `Metric.hausdorffDist (boxRealSet X) (boxRealSet Y)`. -/
theorem vecBoxDist_eq_hausdorffDist {n : ℕ} (X Y : Fin n → ComplexRectInterval) :
    vecBoxDist X Y = Metric.hausdorffDist (boxRealSet X) (boxRealSet Y) := by
  have hXY_bound : ∀ (A B : Fin n → ComplexRectInterval) (v : Fin n ⊕ Fin n → ℝ),
      v ∈ boxRealSet A → ∃ w ∈ boxRealSet B, dist v w ≤ vecBoxDist A B := by
    intro A B v hv
    let w : Fin n ⊕ Fin n → ℝ := fun k ↦ match k with
      | Sum.inl i => min (B i).re.hi (max (B i).re.lo (v (Sum.inl i)))
      | Sum.inr i => min (B i).im.hi (max (B i).im.lo (v (Sum.inr i)))
    have hw_mem : w ∈ boxRealSet B := by
      intro i
      constructor
      · refine ⟨le_min ((B i).re.le) (le_max_left _ _), min_le_left _ _⟩
      · refine ⟨le_min ((B i).im.le) (le_max_left _ _), min_le_left _ _⟩
    refine ⟨w, hw_mem, ?_⟩
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (vecBoxDist_nonneg A B)]
    intro k
    have hAB := (vecBoxDist_le_iff (vecBoxDist_nonneg A B)).mp le_rfl
    have clamp_dist (I J : RealInterval) (x : ℝ) (hx : I.mem x)
        (hIJ : realIntervalDist I J ≤ vecBoxDist A B) :
        ‖x - min J.hi (max J.lo x)‖ ≤ vecBoxDist A B := by
      rw [Real.norm_eq_abs]
      have hlo : |I.lo - J.lo| ≤ vecBoxDist A B := le_trans (le_max_left _ _) hIJ
      have hhi : |I.hi - J.hi| ≤ vecBoxDist A B := le_trans (le_max_right _ _) hIJ
      rcases le_total x J.lo with hxl | hxl
      · rw [max_eq_left hxl, min_eq_right J.le]
        rw [abs_of_nonpos (sub_nonpos.mpr hxl), neg_sub]
        have := (abs_le.mp hlo).1
        linarith [hx.1]
      · rw [max_eq_right hxl]
        rcases le_total x J.hi with hxh | hxh
        · rw [min_eq_right hxh, sub_self, abs_zero]
          exact vecBoxDist_nonneg A B
        · rw [min_eq_left hxh, abs_of_nonneg (sub_nonneg.mpr hxh)]
          have := (abs_le.mp hhi).2
          linarith [hx.2]
    rcases k with i | i
    · exact clamp_dist (A i).re (B i).re (v (Sum.inl i)) (hv i).1 (hAB i).1
    · exact clamp_dist (A i).im (B i).im (v (Sum.inr i)) (hv i).2 (hAB i).2
  have hle : Metric.hausdorffDist (boxRealSet X) (boxRealSet Y) ≤ vecBoxDist X Y :=
    Metric.hausdorffDist_le_of_mem_dist (vecBoxDist_nonneg X Y)
      (hXY_bound X Y) (fun v hv ↦ by rw [vecBoxDist_comm]; exact hXY_bound Y X v hv)
  have hbX : Bornology.IsBounded (boxRealSet X) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n ⊕ Fin n → ℝ)]
    refine ⟨‖fun k : Fin n ⊕ Fin n ↦ Sum.elim (fun i ↦ (X i).re.abs.hi)
      (fun i ↦ (X i).im.abs.hi) k‖, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    have hnorm := (pi_norm_le_iff_of_nonneg (norm_nonneg (fun k : Fin n ⊕ Fin n ↦
      Sum.elim (fun i ↦ (X i).re.abs.hi) (fun i ↦ (X i).im.abs.hi) k))).mp le_rfl k
    rcases k with i | i
    · have ha : |v (Sum.inl i)| ≤ (X i).re.abs.hi := RealInterval.abs_le_of_mem (hv i).1
      rw [Real.norm_eq_abs] at hnorm ⊢
      exact ha.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm))
    · have ha : |v (Sum.inr i)| ≤ (X i).im.abs.hi := RealInterval.abs_le_of_mem (hv i).2
      rw [Real.norm_eq_abs] at hnorm ⊢
      exact ha.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm))
  have hbY : Bornology.IsBounded (boxRealSet Y) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n ⊕ Fin n → ℝ)]
    refine ⟨‖fun k : Fin n ⊕ Fin n ↦ Sum.elim (fun i ↦ (Y i).re.abs.hi)
      (fun i ↦ (Y i).im.abs.hi) k‖, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    have hnorm := (pi_norm_le_iff_of_nonneg (norm_nonneg (fun k : Fin n ⊕ Fin n ↦
      Sum.elim (fun i ↦ (Y i).re.abs.hi) (fun i ↦ (Y i).im.abs.hi) k))).mp le_rfl k
    rcases k with i | i
    · have ha : |v (Sum.inl i)| ≤ (Y i).re.abs.hi := RealInterval.abs_le_of_mem (hv i).1
      rw [Real.norm_eq_abs] at hnorm ⊢
      exact ha.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm))
    · have ha : |v (Sum.inr i)| ≤ (Y i).im.abs.hi := RealInterval.abs_le_of_mem (hv i).2
      rw [Real.norm_eq_abs] at hnorm ⊢
      exact ha.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm))
  have hfin : Metric.hausdorffEDist (boxRealSet X) (boxRealSet Y) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (boxRealSet_nonempty X) (boxRealSet_nonempty Y) hbX hbY
  have hfin' : Metric.hausdorffEDist (boxRealSet Y) (boxRealSet X) ≠ ⊤ := by
    rwa [Metric.hausdorffEDist_comm]
  have hge : vecBoxDist X Y ≤ Metric.hausdorffDist (boxRealSet X) (boxRealSet Y) := by
    rw [vecBoxDist_le_iff Metric.hausdorffDist_nonneg]
    have hcoord_le (A B : Fin n → ComplexRectInterval)
        (hAB_fin : Metric.hausdorffEDist (boxRealSet A) (boxRealSet B) ≠ ⊤)
        (i : Fin n) (isRe : Bool) :
        (if isRe then (B i).re.lo - (A i).re.lo else (B i).im.lo - (A i).im.lo) ≤
            Metric.hausdorffDist (boxRealSet A) (boxRealSet B) ∧
          (if isRe then (A i).re.hi - (B i).re.hi else (A i).im.hi - (B i).im.hi) ≤
            Metric.hausdorffDist (boxRealSet A) (boxRealSet B) := by
      let cornerLo : Fin n ⊕ Fin n → ℝ := fun k ↦ match k with
        | Sum.inl j => (A j).re.lo
        | Sum.inr j => (A j).im.lo
      have hcornerLo : cornerLo ∈ boxRealSet A := fun j ↦ ⟨(A j).re.mem_lo, (A j).im.mem_lo⟩
      let cornerHi : Fin n ⊕ Fin n → ℝ := fun k ↦ match k with
        | Sum.inl j => (A j).re.hi
        | Sum.inr j => (A j).im.hi
      have hcornerHi : cornerHi ∈ boxRealSet A := fun j ↦ ⟨(A j).re.mem_hi, (A j).im.mem_hi⟩
      have hlo_inf := Metric.infDist_le_hausdorffDist_of_mem hcornerLo hAB_fin
      have hhi_inf := Metric.infDist_le_hausdorffDist_of_mem hcornerHi hAB_fin
      constructor
      · refine le_trans ?_ hlo_inf
        refine Metric.le_infDist (boxRealSet_nonempty B) |>.mpr fun w hw ↦ ?_
        cases isRe
        · have him := (hw i).2.1
          have h1 : (B i).im.lo - (A i).im.lo ≤ |cornerLo (Sum.inr i) - w (Sum.inr i)| := by
            simp only [cornerLo]
            exact le_trans (by linarith) (neg_le_abs _)
          exact le_trans h1 (by
            simpa [dist_eq_norm] using norm_le_pi_norm (cornerLo - w) (Sum.inr i))
        · have hre := (hw i).1.1
          have h1 : (B i).re.lo - (A i).re.lo ≤ |cornerLo (Sum.inl i) - w (Sum.inl i)| := by
            simp only [cornerLo]
            exact le_trans (by linarith) (neg_le_abs _)
          exact le_trans h1 (by
            simpa [dist_eq_norm] using norm_le_pi_norm (cornerLo - w) (Sum.inl i))
      · refine le_trans ?_ hhi_inf
        refine Metric.le_infDist (boxRealSet_nonempty B) |>.mpr fun w hw ↦ ?_
        cases isRe
        · have him := (hw i).2.2
          have h1 : (A i).im.hi - (B i).im.hi ≤ |cornerHi (Sum.inr i) - w (Sum.inr i)| := by
            simp only [cornerHi]
            exact le_trans (by linarith) (le_abs_self _)
          exact le_trans h1 (by
            simpa [dist_eq_norm] using norm_le_pi_norm (cornerHi - w) (Sum.inr i))
        · have hre := (hw i).1.2
          have h1 : (A i).re.hi - (B i).re.hi ≤ |cornerHi (Sum.inl i) - w (Sum.inl i)| := by
            simp only [cornerHi]
            exact le_trans (by linarith) (le_abs_self _)
          exact le_trans h1 (by
            simpa [dist_eq_norm] using norm_le_pi_norm (cornerHi - w) (Sum.inl i))
    intro i
    have h1 := hcoord_le X Y hfin i true
    have h2 := hcoord_le Y X hfin' i true
    have h3 := hcoord_le X Y hfin i false
    have h4 := hcoord_le Y X hfin' i false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4
    rw [Metric.hausdorffDist_comm] at h2 h4
    refine ⟨max_le (abs_le.mpr ⟨by linarith [h1.1], by linarith [h2.1]⟩)
        (abs_le.mpr ⟨by linarith [h2.2], by linarith [h1.2]⟩),
      max_le (abs_le.mpr ⟨by linarith [h3.1], by linarith [h4.1]⟩)
        (abs_le.mpr ⟨by linarith [h4.2], by linarith [h3.2]⟩)⟩
  exact le_antisymm hge hle

/-- Matrix box width. -/
@[expose]
def matBoxWidth {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval) : ℝ :=
  ‖fun p : Fin n × Fin n ↦ complexBoxWidth (M p.1 p.2)‖

/-- Matrix box magnitude. -/
@[expose]
def matBoxNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval) : ℝ :=
  ‖fun p : Fin n × Fin n ↦ complexBoxNorm (M p.1 p.2)‖

/-- Matrix box Hausdorff distance. -/
@[expose]
def matBoxDist {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) : ℝ :=
  ‖fun p : Fin n × Fin n ↦ complexBoxDist (M₁ p.1 p.2) (M₂ p.1 p.2)‖

/-- Nonnegativity of `matBoxWidth`. -/
@[simp]
theorem matBoxWidth_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    0 ≤ matBoxWidth M := norm_nonneg _

/-- Nonnegativity of `matBoxNorm`. -/
@[simp]
theorem matBoxNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    0 ≤ matBoxNorm M := norm_nonneg _

/-- Nonnegativity of `matBoxDist`. -/
@[simp]
theorem matBoxDist_nonneg {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval) :
    0 ≤ matBoxDist M₁ M₂ := norm_nonneg _

/-- Coordinatewise characterization of `matBoxWidth M ≤ c` for `0 ≤ c`. -/
theorem matBoxWidth_le_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ComplexRectInterval} {c : ℝ}
    (hc : 0 ≤ c) :
    matBoxWidth M ≤ c ↔ ∀ i j : Fin n, (M i j).re.wid ≤ c ∧ (M i j).im.wid ≤ c := by
  rw [matBoxWidth, pi_norm_le_iff_of_nonneg hc]
  constructor
  · intro h i j
    have hij := h (i, j)
    rw [Real.norm_of_nonneg (complexBoxWidth_nonneg _)] at hij
    exact max_le_iff.mp hij
  · rintro h ⟨i, j⟩
    rw [Real.norm_of_nonneg (complexBoxWidth_nonneg _), complexBoxWidth, max_le_iff]
    exact h i j

/-- Coordinatewise characterization of `matBoxNorm M ≤ c` for `0 ≤ c`. -/
theorem matBoxNorm_le_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ComplexRectInterval} {c : ℝ}
    (hc : 0 ≤ c) :
    matBoxNorm M ≤ c ↔ ∀ i j : Fin n, (M i j).re.abs.hi ≤ c ∧ (M i j).im.abs.hi ≤ c := by
  rw [matBoxNorm, pi_norm_le_iff_of_nonneg hc]
  constructor
  · intro h i j
    have hij := h (i, j)
    rw [Real.norm_of_nonneg (complexBoxNorm_nonneg _)] at hij
    exact max_le_iff.mp hij
  · rintro h ⟨i, j⟩
    rw [Real.norm_of_nonneg (complexBoxNorm_nonneg _), complexBoxNorm, max_le_iff]
    exact h i j

/-- Coordinatewise characterization of `matBoxDist M₁ M₂ ≤ c` for `0 ≤ c`. -/
theorem matBoxDist_le_iff {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ComplexRectInterval} {c : ℝ}
    (hc : 0 ≤ c) :
    matBoxDist M₁ M₂ ≤ c ↔ ∀ i j : Fin n,
      realIntervalDist (M₁ i j).re (M₂ i j).re ≤ c ∧
        realIntervalDist (M₁ i j).im (M₂ i j).im ≤ c := by
  rw [matBoxDist, pi_norm_le_iff_of_nonneg hc]
  constructor
  · intro h i j
    have hij := h (i, j)
    rw [Real.norm_of_nonneg (complexBoxDist_nonneg _ _)] at hij
    exact max_le_iff.mp hij
  · rintro h ⟨i, j⟩
    rw [Real.norm_of_nonneg (complexBoxDist_nonneg _ _), complexBoxDist, max_le_iff]
    exact h i j

end RepresentableAndBoxMetrics

end

end Papers.arxiv_2401_17973
