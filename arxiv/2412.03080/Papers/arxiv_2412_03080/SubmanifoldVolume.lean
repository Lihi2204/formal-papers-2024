module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.MaterialCone
public import Papers.arxiv_2412_03080.SpaceFormAreaFormula

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Standard Parametrization Volume Element and Submanifold Integral Mass Vector

Smoothness and explicit volume elements $\mathrm{d}V_n$ of the standard parametrizations $\Phi^n$
in $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, together with the canonical submanifold total mass
$m_{\mathrm{tot}}(M^k, \rho)$ and integral material vector $\int_{M^k} \rho \mathbf{r}\,
\mathrm{d}V_k \in \mathbb{R}^+ \mathbb{X}^n$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.contDiff_stdParam`,
  `Papers.arxiv_2412_03080.paramVolumeElem_stdParam_euclidean`,
  `Papers.arxiv_2412_03080.paramVolumeElem_stdParam_spherical_succ`,
  `Papers.arxiv_2412_03080.paramVolumeElem_stdParam_hyperbolic_succ`:
  smoothness and explicit volume elements $\mathrm{d}V_n$ of $\Phi^n$ in $\mathbb{E}^n$,
  $\mathbb{S}^n$, and $\mathbb{H}^n$.
* `Papers.arxiv_2412_03080.manifoldTotalMass`, `Papers.arxiv_2412_03080.manifoldIntegralVec`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_mem_materialCone`,
  `Papers.arxiv_2412_03080.manifoldMassVec`, `Papers.arxiv_2412_03080.manifoldCenteredMass`,
  `Papers.arxiv_2412_03080.integrableOn_smul_val_of_isBounded`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_euclidean_eq_manifoldCenteredMass`:
  submanifold total mass, integral material vector in $\mathbb{R}^+ \mathbb{X}^n$, partition
  additivity, bounded-set vector integrability, and Euclidean equality
  $m_{\mathrm{cen}} = m_{\mathrm{tot}}$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection 2.2
  (lines 239–244) and Subsection 4.1 (`\label{manifold mass}`, lines 1220–1240, and RHS of
  `\label{manifold material vector}`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Standard Parametrization Smoothness and Volume Element $\mathrm{d}V_n$ -/

private lemma contDiff_unitSphereParam :
    ∀ (m : ℕ), ContDiff ℝ ⊤ (unitSphereParam m : (Fin m → ℝ) → Fin (m + 1) → ℝ)
  | 0 => by
      have heq : (unitSphereParam 0 : (Fin 0 → ℝ) → Fin 1 → ℝ) = fun _ _ ↦ 1 := by
        ext φ i; exact unitSphereParam_zero φ i
      rw [heq]; exact contDiff_const
  | m + 1 => by
      refine contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ ?_ i
      · simp only [unitSphereParam_succ_last]
        exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)
      · intro k; simp only [unitSphereParam_succ_castSucc]
        exact (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)).mul
          ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) k).comp
            ((contDiff_unitSphereParam m).comp
              (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) j.succ)))

/-- Smoothness (`ContDiff ℝ ⊤`) of the standard parametrization `stdParam G n`. -/
theorem contDiff_stdParam (G : GeometryKind) (n : ℕ) :
    ContDiff ℝ ⊤ (stdParam G n : (Fin n → ℝ) → Ambient n) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm
  have he : ∀ f : (Fin n → ℝ) → Fin (n + 1) → ℝ,
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun φ ↦ WithLp.toLp 2 (f φ) : (Fin n → ℝ) → Ambient n) :=
    fun f hf ↦ e.contDiff.comp hf
  rw [show (stdParam G n : (Fin n → ℝ) → Ambient n) = fun φ ↦ stdParam G n φ from rfl]
  simp_rw [stdParam_def]
  cases G
  · refine he (fun φ ↦ Fin.snoc φ 1) (contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ ?_ i)
    · simp only [Fin.snoc_last]; exact contDiff_const
    · intro k; simp only [Fin.snoc_castSucc]; exact contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k
  · cases n with
    | zero => exact he _ contDiff_const
    | succ m =>
        refine he _ (contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ ?_ i)
        · simp only [Fin.snoc_last]
          exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)
        · intro k; simp only [Fin.snoc_castSucc]
          exact (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)).mul
            ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) k).comp
              ((contDiff_unitSphereParam m).comp
                (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) j.succ)))
  · cases n with
    | zero => exact he _ contDiff_const
    | succ m =>
        refine he _ (contDiff_pi.mpr fun i ↦ Fin.lastCases ?_ ?_ i)
        · simp only [Fin.snoc_last]
          exact Real.contDiff_cosh.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)
        · intro k; simp only [Fin.snoc_castSucc]
          exact (Real.contDiff_sinh.comp (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)).mul
            ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) k).comp
              ((contDiff_unitSphereParam m).comp
                (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) j.succ)))

/-- Standard Euclidean parametrization $\Phi^n$ has unit volume element $\mathrm{d}V_n = 1$. -/
@[simp, grind =] theorem paramVolumeElem_stdParam_euclidean (n : ℕ) (φ : Fin n → ℝ) :
    paramVolumeElem .euclidean (jacobianMatrix (stdParam .euclidean n) φ) = 1 := by
  have hd := (contDiff_stdParam .euclidean n).differentiable (by simp) φ
  have hentry : ∀ (i : Fin (n + 1)) (j : Fin n),
      jacobianMatrix (stdParam .euclidean n) φ i j =
        Fin.lastCases 0 (fun a ↦ if a = j then (1 : ℝ) else 0) i := fun i j ↦ by
    refine (hasDerivAt_coord_jacobianMatrix hd i j).unique (Fin.lastCases ?_ ?_ i)
    · simp only [stdParam_def, WithLp.ofLp_toLp, Fin.snoc_last, Fin.lastCases_last]
      exact hasDerivAt_const 0 1
    · intro a
      simp only [stdParam_def, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.lastCases_castSucc,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases haj : a = j
      · subst haj; simpa using (hasDerivAt_id (0 : ℝ)).const_add (φ a)
      · simp only [haj, ↓reduceIte, mul_zero, add_zero]
        exact hasDerivAt_const 0 (φ a)
  have hgram : paramGramMatrix .euclidean (jacobianMatrix (stdParam .euclidean n) φ) = 1 := by
    ext i j; rw [paramGramMatrix_apply, ambientBilin_apply]
    simp only [jacobianCol_apply, hentry, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
      add_zero]
    rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [paramVolumeElem_def, hgram, Matrix.det_one, abs_one, Real.sqrt_one]

private def stdSphereGramDiag : ∀ (n : ℕ), (Fin n → ℝ) → Fin n → ℝ
  | 0, _ => Fin.elim0
  | m + 1, φ => Fin.cons 1
      (fun j : Fin m ↦ Real.sin (φ 0) ^ 2 * stdSphereGramDiag m (φ ∘ Fin.succ) j)

private lemma stdParam_spherical_eq_unitSphereParam (m : ℕ) (φ : Fin m → ℝ) :
    stdParam .spherical m φ = WithLp.toLp 2 (unitSphereParam m φ) := by
  cases m with
  | zero => ext i; simp [stdParam_def]
  | succ k =>
      ext i; rw [stdParam_def]; refine Fin.lastCases ?_ ?_ i
      · simp
      · intro a; simp

private lemma jacobianMatrix_stdParam_nonEuclidean_succ {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    (∀ a : Fin (m + 1), jacobianMatrix (stdParam G (m + 1)) φ a.castSucc 0 =
        cosX G (φ 0) * unitSphereParam m (φ ∘ Fin.succ) a) ∧
    jacobianMatrix (stdParam G (m + 1)) φ (Fin.last (m + 1)) 0 = -deltaSign G * sinX G (φ 0) ∧
    (∀ (a : Fin (m + 1)) (l : Fin m),
      jacobianMatrix (stdParam G (m + 1)) φ a.castSucc l.succ =
        sinX G (φ 0) * jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ) a l) ∧
    (∀ l : Fin m, jacobianMatrix (stdParam G (m + 1)) φ (Fin.last (m + 1)) l.succ = 0) := by
  have hd := (contDiff_stdParam G (m + 1)).differentiable (by simp) φ
  have hd_sph := (contDiff_stdParam .spherical m).differentiable (by simp) (φ ∘ Fin.succ)
  have h_unif : ∀ ψ : Fin (m + 1) → ℝ, stdParam G (m + 1) ψ = WithLp.toLp 2
      (Fin.snoc (fun a : Fin (m + 1) ↦ sinX G (ψ 0) * unitSphereParam m (ψ ∘ Fin.succ) a)
        (cosX G (ψ 0))) := fun ψ ↦ by
    cases G
    · exact False.elim (hG rfl)
    · simp [stdParam_def, Function.comp_def]
    · simp [stdParam_def, Function.comp_def]
  refine ⟨fun a ↦ (hasDerivAt_coord_jacobianMatrix hd a.castSucc 0).unique ?_,
    (hasDerivAt_coord_jacobianMatrix hd (Fin.last (m + 1)) 0).unique ?_,
    fun a l ↦ (hasDerivAt_coord_jacobianMatrix hd a.castSucc l.succ).unique ?_,
    fun l ↦ (hasDerivAt_coord_jacobianMatrix hd (Fin.last (m + 1)) l.succ).unique ?_⟩
  · have heq : (fun t : ℝ ↦ stdParam G (m + 1) (φ + t • Pi.single 0 1) a.castSucc) =
        fun t ↦ sinX G (φ 0 + t) * unitSphereParam m (φ ∘ Fin.succ) a := by
      ext t; rw [h_unif]; simp only [Fin.snoc_castSucc, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      congr 2; ext j; simp [Function.comp_apply, Fin.succ_ne_zero]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ sinX G (φ 0 + t)) (cosX G (φ 0)) 0 := by
      have h0 := (hasDerivAt_sinX G (φ 0 + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (φ 0))
      simpa only [Function.comp_def, id_eq, add_zero, mul_one] using h0
    exact h1.mul_const (unitSphereParam m (φ ∘ Fin.succ) a)
  · have heq : (fun t : ℝ ↦ stdParam G (m + 1) (φ + t • Pi.single 0 1) (Fin.last (m + 1))) =
        fun t ↦ cosX G (φ 0 + t) := by ext t; rw [h_unif]; simp
    rw [heq]
    have h0 := (hasDerivAt_cosX_of_ne_euclidean hG (φ 0 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add (φ 0))
    simpa only [Function.comp_def, id_eq, add_zero, mul_one] using h0
  · have heq : (fun t : ℝ ↦ stdParam G (m + 1) (φ + t • Pi.single l.succ 1) a.castSucc) =
        fun t ↦ sinX G (φ 0) * stdParam .spherical m ((φ ∘ Fin.succ) + t • Pi.single l 1) a := by
      ext t; rw [h_unif, stdParam_spherical_eq_unitSphereParam]
      simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm, mul_zero, add_zero]
      congr 2; ext j; simp [Function.comp_apply, Pi.single_apply, Fin.succ_inj]
    rw [heq]; exact (hasDerivAt_coord_jacobianMatrix hd_sph a l).const_mul (sinX G (φ 0))
  · have heq : (fun t : ℝ ↦ stdParam G (m + 1) (φ + t • Pi.single l.succ 1) (Fin.last (m + 1))) =
        fun _ ↦ cosX G (φ 0) := by ext t; rw [h_unif]; simp [(Fin.succ_ne_zero l).symm]
    rw [heq]; exact hasDerivAt_const 0 _

private lemma paramGramMatrix_stdParam_nonEuclidean_succ {G : GeometryKind} (hG : G ≠ .euclidean)
    {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    paramGramMatrix G (jacobianMatrix (stdParam G (m + 1)) φ) =
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun a ↦ Fin.cases 0 (fun b ↦
        sinX G (φ 0) ^ 2 * paramGramMatrix .spherical
          (jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ)) a b) j) i := by
  obtain ⟨hc0, hl0, hcs, hls⟩ := jacobianMatrix_stdParam_nonEuclidean_succ hG φ
  have hd_sph : DifferentiableAt ℝ (fun v ↦ (stdParamModel .spherical m v).val) (φ ∘ Fin.succ) := by
    rw [show (fun v ↦ (stdParamModel .spherical m v).val) = stdParam .spherical m from
      funext (val_stdParamModel .spherical m)]
    exact (contDiff_stdParam .spherical m).differentiable (by simp) (φ ∘ Fin.succ)
  have htan_sum : ∀ b : Fin m, ∑ x : Fin (m + 1),
      unitSphereParam m (φ ∘ Fin.succ) x *
        jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ) x b = 0 := fun b ↦ by
    have htan := jacobianCol_mem_tangentSpaceAt hd_sph b
    rw [mem_tangentSpaceAt_spherical,
      show (fun v ↦ (stdParamModel .spherical m v).val) = stdParam .spherical m from
        funext (val_stdParamModel .spherical m),
      val_stdParamModel, stdParam_spherical_eq_unitSphereParam, ambientBilin_spherical,
      PiLp.inner_apply] at htan
    simpa [mul_comm] using htan
  ext i j; rw [paramGramMatrix_apply, ambientBilin_apply]
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp only [Matrix.of_apply, Fin.cases_zero, jacobianCol_apply, hc0, hl0]
    rw [show ∑ x : Fin (m + 1), (cosX G (φ 0) * unitSphereParam m (φ ∘ Fin.succ) x) *
        (cosX G (φ 0) * unitSphereParam m (φ ∘ Fin.succ) x) =
        cosX G (φ 0) ^ 2 * ∑ x : Fin (m + 1), unitSphereParam m (φ ∘ Fin.succ) x ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_sq_unitSphereParam, mul_one,
      show deltaSign G * (-deltaSign G * sinX G (φ 0) * (-deltaSign G * sinX G (φ 0))) =
        deltaSign G * sinX G (φ 0) ^ 2 by
        calc _ = deltaSign G * deltaSign G ^ 2 * sinX G (φ 0) ^ 2 := by ring
          _ = deltaSign G * sinX G (φ 0) ^ 2 := by rw [deltaSign_sq, mul_one],
      cosX_sq_add_deltaSign_mul_sinX_sq hG (φ 0)]
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, jacobianCol_apply, hc0, hl0, hcs,
      hls, mul_zero, add_zero]
    calc ∑ x : Fin (m + 1), (cosX G (φ 0) * unitSphereParam m (φ ∘ Fin.succ) x) *
          (sinX G (φ 0) * jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ) x b)
        = cosX G (φ 0) * sinX G (φ 0) * ∑ x : Fin (m + 1), unitSphereParam m (φ ∘ Fin.succ) x *
            jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ) x b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [htan_sum b, mul_zero]
  · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, jacobianCol_apply, hc0, hl0, hcs,
      hls, zero_mul, mul_zero, add_zero]
    calc ∑ x : Fin (m + 1),
          (sinX G (φ 0) * jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ) x a) *
            (cosX G (φ 0) * unitSphereParam m (φ ∘ Fin.succ) x)
        = sinX G (φ 0) * cosX G (φ 0) * ∑ x : Fin (m + 1), unitSphereParam m (φ ∘ Fin.succ) x *
            jacobianMatrix (stdParam .spherical m) (φ ∘ Fin.succ) x a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [htan_sum a, mul_zero]
  · simp only [Matrix.of_apply, Fin.cases_succ, paramGramMatrix_apply, ambientBilin_spherical,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [jacobianCol_apply, hcs, hls, mul_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma paramGramMatrix_stdParam_spherical_eq_diagonal :
    ∀ (n : ℕ) (φ : Fin n → ℝ),
      paramGramMatrix .spherical (jacobianMatrix (stdParam .spherical n) φ) =
        Matrix.diagonal (stdSphereGramDiag n φ)
  | 0, _ => Subsingleton.elim _ _
  | m + 1, φ => by
      rw [paramGramMatrix_stdParam_nonEuclidean_succ (by decide) φ,
        paramGramMatrix_stdParam_spherical_eq_diagonal m (φ ∘ Fin.succ)]
      ext i j
      refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · simp [stdSphereGramDiag]
      · simp [Matrix.diagonal_apply, (Fin.succ_ne_zero b).symm]
      · simp [Matrix.diagonal_apply]
      · simp only [Matrix.of_apply, Fin.cases_succ, Matrix.diagonal_apply, Fin.succ_inj,
          stdSphereGramDiag, Fin.cons_succ]
        split_ifs <;> simp

private lemma prod_stdSphereGramDiag :
    ∀ (m : ℕ) (φ : Fin (m + 1) → ℝ), ∏ i : Fin (m + 1), stdSphereGramDiag (m + 1) φ i =
      (Real.sin (φ 0) ^ m * ∏ j : Fin m, Real.sin (φ j.succ) ^ (m - 1 - j.1)) ^ 2
  | 0, _ => by simp [stdSphereGramDiag]
  | k + 1, φ => by
      have h0 : stdSphereGramDiag (k + 2) φ 0 = 1 := rfl
      have hs : ∀ i : Fin (k + 1), stdSphereGramDiag (k + 2) φ i.succ =
          Real.sin (φ 0) ^ 2 * stdSphereGramDiag (k + 1) (φ ∘ Fin.succ) i := fun _ ↦ rfl
      rw [Fin.prod_univ_succ]
      simp only [h0, hs, one_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [prod_stdSphereGramDiag k (φ ∘ Fin.succ), Fin.prod_univ_succ]
      have hexp : ∀ l : Fin k, k - (l.succ).1 = k - 1 - l.1 := fun l ↦ by
        simp only [Fin.val_succ]; omega
      simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, hexp, Function.comp_apply]; ring

/-- Zero-dimensional spherical standard parametrization has volume element `1`. -/
@[simp, grind =] theorem paramVolumeElem_stdParam_spherical_zero (φ : Fin 0 → ℝ) :
    paramVolumeElem .spherical (jacobianMatrix (stdParam .spherical 0) φ) = 1 := by
  simp [paramVolumeElem_def]

/-- Zero-dimensional hyperbolic standard parametrization has volume element `1`. -/
@[simp, grind =] theorem paramVolumeElem_stdParam_hyperbolic_zero (φ : Fin 0 → ℝ) :
    paramVolumeElem .hyperbolic (jacobianMatrix (stdParam .hyperbolic 0) φ) = 1 := by
  simp [paramVolumeElem_def]

/-- **Spherical standard parametrization volume element** (Subsection 2.2, line 241): for
$n = m + 1$, $\mathrm{d}V_{m+1}(\Phi^{m+1}(\varphi)) = |\sin^m \varphi_1 \prod_{j < m}
\sin^{m - 1 - j} \varphi_{j+2}|$. -/
theorem paramVolumeElem_stdParam_spherical_succ (m : ℕ) (φ : Fin (m + 1) → ℝ) :
    paramVolumeElem .spherical (jacobianMatrix (stdParam .spherical (m + 1)) φ) =
      |Real.sin (φ 0) ^ m * ∏ j : Fin m, Real.sin (φ j.succ) ^ (m - 1 - j.1)| := by
  rw [paramVolumeElem_def, paramGramMatrix_stdParam_spherical_eq_diagonal, Matrix.det_diagonal,
    prod_stdSphereGramDiag, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Hyperbolic standard parametrization volume element** (Subsection 2.2, line 242): for
$n = m + 1$, $\mathrm{d}V_{m+1}(\Phi^{m+1}(\varphi)) = |\sinh^m \varphi_1 \prod_{j < m}
\sin^{m - 1 - j} \varphi_{j+2}|$. -/
theorem paramVolumeElem_stdParam_hyperbolic_succ (m : ℕ) (φ : Fin (m + 1) → ℝ) :
    paramVolumeElem .hyperbolic (jacobianMatrix (stdParam .hyperbolic (m + 1)) φ) =
      |Real.sinh (φ 0) ^ m * ∏ j : Fin m, Real.sin (φ j.succ) ^ (m - 1 - j.1)| := by
  have hdiag : paramGramMatrix .hyperbolic (jacobianMatrix (stdParam .hyperbolic (m + 1)) φ) =
      Matrix.diagonal (Fin.cons 1 (fun j : Fin m ↦
        Real.sinh (φ 0) ^ 2 * stdSphereGramDiag m (φ ∘ Fin.succ) j)) := by
    rw [paramGramMatrix_stdParam_nonEuclidean_succ (by decide) φ,
      paramGramMatrix_stdParam_spherical_eq_diagonal m (φ ∘ Fin.succ)]
    ext i j
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp
    · simp [Matrix.diagonal_apply, (Fin.succ_ne_zero b).symm]
    · simp [Matrix.diagonal_apply]
    · simp only [Matrix.of_apply, Fin.cases_succ, Matrix.diagonal_apply, Fin.succ_inj,
        Fin.cons_succ]
      split_ifs <;> simp
  rw [paramVolumeElem_def, hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hprod : (Real.sinh (φ 0) ^ 2) ^ m * ∏ x : Fin m, stdSphereGramDiag m (φ ∘ Fin.succ) x =
      (Real.sinh (φ 0) ^ m * ∏ j : Fin m, Real.sin (φ j.succ) ^ (m - 1 - j.1)) ^ 2 := by
    cases m with
    | zero => simp
    | succ k =>
        rw [prod_stdSphereGramDiag k (φ ∘ Fin.succ), Fin.prod_univ_succ]
        have hexp : ∀ l : Fin k, k - (l.succ).1 = k - 1 - l.1 := fun l ↦ by
          simp only [Fin.val_succ]; omega
        simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, hexp, Function.comp_apply]; ring
  rw [hprod, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- On the standard spherical domain $\varphi_1, \dots, \varphi_{n-1} \in [0, \pi]$, the absolute
value in `paramVolumeElem_stdParam_spherical_succ` drops. -/
theorem paramVolumeElem_stdParam_spherical_of_mem_Icc {m : ℕ} {φ : Fin (m + 1) → ℝ}
    (h0 : φ 0 ∈ Icc 0 Real.pi)
    (hs : ∀ j : Fin m, m - 1 - j.1 ≠ 0 → φ j.succ ∈ Icc 0 Real.pi) :
    paramVolumeElem .spherical (jacobianMatrix (stdParam .spherical (m + 1)) φ) =
      Real.sin (φ 0) ^ m * ∏ j : Fin m, Real.sin (φ j.succ) ^ (m - 1 - j.1) := by
  rw [paramVolumeElem_stdParam_spherical_succ, abs_of_nonneg]
  refine mul_nonneg (pow_nonneg (Real.sin_nonneg_of_mem_Icc h0) _)
    (Finset.prod_nonneg fun j _ ↦ ?_)
  by_cases hj : m - 1 - j.1 = 0
  · rw [hj, pow_zero]; exact zero_le_one
  · exact pow_nonneg (Real.sin_nonneg_of_mem_Icc (hs j hj)) _

/-- On the standard hyperbolic domain $\varphi_1 \ge 0$ and $\varphi_2, \dots, \varphi_{n-1} \in
[0, \pi]$, the absolute value in `paramVolumeElem_stdParam_hyperbolic_succ` drops. -/
theorem paramVolumeElem_stdParam_hyperbolic_of_nonneg_mem_Icc {m : ℕ} {φ : Fin (m + 1) → ℝ}
    (h0 : 0 ≤ φ 0) (hs : ∀ j : Fin m, m - 1 - j.1 ≠ 0 → φ j.succ ∈ Icc 0 Real.pi) :
    paramVolumeElem .hyperbolic (jacobianMatrix (stdParam .hyperbolic (m + 1)) φ) =
      Real.sinh (φ 0) ^ m * ∏ j : Fin m, Real.sin (φ j.succ) ^ (m - 1 - j.1) := by
  rw [paramVolumeElem_stdParam_hyperbolic_succ, abs_of_nonneg]
  refine mul_nonneg (pow_nonneg (Real.sinh_nonneg_iff.mpr h0) _)
    (Finset.prod_nonneg fun j _ ↦ ?_)
  by_cases hj : m - 1 - j.1 = 0
  · rw [hj, pow_zero]; exact zero_le_one
  · exact pow_nonneg (Real.sin_nonneg_of_mem_Icc (hs j hj)) _

/-! ### 2. Canonical Submanifold Total Mass and Integral Material Vector -/

private lemma ae_restrict_nonneg_of_aemeasurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} {φ : α → ℝ} (hφ : AEMeasurable φ (μ.restrict s))
    (h : ∀ x ∈ s, 0 ≤ φ x) : 0 ≤ᵐ[μ.restrict s] φ := by
  have hae := hφ.ae_eq_mk
  have h0 : μ.restrict s {x | hφ.mk φ x < 0} = 0 := by
    change μ.restrict s (hφ.mk φ ⁻¹' Iio 0) = 0
    rw [Measure.restrict_apply (hφ.measurable_mk measurableSet_Iio),
      ← Measure.restrict_eq_self μ inter_subset_right]
    exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ne_of_gt (lt_of_lt_of_le hx1 (h x hx2)))
      (ae_iff.mp hae)
  filter_upwards [hae, compl_mem_ae_iff.mpr h0] with x hxeq hxge using hxeq ▸ not_lt.mp hxge

/-- Total mass $m_{\mathrm{tot}}(M^k, \rho) = \int_{M^k} \rho \, \mathrm{d}V_k$ of a subset
`M ⊆ ModelSpace G n` with respect to $k$-dimensional Hausdorff measure `μHE[k]`
(Subsection 4.1, line 1238). -/
def manifoldTotalMass (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) : ℝ := ∫ x in M, ρ x ∂μHE[k]

theorem manifoldTotalMass_def (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) : manifoldTotalMass G k M ρ = ∫ x in M, ρ x ∂μHE[k] := by rfl

/-- When `ρ ≥ 0` on `M`, `0 ≤ manifoldTotalMass G k M ρ`. -/
theorem manifoldTotalMass_nonneg {G : GeometryKind} {n : ℕ} {k : ℕ} {M : Set (ModelSpace G n)}
    {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x) : 0 ≤ manifoldTotalMass G k M ρ := by
  rw [manifoldTotalMass_def]
  by_cases hint : IntegrableOn ρ M μHE[k]
  · exact integral_nonneg_of_ae (ae_restrict_nonneg_of_aemeasurable μHE[k] hint.aemeasurable hρ)
  · rw [integral_undef hint]

@[simp, grind =] theorem manifoldTotalMass_empty (G : GeometryKind) {n : ℕ} (k : ℕ)
    (ρ : ModelSpace G n → ℝ) : manifoldTotalMass G k ∅ ρ = 0 := by simp [manifoldTotalMass_def]

/-- Finite-union additivity of `manifoldTotalMass` for a.e.-disjoint sets. -/
theorem manifoldTotalMass_union {G : GeometryKind} {n : ℕ} {k : ℕ}
    {M₁ M₂ : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hdisj : AEDisjoint μHE[k] M₁ M₂) (hM₂ : NullMeasurableSet M₂ μHE[k])
    (h₁ : IntegrableOn ρ M₁ μHE[k]) (h₂ : IntegrableOn ρ M₂ μHE[k]) :
    manifoldTotalMass G k (M₁ ∪ M₂) ρ =
      manifoldTotalMass G k M₁ ρ + manifoldTotalMass G k M₂ ρ :=
  setIntegral_union₀ hdisj hM₂ h₁ h₂

/-- Canonical ambient integral vector $\int_{M^k} \rho \mathbf{r}\, \mathrm{d}V_k \in
\mathbb{R}^{n+1}$ (Subsection 4.1, RHS of Theorem `\label{manifold material vector}`). -/
def manifoldIntegralVec (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) : Ambient n := ∫ x in M, ρ x • x.val ∂μHE[k]

theorem manifoldIntegralVec_def (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) :
    manifoldIntegralVec G k M ρ = ∫ x in M, ρ x • x.val ∂μHE[k] := by rfl

@[simp, grind =] theorem manifoldIntegralVec_empty (G : GeometryKind) {n : ℕ} (k : ℕ)
    (ρ : ModelSpace G n → ℝ) : manifoldIntegralVec G k ∅ ρ = 0 := by
  simp [manifoldIntegralVec_def]

/-- Finite-union additivity of `manifoldIntegralVec` for a.e.-disjoint sets. -/
theorem manifoldIntegralVec_union {G : GeometryKind} {n : ℕ} {k : ℕ}
    {M₁ M₂ : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hdisj : AEDisjoint μHE[k] M₁ M₂) (hM₂ : NullMeasurableSet M₂ μHE[k])
    (h₁ : IntegrableOn (fun x ↦ ρ x • x.val) M₁ μHE[k])
    (h₂ : IntegrableOn (fun x ↦ ρ x • x.val) M₂ μHE[k]) :
    manifoldIntegralVec G k (M₁ ∪ M₂) ρ =
      manifoldIntegralVec G k M₁ ρ + manifoldIntegralVec G k M₂ ρ :=
  setIntegral_union₀ hdisj hM₂ h₁ h₂

/-- **Cone membership of the submanifold integral vector**: whenever `∀ x ∈ M, 0 ≤ ρ x`,
`manifoldIntegralVec G k M ρ` lies in the material cone $\mathbb{R}^+ \mathbb{X}^n$. -/
theorem manifoldIntegralVec_mem_materialCone {G : GeometryKind} {n : ℕ} {k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    manifoldIntegralVec G k M ρ ∈ materialCone G n := by
  set v := manifoldIntegralVec G k M ρ
  cases G
  · rw [mem_materialCone_euclidean_iff]
    by_cases hint : IntegrableOn (fun x : ModelSpace .euclidean n ↦ ρ x • x.val) M μHE[k]
    · set lastL : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
      have hlast_eq : v (Fin.last n) = ∫ x in M, ρ x ∂μHE[k] := by
        change lastL (∫ x in M, ρ x • x.val ∂μHE[k]) = _
        rw [← lastL.integral_comp_comm hint]
        exact integral_congr_ae
          (Filter.Eventually.of_forall fun x ↦ by simp [lastL, x.last_val_euclidean])
      have hρ_int : IntegrableOn ρ M μHE[k] :=
        (lastL.integrable_comp hint).congr
          (Filter.Eventually.of_forall fun x ↦ by simp [lastL, x.last_val_euclidean])
      have hρ_ae := ae_restrict_nonneg_of_aemeasurable μHE[k] hρ_int.aemeasurable hρ
      refine ⟨hlast_eq ▸ integral_nonneg_of_ae hρ_ae, fun hv0 ↦ ?_⟩
      have hρ0 := (integral_eq_zero_iff_of_nonneg_ae hρ_ae hρ_int).mp (hlast_eq ▸ hv0)
      exact integral_eq_zero_of_ae (hρ0.mono fun x hx ↦ by simp at hx; simp [hx])
    · have hv0 : v = 0 := integral_undef hint; simp [hv0]
  · exact mem_materialCone_spherical v
  · rw [mem_materialCone_hyperbolic_iff]
    by_cases hv : v = 0
    · exact Or.inl hv
    · right
      set μ := (μHE[k] : Measure (ModelSpace .hyperbolic n)).restrict M
      set f : ModelSpace .hyperbolic n → Ambient n := fun x ↦ ρ x • x.val
      have hint : Integrable f μ := by_contra fun hni ↦ hv (integral_undef hni)
      set lastL : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
      set spL := spatialCoordsCLM n
      have hlast_int : Integrable (fun x ↦ ρ x * x.val (Fin.last n)) μ :=
        (lastL.integrable_comp hint).congr (Filter.Eventually.of_forall fun x ↦ by simp [lastL, f])
      have hsp_int : Integrable (fun x ↦ ρ x • spatialCoords x.val) μ :=
        (spL.integrable_comp hint).congr (Filter.Eventually.of_forall fun x ↦ by simp [spL, f])
      have hlast_eq : v (Fin.last n) = ∫ x, ρ x * x.val (Fin.last n) ∂μ := by
        change lastL (∫ x, f x ∂μ) = _
        rw [← lastL.integral_comp_comm hint]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [lastL, f])
      have hsp_eq : spatialCoords v = ∫ x, ρ x • spatialCoords x.val ∂μ := by
        rw [← spatialCoordsCLM_apply, show spatialCoordsCLM n v = spL (∫ x, f x ∂μ) from rfl,
          ← spL.integral_comp_comm hint]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [spL, f])
      have hlt_pt : ∀ x : ModelSpace .hyperbolic n, ‖spatialCoords x.val‖ < x.val (Fin.last n) :=
        fun x ↦ by
          have hs := x.ambientBilin_val_self_hyperbolic
          rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
            TauCeti.minkowskiNormSq_def] at hs
          exact (sq_lt_sq₀ (norm_nonneg _) x.last_val_pos_hyperbolic.le).mp (by linarith)
      set ψ : ModelSpace .hyperbolic n → ℝ :=
        fun x ↦ ρ x * x.val (Fin.last n) - ‖ρ x • spatialCoords x.val‖
      have hψ_int : Integrable ψ μ := hlast_int.sub hsp_int.norm
      have hψ_ae := ae_restrict_nonneg_of_aemeasurable μHE[k] hψ_int.aemeasurable fun x hx ↦ by
        dsimp only [ψ]; rw [norm_smul, Real.norm_of_nonneg (hρ x hx)]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hlt_pt x).le (hρ x hx))
      have hψ_pos : 0 < ∫ x, ψ x ∂μ := by
        refine lt_of_le_of_ne (integral_nonneg_of_ae hψ_ae) (Ne.symm fun h0 ↦ hv ?_)
        have hψ0 := (integral_eq_zero_iff_of_nonneg_ae hψ_ae hψ_int).mp h0
        have hf_ae := hint.aestronglyMeasurable.ae_eq_mk
        set g := hint.aestronglyMeasurable.mk f
        have hS_meas : MeasurableSet {x | g x ≠ 0} :=
          hint.aestronglyMeasurable.stronglyMeasurable_mk.measurable
            isClosed_singleton.measurableSet.compl
        have hS_zero : μ {x | g x ≠ 0} = 0 := by
          rw [Measure.restrict_apply hS_meas, ← Measure.restrict_eq_self _ inter_subset_right]
          refine measure_mono_null (s := {x | g x ≠ 0} ∩ M)
            (t := {x | f x ≠ g x} ∪ {x | ψ x ≠ 0}) (fun x ⟨hxg, hxM⟩ ↦ ?_)
            (measure_union_null (ae_iff.mp hf_ae) (ae_iff.mp hψ0))
          by_cases hfg : f x = g x
          · right; change ψ x ≠ 0
            have hxg' : g x ≠ 0 := hxg
            have hρ_ne : ρ x ≠ 0 := fun h0 ↦ (hfg ▸ hxg') (by simp [f, h0])
            have hρ_pos : 0 < ρ x := lt_of_le_of_ne (hρ x hxM) hρ_ne.symm
            dsimp only [ψ]; rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
            exact (sub_pos.mpr (mul_lt_mul_of_pos_left (hlt_pt x) hρ_pos)).ne'
          · exact Or.inl hfg
        exact integral_eq_zero_of_ae (by
          filter_upwards [hf_ae, compl_mem_ae_iff.mpr hS_zero] with x hxeq hx0
          have hg0 : g x = 0 := not_not.mp hx0
          simpa [f, hg0] using hxeq)
      rw [integral_sub hlast_int hsp_int.norm] at hψ_pos
      have hv_lt : ‖spatialCoords v‖ < v (Fin.last n) :=
        calc ‖spatialCoords v‖ ≤ ∫ x, ‖ρ x • spatialCoords x.val‖ ∂μ :=
              hsp_eq ▸ norm_integral_le_integral_norm _
          _ < ∫ x, ρ x * x.val (Fin.last n) ∂μ := by linarith
          _ = v (Fin.last n) := hlast_eq.symm
      refine ⟨?_, lt_of_le_of_lt (norm_nonneg _) hv_lt⟩
      rw [ambientBilin_hyperbolic_eq_lorentzForm, TauCeti.lorentzForm_self,
        TauCeti.minkowskiNormSq_def]
      nlinarith [norm_nonneg (spatialCoords v)]

/-- Bundled material vector $\int_{M^k} \rho \mathbf{r}\, \mathrm{d}V_k \in \mathbb{R}^+
\mathbb{X}^n$ for any nonnegative density `ρ` on `M`. -/
def manifoldMassVec (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ M, 0 ≤ ρ x) : MaterialVec G n :=
  ⟨manifoldIntegralVec G k M ρ, manifoldIntegralVec_mem_materialCone hρ⟩

theorem manifoldMassVec_def (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    manifoldMassVec G k M ρ hρ =
      ⟨manifoldIntegralVec G k M ρ, manifoldIntegralVec_mem_materialCone hρ⟩ := by rfl

@[simp, grind =] theorem vec_manifoldMassVec (G : GeometryKind) {n : ℕ} (k : ℕ)
    (M : Set (ModelSpace G n)) (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    (manifoldMassVec G k M ρ hρ).vec = manifoldIntegralVec G k M ρ := by rfl

@[simp, grind =] theorem manifoldMassVec_empty (G : GeometryKind) {n : ℕ} (k : ℕ)
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ (∅ : Set (ModelSpace G n)), 0 ≤ ρ x := by simp) :
    manifoldMassVec G k ∅ ρ hρ = 0 :=
  MaterialVec.ext (manifoldIntegralVec_empty G k ρ)

/-- Finite-union additivity of `manifoldMassVec` for a.e.-disjoint sets. -/
theorem manifoldMassVec_union {G : GeometryKind} {n : ℕ} {k : ℕ}
    {M₁ M₂ : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hρ : ∀ x ∈ M₁ ∪ M₂, 0 ≤ ρ x)
    (hdisj : AEDisjoint μHE[k] M₁ M₂) (hM₂ : NullMeasurableSet M₂ μHE[k])
    (h₁ : IntegrableOn (fun x ↦ ρ x • x.val) M₁ μHE[k])
    (h₂ : IntegrableOn (fun x ↦ ρ x • x.val) M₂ μHE[k]) :
    manifoldMassVec G k (M₁ ∪ M₂) ρ hρ =
      manifoldMassVec G k M₁ ρ (fun x hx ↦ hρ x (Or.inl hx)) +
        manifoldMassVec G k M₂ ρ (fun x hx ↦ hρ x (Or.inr hx)) :=
  MaterialVec.ext (manifoldIntegralVec_union hdisj hM₂ h₁ h₂)

/-- Centered mass $m_{\mathrm{cen}}(M^k, \rho)$ of the canonical integral material vector
(Subsection 4.1). -/
def manifoldCenteredMass (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ M, 0 ≤ ρ x) : ℝ :=
  (manifoldMassVec G k M ρ hρ).mass

theorem manifoldCenteredMass_def (G : GeometryKind) {n : ℕ} (k : ℕ) (M : Set (ModelSpace G n))
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    manifoldCenteredMass G k M ρ hρ = (manifoldMassVec G k M ρ hρ).mass := by rfl

theorem manifoldCenteredMass_nonneg {G : GeometryKind} {n : ℕ} {k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ} (hρ : ∀ x ∈ M, 0 ≤ ρ x) :
    0 ≤ manifoldCenteredMass G k M ρ hρ :=
  (manifoldMassVec G k M ρ hρ).mass_nonneg

@[simp, grind =] theorem manifoldCenteredMass_empty (G : GeometryKind) {n : ℕ} (k : ℕ)
    (ρ : ModelSpace G n → ℝ) (hρ : ∀ x ∈ (∅ : Set (ModelSpace G n)), 0 ≤ ρ x := by simp) :
    manifoldCenteredMass G k ∅ ρ hρ = 0 := by simp [manifoldCenteredMass_def]

/-- On any bounded subset `M ⊆ ModelSpace G n`, scalar integrability `IntegrableOn ρ M μHE[k]`
automatically implies vector integrability `IntegrableOn (fun x ↦ ρ x • x.val) M μHE[k]`. -/
theorem integrableOn_smul_val_of_isBounded {G : GeometryKind} {n : ℕ} {k : ℕ}
    {M : Set (ModelSpace G n)} {ρ : ModelSpace G n → ℝ}
    (hbdd : IsBounded M) (hint : IntegrableOn ρ M μHE[k]) :
    IntegrableOn (fun x ↦ ρ x • x.val) M μHE[k] := by
  obtain ⟨C, hC⟩ :=
    (hbdd.isCompact_closure.image ModelSpace.continuous_val).isBounded.exists_pos_norm_le
  have hae := ae_restrict_nonneg_of_aemeasurable (μHE[k] : Measure (ModelSpace G n)) (s := M)
    (continuous_const.sub (continuous_norm.comp ModelSpace.continuous_val)).measurable.aemeasurable
    fun x hx ↦ sub_nonneg.mpr (hC.2 x.val (mem_image_of_mem _ (subset_closure hx)))
  refine (hint.norm.mul_const C).mono'
    (hint.aestronglyMeasurable.smul ModelSpace.continuous_val.aestronglyMeasurable) ?_
  filter_upwards [hae] with x hx
  rw [norm_smul]; exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hx) (norm_nonneg _)

/-- In Euclidean geometry $\mathbb{E}^n$, for any bounded set `M` with `IntegrableOn ρ M μHE[k]`,
the centered mass equals the total mass: $m_{\mathrm{cen}}(M^k, \rho) = m_{\mathrm{tot}}(M^k,
\rho)$. -/
theorem manifoldTotalMass_euclidean_eq_manifoldCenteredMass {n : ℕ} {k : ℕ}
    {M : Set (ModelSpace .euclidean n)} {ρ : ModelSpace .euclidean n → ℝ}
    (hρ : ∀ x ∈ M, 0 ≤ ρ x) (hbdd : IsBounded M) (hint : IntegrableOn ρ M μHE[k]) :
    manifoldTotalMass .euclidean k M ρ = manifoldCenteredMass .euclidean k M ρ hρ := by
  have hint_vec := integrableOn_smul_val_of_isBounded hbdd hint
  rw [manifoldCenteredMass_def, MaterialVec.mass_euclidean, vec_manifoldMassVec,
    manifoldIntegralVec_def, manifoldTotalMass_def]
  set lastL : Ambient n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)
  change ∫ x in M, ρ x ∂μHE[k] = lastL (∫ x in M, ρ x • x.val ∂μHE[k])
  rw [← lastL.integral_comp_comm hint_vec]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun x ↦ by simp [lastL, x.last_val_euclidean])

end Papers.arxiv_2412_03080
