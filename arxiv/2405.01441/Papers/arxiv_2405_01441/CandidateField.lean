module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.MomentAssumption
public import Papers.arxiv_2405_01441.PoincareKorn

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Moment Consequences, Antisymmetric Moment Matrix, and Extremal Candidate Fields

Moment-assumption consequences for the antisymmetric $L^2(\mu)$ projection, the quadratic
extremal candidate field $u(x) = (1 - x_j^2) e_i + x_i x_j e_j$, and the sharp lower bound
$C_{PK}(\mu) \ge 1$ in dimension $n \ge 2$ for Thomas A. Courtade and Max Fathi, *Stability of
the Poincaré--Korn inequality* (`arXiv:2405.01441v1`, `main.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.momentAntisymMatrix`,
  `Papers.arxiv_2405_01441.antisymProj_eq_momentAntisymMatrix`: explicit skew-symmetric moment
  matrix representing `antisymProj μ u` under `MomentAssumption μ`.
- `Papers.arxiv_2405_01441.candidateField`,
  `Papers.arxiv_2405_01441.isAdmissiblePKField_candidateField`,
  `Papers.arxiv_2405_01441.antisymProj_candidateField`,
  `Papers.arxiv_2405_01441.symGrad_candidateField_coord`,
  `Papers.arxiv_2405_01441.eucHsInner_symGrad_candidateField`,
  `Papers.arxiv_2405_01441.eucHsSq_symGrad_candidateField`,
  `Papers.arxiv_2405_01441.integral_norm_candidateField_sq`,
  `Papers.arxiv_2405_01441.two_mul_integral_eucHsSq_symGrad_candidateField`: quadratic
  candidate field and its $L^2(\mu)$ and symmetrized-gradient norms.
- `Papers.arxiv_2405_01441.one_le_poincareKornConstant`,
  `Papers.arxiv_2405_01441.one_le_toReal_poincareKornConstant`: lower bound $C_{PK}(\mu) \ge 1$.

## Source correspondence

- Proposition 3 (`\label{prop:MomentImplications}`, `main.tex` lines 314--376).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2405_01441

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Local $L^2(\mu)$ and Coordinate Helpers -/

private lemma integrable_sq_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) : Integrable (fun x ↦ f x ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {f g : E → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2])

private lemma integrable_mul_of_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ f x * g x) μ := by
  refine (((integrable_sq_of_memLp_two hf).add (integrable_sq_of_memLp_two hg)).const_mul
    (1 / 2 : ℝ)).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

private lemma memLp_smul_vec {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) (v : E) :
    MemLp (fun x ↦ f x • v) 2 μ :=
  hf.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

private lemma ite_zero_mul (P : Prop) [Decidable P] (a b : ℝ) :
    (if P then a else 0) * b = if P then a * b else 0 := by by_cases h : P <;> simp [h]

private lemma sum_ite_eq_pair {n : ℕ} (a b : Fin n) (f : Fin n → Fin n → ℝ) :
    (∑ k : Fin n, ∑ l : Fin n, if a = k ∧ b = l then f k l else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun k _ hka ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hka.symm])
    (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb.symm])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

private lemma inner_toEuclideanCLM_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (EuclideanSpace.single l 1),
        EuclideanSpace.single k 1⟫_ℝ = M k l := by
  rw [EuclideanSpace.inner_single_right, one_mul, Matrix.toEuclideanCLM_apply_apply,
    Finset.sum_eq_single l (fun m _ hml ↦ by simp [hml])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]; simp

/-! ### 2. Antisymmetric Moment Matrix Projection -/

section MomentImplications

/-- Skew-symmetric moment matrix $A_u = \frac{1}{2} \int (u(x) x^T - x u(x)^T)\,d\mu(x)$
representing the $L^2(\mu)$-projection onto $\mathcal{A}$ under isotropy. -/
def momentAntisymMatrix {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ (1 / 2 : ℝ) * ∫ x, (u x k * x l - x k * u x l) ∂μ

/-- Definitional unfolding of `momentAntisymMatrix`. -/
theorem momentAntisymMatrix_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    momentAntisymMatrix μ u =
      Matrix.of fun k l ↦ (1 / 2 : ℝ) * ∫ x, (u x k * x l - x k * u x l) ∂μ := by rfl

@[simp, grind =]
theorem momentAntisymMatrix_apply {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    momentAntisymMatrix μ u k l = (1 / 2 : ℝ) * ∫ x, (u x k * x l - x k * u x l) ∂μ := by rfl

/-- Skew-symmetry of `momentAntisymMatrix`: $(A_u)^T = -A_u$. -/
theorem momentAntisymMatrix_transpose {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (momentAntisymMatrix μ u).transpose = -momentAntisymMatrix μ u := by
  ext k l; simp only [Matrix.transpose_apply, Matrix.neg_apply, momentAntisymMatrix_apply]
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ u x l * x k - x l * u x k) =
    fun x ↦ -(u x k * x l - x k * u x l) by ext x; ring, integral_neg]; ring

/-- The continuous linear endomorphism of `momentAntisymMatrix μ u` lies in
`antisymCLMSubmodule`. -/
theorem toEuclideanCLM_momentAntisymMatrix_mem {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (momentAntisymMatrix μ u) ∈
      antisymCLMSubmodule (EuclideanSpace ℝ (Fin n)) :=
  (toEuclideanCLM_mem_antisymCLMSubmodule_iff _).mpr (momentAntisymMatrix_transpose μ u)

/-- Under `MomentAssumption μ`, the $L^2(\mu)$-projection `antisymProj μ u` of $u \in L^2(\mu)$
onto $\mathcal{A}$ is induced by `momentAntisymMatrix μ u`. -/
theorem antisymProj_eq_momentAntisymMatrix {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp u 2 μ) :
    antisymProj μ u = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (momentAntisymMatrix μ u) := by
  symm
  obtain ⟨B, hB_eq⟩ : ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      B = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (momentAntisymMatrix μ u) := ⟨_, rfl⟩
  rw [← hB_eq]
  refine eq_antisymProj_of_isProbIsotropicMeasure hμ.isProbIsotropicMeasure hu
    (hB_eq ▸ toEuclideanCLM_momentAntisymMatrix_mem μ u) fun A hA ↦ ?_
  have hB_lp : MemLp (fun x ↦ B x) 2 μ := hμ.memLp_id_two.continuousLinearMap_comp B
  have hA_lp : MemLp (fun x ↦ A x) 2 μ := hμ.memLp_id_two.continuousLinearMap_comp A
  rw [show (fun x ↦ ⟪u x - B x, A x⟫_ℝ) = fun x ↦ ⟪u x, A x⟫_ℝ - ⟪B x, A x⟫_ℝ from
    funext fun _ ↦ inner_sub_left _ _ _,
    integral_sub (integrable_inner_of_memLp_two hu hA_lp)
      (integrable_inner_of_memLp_two hB_lp hA_lp), sub_eq_zero]
  obtain ⟨M, rfl⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ,
      A = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M :=
    ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm A,
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply A).symm⟩
  have hM_skew : M.transpose = -M := (toEuclideanCLM_mem_antisymCLMSubmodule_iff M).mp hA
  have hM_entry (k l : Fin n) : M l k = -M k l := by
    have h := congrFun (congrFun hM_skew k) l; rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have hint_prod (k l : Fin n) : Integrable (fun x ↦ u x k * x l) μ :=
    integrable_mul_of_memLp_two (hu.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k))
      (hμ.memLp_id_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) l))
  have hint_entry (k l : Fin n) :
      Integrable (fun x ↦ ((1 / 2 : ℝ) * (u x k * x l - x k * u x l)) * M k l) μ :=
    (((hint_prod k l).sub ((hint_prod l k).congr (ae_of_all _ fun x ↦ by dsimp; ring))).const_mul
      (1 / 2 : ℝ)).mul_const (M k l)
  rw [integral_inner_clm_eq_eucHsInner hμ.isProbIsotropicMeasure B
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M), eucHsInner_euclideanSpace]
  have hrhs : ∑ k : Fin n, ∑ l : Fin n,
        ⟪B (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ *
          ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M (EuclideanSpace.single l 1),
            EuclideanSpace.single k 1⟫_ℝ =
      ∫ x, ∑ k : Fin n, ∑ l : Fin n,
        ((1 / 2 : ℝ) * (u x k * x l - x k * u x l)) * M k l ∂μ := by
    refine (Finset.sum_congr rfl fun k _ ↦ (Finset.sum_congr rfl fun l _ ↦ ?_).trans
      (integral_finsetSum _ fun l _ ↦ hint_entry k l).symm).trans
      (integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_entry k l).symm
    rw [hB_eq, inner_toEuclideanCLM_single, inner_toEuclideanCLM_single,
      momentAntisymMatrix_apply, ← integral_const_mul, ← integral_mul_const]
  rw [hrhs]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hsplit : ∑ k : Fin n, ∑ l : Fin n, ((1 / 2 : ℝ) * (u x k * x l - x k * u x l)) * M k l =
      (1 / 2 : ℝ) * (∑ k : Fin n, ∑ l : Fin n, u x k * x l * M k l) -
        (1 / 2 : ℝ) * ∑ k : Fin n, ∑ l : Fin n, x k * u x l * M k l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hswap : ∑ k : Fin n, ∑ l : Fin n, x k * u x l * M k l =
      -(∑ k : Fin n, ∑ l : Fin n, u x k * x l * M k l) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hM_entry k l]; ring
  have hinner : ⟪u x, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M x⟫_ℝ =
      ∑ k : Fin n, ∑ l : Fin n, u x k * x l * M k l := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Moment matrix representation of `antisymProj μ u` for $u \in \mathcal{C}(\mu)$. -/
theorem IsAdmissiblePKField.antisymProj_eq_momentAntisymMatrix {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : IsAdmissiblePKField μ u) :
    antisymProj μ u = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (momentAntisymMatrix μ u) :=
  Papers.arxiv_2405_01441.antisymProj_eq_momentAntisymMatrix hμ hu.memLp

/-! ### 3. Extremal Candidate Field and Lower Bound $C_{PK}(\mu) \ge 1$ -/

/-- Quadratic extremal candidate field $u(x) = (1 - x_j^2) e_i + x_i x_j e_j$ attaining
$C_{PK}(\gamma) = 1$ for $i \neq j$. -/
def candidateField {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 - x j ^ 2) • EuclideanSpace.single i 1 + (x i * x j) • EuclideanSpace.single j 1

/-- Definitional unfolding of `candidateField`. -/
theorem candidateField_def {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    candidateField i j x =
      (1 - x j ^ 2) • EuclideanSpace.single i 1 + (x i * x j) • EuclideanSpace.single j 1 := by
  rfl

/-- Coordinate formula $u_k(x) = \delta_{ik}(1 - x_j^2) + \delta_{jk} x_i x_j$. -/
@[simp, grind =]
theorem candidateField_apply {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    candidateField i j x k =
      (if i = k then 1 else 0) * (1 - x j ^ 2) + (if j = k then 1 else 0) * (x i * x j) := by
  simp only [candidateField_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik; subst hjk; simp [mul_comm]
  · subst hik; simp [hjk, Ne.symm hjk]
  · subst hjk; simp [hik, Ne.symm hik]
  · simp [hik, hjk, Ne.symm hik, Ne.symm hjk]

private lemma hasFDerivAt_candidateField {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (candidateField i j)
      (((-2 * x j) • EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i 1) +
        (x j • EuclideanSpace.proj (𝕜 := ℝ) i + x i • EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
          (EuclideanSpace.single j 1)) x := by
  let pi := EuclideanSpace.proj (𝕜 := ℝ) i
  let pj := EuclideanSpace.proj (𝕜 := ℝ) j
  have hpi (v : EuclideanSpace ℝ (Fin n)) : pi v = v i := rfl
  have hpj (v : EuclideanSpace ℝ (Fin n)) : pj v = v j := rfl
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - (pj y) ^ 2) ((-2 * x j) • pj) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub ((pj.hasFDerivAt (x := x)).pow 2)).congr_fderiv <| by
      ext v; simp only [FunLike.coe_sub, Pi.sub_apply, zero_apply, two_nsmul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, hpj]; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ pi y * pj y)
      (x j • pi + x i • pj) x :=
    ((pi.hasFDerivAt (x := x)).mul (pj.hasFDerivAt (x := x))).congr_fderiv <| by
      ext v; simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hpi, hpj]; ring
  exact (h1.smul_const (EuclideanSpace.single i 1)).add
    (h2.smul_const (EuclideanSpace.single j 1))

/-- `candidateField i j` is differentiable everywhere on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_candidateField {n : ℕ} (i j : Fin n) :
    Differentiable ℝ (candidateField i j) :=
  fun x ↦ (hasFDerivAt_candidateField i j x).differentiableAt

/-- Coordinate entries of $\nabla_s(\text{candidateField } i\ j)$:
$[\nabla_s u(x)]_{k\ell} = \delta_{j\ell}\delta_{jk} x_i -
(\delta_{ik}\delta_{j\ell} + \delta_{i\ell}\delta_{jk}) \frac{x_j}{2}$. -/
theorem symGrad_candidateField_coord {n : ℕ} (i j k l : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪symGrad (candidateField i j) x (EuclideanSpace.single l 1),
        EuclideanSpace.single k 1⟫_ℝ =
      (if j = l ∧ j = k then x i else 0) -
        ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) * (x j / 2) := by
  have hproj (m r : Fin n) :
      EuclideanSpace.proj (𝕜 := ℝ) m (EuclideanSpace.single r (1 : ℝ)) =
        if r = m then 1 else 0 := by
    change (EuclideanSpace.single r (1 : ℝ)) m = if r = m then 1 else 0; simp [eq_comm]
  rw [inner_symGrad, (hasFDerivAt_candidateField i j x).fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hproj, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, EuclideanSpace.inner_single_right,
    PiLp.single_apply]
  by_cases hik : i = k <;> by_cases hil : i = l <;>
    by_cases hjk : j = k <;> by_cases hjl : j = l <;> simp_all <;> ring

/-- Hilbert--Schmidt pairing of $\nabla_s(\text{candidateField } i\ j)(x)$ with an arbitrary
continuous linear endomorphism $T$. -/
theorem eucHsInner_symGrad_candidateField {n : ℕ} (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    eucHsInner (symGrad (candidateField i j) x) T =
      x i * ⟪T (EuclideanSpace.single j 1), EuclideanSpace.single j 1⟫_ℝ -
        (x j / 2) * (⟪T (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ +
          ⟪T (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ) := by
  let t (k l : Fin n) : ℝ := ⟪T (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ
  rw [eucHsInner_euclideanSpace]
  have hpt (k l : Fin n) :
      ⟪symGrad (candidateField i j) x (EuclideanSpace.single l 1),
          EuclideanSpace.single k 1⟫_ℝ * t k l =
        ((if j = k ∧ j = l then x i * t k l else 0) -
          (if i = k ∧ j = l then 1 * ((x j / 2) * t k l) else 0)) -
          (if j = k ∧ i = l then 1 * ((x j / 2) * t k l) else 0) := by
    have h1 : (if j = l ∧ j = k then x i else 0) = if j = k ∧ j = l then x i else 0 := by
      by_cases hjk : j = k <;> by_cases hjl : j = l <;> simp [hjk, hjl]
    have h3 : (if i = l ∧ j = k then (1 : ℝ) else 0) = if j = k ∧ i = l then 1 else 0 := by
      by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [hjk, hil]
    rw [symGrad_candidateField_coord, h1, h3]
    calc ((if j = k ∧ j = l then x i else 0) -
            ((if i = k ∧ j = l then (1 : ℝ) else 0) +
              (if j = k ∧ i = l then (1 : ℝ) else 0)) * (x j / 2)) * t k l
        = ((if j = k ∧ j = l then x i else 0) * t k l -
            (if i = k ∧ j = l then (1 : ℝ) else 0) * ((x j / 2) * t k l)) -
            (if j = k ∧ i = l then (1 : ℝ) else 0) * ((x j / 2) * t k l) := by ring
      _ = ((if j = k ∧ j = l then x i * t k l else 0) -
            (if i = k ∧ j = l then 1 * ((x j / 2) * t k l) else 0)) -
            (if j = k ∧ i = l then 1 * ((x j / 2) * t k l) else 0) := by
          rw [ite_zero_mul, ite_zero_mul, ite_zero_mul]
  simp_rw [show ∀ k l, ⟪symGrad (candidateField i j) x (EuclideanSpace.single l 1),
      EuclideanSpace.single k 1⟫_ℝ *
    ⟪T (EuclideanSpace.single l 1), EuclideanSpace.single k 1⟫_ℝ = _ from hpt,
    Finset.sum_sub_distrib, sum_ite_eq_pair]
  dsimp only [t]; ring

/-- Pointwise squared Hilbert--Schmidt norm of `symGrad (candidateField i j)` when $i \neq j$:
$\|\nabla_s u(x)\|_{\mathrm{HS}}^2 = x_i^2 + \frac{1}{2} x_j^2$. -/
theorem eucHsSq_symGrad_candidateField {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.eucHsSq (symGrad (candidateField i j) x) = x i ^ 2 + (1 / 2 : ℝ) * x j ^ 2 := by
  rw [← eucHsInner_self_eq_eucHsSq, eucHsInner_symGrad_candidateField,
    symGrad_candidateField_coord, symGrad_candidateField_coord, symGrad_candidateField_coord]
  simp only [hij, hij.symm, and_self, and_true, and_false, ↓reduceIte]; ring

private lemma memLp_candidateField {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) (i j : Fin n) : MemLp (candidateField i j) 2 μ := by
  have := hμ.isProbabilityMeasure
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - x j ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖1 - x j ^ 2‖ ^ 2) =
      fun x ↦ (1 - 2 * (x j * x j)) + x j ^ 4 by ext x; rw [Real.norm_eq_abs, sq_abs]; ring]
    exact ((integrable_const 1).sub ((hμ.integrable_mul_eval j j).const_mul 2)).add
      (hμ.integrable_pow_four_eval j)
  have h2 : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr <|
      (hμ.integrable_sq_mul_sq_eval i j).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs]; ring)
  exact (memLp_smul_vec h1 (EuclideanSpace.single i 1)).add
    (memLp_smul_vec h2 (EuclideanSpace.single j 1))

/-- Under `MomentAssumption μ` and $i \neq j$, `candidateField i j` belongs to
$\mathcal{C}(\mu)$. -/
theorem isAdmissiblePKField_candidateField {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) {i j : Fin n} (hij : i ≠ j) :
    IsAdmissiblePKField μ (candidateField i j) := by
  have := hμ.isProbabilityMeasure
  rw [isAdmissiblePKField_iff]
  refine ⟨differentiable_candidateField i j, memLp_candidateField hμ i j, ?_, ?_⟩
  · have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x j ^ 2) μ :=
      (hμ.integrable_mul_eval j j).congr (ae_of_all _ fun x ↦ by dsimp; ring)
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 - x j ^ 2) • EuclideanSpace.single (𝕜 := ℝ) i 1) μ :=
      ((integrable_const 1).sub hsq).smul_const _
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (x i * x j) • EuclideanSpace.single (𝕜 := ℝ) j 1) μ :=
      (hμ.integrable_mul_eval i j).smul_const _
    have hmean1 : ∫ x : EuclideanSpace ℝ (Fin n), (1 - x j ^ 2) ∂μ = 0 := by
      rw [integral_sub (integrable_const 1) hsq, integral_const, hμ.integral_eval_sq j]; simp
    have hmean2 : ∫ x : EuclideanSpace ℝ (Fin n), x i * x j ∂μ = 0 := by
      simp [hμ.integral_mul_eval i j, hij]
    simp_rw [candidateField_def]
    rw [integral_add hint1 hint2, integral_smul_const, integral_smul_const,
      hmean1, hmean2, zero_smul, zero_smul, add_zero]
  · rw [memLp_symGrad_two_iff_integrable_eucHsSq]; simp_rw [eucHsSq_symGrad_candidateField hij]
    exact ((hμ.integrable_mul_eval i i).congr (ae_of_all _ fun x ↦ by dsimp; ring)).add
      (((hμ.integrable_mul_eval j j).congr (ae_of_all _ fun x ↦ by dsimp; ring)).const_mul
        (1 / 2 : ℝ))

/-- Under `MomentAssumption μ`, `antisymProj μ (candidateField i j) = 0`. -/
theorem antisymProj_candidateField {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) (i j : Fin n) : antisymProj μ (candidateField i j) = 0 := by
  rw [antisymProj_eq_momentAntisymMatrix hμ (memLp_candidateField hμ i j)]
  suffices hM : momentAntisymMatrix μ (candidateField i j) = 0 by rw [hM, map_zero]
  ext k l; rw [momentAntisymMatrix_apply, Matrix.zero_apply]
  have hprod_zero (r s : Fin n) : ∫ x, candidateField i j x r * x s ∂μ = 0 := by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (if i = r then (1 : ℝ) else 0) * x s -
          (if i = r then (1 : ℝ) else 0) * (x j * x j * x s)) μ :=
      ((hμ.integrable_eval s).const_mul _).sub ((hμ.integrable_mul_three_eval j j s).const_mul _)
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (if j = r then (1 : ℝ) else 0) * (x i * x j * x s)) μ :=
      (hμ.integrable_mul_three_eval i j s).const_mul _
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ candidateField i j x r * x s) =
      fun x ↦ ((if i = r then (1 : ℝ) else 0) * x s -
        (if i = r then (1 : ℝ) else 0) * (x j * x j * x s)) +
        (if j = r then (1 : ℝ) else 0) * (x i * x j * x s) by
          ext x; rw [candidateField_apply]; ring,
      integral_add h1 h2, integral_sub ((hμ.integrable_eval s).const_mul _)
        ((hμ.integrable_mul_three_eval j j s).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hμ.integral_eval s, hμ.integral_mul_three_eval j j s, hμ.integral_mul_three_eval i j s]
    ring
  have hint_prod (r s : Fin n) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ candidateField i j x r * x s) μ :=
    integrable_mul_of_memLp_two
      ((memLp_candidateField hμ i j).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) r))
      (hμ.memLp_id_two.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) s))
  have hcomm : (fun x : EuclideanSpace ℝ (Fin n) ↦ x k * candidateField i j x l) =
      fun x ↦ candidateField i j x l * x k := by ext x; ring
  rw [integral_sub (hint_prod k l) (hcomm ▸ hint_prod l k), hcomm,
    hprod_zero k l, hprod_zero l k, sub_self, mul_zero]

/-- Under `MomentAssumption μ` and $i \neq j$, the squared $L^2(\mu)$ norm of
`candidateField i j` equals $3$. -/
theorem integral_norm_candidateField_sq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : MomentAssumption μ) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, ‖candidateField i j x‖ ^ 2 ∂μ = 3 := by
  have := hμ.isProbabilityMeasure
  have hnorm (x : EuclideanSpace ℝ (Fin n)) :
      ‖candidateField i j x‖ ^ 2 = (1 - 2 * x j ^ 2) + (x i ^ 2 + x j ^ 2) * x j ^ 2 := by
    rw [candidateField_def, norm_add_sq_real]
    have horth : ⟪(1 - x j ^ 2) • EuclideanSpace.single (𝕜 := ℝ) i 1,
        (x i * x j) • EuclideanSpace.single (𝕜 := ℝ) j 1⟫_ℝ = 0 := by
      simp [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_right, hij]
    rw [horth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      show ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 by simp,
      show ‖EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)‖ = 1 by simp,
      mul_one, mul_one, sq_abs, sq_abs]; ring
  simp_rw [hnorm]
  have hsq_j : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x j ^ 2) μ :=
    (hμ.integrable_mul_eval j j).congr (ae_of_all _ fun x ↦ by dsimp; ring)
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - 2 * x j ^ 2) μ :=
    (integrable_const 1).sub (hsq_j.const_mul 2)
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i ^ 2 + x j ^ 2) * x j ^ 2) μ :=
    ((hμ.integrable_sq_mul_sq_eval i j).add (hμ.integrable_pow_four_eval j)).congr
      (ae_of_all _ fun x ↦ by dsimp; ring)
  rw [integral_add h1 h2, integral_sub (integrable_const 1) (hsq_j.const_mul 2),
    integral_const, integral_const_mul, hμ.integral_eval_sq j,
    hμ.integral_add_sq_mul_sq_eval hij]; simp; norm_num

/-- Under `MomentAssumption μ` and $i \neq j$,
$2 \int \|\nabla_s(\text{candidateField } i\ j)(x)\|_{\mathrm{HS}}^2\,d\mu = 3$. -/
theorem two_mul_integral_eucHsSq_symGrad_candidateField {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) {i j : Fin n}
    (hij : i ≠ j) :
    2 * ∫ x, TauCeti.PDE.eucHsSq (symGrad (candidateField i j) x) ∂μ = 3 := by
  simp_rw [eucHsSq_symGrad_candidateField hij]
  have hsq_i : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i ^ 2) μ :=
    (hμ.integrable_mul_eval i i).congr (ae_of_all _ fun x ↦ by dsimp; ring)
  have hsq_j : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x j ^ 2) μ :=
    (hμ.integrable_mul_eval j j).congr (ae_of_all _ fun x ↦ by dsimp; ring)
  rw [integral_add hsq_i (hsq_j.const_mul (1 / 2 : ℝ)), integral_const_mul,
    hμ.integral_eval_sq i, hμ.integral_eval_sq j]; norm_num

/-- **Sharp lower bound under the moment assumption**: in dimension $n \ge 2$, every measure $\mu$
satisfying `MomentAssumption μ` has $C_{PK}(\mu) \ge 1$. -/
theorem one_le_poincareKornConstant {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ) :
    1 ≤ poincareKornConstant μ := by
  refine le_poincareKornConstant fun C hC ↦ ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hu := isAdmissiblePKField_candidateField hμ hij
  have hpk := (poincareKornInequality_iff_of_memLp_id hμ.memLp_id_two).mp hC
    (candidateField i₀ i₁) hu
  rw [← integral_norm_sub_antisymProj_sq_eq_iInf hμ.memLp_id_two hu.memLp,
    antisymProj_candidateField hμ i₀ i₁] at hpk
  simp only [zero_apply, sub_zero] at hpk
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by
    nlinarith [integral_norm_candidateField_sq hμ hij,
      two_mul_integral_eucHsSq_symGrad_candidateField hμ hij]
  exact_mod_cast hC1

/-- Real-valued form of `one_le_poincareKornConstant` when `poincareKornConstant μ ≠ ⊤`. -/
theorem one_le_toReal_poincareKornConstant {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    (hfin : poincareKornConstant μ ≠ ⊤) : 1 ≤ (poincareKornConstant μ).toReal := by
  simpa using ENNReal.toReal_mono hfin (one_le_poincareKornConstant hn hμ)

end MomentImplications

end Papers.arxiv_2405_01441
