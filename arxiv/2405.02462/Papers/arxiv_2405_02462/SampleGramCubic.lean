module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02462.ExpectedError
public import Papers.arxiv_2405_02462.GaussianHigherMoments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cubic and Mixed Trace Sample-Gram Moment Identities

Establishes integrability and exact expectations under `X ~ matrixNormalMeasure 0 1 1` for all
dimensions `n N : ℕ` (including `N = 0, 1, 2`), under standard Lean axioms:
* `𝔼[Q³]` and `𝔼[tr(B Q³)]` (Identity 15),
* `𝔼[tr(Q) bᵀ Q b]` and `𝔼[tr(Q) bᵀ Q² b]` (Identities 13–14, 17–18, §6.2.5),
* `𝔼[tr(B Q B Q)]`, `𝔼[tr(B Q B Q²)]`, `𝔼[tr(B Q)²]`, `𝔼[tr(B Q) tr(B Q²)]`
  (Identities 22–23, 25–26, §6.2.1, §6.2.3).

## Source correspondence

* `arXiv:2405.02462v1` (`ex_article.tex`):
  Appendix 6.1 Identities 13–15, 17–18, 22–23, 25–26 (`\label{sec:identities}`, lines 595–627)
  and Appendix 6.2 proofs (lines 642–651, 734–752, 808–816).
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (matrixNormalMeasure)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

variable {n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Sum-partition helpers over `Fin N` -/

private lemma card_erase_fin (r : Fin N) : ((Finset.univ.erase r).card : ℝ) = (N : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (Fin.pos r), Nat.cast_one]

private lemma card_erase_erase_fin {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
    (((Finset.univ.erase r).erase s).card : ℝ) = (N : ℝ) - 2 := by
  have h2 : 2 ≤ N := by
    have hc := Finset.card_le_univ ({r, s} : Finset (Fin N))
    rwa [Finset.card_pair (Finset.mem_erase.mp hs).1.symm, Fintype.card_fin] at hc
  rw [Finset.card_erase_of_mem hs, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub h2]; norm_num

private lemma sum_two_eval {f : Fin N → Fin N → ℝ} {c1 c2 : ℝ}
    (h1 : ∀ r, f r r = c1) (h2 : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s = c2) :
    (∑ r : Fin N, ∑ s : Fin N, f r s) = (N : ℝ) * c1 + (N : ℝ) * ((N : ℝ) - 1) * c2 := by
  have hrow (r : Fin N) : (∑ s : Fin N, f r s) = c1 + ((N : ℝ) - 1) * c2 := by
    rw [← Finset.add_sum_erase Finset.univ (f r) (Finset.mem_univ r), h1 r,
      Finset.sum_congr rfl fun s hs ↦ h2 r s hs, Finset.sum_const, nsmul_eq_mul, card_erase_fin]
  simp [hrow]; ring

private lemma sum_three_eval {f : Fin N → Fin N → Fin N → ℝ} {c1 c2 c3 c4 c5 : ℝ}
    (h1 : ∀ r, f r r r = c1) (h2 : ∀ r, ∀ t ∈ Finset.univ.erase r, f r r t = c2)
    (h3 : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s r = c3)
    (h4 : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s s = c4)
    (h5 : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s t = c5) :
    (∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, f r s t) =
      (N : ℝ) * c1 + (N : ℝ) * ((N : ℝ) - 1) * (c2 + c3 + c4) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * c5 := by
  rw [sum_two_eval (f := fun r s ↦ ∑ t : Fin N, f r s t)
      (c1 := c1 + ((N : ℝ) - 1) * c2) (c2 := c3 + c4 + ((N : ℝ) - 2) * c5) (fun r ↦ by
    rw [← Finset.add_sum_erase Finset.univ (f r r) (Finset.mem_univ r), h1 r,
      Finset.sum_congr rfl fun t ht ↦ h2 r t ht, Finset.sum_const, nsmul_eq_mul,
      card_erase_fin]) (fun r s hs ↦ by
    rw [← Finset.add_sum_erase Finset.univ (f r s) (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) (f r s) hs, h3 r s hs, h4 r s hs,
      Finset.sum_congr rfl fun t ht ↦ h5 r s hs t ht, Finset.sum_const, nsmul_eq_mul,
      card_erase_erase_fin hs]; ring)]; ring

/-! ### 2. `MemLp`, integrability, and column-independence machinery -/

private lemma memLp_mul_of_eq {f g : Ω → ℝ} {p q : ℝ≥0} (hp : p ≠ 0)
    (hf : MemLp f q P) (hg : MemLp g q P) (hq : q = 2 * p := by first | rfl | norm_num) :
    MemLp (fun ω ↦ f ω * g ω) p P := by
  subst hq
  have hsum : (2 * p)⁻¹ + (2 * p)⁻¹ = p⁻¹ := by
    have h2 : (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ = 1 := by norm_num
    rw [mul_inv, ← add_mul, h2, one_mul]
  exact hf.fun_mul hg (hpqr := ⟨by
    rw [← ENNReal.coe_inv (mul_ne_zero two_ne_zero hp), ← ENNReal.coe_inv hp,
      ← ENNReal.coe_add, hsum]⟩)

private lemma integrable_mul_221 {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  memLp_one_iff_integrable.mp (memLp_mul_of_eq one_ne_zero hf hg)

private lemma memLp_entry [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (i : Fin n) (r : Fin N) (p : ℝ≥0) :
    MemLp (fun ω ↦ X ω i r) p P :=
  (((hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun).mp hX).2 i r).memLp
    (memLp_id_gaussianReal p)

private lemma memLp_matrix_mul {A B : Ω → Matrix (Fin n) (Fin n) ℝ} {p q : ℝ≥0} (hp : p ≠ 0)
    (hA : ∀ i k, MemLp (fun ω ↦ A ω i k) q P) (hB : ∀ k j, MemLp (fun ω ↦ B ω k j) q P)
    (hq : q = 2 * p := by first | rfl | norm_num) (i j : Fin n) :
    MemLp (fun ω ↦ (A ω * B ω) i j) p P := by
  simp_rw [Matrix.mul_apply]
  exact memLp_finsetSum _ fun k _ ↦ memLp_mul_of_eq hp (hA i k) (hB k j) hq

private lemma memLp_const_mul_matrix (B : Matrix (Fin n) (Fin n) ℝ)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {p : ℝ≥0}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) p P) (i j : Fin n) :
    MemLp (fun ω ↦ (B * M ω) i j) p P := by
  simp_rw [Matrix.mul_apply]; exact memLp_finsetSum _ fun k _ ↦ (hM k j).const_mul (B i k)

private lemma memLp_trace_of {M : Ω → Matrix (Fin n) (Fin n) ℝ} {p : ℝ≥0}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) p P) : MemLp (fun ω ↦ (M ω).trace) p P := by
  simp_rw [Matrix.trace, Matrix.diag_apply]; exact memLp_finsetSum _ fun i _ ↦ hM i i

private lemma memLp_quadForm_of (b : EuclideanSpace ℝ (Fin n))
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {p : ℝ≥0}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) p P) :
    MemLp (fun ω ↦ ⟪b, (M ω).toEuclideanLin b⟫_ℝ) p P := by
  simp_rw [← trace_mul_outerProd, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    outerProd_apply]
  exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦ (hM i j).mul_const (b j * b i)

private lemma memLp_sampleGramMatrix_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {p : ℝ≥0} (hp : p ≠ 0) (i j : Fin n) :
    MemLp (fun ω ↦ sampleGramMatrix (X ω) i j) p P := by
  simp_rw [sampleGramMatrix_apply]
  exact memLp_finsetSum _ fun r _ ↦
    memLp_mul_of_eq hp (memLp_entry hX i r (2 * p)) (memLp_entry hX j r (2 * p))

private lemma memLp_sampleGramMatrix_sq_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {p : ℝ≥0} (hp : p ≠ 0) (i j : Fin n) :
    MemLp (fun ω ↦ (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) i j) p P :=
  memLp_matrix_mul hp (memLp_sampleGramMatrix_apply hX (mul_ne_zero two_ne_zero hp))
    (memLp_sampleGramMatrix_apply hX (mul_ne_zero two_ne_zero hp)) rfl i j

private lemma integral_sum2 {α β E : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → β → Ω → E} (hf : ∀ a b, Integrable (f a b) P) :
    ∫ ω, ∑ a, ∑ b, f a b ω ∂P = ∑ a, ∑ b, ∫ ω, f a b ω ∂P := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hf a b

private lemma integral_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {f : α → β → γ → Ω → ℝ} (hf : ∀ a b c, Integrable (f a b c) P) :
    ∫ ω, ∑ a, ∑ b, ∑ c, f a b c ω ∂P = ∑ a, ∑ b, ∑ c, ∫ ω, f a b c ω ∂P := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ hf a b c]
  exact Finset.sum_congr rfl fun a _ ↦ integral_sum2 (hf a)

private lemma integral_matrix_apply {F : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) P) (i j : Fin n) :
    (∫ ω, F ω ∂P) i j = ∫ ω, F ω i j ∂P := by
  have heq : F = fun ω ↦ ∑ a : Fin n, ∑ b : Fin n, F ω a b • Matrix.single a b (1 : ℝ) := by
    ext ω a b; simp [Matrix.sum_apply, Matrix.single, mul_ite, ite_and]
  rw [heq, integral_sum2 fun a b ↦ (hF a b).smul_const _]
  simp_rw [integral_smul_const]; simp [Matrix.sum_apply, Matrix.single, mul_ite, ite_and]

private lemma integral_trace_mul_const (B : Matrix (Fin n) (Fin n) ℝ)
    {F : Ω → Matrix (Fin n) (Fin n) ℝ} (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) P) :
    Integrable (fun ω ↦ (B * F ω).trace) P ∧
      (∫ ω, (B * F ω).trace ∂P) = (B * ∫ ω, F ω ∂P).trace := by
  have htr (M : Matrix (Fin n) (Fin n) ℝ) :
      (B * M).trace = ∑ i : Fin n, ∑ j : Fin n, B i j * M j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hint (i j : Fin n) : Integrable (fun ω ↦ B i j * F ω j i) P := (hF j i).const_mul (B i j)
  refine ⟨by simp_rw [htr]; exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint i j, ?_⟩
  simp_rw [htr, integral_sum2 hint, integral_const_mul, integral_matrix_apply hF]

private def colVec (X : Matrix (Fin n) (Fin N) ℝ) (r : Fin N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X i r
private def colQ (X : Matrix (Fin n) (Fin N) ℝ) (r : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  outerProd (colVec X r)
private lemma colQ_def (X : Matrix (Fin n) (Fin N) ℝ) (r : Fin N) :
    colQ X r = outerProd (colVec X r) := rfl

private lemma sampleGramMatrix_eq_sum_colQ (X : Matrix (Fin n) (Fin N) ℝ) :
    sampleGramMatrix X = ∑ r : Fin N, colQ X r := by
  ext i j; simp [sampleGramMatrix_apply, Matrix.sum_apply, colQ_def, outerProd_apply, colVec]

private lemma sampleGramMatrix_sq_eq_sum_colQ (X : Matrix (Fin n) (Fin N) ℝ) :
    sampleGramMatrix X * sampleGramMatrix X = ∑ r : Fin N, ∑ s : Fin N, colQ X r * colQ X s := by
  rw [sampleGramMatrix_eq_sum_colQ, Finset.sum_mul]; simp_rw [Finset.mul_sum]

private lemma hasLaw_cols_pi [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    HasLaw (fun ω (r : Fin N) ↦ colVec (X ω) r)
      (Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
  obtain ⟨hIndep, hEntry⟩ := hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun.mp hX
  have hColsRaw : HasLaw (fun ω (r : Fin N) (i : Fin n) ↦ X ω i r)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P :=
    (MeasurePreserving.mk (MeasurableEquiv.curry (Fin N) (Fin n) ℝ).measurable (by
      simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry (X := ℝ)
        (fun (_ : Fin N) (_ : Fin n) ↦ gaussianReal 0 1))).fun_comp_hasLaw
      ((hIndep.precomp (Equiv.prodComm (Fin N) (Fin n)).injective).hasLaw_pi
        fun (p : Fin N × Fin n) ↦ hEntry p.2 p.1)
  have hm := WithLp.measurable_toLp 2 (Fin n → ℝ)
  exact (MeasurePreserving.mk (f := fun (f : Fin N → Fin n → ℝ) r ↦ WithLp.toLp 2 (f r))
    (measurable_pi_iff.mpr fun r ↦ hm.comp (measurable_pi_apply r)) (by
      rw [Measure.pi_map_pi fun _ ↦ hm.aemeasurable]; simp [map_pi_eq_stdGaussian])).fun_comp_hasLaw
    hColsRaw

private lemma hasLaw_colVec [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (r : Fin N) :
    HasLaw (fun ω ↦ colVec (X ω) r) (stdGaussian (EuclideanSpace ℝ (Fin n))) P :=
  (measurePreserving_eval (μ := fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) r).fun_comp_hasLaw
    (hasLaw_cols_pi hX)

private lemma iIndepFun_colVec [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    iIndepFun (fun (r : Fin N) ω ↦ colVec (X ω) r) P :=
  (iIndepFun_iff_hasLaw_pi_pi (hasLaw_colVec hX)).mpr (hasLaw_cols_pi hX)

private def colSub (X : Ω → Matrix (Fin n) (Fin N) ℝ) (S : Finset (Fin N)) (ω : Ω)
    (r : S) : EuclideanSpace ℝ (Fin n) := colVec (X ω) r.1

private def PolyOnCols (X : Ω → Matrix (Fin n) (Fin N) ℝ) (S : Finset (Fin N))
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) : Prop :=
  (∃ φ : (S → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, Measurable fun v ↦ φ v i j) ∧ A = fun ω ↦ φ (colSub X S ω)) ∧
  ∀ p : ℝ≥0, p ≠ 0 → ∀ i j, MemLp (fun ω ↦ A ω i j) p P

private lemma pConst [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (S : Finset (Fin N)) (B : Matrix (Fin n) (Fin n) ℝ) : PolyOnCols X S (fun _ ↦ B) P :=
  ⟨⟨fun _ ↦ B, fun _ _ ↦ measurable_const, rfl⟩, fun _ _ _ _ ↦ memLp_const _⟩

private lemma pMono {X : Ω → Matrix (Fin n) (Fin N) ℝ} {S T : Finset (Fin N)} (hST : S ⊆ T)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) : PolyOnCols X T A P := by
  rcases hA with ⟨⟨φ, hm, rfl⟩, hlp⟩
  exact ⟨⟨fun v ↦ φ fun r ↦ v ⟨r.1, hST r.2⟩, fun i j ↦ (hm i j).comp
    (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (⟨r.1, hST r.2⟩ : T)), rfl⟩, hlp⟩

private lemma pQ [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (r : Fin N) (S : Finset (Fin N))
    (hr : r ∈ S := by simp) : PolyOnCols X S (fun ω ↦ colQ (X ω) r) P := by
  refine ⟨⟨fun v ↦ outerProd (v ⟨r, hr⟩), fun i j ↦ ?_, rfl⟩, fun p hp i j ↦ ?_⟩
  · have hc (k : Fin n) : Measurable fun v : S → EuclideanSpace ℝ (Fin n) ↦ v ⟨r, hr⟩ k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
        (measurable_pi_apply (⟨r, hr⟩ : S))
    simp_rw [outerProd_apply]; exact (hc i).mul (hc j)
  · simp_rw [colQ_def, outerProd_apply]
    exact memLp_mul_of_eq hp (memLp_entry hX i r (2 * p)) (memLp_entry hX j r (2 * p))

private lemma pMul {X : Ω → Matrix (Fin n) (Fin N) ℝ} {S : Finset (Fin N)}
    {A C : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) (hC : PolyOnCols X S C P) :
    PolyOnCols X S (fun ω ↦ A ω * C ω) P := by
  rcases hA with ⟨⟨φA, hA_m, rfl⟩, hA_lp⟩; rcases hC with ⟨⟨φC, hC_m, rfl⟩, hC_lp⟩
  refine ⟨⟨fun v ↦ φA v * φC v, fun i j ↦ ?_, rfl⟩, fun p hp i j ↦ ?_⟩
  · simp_rw [Matrix.mul_apply]; exact Finset.measurable_sum _ fun k _ ↦ (hA_m i k).mul (hC_m k j)
  · exact memLp_matrix_mul hp (hA_lp (2 * p) (mul_ne_zero two_ne_zero hp))
      (hC_lp (2 * p) (mul_ne_zero two_ne_zero hp)) rfl i j

private lemma pBQ [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin N) (S : Finset (Fin N)) (hr : r ∈ S := by simp) :
    PolyOnCols X S (fun ω ↦ B * colQ (X ω) r) P := pMul (pConst S B) (pQ hX r S hr)

private lemma pBQB [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin N) (S : Finset (Fin N)) (hr : r ∈ S := by simp) :
    PolyOnCols X S (fun ω ↦ B * colQ (X ω) r * B) P := pMul (pBQ hX B r S hr) (pConst S B)

private lemma pSmulTr {X : Ω → Matrix (Fin n) (Fin N) ℝ} {S : Finset (Fin N)}
    {M A : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : PolyOnCols X S M P) (hA : PolyOnCols X S A P) :
    PolyOnCols X S (fun ω ↦ (M ω).trace • A ω) P := by
  rcases hM with ⟨⟨φM, hM_m, rfl⟩, hM_lp⟩; rcases hA with ⟨⟨φA, hA_m, rfl⟩, hA_lp⟩
  refine ⟨⟨fun v ↦ (φM v).trace • φA v, fun i j ↦ ?_, rfl⟩, fun p hp i j ↦ ?_⟩
  · simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply]
    exact (Finset.measurable_sum _ fun k _ ↦ hM_m k k).mul (hA_m i j)
  · simp_rw [Matrix.smul_apply, smul_eq_mul]
    exact memLp_mul_of_eq hp (memLp_trace_of (hM_lp (2 * p) (mul_ne_zero two_ne_zero hp)))
      (hA_lp (2 * p) (mul_ne_zero two_ne_zero hp) i j)

private lemma pInt {X : Ω → Matrix (Fin n) (Fin N) ℝ} {S : Finset (Fin N)}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) (i j : Fin n) :
    Integrable (fun ω ↦ A ω i j) P := memLp_one_iff_integrable.mp (hA.2 1 one_ne_zero i j)

private lemma pIntTr {X : Ω → Matrix (Fin n) (Fin N) ℝ} {S : Finset (Fin N)}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) :
    Integrable (fun ω ↦ (A ω).trace) P :=
  memLp_one_iff_integrable.mp (memLp_trace_of (hA.2 1 one_ne_zero))

private lemma indepFun_colSub_of_disjoint [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂) :
    IndepFun (colSub X S₁) (colSub X S₂) P :=
  (iIndepFun_colVec hX).indepFun_finset₀ S₁ S₂ hdisj fun r ↦ (hasLaw_colVec hX r).aemeasurable

private lemma indepFun_colSub_colVec [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) {S : Finset (Fin N)} {u : Fin N}
    (hu : u ∉ S) : IndepFun (colSub X S) (fun ω ↦ colVec (X ω) u) P :=
  (indepFun_colSub_of_disjoint hX (Finset.disjoint_singleton_right.mpr hu)).comp
    measurable_id (measurable_pi_apply (⟨u, Finset.mem_singleton_self u⟩ : ({u} : Finset _)))

private lemma integral_matrix_mul_colQ_mul_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S)
    {A C : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) (hC : PolyOnCols X S C P) :
    ∫ ω, A ω * colQ (X ω) u * C ω ∂P = ∫ ω, A ω * C ω ∂P := by
  have hAC := pMul hA hC; have hQu := pQ hX u (insert u S)
  have hLHS := pMul (pMul (pMono (Finset.subset_insert u S) hA) hQu)
    (pMono (Finset.subset_insert u S) hC)
  have hQu_int (k l : Fin n) : ∫ ω, outerProd (colVec (X ω) u) k l ∂P = if k = l then 1 else 0 := by
    rw [← integral_matrix_apply (fun a b ↦ by simpa [colQ_def] using pInt hQu a b) k l]
    simpa [Matrix.one_apply] using
      congrFun (congrFun (integral_outerProd_stdGaussian (hasLaw_colVec hX u)) k) l
  rcases hA with ⟨⟨φA, hA_m, rfl⟩, hA_lp⟩; rcases hC with ⟨⟨φC, hC_m, rfl⟩, hC_lp⟩
  ext i j; rw [integral_matrix_apply (pInt hLHS) i j, integral_matrix_apply (pInt hAC) i j]
  have hsplit (ω : Ω) : (φA (colSub X S ω) * colQ (X ω) u * φC (colSub X S ω)) i j =
      ∑ k : Fin n, ∑ l : Fin n,
        (φA (colSub X S ω) i k * φC (colSub X S ω) l j) * colQ (X ω) u k l := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hind (k l : Fin n) :
      ∫ ω, (φA (colSub X S ω) i k * φC (colSub X S ω) l j) * colQ (X ω) u k l ∂P =
        (∫ ω, φA (colSub X S ω) i k * φC (colSub X S ω) l j ∂P) * (if k = l then 1 else 0) := by
    have hψ : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ outerProd x k l := by
      simp_rw [outerProd_apply]; exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) l).continuous).measurable
    have hind' : (fun x ↦ φA (colSub X S x) i k * φC (colSub X S x) l j) ⟂ᵢ[P]
        (fun x ↦ outerProd (colVec (X x) u) k l) :=
      (indepFun_colSub_colVec hX hu).comp ((hA_m i k).mul (hC_m l j)) hψ
    simp_rw [colQ_def]
    rw [hind'.integral_fun_mul_eq_mul_integral (memLp_mul_of_eq two_ne_zero
      (hA_lp 4 (by norm_num) i k) (hC_lp 4 (by norm_num) l j)).aestronglyMeasurable
      (hQu.2 2 (by norm_num) k l).aestronglyMeasurable, hQu_int k l]
  simp_rw [hsplit]; rw [integral_sum2 fun k l ↦ integrable_mul_221
    (memLp_mul_of_eq two_ne_zero (hA_lp 4 (by norm_num) i k) (hC_lp 4 (by norm_num) l j))
    (hQu.2 2 (by norm_num) k l)]
  simp only [hind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [Matrix.mul_apply]
  exact (integral_finsetSum Finset.univ fun k _ ↦
    integrable_mul_221 (hA_lp 2 (by norm_num) i k) (hC_lp 2 (by norm_num) k j)).symm

private lemma integral_matrix_mul_colQ_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) :
    ∫ ω, A ω * colQ (X ω) u ∂P = ∫ ω, A ω ∂P := by
  simpa only [Matrix.mul_one] using integral_matrix_mul_colQ_mul_eq hX hu hA (pConst S 1)

private lemma integral_trace_mul_colQ_mul_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S)
    {A C : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) (hC : PolyOnCols X S C P) :
    ∫ ω, (A ω * colQ (X ω) u * C ω).trace ∂P = ∫ ω, (A ω * C ω).trace ∂P := by
  have hLHS := pMul (pMul (pMono (Finset.subset_insert u S) hA) (pQ hX u (insert u S)))
    (pMono (Finset.subset_insert u S) hC)
  have htr {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P) :
      ∫ ω, (M ω).trace ∂P = (∫ ω, M ω ∂P).trace := by
    simpa only [Matrix.one_mul] using (integral_trace_mul_const 1 hM).2
  rw [htr (pInt hLHS), integral_matrix_mul_colQ_mul_eq hX hu hA hC, ← htr (pInt (pMul hA hC))]

private lemma integral_trace_mul_colQ_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S A P) :
    ∫ ω, (A ω * colQ (X ω) u).trace ∂P = ∫ ω, (A ω).trace ∂P := by
  simpa only [Matrix.mul_one] using integral_trace_mul_colQ_mul_eq hX hu hA (pConst S 1)

private lemma integral_trace_mul_trace_of_disjoint [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂)
    {A C : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : PolyOnCols X S₁ A P) (hC : PolyOnCols X S₂ C P) :
    ∫ ω, (A ω).trace * (C ω).trace ∂P = (∫ ω, (A ω).trace ∂P) * (∫ ω, (C ω).trace ∂P) := by
  rcases hA with ⟨⟨φA, hA_m, rfl⟩, hA_lp⟩; rcases hC with ⟨⟨φC, hC_m, rfl⟩, hC_lp⟩
  have hind : (fun ω ↦ (φA (colSub X S₁ ω)).trace) ⟂ᵢ[P] (fun ω ↦ (φC (colSub X S₂ ω)).trace) :=
    (indepFun_colSub_of_disjoint hX hdisj).comp
      (Finset.measurable_sum _ fun i _ ↦ hA_m i i) (Finset.measurable_sum _ fun i _ ↦ hC_m i i)
  exact hind.integral_fun_mul_eq_mul_integral
    (memLp_trace_of (hA_lp 1 one_ne_zero)).aestronglyMeasurable
    (memLp_trace_of (hC_lp 1 one_ne_zero)).aestronglyMeasurable

/-! ### 3. Single-column and paired-trace reductions -/

private lemma trace_outerProd_eq_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    (outerProd x).trace = ‖x‖ ^ 2 := by
  rw [← Matrix.one_mul (outerProd x), trace_mul_outerProd]
  have hid : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by ext i; simp
  rw [hid, real_inner_self_eq_norm_sq]

private lemma integral_tr_colQ_mul_tr_outerProd_colQ [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (b : EuclideanSpace ℝ (Fin n)) (r : Fin N) :
    ∫ ω, ((1 : Matrix (Fin n) (Fin n) ℝ) * colQ (X ω) r).trace *
        (outerProd b * colQ (X ω) r).trace ∂P = ‖b‖ ^ 2 * ((n : ℝ) + 2) := by
  simp_rw [show ∀ ω, ((1 : Matrix (Fin n) (Fin n) ℝ) * colQ (X ω) r).trace *
      (outerProd b * colQ (X ω) r).trace = (outerProd b * (colQ (X ω) r * colQ (X ω) r)).trace
      from fun ω ↦ by
    rw [Matrix.one_mul, colQ_def, outerProd_mul_self, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, trace_outerProd_eq_norm_sq, Matrix.trace_mul_comm, trace_mul_outerProd,
      outerProd_toEuclideanLin, real_inner_smul_right, real_inner_comm _ b, ← sq]]
  rw [(integral_trace_mul_const (outerProd b) (pInt (pMul (pQ hX r {r}) (pQ hX r {r})))).2]
  simp_rw [colQ_def]
  rw [integral_outerProd_sq_stdGaussian (hasLaw_colVec hX r), Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul, trace_outerProd_eq_norm_sq]; ring

private lemma trace_outerProd_mul_symm (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (B * outerProd x * B * outerProd x).trace = ⟪x, B.toEuclideanLin x⟫_ℝ ^ 2 := by
  rw [Matrix.mul_assoc B (outerProd x) B, Matrix.mul_assoc B (outerProd x * B) (outerProd x),
    outerProd_mul_outerProd, Matrix.mul_smul, Matrix.trace_smul, trace_mul_outerProd,
    smul_eq_mul, sq]

private lemma integral_trace_mul_colQ [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B : Matrix (Fin n) (Fin n) ℝ) (r : Fin N) :
    ∫ ω, (B * colQ (X ω) r).trace ∂P = B.trace := by
  rw [(integral_trace_mul_const B (pInt (pQ hX r {r}))).2]; simp_rw [colQ_def]
  rw [integral_outerProd_stdGaussian (hasLaw_colVec hX r), Matrix.mul_one]

private lemma integral_trace_mul_colQ_sq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B : Matrix (Fin n) (Fin n) ℝ) (r : Fin N) :
    ∫ ω, (B * (colQ (X ω) r * colQ (X ω) r)).trace ∂P = (2 + (n : ℝ)) * B.trace := by
  rw [(integral_trace_mul_const B (pInt (pMul (pQ hX r {r}) (pQ hX r {r})))).2]
  simp_rw [colQ_def]; rw [integral_outerProd_sq_stdGaussian (hasLaw_colVec hX r),
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

private lemma integral_trace_colQ_symm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (r : Fin N) :
    ∫ ω, (B * colQ (X ω) r * B * colQ (X ω) r).trace ∂P = 2 * (B * B).trace + B.trace ^ 2 := by
  simp_rw [colQ_def, trace_outerProd_mul_symm]
  exact integral_sq_quadForm_stdGaussian_of_isSymm (hasLaw_colVec hX r) hB

private lemma integral_sq_trace_colQ_symm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (r : Fin N) :
    ∫ ω, (B * colQ (X ω) r).trace * (B * colQ (X ω) r).trace ∂P =
      2 * (B * B).trace + B.trace ^ 2 := by
  simp_rw [show ∀ ω, (B * colQ (X ω) r).trace * (B * colQ (X ω) r).trace =
      ⟪colVec (X ω) r, B.toEuclideanLin (colVec (X ω) r)⟫_ℝ ^ 2 from
    fun _ ↦ by rw [colQ_def, trace_mul_outerProd, sq]]
  exact integral_sq_quadForm_stdGaussian_of_isSymm (hasLaw_colVec hX r) hB

private lemma integral_trace_mul_colQ_mul_of_ne [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B C : Matrix (Fin n) (Fin n) ℝ) {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
    ∫ ω, (B * colQ (X ω) r * C * colQ (X ω) s).trace ∂P = (B * C).trace := by
  rw [integral_trace_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp hs).1])
      (pMul (pBQ hX B r {r}) (pConst {r} C)),
    integral_trace_mul_colQ_mul_eq hX (Finset.notMem_empty r) (pConst ∅ B) (pConst ∅ C)]; simp

private lemma integral_trace_mul_trace_split [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) {c1 : ℝ}
    (h1 : ∀ r, ∫ ω, (A₁ * colQ (X ω) r).trace * (A₂ * colQ (X ω) r).trace ∂P = c1) :
    ∫ ω, (A₁ * sampleGramMatrix (X ω)).trace * (A₂ * sampleGramMatrix (X ω)).trace ∂P =
      (N : ℝ) * c1 + (N : ℝ) * ((N : ℝ) - 1) * (A₁.trace * A₂.trace) := by
  simp_rw [show ∀ ω, (A₁ * sampleGramMatrix (X ω)).trace * (A₂ * sampleGramMatrix (X ω)).trace =
      ∑ r : Fin N, ∑ s : Fin N, (A₁ * colQ (X ω) r).trace * (A₂ * colQ (X ω) s).trace
      from fun ω ↦ by
    simp_rw [sampleGramMatrix_eq_sum_colQ, Finset.mul_sum, Matrix.trace_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _]
  rw [integral_sum2 fun r s ↦ integrable_mul_221 (memLp_trace_of ((pBQ hX A₁ r {r}).2 2
      (by norm_num))) (memLp_trace_of ((pBQ hX A₂ s {s}).2 2 (by norm_num))),
    sum_two_eval h1 fun r s hs ↦ by
      rw [integral_trace_mul_trace_of_disjoint hX
          (Finset.disjoint_singleton.mpr (Finset.mem_erase.mp hs).1.symm)
          (pBQ hX A₁ r {r}) (pBQ hX A₂ s {s}),
        integral_trace_mul_colQ hX A₁ r, integral_trace_mul_colQ hX A₂ s]]

private lemma integral_trace_mul_trace_sq_split [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) {c1 c12 : ℝ}
    (h1 : ∀ r, ∫ ω, (A₁ * colQ (X ω) r).trace *
        (A₂ * colQ (X ω) r * colQ (X ω) r).trace ∂P = c1)
    (h12 : ∀ r, ∫ ω, (A₁ * colQ (X ω) r).trace * (A₂ * colQ (X ω) r).trace ∂P = c12) :
    ∫ ω, (A₁ * sampleGramMatrix (X ω)).trace *
        (A₂ * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace ∂P =
      (N : ℝ) * c1 + (N : ℝ) * ((N : ℝ) - 1) * (2 * c12 + (2 + (n : ℝ)) * A₁.trace * A₂.trace) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (A₁.trace * A₂.trace) := by
  simp_rw [show ∀ ω, (A₁ * sampleGramMatrix (X ω)).trace *
      (A₂ * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
        (A₁ * colQ (X ω) r).trace * (A₂ * colQ (X ω) s * colQ (X ω) t).trace from fun ω ↦ by
    rw [sampleGramMatrix_sq_eq_sum_colQ, sampleGramMatrix_eq_sum_colQ,
      Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum, Matrix.mul_assoc]]
  rw [integral_sum3 fun r s t ↦ integrable_mul_221
      (memLp_trace_of ((pBQ hX A₁ r {r}).2 2 (by norm_num)))
      (memLp_trace_of ((pMul (pBQ hX A₂ s {s, t}) (pQ hX t {s, t})).2 2 (by norm_num))),
    sum_three_eval h1 (fun r t ht ↦ by
      simp_rw [show ∀ ω, (A₁ * colQ (X ω) r).trace * (A₂ * colQ (X ω) r * colQ (X ω) t).trace =
        (((A₁ * colQ (X ω) r).trace • (A₂ * colQ (X ω) r)) * colQ (X ω) t).trace from fun _ ↦ by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]]
      rw [integral_trace_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp ht).1])
        (pSmulTr (pBQ hX A₁ r {r}) (pBQ hX A₂ r {r}))]
      simpa [Matrix.trace_smul, smul_eq_mul] using h12 r) (fun r s hs ↦ by
      simp_rw [show ∀ ω, (A₁ * colQ (X ω) r).trace * (A₂ * colQ (X ω) s * colQ (X ω) r).trace =
        (((A₁ * colQ (X ω) r).trace • A₂) * colQ (X ω) s * colQ (X ω) r).trace from fun _ ↦ by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]]
      rw [integral_trace_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1])
        (pSmulTr (pBQ hX A₁ r {r}) (pConst {r} A₂)) (pQ hX r {r})]
      simpa [Matrix.trace_smul, smul_eq_mul] using h12 r) (fun r s hs ↦ by
      rw [integral_trace_mul_trace_of_disjoint hX
        (Finset.disjoint_singleton.mpr (Finset.mem_erase.mp hs).1.symm)
        (pBQ hX A₁ r {r}) (pMul (pBQ hX A₂ s {s}) (pQ hX s {s}))]
      simp_rw [Matrix.mul_assoc A₂]
      rw [integral_trace_mul_colQ hX A₁ r, integral_trace_mul_colQ_sq hX A₂ s])
    (fun r s hs t ht ↦ by
      have hdisj : Disjoint ({r} : Finset (Fin N)) {s, t} := by
        have hrt : r ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm
        simp [(Finset.mem_erase.mp hs).1.symm, hrt]
      rw [integral_trace_mul_trace_of_disjoint hX hdisj (pBQ hX A₁ r {r})
          (pMul (pBQ hX A₂ s {s, t}) (pQ hX t {s, t})),
        integral_trace_mul_colQ hX A₁ r,
        integral_trace_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp ht).1]) (pBQ hX A₂ s {s}),
        integral_trace_mul_colQ hX A₂ s])]; ring

/-! ### 4. Cubic and mixed sample-Gram identities -/

/-- Entrywise integrability of `Q * Q * Q` under `matrixNormalMeasure 0 1 1`. -/
theorem integrable_sampleGramMatrix_cube_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (i j : Fin n) :
    Integrable (fun ω ↦
      (sampleGramMatrix (X ω) * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) i j) P :=
  memLp_one_iff_integrable.mp (memLp_matrix_mul one_ne_zero
    (memLp_matrix_mul (p := 2) two_ne_zero (memLp_sampleGramMatrix_apply hX (p := 4) (by norm_num))
      (memLp_sampleGramMatrix_apply hX (p := 4) (by norm_num)))
    (memLp_sampleGramMatrix_apply hX (p := 2) (by norm_num)) (by norm_num) i j)

/-- Exact third moment `𝔼[Q * Q * Q]` (Identity 15). -/
theorem integral_sampleGramMatrix_cube [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, sampleGramMatrix (X ω) * sampleGramMatrix (X ω) * sampleGramMatrix (X ω) ∂P =
      ((N : ℝ) * (4 + (n : ℝ) ^ 2 + 3 * (n : ℝ) * (1 + (N : ℝ)) +
        (N : ℝ) * (3 + (N : ℝ)))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hterm_int (r s t : Fin N) :
      ∀ i j, Integrable (fun ω ↦ (colQ (X ω) r * colQ (X ω) s * colQ (X ω) t) i j) P :=
    pInt (pMul (pMul (pQ hX r {r, s, t}) (pQ hX s {r, s, t})) (pQ hX t {r, s, t}))
  have h2 (r : Fin N) :
      ∫ ω, colQ (X ω) r * colQ (X ω) r ∂P = (2 + (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp_rw [colQ_def]; exact integral_outerProd_sq_stdGaussian (hasLaw_colVec hX r)
  ext i j; rw [integral_matrix_apply (integrable_sampleGramMatrix_cube_apply hX) i j]
  simp_rw [show ∀ ω, sampleGramMatrix (X ω) * sampleGramMatrix (X ω) * sampleGramMatrix (X ω) =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, colQ (X ω) r * colQ (X ω) s * colQ (X ω) t
      from fun ω ↦ by
    rw [sampleGramMatrix_sq_eq_sum_colQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [sampleGramMatrix_eq_sum_colQ, Finset.mul_sum]]
  simp_rw [Matrix.sum_apply]; rw [integral_sum3 (fun r s t ↦ hterm_int r s t i j)]
  simp_rw [fun r s t ↦ (integral_matrix_apply (hterm_int r s t) i j).symm]
  rw [sum_three_eval (fun r ↦ by
    simp_rw [colQ_def]; rw [integral_outerProd_cube_stdGaussian (hasLaw_colVec hX r)])
    (fun r t ht ↦ by rw [integral_matrix_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp ht).1])
      (pMul (pQ hX r {r}) (pQ hX r {r})), h2 r])
    (fun r s hs ↦ by rw [integral_matrix_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1])
      (pQ hX r {r}) (pQ hX r {r}), h2 r])
    (fun r s hs ↦ by
      simp_rw [show ∀ ω, colQ (X ω) r * colQ (X ω) s * colQ (X ω) s =
        1 * colQ (X ω) r * (colQ (X ω) s * colQ (X ω) s) from
          fun _ ↦ by rw [Matrix.one_mul, Matrix.mul_assoc]]
      rw [integral_matrix_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1.symm])
        (pConst {s} 1) (pMul (pQ hX s {s}) (pQ hX s {s}))]
      simp_rw [Matrix.one_mul]; rw [h2 s])
    (fun r s hs t ht ↦ by
      have ht' : t ∉ ({r, s} : Finset (Fin N)) := by
        simp [(Finset.mem_erase.mp ht).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1]
      rw [integral_matrix_mul_colQ_eq hX ht' (pMul (pQ hX r {r, s}) (pQ hX s {r, s})),
        integral_matrix_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp hs).1]) (pQ hX r {r})]
      simp_rw [colQ_def]; rw [integral_outerProd_stdGaussian (hasLaw_colVec hX r)])]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]; split_ifs <;> ring

/-- Integrability of `tr(B * Q * Q * Q)` under `matrixNormalMeasure 0 1 1`. -/
theorem integrable_trace_mul_sampleGramMatrix_cube [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦
      (B * sampleGramMatrix (X ω) * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace) P := by
  simp_rw [Matrix.mul_assoc B]
  exact (integral_trace_mul_const B (integrable_sampleGramMatrix_cube_apply hX)).1

/-- Exact expectation `𝔼[tr(B * Q * Q * Q)]` (Identity 15 weighted trace). -/
theorem integral_trace_mul_sampleGramMatrix_cube [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω) * sampleGramMatrix (X ω) *
        sampleGramMatrix (X ω)).trace ∂P =
      (N : ℝ) * (4 + (n : ℝ) ^ 2 + 3 * (n : ℝ) * (1 + (N : ℝ)) +
        (N : ℝ) * (3 + (N : ℝ))) * B.trace := by
  simp_rw [Matrix.mul_assoc B]
  rw [(integral_trace_mul_const B (integrable_sampleGramMatrix_cube_apply hX)).2,
    integral_sampleGramMatrix_cube hX, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul]

/-- Integrability of `tr(Q) * ⟪b, Q b⟫`. -/
theorem integrable_trace_sampleGramMatrix_mul_quadForm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (b : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦
      (sampleGramMatrix (X ω)).trace * ⟪b, (sampleGramMatrix (X ω)).toEuclideanLin b⟫_ℝ) P :=
  integrable_mul_221 (memLp_trace_of (memLp_sampleGramMatrix_apply hX two_ne_zero))
    (memLp_quadForm_of b (memLp_sampleGramMatrix_apply hX two_ne_zero))

/-- Exact expectation `𝔼[tr(Q) * ⟪b, Q b⟫] = ‖b‖² N (2 + n N)` (Identities 14 and 17). -/
theorem integral_trace_sampleGramMatrix_mul_quadForm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (sampleGramMatrix (X ω)).trace *
        ⟪b, (sampleGramMatrix (X ω)).toEuclideanLin b⟫_ℝ ∂P =
      ‖b‖ ^ 2 * (N : ℝ) * (2 + (n : ℝ) * (N : ℝ)) := by
  simp_rw [show ∀ ω, (sampleGramMatrix (X ω)).trace *
      ⟪b, (sampleGramMatrix (X ω)).toEuclideanLin b⟫_ℝ =
      ((1 : Matrix (Fin n) (Fin n) ℝ) * sampleGramMatrix (X ω)).trace *
        (outerProd b * sampleGramMatrix (X ω)).trace from fun _ ↦ by
    rw [Matrix.one_mul, Matrix.trace_mul_comm, trace_mul_outerProd]]
  rw [integral_trace_mul_trace_split hX 1 (outerProd b)
      (integral_tr_colQ_mul_tr_outerProd_colQ hX b),
    Matrix.trace_one, Fintype.card_fin, trace_outerProd_eq_norm_sq]; ring

/-- Integrability of `tr(Q) * ⟪b, (Q * Q) b⟫`. -/
theorem integrable_trace_sampleGramMatrix_mul_sq_quadForm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (b : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ω ↦ (sampleGramMatrix (X ω)).trace *
      ⟪b, (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).toEuclideanLin b⟫_ℝ) P :=
  integrable_mul_221 (memLp_trace_of (memLp_sampleGramMatrix_apply hX two_ne_zero))
    (memLp_quadForm_of b (memLp_sampleGramMatrix_sq_apply hX two_ne_zero))

/-- Exact expectation `𝔼[tr(Q) * ⟪b, Q² b⟫] = ‖b‖² N (1 + n + N) (4 + n N)`
(Identities 13, 18, and Section 6.2.5). -/
theorem integral_trace_sampleGramMatrix_mul_sq_quadForm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (b : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (sampleGramMatrix (X ω)).trace *
        ⟪b, (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).toEuclideanLin b⟫_ℝ ∂P =
      ‖b‖ ^ 2 * (N : ℝ) * (1 + (n : ℝ) + (N : ℝ)) * (4 + (n : ℝ) * (N : ℝ)) := by
  simp_rw [show ∀ ω, (sampleGramMatrix (X ω)).trace *
      ⟪b, (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).toEuclideanLin b⟫_ℝ =
      ((1 : Matrix (Fin n) (Fin n) ℝ) * sampleGramMatrix (X ω)).trace *
        (outerProd b * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace from fun _ ↦ by
    rw [Matrix.one_mul, Matrix.trace_mul_comm, trace_mul_outerProd]]
  rw [integral_trace_mul_trace_sq_split hX 1 (outerProd b) (fun r ↦ by
    simp_rw [show ∀ ω, ((1 : Matrix (Fin n) (Fin n) ℝ) * colQ (X ω) r).trace *
        (outerProd b * colQ (X ω) r * colQ (X ω) r).trace =
        ‖colVec (X ω) r‖ ^ 4 * ⟪b, colVec (X ω) r⟫_ℝ ^ 2 from fun _ ↦ by
      rw [colQ_def, Matrix.one_mul, trace_outerProd_eq_norm_sq, Matrix.mul_assoc (outerProd b),
        outerProd_mul_self, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm, trace_mul_outerProd, outerProd_toEuclideanLin,
        real_inner_smul_right, real_inner_comm _ b, ← sq]; ring]
    exact integral_norm_pow_four_mul_sq_inner_stdGaussian (hasLaw_colVec hX r) b)
    (integral_tr_colQ_mul_tr_outerProd_colQ hX b),
    Matrix.trace_one, Fintype.card_fin, trace_outerProd_eq_norm_sq]; ring

/-- Integrability of `tr(B * Q * B * Q)` for any `B`. -/
theorem integrable_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * sampleGramMatrix (X ω) * B * sampleGramMatrix (X ω)).trace) P := by
  have hBQ := memLp_const_mul_matrix B (memLp_sampleGramMatrix_apply hX two_ne_zero)
  exact memLp_one_iff_integrable.mp (memLp_trace_of (fun i j ↦ by
    simpa only [Matrix.mul_assoc (B * sampleGramMatrix (X _)) B] using
      memLp_matrix_mul one_ne_zero hBQ hBQ (by norm_num) i j))

/-- Exact expectation `𝔼[tr(B * Q * B * Q)]` for symmetric `B` (Identity 22). -/
theorem integral_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix [IsProbabilityMeasure P]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω) * B * sampleGramMatrix (X ω)).trace ∂P =
      (N : ℝ) * (((N : ℝ) + 1) * (B * B).trace + B.trace ^ 2) := by
  simp_rw [show ∀ ω, (B * sampleGramMatrix (X ω) * B * sampleGramMatrix (X ω)).trace =
      ∑ r : Fin N, ∑ s : Fin N, (B * colQ (X ω) r * B * colQ (X ω) s).trace from fun ω ↦ by
    simp_rw [sampleGramMatrix_eq_sum_colQ, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_comm]
  rw [integral_sum2 fun r s ↦ pIntTr (pMul (pBQB hX B r {r, s}) (pQ hX s {r, s})),
    sum_two_eval (fun r ↦ integral_trace_colQ_symm hX hB r)
      (fun _ _ hs ↦ integral_trace_mul_colQ_mul_of_ne hX B B hs)]; ring

/-- Integrability of `tr(B * Q * B * (Q * Q))` for any `B`. -/
theorem integrable_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix_sq [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * sampleGramMatrix (X ω) * B *
      (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace) P :=
  memLp_one_iff_integrable.mp (memLp_trace_of (fun i j ↦ by
    simpa only [Matrix.mul_assoc (B * sampleGramMatrix (X _)) B] using
      memLp_matrix_mul one_ne_zero
        (memLp_const_mul_matrix B (memLp_sampleGramMatrix_apply hX two_ne_zero))
        (memLp_const_mul_matrix B (memLp_sampleGramMatrix_sq_apply hX two_ne_zero))
        (by norm_num) i j))

/-- Exact expectation `𝔼[tr(B * Q * B * (Q * Q))]` for symmetric `B` (Identity 23 & §6.2.1). -/
theorem integral_trace_mul_sampleGramMatrix_mul_mul_sampleGramMatrix_sq [IsProbabilityMeasure P]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω) * B *
        (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace ∂P =
      (N : ℝ) * ((4 + (n : ℝ) + (3 + (n : ℝ)) * (N : ℝ) + (N : ℝ) ^ 2) * (B * B).trace +
        (2 + (n : ℝ) + 2 * (N : ℝ)) * B.trace ^ 2) := by
  simp_rw [show ∀ ω, (B * sampleGramMatrix (X ω) * B *
      (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N,
        (B * colQ (X ω) r * B * colQ (X ω) s * colQ (X ω) t).trace from fun ω ↦ by
    rw [sampleGramMatrix_sq_eq_sum_colQ, sampleGramMatrix_eq_sum_colQ,
      Finset.mul_sum (a := B), Finset.sum_mul (a := B), Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_assoc]]
  rw [integral_sum3 fun r s t ↦
      pIntTr (pMul (pMul (pBQB hX B r {r, s, t}) (pQ hX s {r, s, t})) (pQ hX t {r, s, t})),
    sum_three_eval (fun r ↦ by
      simp_rw [show ∀ ω, (B * colQ (X ω) r * B * colQ (X ω) r * colQ (X ω) r).trace =
        ⟪colVec (X ω) r, B.toEuclideanLin (colVec (X ω) r)⟫_ℝ ^ 2 * ‖colVec (X ω) r‖ ^ 2 from
        fun _ ↦ by rw [colQ_def, Matrix.mul_assoc (B * outerProd _ * B), outerProd_mul_self,
          Matrix.mul_smul, Matrix.trace_smul, trace_outerProd_mul_symm, smul_eq_mul, mul_comm]]
      exact integral_sq_quadForm_mul_norm_sq_stdGaussian (hasLaw_colVec hX r) hB)
    (fun r t ht ↦ by rw [integral_trace_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp ht).1])
      (pMul (pBQB hX B r {r}) (pQ hX r {r})), integral_trace_colQ_symm hX hB r])
    (fun r s hs ↦ by rw [integral_trace_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1])
      (pBQB hX B r {r}) (pQ hX r {r}), integral_trace_colQ_symm hX hB r])
    (fun r s hs ↦ by
      simp_rw [show ∀ ω, (B * colQ (X ω) r * B * colQ (X ω) s * colQ (X ω) s).trace =
        (B * colQ (X ω) r * (B * colQ (X ω) s * colQ (X ω) s)).trace from
        fun _ ↦ by simp only [Matrix.mul_assoc]]
      rw [integral_trace_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1.symm])
        (pConst {s} B) (pMul (pBQ hX B s {s}) (pQ hX s {s}))]
      simp_rw [show ∀ ω, (B * (B * colQ (X ω) s * colQ (X ω) s)).trace =
        ((B * B) * (colQ (X ω) s * colQ (X ω) s)).trace from fun _ ↦ by simp [Matrix.mul_assoc]]
      exact integral_trace_mul_colQ_sq hX (B * B) s)
    (fun r s hs t ht ↦ by
      have ht' : t ∉ ({r, s} : Finset (Fin N)) := by
        simp [(Finset.mem_erase.mp ht).1, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1]
      rw [integral_trace_mul_colQ_eq hX ht' (pMul (pBQB hX B r {r, s}) (pQ hX s {r, s})),
        integral_trace_mul_colQ_mul_of_ne hX B B hs])]; ring

/-- Integrability of `(tr(B * Q)) ^ 2` for any `B`. -/
theorem integrable_sq_trace_mul_sampleGramMatrix [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * sampleGramMatrix (X ω)).trace ^ 2) P := by
  have hB2 := memLp_trace_of
    (memLp_const_mul_matrix B (memLp_sampleGramMatrix_apply hX two_ne_zero))
  simpa only [sq] using integrable_mul_221 hB2 hB2

/-- Exact expectation `𝔼[tr(B * Q)²] = (N tr(B)² + 2 tr(B²)) N` for symmetric `B` (Identity 25). -/
theorem integral_sq_trace_mul_sampleGramMatrix [IsProbabilityMeasure P]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω)).trace ^ 2 ∂P =
      ((N : ℝ) * B.trace ^ 2 + 2 * (B * B).trace) * (N : ℝ) := by
  simp_rw [sq]
  rw [integral_trace_mul_trace_split hX B B (fun r ↦ integral_sq_trace_colQ_symm hX hB r)]; ring

/-- Integrability of `tr(B * Q) * tr(B * (Q * Q))` for any `B`. -/
theorem integrable_trace_mul_sampleGramMatrix_mul_trace_mul_sampleGramMatrix_sq
    [IsProbabilityMeasure P] (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * sampleGramMatrix (X ω)).trace *
      (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace) P :=
  integrable_mul_221
    (memLp_trace_of (memLp_const_mul_matrix B (memLp_sampleGramMatrix_apply hX two_ne_zero)))
    (memLp_trace_of (memLp_const_mul_matrix B (memLp_sampleGramMatrix_sq_apply hX two_ne_zero)))

/-- Exact expectation `𝔼[tr(B * Q) * tr(B * Q²)]` for symmetric `B` (Identity 26 & §6.2.3). -/
theorem integral_trace_mul_sampleGramMatrix_mul_trace_mul_sampleGramMatrix_sq
    [IsProbabilityMeasure P] {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω)).trace *
        (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace ∂P =
      (N : ℝ) * (2 * (2 + (n : ℝ) + 2 * (N : ℝ)) * (B * B).trace +
        (2 + (N : ℝ) * (1 + (n : ℝ) + (N : ℝ))) * B.trace ^ 2) := by
  rw [integral_trace_mul_trace_sq_split hX B B (fun r ↦ by
    simp_rw [show ∀ ω, (B * colQ (X ω) r).trace * (B * colQ (X ω) r * colQ (X ω) r).trace =
        ⟪colVec (X ω) r, B.toEuclideanLin (colVec (X ω) r)⟫_ℝ ^ 2 * ‖colVec (X ω) r‖ ^ 2 from
      fun _ ↦ by rw [colQ_def, Matrix.mul_assoc B, outerProd_mul_self, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, trace_mul_outerProd]; ring]
    exact integral_sq_quadForm_mul_norm_sq_stdGaussian (hasLaw_colVec hX r) hB)
    (fun r ↦ integral_sq_trace_colQ_symm hX hB r)]; ring

end Papers.arxiv_2405_02462
