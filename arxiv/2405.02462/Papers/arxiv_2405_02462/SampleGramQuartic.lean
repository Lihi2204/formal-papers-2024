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

public import Papers.arxiv_2405_02462.SampleGramCubic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quartic Sample-Gram Trace Moment Identities

Establishes integrability and exact expectations under `X ~ matrixNormalMeasure 0 1 1` for all
dimensions `n N : ℕ` (including `N = 0, 1, 2, 3`) and symmetric matrices `B`, under standard Lean
axioms:
* `𝔼[tr(B Q² B Q²)]` (Identity 24, §6.2.2, Terms I–VIII),
* `𝔼[tr(B Q²)²]` (Identity 27, §6.2.4, Terms I–VIII).

## Source correspondence

* `arXiv:2405.02462v2` (`ex_article.tex`):
  Appendix 6.1 Identities 24 and 27 (`\label{sec:identities}`, lines 622, 628) and
  Appendix 6.2 proofs (lines 653–731 and 754–806).

-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (matrixNormalMeasure)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

variable {n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Four-index sum-partition helpers over `Fin N` -/

private lemma sum_sub1 {g : Fin N → ℝ} {r : Fin N} {a b : ℝ} (h1 : g r = a)
    (h2 : ∀ x ∈ Finset.univ.erase r, g x = b) : (∑ x : Fin N, g x) = a + ((N : ℝ) - 1) * b := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r), h1, Finset.sum_congr rfl h2,
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Fin.pos r), Nat.cast_one]
private lemma sum_sub2 {g : Fin N → ℝ} {r s : Fin N} (hs : s ∈ Finset.univ.erase r) {a b c : ℝ}
    (h1 : g r = a) (h2 : g s = b) (h3 : ∀ x ∈ (Finset.univ.erase r).erase s, g x = c) :
    (∑ x : Fin N, g x) = a + b + ((N : ℝ) - 2) * c := by
  have h2le : 2 ≤ N := by
    have hc := Finset.card_le_univ ({r, s} : Finset (Fin N))
    rwa [Finset.card_pair (Finset.mem_erase.mp hs).1.symm, Fintype.card_fin] at hc
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r),
    ← Finset.add_sum_erase (Finset.univ.erase r) g hs, h1, h2, Finset.sum_congr rfl h3,
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hs,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub, Nat.cast_sub h2le]; norm_num; ring
private lemma sum_sub3 {g : Fin N → ℝ} {r s t : Fin N} (hs : s ∈ Finset.univ.erase r)
    (ht : t ∈ (Finset.univ.erase r).erase s) {a b c d : ℝ} (h1 : g r = a) (h2 : g s = b)
    (h3 : g t = c) (h4 : ∀ x ∈ ((Finset.univ.erase r).erase s).erase t, g x = d) :
    (∑ x : Fin N, g x) = a + b + c + ((N : ℝ) - 3) * d := by
  have h3le : 3 ≤ N := by
    have hc := Finset.card_le_univ ({r, s, t} : Finset (Fin N))
    rw [Finset.card_insert_of_notMem (by simp [(Finset.mem_erase.mp hs).1.symm,
      (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm]),
      Finset.card_pair (Finset.mem_erase.mp ht).1.symm, Fintype.card_fin] at hc; exact hc
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r),
    ← Finset.add_sum_erase (Finset.univ.erase r) g hs,
    ← Finset.add_sum_erase ((Finset.univ.erase r).erase s) g ht, h1, h2, h3,
    Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ht,
    Finset.card_erase_of_mem hs, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Fintype.card_fin, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub h3le]; norm_num; ring
private lemma sum_three_eval {f : Fin N → Fin N → Fin N → ℝ} {c1 c2 c3 c4 c5 : ℝ}
    (h1 : ∀ r, f r r r = c1) (h2 : ∀ r, ∀ t ∈ Finset.univ.erase r, f r r t = c2)
    (h3 : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s r = c3)
    (h4 : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s s = c4)
    (h5 : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s t = c5) :
    (∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, f r s t) =
      (N : ℝ) * c1 + (N : ℝ) * ((N : ℝ) - 1) * (c2 + c3 + c4) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * c5 := by
  simp_rw [fun r ↦ sum_sub1 (sum_sub1 (h1 r) (h2 r))
    (fun s hs ↦ sum_sub2 hs (h3 r s hs) (h4 r s hs) (h5 r s hs))]; simp; ring
private lemma sum_four_eval {f : Fin N → Fin N → Fin N → Fin N → ℝ}
    {c1 c2a c2b c2c c3a c3b c3c c3d c4a c4b c4c c4d c4e c4f c5 : ℝ}
    (h1 : ∀ r, f r r r r = c1) (h2a : ∀ r, ∀ s ∈ Finset.univ.erase r, f r r s s = c2a)
    (h2b : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s r s = c2b)
    (h2c : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s s r = c2c)
    (h3a : ∀ r, ∀ s ∈ Finset.univ.erase r, f r r r s = c3a)
    (h3b : ∀ r, ∀ s ∈ Finset.univ.erase r, f r r s r = c3b)
    (h3c : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s r r = c3c)
    (h3d : ∀ r, ∀ s ∈ Finset.univ.erase r, f r s s s = c3d)
    (h4a : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r r s t = c4a)
    (h4b : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s t t = c4b)
    (h4c : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s r t = c4c)
    (h4d : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s t r = c4d)
    (h4e : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s s t = c4e)
    (h4f : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s, f r s t s = c4f)
    (h5 : ∀ r, ∀ s ∈ Finset.univ.erase r, ∀ t ∈ (Finset.univ.erase r).erase s,
      ∀ u ∈ ((Finset.univ.erase r).erase s).erase t, f r s t u = c5) :
    (∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, ∑ u : Fin N, f r s t u) =
      (N : ℝ) * c1 + (N : ℝ) * ((N : ℝ) - 1) * (c2a + c2b + c2c + c3a + c3b + c3c + c3d) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (c4a + c4b + c4c + c4d + c4e + c4f) +
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * c5 := by
  rw [sum_three_eval (f := fun r s t ↦ ∑ u : Fin N, f r s t u)
    (c1 := c1 + ((N : ℝ) - 1) * c3a) (c2 := c3b + c2a + ((N : ℝ) - 2) * c4a)
    (c3 := c3c + c2b + ((N : ℝ) - 2) * c4c) (c4 := c2c + c3d + ((N : ℝ) - 2) * c4e)
    (c5 := c4d + c4f + c4b + ((N : ℝ) - 3) * c5) (fun r ↦ sum_sub1 (h1 r) (h3a r))
    (fun r s hs ↦ sum_sub2 hs (h3b r s hs) (h2a r s hs) (h4a r s hs))
    (fun r s hs ↦ sum_sub2 hs (h3c r s hs) (h2b r s hs) (h4c r s hs))
    (fun r s hs ↦ sum_sub2 hs (h2c r s hs) (h3d r s hs) (h4e r s hs))
    (fun r s hs t ht ↦ sum_sub3 hs ht (h4d r s hs t ht) (h4f r s hs t ht)
      (h4b r s hs t ht) (h5 r s hs t ht))]; ring

/-! ### 2. `MemLp`, integrability, and column-independence machinery -/

private lemma memLp_mul_of_eq {f g : Ω → ℝ} {p q : ℝ≥0} (hp : p ≠ 0) (hf : MemLp f q P)
    (hg : MemLp g q P) (hq : q = 2 * p := by first | rfl | norm_num) :
    MemLp (fun ω ↦ f ω * g ω) p P := by
  subst hq; exact hf.fun_mul hg (hpqr := ⟨by
    rw [← ENNReal.coe_inv (mul_ne_zero two_ne_zero hp), ← ENNReal.coe_inv hp, ← ENNReal.coe_add,
      mul_inv, ← add_mul, show (2 : ℝ≥0)⁻¹ + 2⁻¹ = 1 by norm_num, one_mul]⟩)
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
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {p : ℝ≥0} (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) p P)
    (i j : Fin n) : MemLp (fun ω ↦ (B * M ω) i j) p P := by
  simp_rw [Matrix.mul_apply]; exact memLp_finsetSum _ fun k _ ↦ (hM k j).const_mul (B i k)
private lemma memLp_trace_of {M : Ω → Matrix (Fin n) (Fin n) ℝ} {p : ℝ≥0}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) p P) : MemLp (fun ω ↦ (M ω).trace) p P := by
  simp_rw [Matrix.trace, Matrix.diag_apply]; exact memLp_finsetSum _ fun i _ ↦ hM i i
private lemma memLp_sampleGramMatrix_sq_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {p : ℝ≥0} (hp : p ≠ 0) (i j : Fin n) :
    MemLp (fun ω ↦ (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) i j) p P := by
  have hQ (a b) : MemLp (fun ω ↦ sampleGramMatrix (X ω) a b) (2 * p) P := by
    simp_rw [sampleGramMatrix_apply]
    exact memLp_finsetSum _ fun r _ ↦ memLp_mul_of_eq (mul_ne_zero two_ne_zero hp)
      (memLp_entry hX a r (2 * (2 * p))) (memLp_entry hX b r (2 * (2 * p)))
  exact memLp_matrix_mul hp hQ hQ rfl i j
private lemma integral_sum2 {α β E : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : α → β → Ω → E} (hf : ∀ a b, Integrable (f a b) P) :
    ∫ ω, ∑ a, ∑ b, f a b ω ∂P = ∑ a, ∑ b, ∫ ω, f a b ω ∂P := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hf a b
private lemma integral_sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {f : α → β → γ → δ → Ω → ℝ} (hf : ∀ a b c d, Integrable (f a b c d) P) :
    ∫ ω, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d ω ∂P = ∑ a, ∑ b, ∑ c, ∑ d, ∫ ω, f a b c d ω ∂P := by
  rw [integral_sum2 fun a b ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun d _ ↦ hf a b c d]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ integral_sum2 (hf a b)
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
  have htr (M : Matrix (Fin n) (Fin n) ℝ) : (B * M).trace = ∑ i, ∑ j, B i j * M j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hint (i j) : Integrable (fun ω ↦ B i j * F ω j i) P := (hF j i).const_mul (B i j)
  refine ⟨by simp_rw [htr]; exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ hint i j, ?_⟩
  simp_rw [htr, integral_sum2 hint, integral_const_mul, integral_matrix_apply hF]
private def colVec (X : Matrix (Fin n) (Fin N) ℝ) (r : Fin N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X i r
private def colQ (X : Matrix (Fin n) (Fin N) ℝ) (r : Fin N) : Matrix (Fin n) (Fin n) ℝ :=
  outerProd (colVec X r)
private lemma colQ_def (X : Matrix (Fin n) (Fin N) ℝ) (r : Fin N) :
    colQ X r = outerProd (colVec X r) := rfl
private lemma sampleGramMatrix_sq_eq_sum_colQ (X : Matrix (Fin n) (Fin N) ℝ) :
    sampleGramMatrix X * sampleGramMatrix X = ∑ r : Fin N, ∑ s : Fin N, colQ X r * colQ X s := by
  have hQ : sampleGramMatrix X = ∑ r : Fin N, colQ X r := by
    ext i j; simp [sampleGramMatrix_apply, Matrix.sum_apply, colQ_def, outerProd_apply, colVec]
  rw [hQ, Finset.sum_mul]; simp_rw [Finset.mul_sum]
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
private lemma pQ [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (r : Fin N) (S : Finset (Fin N))
    (hr : r ∈ S := by simp) : PolyOnCols X S (fun ω ↦ colQ (X ω) r) P := by
  refine ⟨⟨fun v ↦ outerProd (v ⟨r, hr⟩), fun i j ↦ ?_, rfl⟩, fun p hp i j ↦ ?_⟩
  · have hc (k) : Measurable fun v : S → EuclideanSpace ℝ (Fin n) ↦ v ⟨r, hr⟩ k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp (measurable_pi_apply _)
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
private lemma pBQQ [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {r s : Fin N} (S : Finset (Fin N)) (hr : r ∈ S := by simp) (hs : s ∈ S := by simp) :
    PolyOnCols X S (fun ω ↦ B * colQ (X ω) r * colQ (X ω) s) P :=
  pMul (pBQ hX B r S hr) (pQ hX s S hs)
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
private lemma indepFun_colSub_of_disjoint [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂) : IndepFun (colSub X S₁) (colSub X S₂) P :=
  (iIndepFun_colVec hX).indepFun_finset₀ S₁ S₂ hdisj fun r ↦ (hasLaw_colVec hX r).aemeasurable
private lemma integral_trace_mul_of_disjoint [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂) {A C : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : PolyOnCols X S₁ A P) (hC : PolyOnCols X S₂ C P) :
    ∫ ω, (A ω * C ω).trace ∂P = ((∫ ω, A ω ∂P) * (∫ ω, C ω ∂P)).trace := by
  rcases hA with ⟨⟨φA, hA_m, rfl⟩, hA_lp⟩; rcases hC with ⟨⟨φC, hC_m, rfl⟩, hC_lp⟩
  have hind (i j : Fin n) : ∫ ω, φA (colSub X S₁ ω) i j * φC (colSub X S₂ ω) j i ∂P =
      (∫ ω, φA (colSub X S₁ ω) i j ∂P) * (∫ ω, φC (colSub X S₂ ω) j i ∂P) :=
    ((indepFun_colSub_of_disjoint hX hdisj).comp (hA_m i j)
      (hC_m j i)).integral_fun_mul_eq_mul_integral
      (hA_lp 2 (by norm_num) i j).aestronglyMeasurable
      (hC_lp 2 (by norm_num) j i).aestronglyMeasurable
  have htr (M N : Matrix (Fin n) (Fin n) ℝ) : (M * N).trace = ∑ i, ∑ j, M i j * N j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  simp_rw [htr (φA _) (φC _)]
  rw [integral_sum2 fun i j ↦
    integrable_mul_221 (hA_lp 2 (by norm_num) i j) (hC_lp 2 (by norm_num) j i)]
  simp_rw [hind, ← integral_matrix_apply (fun a b ↦ memLp_one_iff_integrable.mp
    (hA_lp 1 one_ne_zero a b)), ← integral_matrix_apply (fun a b ↦ memLp_one_iff_integrable.mp
    (hC_lp 1 one_ne_zero a b)), ← htr]
private lemma integral_trace_mul_colQ_mul_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S) {A C : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : PolyOnCols X S A P) (hC : PolyOnCols X S C P) :
    ∫ ω, (A ω * colQ (X ω) u * C ω).trace ∂P = ∫ ω, (A ω * C ω).trace ∂P := by
  have hCA := pMul hC hA
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [Matrix.trace_mul_comm (A ω * colQ (X ω) u), ← Matrix.mul_assoc]),
    integral_trace_mul_of_disjoint hX (Finset.disjoint_singleton_right.mpr hu) hCA (pQ hX u {u})]
  simp_rw [colQ_def]
  rw [integral_outerProd_stdGaussian (hasLaw_colVec hX u), Matrix.mul_one,
    ← Matrix.one_mul (∫ ω, _ ∂P), ← (integral_trace_mul_const 1 (pInt hCA)).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [Matrix.one_mul, Matrix.trace_mul_comm])
private lemma integral_trace_mul_colQ_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : PolyOnCols X S A P) : ∫ ω, (A ω * colQ (X ω) u).trace ∂P = ∫ ω, (A ω).trace ∂P := by
  simpa only [Matrix.mul_one] using integral_trace_mul_colQ_mul_eq hX hu hA (pConst S 1)
private lemma integral_trace_mul_trace_of_disjoint [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂) {A C : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : PolyOnCols X S₁ A P) (hC : PolyOnCols X S₂ C P) :
    ∫ ω, (A ω).trace * (C ω).trace ∂P = (∫ ω, (A ω).trace ∂P) * (∫ ω, (C ω).trace ∂P) := by
  rcases hA with ⟨⟨φA, hA_m, rfl⟩, hA_lp⟩; rcases hC with ⟨⟨φC, hC_m, rfl⟩, hC_lp⟩
  exact ((indepFun_colSub_of_disjoint hX hdisj).comp
    (Finset.measurable_sum _ fun i _ ↦ hA_m i i)
    (Finset.measurable_sum _ fun i _ ↦ hC_m i i)).integral_fun_mul_eq_mul_integral
    (memLp_trace_of (hA_lp 1 one_ne_zero)).aestronglyMeasurable
    (memLp_trace_of (hC_lp 1 one_ne_zero)).aestronglyMeasurable
private lemma integral_tr_mul_tr_mul_colQ_eq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {S : Finset (Fin N)} {u : Fin N} (hu : u ∉ S) {M A C : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hM : PolyOnCols X S M P) (hA : PolyOnCols X S A P) (hC : PolyOnCols X S C P) :
    ∫ ω, (M ω).trace * (A ω * colQ (X ω) u * C ω).trace ∂P =
      ∫ ω, (M ω).trace * (A ω * C ω).trace ∂P := by
  simp_rw [show ∀ ω, (M ω).trace * (A ω * colQ (X ω) u * C ω).trace =
      (((M ω).trace • A ω) * colQ (X ω) u * C ω).trace from fun _ ↦ by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]]
  rw [integral_trace_mul_colQ_mul_eq hX hu (pSmulTr hM hA) hC]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-! ### 3. Single-column and two-column building blocks (Terms I–VIII) -/

private lemma trace_outerProd_mul_any (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (B * outerProd x * B * outerProd x).trace = ⟪x, B.toEuclideanLin x⟫_ℝ ^ 2 := by
  rw [Matrix.mul_assoc B (outerProd x) B, Matrix.mul_assoc B (outerProd x * B) (outerProd x),
    outerProd_mul_outerProd, Matrix.mul_smul, Matrix.trace_smul, trace_mul_outerProd,
    smul_eq_mul, sq]
private lemma integral_trace_mul_colQ [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B : Matrix (Fin n) (Fin n) ℝ) (r : Fin N) : ∫ ω, (B * colQ (X ω) r).trace ∂P = B.trace := by
  rw [(integral_trace_mul_const B (pInt (pQ hX r {r}))).2]
  simp_rw [colQ_def]; rw [integral_outerProd_stdGaussian (hasLaw_colVec hX r), Matrix.mul_one]
private lemma integral_trace_mul_colQ_sq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B : Matrix (Fin n) (Fin n) ℝ) (r : Fin N) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) r).trace ∂P = (2 + (n : ℝ)) * B.trace := by
  simp_rw [Matrix.mul_assoc B]
  rw [(integral_trace_mul_const B (pInt (pMul (pQ hX r {r}) (pQ hX r {r})))).2]
  simp_rw [colQ_def]; rw [integral_outerProd_sq_stdGaussian (hasLaw_colVec hX r),
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
private lemma integral_trace_colQ_symm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (r : Fin N) :
    ∫ ω, (B * colQ (X ω) r * B * colQ (X ω) r).trace ∂P = 2 * (B * B).trace + B.trace ^ 2 := by
  simp_rw [colQ_def, trace_outerProd_mul_any]
  exact integral_sq_quadForm_stdGaussian_of_isSymm (hasLaw_colVec hX r) hB
private lemma integral_sq_trace_colQ_symm [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (r : Fin N) :
    ∫ ω, (B * colQ (X ω) r).trace * (B * colQ (X ω) r).trace ∂P =
      2 * (B * B).trace + B.trace ^ 2 :=
  (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    rw [colQ_def, trace_mul_outerProd, sq])).trans
      (integral_sq_quadForm_stdGaussian_of_isSymm (hasLaw_colVec hX r) hB)
private lemma integral_trace_mul_colQ_mul_of_ne [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B C : Matrix (Fin n) (Fin n) ℝ) {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
    ∫ ω, (B * colQ (X ω) r * C * colQ (X ω) s).trace ∂P = (B * C).trace := by
  rw [integral_trace_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp hs).1])
      (pMul (pBQ hX B r {r}) (pConst {r} C)),
    integral_trace_mul_colQ_mul_eq hX (Finset.notMem_empty r) (pConst ∅ B) (pConst ∅ C)]; simp
private lemma integral_trace_colQ_sq_mul_colQ_sq_of_ne [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (B : Matrix (Fin n) (Fin n) ℝ) {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) r * B * colQ (X ω) s * colQ (X ω) s).trace ∂P =
      (2 + (n : ℝ)) ^ 2 * (B * B).trace := by
  have hQ2 (k : Fin N) : ∫ ω, B * colQ (X ω) k * colQ (X ω) k ∂P = (2 + (n : ℝ)) • B := by
    have hQ := pMul (pQ hX k {k}) (pQ hX k {k})
    have hQ2_mat : ∫ ω, colQ (X ω) k * colQ (X ω) k ∂P = (2 + (n : ℝ)) • 1 := by
      simp_rw [colQ_def]; exact integral_outerProd_sq_stdGaussian (hasLaw_colVec hX k)
    ext i j; simp_rw [Matrix.mul_assoc B]
    rw [integral_matrix_apply (pInt (pMul (pConst {k} B) hQ)) i j]
    simp_rw [show ∀ ω, (B * (colQ (X ω) k * colQ (X ω) k)) i j =
      ∑ l : Fin n, B i l * (colQ (X ω) k * colQ (X ω) k) l j from fun _ ↦ Matrix.mul_apply]
    rw [integral_finsetSum _ fun l _ ↦ (pInt hQ l j).const_mul (B i l)]
    simp_rw [integral_const_mul, ← integral_matrix_apply (pInt hQ) _ j, hQ2_mat,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [mul_comm (B i j)]
  simp_rw [show ∀ ω, (B * colQ (X ω) r * colQ (X ω) r * B * colQ (X ω) s * colQ (X ω) s).trace =
      ((B * colQ (X ω) r * colQ (X ω) r) * (B * colQ (X ω) s * colQ (X ω) s)).trace from
    fun _ ↦ by simp only [Matrix.mul_assoc]]
  rw [integral_trace_mul_of_disjoint hX (Finset.disjoint_singleton.mpr
      (Finset.mem_erase.mp hs).1.symm) (pBQQ hX B {r}) (pBQQ hX B {s}),
    hQ2 r, hQ2 s, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]; ring
private lemma integral_trace_sandwich_colQ_mul_of_ne [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) s * colQ (X ω) r).trace ∂P =
      4 * (B * B).trace + (4 + (n : ℝ)) * B.trace ^ 2 := by
  simp_rw [show ∀ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) s * colQ (X ω) r).trace =
      ((colQ (X ω) r * B * colQ (X ω) r) * (colQ (X ω) s * B * colQ (X ω) s)).trace from
    fun ω ↦ by rw [Matrix.trace_mul_comm _ (colQ (X ω) r)]; simp only [Matrix.mul_assoc]]
  rw [integral_trace_mul_of_disjoint hX (Finset.disjoint_singleton.mpr
      (Finset.mem_erase.mp hs).1.symm) (pMul (pMul (pQ hX r {r}) (pConst {r} B)) (pQ hX r {r}))
      (pMul (pMul (pQ hX s {s}) (pConst {s} B)) (pQ hX s {s}))]
  simp_rw [colQ_def]; rw [integral_outerProd_mul_outerProd_stdGaussian (hasLaw_colVec hX r) B,
    integral_outerProd_mul_outerProd_stdGaussian (hasLaw_colVec hX s) B, hB.eq, ← two_smul ℝ B]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]; ring
private lemma integral_sq_quadForm_colQ_mul [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
    ∫ ω, ⟪colVec (X ω) r, (colQ (X ω) s * B).toEuclideanLin (colVec (X ω) r)⟫_ℝ ^ 2 ∂P =
      (6 + (n : ℝ)) * (B * B).trace + 2 * B.trace ^ 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n)); let E := EuclideanSpace ℝ (Fin n)
  let f : E × E → ℝ := fun p ↦ ⟪p.2, (outerProd p.1 * B).toEuclideanLin p.2⟫_ℝ ^ 2
  have hc1 (i : Fin n) : Continuous fun p : E × E ↦ p.1 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hc2 (i : Fin n) : Continuous fun p : E × E ↦ p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have hf_cont : Continuous f := by
    rw [show f = fun p : E × E ↦
        (∑ i, ∑ j, ∑ k, p.1 i * p.1 k * B k j * (p.2 j * p.2 i)) ^ 2 by
      ext p; dsimp only [f]; rw [← trace_mul_outerProd]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply,
        Finset.sum_mul]]
    exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦ (((hc1 i).mul (hc1 k)).mul continuous_const).mul
        ((hc2 j).mul (hc2 i))).pow 2
  have hLaw : HasLaw (fun ω ↦ (colVec (X ω) s, colVec (X ω) r)) (μ.prod μ) P :=
    IndepFun.hasLaw_prod (hasLaw_colVec hX s) (hasLaw_colVec hX r)
      ((iIndepFun_colVec hX).indepFun (Finset.mem_erase.mp hs).1)
  have hf_int : Integrable f (μ.prod μ) := by
    have htr2 : MemLp (fun ω ↦ ((colQ (X ω) s * B) * colQ (X ω) r).trace) 2 P := memLp_trace_of
      ((pMul (pMul (pQ hX s {r, s}) (pConst {r, s} B)) (pQ hX r {r, s})).2 2 (by norm_num))
    rw [← hLaw.map_eq]
    exact (integrable_map_measure hf_cont.aestronglyMeasurable hLaw.aemeasurable).mpr (by
      simpa [Function.comp_def, f, colQ_def, trace_mul_outerProd, sq] using
        integrable_mul_221 htr2 htr2)
  have hstep : ∫ ω, f (colVec (X ω) s, colVec (X ω) r) ∂P =
      ∫ y : E, (∫ x : E, ⟪x, (outerProd y * B).toEuclideanLin x⟫_ℝ ^ 2 ∂μ) ∂μ := by
    change ∫ ω, (f ∘ fun ω ↦ (colVec (X ω) s, colVec (X ω) r)) ω ∂P = _
    rw [hLaw.integral_comp hf_cont.aestronglyMeasurable, integral_prod f hf_int]
  have hinner (y : E) : (∫ x : E, ⟪x, (outerProd y * B).toEuclideanLin x⟫_ℝ ^ 2 ∂μ) =
      2 * ⟪y, B.toEuclideanLin y⟫_ℝ ^ 2 + ((B * B) * (outerProd y * outerProd y)).trace := by
    have hsq := integral_sq_quadForm_stdGaussian (HasLaw.id (μ := μ)) (outerProd y * B)
    dsimp only [id_eq] at hsq
    rw [hsq, Matrix.transpose_mul, outerProd_transpose, hB.eq, Matrix.mul_add, Matrix.trace_add,
      show (outerProd y * B * (outerProd y * B)).trace = ⟪y, B.toEuclideanLin y⟫_ℝ ^ 2 from by
        rw [← Matrix.mul_assoc, outerProd_mul_outerProd, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_mul_comm, trace_mul_outerProd, sq],
      show (outerProd y * B * (B * outerProd y)).trace =
          ((B * B) * (outerProd y * outerProd y)).trace from by
        rw [Matrix.mul_assoc (outerProd y), Matrix.trace_mul_comm]; simp [Matrix.mul_assoc],
      show (outerProd y * B).trace ^ 2 = ⟪y, B.toEuclideanLin y⟫_ℝ ^ 2 from by
        rw [Matrix.trace_mul_comm, trace_mul_outerProd]]; ring
  dsimp only [f] at hstep; simp_rw [hinner] at hstep
  have hμ_coord (i : Fin n) (p : ℝ≥0) : MemLp (fun y : E ↦ y i) p μ :=
    ((hasLaw_stdGaussian_iff_iIndepFun.mp (HasLaw.id (μ := μ))).2 i).memLp (memLp_id_gaussianReal p)
  have hμ_q (p : ℝ≥0) (hp : p ≠ 0) (i j : Fin n) : MemLp (fun y : E ↦ outerProd y i j) p μ := by
    simp_rw [outerProd_apply]; exact memLp_mul_of_eq hp (hμ_coord i (2 * p)) (hμ_coord j (2 * p))
  have hint1 : Integrable (fun y : E ↦ 2 * ⟪y, B.toEuclideanLin y⟫_ℝ ^ 2) μ := by
    have htr := memLp_trace_of (memLp_const_mul_matrix B (hμ_q 2 (by norm_num)))
    simpa [trace_mul_outerProd, sq] using (integrable_mul_221 htr htr).const_mul 2
  have hint2_mat (i j : Fin n) : Integrable (fun y : E ↦ (outerProd y * outerProd y) i j) μ :=
    memLp_one_iff_integrable.mp (memLp_matrix_mul one_ne_zero (hμ_q 2 (by norm_num))
      (hμ_q 2 (by norm_num)) (by norm_num) i j)
  have hB2 := integral_sq_quadForm_stdGaussian_of_isSymm (HasLaw.id (μ := μ)) hB
  have hQ2 := integral_outerProd_sq_stdGaussian (HasLaw.id (μ := μ))
  dsimp only [id_eq] at hB2 hQ2; simp_rw [colQ_def]
  rw [hstep, integral_add hint1 (integral_trace_mul_const (B * B) hint2_mat).1, integral_const_mul,
    hB2, (integral_trace_mul_const (B * B) hint2_mat).2, hQ2, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]; ring
private lemma notMem_pair {a b c : Fin N} (hc : c ∈ (Finset.univ.erase a).erase b) :
    c ∉ ({a, b} : Finset (Fin N)) := by
  simp [(Finset.mem_erase.mp hc).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1]
private lemma notMem_triple {a b c d : Fin N} (hd : d ∈ ((Finset.univ.erase a).erase b).erase c) :
    d ∉ ({a, b, c} : Finset (Fin N)) := by
  simp [(Finset.mem_erase.mp hd).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1,
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1]
private lemma disj_pair_pair {a b c d : Fin N} (hc : c ∈ (Finset.univ.erase a).erase b)
    (hd : d ∈ ((Finset.univ.erase a).erase b).erase c) :
    Disjoint ({a, b} : Finset (Fin N)) {c, d} := by
  have h1 := notMem_pair hc; have h2 := notMem_triple hd
  rw [Finset.disjoint_left]; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
  rintro x (rfl | rfl) (rfl | rfl) <;> tauto
private lemma tr6_drop4 [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {r s t u : Fin N} (hu : u ∉ ({r, s, t} : Finset (Fin N))) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace ∂P =
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t).trace ∂P :=
  integral_trace_mul_colQ_eq hX hu
    (pMul (pMul (pBQQ hX B {r, s, t}) (pConst {r, s, t} B)) (pQ hX t {r, s, t}))
private lemma tr6_drop3 [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {r s t u : Fin N} (ht : t ∉ ({r, s, u} : Finset (Fin N))) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace ∂P =
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) u).trace ∂P :=
  integral_trace_mul_colQ_mul_eq hX ht
    (pMul (pBQQ hX B {r, s, u}) (pConst {r, s, u} B)) (pQ hX u {r, s, u})
private lemma tr6_drop2 [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {r s t u : Fin N} (hs : s ∉ ({r, t, u} : Finset (Fin N))) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace ∂P =
      ∫ ω, (B * colQ (X ω) r * (B * colQ (X ω) t * colQ (X ω) u)).trace ∂P := by
  simp_rw [show ∀ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace =
      ((B * colQ (X ω) r) * colQ (X ω) s * (B * colQ (X ω) t * colQ (X ω) u)).trace from
    fun _ ↦ by simp only [Matrix.mul_assoc]]
  exact integral_trace_mul_colQ_mul_eq hX hs (pBQ hX B r {r, t, u}) (pBQQ hX B {r, t, u})
private lemma tr6_drop1 [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {r s t u : Fin N} (hr : r ∉ ({s, t, u} : Finset (Fin N))) :
    ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace ∂P =
      ∫ ω, (B * (colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u)).trace ∂P := by
  simp_rw [show ∀ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace =
      (B * colQ (X ω) r * (colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u)).trace from
    fun _ ↦ by simp only [Matrix.mul_assoc]]
  exact integral_trace_mul_colQ_mul_eq hX hr (pConst {s, t, u} B) (pMul (pMul (pMul
    (pQ hX s {s, t, u}) (pConst {s, t, u} B)) (pQ hX t {s, t, u})) (pQ hX u {s, t, u}))
private lemma tr2_drop_right [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin N)} {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : PolyOnCols X S M P)
    {t u : Fin N} (ht : t ∈ S) (hu : u ∉ S) :
    ∫ ω, (M ω).trace * (B * colQ (X ω) t * colQ (X ω) u).trace ∂P =
      ∫ ω, (M ω).trace * (B * colQ (X ω) t).trace ∂P := by
  simpa only [Matrix.mul_one] using
    integral_tr_mul_tr_mul_colQ_eq hX hu hM (pBQ hX B t S ht) (pConst S 1)
private lemma tr2_drop_mid [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (B : Matrix (Fin n) (Fin n) ℝ)
    {S : Finset (Fin N)} {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : PolyOnCols X S M P)
    {t u : Fin N} (ht : t ∉ S) (hu : u ∈ S) :
    ∫ ω, (M ω).trace * (B * colQ (X ω) t * colQ (X ω) u).trace ∂P =
      ∫ ω, (M ω).trace * (B * colQ (X ω) u).trace ∂P :=
  integral_tr_mul_tr_mul_colQ_eq hX ht hM (pConst S B) (pQ hX u S hu)

/-! ### 4. Identity 24 (`𝔼[tr(B Q² B Q²)]`) and Identity 27 (`𝔼[tr(B Q²)²]`) -/

/-- Integrability of `tr(B * Q² * B * Q²)` under `matrixNormalMeasure 0 1 1`. -/
theorem integrable_trace_mul_sampleGramMatrix_sq_mul_mul_sampleGramMatrix_sq
    [IsProbabilityMeasure P] (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) * B *
      (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace) P := by
  have hBQ2 := memLp_const_mul_matrix B (memLp_sampleGramMatrix_sq_apply hX two_ne_zero)
  exact memLp_one_iff_integrable.mp (memLp_trace_of fun i j ↦ by
    simpa only [Matrix.mul_assoc (B * (sampleGramMatrix (X _) * sampleGramMatrix (X _))) B] using
      memLp_matrix_mul one_ne_zero hBQ2 hBQ2 (by norm_num) i j)

/-- Exact expectation `𝔼[tr(B Q² B Q²)]` for symmetric `B` (Identity 24, §6.2.2). -/
theorem integral_trace_mul_sampleGramMatrix_sq_mul_mul_sampleGramMatrix_sq
    [IsProbabilityMeasure P] {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) * B *
        (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace ∂P =
      (N : ℝ) * ((20 + (n : ℝ) * (11 + (n : ℝ)) + 21 * (N : ℝ) +
        (n : ℝ) * (7 + (n : ℝ)) * (N : ℝ) + 2 * (3 + (n : ℝ)) * (N : ℝ) ^ 2 +
        (N : ℝ) ^ 3) * (B * B).trace + (10 + 5 * (n : ℝ) + (n : ℝ) ^ 2 +
        5 * (2 + (n : ℝ)) * (N : ℝ) + 4 * (N : ℝ) ^ 2) * B.trace ^ 2) := by
  have hexp (ω : Ω) : (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) * B *
      (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, ∑ u : Fin N,
        (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) t * colQ (X ω) u).trace := by
    rw [sampleGramMatrix_sq_eq_sum_colQ]
    have hL : B * (∑ r : Fin N, ∑ s : Fin N, colQ (X ω) r * colQ (X ω) s) * B =
        ∑ r : Fin N, ∑ s : Fin N, B * colQ (X ω) r * colQ (X ω) s * B := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    rw [hL, Finset.sum_mul, Matrix.trace_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul, Matrix.trace_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_assoc]
  simp_rw [hexp]
  rw [integral_sum4 fun r s t u ↦ memLp_one_iff_integrable.mp (memLp_trace_of ((pMul (pMul
    (pMul (pBQQ hX B {r, s, t, u}) (pConst {r, s, t, u} B)) (pQ hX t {r, s, t, u}))
    (pQ hX u {r, s, t, u})).2 1 one_ne_zero))]
  have hIII (r : Fin N) : ∫ ω, (B * colQ (X ω) r * colQ (X ω) r * B * colQ (X ω) r).trace ∂P =
      ((n : ℝ) + 4) * B.trace ^ 2 + (8 + 2 * (n : ℝ)) * (B * B).trace :=
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [colQ_def, Matrix.mul_assoc B (outerProd _), outerProd_mul_self, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, trace_outerProd_mul_any,
        smul_eq_mul, mul_comm])).trans
      (integral_sq_quadForm_mul_norm_sq_stdGaussian (hasLaw_colVec hX r) hB)
  have h_rsr {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) r).trace ∂P =
        2 * (B * B).trace + B.trace ^ 2 := by
    simp_rw [show ∀ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) r).trace =
        ((B * colQ (X ω) r) * colQ (X ω) s * (B * colQ (X ω) r)).trace from
      fun _ ↦ by simp only [Matrix.mul_assoc]]
    rw [integral_trace_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1])
      (pBQ hX B r {r}) (pBQ hX B r {r})]
    simp_rw [← Matrix.mul_assoc]; exact integral_trace_colQ_symm hX hB r
  have h_rss {r s : Fin N} (hs : s ∈ Finset.univ.erase r) :
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) s).trace ∂P =
        2 * (B * B).trace + B.trace ^ 2 := by
    simp_rw [show ∀ ω, (B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) s).trace =
        (B * colQ (X ω) r * (colQ (X ω) s * B * colQ (X ω) s)).trace from
      fun _ ↦ by simp only [Matrix.mul_assoc]]
    rw [integral_trace_mul_colQ_mul_eq hX (by simp [(Finset.mem_erase.mp hs).1.symm])
      (pConst {s} B) (pMul (pMul (pQ hX s {s}) (pConst {s} B)) (pQ hX s {s}))]
    simp_rw [← Matrix.mul_assoc]; exact integral_trace_colQ_symm hX hB s
  rw [sum_four_eval
    (fun r ↦ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [show B * colQ (X ω) r * colQ (X ω) r * B * colQ (X ω) r * colQ (X ω) r =
          (B * (colQ (X ω) r * colQ (X ω) r)) * (B * (colQ (X ω) r * colQ (X ω) r)) by
          simp only [Matrix.mul_assoc], colQ_def, outerProd_mul_self, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        ← Matrix.mul_assoc, trace_outerProd_mul_any, smul_eq_mul, smul_eq_mul]; ring)).trans
      (integral_sq_quadForm_mul_norm_pow_four_stdGaussian (hasLaw_colVec hX r) hB))
    (fun r s hs ↦ integral_trace_colQ_sq_mul_colQ_sq_of_ne hX B hs)
    (fun r s hs ↦ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [show B * colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) r * colQ (X ω) s =
          B * (colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) r * colQ (X ω) s) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show colQ (X ω) r * colQ (X ω) s * B * colQ (X ω) r * colQ (X ω) s * B =
          colQ (X ω) r * ((colQ (X ω) s * B) * colQ (X ω) r * (colQ (X ω) s * B)) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simpa only [colQ_def, ← Matrix.mul_assoc] using
        trace_outerProd_mul_any (colQ (X ω) s * B) (colVec (X ω) r))).trans
      (integral_sq_quadForm_colQ_mul hX hB hs))
    (fun r s hs ↦ integral_trace_sandwich_colQ_mul_of_ne hX hB hs)
    (fun r s hs ↦ by rw [tr6_drop4 hX B (by simp [(Finset.mem_erase.mp hs).1]), hIII r])
    (fun r s hs ↦ by rw [tr6_drop3 hX B (by simp [(Finset.mem_erase.mp hs).1]), hIII r])
    (fun r s hs ↦ by
      rw [tr6_drop2 hX B (by simp [(Finset.mem_erase.mp hs).1])]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [Matrix.trace_mul_comm (B * colQ (X ω) r)]
        simp only [Matrix.mul_assoc])).trans (hIII r))
    (fun r s hs ↦ by
      rw [tr6_drop1 hX B (by simp [(Finset.mem_erase.mp hs).1.symm])]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [show B * (colQ (X ω) s * B * colQ (X ω) s * colQ (X ω) s) =
          (B * colQ (X ω) s) * (B * colQ (X ω) s * colQ (X ω) s) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc])).trans (hIII s))
    (fun r s hs t ht ↦ by
      rw [tr6_drop4 hX B (by simpa using notMem_pair ht), integral_trace_mul_colQ_eq hX
        (by simp [(Finset.mem_erase.mp hs).1]) (pMul (pBQQ hX B {r}) (pConst {r} B))]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [Matrix.trace_mul_comm _ B]; simp only [Matrix.mul_assoc])).trans
        (integral_trace_mul_colQ_sq hX (B * B) r))
    (fun r s hs t ht ↦ by
      rw [tr6_drop2 hX B (by simp [(Finset.mem_erase.mp hs).1, (Finset.mem_erase.mp ht).1.symm]),
        integral_trace_mul_colQ_mul_eq hX
          (by simp [(Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm])
          (pConst {t} B) (pBQQ hX B {t})]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Matrix.mul_assoc])).trans (integral_trace_mul_colQ_sq hX (B * B) t))
    (fun r s hs t ht ↦ by rw [tr6_drop4 hX B (by simpa [and_comm] using notMem_pair ht), h_rsr hs])
    (fun r s hs t ht ↦ by rw [tr6_drop3 hX B (by simpa [and_comm] using notMem_pair ht), h_rsr hs])
    (fun r s hs t ht ↦ by rw [tr6_drop4 hX B (by simpa using notMem_pair ht), h_rss hs])
    (fun r s hs t ht ↦ by rw [tr6_drop3 hX B (by simpa using notMem_pair ht), h_rss hs])
    (fun r s hs t ht u hu ↦ by
      rw [tr6_drop4 hX B (notMem_triple hu), integral_trace_mul_colQ_eq hX (notMem_pair ht)
          (pMul (pBQQ hX B {r, s}) (pConst {r, s} B))]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [Matrix.trace_mul_comm _ B]; simp only [Matrix.mul_assoc, Matrix.mul_one])).trans
        ((integral_trace_mul_colQ_mul_of_ne hX (B * B) 1 hs).trans
          (congrArg Matrix.trace (Matrix.mul_one _))))]; ring

/-- Integrability of `tr(B * Q²) ^ 2` under `matrixNormalMeasure 0 1 1`. -/
theorem integrable_sq_trace_mul_sampleGramMatrix_sq [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace ^ 2) P := by
  have hB2 := memLp_trace_of
    (memLp_const_mul_matrix B (memLp_sampleGramMatrix_sq_apply hX two_ne_zero))
  simpa only [sq] using integrable_mul_221 hB2 hB2

/-- Exact expectation `𝔼[tr(B Q²)²]` for symmetric `B` (Identity 27, §6.2.4). -/
theorem integral_sq_trace_mul_sampleGramMatrix_sq [IsProbabilityMeasure P]
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace ^ 2 ∂P =
      (N : ℝ) * (2 * (10 + 5 * (n : ℝ) + (n : ℝ) ^ 2 + 5 * (2 + (n : ℝ)) * (N : ℝ) +
        4 * (N : ℝ) ^ 2) * (B * B).trace + ((n : ℝ) ^ 2 * (N : ℝ) +
        2 * (n : ℝ) * (3 + (N : ℝ) + (N : ℝ) ^ 2) +
        (1 + (N : ℝ)) * (10 + (N : ℝ) + (N : ℝ) ^ 2)) * B.trace ^ 2) := by
  have hexp (ω : Ω) : (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace *
      (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace =
      ∑ r : Fin N, ∑ s : Fin N, ∑ t : Fin N, ∑ u : Fin N,
        (B * colQ (X ω) r * colQ (X ω) s).trace * (B * colQ (X ω) t * colQ (X ω) u).trace := by
    have htr : (B * (sampleGramMatrix (X ω) * sampleGramMatrix (X ω))).trace =
        ∑ r : Fin N, ∑ s : Fin N, (B * colQ (X ω) r * colQ (X ω) s).trace := by
      rw [sampleGramMatrix_sq_eq_sum_colQ]
      simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_assoc]
    rw [htr, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_; simp only [Finset.mul_sum]
  simp_rw [sq, hexp]
  rw [integral_sum4 fun r s t u ↦ integrable_mul_221
    (memLp_trace_of ((pBQQ hX B {r, s}).2 2 (by norm_num)))
    (memLp_trace_of ((pBQQ hX B {t, u}).2 2 (by norm_num)))]
  have hIII (r : Fin N) :
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) r).trace * (B * colQ (X ω) r).trace ∂P =
        ((n : ℝ) + 4) * B.trace ^ 2 + (8 + 2 * (n : ℝ)) * (B * B).trace :=
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [colQ_def, Matrix.mul_assoc B, outerProd_mul_self, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, trace_mul_outerProd]; ring)).trans
      (integral_sq_quadForm_mul_norm_sq_stdGaussian (hasLaw_colVec hX r) hB)
  have h2tr {a b : Fin N} (hab : b ∈ Finset.univ.erase a) :
      ∫ ω, (B * colQ (X ω) a * colQ (X ω) b).trace ∂P = B.trace := by
    rw [integral_trace_mul_colQ_eq hX (by simp [(Finset.mem_erase.mp hab).1]) (pBQ hX B a {a}),
      integral_trace_mul_colQ hX B a]
  have h_drop_r (r s : Fin N) (hs : s ∈ Finset.univ.erase r) :
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) s).trace * (B * colQ (X ω) r).trace ∂P =
        2 * (B * B).trace + B.trace ^ 2 := by
    simp_rw [mul_comm ((B * colQ (X _) r * colQ (X _) s).trace)]
    rw [tr2_drop_right hX B (pBQ hX B r {r}) (Finset.mem_singleton_self r)
      (by simp [(Finset.mem_erase.mp hs).1])]; exact integral_sq_trace_colQ_symm hX hB r
  have h_drop_s (r s : Fin N) (hs : s ∈ Finset.univ.erase r) :
      ∫ ω, (B * colQ (X ω) r * colQ (X ω) s).trace * (B * colQ (X ω) s).trace ∂P =
        2 * (B * B).trace + B.trace ^ 2 := by
    simp_rw [mul_comm ((B * colQ (X _) r * colQ (X _) s).trace)]
    rw [tr2_drop_mid hX B (pBQ hX B s {s}) (by simp [(Finset.mem_erase.mp hs).1.symm])
      (Finset.mem_singleton_self s)]; exact integral_sq_trace_colQ_symm hX hB s
  rw [sum_four_eval
    (fun r ↦ (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      rw [colQ_def, Matrix.mul_assoc B, outerProd_mul_self, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, trace_mul_outerProd]; ring)).trans
      (integral_sq_quadForm_mul_norm_pow_four_stdGaussian (hasLaw_colVec hX r) hB))
    (fun r s hs ↦ by
      rw [integral_trace_mul_trace_of_disjoint hX (Finset.disjoint_singleton.mpr
        (Finset.mem_erase.mp hs).1.symm) (pBQQ hX B {r}) (pBQQ hX B {s}),
        integral_trace_mul_colQ_sq hX B r, integral_trace_mul_colQ_sq hX B s])
    (fun r s hs ↦ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [Matrix.trace_mul_comm (B * colQ (X ω) r) (colQ (X ω) s), ← Matrix.mul_assoc,
        colQ_def, colQ_def, trace_mul_outerProd, sq])).trans
      (integral_sq_quadForm_colQ_mul hX hB hs))
    (fun r s hs ↦ (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      have hrev : (B * colQ (X ω) s * colQ (X ω) r).trace =
          (B * colQ (X ω) r * colQ (X ω) s).trace := by
        simp_rw [colQ_def]; rw [← Matrix.trace_transpose, Matrix.transpose_mul,
          Matrix.transpose_mul, outerProd_transpose, outerProd_transpose, hB.eq,
          ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [hrev, Matrix.trace_mul_comm (B * colQ (X ω) r) (colQ (X ω) s), ← Matrix.mul_assoc,
        colQ_def, colQ_def, trace_mul_outerProd, sq])).trans
      (integral_sq_quadForm_colQ_mul hX hB hs))
    (fun r s hs ↦ by rw [tr2_drop_right hX B (pBQQ hX B {r}) (Finset.mem_singleton_self r)
      (by simp [(Finset.mem_erase.mp hs).1]), hIII r])
    (fun r s hs ↦ by rw [tr2_drop_mid hX B (pBQQ hX B {r}) (by simp [(Finset.mem_erase.mp hs).1])
      (Finset.mem_singleton_self r), hIII r])
    (fun r s hs ↦ by
      simp_rw [mul_comm ((B * colQ (X _) r * colQ (X _) s).trace)]
      rw [tr2_drop_right hX B (pBQQ hX B {r}) (Finset.mem_singleton_self r)
        (by simp [(Finset.mem_erase.mp hs).1]), hIII r])
    (fun r s hs ↦ by
      simp_rw [mul_comm ((B * colQ (X _) r * colQ (X _) s).trace)]
      rw [tr2_drop_mid hX B (pBQQ hX B {s}) (by simp [(Finset.mem_erase.mp hs).1.symm])
        (Finset.mem_singleton_self s), hIII s])
    (fun r s hs t ht ↦ by
      rw [integral_trace_mul_trace_of_disjoint hX
        (by simp [Finset.mem_erase] at hs ht ⊢; tauto)
        (pBQQ hX B {r}) (pBQQ hX B {s, t}), integral_trace_mul_colQ_sq hX B r,
        h2tr (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht).1, Finset.mem_univ t⟩)])
    (fun r s hs t ht ↦ by
      rw [integral_trace_mul_trace_of_disjoint hX (Finset.disjoint_singleton_right.mpr
        (notMem_pair ht)) (pBQQ hX B {r, s}) (pBQQ hX B {t}),
        h2tr hs, integral_trace_mul_colQ_sq hX B t])
    (fun r s hs t ht ↦ by
      rw [tr2_drop_right hX B (pBQQ hX B {r, s}) (by simp) (notMem_pair ht), h_drop_r r s hs])
    (fun r s hs t ht ↦ by
      rw [tr2_drop_mid hX B (pBQQ hX B {r, s}) (notMem_pair ht) (by simp), h_drop_r r s hs])
    (fun r s hs t ht ↦ by
      rw [tr2_drop_right hX B (pBQQ hX B {r, s}) (by simp) (notMem_pair ht), h_drop_s r s hs])
    (fun r s hs t ht ↦ by
      rw [tr2_drop_mid hX B (pBQQ hX B {r, s}) (notMem_pair ht) (by simp), h_drop_s r s hs])
    (fun r s hs t ht u hu ↦ by
      rw [integral_trace_mul_trace_of_disjoint hX (disj_pair_pair ht hu) (pBQQ hX B {r, s})
        (pBQQ hX B {t, u}), h2tr hs, h2tr (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,
        Finset.mem_univ u⟩)])]; ring

end Papers.arxiv_2405_02462
