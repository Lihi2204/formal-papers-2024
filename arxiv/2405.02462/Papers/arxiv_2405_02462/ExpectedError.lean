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

public import Papers.arxiv_2405_02462.Defs
public import TauCeti.Probability.Distributions.Wishart.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Section 2: Expected Generalization Error and Optimal Step Sizes

Formalizes Section 2 (`\label{sec:exgenerr}`) and Appendix 6.1 Identities 2, 6, 7, and 16
(`\label{sec:identities}`) of Karthik Duraisamy, "Finite Sample Analysis and Bounds of
Generalization Error of Gradient Descent in In-Context Linear Regression" (`arXiv:2405.02462v2`).
All results are proved under standard Lean axioms.

## Source correspondence

* `arXiv:2405.02462v2` (`ex_article.tex`):
  * Theorem 2.1 (`\label{thm:EE}`, lines 64–94), Equation (2.1) (`\label{eq:ExpectedLoss}`,
    lines 98–101), and optimal step sizes (lines 138–144).
  * Appendix 6.1 Identities 2, 6, 7, and 16 (`\label{sec:identities}`, lines 562, 572, 574, 603).
* Errata (`README.md#formalization-notes`):
  * Multi-output noise expectation is `m σ² (1 + η² n / N)` (`expected_gdPointwiseLoss`), not
    `σ² (m + η² n / N)`; `ΔW` is `m × n` (not Wishart) while `Q = X Xᵀ` is Wishart.
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (matrixNormalMeasure wishartGramMeasure)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

variable {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### 1. Gaussian fourth-moment and Wishart Gram helpers -/

private lemma holderTriple_of {p q r : ℝ≥0} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p⁻¹ + q⁻¹ = r⁻¹) : ENNReal.HolderTriple (p : ℝ≥0∞) (q : ℝ≥0∞) (r : ℝ≥0∞) :=
  ⟨by rw [← ENNReal.coe_inv hp, ← ENNReal.coe_inv hq, ← ENNReal.coe_inv hr, ← ENNReal.coe_add, h]⟩

private lemma memLp_mul_442 {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P :=
  hf.fun_mul hg (hpqr := holderTriple_of (by norm_num) (by norm_num) (by norm_num) (by norm_num))

private lemma integrable_mul_221 {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  memLp_one_iff_integrable.mp <| hf.fun_mul hg
    (hpqr := holderTriple_of (by norm_num) (by norm_num) one_ne_zero (by norm_num))

private lemma gaussianReal_zero_moments {f : Ω → ℝ} {v : ℝ≥0}
    (hf : HasLaw f (gaussianReal 0 v) P) :
    Integrable f P ∧ ∫ ω, f ω ∂P = 0 ∧ Integrable (fun ω ↦ f ω ^ 2) P ∧
      ∫ ω, f ω ^ 2 ∂P = v := by
  have h2 := hf.memLp (memLp_id_gaussianReal 2)
  have hv : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 v = v := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  refine ⟨memLp_one_iff_integrable.mp (by simpa using hf.memLp (memLp_id_gaussianReal 1)),
    by simpa [integral_id_gaussianReal] using hf.integral_eq,
    by simpa only [sq] using integrable_mul_221 h2 h2, ?_⟩
  exact (hf.integral_comp (f := fun t : ℝ ↦ t ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable).trans hv

section EntryMoments
variable [hP : IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
  (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
include hP hX

private lemma hasLaw_entry (i : Fin n) (r : Fin N) :
    HasLaw (fun ω ↦ X ω i r) (gaussianReal 0 1) P :=
  ((hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun).mp hX).2 i r

private lemma iIndepFun_entry : iIndepFun (fun (ij : Fin n × Fin N) ω ↦ X ω ij.1 ij.2) P :=
  ((hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun).mp hX).1

private lemma memLp_entry (i : Fin n) (r : Fin N) (p : ℝ≥0) : MemLp (fun ω ↦ X ω i r) p P :=
  (hasLaw_entry hX i r).memLp (memLp_id_gaussianReal p)

private lemma asm_entry (i : Fin n) (r : Fin N) : AEStronglyMeasurable (fun ω ↦ X ω i r) P :=
  (memLp_entry hX i r 1).aestronglyMeasurable

private lemma aem_entry (i : Fin n) (r : Fin N) : AEMeasurable (fun ω ↦ X ω i r) P :=
  (hasLaw_entry hX i r).aemeasurable

private lemma integral_entry (i : Fin n) (r : Fin N) : ∫ ω, X ω i r ∂P = 0 :=
  (gaussianReal_zero_moments (hasLaw_entry hX i r)).2.1

private lemma integral_sq_entry (i : Fin n) (r : Fin N) : ∫ ω, X ω i r ^ 2 ∂P = 1 := by
  simpa using (gaussianReal_zero_moments (hasLaw_entry hX i r)).2.2.2

private lemma integral_pow_four_entry (i : Fin n) (r : Fin N) : ∫ ω, X ω i r ^ 4 ∂P = 3 := by
  have h := (hasLaw_entry hX i r).integral_comp (f := fun x : ℝ ↦ x ^ 4)
    (measurable_id.pow_const 4).aestronglyMeasurable
  have h4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  simpa [Function.comp_def] using h.trans h4

private lemma integral_mul_entry_eq_ite (i j : Fin n) (r s : Fin N) :
    ∫ ω, X ω i r * X ω j s ∂P = if i = j ∧ r = s then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simpa only [sq] using integral_sq_entry hX i r
  · have hne : ((i, r) : Fin n × Fin N) ≠ (j, s) := fun heq ↦
      h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    rw [((iIndepFun_entry hX).indepFun hne).integral_fun_mul_eq_mul_integral
      (asm_entry hX i r) (asm_entry hX j s), integral_entry hX, zero_mul]

private lemma integrable_mul_four_entry (i j k l : Fin n) (r s : Fin N) :
    Integrable (fun ω ↦ X ω i r * X ω j r * (X ω k s * X ω l s)) P :=
  integrable_mul_221 (memLp_mul_442 (memLp_entry hX i r 4) (memLp_entry hX j r 4))
    (memLp_mul_442 (memLp_entry hX k s 4) (memLp_entry hX l s 4))

private lemma integral_mul_four_same_col_unique (a b c d : Fin n) (r : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    ∫ ω, X ω a r * (X ω b r * X ω c r * X ω d r) ∂P = 0 := by
  let S₁ : Finset (Fin n × Fin N) := {(a, r)}
  let S₂ : Finset (Fin n × Fin N) := {(b, r), (c, r), (d, r)}
  have hind : IndepFun (fun g (x : S₁) ↦ X g x.1.1 x.1.2)
      (fun g (y : S₂) ↦ X g y.1.1 y.1.2) P :=
    (iIndepFun_entry hX).indepFun_finset₀ S₁ S₂
      (by simp [S₁, S₂, hab, hac, had]) fun p ↦ aem_entry hX p.1 p.2
  let φ : (S₁ → ℝ) → ℝ := fun f ↦ f ⟨(a, r), by simp [S₁]⟩
  let ψ : (S₂ → ℝ) → ℝ := fun g ↦
    g ⟨(b, r), by simp [S₂]⟩ * g ⟨(c, r), by simp [S₂]⟩ * g ⟨(d, r), by simp [S₂]⟩
  have hφ : Measurable φ := measurable_pi_apply (⟨(a, r), by simp [S₁]⟩ : S₁)
  have hψ : Measurable ψ :=
    ((measurable_pi_apply (⟨(b, r), by simp [S₂]⟩ : S₂)).fun_mul
      (measurable_pi_apply (⟨(c, r), by simp [S₂]⟩ : S₂))).fun_mul
      (measurable_pi_apply (⟨(d, r), by simp [S₂]⟩ : S₂))
  have hind' := hind.comp hφ hψ
  dsimp only [Function.comp_def, φ, ψ] at hind'
  rw [hind'.integral_fun_mul_eq_mul_integral (asm_entry hX a r)
    (((asm_entry hX b r).mul (asm_entry hX c r)).mul (asm_entry hX d r)),
    integral_entry hX, zero_mul]

private lemma integral_mul_sq_sq_same_col (a b : Fin n) (r : Fin N) (hab : a ≠ b) :
    ∫ ω, X ω a r ^ 2 * X ω b r ^ 2 ∂P = 1 := by
  have hne : ((a, r) : Fin n × Fin N) ≠ (b, r) := fun h ↦ hab (congrArg Prod.fst h)
  have hind := ((iIndepFun_entry hX).indepFun hne).comp₀ (aem_entry hX a r) (aem_entry hX b r)
    (continuous_pow 2).measurable.aemeasurable (continuous_pow 2).measurable.aemeasurable
  dsimp only [Function.comp_def] at hind
  rw [hind.integral_fun_mul_eq_mul_integral ((asm_entry hX a r).pow 2) ((asm_entry hX b r).pow 2)]
  simp [integral_sq_entry hX]

private lemma integral_mul_four_matrixEntry (i j k l : Fin n) (r s : Fin N) :
    ∫ ω, X ω i r * X ω j r * (X ω k s * X ω l s) ∂P =
      (if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) +
        (if r = s ∧ i = k ∧ j = l then 1 else 0) +
        (if r = s ∧ i = l ∧ j = k then 1 else 0) := by
  by_cases hrs : r = s
  · subst hrs
    have huniq {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
        (heq : ∀ ω, X ω i r * X ω j r * (X ω k r * X ω l r) =
          X ω a r * (X ω b r * X ω c r * X ω d r)) :
        ∫ ω, X ω i r * X ω j r * (X ω k r * X ω l r) ∂P = 0 := by
      simp_rw [heq]; exact integral_mul_four_same_col_unique hX a b c d r hab hac had
    have hpair {a b : Fin n} (hab : a ≠ b)
        (heq : ∀ ω, X ω i r * X ω j r * (X ω k r * X ω l r) = X ω a r ^ 2 * X ω b r ^ 2) :
        ∫ ω, X ω i r * X ω j r * (X ω k r * X ω l r) ∂P = 1 := by
      simp_rw [heq]; exact integral_mul_sq_sq_same_col hX a b r hab
    by_cases hi : i ≠ j ∧ i ≠ k ∧ i ≠ l
    · rw [huniq hi.1 hi.2.1 hi.2.2 fun _ ↦ by ring]; simp [hi.1, hi.2.1, hi.2.2]
    by_cases hj : j ≠ i ∧ j ≠ k ∧ j ≠ l
    · rw [huniq hj.1 hj.2.1 hj.2.2 fun _ ↦ by ring]; simp [hj.2.1, hj.2.2, Ne.symm hj.1]
    by_cases hk : k ≠ i ∧ k ≠ j ∧ k ≠ l
    · rw [huniq hk.1 hk.2.1 hk.2.2 fun _ ↦ by ring]; simp [hk.2.2, Ne.symm hk.1, Ne.symm hk.2.1]
    by_cases hl : l ≠ i ∧ l ≠ j ∧ l ≠ k
    · rw [huniq hl.1 hl.2.1 hl.2.2 fun _ ↦ by ring]
      simp [Ne.symm hl.1, Ne.symm hl.2.1, Ne.symm hl.2.2]
    by_cases hij : i = j
    · subst hij; by_cases hkl : k = l
      · subst hkl; by_cases hik : i = k
        · subst hik; rw [show (fun ω ↦ X ω i r * X ω i r * (X ω i r * X ω i r)) =
            fun ω ↦ X ω i r ^ 4 from funext fun _ ↦ by ring, integral_pow_four_entry hX i r]
          norm_num
        · rw [hpair hik fun _ ↦ by ring]; simp [hik]
      · exact absurd ((by_contra fun h ↦ hk ⟨h, h, hkl⟩).trans
          (by_contra fun h ↦ hl ⟨h, h, Ne.symm hkl⟩).symm) hkl
    by_cases hik : i = k
    · subst hik; have hjl : j = l := by_contra fun h ↦ hj ⟨Ne.symm hij, Ne.symm hij, h⟩
      subst hjl; rw [hpair hij fun _ ↦ by ring]; simp [hij]
    have hil : i = l := by_contra fun h ↦ hi ⟨hij, hik, h⟩; subst hil
    have hjk : j = k := by_contra fun h ↦ hj ⟨Ne.symm hij, h, Ne.symm hij⟩; subst hjk
    rw [hpair hij fun _ ↦ by ring]; simp [hij, Ne.symm hij]
  · let S₁ : Finset (Fin n × Fin N) := {(i, r), (j, r)}
    let S₂ : Finset (Fin n × Fin N) := {(k, s), (l, s)}
    have hind : IndepFun (fun a (x : S₁) ↦ X a x.1.1 x.1.2)
        (fun a (y : S₂) ↦ X a y.1.1 y.1.2) P :=
      (iIndepFun_entry hX).indepFun_finset₀ S₁ S₂
        (by simp [S₁, S₂, Finset.disjoint_left, hrs]) fun p ↦ aem_entry hX p.1 p.2
    let φ : (S₁ → ℝ) → ℝ := fun f ↦ f ⟨(i, r), by simp [S₁]⟩ * f ⟨(j, r), by simp [S₁]⟩
    let ψ : (S₂ → ℝ) → ℝ := fun g ↦ g ⟨(k, s), by simp [S₂]⟩ * g ⟨(l, s), by simp [S₂]⟩
    have hφ : Measurable φ :=
      (measurable_pi_apply (⟨(i, r), by simp [S₁]⟩ : S₁)).mul
        (measurable_pi_apply (⟨(j, r), by simp [S₁]⟩ : S₁))
    have hψ : Measurable ψ :=
      (measurable_pi_apply (⟨(k, s), by simp [S₂]⟩ : S₂)).mul
        (measurable_pi_apply (⟨(l, s), by simp [S₂]⟩ : S₂))
    have hind' := hind.comp hφ hψ
    dsimp only [Function.comp_def, φ, ψ] at hind'
    rw [hind'.integral_fun_mul_eq_mul_integral ((asm_entry hX i r).mul (asm_entry hX j r))
      ((asm_entry hX k s).mul (asm_entry hX l s))]
    change (∫ ω, X ω i r * X ω j r ∂P) * (∫ ω, X ω k s * X ω l s ∂P) = _
    rw [integral_mul_entry_eq_ite hX i j r r, integral_mul_entry_eq_ite hX k l s s]; simp [hrs]

end EntryMoments

/-- Under `matrixNormalMeasure 0 1 1`, `Q = X * Xᵀ` has the Wishart Gram distribution. -/
theorem hasLaw_wishartGram_sampleGramMatrix [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    HasLaw (fun ω ↦ (⟨sampleGramMatrix (X ω),
        Matrix.isHermitian_iff_isSelfAdjoint.mp
          (by simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            sampleGramMatrix_transpose (X ω))⟩ :
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) (wishartGramMeasure N 1) P := by
  have hPi : HasLaw (fun ω (p : Fin N × Fin n) ↦ X ω p.2 p.1)
      (Measure.pi fun _ : Fin N × Fin n ↦ gaussianReal 0 1) P :=
    ((iIndepFun_entry hX).precomp (Equiv.prodComm (Fin N) (Fin n)).injective).hasLaw_pi
      fun p ↦ hasLaw_entry hX p.2 p.1
  have hColsRaw : HasLaw (fun ω (r : Fin N) (i : Fin n) ↦ X ω i r)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P :=
    (MeasurePreserving.mk (MeasurableEquiv.curry (Fin N) (Fin n) ℝ).measurable (by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (X := ℝ)
          (fun (_ : Fin N) (_ : Fin n) ↦ gaussianReal 0 1))).fun_comp_hasLaw hPi
  let g : (Fin N → Fin n → ℝ) → (Fin N → EuclideanSpace ℝ (Fin n)) :=
    fun f r ↦ WithLp.toLp 2 (f r)
  have hm : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    WithLp.measurable_toLp 2 _
  have hCols : HasLaw (fun ω (r : Fin N) ↦ WithLp.toLp 2 fun i : Fin n ↦ X ω i r)
      (Measure.pi fun _ : Fin N ↦ multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P :=
    (MeasurePreserving.mk (f := g) (measurable_pi_iff.mpr fun r ↦
      hm.comp (measurable_pi_apply r)) (by
        rw [Measure.pi_map_pi fun _ ↦ hm.aemeasurable]
        simp only [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one])).fun_comp_hasLaw
      hColsRaw
  have hWish := (MeasurePreserving.mk TauCeti.Probability.measurable_wishartGram
    (TauCeti.Probability.wishartGramMeasure_eq_map_pi N
      (1 : Matrix (Fin n) (Fin n) ℝ)).symm).fun_comp_hasLaw hCols
  refine hWish.congr (Filter.Eventually.of_forall fun ω ↦ Subtype.ext ?_)
  ext i j; simp [TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
    sampleGramMatrix_apply]

/-! ### 2. Quadratic sample-Gram matrix identities -/

private lemma integral_sum2 {α β : Type*} [Fintype α] [Fintype β] {f : α → β → Ω → ℝ}
    (hf : ∀ a b, Integrable (f a b) P) :
    ∫ ω, ∑ a, ∑ b, f a b ω ∂P = ∑ a, ∑ b, ∫ ω, f a b ω ∂P := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hf a b

private lemma integral_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {f : α → β → γ → Ω → ℝ} (hf : ∀ a b c, Integrable (f a b c) P) :
    ∫ ω, ∑ a, ∑ b, ∑ c, f a b c ω ∂P = ∑ a, ∑ b, ∑ c, ∫ ω, f a b c ω ∂P := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ hf a b c]
  exact Finset.sum_congr rfl fun a _ ↦ integral_sum2 (hf a)

private lemma integral_sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {f : α → β → γ → δ → Ω → ℝ} (hf : ∀ a b c d, Integrable (f a b c d) P) :
    ∫ ω, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d ω ∂P = ∑ a, ∑ b, ∑ c, ∑ d, ∫ ω, f a b c d ω ∂P := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hf a b c d]
  exact Finset.sum_congr rfl fun a _ ↦ integral_sum3 (hf a)

private lemma integral_matrix_apply {F : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) P) (i : Fin m) (j : Fin n) :
    (∫ ω, F ω ∂P) i j = ∫ ω, F ω i j ∂P := by
  let e : Matrix (Fin m) (Fin n) ℝ ≃L[ℝ] (Fin m × Fin n → ℝ) :=
    (LinearEquiv.mk ⟨⟨fun A p ↦ A p.1 p.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      (fun f ↦ Matrix.of fun a b ↦ f (a, b)) (fun _ ↦ rfl) (fun _ ↦ rfl)).toContinuousLinearEquiv
  have he (ω : Ω) : e (F ω) = ∑ p : Fin m × Fin n, F ω p.1 p.2 • Pi.single p (1 : ℝ) := by
    ext ⟨a, b⟩; change F ω a b = _; simp [Pi.single_apply]
  have hint : ∫ ω, e (F ω) ∂P =
      ∑ p : Fin m × Fin n, (∫ ω, F ω p.1 p.2 ∂P) • Pi.single p (1 : ℝ) := by
    simp_rw [he]
    rw [integral_finsetSum _ fun p _ ↦
      (hF p.1 p.2).smul_const (Pi.single p (1 : ℝ) : Fin m × Fin n → ℝ)]
    exact Finset.sum_congr rfl fun p _ ↦
      integral_smul_const _ (Pi.single p (1 : ℝ) : Fin m × Fin n → ℝ)
  have hcomp := congr_fun ((e.integral_comp_comm F).symm.trans hint) (i, j)
  change (∫ ω, F ω ∂P) i j = _ at hcomp; simpa [Pi.single_apply] using hcomp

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

/-- Entrywise integrability of the sample Gram matrix `Q = X * Xᵀ`. -/
theorem integrable_sampleGramMatrix_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (i j : Fin n) : Integrable (fun ω ↦ sampleGramMatrix (X ω) i j) P := by
  simp_rw [sampleGramMatrix_apply]
  exact integrable_finsetSum _ fun r _ ↦
    integrable_mul_221 (memLp_entry hX i r 2) (memLp_entry hX j r 2)

/-- First moment of the sample Gram matrix: `𝔼[X * Xᵀ] = N • I_n`. -/
theorem integral_sampleGramMatrix [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, sampleGramMatrix (X ω) ∂P = (N : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; rw [integral_matrix_apply (integrable_sampleGramMatrix_apply hX) i j]
  simp_rw [sampleGramMatrix_apply]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_mul_221 (memLp_entry hX i r 2) (memLp_entry hX j r 2)]
  simp [integral_mul_entry_eq_ite hX, Matrix.one_apply]

/-- Integrability of `tr(B * Q)` for a fixed `n × n` matrix `B`. -/
theorem integrable_trace_mul_sampleGramMatrix [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * sampleGramMatrix (X ω)).trace) P :=
  (integral_trace_mul_const B (integrable_sampleGramMatrix_apply hX)).1

/-- Exact expectation of the weighted trace `𝔼[tr(B * Q)] = N * tr(B)`. -/
theorem integral_trace_mul_sampleGramMatrix [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω)).trace ∂P = (N : ℝ) * B.trace := by
  rw [(integral_trace_mul_const B (integrable_sampleGramMatrix_apply hX)).2,
    integral_sampleGramMatrix hX, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]

private lemma sq_trace_sampleGramMatrix_eq (X : Matrix (Fin n) (Fin N) ℝ) :
    (sampleGramMatrix X).trace ^ 2 = ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin N, ∑ s : Fin N,
      X i r * X i r * (X k s * X k s) := by
  rw [sq, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, sampleGramMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]

/-- Integrability of `(tr(Q)) ^ 2`. -/
theorem integrable_sq_trace_sampleGramMatrix [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (sampleGramMatrix (X ω)).trace ^ 2) P := by
  simp_rw [sq_trace_sampleGramMatrix_eq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦
      integrable_mul_four_entry hX i i k k r s

/-- Exact second moment of the trace `𝔼[(tr Q) ^ 2] = N * (2 * n + N * n ^ 2)`. -/
theorem integral_sq_trace_sampleGramMatrix [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (sampleGramMatrix (X ω)).trace ^ 2 ∂P =
      (N : ℝ) * (2 * (n : ℝ) + (N : ℝ) * (n : ℝ) ^ 2) := by
  simp_rw [sq_trace_sampleGramMatrix_eq]
  rw [integral_sum4 fun i k r s ↦ integrable_mul_four_entry hX i i k k r s]
  have hterm (i k : Fin n) (r s : Fin N) :
      ∫ ω, X ω i r * X ω i r * (X ω k s * X ω k s) ∂P =
        1 + if i = k then (if s = r then (2 : ℝ) else 0) else 0 := by
    rw [integral_mul_four_matrixEntry hX i i k k r s]
    by_cases hik : i = k <;> by_cases hrs : r = s <;> simp [hik, hrs, eq_comm]; norm_num
  simp_rw [hterm]; simp [Finset.sum_add_distrib, Finset.sum_ite_eq']; ring

private lemma sampleGramMatrix_sq_apply_eq (X : Matrix (Fin n) (Fin N) ℝ) (i l : Fin n) :
    (sampleGramMatrix X * sampleGramMatrix X) i l =
      ∑ k : Fin n, ∑ r : Fin N, ∑ s : Fin N, X i r * X k r * (X k s * X l s) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [sampleGramMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]

/-- Entrywise integrability of `Q * Q`. -/
theorem integrable_sampleGramMatrix_sq_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (i l : Fin n) :
    Integrable (fun ω ↦ (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)) i l) P := by
  simp_rw [sampleGramMatrix_sq_apply_eq]
  exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s _ ↦ integrable_mul_four_entry hX i k k l r s

/-- Second moment of the sample Gram matrix: `𝔼[Q ^ 2] = (N * (N + n + 1)) • I_n`. -/
theorem integral_sampleGramMatrix_sq [IsProbabilityMeasure P] {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, sampleGramMatrix (X ω) * sampleGramMatrix (X ω) ∂P =
      ((N : ℝ) * ((N : ℝ) + (n : ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i l; rw [integral_matrix_apply (integrable_sampleGramMatrix_sq_apply hX) i l]
  simp_rw [sampleGramMatrix_sq_apply_eq]
  rw [integral_sum3 fun k r s ↦ integrable_mul_four_entry hX i k k l r s]
  by_cases hil : i = l
  · subst hil
    have h1 (k : Fin n) (r s : Fin N) :
        ∫ ω, X ω i r * X ω k r * (X ω k s * X ω i s) ∂P =
          (if k = i then (1 : ℝ) else 0) + (if k = i then (if s = r then 1 else 0) else 0) +
            (if s = r then 1 else 0) := by
      rw [integral_mul_four_matrixEntry hX i k k i r s]
      by_cases hki : k = i <;> by_cases hrs : r = s <;> simp [hki, hrs, eq_comm]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; simp; ring
  · have h0 (k : Fin n) (r s : Fin N) :
        ∫ ω, X ω i r * X ω k r * (X ω k s * X ω l s) ∂P = 0 := by
      rw [integral_mul_four_matrixEntry hX i k k l r s]
      by_cases hik : i = k
      · subst hik; simp [hil]
      · simp [hik, hil]
    simp [h0, hil]

/-- Integrability of `tr(B * Q * Q)` for a fixed `n × n` matrix `B`. -/
theorem integrable_trace_mul_sampleGramMatrix_sq [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (B * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace) P := by
  simpa only [Matrix.mul_assoc] using
    (integral_trace_mul_const B (integrable_sampleGramMatrix_sq_apply hX)).1

/-- Exact expectation of `𝔼[tr(B * Q * Q)] = tr(B) * N * (N + n + 1)`. -/
theorem integral_trace_mul_sampleGramMatrix_sq [IsProbabilityMeasure P]
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (B * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace ∂P =
      B.trace * (N : ℝ) * ((N : ℝ) + (n : ℝ) + 1) := by
  simp_rw [Matrix.mul_assoc]
  rw [(integral_trace_mul_const B (integrable_sampleGramMatrix_sq_apply hX)).2,
    integral_sampleGramMatrix_sq hX, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul]; ring

/-- Integrability of `tr(Q * Q)`. -/
theorem integrable_trace_sampleGramMatrix_sq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace) P := by
  simpa only [Matrix.one_mul] using
    integrable_trace_mul_sampleGramMatrix_sq (1 : Matrix (Fin n) (Fin n) ℝ) hX

/-- Exact expectation `𝔼[tr(Q * Q)] = N * n * (N + n + 1)`. -/
theorem integral_trace_sampleGramMatrix_sq [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) :
    ∫ ω, (sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace ∂P =
      (N : ℝ) * (n : ℝ) * ((N : ℝ) + (n : ℝ) + 1) := by
  have h := integral_trace_mul_sampleGramMatrix_sq (1 : Matrix (Fin n) (Fin n) ℝ) hX
  simp only [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] at h; rw [h]; ring

/-! ### 3. One-step gradient descent update mean and Frobenius variance -/

private lemma measurable_sampleGramMatrix_entry (k j : Fin n) :
    Measurable fun M : Matrix (Fin n) (Fin N) ℝ ↦ sampleGramMatrix M k j := by
  simp_rw [sampleGramMatrix_apply]
  exact Finset.measurable_sum Finset.univ fun s _ ↦
    (Matrix.measurable_apply (i := k) (j := s)).mul (Matrix.measurable_apply (i := j) (j := s))

private lemma memLp_sampleGramMatrix_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (k j : Fin n) : MemLp (fun ω ↦ sampleGramMatrix (X ω) k j) 2 P := by
  simp_rw [sampleGramMatrix_apply]
  exact memLp_finsetSum _ fun r _ ↦ memLp_mul_442 (memLp_entry hX k r 4) (memLp_entry hX j r 4)

private lemma memLp_mul_transpose_apply [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) (i : Fin m) (j : Fin n) :
    MemLp (fun ω ↦ (Z ω * (X ω)ᵀ) i j) 2 P := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  exact memLp_finsetSum _ fun r _ ↦ memLp_mul_442 (memLp_entry hZ i r 4) (memLp_entry hX j r 4)

private lemma integral_matrix_mul_transpose [IsProbabilityMeasure P]
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) (hXZ : IndepFun X Z P) :
    ∫ ω, Z ω * (X ω)ᵀ ∂P = 0 := by
  ext i j
  rw [integral_matrix_apply (fun a b ↦ (memLp_mul_transpose_apply hX hZ a b).integrable one_le_two)
    i j]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_mul_221 (memLp_entry hZ i r 2) (memLp_entry hX j r 2)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hind := hXZ.symm.comp (Matrix.measurable_apply (i := i) (j := r))
    (Matrix.measurable_apply (i := j) (j := r))
  dsimp only [Function.comp_def] at hind
  rw [hind.integral_fun_mul_eq_mul_integral (asm_entry hZ i r) (asm_entry hX j r),
    integral_entry hZ, zero_mul]

/-- Entrywise integrability of the one-step gradient descent weight increment `gdWeightUpdate`. -/
theorem integrable_gdWeightUpdate_apply [IsProbabilityMeasure P] (η : ℝ)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) (i : Fin m) (j : Fin n) :
    Integrable (fun ω ↦ gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) i j) P := by
  simp_rw [gdWeightUpdate_linearResponse, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  exact ((integrable_finsetSum _ fun k _ ↦
    (integrable_sampleGramMatrix_apply hX k j).const_mul _).const_mul _).add
    (((memLp_mul_transpose_apply hX hZ i j).integrable one_le_two).const_mul _)

/-- Mean of the one-step gradient descent weight increment: `𝔼[ΔW] = η • (W₁ - W₀)`. -/
theorem integral_gdWeightUpdate [IsProbabilityMeasure P] (hN : 0 < N) (η : ℝ)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) (hXZ : IndepFun X Z P) :
    ∫ ω, gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) ∂P = η • (W₁ - W₀) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i j
  rw [integral_matrix_apply (integrable_gdWeightUpdate_apply η W₀ W₁ σ hX hZ) i j]
  simp_rw [gdWeightUpdate_linearResponse, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : Integrable (fun ω ↦ ((W₁ - W₀) * sampleGramMatrix (X ω)) i j) P := by
    simp_rw [Matrix.mul_apply]
    exact integrable_finsetSum _ fun k _ ↦ (integrable_sampleGramMatrix_apply hX k j).const_mul _
  rw [integral_add (h1.const_mul _)
      (((memLp_mul_transpose_apply hX hZ i j).integrable one_le_two).const_mul _),
    integral_const_mul, integral_const_mul, ← integral_matrix_apply
      (fun a b ↦ (memLp_mul_transpose_apply hX hZ a b).integrable one_le_two) i j,
    integral_matrix_mul_transpose hX hZ hXZ, Matrix.zero_apply, mul_zero, add_zero]
  simp_rw [Matrix.mul_apply, Matrix.sub_apply]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_sampleGramMatrix_apply hX k j).const_mul _]
  have hQ (k : Fin n) : ∫ ω, (W₁ i k - W₀ i k) * sampleGramMatrix (X ω) k j ∂P =
      (W₁ i k - W₀ i k) * ((N : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) k j := by
    rw [integral_const_mul, ← integral_matrix_apply (integrable_sampleGramMatrix_apply hX) k j,
      integral_sampleGramMatrix hX]
  simp_rw [hQ, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [hN0]

/-- Integrability of the squared centered Frobenius norm `‖ΔW - η • (W₁ - W₀)‖_F ^ 2`. -/
theorem integrable_norm_sq_gdWeightUpdate_sub [IsProbabilityMeasure P] (η : ℝ)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦
      ‖gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) - η • (W₁ - W₀)‖ ^ 2)
      P := by
  simp_rw [frobenius_norm_sq_eq_sum_sq, gdWeightUpdate_linearResponse]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hmem : MemLp (fun ω ↦
      ((η / (N : ℝ)) • ((W₁ - W₀) * sampleGramMatrix (X ω)) +
        (σ * (η / (N : ℝ))) • (Z ω * (X ω)ᵀ) - η • (W₁ - W₀)) i j) 2 P := by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    have hZX := memLp_mul_transpose_apply hX hZ i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hZX
    exact (((memLp_finsetSum _ fun k _ ↦ (memLp_sampleGramMatrix_apply hX k j).const_mul
      (W₁ i k - W₀ i k)).const_mul _).add (hZX.const_mul _)).sub (memLp_const _)
  simpa only [sq] using integrable_mul_221 hmem hmem

/-- Exact Frobenius variance of `ΔW` around `η • (W₁ - W₀)` for `0 < N`. -/
theorem integral_norm_sq_gdWeightUpdate_sub [IsProbabilityMeasure P] (hN : 0 < N) (η : ℝ)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) (hXZ : IndepFun X Z P) :
    ∫ ω, ‖gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) -
        η • (W₁ - W₀)‖ ^ 2 ∂P =
      (η ^ 2 / (N : ℝ)) * (((n : ℝ) + 1) * ‖W₁ - W₀‖ ^ 2 + (m : ℝ) * (n : ℝ) * σ ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let A := W₁ - W₀; let B := Aᵀ * A
  let U : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    (η / (N : ℝ)) • (A * sampleGramMatrix (X ω) - (N : ℝ) • A)
  let V : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (σ * (η / (N : ℝ))) • (Z ω * (X ω)ᵀ)
  have hsplit (ω : Ω) :
      gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) - η • A = U ω + V ω := by
    have hηA : η • A = (η / (N : ℝ)) • ((N : ℝ) • A) := by rw [smul_smul, div_mul_cancel₀ _ hN0]
    rw [gdWeightUpdate_linearResponse, show W₁ - W₀ = A from rfl, hηA]
    ext i j; simp only [U, V, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hU_sq : (fun ω ↦ ‖U ω‖ ^ 2) = fun ω ↦ (η / (N : ℝ)) ^ 2 *
      ((B * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace -
        2 * (N : ℝ) * (B * sampleGramMatrix (X ω)).trace + (N : ℝ) ^ 2 * B.trace) := by
    ext ω; dsimp only [U, B]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; congr 1
    rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_smul, sampleGramMatrix_transpose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [show (sampleGramMatrix (X ω) * Aᵀ * (A * sampleGramMatrix (X ω))).trace =
        (Aᵀ * A * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A, Matrix.trace_mul_comm],
      show (sampleGramMatrix (X ω) * Aᵀ * A).trace = (Aᵀ * A * sampleGramMatrix (X ω)).trace by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm],
      Matrix.mul_assoc Aᵀ A (sampleGramMatrix (X ω))]; ring
  let T1 : Ω → ℝ := fun ω ↦ (B * sampleGramMatrix (X ω) * sampleGramMatrix (X ω)).trace
  let T2 : Ω → ℝ := fun ω ↦ 2 * (N : ℝ) * (B * sampleGramMatrix (X ω)).trace
  have hT1 : Integrable T1 P := integrable_trace_mul_sampleGramMatrix_sq B hX
  have hT2 : Integrable T2 P := (integrable_trace_mul_sampleGramMatrix B hX).const_mul _
  have hT12 : Integrable (fun ω ↦ T1 ω - T2 ω) P := hT1.sub hT2
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P := by
    rw [hU_sq]; exact (hT12.add (integrable_const _)).const_mul _
  have hU_eval : ∫ ω, ‖U ω‖ ^ 2 ∂P = (η ^ 2 / (N : ℝ)) * (((n : ℝ) + 1) * ‖A‖ ^ 2) := by
    rw [hU_sq, integral_const_mul,
      integral_add (f := fun ω ↦ T1 ω - T2 ω) (g := fun _ ↦ (N : ℝ) ^ 2 * B.trace)
        hT12 (integrable_const _),
      integral_sub (f := T1) (g := T2) hT1 hT2, integral_const_mul, integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_trace_mul_sampleGramMatrix_sq B hX,
      integral_trace_mul_sampleGramMatrix B hX, ← frobenius_norm_sq_eq_trace_transpose_mul A]
    field_simp [hN0]; ring
  have hV_sq : (fun ω ↦ ‖V ω‖ ^ 2) = fun ω ↦ (σ * (η / (N : ℝ))) ^ 2 *
      ∑ i : Fin m, ∑ j : Fin n, ∑ r : Fin N, ∑ s : Fin N,
        (Z ω i r * Z ω i s) * (X ω j r * X ω j s) := by
    ext ω; dsimp only [V]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, frobenius_norm_sq_eq_sum_sq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hZX_int (i : Fin m) (j : Fin n) (r s : Fin N) :
      Integrable (fun ω ↦ (Z ω i r * Z ω i s) * (X ω j r * X ω j s)) P :=
    integrable_mul_221 (memLp_mul_442 (memLp_entry hZ i r 4) (memLp_entry hZ i s 4))
      (memLp_mul_442 (memLp_entry hX j r 4) (memLp_entry hX j s 4))
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P := by
    rw [hV_sq]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hZX_int i j r s).const_mul _
  have hV_eval : ∫ ω, ‖V ω‖ ^ 2 ∂P = (η ^ 2 / (N : ℝ)) * ((m : ℝ) * (n : ℝ) * σ ^ 2) := by
    rw [hV_sq, integral_const_mul, integral_sum4 hZX_int]
    have hterm (i : Fin m) (j : Fin n) (r s : Fin N) :
        ∫ ω, (Z ω i r * Z ω i s) * (X ω j r * X ω j s) ∂P = if s = r then 1 else 0 := by
      have hmZ : Measurable fun M : Matrix (Fin m) (Fin N) ℝ ↦ M i r * M i s :=
        (Matrix.measurable_apply (i := i) (j := r)).mul (Matrix.measurable_apply (i := i) (j := s))
      have hmX : Measurable fun M : Matrix (Fin n) (Fin N) ℝ ↦ M j r * M j s :=
        (Matrix.measurable_apply (i := j) (j := r)).mul (Matrix.measurable_apply (i := j) (j := s))
      have hind := hXZ.symm.comp hmZ hmX; dsimp only [Function.comp_def] at hind
      rw [hind.integral_fun_mul_eq_mul_integral
        ((asm_entry hZ i r).mul (asm_entry hZ i s)) ((asm_entry hX j r).mul (asm_entry hX j s)),
        integral_mul_entry_eq_ite hZ i i r s, integral_mul_entry_eq_ite hX j j r s]
      by_cases hrs : r = s <;> simp [hrs, eq_comm]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; simp; field_simp [hN0]
  have hUV_eq : (fun ω ↦ ⟪U ω, V ω⟫_ℝ) = fun ω ↦ (σ * (η / (N : ℝ))) *
      ∑ i : Fin m, ∑ j : Fin n, ∑ r : Fin N, (U ω i j * X ω j r) * Z ω i r := by
    ext ω; rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [V, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  have h884 := holderTriple_of (p := 8) (q := 8) (r := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hUX_memLp (i : Fin m) (j : Fin n) (r : Fin N) : MemLp (fun ω ↦ U ω i j * X ω j r) 2 P := by
    have hQij (k : Fin n) : MemLp (fun ω ↦ sampleGramMatrix (X ω) k j) 4 P := by
      simp_rw [sampleGramMatrix_apply]
      exact memLp_finsetSum _ fun s _ ↦
        (memLp_entry hX k s 8).fun_mul (memLp_entry hX j s 8) (hpqr := h884)
    have hUij : MemLp (fun ω ↦ U ω i j) 4 P := by
      dsimp only [U]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply]
      exact ((memLp_finsetSum _ fun k _ ↦ (hQij k).const_mul (A i k)).sub
        (memLp_const _)).const_mul _
    exact memLp_mul_442 hUij (memLp_entry hX j r 4)
  have hUV_term_int (i : Fin m) (j : Fin n) (r : Fin N) :
      Integrable (fun ω ↦ (U ω i j * X ω j r) * Z ω i r) P :=
    integrable_mul_221 (hUX_memLp i j r) (memLp_entry hZ i r 2)
  have hUV_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) P := by
    rw [hUV_eq]; exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun r _ ↦ hUV_term_int i j r).const_mul _
  have hUV_eval : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂P = 0 := by
    rw [hUV_eq, integral_const_mul, integral_sum3 hUV_term_int]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_)
    have hmUX : Measurable fun M : Matrix (Fin n) (Fin N) ℝ ↦
        ((η / (N : ℝ)) • (A * sampleGramMatrix M - (N : ℝ) • A)) i j * M j r := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply]
      exact (Measurable.const_mul (Measurable.sub (Finset.measurable_sum Finset.univ fun k _ ↦
        Measurable.const_mul (measurable_sampleGramMatrix_entry k j) _) measurable_const) _).mul
        (Matrix.measurable_apply (i := j) (j := r))
    have hind := hXZ.comp hmUX (Matrix.measurable_apply (i := i) (j := r))
    dsimp only [Function.comp_def] at hind
    rw [hind.integral_fun_mul_eq_mul_integral (hUX_memLp i j r).aestronglyMeasurable
      (asm_entry hZ i r), integral_entry hZ, mul_zero]
  rw [show (fun ω ↦ ‖gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) -
        η • (W₁ - W₀)‖ ^ 2) = fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ + ‖V ω‖ ^ 2 from
      funext fun ω ↦ by rw [hsplit ω, norm_add_sq_real]]
  rw [integral_add (f := fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ) (g := fun ω ↦ ‖V ω‖ ^ 2)
      (hU_int.add (hUV_int.const_mul 2)) hV_int,
    integral_add (f := fun ω ↦ ‖U ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪U ω, V ω⟫_ℝ)
      hU_int (hUV_int.const_mul 2),
    integral_const_mul, hUV_eval, mul_zero, add_zero, hU_eval, hV_eval]
  change (η ^ 2 / (N : ℝ)) * (((n : ℝ) + 1) * ‖A‖ ^ 2) +
    (η ^ 2 / (N : ℝ)) * ((m : ℝ) * (n : ℝ) * σ ^ 2) = _; ring

/-! ### 4. Expected generalization error and systematic loss -/

private lemma hasLaw_inner_stdGaussian {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪u, x⟫_ℝ)
      (gaussianReal 0 (‖u‖ ^ 2).toNNReal) (stdGaussian (EuclideanSpace ℝ (Fin k))) where
  aemeasurable := (innerSL ℝ u).continuous.measurable.aemeasurable
  map_eq := by
    change (stdGaussian (EuclideanSpace ℝ (Fin k))).map (innerSL ℝ u) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]

private lemma integral_add_mul_sq_gaussianReal [IsProbabilityMeasure P] (c σ : ℝ) {f : Ω → ℝ}
    (hf : HasLaw f (gaussianReal 0 1) P) :
    Integrable (fun ω ↦ (c + σ * f ω) ^ 2) P ∧ (∫ ω, (c + σ * f ω) ^ 2 ∂P) = c ^ 2 + σ ^ 2 := by
  have hm := gaussianReal_zero_moments hf
  have heq : (fun ω ↦ (c + σ * f ω) ^ 2) = fun ω ↦ c ^ 2 + 2 * σ * c * f ω + σ ^ 2 * f ω ^ 2 :=
    funext fun _ ↦ by ring
  have h1 : Integrable (fun ω ↦ c ^ 2 + 2 * σ * c * f ω) P :=
    (integrable_const _).add (hm.1.const_mul _)
  have h2 : Integrable (fun ω ↦ σ ^ 2 * f ω ^ 2) P := hm.2.2.1.const_mul _
  refine ⟨by rw [heq]; exact h1.add h2, ?_⟩
  rw [heq, integral_add (f := fun ω ↦ c ^ 2 + 2 * σ * c * f ω) (g := fun ω ↦ σ ^ 2 * f ω ^ 2)
      h1 h2,
    integral_add (f := fun _ ↦ c ^ 2) (g := fun ω ↦ 2 * σ * c * f ω)
      (integrable_const _) (hm.1.const_mul _),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul, hm.2.1, mul_zero,
    add_zero, integral_const_mul, hm.2.2.2, NNReal.coe_one, mul_one]

private lemma integrable_and_integral_test_gaussian (D : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    let μx := stdGaussian (EuclideanSpace ℝ (Fin n))
    let μz := stdGaussian (EuclideanSpace ℝ (Fin m))
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ‖D.toEuclideanLin p.1 + σ • p.2‖ ^ 2) (μx.prod μz) ∧
      (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
          ‖D.toEuclideanLin p.1 + σ • p.2‖ ^ 2 ∂μx.prod μz) = ‖D‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
  intro μx μz
  have hzc (i : Fin m) : HasLaw (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) (gaussianReal 0 1) μz :=
    (hasLaw_stdGaussian_iff_iIndepFun.mp (HasLaw.id (μ := μz))).2 i
  have hinner_z (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖D.toEuclideanLin x + σ • z‖ ^ 2) μz ∧
        (∫ z, ‖D.toEuclideanLin x + σ • z‖ ^ 2 ∂μz) =
          ‖D.toEuclideanLin x‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
    have heq (z : EuclideanSpace ℝ (Fin m)) :
        ‖D.toEuclideanLin x + σ • z‖ ^ 2 =
          ∑ i : Fin m, ((D.toEuclideanLin x) i + σ * z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hi (i : Fin m) := integral_add_mul_sq_gaussianReal ((D.toEuclideanLin x) i) σ (hzc i)
    simp_rw [heq]; refine ⟨integrable_finsetSum _ fun i _ ↦ (hi i).1, ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hi i).1]
    simp_rw [fun i ↦ (hi i).2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  let row : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 fun j ↦ D i j
  have hrow_eq (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
      (D.toEuclideanLin x) i = ⟪row i, x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [row, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hrow_sq (i : Fin m) := gaussianReal_zero_moments (hasLaw_inner_stdGaussian (row i))
  have hrow_norm (i : Fin m) : ‖row i‖ ^ 2 = ∑ j : Fin n, D i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [row, Real.norm_eq_abs, sq_abs]
  have hDx_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖D.toEuclideanLin x‖ ^ 2) =
      fun x ↦ ∑ i : Fin m, ⟪row i, x⟫_ℝ ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hrow_eq i x, Real.norm_eq_abs, sq_abs]
  have hDx : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖D.toEuclideanLin x‖ ^ 2) μx := by
    rw [hDx_eq]; exact integrable_finsetSum _ fun i _ ↦ (hrow_sq i).2.2.1
  have hx_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖D.toEuclideanLin x‖ ^ 2 + (m : ℝ) * σ ^ 2)
        μx ∧ (∫ x, ‖D.toEuclideanLin x‖ ^ 2 + (m : ℝ) * σ ^ 2 ∂μx) = ‖D‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
    refine ⟨hDx.add (integrable_const _), ?_⟩
    rw [integral_add hDx (integrable_const _), integral_const, smul_eq_mul, probReal_univ, one_mul,
      hDx_eq, integral_finsetSum _ fun i _ ↦ (hrow_sq i).2.2.1]
    simp_rw [fun i ↦ (hrow_sq i).2.2.2, Real.coe_toNNReal _ (sq_nonneg _), hrow_norm,
      ← frobenius_norm_sq_eq_sum_sq]
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖D.toEuclideanLin p.1 + σ • p.2‖ ^ 2 :=
    ((LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin D)).comp continuous_fst
      |>.add (continuous_const_smul σ |>.comp continuous_snd)).norm.pow 2 |>.measurable
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      ‖D.toEuclideanLin p.1 + σ • p.2‖ ^ 2) (μx.prod μz) :=
    (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun x ↦ (hinner_z x).1, by
        have hae : (fun x ↦ ∫ z, ‖‖D.toEuclideanLin x + σ • z‖ ^ 2‖ ∂μz) =
            fun x ↦ ‖D.toEuclideanLin x‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
          ext x; simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hinner_z x).2
        rw [hae]; exact hx_int.1⟩
  refine ⟨hprod, ?_⟩
  rw [integral_prod _ hprod]; simp_rw [fun x ↦ (hinner_z x).2]; exact hx_int.2

private lemma gdResidualMatrix_eq_sub (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (Z : Matrix (Fin m) (Fin N) ℝ) :
    gdResidualMatrix W₀ W₁ σ η X Z = (1 - η) • (W₁ - W₀) -
      (gdWeightUpdate η W₀ X (linearResponse W₁ σ X Z) - η • (W₁ - W₀)) := by
  rw [← sub_gdUpdatedWeights_linearResponse, gdUpdatedWeights_def, sub_smul, one_smul]; abel

private lemma integrable_centered_gdWeightUpdate_inner [IsProbabilityMeasure P]
    (C : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 1 1) P) (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦
      ⟪C, gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) - η • (W₁ - W₀)⟫_ℝ) P := by
  simp_rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_gdWeightUpdate_apply η W₀ W₁ σ hX hZ i j).sub (integrable_const _)).const_mul _

private lemma integrable_gdResidualMatrix_sq_only [IsProbabilityMeasure P]
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) :
    Integrable (fun ω ↦ ‖gdResidualMatrix W₀ W₁ σ η (X ω) (Z ω)‖ ^ 2) P := by
  have hnorm (ω : Ω) : ‖gdResidualMatrix W₀ W₁ σ η (X ω) (Z ω)‖ ^ 2 =
      ‖(1 - η) • (W₁ - W₀)‖ ^ 2 - 2 * ⟪(1 - η) • (W₁ - W₀),
        gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) - η • (W₁ - W₀)⟫_ℝ +
        ‖gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) - η • (W₁ - W₀)‖ ^ 2 := by
    rw [gdResidualMatrix_eq_sub, norm_sub_sq_real]
  simp_rw [hnorm]
  exact ((integrable_const _).sub ((integrable_centered_gdWeightUpdate_inner _ η W₀ W₁ σ
    hX hZ).const_mul 2)).add (integrable_norm_sq_gdWeightUpdate_sub η W₀ W₁ σ hX hZ)

private lemma integral_gdResidualMatrix_sq [IsProbabilityMeasure P] (hN : 0 < N)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
    (hZ : HasLaw Z (matrixNormalMeasure 0 1 1) P) (hXZ : IndepFun X Z P) :
    ∫ ω, ‖gdResidualMatrix W₀ W₁ σ η (X ω) (Z ω)‖ ^ 2 ∂P =
      ‖W₁ - W₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        (m : ℝ) * σ ^ 2 * (η ^ 2 * (n : ℝ) / (N : ℝ)) := by
  let C := (1 - η) • (W₁ - W₀)
  let Δ : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦
    gdWeightUpdate η W₀ (X ω) (linearResponse W₁ σ (X ω) (Z ω)) - η • (W₁ - W₀)
  have hnorm (ω : Ω) : ‖gdResidualMatrix W₀ W₁ σ η (X ω) (Z ω)‖ ^ 2 =
      ‖C‖ ^ 2 - 2 * ⟪C, Δ ω⟫_ℝ + ‖Δ ω‖ ^ 2 := by
    rw [gdResidualMatrix_eq_sub, norm_sub_sq_real]
  have hΔ_int (i : Fin m) (j : Fin n) : Integrable (fun ω ↦ Δ ω i j) P :=
    (integrable_gdWeightUpdate_apply η W₀ W₁ σ hX hZ i j).sub (integrable_const _)
  have hinner_int := integrable_centered_gdWeightUpdate_inner C η W₀ W₁ σ hX hZ
  have hinner_eval : ∫ ω, ⟪C, Δ ω⟫_ℝ ∂P = 0 := by
    simp_rw [Matrix.frobenius_real_inner_eq_sum_mul]
    rw [integral_sum2 (f := fun i j ω ↦ C i j * Δ ω i j) fun i j ↦ (hΔ_int i j).const_mul _]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul]
    have hΔ0 : ∫ ω, Δ ω i j ∂P = 0 := by
      dsimp only [Δ]; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [integral_sub (integrable_gdWeightUpdate_apply η W₀ W₁ σ hX hZ i j) (integrable_const _),
        ← integral_matrix_apply (integrable_gdWeightUpdate_apply η W₀ W₁ σ hX hZ) i j,
        integral_gdWeightUpdate hN η W₀ W₁ σ hX hZ hXZ, integral_const, smul_eq_mul,
        probReal_univ, one_mul, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, sub_self]
    rw [hΔ0, mul_zero]
  simp_rw [hnorm]
  rw [integral_add (f := fun ω ↦ ‖C‖ ^ 2 - 2 * ⟪C, Δ ω⟫_ℝ) (g := fun ω ↦ ‖Δ ω‖ ^ 2)
      ((integrable_const _).sub (hinner_int.const_mul 2))
      (integrable_norm_sq_gdWeightUpdate_sub η W₀ W₁ σ hX hZ),
    integral_sub (f := fun _ ↦ ‖C‖ ^ 2) (g := fun ω ↦ 2 * ⟪C, Δ ω⟫_ℝ)
      (integrable_const _) (hinner_int.const_mul 2),
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul, hinner_eval,
    mul_zero, sub_zero, integral_norm_sq_gdWeightUpdate_sub hN η W₀ W₁ σ hX hZ hXZ]
  dsimp only [C]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; field_simp [hN0]; ring

private lemma measurePreserving_prodAssoc_symm_local {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ) [SFinite ν] [SFinite κ] :
    MeasurePreserving (⇑(MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ).symm)
      (μ.prod (ν.prod κ)) ((μ.prod ν).prod κ) :=
  ⟨MeasurableEquiv.prodAssoc.symm.measurable, by
    rw [← (measurePreserving_prodAssoc μ ν κ).map_eq,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        MeasurableEquiv.prodAssoc.measurable]
    simp⟩

private lemma measurable_gdResidualMatrix_prod (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) :
    Measurable fun p : Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ↦
      ‖gdResidualMatrix W₀ W₁ σ η p.1 p.2‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_sum_sq, gdResidualMatrix_apply]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ?_).add measurable_const
  have hXe (k : Fin n) (r : Fin N) :
      Measurable fun p : Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ↦ p.1 k r :=
    (Matrix.measurable_apply (i := k) (j := r)).comp measurable_fst
  have hZe (r : Fin N) :
      Measurable fun p : Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ↦ p.2 i r :=
    (Matrix.measurable_apply (i := i) (j := r)).comp measurable_snd
  exact ((Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
    (measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦
      (hXe k r).mul (hXe j r))))).sub
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦
      (hZe r).mul (hXe j r)))).pow_const 2

private lemma gdPointwiseLoss_prod_bridge [IsProbabilityMeasure P]
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P) :
    Integrable (fun ω ↦ gdPointwiseLoss W₀ W₁ σ η (X ω) (Z ω) (xHat ω) (zHat ω)) P ∧
      HasLaw X (matrixNormalMeasure 0 1 1) P ∧ HasLaw Z (matrixNormalMeasure 0 1 1) P ∧
      IndepFun X Z P ∧
      (∫ ω, gdPointwiseLoss W₀ W₁ σ η (X ω) (Z ω) (xHat ω) (zHat ω) ∂P) =
        (∫ ω, ‖gdResidualMatrix W₀ W₁ σ η (X ω) (Z ω)‖ ^ 2 ∂P) + (m : ℝ) * σ ^ 2 := by
  let μX := matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1
  let μZ := matrixNormalMeasure (0 : Matrix (Fin m) (Fin N) ℝ) 1 1
  let μx := stdGaussian (EuclideanSpace ℝ (Fin n)); let μz := stdGaussian (EuclideanSpace ℝ (Fin m))
  have hLaw' : HasLaw (fun ω ↦ ((X ω, Z ω), (xHat ω, zHat ω))) ((μX.prod μZ).prod (μx.prod μz)) P :=
    (measurePreserving_prodAssoc_symm_local μX μZ (μx.prod μz)).fun_comp_hasLaw hLaw
  have hXZ_law : HasLaw (fun ω ↦ (X ω, Z ω)) (μX.prod μZ) P :=
    measurePreserving_fst.fun_comp_hasLaw hLaw'
  have hX : HasLaw X μX P := measurePreserving_fst.fun_comp_hasLaw hXZ_law
  have hZ : HasLaw Z μZ P := measurePreserving_snd.fun_comp_hasLaw hXZ_law
  have hResInt := integrable_gdResidualMatrix_sq_only W₀ W₁ σ η hX hZ
  have hg_int : Integrable (fun p : Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ↦
      ‖gdResidualMatrix W₀ W₁ σ η p.1 p.2‖ ^ 2 + (m : ℝ) * σ ^ 2) (μX.prod μZ) := by
    rw [← hXZ_law.map_eq]
    exact (integrable_map_measure (measurable_gdResidualMatrix_prod W₀ W₁ σ η).aestronglyMeasurable
      hXZ_law.aemeasurable).mpr (hResInt.add (integrable_const _))
  let F : (Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun pq ↦ ‖(gdResidualMatrix W₀ W₁ σ η pq.1.1 pq.1.2).toEuclideanLin pq.2.1 + σ • pq.2.2‖ ^ 2
  have hF_meas : Measurable F := by
    have hloss := measurable_gdPointwiseLoss (N := N) W₀ W₁ σ η
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    simpa only [F, Function.comp_apply, ← gdPointwiseLoss_eq_norm_gdResidualMatrix] using hloss
  have hF_int : Integrable F ((μX.prod μZ).prod (μx.prod μz)) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun p ↦
        (integrable_and_integral_test_gaussian (gdResidualMatrix W₀ W₁ σ η p.1 p.2) σ).1, ?_⟩
    have hae : (fun p : Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ↦
        ∫ q, ‖F (p, q)‖ ∂(μx.prod μz)) = fun p ↦
        ‖gdResidualMatrix W₀ W₁ σ η p.1 p.2‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
      ext p; simp_rw [F, Real.norm_of_nonneg (sq_nonneg _)]
      exact (integrable_and_integral_test_gaussian (gdResidualMatrix W₀ W₁ σ η p.1 p.2) σ).2
    rw [hae]; exact hg_int
  refine ⟨?_, hX, hZ, (indepFun_iff_hasLaw_prodMk_prod hX hZ).mpr hXZ_law, ?_⟩
  · have hP_int : Integrable (fun ω ↦ F ((X ω, Z ω), (xHat ω, zHat ω))) P := by
      rw [← hLaw'.map_eq] at hF_int
      exact (integrable_map_measure hF_int.aestronglyMeasurable hLaw'.aemeasurable).mp hF_int
    simpa only [F, gdPointwiseLoss_eq_norm_gdResidualMatrix] using hP_int
  · have hL : (∫ ω, gdPointwiseLoss W₀ W₁ σ η (X ω) (Z ω) (xHat ω) (zHat ω) ∂P) =
        ∫ pq, F pq ∂((μX.prod μZ).prod (μx.prod μz)) := by
      simp_rw [gdPointwiseLoss_eq_norm_gdResidualMatrix]
      exact hLaw'.integral_comp hF_meas.aestronglyMeasurable
    have hinner : (fun p : Matrix (Fin n) (Fin N) ℝ × Matrix (Fin m) (Fin N) ℝ ↦
        ∫ q, F (p, q) ∂(μx.prod μz)) = fun p ↦
        ‖gdResidualMatrix W₀ W₁ σ η p.1 p.2‖ ^ 2 + (m : ℝ) * σ ^ 2 := by
      ext p; exact (integrable_and_integral_test_gaussian (gdResidualMatrix W₀ W₁ σ η p.1 p.2) σ).2
    rw [hL, integral_prod _ hF_int, hinner,
      ← hXZ_law.integral_comp (measurable_gdResidualMatrix_prod W₀ W₁ σ η).aestronglyMeasurable]
    dsimp only [Function.comp_def]
    rw [integral_add hResInt (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul]

/-- Integrability of the multi-output pointwise generalization loss `gdPointwiseLoss`. -/
theorem integrable_gdPointwiseLoss [IsProbabilityMeasure P] (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ)
    (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P) :
    Integrable (fun ω ↦ gdPointwiseLoss W₀ W₁ σ η (X ω) (Z ω) (xHat ω) (zHat ω)) P :=
  (gdPointwiseLoss_prod_bridge W₀ W₁ σ η hLaw).1

/-- Exact multi-output expected generalization error for `0 < N`. -/
theorem expected_gdPointwiseLoss [IsProbabilityMeasure P] (hN : 0 < N)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {Z : Ω → Matrix (Fin m) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    {zHat : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P) :
    ∫ ω, gdPointwiseLoss W₀ W₁ σ η (X ω) (Z ω) (xHat ω) (zHat ω) ∂P =
      ‖W₁ - W₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        (m : ℝ) * σ ^ 2 * (1 + η ^ 2 * (n : ℝ) / (N : ℝ)) := by
  rcases gdPointwiseLoss_prod_bridge W₀ W₁ σ η hLaw with ⟨_, hX, hZ, hXZ, hval⟩
  rw [hval, integral_gdResidualMatrix_sq hN W₀ W₁ σ η hX hZ hXZ]; ring

private lemma measurePreserving_rowMatrix :
    MeasurePreserving (rowMatrix (n := N)) (stdGaussian (EuclideanSpace ℝ (Fin N)))
      (matrixNormalMeasure (0 : Matrix (Fin 1) (Fin N) ℝ) 1 1) := by
  have hmeas : Measurable (rowMatrix (n := N)) := by
    rw [show rowMatrix (n := N) = fun w _ j ↦ w j from funext rowMatrix_def]
    exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun r ↦
      (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable
  have hLaw : HasLaw (rowMatrix (n := N))
      (matrixNormalMeasure (0 : Matrix (Fin 1) (Fin N) ℝ) 1 1)
      (stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    rw [hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun]
    have hstd := hasLaw_stdGaussian_iff_iIndepFun.mp
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin N))))
    have hrow (i : Fin 1) (r : Fin N) :
        (fun ω : EuclideanSpace ℝ (Fin N) ↦ rowMatrix ω i r) = fun ω ↦ (id ω) r :=
      funext fun ω ↦ rowMatrix_apply ω i r
    refine ⟨?_, fun i r ↦ by rw [hrow i r]; exact hstd.2 r⟩
    rw [show (fun (ir : Fin 1 × Fin N) ω ↦ rowMatrix ω ir.1 ir.2) = fun ir ω ↦ (id ω) ir.2 from
      funext fun ir ↦ hrow ir.1 ir.2]
    exact hstd.1.precomp fun a b h ↦ Prod.ext (Subsingleton.elim a.1 b.1) h
  exact ⟨hmeas, hLaw.map_eq⟩

private lemma measurePreserving_single_zero :
    MeasurePreserving (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  have hemb_fn : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) = emb := by
    ext t j; fin_cases j; simp [emb]
  have hemb_meas : Measurable emb :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  rw [hemb_fn]; refine ⟨hemb_meas, ?_⟩
  have h0 : HasLaw (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    (hasLaw_stdGaussian_iff_iIndepFun.mp
      (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin 1))))).2 0
  have hcomp : emb ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) → ℝ) = id := by
    funext v; ext j; rw [Subsingleton.elim j 0]; rfl
  rw [← h0.map_eq, Measure.map_map hemb_meas
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable, hcomp, Measure.map_id]

private lemma scalar_to_multi_hasLaw {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    HasLaw (fun ω ↦ (X ω, rowMatrix (z ω), xHat ω, EuclideanSpace.single 0 (zHat ω)))
      ((matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
        ((matrixNormalMeasure (0 : Matrix (Fin 1) (Fin N) ℝ) 1 1).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
            (stdGaussian (EuclideanSpace ℝ (Fin 1)))))) P :=
  ((MeasurePreserving.id _).prod (measurePreserving_rowMatrix.prod
    ((MeasurePreserving.id _).prod measurePreserving_single_zero))).fun_comp_hasLaw hLaw

/-- Integrability of the scalar-output (`m = 1`) pointwise generalization loss. -/
theorem integrable_gdScalarPointwiseLoss [IsProbabilityMeasure P]
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    Integrable (fun ω ↦ gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω)) P := by
  simp_rw [gdScalarPointwiseLoss_eq_gdPointwiseLoss]
  exact integrable_gdPointwiseLoss (rowMatrix w₀) (rowMatrix w₁) σ η (scalar_to_multi_hasLaw hLaw)

/-- Exact scalar-output (`m = 1`) expected generalization error for `0 < N`. -/
theorem expected_gdScalarPointwiseLoss [IsProbabilityMeasure P] (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {z : Ω → EuclideanSpace ℝ (Fin N)} {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
    (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
      ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P) :
    ∫ ω, gdScalarPointwiseLoss w₀ w₁ σ η (X ω) (z ω) (xHat ω) (zHat ω) ∂P =
      ‖w₁ - w₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        σ ^ 2 * (1 + η ^ 2 * (n : ℝ) / (N : ℝ)) := by
  simp_rw [gdScalarPointwiseLoss_eq_gdPointwiseLoss]
  rw [expected_gdPointwiseLoss hN (rowMatrix w₀) (rowMatrix w₁) σ η (scalar_to_multi_hasLaw hLaw),
    ← rowMatrix_sub, frobenius_norm_sq_rowMatrix, Nat.cast_one, one_mul]

private lemma gdScalarPointwiseLoss_zero_eq_systematic (w₀ w₁ : EuclideanSpace ℝ (Fin n))
    (η : ℝ) (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    gdScalarPointwiseLoss w₀ w₁ 0 η X z xHat zHat = gdSystematicLoss w₀ w₁ η X xHat := by
  rw [gdSystematicLoss_def, gdScalarPointwiseLoss_def, gdScalarPointwiseLoss_def]
  have hres : scalarLinearResponse w₁ 0 X z = scalarLinearResponse w₁ 0 X 0 := by
    ext r; simp [scalarLinearResponse_apply]
  simp [hres]

private lemma measurePreserving_proj_Xx :
    MeasurePreserving
      (fun q : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin N) ×
          EuclideanSpace ℝ (Fin n) × ℝ ↦ (q.1, q.2.2.1))
      ((matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
          ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))))
      ((matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) :=
  (MeasurePreserving.id _).prod (measurePreserving_fst.comp measurePreserving_snd)

/-- Integrability of the noiseless systematic loss `gdSystematicLoss`. -/
theorem integrable_gdSystematicLoss (w₀ w₁ : EuclideanSpace ℝ (Fin n))
    (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ} {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    Integrable (fun ω ↦ gdSystematicLoss w₀ w₁ η (X ω) (xHat ω)) P := by
  have hQ := integrable_gdScalarPointwiseLoss (n := n) (N := N) w₀ w₁ 0 η HasLaw.id
  simp_rw [gdScalarPointwiseLoss_zero_eq_systematic] at hQ
  have hproj := measurePreserving_proj_Xx (n := n) (N := N)
  have hmeas := measurable_gdSystematicLoss (N := N) w₀ w₁ η measurable_fst measurable_snd
  have hprod : Integrable (fun p : Matrix (Fin n) (Fin N) ℝ × EuclideanSpace ℝ (Fin n) ↦
      gdSystematicLoss w₀ w₁ η p.1 p.2)
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
    rw [← hproj.map_eq]
    exact (integrable_map_measure hmeas.aestronglyMeasurable hproj.measurable.aemeasurable).mpr hQ
  rw [← hLaw.map_eq] at hprod
  exact (integrable_map_measure hmeas.aestronglyMeasurable hLaw.aemeasurable).mp hprod

/-- Exact expected noiseless systematic error for `0 < N`. -/
theorem expected_gdSystematicLoss (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ) {X : Ω → Matrix (Fin n) (Fin N) ℝ}
    {xHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hLaw : HasLaw (fun ω ↦ (X ω, xHat ω))
      ((matrixNormalMeasure 0 1 1).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) P) :
    ∫ ω, gdSystematicLoss w₀ w₁ η (X ω) (xHat ω) ∂P =
      ‖w₁ - w₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) := by
  have hQ_eval := expected_gdScalarPointwiseLoss (n := n) hN w₀ w₁ 0 η HasLaw.id
  simp_rw [gdScalarPointwiseLoss_zero_eq_systematic] at hQ_eval
  have hproj := measurePreserving_proj_Xx (n := n) (N := N)
  have hmeas := measurable_gdSystematicLoss (N := N) w₀ w₁ η measurable_fst measurable_snd
  have h1 := hLaw.integral_comp hmeas.aestronglyMeasurable
  have h2 := (⟨hproj.measurable.aemeasurable, hproj.map_eq⟩ : HasLaw _ _ _).integral_comp
    hmeas.aestronglyMeasurable
  dsimp only [Function.comp_def] at h1 h2; rw [h1, ← h2, hQ_eval]; ring

/-! ### 5. Analytical error formulas and global optimal step-size minimization -/

/-- Analytical closed-form expected generalization error for multi-output regression. -/
noncomputable def gdExpectedErrorFormula (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ)
    (N : ℕ) : ℝ :=
  ‖W₁ - W₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
    (m : ℝ) * σ ^ 2 * (1 + η ^ 2 * (n : ℝ) / (N : ℝ))

/-- Definitional unfolding lemma for `gdExpectedErrorFormula`. -/
theorem gdExpectedErrorFormula_def (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) (N : ℕ) :
    gdExpectedErrorFormula W₀ W₁ σ η N =
      ‖W₁ - W₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        (m : ℝ) * σ ^ 2 * (1 + η ^ 2 * (n : ℝ) / (N : ℝ)) := by rfl

/-- The analytical expected generalization error formula is always nonnegative. -/
theorem gdExpectedErrorFormula_nonneg (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) (N : ℕ) :
    0 ≤ gdExpectedErrorFormula W₀ W₁ σ η N := by rw [gdExpectedErrorFormula_def]; positivity

@[simp, grind =] theorem gdExpectedErrorFormula_zero_noise
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (η : ℝ) (N : ℕ) :
    gdExpectedErrorFormula W₀ W₁ 0 η N =
      ‖W₁ - W₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) := by
  simp [gdExpectedErrorFormula_def]

/-- Analytical closed-form expected generalization error for scalar-output (`m = 1`) regression. -/
noncomputable def gdScalarExpectedErrorFormula (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (N : ℕ) : ℝ :=
  ‖w₁ - w₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
    σ ^ 2 * (1 + η ^ 2 * (n : ℝ) / (N : ℝ))

/-- Definitional unfolding lemma for `gdScalarExpectedErrorFormula`. -/
theorem gdScalarExpectedErrorFormula_def (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) (N : ℕ) :
    gdScalarExpectedErrorFormula w₀ w₁ σ η N =
      ‖w₁ - w₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        σ ^ 2 * (1 + η ^ 2 * (n : ℝ) / (N : ℝ)) := by rfl

/-- Embedding scalar weights via `rowMatrix` identifies `gdScalarExpectedErrorFormula` with
`gdExpectedErrorFormula` at `m = 1`. -/
theorem gdScalarExpectedErrorFormula_eq_gdExpectedErrorFormula (w₀ w₁ : EuclideanSpace ℝ (Fin n))
    (σ η : ℝ) (N : ℕ) :
    gdScalarExpectedErrorFormula w₀ w₁ σ η N =
      gdExpectedErrorFormula (rowMatrix w₀) (rowMatrix w₁) σ η N := by
  rw [gdScalarExpectedErrorFormula_def, gdExpectedErrorFormula_def, ← rowMatrix_sub,
    frobenius_norm_sq_rowMatrix, Nat.cast_one, one_mul]

/-- The scalar analytical expected generalization error formula is always nonnegative. -/
theorem gdScalarExpectedErrorFormula_nonneg (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ)
    (N : ℕ) : 0 ≤ gdScalarExpectedErrorFormula w₀ w₁ σ η N := by
  rw [gdScalarExpectedErrorFormula_def]; positivity

@[simp, grind =] theorem gdScalarExpectedErrorFormula_zero_noise
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (η : ℝ) (N : ℕ) :
    gdScalarExpectedErrorFormula w₀ w₁ 0 η N =
      ‖w₁ - w₀‖ ^ 2 * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) := by
  simp [gdScalarExpectedErrorFormula_def]

private lemma quad_step_min (a b η : ℝ) (n N : ℕ) (hN : 0 < N) (ha : 0 < a) (hb : 0 ≤ b) :
    let η₀ := (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1 + (b / a) * (n : ℝ))
    a * ((1 - η₀) ^ 2 + η₀ ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        b * (1 + η₀ ^ 2 * (n : ℝ) / (N : ℝ)) ≤
      a * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        b * (1 + η ^ 2 * (n : ℝ) / (N : ℝ)) := by
  intro η₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 0 < (N : ℝ) + (n : ℝ) + 1 + (b / a) * (n : ℝ) := by positivity
  let c : ℝ := (a * ((N : ℝ) + (n : ℝ) + 1) + b * (n : ℝ)) / (N : ℝ)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hdiff : (a * ((1 - η) ^ 2 + η ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        b * (1 + η ^ 2 * (n : ℝ) / (N : ℝ))) -
      (a * ((1 - η₀) ^ 2 + η₀ ^ 2 * ((n : ℝ) + 1) / (N : ℝ)) +
        b * (1 + η₀ ^ 2 * (n : ℝ) / (N : ℝ))) = c * (η - η₀) ^ 2 := by
    dsimp only [η₀, c]; field_simp [hNpos.ne', ha.ne', hden.ne']; ring
  linarith [mul_nonneg hc (sq_nonneg (η - η₀))]

/-- Global minimization: `optimalStepSize` minimizes `gdExpectedErrorFormula` over `η : ℝ`. -/
theorem gdExpectedErrorFormula_ge_optimalStepSize (hN : 0 < N)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ η : ℝ) (hdeg : W₁ ≠ W₀ ∨ m = 0 ∨ σ = 0) :
    gdExpectedErrorFormula W₀ W₁ σ (optimalStepSize W₀ W₁ σ N) N ≤
      gdExpectedErrorFormula W₀ W₁ σ η N := by
  by_cases hW : W₁ = W₀
  · subst hW; rcases hdeg with hne | hm | hσ
    · exact absurd rfl hne
    · subst hm; simp [gdExpectedErrorFormula_def]
    · subst hσ; simp [gdExpectedErrorFormula_def]
  · have ha : 0 < ‖W₁ - W₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hW))
    have hopt : optimalStepSize W₀ W₁ σ N =
        (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1 + ((m : ℝ) * σ ^ 2 / ‖W₁ - W₀‖ ^ 2) * (n : ℝ)) := by
      rw [optimalStepSize_def]; ring
    rw [gdExpectedErrorFormula_def, gdExpectedErrorFormula_def, hopt]
    exact quad_step_min (‖W₁ - W₀‖ ^ 2) ((m : ℝ) * σ ^ 2) η n N hN ha (by positivity)

/-- Global minimization: `scalarOptimalStepSize` minimizes `gdScalarExpectedErrorFormula`. -/
theorem gdScalarExpectedErrorFormula_ge_scalarOptimalStepSize (hN : 0 < N)
    (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ η : ℝ) (hdeg : w₁ ≠ w₀ ∨ σ = 0) :
    gdScalarExpectedErrorFormula w₀ w₁ σ (scalarOptimalStepSize w₀ w₁ σ N) N ≤
      gdScalarExpectedErrorFormula w₀ w₁ σ η N := by
  rw [gdScalarExpectedErrorFormula_eq_gdExpectedErrorFormula,
    gdScalarExpectedErrorFormula_eq_gdExpectedErrorFormula,
    scalarOptimalStepSize_eq_optimalStepSize]
  refine gdExpectedErrorFormula_ge_optimalStepSize hN (rowMatrix w₀) (rowMatrix w₁) σ η ?_
  rcases hdeg with hw | hσ
  · left; intro hrow
    have hnorm : ‖rowMatrix w₁ - rowMatrix w₀‖ ^ 2 = 0 := by
      rw [hrow, sub_self, norm_zero]; norm_num
    rw [← rowMatrix_sub, frobenius_norm_sq_rowMatrix, sq_eq_zero_iff, norm_eq_zero,
      sub_eq_zero] at hnorm
    exact hw hnorm
  · exact Or.inr (Or.inr hσ)

/-- Exact noiseless (`σ = 0`) expected error at `noiselessOptimalStepSize`. -/
theorem gdExpectedErrorFormula_zero_noise_noiselessOptimalStepSize (hN : 0 < N)
    (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) :
    gdExpectedErrorFormula W₀ W₁ 0 (noiselessOptimalStepSize n N) N =
      ‖W₁ - W₀‖ ^ 2 * (1 - (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : (0 : ℝ) < (N : ℝ) + (n : ℝ) + 1 := by positivity
  rw [gdExpectedErrorFormula_zero_noise, noiselessOptimalStepSize_def]
  field_simp [hNpos.ne', hden.ne']; ring

/-- Strictly lower noiseless expected error at `noiselessOptimalStepSize` than at `η = 1`. -/
theorem gdExpectedErrorFormula_zero_noise_noiselessOptimalStepSize_lt_one (hN : 0 < N)
    {W₀ W₁ : Matrix (Fin m) (Fin n) ℝ} (hW : W₁ ≠ W₀) :
    gdExpectedErrorFormula W₀ W₁ 0 (noiselessOptimalStepSize n N) N <
      gdExpectedErrorFormula W₀ W₁ 0 1 N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : (0 : ℝ) < (N : ℝ) + (n : ℝ) + 1 := by positivity
  have hA : 0 < ‖W₁ - W₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hW))
  have heq : ((n : ℝ) + 1) / (N : ℝ) - (1 - (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1)) =
      ((n : ℝ) + 1) ^ 2 / ((N : ℝ) * ((N : ℝ) + (n : ℝ) + 1)) := by
    field_simp [hNpos.ne', hden.ne']; ring
  have hsub : 0 < ((n : ℝ) + 1) / (N : ℝ) - (1 - (N : ℝ) / ((N : ℝ) + (n : ℝ) + 1)) := by
    rw [heq]; positivity
  rw [gdExpectedErrorFormula_zero_noise_noiselessOptimalStepSize hN,
    gdExpectedErrorFormula_zero_noise]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    one_mul, zero_add]
  exact mul_lt_mul_of_pos_left (by linarith) hA

end Papers.arxiv_2405_02462
