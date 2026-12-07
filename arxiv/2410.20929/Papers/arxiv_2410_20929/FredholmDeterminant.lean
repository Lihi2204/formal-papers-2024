module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_20929.BetheThermal
public import Papers.arxiv_2410_20929.XiRegularization
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fredholm Determinant Representation of the Tonks–Girardeau Field Correlator

Formalization of Appendix A (`main.tex:771–797`) of Sant'Ana and Liu (`arXiv:2410.20929v4`):

- Rank-1 determinant affine identity $\det(M - \xi u v^T) = (1 - \xi)\det(M) + \xi\det(M - u v^T)$
  for finite matrices over any commutative ring and for trace-class integral kernels on
  $\sigma$-finite measure spaces via `ProbabilityTheory.measureFredholmDetC`.
- Application to the thermal Tonks–Girardeau Fredholm kernels $K, W, V$ (`main.tex:771–797`) on
  $(\mathbb{R}, \mathrm{vol})$, establishing the equivalence between the $\xi$-derivative
  determinant representation (`main.tex:772–778`) and the difference-of-determinants
  representation (`main.tex:786–794`) for all $\beta > 0$, $t \ne 0$, and $\eta, x \in \mathbb{R}$.

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter MeasureTheory Set
open scoped BigOperators Matrix Nat Topology

/-! ### Rank-1 Determinant Affine Identity (Finite Matrices and Fredholm Kernels) -/

/-- For any commutative ring `R`, `M : Matrix (Fin n) (Fin n) R`, vectors `u v : Fin n → R`, and
scalar `ξ : R`, the determinant `det(M - ξ u v^T)` is affine in `ξ`:
$$
  \det(M - \xi u v^T) = (1 - \xi)\det(M) + \xi\det(M - u v^T).
$$ -/
theorem det_sub_smul_rankOne {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) (ξ : R) :
    (M - ξ • Matrix.of fun i j ↦ u i * v j).det =
      (1 - ξ) * M.det + ξ * (M - Matrix.of fun i j ↦ u i * v j).det := by
  suffices hlin : ∃ d₁ : R, ∀ c : R,
      (M - c • Matrix.of fun i j ↦ u i * v j).det = M.det + c * d₁ by
    obtain ⟨d₁, hd₁⟩ := hlin
    have h1 := hd₁ 1
    rw [one_smul, one_mul] at h1
    rw [hd₁ ξ, h1]
    ring
  refine ⟨-∑ m : Fin n, ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ((u (σ m) * v m) * ∏ i ∈ Finset.univ.erase m, M (σ i) i), fun c ↦ ?_⟩
  rw [Matrix.det_apply]
  have hprod_expand : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, (M - c • Matrix.of fun i j ↦ u i * v j) (σ i) i) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ s, (-c * (u (σ i) * v i))) * (∏ i ∈ Finset.univ \ s, M (σ i) i) := by
    intro σ
    have hrew : (∏ i : Fin n, (M - c • Matrix.of fun i j ↦ u i * v j) (σ i) i) =
        ∏ i : Fin n, ((-c * (u (σ i) * v i)) + M (σ i) i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      ring
    rw [hrew, Finset.prod_add]
  simp_rw [hprod_expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hzero_ge2 : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ≤ s.card →
      (∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ((∏ i ∈ s, (-c * (u (σ i) * v i))) * (∏ i ∈ Finset.univ \ s, M (σ i) i))) = 0 := by
    intro s _ hs
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hs)
    let τ : Equiv.Perm (Fin n) := Equiv.swap i₁ i₂
    refine Finset.sum_involution (fun σ _ ↦ σ * τ) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _)
      (fun σ _ ↦ by simp [τ])
    · intro σ _
      have hsign : Equiv.Perm.sign (σ * τ) = -Equiv.Perm.sign σ := by
        rw [map_mul, Equiv.Perm.sign_swap hne, mul_neg_one]
      have hout :
          (∏ i ∈ Finset.univ \ s, M ((σ * τ) i) i) = ∏ i ∈ Finset.univ \ s, M (σ i) i := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hnot : i ∉ s := (Finset.mem_sdiff.mp hi).2
        have hfix : τ i = i :=
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot (h ▸ hi₁)) (fun h ↦ hnot (h ▸ hi₂))
        simp [hfix]
      have hin :
          (∏ i ∈ s, (-c * (u ((σ * τ) i) * v i))) = ∏ i ∈ s, (-c * (u (σ i) * v i)) := by
        have hmul_split : ∀ ρ : Equiv.Perm (Fin n),
            (∏ i ∈ s, (-c * (u (ρ i) * v i))) =
              (∏ i ∈ s, (-c * v i)) * (∏ i ∈ s, u (ρ i)) := by
          intro ρ
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ by ring
        rw [hmul_split (σ * τ), hmul_split σ]
        congr 1
        refine Finset.prod_nbij' (fun i ↦ τ i) (fun i ↦ τ i) ?_ ?_
          (fun i _ ↦ by simp [τ]) (fun i _ ↦ by simp [τ]) (fun i _ ↦ by simp)
        · intro i hi
          by_cases h1 : i = i₁
          · subst h1; simpa [τ] using hi₂
          · by_cases h2 : i = i₂
            · subst h2; simpa [τ] using hi₁
            · simpa [τ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hi
        · intro i hi
          by_cases h1 : i = i₁
          · subst h1; simpa [τ] using hi₂
          · by_cases h2 : i = i₂
            · subst h2; simpa [τ] using hi₁
            · simpa [τ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hi
      rw [hsign, hout, hin, Units.neg_smul, add_neg_cancel]
    · intro σ _ _ hfix
      have h1 : (σ * τ) i₁ = σ i₁ := congrFun (congrArg DFunLike.coe hfix) i₁
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ, Equiv.swap_apply_left] at h1
      exact hne (σ.injective h1).symm
  have hpow_split :
      (Finset.univ : Finset (Fin n)).powerset =
        ({∅} : Finset (Finset (Fin n))) ∪
          ((Finset.univ : Finset (Fin n)).image singleton ∪
            (Finset.univ : Finset (Fin n)).powerset.filter (fun s ↦ 2 ≤ s.card)) := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, true_iff]
    rcases Nat.lt_trichotomy s.card 1 with h0 | h1 | h2
    · left; exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
    · right; left
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
      exact ⟨m, hm.symm⟩
    · right; right; exact h2
  rw [hpow_split, Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_singleton, Finset.sdiff_empty, Finset.prod_empty, one_mul]
    rw [← Matrix.det_apply]
    congr 1
    have hge2_sum :
        (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s ↦ 2 ≤ s.card),
          ∑ σ : Equiv.Perm (Fin n),
            Equiv.Perm.sign σ •
              ((∏ i ∈ s, (-c * (u (σ i) * v i))) * (∏ i ∈ Finset.univ \ s, M (σ i) i))) = 0 :=
      Finset.sum_eq_zero fun s hs ↦
        hzero_ge2 s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
    rw [hge2_sum, add_zero, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h),
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.erase_eq, Finset.prod_singleton, Units.smul_def,
      Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring
  · rw [Finset.disjoint_left]
    rintro s hs1 hs2
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs1
    have hcard := (Finset.mem_filter.mp hs2).2
    simp at hcard
  · rw [Finset.disjoint_left]
    rintro s hs1 hs2
    rw [Finset.mem_singleton] at hs1
    subst hs1
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.card_empty] at hs2
    rcases hs2 with ⟨m, hm⟩ | h2
    · exact Finset.singleton_ne_empty m hm
    · omega

/-- Finite-dimensional derivative identity at $\xi = 0$ for $\det(I + K - \xi u v^T)$:
$$
  \alpha \det(I + K) + \left.\partial_\xi \det(I + K - \xi u v^T)\right|_{\xi=0}
  = \det(I + K)(\alpha - 1) + \det(I + K - u v^T).
$$ -/
theorem add_deriv_det_one_add_sub_rankOne {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) (α : ℂ) :
    let f : ℂ → ℂ := fun ξ ↦ (1 + K - ξ • Matrix.of fun i j ↦ u i * v j).det
    α * f 0 + deriv f 0 =
      (1 + K).det * (α - 1) + (1 + K - Matrix.of fun i j ↦ u i * v j).det := by
  dsimp only
  have haff : (fun ξ : ℂ ↦ (1 + K - ξ • Matrix.of fun i j ↦ u i * v j).det) =
      fun ξ : ℂ ↦ (1 - ξ) * (1 + K).det + ξ * (1 + K - Matrix.of fun i j ↦ u i * v j).det :=
    funext fun ξ ↦ det_sub_smul_rankOne (1 + K) u v ξ
  have hderiv : HasDerivAt (fun ξ : ℂ ↦ (1 + K - ξ • Matrix.of fun i j ↦ u i * v j).det)
      ((1 + K - Matrix.of fun i j ↦ u i * v j).det - (1 + K).det) 0 := by
    rw [haff]
    have h1 : HasDerivAt (fun ξ : ℂ ↦ (1 - ξ) * (1 + K).det) (-1 * (1 + K).det) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_sub 1).mul_const _
    have h2 : HasDerivAt (fun ξ : ℂ ↦ ξ * (1 + K - Matrix.of fun i j ↦ u i * v j).det)
        (1 * (1 + K - Matrix.of fun i j ↦ u i * v j).det) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul_const _
    exact (h1.add h2).congr_deriv (by ring)
  rw [hderiv.deriv]
  simp only [zero_smul, sub_zero]
  ring

private lemma measurable_rankOne_sub {α : Type*} [MeasurableSpace α]
    {K : α → α → ℂ} {u v : α → ℂ} (hKm : Measurable (Function.uncurry K))
    (hum : Measurable u) (hvm : Measurable v) (ξ : ℂ) :
    Measurable (Function.uncurry fun x y ↦ -(K x y - ξ * (u x * v y))) := by
  have hprod : Measurable (Function.uncurry fun x y ↦ u x * v y) :=
    (hum.comp measurable_fst).mul (hvm.comp measurable_snd)
  exact (hKm.sub (hprod.const_mul ξ)).neg

private lemma integrable_fredholmDet_complex {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {A : α → α → ℂ} {w₁ w₂ : α → ℝ}
    (hAm : Measurable (Function.uncurry A)) (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hA : ∀ x y, ‖A x y‖ ≤ w₁ x * w₂ y) (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (k : ℕ) :
    Integrable (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ A (x i) (x j)).det)
      (Measure.pi (fun _ ↦ μ)) := by
  have hmeas :
      Measurable (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ A (x i) (x j)).det) := by
    have hdet : (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ A (x i) (x j)).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin k, Function.uncurry A (x (σ i), x i) := funext fun x ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [hdet]
    refine Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun i _ ↦ ?_).const_mul _
    exact hAm.comp ((measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i))
  have hdom : Integrable
      (fun x : Fin k → α ↦ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)))
      (Measure.pi (fun _ ↦ μ)) :=
    (Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y) (fun _ ↦ hint)).const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have h := ProbabilityTheory.norm_det_le_of_le_mul_complex
    (M := Matrix.of fun i j : Fin k ↦ A (x i) (x j))
    (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j)) (fun i ↦ hw₁ (x i)) (fun j ↦ hw₂ (x j))
    (fun i j ↦ hA (x i) (x j))
  rw [mul_assoc, ← Finset.prod_mul_distrib] at h
  exact h

/-- Term-by-term affine rank-1 identity for `ProbabilityTheory.measureFredholmTermC`. -/
theorem measureFredholmTermC_sub_smul_rankOne {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {K : α → α → ℂ} {u v : α → ℂ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hum : Measurable u) (hvm : Measurable v)
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, ‖K x y‖ ≤ w₁ x * w₂ y) (hu : ∀ x, ‖u x‖ ≤ w₁ x) (hv : ∀ y, ‖v y‖ ≤ w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (ξ : ℂ) (k : ℕ) :
    ProbabilityTheory.measureFredholmTermC μ (fun x y ↦ -(K x y - ξ * (u x * v y))) k =
      (1 - ξ) * ProbabilityTheory.measureFredholmTermC μ (-K) k +
        ξ * ProbabilityTheory.measureFredholmTermC μ (fun x y ↦ -(K x y - u x * v y)) k := by
  rw [ProbabilityTheory.measureFredholmTermC_def, ProbabilityTheory.measureFredholmTermC_def,
    ProbabilityTheory.measureFredholmTermC_def]
  have hpt : ∀ x : Fin k → α,
      (Matrix.of fun i j : Fin k ↦ -(K (x i) (x j) - ξ * (u (x i) * v (x j)))).det =
        (1 - ξ) * (Matrix.of fun i j : Fin k ↦ -K (x i) (x j)).det +
          ξ * (Matrix.of fun i j : Fin k ↦ -(K (x i) (x j) - u (x i) * v (x j))).det := by
    intro x
    have hm1 : (Matrix.of fun i j : Fin k ↦ -(K (x i) (x j) - ξ * (u (x i) * v (x j)))) =
        (Matrix.of fun i j : Fin k ↦ -K (x i) (x j)) -
          (-ξ) • Matrix.of fun i j : Fin k ↦ u (x i) * v (x j) := by
      ext i j; simp; ring
    have hm2 : (Matrix.of fun i j : Fin k ↦ -(K (x i) (x j) - u (x i) * v (x j))) =
        (Matrix.of fun i j : Fin k ↦ -K (x i) (x j)) -
          (-1 : ℂ) • Matrix.of fun i j : Fin k ↦ u (x i) * v (x j) := by
      ext i j; simp; ring
    rw [hm1, hm2, det_sub_smul_rankOne _ _ _ (-ξ), det_sub_smul_rankOne _ _ _ (-1 : ℂ)]
    ring
  have hKm_neg : Measurable (Function.uncurry (-K)) := hKm.neg
  have hint0 : Integrable
      (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ -K (x i) (x j)).det)
      (Measure.pi (fun _ ↦ μ)) :=
    integrable_fredholmDet_complex (A := -K) hKm_neg hw₁ hw₂
      (fun x y ↦ by simpa using hK x y) hint k
  have hint1 : Integrable
      (fun x : Fin k → α ↦ (Matrix.of fun i j : Fin k ↦ -(K (x i) (x j) - u (x i) * v (x j))).det)
      (Measure.pi (fun _ ↦ μ)) := by
    have hm := measurable_rankOne_sub hKm hum hvm 1
    simp only [one_mul] at hm
    have hw₁' : ∀ x, 0 ≤ 2 * w₁ x := fun x ↦ mul_nonneg zero_le_two (hw₁ x)
    have hint' : Integrable (fun x ↦ (2 * w₁ x) * w₂ x) μ := by
      simpa [mul_assoc] using hint.const_mul 2
    refine integrable_fredholmDet_complex hm hw₁' hw₂ (fun x y ↦ ?_) hint' k
    calc ‖-(K x y - u x * v y)‖ = ‖K x y - u x * v y‖ := norm_neg _
      _ ≤ ‖K x y‖ + ‖u x * v y‖ := norm_sub_le _ _
      _ = ‖K x y‖ + ‖u x‖ * ‖v y‖ := by rw [norm_mul]
      _ ≤ w₁ x * w₂ y + w₁ x * w₂ y :=
          add_le_add (hK x y) (mul_le_mul (hu x) (hv y) (norm_nonneg _) (hw₁ x))
      _ = (2 * w₁ x) * w₂ y := by ring
  simp_rw [hpt]
  rw [integral_add (hint0.const_mul (1 - ξ)) (hint1.const_mul ξ),
    integral_const_mul, integral_const_mul]
  simp only [Pi.neg_apply]

/-- Infinite-dimensional rank-1 affine identity for `ProbabilityTheory.measureFredholmDetC`. -/
theorem measureFredholmDetC_sub_smul_rankOne {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {K : α → α → ℂ} {u v : α → ℂ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hum : Measurable u) (hvm : Measurable v)
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, ‖K x y‖ ≤ w₁ x * w₂ y) (hu : ∀ x, ‖u x‖ ≤ w₁ x) (hv : ∀ y, ‖v y‖ ≤ w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (ξ : ℂ) :
    ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - ξ * (u x * v y))) =
      (1 - ξ) * ProbabilityTheory.measureFredholmDetC μ (-K) +
        ξ * ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y)) := by
  have hsum : ∀ {A : α → α → ℂ} {c : ℝ}, 0 ≤ c → Measurable (Function.uncurry A) →
      (∀ x y, ‖A x y‖ ≤ c * (w₁ x * w₂ y)) →
      Summable (fun k : ℕ ↦
        (-1 : ℂ) ^ k / (k.factorial : ℂ) * ProbabilityTheory.measureFredholmTermC μ A k) := by
    intro A c hc hAm hA
    refine Summable.of_norm_bounded
      (ProbabilityTheory.summable_pow_mul_rpow_div_factorial (c * ∫ x, w₁ x * w₂ x ∂μ))
      (fun k ↦ ?_)
    have hterm := ProbabilityTheory.norm_measureFredholmTermC_le (μ := μ) (K := A)
      (w₁ := fun x ↦ c * w₁ x) (w₂ := w₂) hAm (fun x ↦ mul_nonneg hc (hw₁ x)) hw₂
      (fun x y ↦ by simpa [mul_assoc] using hA x y)
      (by simpa [mul_assoc] using hint.const_mul c) k
    have hI_nn : 0 ≤ ∫ x, w₁ x * w₂ x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
      abs_of_nonneg (mul_nonneg hc hI_nn)]
    have hint_eq : (∫ x, (c * w₁ x) * w₂ x ∂μ) = c * ∫ x, w₁ x * w₂ x ∂μ := by
      simp_rw [mul_assoc]; exact integral_const_mul c _
    rw [hint_eq] at hterm
    calc 1 / (k.factorial : ℝ) * ‖ProbabilityTheory.measureFredholmTermC μ A k‖
        ≤ 1 / (k.factorial : ℝ) *
            ((k : ℝ) ^ ((k : ℝ) / 2) * (c * ∫ x, w₁ x * w₂ x ∂μ) ^ k) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = (c * ∫ x, w₁ x * w₂ x ∂μ) ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by ring
  have hKm_neg : Measurable (Function.uncurry (-K)) := hKm.neg
  have hs0 := hsum (A := -K) (c := 1) zero_le_one hKm_neg (fun x y ↦ by simpa using hK x y)
  have hs1 : Summable (fun k : ℕ ↦
      (-1 : ℂ) ^ k / (k.factorial : ℂ) *
        ProbabilityTheory.measureFredholmTermC μ (fun x y ↦ -(K x y - u x * v y)) k) := by
    have hm := measurable_rankOne_sub hKm hum hvm 1
    simp only [one_mul] at hm
    refine hsum (c := 2) (by norm_num) hm (fun x y ↦ ?_)
    calc ‖-(K x y - u x * v y)‖ = ‖K x y - u x * v y‖ := norm_neg _
      _ ≤ ‖K x y‖ + ‖u x‖ * ‖v y‖ := (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ w₁ x * w₂ y + w₁ x * w₂ y :=
          add_le_add (hK x y) (mul_le_mul (hu x) (hv y) (norm_nonneg _) (hw₁ x))
      _ = 2 * (w₁ x * w₂ y) := by ring
  rw [ProbabilityTheory.measureFredholmDetC_def, ProbabilityTheory.measureFredholmDetC_def,
    ProbabilityTheory.measureFredholmDetC_def]
  have hterm_eq : ∀ k : ℕ,
      (-1 : ℂ) ^ k / (k.factorial : ℂ) *
          ProbabilityTheory.measureFredholmTermC μ (fun x y ↦ -(K x y - ξ * (u x * v y))) k =
        (1 - ξ) * ((-1 : ℂ) ^ k / (k.factorial : ℂ) *
          ProbabilityTheory.measureFredholmTermC μ (-K) k) +
        ξ * ((-1 : ℂ) ^ k / (k.factorial : ℂ) *
          ProbabilityTheory.measureFredholmTermC μ (fun x y ↦ -(K x y - u x * v y)) k) := by
    intro k
    rw [measureFredholmTermC_sub_smul_rankOne hKm hum hvm hw₁ hw₂ hK hu hv hint ξ k]
    ring
  simp_rw [hterm_eq]
  rw [Summable.tsum_add (hs0.mul_left (1 - ξ)) (hs1.mul_left ξ),
    Summable.tsum_mul_left (1 - ξ) hs0, Summable.tsum_mul_left ξ hs1]

/-- Derivative and affine Fredholm determinant equivalence at $\xi = 0$ for rank-1 perturbations
$K - \xi u v^T$ (abstract form of `main.tex:772` $\leftrightarrow$ `main.tex:787`). -/
theorem fredholmDetC_rankOne_derivative_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {K : α → α → ℂ} {u v : α → ℂ} {w₁ w₂ : α → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hum : Measurable u) (hvm : Measurable v)
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x)
    (hK : ∀ x y, ‖K x y‖ ≤ w₁ x * w₂ y) (hu : ∀ x, ‖u x‖ ≤ w₁ x) (hv : ∀ y, ‖v y‖ ≤ w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ) (c α₀ : ℂ) :
    let f : ℂ → ℂ := fun ξ ↦
      ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - ξ * (u x * v y)))
    HasDerivAt f
      (ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y)) -
        ProbabilityTheory.measureFredholmDetC μ (-K)) 0 ∧
      c * (α₀ * f 0 + deriv f 0) =
        c * (ProbabilityTheory.measureFredholmDetC μ (-K) * (α₀ - 1) +
          ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y))) := by
  dsimp only
  have haff :
      (fun ξ : ℂ ↦
        ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - ξ * (u x * v y)))) =
      fun ξ : ℂ ↦
        (1 - ξ) * ProbabilityTheory.measureFredholmDetC μ (-K) +
          ξ * ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y)) :=
    funext fun ξ ↦ measureFredholmDetC_sub_smul_rankOne hKm hum hvm hw₁ hw₂ hK hu hv hint ξ
  have hderiv :
      HasDerivAt
        (fun ξ : ℂ ↦
          ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - ξ * (u x * v y))))
        (ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y)) -
          ProbabilityTheory.measureFredholmDetC μ (-K)) 0 := by
    rw [haff]
    have h1 : HasDerivAt (fun ξ : ℂ ↦ (1 - ξ) * ProbabilityTheory.measureFredholmDetC μ (-K))
        (-1 * ProbabilityTheory.measureFredholmDetC μ (-K)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_sub 1).mul_const _
    have h2 : HasDerivAt
        (fun ξ : ℂ ↦ ξ * ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y)))
        (1 * ProbabilityTheory.measureFredholmDetC μ (fun x y ↦ -(K x y - u x * v y))) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul_const _
    exact (h1.add h2).congr_deriv (by ring)
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv]
  have hf0 :
      (fun x y ↦ -(K x y - (0 : ℂ) * (u x * v y))) = -K := by
    ext x y; simp
  rw [hf0]
  ring


/-! ### Tonks–Girardeau Fredholm Kernels $K, W, V$ and Equivalence (`main.tex:771–797`) -/

/-- Momentum-space phase factor $\exp(i x q / 2 - i t q^2 / 2)$ in
`main.tex:777, 792, 794`. -/
def tgFredholmPhase (x t q : ℝ) : ℂ :=
  Complex.exp (Complex.I * (x : ℂ) * (q : ℂ) / 2 - Complex.I * (t : ℂ) * (q : ℂ) ^ 2 / 2)

/-- Unapplied defining equation for `tgFredholmPhase`. -/
theorem tgFredholmPhase_def :
    tgFredholmPhase = fun x t q : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * (q : ℂ) / 2 - Complex.I * (t : ℂ) * (q : ℂ) ^ 2 / 2) := by
  ext x t q; simp [tgFredholmPhase]

/-- Evaluation of `tgFredholmPhase`. -/
@[simp]
theorem tgFredholmPhase_apply (x t q : ℝ) :
    tgFredholmPhase x t q =
      Complex.exp (Complex.I * (x : ℂ) * (q : ℂ) / 2 - Complex.I * (t : ℂ) * (q : ℂ) ^ 2 / 2) := by
  simp [tgFredholmPhase]

/-- Unimodularity `‖tgFredholmPhase x t q‖ = 1` for all real $x, t, q$. -/
theorem norm_tgFredholmPhase (x t q : ℝ) :
    ‖tgFredholmPhase x t q‖ = 1 := by
  rw [tgFredholmPhase_apply,
    show Complex.I * (x : ℂ) * (q : ℂ) / 2 - Complex.I * (t : ℂ) * (q : ℂ) ^ 2 / 2 =
      ((x * q / 2 - t * q ^ 2 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Tonks–Girardeau Fredholm kernel $K(q_1, q_2)$ (`main.tex:792–793`), regularized along the
diagonal $q_1 = q_2$ via `tgXiDividedDiff`. -/
def tgFredholmK (beta eta x t : ℝ) (q₁ q₂ : ℝ) : ℂ :=
  tgFredholmPhase x t q₁ *
    ((Real.sqrt (tonksGirardeauParticleDensity beta eta q₁) : ℝ) : ℂ) *
    (tgXiDividedDiff x t q₁ q₂ / ((Real.pi : ℂ) ^ 2)) *
    ((Real.sqrt (tonksGirardeauParticleDensity beta eta q₂) : ℝ) : ℂ) *
    tgFredholmPhase x t q₂

/-- Unapplied defining equation for `tgFredholmK`. -/
theorem tgFredholmK_def :
    tgFredholmK = fun beta eta x t q₁ q₂ ↦
      tgFredholmPhase x t q₁ *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta q₁) : ℝ) : ℂ) *
        (tgXiDividedDiff x t q₁ q₂ / ((Real.pi : ℂ) ^ 2)) *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta q₂) : ℝ) : ℂ) *
        tgFredholmPhase x t q₂ := by
  ext beta eta x t q₁ q₂; simp [tgFredholmK]

/-- Evaluation of `tgFredholmK`. -/
@[simp]
theorem tgFredholmK_apply (beta eta x t q₁ q₂ : ℝ) :
    tgFredholmK beta eta x t q₁ q₂ =
      tgFredholmPhase x t q₁ *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta q₁) : ℝ) : ℂ) *
        (tgXiDividedDiff x t q₁ q₂ / ((Real.pi : ℂ) ^ 2)) *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta q₂) : ℝ) : ℂ) *
        tgFredholmPhase x t q₂ := by
  simp [tgFredholmK]

/-- Rank-1 factor $U(q) = e^{i x q / 2 - i t q^2 / 2} \sqrt{\rho(q)}\,\Xi(x, t, q)$ for the
perturbation kernel $W$ in `main.tex:794–795`. -/
def tgFredholmU (beta eta x t q : ℝ) : ℂ :=
  tgFredholmPhase x t q *
    ((Real.sqrt (tonksGirardeauParticleDensity beta eta q) : ℝ) : ℂ) *
    tgXi x t q

/-- Unapplied defining equation for `tgFredholmU`. -/
theorem tgFredholmU_def :
    tgFredholmU = fun beta eta x t q ↦
      tgFredholmPhase x t q *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta q) : ℝ) : ℂ) *
        tgXi x t q := by
  ext beta eta x t q; simp [tgFredholmU]

/-- Evaluation of `tgFredholmU`. -/
@[simp]
theorem tgFredholmU_apply (beta eta x t q : ℝ) :
    tgFredholmU beta eta x t q =
      tgFredholmPhase x t q *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta q) : ℝ) : ℂ) *
        tgXi x t q := by
  simp [tgFredholmU]

/-- Rank-1 Tonks–Girardeau Fredholm kernel $W(q_1, q_2)$ (`main.tex:794–795`):
$$
  W(q_1, q_2) = e^{i x (q_1 + q_2)/2} e^{-i t (q_1^2 + q_2^2)/2}
    \sqrt{\rho(q_1)} \left[\frac{1}{2\pi^3} \Xi(x, t, q_1)\Xi(x, t, q_2)\right] \sqrt{\rho(q_2)}.
$$ -/
def tgFredholmW (beta eta x t q₁ q₂ : ℝ) : ℂ :=
  ((1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q₁) *
    tgFredholmU beta eta x t q₂

/-- Unapplied defining equation for `tgFredholmW`. -/
theorem tgFredholmW_def :
    tgFredholmW = fun beta eta x t q₁ q₂ ↦
      ((1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q₁) *
        tgFredholmU beta eta x t q₂ := by
  ext beta eta x t q₁ q₂; simp [tgFredholmW]

/-- Evaluation of `tgFredholmW`. -/
@[simp]
theorem tgFredholmW_apply (beta eta x t q₁ q₂ : ℝ) :
    tgFredholmW beta eta x t q₁ q₂ =
      ((1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q₁) *
        tgFredholmU beta eta x t q₂ := by
  simp [tgFredholmW]

/-- $\xi$-deformed Tonks–Girardeau Fredholm kernel $V = K - \xi W$ (`main.tex:777–778`). -/
def tgFredholmV (beta eta x t : ℝ) (ξ : ℂ) (q₁ q₂ : ℝ) : ℂ :=
  tgFredholmK beta eta x t q₁ q₂ - ξ * tgFredholmW beta eta x t q₁ q₂

/-- Unapplied defining equation for `tgFredholmV`. -/
theorem tgFredholmV_def :
    tgFredholmV = fun beta eta x t ξ q₁ q₂ ↦
      tgFredholmK beta eta x t q₁ q₂ - ξ * tgFredholmW beta eta x t q₁ q₂ := by
  ext beta eta x t ξ q₁ q₂; simp [tgFredholmV]

/-- Evaluation of `tgFredholmV`. -/
@[simp]
theorem tgFredholmV_apply (beta eta x t : ℝ) (ξ : ℂ) (q₁ q₂ : ℝ) :
    tgFredholmV beta eta x t ξ q₁ q₂ =
      tgFredholmK beta eta x t q₁ q₂ - ξ * tgFredholmW beta eta x t q₁ q₂ := by
  simp [tgFredholmV]

/-- Space-time field correlator $\mathcal{G}(x, t)$ in the $\xi$-derivative Fredholm determinant
form (`main.tex:772–778`):
$e^{i\eta t}\left(\frac{1}{2\pi}\Upsilon(x, t) + \partial_\xi\right)
\det(1 + \hat{V})\big|_{\xi=0}$. -/
def tgFredholmCorrelatorV (beta eta x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
    ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t *
      ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t 0 q₁ q₂) +
      deriv (fun ξ : ℂ ↦
        ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
          (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t ξ q₁ q₂)) 0)

/-- Unapplied defining equation for `tgFredholmCorrelatorV`. -/
theorem tgFredholmCorrelatorV_def :
    tgFredholmCorrelatorV = fun beta eta x t : ℝ ↦
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t *
          ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
            (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t 0 q₁ q₂) +
          deriv (fun ξ : ℂ ↦
            ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
              (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t ξ q₁ q₂)) 0) := by
  ext beta eta x t; simp [tgFredholmCorrelatorV]

/-- Evaluation of `tgFredholmCorrelatorV`. -/
@[simp]
theorem tgFredholmCorrelatorV_apply (beta eta x t : ℝ) :
    tgFredholmCorrelatorV beta eta x t =
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t *
          ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
            (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t 0 q₁ q₂) +
          deriv (fun ξ : ℂ ↦
            ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
              (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t ξ q₁ q₂)) 0) := by
  simp [tgFredholmCorrelatorV]

/-- Space-time field correlator $\langle \Psi^\dagger(x, t)\Psi(0, 0) \rangle$ in the
difference-of-Fredholm-determinants form (`main.tex:786–788`). -/
def tgFredholmCorrelatorKW (beta eta x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
    (ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -tgFredholmK beta eta x t q₁ q₂) *
      ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t - 1) +
      ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -(tgFredholmK beta eta x t q₁ q₂ - tgFredholmW beta eta x t q₁ q₂)))

/-- Unapplied defining equation for `tgFredholmCorrelatorKW`. -/
theorem tgFredholmCorrelatorKW_def :
    tgFredholmCorrelatorKW = fun beta eta x t : ℝ ↦
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
        (ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
            (fun q₁ q₂ : ℝ ↦ -tgFredholmK beta eta x t q₁ q₂) *
          ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t - 1) +
          ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
            (fun q₁ q₂ : ℝ ↦
              -(tgFredholmK beta eta x t q₁ q₂ - tgFredholmW beta eta x t q₁ q₂))) := by
  ext beta eta x t; simp [tgFredholmCorrelatorKW]

/-- Evaluation of `tgFredholmCorrelatorKW`. -/
@[simp]
theorem tgFredholmCorrelatorKW_apply (beta eta x t : ℝ) :
    tgFredholmCorrelatorKW beta eta x t =
      Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)) *
        (ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
            (fun q₁ q₂ : ℝ ↦ -tgFredholmK beta eta x t q₁ q₂) *
          ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t - 1) +
          ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
            (fun q₁ q₂ : ℝ ↦
              -(tgFredholmK beta eta x t q₁ q₂ - tgFredholmW beta eta x t q₁ q₂))) := by
  simp [tgFredholmCorrelatorKW]

private lemma integrable_one_add_abs_sq_mul_particleDensity {beta : ℝ} (hbeta : 0 < beta)
    (eta : ℝ) :
    Integrable (fun q : ℝ ↦ (1 + |q|) ^ 2 * tonksGirardeauParticleDensity beta eta q)
      MeasureTheory.volume := by
  have hgauss : Integrable (fun q : ℝ ↦ Real.exp (-(beta / 2) * q ^ 2)) MeasureTheory.volume :=
    integrable_exp_neg_mul_sq (by positivity : 0 < beta / 2)
  set C : ℝ := (Real.exp (beta * eta) / (2 * Real.pi)) * (2 * (1 + 2 / beta))
  have hmeas :
      Measurable (fun q : ℝ ↦ (1 + |q|) ^ 2 * tonksGirardeauParticleDensity beta eta q) := by
    rw [funext fun q ↦ tonksGirardeauParticleDensity_apply beta eta q]
    fun_prop
  refine (hgauss.const_mul C).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
  have hρ_pos : 0 < tonksGirardeauParticleDensity beta eta q :=
    tonksGirardeauParticleDensity_pos beta eta q
  have hρ_le :
      tonksGirardeauParticleDensity beta eta q ≤
        (Real.exp (beta * eta) / (2 * Real.pi)) * Real.exp (-beta * q ^ 2) := by
    rw [tonksGirardeauParticleDensity_apply]
    have h1 : Real.exp (beta * (q ^ 2 - eta)) ≤ 1 + Real.exp (beta * (q ^ 2 - eta)) := by
      linarith
    have h2 :
        1 / (2 * Real.pi * (1 + Real.exp (beta * (q ^ 2 - eta)))) ≤
          1 / (2 * Real.pi * Real.exp (beta * (q ^ 2 - eta))) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    refine h2.trans_eq ?_
    rw [show beta * (q ^ 2 - eta) = beta * q ^ 2 + -(beta * eta) by ring, Real.exp_add,
      Real.exp_neg, show -beta * q ^ 2 = -(beta * q ^ 2) by ring, Real.exp_neg]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have he1 : Real.exp (beta * q ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp (beta * eta) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hpi, he1, he2]
  have hpoly_exp : (1 + |q|) ^ 2 * Real.exp (-beta * q ^ 2) ≤
      2 * (1 + 2 / beta) * Real.exp (-(beta / 2) * q ^ 2) := by
    have hsq1 : (1 + |q|) ^ 2 ≤ 2 * (1 + q ^ 2) := by
      nlinarith [sq_nonneg (|q| - 1), sq_abs q]
    have hy_nn : 0 ≤ (beta / 2) * q ^ 2 := by positivity
    have hexp_y := Real.add_one_le_exp ((beta / 2) * q ^ 2)
    have hq2 : q ^ 2 ≤ (2 / beta) * Real.exp ((beta / 2) * q ^ 2) := by
      have hmul : (2 / beta) * ((beta / 2) * q ^ 2) ≤
          (2 / beta) * Real.exp ((beta / 2) * q ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcancel : (2 / beta) * ((beta / 2) * q ^ 2) = q ^ 2 := by
        field_simp [hbeta.ne']
      linarith
    have h1q2 : 1 + q ^ 2 ≤ (1 + 2 / beta) * Real.exp ((beta / 2) * q ^ 2) := by
      have hone : 1 ≤ Real.exp ((beta / 2) * q ^ 2) := by linarith
      linarith
    have hcomb : (1 + |q|) ^ 2 ≤ 2 * (1 + 2 / beta) * Real.exp ((beta / 2) * q ^ 2) := by
      linarith
    calc (1 + |q|) ^ 2 * Real.exp (-beta * q ^ 2)
        ≤ (2 * (1 + 2 / beta) * Real.exp ((beta / 2) * q ^ 2)) * Real.exp (-beta * q ^ 2) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = 2 * (1 + 2 / beta) *
            (Real.exp ((beta / 2) * q ^ 2) * Real.exp (-beta * q ^ 2)) := by ring
      _ = 2 * (1 + 2 / beta) * Real.exp (-(beta / 2) * q ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hρ_pos.le)]
  calc (1 + |q|) ^ 2 * tonksGirardeauParticleDensity beta eta q
      ≤ (1 + |q|) ^ 2 * ((Real.exp (beta * eta) / (2 * Real.pi)) * Real.exp (-beta * q ^ 2)) :=
        mul_le_mul_of_nonneg_left hρ_le (sq_nonneg _)
    _ = (Real.exp (beta * eta) / (2 * Real.pi)) * ((1 + |q|) ^ 2 * Real.exp (-beta * q ^ 2)) := by
        ring
    _ ≤ (Real.exp (beta * eta) / (2 * Real.pi)) *
          (2 * (1 + 2 / beta) * Real.exp (-(beta / 2) * q ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
    _ = C * Real.exp (-(beta / 2) * q ^ 2) := by dsimp only [C]; ring

/-- Measurability and factorized integrable domination of the Tonks–Girardeau Fredholm kernels
$K$ and $W = u \otimes v$ for any inverse temperature $\beta > 0$ and nonzero time $t \ne 0$. -/
theorem tgFredholmKernel_bound_integrable {beta : ℝ} (hbeta : 0 < beta) (eta x : ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    ∃ w : ℝ → ℝ,
      Measurable (Function.uncurry (tgFredholmK beta eta x t)) ∧
      Measurable (fun q ↦ (1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q) ∧
      Measurable (tgFredholmU beta eta x t) ∧
      (∀ q, 0 ≤ w q) ∧
      (∀ q₁ q₂, ‖tgFredholmK beta eta x t q₁ q₂‖ ≤ w q₁ * w q₂) ∧
      (∀ q, ‖(1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q‖ ≤ w q) ∧
      (∀ q, ‖tgFredholmU beta eta x t q‖ ≤ w q) ∧
      Integrable (fun q ↦ w q * w q) MeasureTheory.volume := by
  obtain ⟨M, hM_nn, hM⟩ := exists_norm_tgXi_le x ht
  obtain ⟨C, hC_nn, hC⟩ := exists_norm_tgXiDividedDiff_le x ht
  have hpi_gt_one : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hpi2_ge : 1 ≤ Real.pi ^ 2 := by nlinarith
  have hpi3_ge : 1 ≤ 2 * Real.pi ^ 3 := by nlinarith
  set A : ℝ := max 1 (max (Real.sqrt C) M)
  have hA_ge_one : 1 ≤ A := le_max_left _ _
  have hA_nn : 0 ≤ A := zero_le_one.trans hA_ge_one
  have hC_le_A2 : C ≤ A ^ 2 := by
    have h1 : Real.sqrt C ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
    calc C = (Real.sqrt C) ^ 2 := (Real.sq_sqrt hC_nn).symm
      _ ≤ A ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hM_le_A : M ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  let w : ℝ → ℝ := fun q ↦ A * (1 + |q|) * Real.sqrt (tonksGirardeauParticleDensity beta eta q)
  have hphase_meas : Measurable (tgFredholmPhase x t) := by
    rw [funext fun q ↦ tgFredholmPhase_apply x t q]; fun_prop
  have hsqrt_meas : Measurable (fun q ↦ Real.sqrt (tonksGirardeauParticleDensity beta eta q)) := by
    rw [funext fun q ↦ tonksGirardeauParticleDensity_apply beta eta q]
    fun_prop
  have hxi_meas : Measurable (tgXi x t) := (differentiable_tgXi x t).continuous.measurable
  have hU_meas : Measurable (tgFredholmU beta eta x t) := by
    rw [funext fun q ↦ tgFredholmU_apply beta eta x t q]
    exact (hphase_meas.mul (Complex.continuous_ofReal.measurable.comp hsqrt_meas)).mul hxi_meas
  have hK_meas : Measurable (Function.uncurry (tgFredholmK beta eta x t)) := by
    have hfun : Function.uncurry (tgFredholmK beta eta x t) = fun p : ℝ × ℝ ↦
        (tgFredholmPhase x t p.1 *
          ((Real.sqrt (tonksGirardeauParticleDensity beta eta p.1) : ℝ) : ℂ)) *
        (tgXiDividedDiff x t p.1 p.2 / ((Real.pi : ℂ) ^ 2)) *
        (((Real.sqrt (tonksGirardeauParticleDensity beta eta p.2) : ℝ) : ℂ) *
          tgFredholmPhase x t p.2) := by
      ext ⟨q₁, q₂⟩; simp [mul_assoc]
    rw [hfun]
    have h1 : Measurable (fun p : ℝ × ℝ ↦ tgFredholmPhase x t p.1 *
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta p.1) : ℝ) : ℂ)) :=
      (hphase_meas.comp measurable_fst).mul
        ((Complex.continuous_ofReal.measurable.comp hsqrt_meas).comp measurable_fst)
    have h2 : Measurable (fun p : ℝ × ℝ ↦ tgXiDividedDiff x t p.1 p.2 / ((Real.pi : ℂ) ^ 2)) :=
      (measurable_tgXiDividedDiff x t).div_const _
    have h3 : Measurable (fun p : ℝ × ℝ ↦
        ((Real.sqrt (tonksGirardeauParticleDensity beta eta p.2) : ℝ) : ℂ) *
          tgFredholmPhase x t p.2) :=
      ((Complex.continuous_ofReal.measurable.comp hsqrt_meas).comp measurable_snd).mul
        (hphase_meas.comp measurable_snd)
    exact (h1.mul h2).mul h3
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ by
    dsimp only [w]; positivity
  have hU_le : ∀ q, ‖tgFredholmU beta eta x t q‖ ≤ w q := by
    intro q
    rw [tgFredholmU_apply, norm_mul, norm_mul, norm_tgFredholmPhase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1q : 1 ≤ 1 + |q| := by linarith [abs_nonneg q]
    have hMA : M ≤ A * (1 + |q|) := by nlinarith
    dsimp only [w]
    calc Real.sqrt (tonksGirardeauParticleDensity beta eta q) * ‖tgXi x t q‖
        ≤ Real.sqrt (tonksGirardeauParticleDensity beta eta q) * M :=
          mul_le_mul_of_nonneg_left (hM q) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (tonksGirardeauParticleDensity beta eta q) * (A * (1 + |q|)) :=
          mul_le_mul_of_nonneg_left hMA (Real.sqrt_nonneg _)
      _ = A * (1 + |q|) * Real.sqrt (tonksGirardeauParticleDensity beta eta q) := by ring
  have hpi_u_le : ∀ q, ‖(1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q‖ ≤ w q := by
    intro q
    rw [norm_mul, one_div, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hinv : (2 * Real.pi ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi3_ge
    calc (2 * Real.pi ^ 3)⁻¹ * ‖tgFredholmU beta eta x t q‖
        ≤ 1 * w q := mul_le_mul hinv (hU_le q) (norm_nonneg _) zero_le_one
      _ = w q := one_mul _
  have hK_le : ∀ q₁ q₂, ‖tgFredholmK beta eta x t q₁ q₂‖ ≤ w q₁ * w q₂ := by
    intro q₁ q₂
    rw [tgFredholmK_apply, norm_mul, norm_mul, norm_mul, norm_mul, norm_tgFredholmPhase,
      norm_tgFredholmPhase, one_mul, mul_one, norm_div, norm_pow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos Real.pi_pos]
    have hdiv : ‖tgXiDividedDiff x t q₁ q₂‖ / Real.pi ^ 2 ≤
        A ^ 2 * (1 + |q₁|) * (1 + |q₂|) := by
      calc ‖tgXiDividedDiff x t q₁ q₂‖ / Real.pi ^ 2
          ≤ ‖tgXiDividedDiff x t q₁ q₂‖ / 1 :=
            div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hpi2_ge
        _ = ‖tgXiDividedDiff x t q₁ q₂‖ := div_one _
        _ ≤ C * (1 + |q₁|) * (1 + |q₂|) := hC q₁ q₂
        _ ≤ A ^ 2 * (1 + |q₁|) * (1 + |q₂|) := by
            have h12 : 0 ≤ (1 + |q₁|) * (1 + |q₂|) := by positivity
            nlinarith
    dsimp only [w]
    calc Real.sqrt (tonksGirardeauParticleDensity beta eta q₁) *
            (‖tgXiDividedDiff x t q₁ q₂‖ / Real.pi ^ 2) *
            Real.sqrt (tonksGirardeauParticleDensity beta eta q₂)
        ≤ Real.sqrt (tonksGirardeauParticleDensity beta eta q₁) *
            (A ^ 2 * (1 + |q₁|) * (1 + |q₂|)) *
            Real.sqrt (tonksGirardeauParticleDensity beta eta q₂) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = (A * (1 + |q₁|) * Real.sqrt (tonksGirardeauParticleDensity beta eta q₁)) *
            (A * (1 + |q₂|) * Real.sqrt (tonksGirardeauParticleDensity beta eta q₂)) := by ring
  have hint_w : Integrable (fun q ↦ w q * w q) MeasureTheory.volume := by
    have hrew : (fun q ↦ w q * w q) =
        fun q ↦ A ^ 2 * ((1 + |q|) ^ 2 * tonksGirardeauParticleDensity beta eta q) := by
      ext q
      dsimp only [w]
      have hsq : Real.sqrt (tonksGirardeauParticleDensity beta eta q) *
          Real.sqrt (tonksGirardeauParticleDensity beta eta q) =
          tonksGirardeauParticleDensity beta eta q :=
        Real.mul_self_sqrt (tonksGirardeauParticleDensity_pos beta eta q).le
      calc (A * (1 + |q|) * Real.sqrt (tonksGirardeauParticleDensity beta eta q)) *
              (A * (1 + |q|) * Real.sqrt (tonksGirardeauParticleDensity beta eta q))
          = A ^ 2 * ((1 + |q|) ^ 2 *
              (Real.sqrt (tonksGirardeauParticleDensity beta eta q) *
                Real.sqrt (tonksGirardeauParticleDensity beta eta q))) := by ring
        _ = A ^ 2 * ((1 + |q|) ^ 2 * tonksGirardeauParticleDensity beta eta q) := by rw [hsq]
    rw [hrew]
    exact (integrable_one_add_abs_sq_mul_particleDensity hbeta eta).const_mul (A ^ 2)
  exact ⟨w, hK_meas, hU_meas.const_mul _, hU_meas, hw_nn, hK_le, hpi_u_le, hU_le, hint_w⟩

/-- Exact equivalence between the $\xi$-derivative Fredholm determinant representation
(`main.tex:772–778`) and the difference-of-Fredholm-determinants representation (`main.tex:786–788`)
of the thermal Tonks–Girardeau space-time field correlator for all $\beta > 0$, $t \ne 0$, and
$\eta, x \in \mathbb{R}$. -/
theorem tgFredholmCorrelatorV_eq_tgFredholmCorrelatorKW {beta : ℝ} (hbeta : 0 < beta)
    (eta x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    tgFredholmCorrelatorV beta eta x t = tgFredholmCorrelatorKW beta eta x t := by
  obtain ⟨w, hKm, hum, hvm, hw_nn, hK_le, hu_le, hv_le, hint⟩ :=
    tgFredholmKernel_bound_integrable hbeta eta x ht
  have heq := (fredholmDetC_rankOne_derivative_eq (μ := MeasureTheory.volume)
    hKm hum hvm hw_nn hw_nn hK_le hu_le hv_le hint
    (Complex.exp (Complex.I * (eta : ℂ) * (t : ℂ)))
    ((1 / (2 * (Real.pi : ℂ))) * tgUpsilon x t)).2
  dsimp only at heq
  rw [tgFredholmCorrelatorV_apply, tgFredholmCorrelatorKW_apply]
  have hV_eq :
      (fun ξ : ℂ ↦ ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t ξ q₁ q₂)) =
      fun ξ : ℂ ↦ ProbabilityTheory.measureFredholmDetC MeasureTheory.volume
        (fun q₁ q₂ : ℝ ↦ -(tgFredholmK beta eta x t q₁ q₂ -
          ξ * (((1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q₁) *
            tgFredholmU beta eta x t q₂))) := by
    ext ξ; rfl
  have hV0_eq :
      (fun q₁ q₂ : ℝ ↦ -tgFredholmV beta eta x t 0 q₁ q₂) =
        fun q₁ q₂ : ℝ ↦ -tgFredholmK beta eta x t q₁ q₂ := by
    ext q₁ q₂; simp
  rw [hV_eq, hV0_eq]
  have hf0 :
      (fun q₁ q₂ : ℝ ↦ -(tgFredholmK beta eta x t q₁ q₂ -
        (0 : ℂ) * (((1 / (2 * (Real.pi : ℂ) ^ 3)) * tgFredholmU beta eta x t q₁) *
          tgFredholmU beta eta x t q₂))) =
      fun q₁ q₂ : ℝ ↦ -tgFredholmK beta eta x t q₁ q₂ := by
    ext q₁ q₂; simp
  rw [hf0] at heq
  exact heq

end Papers.arxiv_2410_20929
