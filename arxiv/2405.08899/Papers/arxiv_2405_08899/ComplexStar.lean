module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Schmüdgen, "On the Moment
   Functionals with Signed Representing Measures", arXiv:2405.08899,
   https://arxiv.org/abs/2405.08899. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.StarAlgHom
public import Papers.arxiv_2405_08899.MainTheorem

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex $*$-Algebra Extension (Section 2 Remark)

This module formalizes the Section 2 Remark of Konrad Schmüdgen, *"On Moment Functionals with
Signed Representing Measures"* (`arXiv:2405.08899`): extending Theorem 1 to any finitely generated
commutative unital complex $*$-algebra `B` by passing to its Hermitian real algebra
`selfAdjoint B` and representing `ℂ`-linear functionals `L : B →ₗ[ℂ] ℂ` by complex Radon measures
`μ = μ₁ - μ₂ + I * (μ₃ - μ₄)` built from four positive Radon measures on `B →⋆ₐ[ℂ] ℂ`.

## Source correspondence

- `main.tex` (`arXiv:2405.08899`, Section 2 Remark):
  - `complexStarPointTopology`, `complexGrowthSubspace`, `remark_complex_starAlgebra`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped TauCeti.PointTopology

namespace Papers.arxiv_2405_08899

section ComplexStarRemark

private lemma realPart_coe_sa {E : Type*} [AddCommGroup E] [Module ℂ E]
    [StarAddMonoid E] [StarModule ℂ E] (c : selfAdjoint E) :
    realPart (c : E) = c := by
  apply Subtype.ext
  rw [realPart_apply_coe, selfAdjoint.star_val_eq, ← two_smul ℝ (c : E),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

@[instance_reducible]
private noncomputable def selfAdjointRealAlgebra (B : Type*) [CommRing B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] : Algebra ℝ (selfAdjoint B) :=
  Algebra.ofModule
    (fun r x y ↦ Subtype.ext (by
      change (r • x.1) * y.1 = r • (x.1 * y.1)
      rw [← Complex.coe_smul r x.1, ← Complex.coe_smul r (x.1 * y.1), smul_mul_assoc]))
    (fun r x y ↦ Subtype.ext (by
      change x.1 * (r • y.1) = r • (x.1 * y.1)
      rw [← Complex.coe_smul r y.1, ← Complex.coe_smul r (x.1 * y.1), mul_smul_comm]))

private lemma selfAdjointRealAlgebra_algebraMap {B : Type*} [CommRing B] [Algebra ℂ B]
    [StarRing B] [StarModule ℂ B] (r : ℝ) :
    (@algebraMap ℝ (selfAdjoint B) _ _ (selfAdjointRealAlgebra B) r : B) = (r : ℂ) • (1 : B) := by
  let : Algebra ℝ (selfAdjoint B) := selfAdjointRealAlgebra B
  let : Module ℝ (selfAdjoint B) := Algebra.toModule
  rw [Algebra.algebraMap_eq_smul_one]
  change r • (1 : B) = (r : ℂ) • (1 : B)
  rw [Complex.coe_smul]

/-- Pointwise convergence topology on the $*$-character space `B →⋆ₐ[ℂ] ℂ` of a complex
$*$-algebra `B`. -/
@[instance_reducible]
noncomputable def complexStarPointTopology (B : Type*) [CommRing B] [Algebra ℂ B] [StarRing B] :
    TopologicalSpace (B →⋆ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun (χ : B →⋆ₐ[ℂ] ℂ) (x : B) ↦ χ x) Pi.topologicalSpace

/-- Complex growth subspace $\mathcal{N}_n^{\mathbb{C}}(K) \subseteq B$ with respect to complex
$*$-algebra generators `b : Fin m → B` and $K \subseteq \mathrm{Hom}_*(B, \mathbb{C})$. -/
def complexGrowthSubspace {B : Type*} [CommRing B] [Algebra ℂ B] [StarRing B] {m : ℕ}
    (b : Fin m → B) (K : Set (B →⋆ₐ[ℂ] ℂ)) (n : ℕ) : Submodule ℂ B where
  carrier := {y : B | ∃ C : ℝ, 0 < C ∧
    ∀ χ ∈ K, ‖χ y‖ ≤ C * (1 + ∑ i : Fin m, ‖χ (b i)‖ ^ 2) ^ n}
  zero_mem' := ⟨1, zero_lt_one, fun χ _ ↦ by
    simp only [map_zero, norm_zero, one_mul]
    have hsum : 0 ≤ ∑ i : Fin m, ‖χ (b i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖χ (b i)‖
    exact pow_nonneg (by linarith) n⟩
  add_mem' {u v} hu hv := by
    rcases hu with ⟨Cu, hCu, hbu⟩
    rcases hv with ⟨Cv, hCv, hbv⟩
    refine ⟨Cu + Cv, add_pos hCu hCv, fun χ hχ ↦ ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hbu χ hχ) (hbv χ hχ))
  smul_mem' c {u} hu := by
    rcases hu with ⟨C, hC, hb⟩
    refine ⟨max (‖c‖ * C) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun χ hχ ↦ ?_⟩
    rw [map_smul, smul_eq_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (hb χ hχ) (norm_nonneg c)
    rw [← mul_assoc] at h1
    have hsum : 0 ≤ ∑ i : Fin m, ‖χ (b i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖χ (b i)‖
    have hpow : 0 ≤ (1 + ∑ i : Fin m, ‖χ (b i)‖ ^ 2) ^ n :=
      pow_nonneg (by linarith) n
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)

private lemma realPart_I_smul_sa {B : Type*} [AddCommGroup B] [Module ℂ B] [StarAddMonoid B]
    [StarModule ℂ B] (z : selfAdjoint B) :
    (realPart (Complex.I • (z : B)) : B) = 0 := by
  rw [realPart_apply_coe, star_smul, Complex.star_def, Complex.conj_I,
    selfAdjoint.star_val_eq, neg_smul, add_neg_cancel, smul_zero]

private lemma imaginaryPart_coe_sa {B : Type*} [AddCommGroup B] [Module ℂ B] [StarAddMonoid B]
    [StarModule ℂ B] (z : selfAdjoint B) :
    (imaginaryPart (z : B) : B) = 0 := by
  rw [imaginaryPart_apply_coe, selfAdjoint.star_val_eq, sub_self, smul_zero, smul_zero]

private lemma imaginaryPart_I_smul_sa {B : Type*} [AddCommGroup B] [Module ℂ B] [StarAddMonoid B]
    [StarModule ℂ B] (z : selfAdjoint B) :
    (imaginaryPart (Complex.I • (z : B)) : B) = z := by
  rw [imaginaryPart_apply_coe, star_smul, Complex.star_def, Complex.conj_I,
    selfAdjoint.star_val_eq]
  have hsub : Complex.I • (z : B) - (-Complex.I) • (z : B) = (2 * Complex.I) • (z : B) := by
    rw [neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  rw [hsub, ← Complex.coe_smul (2⁻¹ : ℝ), smul_smul, smul_smul]
  have hcalc : -Complex.I * ((2⁻¹ : ℝ) : ℂ) * (2 * Complex.I) = 1 := by
    push_cast
    rw [mul_assoc (-Complex.I), ← mul_assoc (2⁻¹ : ℂ) 2 Complex.I,
      inv_mul_cancel₀ two_ne_zero, one_mul, neg_mul, Complex.I_mul_I, neg_neg]
  rw [hcalc, one_smul]

private lemma realPart_mul {B : Type*} [CommRing B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (x y : B) :
    realPart (x * y) = realPart x * realPart y - imaginaryPart x * imaginaryPart y := by
  apply Subtype.ext
  have hx := (realPart_add_I_smul_imaginaryPart x).symm
  have hy := (realPart_add_I_smul_imaginaryPart y).symm
  have hxy : x * y =
      ((realPart x * realPart y - imaginaryPart x * imaginaryPart y : selfAdjoint B) : B) +
        Complex.I • ((realPart x * imaginaryPart y + imaginaryPart x * realPart y :
          selfAdjoint B) : B) := by
    conv_lhs => rw [hx, hy]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_mul]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
    abel
  rw [hxy, map_add, AddSubgroup.coe_add, realPart_coe_sa, realPart_I_smul_sa, add_zero]

private lemma imaginaryPart_mul {B : Type*} [CommRing B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (x y : B) :
    imaginaryPart (x * y) = realPart x * imaginaryPart y + imaginaryPart x * realPart y := by
  apply Subtype.ext
  have hx := (realPart_add_I_smul_imaginaryPart x).symm
  have hy := (realPart_add_I_smul_imaginaryPart y).symm
  have hxy : x * y =
      ((realPart x * realPart y - imaginaryPart x * imaginaryPart y : selfAdjoint B) : B) +
        Complex.I • ((realPart x * imaginaryPart y + imaginaryPart x * realPart y :
          selfAdjoint B) : B) := by
    conv_lhs => rw [hx, hy]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_mul]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
    abel
  rw [hxy, map_add, AddSubgroup.coe_add, imaginaryPart_coe_sa, imaginaryPart_I_smul_sa, zero_add]

private lemma realPart_smul_complex {B : Type*} [AddCommGroup B] [Module ℂ B] [StarAddMonoid B]
    [StarModule ℂ B] (c : ℂ) (x : B) :
    realPart (c • x) = c.re • realPart x - c.im • imaginaryPart x := by
  apply Subtype.ext
  have hx := (realPart_add_I_smul_imaginaryPart x).symm
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hcx : c • x =
      ((c.re • realPart x - c.im • imaginaryPart x : selfAdjoint B) : B) +
        Complex.I • ((c.re • imaginaryPart x + c.im • realPart x : selfAdjoint B) : B) := by
    calc c • x
        = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) •
            ((realPart x : B) + Complex.I • (imaginaryPart x : B)) := by rw [← hc, ← hx]
      _ = ((c.re : ℂ) • (realPart x : B) - (c.im : ℂ) • (imaginaryPart x : B)) +
            Complex.I • ((c.re : ℂ) • (imaginaryPart x : B) +
              (c.im : ℂ) • (realPart x : B)) := by
          rw [add_smul, smul_add, smul_add, mul_smul, mul_smul,
            ← mul_smul Complex.I Complex.I (imaginaryPart x : B), Complex.I_mul_I, neg_one_smul,
            smul_neg, smul_comm (c.im : ℂ) Complex.I, smul_comm (c.re : ℂ) Complex.I, smul_add]
          abel
      _ = ((c.re • realPart x - c.im • imaginaryPart x : selfAdjoint B) : B) +
            Complex.I • ((c.re • imaginaryPart x + c.im • realPart x : selfAdjoint B) : B) := by
          simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_smul,
            Complex.coe_smul]
  rw [hcx, map_add, AddSubgroup.coe_add, realPart_coe_sa, realPart_I_smul_sa, add_zero]

private lemma imaginaryPart_smul_complex {B : Type*} [AddCommGroup B] [Module ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (c : ℂ) (x : B) :
    imaginaryPart (c • x) = c.re • imaginaryPart x + c.im • realPart x := by
  apply Subtype.ext
  have hx := (realPart_add_I_smul_imaginaryPart x).symm
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have hcx : c • x =
      ((c.re • realPart x - c.im • imaginaryPart x : selfAdjoint B) : B) +
        Complex.I • ((c.re • imaginaryPart x + c.im • realPart x : selfAdjoint B) : B) := by
    calc c • x
        = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) •
            ((realPart x : B) + Complex.I • (imaginaryPart x : B)) := by rw [← hc, ← hx]
      _ = ((c.re : ℂ) • (realPart x : B) - (c.im : ℂ) • (imaginaryPart x : B)) +
            Complex.I • ((c.re : ℂ) • (imaginaryPart x : B) +
              (c.im : ℂ) • (realPart x : B)) := by
          rw [add_smul, smul_add, smul_add, mul_smul, mul_smul,
            ← mul_smul Complex.I Complex.I (imaginaryPart x : B), Complex.I_mul_I, neg_one_smul,
            smul_neg, smul_comm (c.im : ℂ) Complex.I, smul_comm (c.re : ℂ) Complex.I, smul_add]
          abel
      _ = ((c.re • realPart x - c.im • imaginaryPart x : selfAdjoint B) : B) +
            Complex.I • ((c.re • imaginaryPart x + c.im • realPart x : selfAdjoint B) : B) := by
          simp only [AddSubgroup.coe_sub, AddSubgroup.coe_add, selfAdjoint.val_smul,
            Complex.coe_smul]
  rw [hcx, map_add, AddSubgroup.coe_add, imaginaryPart_coe_sa, imaginaryPart_I_smul_sa, zero_add]

private lemma starAlgHom_selfAdjoint_eq_re {B : Type*} [CommRing B] [Algebra ℂ B]
    [StarRing B] (χ : B →⋆ₐ[ℂ] ℂ) (h : selfAdjoint B) :
    χ h.1 = ((χ h.1).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def, ← map_star, selfAdjoint.star_val_eq])).symm

private lemma hermitian_adjoin_eq_top {B : Type*} [CommRing B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] {m : ℕ} {b : Fin m → B} (hb : StarAlgebra.adjoin ℂ (Set.range b) = ⊤) :
    let : Algebra ℝ (selfAdjoint B) := selfAdjointRealAlgebra B
    Algebra.adjoin ℝ (Set.range (Fin.addCases (fun i ↦ realPart (b i))
      (fun i ↦ imaginaryPart (b i)))) = ⊤ := by
  let : Algebra ℝ (selfAdjoint B) := selfAdjointRealAlgebra B
  let gens : Fin (m + m) → selfAdjoint B :=
    Fin.addCases (fun i ↦ realPart (b i)) (fun i ↦ imaginaryPart (b i))
  let R : Subalgebra ℝ (selfAdjoint B) := Algebra.adjoin ℝ (Set.range gens)
  have hR_mem : ∀ x ∈ StarAlgebra.adjoin ℂ (Set.range b),
      realPart x ∈ R ∧ imaginaryPart x ∈ R := by
    intro x hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      refine ⟨Algebra.subset_adjoin ⟨Fin.castAdd m i, ?_⟩,
        Algebra.subset_adjoin ⟨Fin.natAdd m i, ?_⟩⟩
      · exact Fin.addCases_left i
      · exact Fin.addCases_right i
    | algebraMap c =>
      have hre : realPart (algebraMap ℂ B c) = algebraMap ℝ (selfAdjoint B) c.re := by
        apply Subtype.ext
        rw [selfAdjointRealAlgebra_algebraMap, realPart_apply_coe, Algebra.algebraMap_eq_smul_one,
          star_smul, star_one, Complex.star_def, ← add_smul, Complex.add_conj,
          ← Complex.coe_smul (2⁻¹ : ℝ), smul_smul]
        congr 1
        apply Complex.ext <;> simp
      have him : imaginaryPart (algebraMap ℂ B c) = algebraMap ℝ (selfAdjoint B) c.im := by
        apply Subtype.ext
        rw [selfAdjointRealAlgebra_algebraMap, imaginaryPart_apply_coe,
          Algebra.algebraMap_eq_smul_one, star_smul, star_one, Complex.star_def, ← sub_smul,
          Complex.sub_conj, ← Complex.coe_smul (2⁻¹ : ℝ), smul_smul, smul_smul]
        congr 1
        apply Complex.ext <;> simp
      rw [hre, him]
      exact ⟨algebraMap_mem _ _, algebraMap_mem _ _⟩
    | add x y _ _ ihx ihy =>
      rw [map_add, map_add]
      exact ⟨add_mem ihx.1 ihy.1, add_mem ihx.2 ihy.2⟩
    | mul x y _ _ ihx ihy =>
      rw [realPart_mul, imaginaryPart_mul]
      exact ⟨sub_mem (mul_mem ihx.1 ihy.1) (mul_mem ihx.2 ihy.2),
        add_mem (mul_mem ihx.1 ihy.2) (mul_mem ihx.2 ihy.1)⟩
    | star x _ ihx =>
      have hstar_re : realPart (star x) = realPart x := by
        apply Subtype.ext
        simp [realPart_apply_coe, add_comm]
      have hstar_im : imaginaryPart (star x) = -imaginaryPart x := by
        apply Subtype.ext
        rw [AddSubgroup.coe_neg, imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_star]
        module
      rw [hstar_re, hstar_im]
      exact ⟨ihx.1, neg_mem ihx.2⟩
  rw [eq_top_iff]
  intro h _
  have hh := (hR_mem (h : B) (hb ▸ StarSubalgebra.mem_top)).1
  rwa [realPart_coe_sa] at hh

/-- **Section 2 Remark (Complex $*$-algebras)**: for a finitely generated commutative unital
complex $*$-algebra `B` (`StarAlgebra.adjoin ℂ (Set.range b) = ⊤`) and a closed subset
`K : Set (B →⋆ₐ[ℂ] ℂ)` (for `complexStarPointTopology B`), every `ℂ`-linear functional
`L : B →ₗ[ℂ] ℂ` is represented by a complex Radon measure `μ = μ₁ - μ₂ + I * (μ₃ - μ₄)`
supported by `K` if and only if `K` separates points of `B` and every
`complexGrowthSubspace b K n` is finite-dimensional over `ℂ`. -/
theorem remark_complex_starAlgebra {B : Type*} [CommRing B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] {m : ℕ} {b : Fin m → B} (hb : StarAlgebra.adjoin ℂ (Set.range b) = ⊤)
    {K : Set (B →⋆ₐ[ℂ] ℂ)}
    (hK : @IsClosed (B →⋆ₐ[ℂ] ℂ) (complexStarPointTopology B) K) :
    let : TopologicalSpace (B →⋆ₐ[ℂ] ℂ) := complexStarPointTopology B
    let : MeasurableSpace (B →⋆ₐ[ℂ] ℂ) := borel (B →⋆ₐ[ℂ] ℂ)
    (∀ L : B →ₗ[ℂ] ℂ, ∃ μ₁ μ₂ μ₃ μ₄ : Measure (B →⋆ₐ[ℂ] ℂ),
      μ₁.Regular ∧ μ₁.InnerRegular ∧ IsFiniteMeasure μ₁ ∧ μ₁.support ⊆ K ∧
      μ₂.Regular ∧ μ₂.InnerRegular ∧ IsFiniteMeasure μ₂ ∧ μ₂.support ⊆ K ∧
      μ₃.Regular ∧ μ₃.InnerRegular ∧ IsFiniteMeasure μ₃ ∧ μ₃.support ⊆ K ∧
      μ₄.Regular ∧ μ₄.InnerRegular ∧ IsFiniteMeasure μ₄ ∧ μ₄.support ⊆ K ∧
      ∀ x : B, Integrable (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) μ₁ ∧
        Integrable (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) μ₂ ∧
        Integrable (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) μ₃ ∧
        Integrable (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) μ₄ ∧
        L x = ((∫ χ : B →⋆ₐ[ℂ] ℂ, χ x ∂μ₁) - ∫ χ : B →⋆ₐ[ℂ] ℂ, χ x ∂μ₂) +
          Complex.I * ((∫ χ : B →⋆ₐ[ℂ] ℂ, χ x ∂μ₃) - ∫ χ : B →⋆ₐ[ℂ] ℂ, χ x ∂μ₄)) ↔
      (∀ y : B, (∀ χ ∈ K, χ y = 0) → y = 0) ∧
        ∀ n : ℕ, Module.Finite ℂ (complexGrowthSubspace b K n) := by
  let : TopologicalSpace (B →⋆ₐ[ℂ] ℂ) := complexStarPointTopology B
  let : MeasurableSpace (B →⋆ₐ[ℂ] ℂ) := borel (B →⋆ₐ[ℂ] ℂ)
  let : BorelSpace (B →⋆ₐ[ℂ] ℂ) := ⟨rfl⟩
  let : Algebra ℝ (selfAdjoint B) := selfAdjointRealAlgebra B
  let : Module ℝ (selfAdjoint B) := Algebra.toModule
  let gens : Fin (m + m) → selfAdjoint B :=
    Fin.addCases (fun i ↦ realPart (b i)) (fun i ↦ imaginaryPart (b i))
  have hgens : Algebra.adjoin ℝ (Set.range gens) = ⊤ := hermitian_adjoin_eq_top hb
  have hcont_evalB : ∀ x : B, Continuous fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x := fun x ↦
    (continuous_apply x).comp (continuous_induced_dom (t := Pi.topologicalSpace))
  let hto_sa : (B →⋆ₐ[ℂ] ℂ) → (selfAdjoint B →ₐ[ℝ] ℝ) := fun χ ↦
    { toFun := fun h ↦ (χ h.1).re
      map_one' := by simp
      map_mul' := fun h₁ h₂ ↦ by
        simp only [selfAdjoint.val_mul, map_mul]
        rw [starAlgHom_selfAdjoint_eq_re χ h₁, starAlgHom_selfAdjoint_eq_re χ h₂]
        simp
      map_zero' := by simp
      map_add' := fun h₁ h₂ ↦ by simp
      commutes' := fun r ↦ by
        rw [selfAdjointRealAlgebra_algebraMap, map_smul, map_one,
          smul_eq_mul, mul_one, Complex.ofReal_re]
        rfl }
  let hfrom_sa : (selfAdjoint B →ₐ[ℝ] ℝ) → (B →⋆ₐ[ℂ] ℂ) := fun α ↦
    { toFun := fun x ↦ (α (realPart x) : ℂ) + Complex.I * (α (imaginaryPart x) : ℂ)
      map_one' := by
        have h1 : realPart (1 : B) = 1 := by
          apply Subtype.ext; simp
        have h2 : imaginaryPart (1 : B) = 0 := by
          apply Subtype.ext; simp [imaginaryPart_apply_coe]
        simp [h1, h2]
      map_mul' := fun x y ↦ by
        rw [realPart_mul, imaginaryPart_mul, map_sub, map_mul, map_mul, map_add, map_mul, map_mul]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [map_add]; push_cast; ring
      commutes' := fun c ↦ by
        have hre : realPart (algebraMap ℂ B c) = algebraMap ℝ (selfAdjoint B) c.re := by
          apply Subtype.ext
          rw [selfAdjointRealAlgebra_algebraMap, realPart_apply_coe, Algebra.algebraMap_eq_smul_one,
            star_smul, star_one, Complex.star_def, ← add_smul, ← Complex.coe_smul (2⁻¹ : ℝ),
            smul_smul]
          congr 1; apply Complex.ext <;> simp; ring
        have him : imaginaryPart (algebraMap ℂ B c) = algebraMap ℝ (selfAdjoint B) c.im := by
          apply Subtype.ext
          rw [selfAdjointRealAlgebra_algebraMap, imaginaryPart_apply_coe,
            Algebra.algebraMap_eq_smul_one, star_smul, star_one, Complex.star_def, ← sub_smul,
            ← Complex.coe_smul (2⁻¹ : ℝ), smul_smul, smul_smul]
          congr 1; apply Complex.ext <;> simp; ring
        rw [hre, him, AlgHom.commutes, AlgHom.commutes]
        apply Complex.ext <;> simp
      map_star' := fun x ↦ by
        have hstar_re : realPart (star x) = realPart x := by
          apply Subtype.ext; simp [realPart_apply_coe, add_comm]
        have hstar_im : imaginaryPart (star x) = -imaginaryPart x := by
          apply Subtype.ext
          rw [AddSubgroup.coe_neg, imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_star]
          module
        rw [hstar_re, hstar_im, map_neg, Complex.star_def]
        apply Complex.ext <;> simp }
  let e : (B →⋆ₐ[ℂ] ℂ) ≃ₜ (selfAdjoint B →ₐ[ℝ] ℝ) :=
    { toFun := hto_sa
      invFun := hfrom_sa
      left_inv := fun χ ↦ by
        ext x
        dsimp only [hto_sa, hfrom_sa]
        change (χ (realPart x : B)).re + Complex.I * (χ (imaginaryPart x : B)).re = χ x
        rw [← starAlgHom_selfAdjoint_eq_re χ (realPart x),
          ← starAlgHom_selfAdjoint_eq_re χ (imaginaryPart x)]
        conv_rhs => rw [← realPart_add_I_smul_imaginaryPart x]
        simp [smul_eq_mul]
      right_inv := fun α ↦ by
        ext h
        dsimp only [hto_sa, hfrom_sa]
        change ((α (realPart (h : B)) : ℂ) +
          Complex.I * (α (imaginaryPart (h : B)) : ℂ)).re = α h
        rw [realPart_coe_sa h]
        simp
      continuous_toFun := by
        rw [TauCeti.PointTopology.continuous_iff]
        intro h
        exact Complex.continuous_re.comp (hcont_evalB (h : B))
      continuous_invFun := by
        change @Continuous (selfAdjoint B →ₐ[ℝ] ℝ) (B →⋆ₐ[ℂ] ℂ) inferInstance
          (complexStarPointTopology B) hfrom_sa
        unfold complexStarPointTopology
        rw [continuous_induced_rng]
        refine continuous_pi fun x ↦ ?_
        exact (Complex.continuous_ofReal.comp (TauCeti.PointTopology.continuous_eval _)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (TauCeti.PointTopology.continuous_eval _))) }
  have he_apply : ∀ (χ : B →⋆ₐ[ℂ] ℂ) (h : selfAdjoint B), e χ h = (χ h.1).re := fun _ _ ↦ rfl
  let K_sa : Set (selfAdjoint B →ₐ[ℝ] ℝ) := e '' K
  have hK_sa : IsClosed K_sa := e.isClosedMap K hK
  have hweight_eq : ∀ (χ : B →⋆ₐ[ℂ] ℂ),
      1 + ∑ i : Fin m, ‖χ (b i)‖ ^ 2 = e χ (radialWeight gens) := fun χ ↦ by
    rw [eval_radialWeight]
    have hsum : ∑ j : Fin (m + m), (e χ (gens j)) ^ 2 = ∑ i : Fin m, ‖χ (b i)‖ ^ 2 := by
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, gens, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [he_apply, he_apply]
      have hbi : χ (b i) = ((χ (realPart (b i) : B)).re : ℂ) +
          Complex.I * ((χ (imaginaryPart (b i) : B)).re : ℂ) := by
        conv_lhs => rw [← realPart_add_I_smul_imaginaryPart (b i)]
        rw [map_add, map_smul, smul_eq_mul, starAlgHom_selfAdjoint_eq_re χ (realPart (b i)),
          starAlgHom_selfAdjoint_eq_re χ (imaginaryPart (b i))]
        simp
      have hre : (χ (b i)).re = (χ (realPart (b i) : B)).re := by rw [hbi]; simp
      have him : (χ (b i)).im = (χ (imaginaryPart (b i) : B)).re := by rw [hbi]; simp
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hre, him]
    rw [hsum]
  have hsep_iff : (∀ y : B, (∀ χ ∈ K, χ y = 0) → y = 0) ↔ SeparatesPoints (selfAdjoint B) K_sa := by
    rw [separatesPoints_iff]
    constructor
    · intro hsep h hh
      apply Subtype.ext
      refine hsep h.1 fun χ hχ ↦ ?_
      have hh0 := hh (e χ) ⟨χ, hχ, rfl⟩
      rw [he_apply] at hh0
      rw [starAlgHom_selfAdjoint_eq_re χ h]
      exact Complex.ofReal_eq_zero.mpr hh0
    · intro hsep y hy
      have hy_re : realPart y = 0 := hsep (realPart y) fun α ⟨χ, hχ, hα⟩ ↦ by
        subst hα
        rw [he_apply]
        have hyχ := hy χ hχ
        have hy_re_im : (χ y).re = (χ (realPart y : B)).re := by
          conv_lhs => rw [← realPart_add_I_smul_imaginaryPart y]
          rw [map_add, map_smul, smul_eq_mul, starAlgHom_selfAdjoint_eq_re χ (realPart y),
            starAlgHom_selfAdjoint_eq_re χ (imaginaryPart y)]
          simp
        rw [← hy_re_im, hyχ, Complex.zero_re]
      have hy_im : imaginaryPart y = 0 := hsep (imaginaryPart y) fun α ⟨χ, hχ, hα⟩ ↦ by
        subst hα
        rw [he_apply]
        have hyχ := hy χ hχ
        have hy_re_im : (χ y).im = (χ (imaginaryPart y : B)).re := by
          conv_lhs => rw [← realPart_add_I_smul_imaginaryPart y]
          rw [map_add, map_smul, smul_eq_mul, starAlgHom_selfAdjoint_eq_re χ (realPart y),
            starAlgHom_selfAdjoint_eq_re χ (imaginaryPart y)]
          simp
        rw [← hy_re_im, hyχ, Complex.zero_im]
      rw [← realPart_add_I_smul_imaginaryPart y, hy_re, hy_im]
      simp
  have hfin_iff : (∀ n : ℕ, Module.Finite ℂ (complexGrowthSubspace b K n)) ↔
      ∀ n : ℕ, Module.Finite ℝ (growthSubspace gens K_sa n) := by
    refine forall_congr' fun n ↦ ⟨fun hfinC ↦ ?_, fun hfinR ↦ ?_⟩
    · have : Module.Finite ℝ (complexGrowthSubspace b K n) :=
        Module.Finite.trans ℂ (complexGrowthSubspace b K n)
      let ι : growthSubspace gens K_sa n →ₗ[ℝ] complexGrowthSubspace b K n :=
        { toFun := fun h ↦ ⟨(h.1 : B), by
            rcases (mem_growthSubspace_iff).mp h.2 with ⟨C, hC, hb⟩
            refine ⟨C, hC, fun χ hχ ↦ ?_⟩
            have hbχ := hb (e χ) ⟨χ, hχ, rfl⟩
            rw [he_apply] at hbχ
            rw [hweight_eq χ]
            rwa [starAlgHom_selfAdjoint_eq_re χ h.1, Complex.norm_real, Real.norm_eq_abs]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r h ↦ by
            apply Subtype.ext
            simp only [Submodule.coe_smul, RingHom.id_apply]
            change ((r • h.1 : selfAdjoint B) : B) = r • (h.1 : B)
            rfl }
      exact Module.Finite.of_injective ι fun h₁ h₂ heq ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : complexGrowthSubspace b K n → B) heq))
    · let Ψ : growthSubspace gens K_sa n × growthSubspace gens K_sa n →ₗ[ℝ]
          complexGrowthSubspace b K n :=
        { toFun := fun ⟨h₁, h₂⟩ ↦ ⟨(h₁.1 : B) + Complex.I • (h₂.1 : B), by
            have h1 := (mem_growthSubspace_iff).mp h₁.2
            have h2 := (mem_growthSubspace_iff).mp h₂.2
            rcases h1 with ⟨C₁, hC₁, hb₁⟩
            rcases h2 with ⟨C₂, hC₂, hb₂⟩
            refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun χ hχ ↦ ?_⟩
            have hle₁ := hb₁ (e χ) ⟨χ, hχ, rfl⟩
            have hle₂ := hb₂ (e χ) ⟨χ, hχ, rfl⟩
            rw [he_apply] at hle₁ hle₂
            rw [hweight_eq χ]
            rw [map_add, map_smul, smul_eq_mul, starAlgHom_selfAdjoint_eq_re χ h₁.1,
              starAlgHom_selfAdjoint_eq_re χ h₂.1]
            calc ‖((χ h₁.1.1).re : ℂ) + Complex.I * ((χ h₂.1.1).re : ℂ)‖
                ≤ ‖((χ h₁.1.1).re : ℂ)‖ + ‖Complex.I * ((χ h₂.1.1).re : ℂ)‖ := norm_add_le _ _
              _ = |(χ h₁.1.1).re| + |(χ h₂.1.1).re| := by
                  simp [Complex.norm_real, Real.norm_eq_abs]
              _ ≤ C₁ * (e χ (radialWeight gens)) ^ n + C₂ * (e χ (radialWeight gens)) ^ n :=
                  add_le_add hle₁ hle₂
              _ = (C₁ + C₂) * (e χ (radialWeight gens)) ^ n := by ring⟩
          map_add' := fun _ _ ↦ by
            apply Subtype.ext; simp only [Submodule.coe_add, AddSubgroup.coe_add, smul_add]; abel
          map_smul' := fun r ⟨h₁, h₂⟩ ↦ by
            apply Subtype.ext
            simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]
            change ((r • h₁.1 : selfAdjoint B) : B) +
                Complex.I • ((r • h₂.1 : selfAdjoint B) : B) =
              r • ((h₁.1 : B) + Complex.I • (h₂.1 : B))
            change r • (h₁.1 : B) + Complex.I • (r • (h₂.1 : B)) =
              r • ((h₁.1 : B) + Complex.I • (h₂.1 : B))
            rw [smul_add, smul_comm r Complex.I] }
      have hsurj : Function.Surjective Ψ := fun ⟨y, hy⟩ ↦ by
        rcases hy with ⟨C, hC, hb⟩
        have hmem_re : realPart y ∈ growthSubspace gens K_sa n := by
          rw [mem_growthSubspace_iff]
          refine ⟨C, hC, fun α ⟨χ, hχ, hα⟩ ↦ ?_⟩
          subst hα
          rw [he_apply]
          have hre_eq : (χ (realPart y : B)).re = (χ y).re := by
            conv_rhs => rw [← realPart_add_I_smul_imaginaryPart y]
            rw [map_add, map_smul, smul_eq_mul, starAlgHom_selfAdjoint_eq_re χ (realPart y),
              starAlgHom_selfAdjoint_eq_re χ (imaginaryPart y)]
            simp
          rw [hre_eq, ← hweight_eq χ]
          exact (Complex.abs_re_le_norm (χ y)).trans (hb χ hχ)
        have hmem_im : imaginaryPart y ∈ growthSubspace gens K_sa n := by
          rw [mem_growthSubspace_iff]
          refine ⟨C, hC, fun α ⟨χ, hχ, hα⟩ ↦ ?_⟩
          subst hα
          rw [he_apply]
          have him_eq : (χ (imaginaryPart y : B)).re = (χ y).im := by
            conv_rhs => rw [← realPart_add_I_smul_imaginaryPart y]
            rw [map_add, map_smul, smul_eq_mul, starAlgHom_selfAdjoint_eq_re χ (realPart y),
              starAlgHom_selfAdjoint_eq_re χ (imaginaryPart y)]
            simp
          rw [him_eq, ← hweight_eq χ]
          exact (Complex.abs_im_le_norm (χ y)).trans (hb χ hχ)
        refine ⟨⟨⟨realPart y, hmem_re⟩, ⟨imaginaryPart y, hmem_im⟩⟩, Subtype.ext ?_⟩
        exact realPart_add_I_smul_imaginaryPart y
      have hfin_real : Module.Finite ℝ (complexGrowthSubspace b K n) :=
        Module.Finite.of_surjective Ψ hsurj
      exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
  rw [hsep_iff, hfin_iff, ← mainTheorem1 hgens hK_sa]
  let : MeasurableSpace (selfAdjoint B →ₐ[ℝ] ℝ) := borel (selfAdjoint B →ₐ[ℝ] ℝ)
  have : BorelSpace (selfAdjoint B →ₐ[ℝ] ℝ) := ⟨rfl⟩
  have hme_symm : MeasurableEmbedding e.symm := e.symm.toMeasurableEquiv.measurableEmbedding
  constructor
  · intro hL_all L_sa
    rw [isGeneralMomentFunctional_iff]
    let L : B →ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ (L_sa (realPart x) : ℂ) + Complex.I * (L_sa (imaginaryPart x) : ℂ)
        map_add' := fun x y ↦ by simp only [map_add]; push_cast; ring
        map_smul' := fun c x ↦ by
          rw [realPart_smul_complex, imaginaryPart_smul_complex, map_sub, map_add,
            map_smul, map_smul, map_smul, map_smul, RingHom.id_apply]
          apply Complex.ext <;> simp }
    obtain ⟨μ₁, μ₂, μ₃, μ₄, r1, i1, f1, s1, r2, i2, f2, s2, _, _, _, _, _, _, _, _, hrep⟩ :=
      hL_all L
    have : μ₁.Regular := r1
    have : μ₂.Regular := r2
    have hme_e : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
    have hpush_supp : ∀ (μ : Measure (B →⋆ₐ[ℂ] ℂ)) [μ.Regular],
        μ.support ⊆ K → (μ.map e).support ⊆ K_sa := by
      intro μ _ hs
      have : (μ.map e).Regular := Measure.Regular.map e
      rw [support_subset_iff_measure_compl_eq_zero hK_sa (μ.map e),
        Measure.map_apply e.continuous.measurable hK_sa.isOpen_compl.measurableSet,
        show e ⁻¹' K_saᶜ = Kᶜ from by ext χ; simp [K_sa],
        ← support_subset_iff_measure_compl_eq_zero hK μ]
      exact hs
    refine ⟨μ₁.map e, μ₂.map e, ?_⟩
    rw [isSignedRepresentingMeasure_iff]
    refine ⟨Measure.Regular.map e,
      Measure.InnerRegular.map_of_continuous e.continuous, Measure.isFiniteMeasure_map μ₁ e,
      hpush_supp μ₁ s1, Measure.Regular.map e, Measure.InnerRegular.map_of_continuous e.continuous,
      Measure.isFiniteMeasure_map μ₂ e, hpush_supp μ₂ s2, fun h ↦ ?_⟩
    have him_h : imaginaryPart (h : B) = 0 := by
      apply Subtype.ext
      simp
    have hLh : L h.1 = (L_sa h : ℂ) := by
      simp [L, him_h]
    have hcomp_re : (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α h) ∘ e =
        fun χ : B →⋆ₐ[ℂ] ℂ ↦ Complex.reCLM (χ h.1) := by
      ext χ
      exact he_apply χ h
    have hint1 : Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α h) (μ₁.map e) := by
      rw [hme_e.integrable_map_iff, hcomp_re]
      exact Complex.reCLM.integrable_comp (hrep h.1).1
    have hint2 : Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α h) (μ₂.map e) := by
      rw [hme_e.integrable_map_iff, hcomp_re]
      exact Complex.reCLM.integrable_comp (hrep h.1).2.1
    refine ⟨hint1, hint2, ?_⟩
    have hre_of : ∀ (μ : Measure (B →⋆ₐ[ℂ] ℂ)),
        ∫ χ : B →⋆ₐ[ℂ] ℂ, χ h.1 ∂μ = ((∫ χ : B →⋆ₐ[ℂ] ℂ, e χ h ∂μ : ℝ) : ℂ) := by
      intro μ
      have hfn : (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ h.1) = fun χ ↦ ((e χ h : ℝ) : ℂ) := by
        ext χ
        rw [he_apply]
        exact starAlgHom_selfAdjoint_eq_re χ h
      rw [hfn, integral_complex_ofReal]
    have hI_re : (Complex.I *
        ((∫ χ : B →⋆ₐ[ℂ] ℂ, χ h.1 ∂μ₃) - ∫ χ : B →⋆ₐ[ℂ] ℂ, χ h.1 ∂μ₄)).re = 0 := by
      rw [hre_of μ₃, hre_of μ₄]
      simp
    have hL_re := congrArg Complex.re (hrep h.1).2.2.2.2
    rw [hLh, Complex.ofReal_re, Complex.add_re, Complex.sub_re, hI_re, add_zero,
      hre_of μ₁, hre_of μ₂] at hL_re
    simp only [Complex.ofReal_re] at hL_re
    rw [integral_map e.continuous.aemeasurable
        (TauCeti.PointTopology.continuous_eval h).aestronglyMeasurable,
      integral_map e.continuous.aemeasurable
        (TauCeti.PointTopology.continuous_eval h).aestronglyMeasurable]
    exact hL_re
  · intro hL_sa L
    let L_re : selfAdjoint B →ₗ[ℝ] ℝ :=
      { toFun := fun h ↦ (L h.1).re
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun r h ↦ by
          change (L ((r • h : selfAdjoint B) : B)).re = r * (L h.1).re
          have hsm : ((r • h : selfAdjoint B) : B) = (r : ℂ) • (h : B) := rfl
          rw [hsm, map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
    let L_im : selfAdjoint B →ₗ[ℝ] ℝ :=
      { toFun := fun h ↦ (L h.1).im
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun r h ↦ by
          change (L ((r • h : selfAdjoint B) : B)).im = r * (L h.1).im
          have hsm : ((r • h : selfAdjoint B) : B) = (r : ℂ) • (h : B) := rfl
          rw [hsm, map_smul, smul_eq_mul, Complex.im_ofReal_mul] }
    obtain ⟨ν₁, ν₂, h1_re⟩ := (isGeneralMomentFunctional_iff L_re K_sa).mp (hL_sa L_re)
    rw [isSignedRepresentingMeasure_iff] at h1_re
    rcases h1_re with ⟨r1, i1, f1, s1, r2, i2, f2, s2, hrep_re⟩
    obtain ⟨ν₃, ν₄, h1_im⟩ := (isGeneralMomentFunctional_iff L_im K_sa).mp (hL_sa L_im)
    rw [isSignedRepresentingMeasure_iff] at h1_im
    rcases h1_im with ⟨r3, i3, f3, s3, r4, i4, f4, s4, hrep_im⟩
    have : ν₁.Regular := r1
    have : ν₂.Regular := r2
    have : ν₃.Regular := r3
    have : ν₄.Regular := r4
    have hpull_supp : ∀ (ν : Measure (selfAdjoint B →ₐ[ℝ] ℝ)) [ν.Regular],
        ν.support ⊆ K_sa → (ν.map e.symm).support ⊆ K := by
      intro ν _ hs
      have : (ν.map e.symm).Regular := Measure.Regular.map e.symm
      have heq_set : e.symm ⁻¹' Kᶜ = K_saᶜ := by
        ext α
        simp only [mem_compl_iff, mem_preimage, K_sa, mem_image]
        exact not_congr ⟨fun h ↦ ⟨e.symm α, h, e.apply_symm_apply α⟩,
          fun ⟨χ, hχ, hα⟩ ↦ by rwa [← hα, e.symm_apply_apply]⟩
      rw [support_subset_iff_measure_compl_eq_zero hK (ν.map e.symm),
        Measure.map_apply e.symm.continuous.measurable hK.isOpen_compl.measurableSet, heq_set,
        ← support_subset_iff_measure_compl_eq_zero hK_sa ν]
      exact hs
    have hint_sa : ∀ (ν : Measure (selfAdjoint B →ₐ[ℝ] ℝ)) (h : selfAdjoint B),
        Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α h) ν →
        Integrable (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ h.1) (ν.map e.symm) := fun ν h hν ↦ by
      rw [hme_symm.integrable_map_iff]
      have hfn : (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ h.1) ∘ e.symm =
          fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ Complex.ofRealCLM (α h) := by
        ext α
        change e.symm α h.1 = (α h : ℂ)
        have h1 : (e (e.symm α)) h = (e.symm α h.1).re := he_apply _ _
        rw [e.apply_symm_apply] at h1
        rw [starAlgHom_selfAdjoint_eq_re (e.symm α) h, ← h1]
      rw [hfn]
      exact Complex.ofRealCLM.integrable_comp hν
    have hint_x : ∀ (ν : Measure (selfAdjoint B →ₐ[ℝ] ℝ)) (x : B),
        Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α (realPart x)) ν →
        Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α (imaginaryPart x)) ν →
        Integrable (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) (ν.map e.symm) := fun ν x hre_i him_i ↦ by
      have hfn : (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) =
          (fun χ ↦ χ (realPart x : B)) + fun χ ↦ Complex.I * χ (imaginaryPart x : B) := by
        ext χ
        conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
        simp [map_add, map_smul, smul_eq_mul]
      rw [hfn]
      exact (hint_sa ν (realPart x) hre_i).add ((hint_sa ν (imaginaryPart x) him_i).const_mul _)
    have hintegral_x : ∀ (ν : Measure (selfAdjoint B →ₐ[ℝ] ℝ)) (x : B),
        Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α (realPart x)) ν →
        Integrable (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ α (imaginaryPart x)) ν →
        ∫ χ : B →⋆ₐ[ℂ] ℂ, χ x ∂(ν.map e.symm) =
          ((∫ α : selfAdjoint B →ₐ[ℝ] ℝ, α (realPart x) ∂ν : ℝ) : ℂ) +
            Complex.I * ((∫ α : selfAdjoint B →ₐ[ℝ] ℝ, α (imaginaryPart x) ∂ν : ℝ) : ℂ) :=
      fun ν x hre_i him_i ↦ by
        have hfn : (fun χ : B →⋆ₐ[ℂ] ℂ ↦ χ x) =
            (fun χ ↦ χ (realPart x : B)) + fun χ ↦ Complex.I * χ (imaginaryPart x : B) := by
          ext χ
          conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
          simp [map_add, map_smul, smul_eq_mul]
        have hmap_sa : ∀ h : selfAdjoint B,
            ∫ χ : B →⋆ₐ[ℂ] ℂ, χ h.1 ∂(ν.map e.symm) =
              ((∫ α : selfAdjoint B →ₐ[ℝ] ℝ, α h ∂ν : ℝ) : ℂ) := fun h ↦ by
          rw [integral_map e.symm.continuous.aemeasurable
            (hcont_evalB h.1).aestronglyMeasurable]
          have hfn_sa : (fun α : selfAdjoint B →ₐ[ℝ] ℝ ↦ (e.symm α) h.1) =
              fun α ↦ ((α h : ℝ) : ℂ) := by
            ext α
            have h1 : (e (e.symm α)) h = (e.symm α h.1).re := he_apply _ _
            rw [e.apply_symm_apply] at h1
            rw [starAlgHom_selfAdjoint_eq_re (e.symm α) h, ← h1]
          rw [hfn_sa, integral_complex_ofReal]
        rw [hfn, Pi.add_def, integral_add (hint_sa ν (realPart x) hre_i)
          ((hint_sa ν (imaginaryPart x) him_i).const_mul _),
          integral_const_mul, hmap_sa (realPart x), hmap_sa (imaginaryPart x)]
    refine ⟨ν₁.map e.symm, ν₂.map e.symm, ν₃.map e.symm, ν₄.map e.symm,
      Measure.Regular.map e.symm, Measure.InnerRegular.map_of_continuous e.symm.continuous,
      Measure.isFiniteMeasure_map ν₁ e.symm, hpull_supp ν₁ s1,
      Measure.Regular.map e.symm, Measure.InnerRegular.map_of_continuous e.symm.continuous,
      Measure.isFiniteMeasure_map ν₂ e.symm, hpull_supp ν₂ s2,
      Measure.Regular.map e.symm, Measure.InnerRegular.map_of_continuous e.symm.continuous,
      Measure.isFiniteMeasure_map ν₃ e.symm, hpull_supp ν₃ s3,
      Measure.Regular.map e.symm, Measure.InnerRegular.map_of_continuous e.symm.continuous,
      Measure.isFiniteMeasure_map ν₄ e.symm, hpull_supp ν₄ s4, fun x ↦ ?_⟩
    have hre1 := hrep_re (realPart x)
    have hre2 := hrep_re (imaginaryPart x)
    have him1 := hrep_im (realPart x)
    have him2 := hrep_im (imaginaryPart x)
    refine ⟨hint_x ν₁ x hre1.1 hre2.1, hint_x ν₂ x hre1.2.1 hre2.2.1,
      hint_x ν₃ x him1.1 him2.1, hint_x ν₄ x him1.2.1 him2.2.1, ?_⟩
    rw [hintegral_x ν₁ x hre1.1 hre2.1, hintegral_x ν₂ x hre1.2.1 hre2.2.1,
      hintegral_x ν₃ x him1.1 him2.1, hintegral_x ν₄ x him1.2.1 him2.2.1]
    have hLx : L x =
        ((L_re (realPart x) : ℂ) + Complex.I * (L_im (realPart x) : ℂ)) +
          Complex.I * ((L_re (imaginaryPart x) : ℂ) +
            Complex.I * (L_im (imaginaryPart x) : ℂ)) := by
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart x]
      rw [map_add, map_smul, smul_eq_mul]
      have h1 : L (realPart x : B) =
          (L_re (realPart x) : ℂ) + Complex.I * (L_im (realPart x) : ℂ) := by
        apply Complex.ext <;> simp [L_re, L_im]
      have h2 : L (imaginaryPart x : B) =
          (L_re (imaginaryPart x) : ℂ) + Complex.I * (L_im (imaginaryPart x) : ℂ) := by
        apply Complex.ext <;> simp [L_re, L_im]
      rw [h1, h2]
    rw [hLx, hre1.2.2, hre2.2.2, him1.2.2, him2.2.2]
    push_cast
    ring

end ComplexStarRemark

end Papers.arxiv_2405_08899
