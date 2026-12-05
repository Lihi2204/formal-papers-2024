module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.RPYMobility.Convolution

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive-Definiteness of the Grand Rotne--Prager--Yamakawa Mobility Matrix

This module proves unconditional positive-semidefiniteness and strict positive-definiteness (for
pairwise-distinct blob centers) of the grand Rotne--Prager--Yamakawa (RPY) mobility matrix in
Section 3.1 of Maxian and Donev (`arXiv:2408.15913v2`) under standard Lean axioms, using the $L^2$
convolution square-root identity and jump-discontinuity detection across blob spheres.

## Main declarations

- `posSemidef_grandRPYMatrix`: unconditional positive-semidefiniteness of `grandRPYMatrix μ a x`
  for `0 < μ` and `0 < a` (including overlapping or coinciding blobs).
- `posDef_grandRPYMatrix`: strict positive-definiteness of `grandRPYMatrix μ a x` for `0 < μ`,
  `0 < a`, and pairwise-distinct blob centers `Function.Injective x`.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v2`),
Section 3.1 (`\label{sec:Mob}`, `\eqref{eq:MbttRPY}`, lines 418--429).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped Kronecker MatrixOrder InnerProductSpace RealInnerProductSpace Topology Finset ENNReal

namespace Papers.arxiv_2408_15913

private lemma norm_sq_euc3 (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]


private lemma dotProduct_toLp (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := by
  rw [PiLp.inner_apply]; dsimp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma dotProduct_eq_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫_ℝ :=
  dotProduct_toLp u.ofLp v.ofLp


private lemma cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i
  match i with
  | 0 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero]; ring
  | 1 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  | 2 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private def e2Vec : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]


private lemma continuousAt_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))


private lemma HKernel_sum_sq_expand {ι : Type*} [Fintype ι] (μ a : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 3)) (F : ι × Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))) ⬝ᵥ
        (∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))) =
      ∑ p : ι, ∑ q : ι,
        (HKernel μ a (z - x p) *ᵥ (fun i ↦ F (p, i))) ⬝ᵥ
          (HKernel μ a (z - x q) *ᵥ (fun j ↦ F (q, j))) := by
  simp_rw [sum_dotProduct, dotProduct_sum]

private lemma integrable_HKernel_sum_sq {ι : Type*} [Fintype ι] {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (x : ι → EuclideanSpace ℝ (Fin 3)) (F : ι × Fin 3 → ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))) ⬝ᵥ
        (∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i)))) volume := by
  simp_rw [HKernel_sum_sq_expand]
  exact integrable_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦
      integrable_HKernel_mulVec_dotProduct hμ ha (x p) (x q) _ _

private lemma integral_HKernel_sum_eq_quadratic {ι : Type*} [Fintype ι] {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (x : ι → EuclideanSpace ℝ (Fin 3)) (F : ι × Fin 3 → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
        (∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))) ⬝ᵥ
          (∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))) =
      star F ⬝ᵥ (grandRPYMatrix μ a x *ᵥ F) := by
  simp_rw [HKernel_sum_sq_expand]
  rw [integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦
      integrable_HKernel_mulVec_dotProduct hμ ha (x p) (x q) _ _]
  simp_rw [integral_finsetSum _ fun q _ ↦
    integrable_HKernel_mulVec_dotProduct hμ ha (x _) (x q) _ _,
    integral_HKernel_mulVec_dotProduct_eq_rpyTensor hμ ha]
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, grandRPYMatrix_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]

/-- Unconditional positive-semidefiniteness of `grandRPYMatrix μ a x` for `0 < μ` and `0 < a`
(even when blobs coincide or overlap). -/
theorem posSemidef_grandRPYMatrix {ι : Type*} [Finite ι] {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (x : ι → EuclideanSpace ℝ (Fin 3)) :
    (grandRPYMatrix μ a x).PosSemidef := by
  cases nonempty_fintype ι
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [isHermitian_iff_isSymm]; exact isSymm_grandRPYMatrix μ a x, fun F ↦ ?_⟩
  rw [← integral_HKernel_sum_eq_quadratic hμ ha x F]
  exact integral_nonneg fun z ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma exists_orth_unit_avoiding_spheres {ι : Type*} [Finite ι] {a : ℝ}
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective x) (p₀ : ι)
    {F₀ : EuclideanSpace ℝ (Fin 3)} (hF₀_ne : F₀ ≠ 0) :
    ∃ w₀ : EuclideanSpace ℝ (Fin 3), ‖w₀‖ = 1 ∧ ⟪w₀, F₀⟫_ℝ = 0 ∧
      ∀ q : ι, q ≠ p₀ → ‖(x p₀ - x q) + a • w₀‖ ≠ a := by
  classical
  cases nonempty_fintype ι
  let u₀ : EuclideanSpace ℝ (Fin 3) := ‖F₀‖⁻¹ • F₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hF₀_ne)]
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_e3 hu₀
  let v₁ : EuclideanSpace ℝ (Fin 3) := Q !₂[1, 0, 0]
  let v₂ : EuclideanSpace ℝ (Fin 3) := Q !₂[0, 1, 0]
  have hv₁ : ‖v₁‖ = 1 := by
    rw [Q.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp
  have hv₂ : ‖v₂‖ = 1 := by
    rw [Q.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp
  have hv₁₂ : ⟪v₁, v₂⟫_ℝ = 0 := by
    dsimp only [v₁, v₂]; rw [Q.inner_map_map, PiLp.inner_apply]; simp [Fin.sum_univ_three]
  have hv₂₁ : ⟪v₂, v₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv₁₂
  have hv₁F : ⟪v₁, F₀⟫_ℝ = 0 := by
    have hF₀_eq : F₀ = ‖F₀‖ • Q e2Vec := by
      dsimp only [e2Vec]
      rw [hQ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hF₀_ne), one_smul]
    rw [hF₀_eq, inner_smul_right]; dsimp only [v₁]
    rw [Q.inner_map_map, PiLp.inner_apply]; simp [e2Vec, Fin.sum_univ_three]
  have hv₂F : ⟪v₂, F₀⟫_ℝ = 0 := by
    have hF₀_eq : F₀ = ‖F₀‖ • Q e2Vec := by
      dsimp only [e2Vec]
      rw [hQ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hF₀_ne), one_smul]
    rw [hF₀_eq, inner_smul_right]; dsimp only [v₂]
    rw [Q.inner_map_map, PiLp.inner_apply]; simp [e2Vec, Fin.sum_univ_three]
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ Real.cos t • v₁ + Real.sin t • v₂
  have hw_norm : ∀ t, ‖w t‖ = 1 := fun t ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    dsimp only [w]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hv₁, hv₂, hv₁₂, hv₂₁]
    have := Real.cos_sq_add_sin_sq t; nlinarith
  have hw_orth : ∀ t, ⟪w t, F₀⟫_ℝ = 0 := fun t ↦ by
    dsimp only [w]; rw [inner_add_left, inner_smul_left, inner_smul_left, hv₁F, hv₂F]; simp
  have hfin_quad : ∀ a₂ a₁ a₀ : ℝ, (a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0) →
      Set.Finite {u : ℝ | a₂ * u ^ 2 + a₁ * u + a₀ = 0} := fun a₂ a₁ a₀ hne ↦ by
    by_cases ha₂ : a₂ = 0
    · subst ha₂
      by_cases ha₁ : a₁ = 0
      · subst ha₁; have ha₀ : a₀ ≠ 0 := by simpa using hne
        simp [ha₀]
      · refine (Set.finite_singleton (-a₀ / a₁)).subset fun u hu ↦ ?_
        rw [Set.mem_ofPred_eq, zero_mul, zero_add] at hu
        rw [Set.mem_singleton_iff]; field_simp; linarith
    · refine ((Set.finite_singleton ((-a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₂ * a₀)) / (2 * a₂))).union
          (Set.finite_singleton ((-a₁ - Real.sqrt (a₁ ^ 2 - 4 * a₂ * a₀)) / (2 * a₂)))).subset
          fun u hu ↦ ?_
      rw [Set.mem_ofPred_eq] at hu
      have hsq : (2 * a₂ * u + a₁) ^ 2 = a₁ ^ 2 - 4 * a₂ * a₀ := by
        calc (2 * a₂ * u + a₁) ^ 2 =
              4 * a₂ * (a₂ * u ^ 2 + a₁ * u + a₀) + (a₁ ^ 2 - 4 * a₂ * a₀) := by ring
          _ = a₁ ^ 2 - 4 * a₂ * a₀ := by rw [hu, mul_zero, zero_add]
      have hpm : 2 * a₂ * u + a₁ = Real.sqrt (a₁ ^ 2 - 4 * a₂ * a₀) ∨
          2 * a₂ * u + a₁ = -Real.sqrt (a₁ ^ 2 - 4 * a₂ * a₀) := by
        rw [← sq_eq_sq_iff_eq_or_eq_neg, hsq, Real.sq_sqrt (hsq ▸ sq_nonneg _)]
      rcases hpm with h | h
      · left; rw [Set.mem_singleton_iff]; field_simp; linarith
      · right; rw [Set.mem_singleton_iff]; field_simp; linarith
  have hbad_fin : Set.Finite (⋃ q ∈ Finset.univ.filter (· ≠ p₀),
      ({t : ℝ | ‖(x p₀ - x q) + a • w t‖ = a} ∩ Set.Ioo 0 1)) := by
    refine (Finset.finite_toSet _).biUnion fun q hq ↦ ?_
    have hqp : q ≠ p₀ := (Finset.mem_filter.mp hq).2
    let d := x p₀ - x q
    have hd : d ≠ 0 := sub_ne_zero.mpr (fun h ↦ hqp (hinj h.symm))
    let A : ℝ := ‖d‖ ^ 2
    let B : ℝ := 2 * a * ⟪d, v₁⟫_ℝ
    let C : ℝ := 2 * a * ⟪d, v₂⟫_ℝ
    have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hd)
    let S := {t : ℝ | A + B * Real.cos t + C * Real.sin t = 0} ∩ Set.Ioo 0 1
    have hS_fin : S.Finite := by
      have hinj_tan : Set.InjOn (fun t : ℝ ↦ Real.tan (t / 2)) S := by
        intro t₁ ht₁ t₂ ht₂ htan
        have h1a : -(Real.pi / 2) < t₁ / 2 := by linarith [ht₁.2.1, Real.pi_pos]
        have h1b : t₁ / 2 < Real.pi / 2 := by linarith [ht₁.2.2, Real.two_le_pi]
        have h2a : -(Real.pi / 2) < t₂ / 2 := by linarith [ht₂.2.1, Real.pi_pos]
        have h2b : t₂ / 2 < Real.pi / 2 := by linarith [ht₂.2.2, Real.two_le_pi]
        linarith [Real.tan_inj_of_lt_of_lt_pi_div_two h1a h1b h2a h2b htan]
      have himg : (fun t : ℝ ↦ Real.tan (t / 2)) '' S ⊆
          {u : ℝ | (A - B) * u ^ 2 + 2 * C * u + (A + B) = 0} := by
        rintro u ⟨t, ht, rfl⟩
        have hcos_pos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [ht.2.1, Real.pi_pos], by linarith [ht.2.2, Real.two_le_pi]⟩
        have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
          have := Real.sin_two_mul (t / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
        have hcos : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
          have := Real.cos_two_mul' (t / 2); rwa [mul_div_cancel₀ _ two_ne_zero] at this
        have hcs : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        have heq : A + B * (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) +
            C * (2 * Real.sin (t / 2) * Real.cos (t / 2)) = 0 := by
          have hht : A + B * Real.cos t + C * Real.sin t = 0 := ht.1
          rwa [hsin, hcos] at hht
        dsimp only
        rw [Set.mem_ofPred_eq, Real.tan_eq_sin_div_cos]; field_simp
        nlinarith [hcs, heq]
      have hnz : A - B ≠ 0 ∨ 2 * C ≠ 0 ∨ A + B ≠ 0 := by
        by_contra h; push Not at h; linarith
      exact ((hfin_quad _ _ _ hnz).subset himg).of_finite_image hinj_tan
    refine hS_fin.subset fun t ht ↦ ⟨?_, ht.2⟩
    have hsq : ‖d + a • w t‖ ^ 2 = a ^ 2 := by rw [ht.1]
    rw [← real_inner_self_eq_norm_sq] at hsq
    have h1 : ⟪d + a • w t, d + a • w t⟫_ℝ = A + B * Real.cos t + C * Real.sin t + a ^ 2 := by
      have hv : ‖w t‖ ^ 2 = 1 := by rw [hw_norm t, one_pow]
      have hinner_add : ⟪d, w t⟫_ℝ = Real.cos t * ⟪d, v₁⟫_ℝ + Real.sin t * ⟪d, v₂⟫_ℝ := by
        dsimp only [w]; rw [inner_add_right, inner_smul_right, inner_smul_right]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hv]
      rw [← real_inner_comm (w t) d, hinner_add]; dsimp only [A, B, C]; ring
    change A + B * Real.cos t + C * Real.sin t = 0; linarith
  have hdiff : (Set.Ioo (0 : ℝ) 1 \
      ⋃ q ∈ Finset.univ.filter (· ≠ p₀),
        ({t : ℝ | ‖(x p₀ - x q) + a • w t‖ = a} ∩ Set.Ioo 0 1)).Nonempty :=
    ((Set.Ioo_infinite zero_lt_one).sdiff hbad_fin).nonempty
  obtain ⟨t, ht1, ht2⟩ := hdiff
  refine ⟨w t, hw_norm t, hw_orth t, fun q hqp hqeq ↦ ht2 (Set.mem_iUnion₂.mpr ?_)⟩
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩, hqeq, ht1⟩

private lemma HKernel_sum_eq_zero_of_ae_zero {ι : Type*} [Fintype ι] {μ a : ℝ} (ha : 0 ≤ a)
    (x : ι → EuclideanSpace ℝ (Fin 3)) (F : ι → Fin 3 → ℝ)
    (hu_ae : ∀ᵐ z ∂volume,
      (∑ q : ι, HKernel μ a (z - x q) *ᵥ F q) ⬝ᵥ (∑ q : ι, HKernel μ a (z - x q) *ᵥ F q) = 0)
    (z : EuclideanSpace ℝ (Fin 3)) (hz : ∀ q : ι, ‖z - x q‖ ≠ a) :
    (∑ q : ι, HKernel μ a (z - x q) *ᵥ F q) = 0 := by
  let u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun y ↦ ∑ q : ι, HKernel μ a (y - x q) *ᵥ F q
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ q : ι, ‖y - x q‖ ≠ a}
  have hS_open : IsOpen S := by
    have heq : S = ⋂ q : ι, {y : EuclideanSpace ℝ (Fin 3) | ‖y - x q‖ ≠ a} := by ext y; simp [S]
    rw [heq]; refine isOpen_iInter_of_finite fun q ↦ ?_
    exact isOpen_ne.preimage (continuous_norm.comp (continuous_id.sub continuous_const))
  change u z = 0
  by_contra hnz
  have hpos : u z ⬝ᵥ u z ≠ 0 := fun h ↦ hnz (by
    ext i; have hle := Finset.single_le_sum (f := fun j ↦ u z j * u z j)
      (fun j _ ↦ mul_self_nonneg (u z j)) (Finset.mem_univ i)
    rw [← dotProduct, h] at hle; exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _)))
  have hcont : ContinuousAt (fun y ↦ u y ⬝ᵥ u y) z := by
    have hu_c : ContinuousAt u z := by
      refine continuousAt_pi.mpr fun i ↦ ?_
      simp only [u, Finset.sum_apply]
      exact continuousAt_sum Finset.univ
        (f := fun q y ↦ (HKernel μ a (y - x q) *ᵥ F q) i) fun q _ ↦
          continuousAt_pi.mp
            (continuousAt_HKernel_mulVec_of_norm_ne (μ := μ) ha (x q) (F q) (hz q)) i
    exact continuousAt_sum Finset.univ fun i _ ↦
      (continuousAt_pi.mp hu_c i).mul (continuousAt_pi.mp hu_c i)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open z hz
  obtain ⟨r', hr', hne_ball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hpos)
  let ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have hsub_ae : Metric.ball z ρ ⊆ {y | u y ⬝ᵥ u y ≠ 0} := fun y hy ↦
    hne_ball (Metric.ball_subset_ball (min_le_right _ _) hy)
  have hmeas0 : volume (Metric.ball z ρ) = 0 :=
    measure_mono_null hsub_ae (ae_iff.mp hu_ae)
  exact (Metric.measure_ball_pos volume z hρ).ne' hmeas0


/-- Strict positive-definiteness of `grandRPYMatrix μ a x` whenever `0 < μ`, `0 < a`, and
blob centers `x : ι → EuclideanSpace ℝ (Fin 3)` are pairwise distinct (`Function.Injective x`). -/
theorem posDef_grandRPYMatrix {ι : Type*} [Finite ι] {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    {x : ι → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective x) :
    (grandRPYMatrix μ a x).PosDef := by
  classical
  cases nonempty_fintype ι
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [isHermitian_iff_isSymm]; exact isSymm_grandRPYMatrix μ a x, fun F hF ↦ ?_⟩
  have hpsd := posSemidef_grandRPYMatrix hμ ha x
  have hle : 0 ≤ star F ⬝ᵥ (grandRPYMatrix μ a x *ᵥ F) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg F
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  have hne : ∃ p₀ : ι, (fun i ↦ F (p₀, i)) ≠ 0 := by
    by_contra h; push Not at h; apply hF; ext ⟨p, i⟩; exact congrFun (h p) i
  obtain ⟨p₀, hF₀⟩ := hne
  let F₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ F (p₀, i))
  have hF₀_ne : F₀ ≠ 0 := fun h ↦ hF₀ (by ext i; exact congrArg (· i) h)
  obtain ⟨w₀, hw_norm, hw_orth, hwt_ne⟩ := exists_orth_unit_avoiding_spheres (a := a) hinj p₀ hF₀_ne
  let z₀ := x p₀ + a • w₀
  let u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun z ↦
    ∑ q : ι, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))
  have hu_ae : ∀ᵐ z ∂volume, u z ⬝ᵥ u z = 0 := by
    have hu_int : Integrable (fun z ↦ u z ⬝ᵥ u z) volume :=
      integrable_HKernel_sum_sq hμ ha x F
    have hid : ∫ z, u z ⬝ᵥ u z = 0 :=
      (integral_HKernel_sum_eq_quadratic hμ ha x F).trans hzero.symm
    exact (integral_eq_zero_iff_of_nonneg (fun z ↦ Finset.sum_nonneg fun i _ ↦
      mul_self_nonneg (u z i)) hu_int).mp hid
  have hu_S : ∀ z, (∀ q : ι, ‖z - x q‖ ≠ a) → u z = 0 :=
    HKernel_sum_eq_zero_of_ae_zero ha.le x (fun q i ↦ F (q, i)) hu_ae
  have hnbhd : ∃ δ > 0, δ ≤ a / 2 ∧ ∀ q ≠ p₀, ∀ s ∈ Set.Ioo (-δ) δ, ‖z₀ + s • w₀ - x q‖ ≠ a := by
    let U : Set ℝ := ⋂ q ∈ Finset.univ.filter (· ≠ p₀), {s : ℝ | ‖z₀ + s • w₀ - x q‖ ≠ a}
    have hU_open : IsOpen U :=
      isOpen_biInter_finset fun q _ ↦ isOpen_ne.preimage
        (continuous_norm.comp ((continuous_const.add (continuous_id.smul continuous_const)).sub
          continuous_const))
    have h0_mem : (0 : ℝ) ∈ U := by
      refine Set.mem_iInter₂.mpr fun q hq ↦ ?_
      have hqp : q ≠ p₀ := (Finset.mem_filter.mp hq).2
      simpa [z₀, add_sub_right_comm] using hwt_ne q hqp
    obtain ⟨δ', hδ', hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
    let δ := min δ' (a / 2)
    refine ⟨δ, lt_min hδ' (by positivity), min_le_right _ _, fun q hqp s hs ↦ ?_⟩
    have hs_ball : s ∈ Metric.ball (0 : ℝ) δ' := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1, min_le_left δ' (a / 2)], by linarith [hs.2, min_le_left δ' (a / 2)]⟩
    exact Set.mem_iInter₂.mp (hball hs_ball) q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩)
  obtain ⟨δ, hδ, hδa, hδ_ne⟩ := hnbhd
  let sseq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hs_pos : ∀ n, 0 < sseq n := fun n ↦ div_pos hδ (by positivity)
  have hs_lt : ∀ n, sseq n < δ := fun n ↦ div_lt_self hδ (by linarith)
  have hz_in_S : ∀ n q, ‖z₀ - sseq n • w₀ - x q‖ ≠ a := fun n q ↦ by
    by_cases hqp : q = p₀
    · subst hqp
      have : z₀ - sseq n • w₀ - x q = (a - sseq n) • w₀ := by dsimp only [z₀]; module
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith [hs_lt n])]
      linarith [hs_pos n]
    · rw [show z₀ - sseq n • w₀ - x q = z₀ + (-sseq n) • w₀ - x q by module]
      exact hδ_ne q hqp _ ⟨by linarith [hs_lt n], by linarith [hs_pos n]⟩
  have hz_out_S : ∀ n q, ‖z₀ + sseq n • w₀ - x q‖ ≠ a := fun n q ↦ by
    by_cases hqp : q = p₀
    · subst hqp
      have : z₀ + sseq n • w₀ - x q = (a + sseq n) • w₀ := by dsimp only [z₀]; module
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith [hs_pos n])]
      linarith [hs_pos n]
    · exact hδ_ne q hqp _ ⟨by linarith [hs_pos n], by linarith [hs_lt n]⟩
  let u_rest : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun z ↦
    ∑ q ∈ Finset.univ.erase p₀, HKernel μ a (z - x q) *ᵥ (fun i ↦ F (q, i))
  have hu_split : ∀ z, u z = HKernel μ a (z - x p₀) *ᵥ F₀.ofLp + u_rest z := fun z ↦ by
    dsimp only [u, u_rest, F₀]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
  have hs_lim : Filter.Tendsto sseq Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hz_in_lim : Filter.Tendsto (fun n ↦ z₀ - sseq n • w₀) Filter.atTop (𝓝 z₀) := by
    simpa using (tendsto_const_nhds (x := z₀)).sub (hs_lim.smul_const w₀)
  have hz_out_lim : Filter.Tendsto (fun n ↦ z₀ + sseq n • w₀) Filter.atTop (𝓝 z₀) := by
    simpa using (tendsto_const_nhds (x := z₀)).add (hs_lim.smul_const w₀)
  have hu_rest_cont : ContinuousAt u_rest z₀ := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    simp only [u_rest, Finset.sum_apply]
    exact continuousAt_sum (Finset.univ.erase p₀)
      (f := fun q z ↦ (HKernel μ a (z - x q) *ᵥ (fun j ↦ F (q, j))) i) fun q hq ↦
        continuousAt_pi.mp (continuousAt_HKernel_mulVec_of_norm_ne (μ := μ) ha.le (x q) _
          (by simpa [z₀, add_sub_right_comm] using hwt_ne q (Finset.mem_erase.mp hq).1)) i
  have hrest_diff_lim : Filter.Tendsto
      (fun n ↦ u_rest (z₀ + sseq n • w₀) - u_rest (z₀ - sseq n • w₀)) Filter.atTop (𝓝 0) := by
    simpa using (hu_rest_cont.tendsto.comp hz_out_lim).sub (hu_rest_cont.tendsto.comp hz_in_lim)
  have hp0_in_zero : ∀ n, HKernel μ a ((z₀ - sseq n • w₀) - x p₀) *ᵥ F₀.ofLp = 0 := fun n ↦ by
    have hnorm : ‖(z₀ - sseq n • w₀) - x p₀‖ ≤ a := by
      have : z₀ - sseq n • w₀ - x p₀ = (a - sseq n) • w₀ := by dsimp only [z₀]; module
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith [hs_lt n])]
      linarith [hs_pos n]
    simp [HKernel_mulVec, gKernel_def, hnorm]
  have hp0_out_eq : ∀ n, HKernel μ a ((z₀ + sseq n • w₀) - x p₀) *ᵥ F₀.ofLp =
      -(1 / (4 * Real.pi * (a + sseq n) ^ 2 * Real.sqrt μ)) • (w₀.ofLp ⨯₃ F₀.ofLp) := fun n ↦ by
    have hvec : z₀ + sseq n • w₀ - x p₀ = (a + sseq n) • w₀ := by dsimp only [z₀]; module
    have hnorm : ‖z₀ + sseq n • w₀ - x p₀‖ = a + sseq n := by
      rw [hvec, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith [hs_pos n])]
    have hgt : ¬ (‖z₀ + sseq n • w₀ - x p₀‖ ≤ a) := by rw [hnorm]; linarith [hs_pos n]
    rw [HKernel_mulVec, gKernel_def, ite_eq_right (fun h ↦ absurd h hgt), hnorm, hvec,
      WithLp.ofLp_smul, cross_smul_left, cross_smul_left, smul_smul, smul_smul]
    congr 1; have : a + sseq n ≠ 0 := by linarith [hs_pos n]
    field_simp
  have hlim1 : Filter.Tendsto
      (fun n ↦ HKernel μ a ((z₀ + sseq n • w₀) - x p₀) *ᵥ F₀.ofLp) Filter.atTop (𝓝 0) := by
    have heq : ∀ n, HKernel μ a ((z₀ + sseq n • w₀) - x p₀) *ᵥ F₀.ofLp =
        -(u_rest (z₀ + sseq n • w₀) - u_rest (z₀ - sseq n • w₀)) := fun n ↦ by
      have h1 := hu_S _ (hz_out_S n)
      have h2 := hu_S _ (hz_in_S n)
      rw [hu_split] at h1 h2; rw [hp0_in_zero n, zero_add] at h2
      ext i; have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at hi1 hi2 ⊢; linarith
    simp_rw [heq]; simpa using hrest_diff_lim.neg
  have hlim2 : Filter.Tendsto
      (fun n ↦ HKernel μ a ((z₀ + sseq n • w₀) - x p₀) *ᵥ F₀.ofLp) Filter.atTop
      (𝓝 (-(1 / (4 * Real.pi * a ^ 2 * Real.sqrt μ)) • (w₀.ofLp ⨯₃ F₀.ofLp))) := by
    simp_rw [hp0_out_eq]
    have hden : Filter.Tendsto (fun n ↦ 4 * Real.pi * (a + sseq n) ^ 2 * Real.sqrt μ)
        Filter.atTop (𝓝 (4 * Real.pi * a ^ 2 * Real.sqrt μ)) := by
      have hadd : Filter.Tendsto (fun n ↦ (a + sseq n) ^ 2) Filter.atTop (𝓝 (a ^ 2)) := by
        simpa using ((tendsto_const_nhds (x := a)).add hs_lim).pow 2
      exact (((tendsto_const_nhds (x := 4 * Real.pi)).mul hadd).mul tendsto_const_nhds)
    have hc : Filter.Tendsto (fun n ↦ -(1 / (4 * Real.pi * (a + sseq n) ^ 2 * Real.sqrt μ)))
        Filter.atTop (𝓝 (-(1 / (4 * Real.pi * a ^ 2 * Real.sqrt μ)))) :=
      (tendsto_const_nhds.div hden (by positivity)).neg
    exact hc.smul_const _
  have hcross0 : w₀.ofLp ⨯₃ F₀.ofLp = 0 := by
    have heq := tendsto_nhds_unique hlim1 hlim2
    have hc0 : -(1 / (4 * Real.pi * a ^ 2 * Real.sqrt μ)) ≠ 0 := by
      rw [neg_ne_zero]; positivity
    exact (smul_eq_zero.mp heq.symm).resolve_left hc0
  have hsq_cross : (w₀.ofLp ⨯₃ F₀.ofLp) ⬝ᵥ (w₀.ofLp ⨯₃ F₀.ofLp) = ‖F₀‖ ^ 2 := by
    rw [cross_dot_cross, dotProduct_eq_inner, dotProduct_eq_inner, dotProduct_eq_inner,
      dotProduct_eq_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hw_norm, one_pow, one_mul, real_inner_comm w₀ F₀, hw_orth]; ring
  rw [hcross0, dotProduct_zero] at hsq_cross
  exact hF₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_cross.symm))


end Papers.arxiv_2408_15913
