module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04011.SphericalDesignBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Odd-Size `23`-Point Obstruction on `S^9`

Formalization of the nonexistence of a $23$-point spherical $3$-design on $S^9$
supporting Example 2 (`main.tex:70, 587`) of Béla Bajnok, *"The spanning number and the
independence number of a subset of an abelian group"* (`arXiv:2406.04011v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2406.04011».no_three_design_s9_twenty_three`: no $23$-point indexed spherical
  $3$-design exists on $S^9$, proved via cubic linear-programming polynomials and degree parity.
* `Papers.«arxiv-2406.04011».no_three_designSet_s9_twenty_three`: set-based counterpart.

## Source correspondence

* Section 1 Example 2 (`main.tex:70`) and Section 4 (`main.tex:587`):
  `no_three_design_s9_twenty_three`, `no_three_designSet_s9_twenty_three`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2406_04011

private lemma sphere_neg_integral_odd_9 {g : Quadrature.UnitSphere 9 → ℝ}
    (hg_cont : Continuous g)
    (hg_neg : ∀ y : Quadrature.UnitSphere 9,
      g ⟨-(y : EuclideanSpace ℝ (Fin 10)),
        mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩ = -g y) :
    ∫ y, g y ∂(Quadrature.sphereProbMeasure 9) = 0 := by
  let negS : Quadrature.UnitSphere 9 → Quadrature.UnitSphere 9 := fun y ↦
    ⟨-(y : EuclideanSpace ℝ (Fin 10)),
      mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩
  have hmap : (Quadrature.sphereProbMeasure 9).map negS = Quadrature.sphereProbMeasure 9 := by
    rw [Quadrature.sphereProbMeasure_def]
    exact (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 10))).map_uniformSphereMeasure
  have hmeas : AEMeasurable negS (Quadrature.sphereProbMeasure 9) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
  have hint : Integrable g ((Quadrature.sphereProbMeasure 9).map negS) := by
    rw [hmap]; exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ y, g y ∂(Quadrature.sphereProbMeasure 9) =
      ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure 9) := by
    have hm := integral_map hmeas hint.aestronglyMeasurable; rwa [hmap] at hm
  have hneg : ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure 9) =
      -∫ y, g y ∂(Quadrature.sphereProbMeasure 9) := by
    dsimp only [negS]; simp_rw [hg_neg, integral_neg]
  linarith

private def innerLinear9 (u : Quadrature.UnitSphere 9) : MvPolynomial (Fin 10) ℝ :=
  ∑ r : Fin 10, C ((u : EuclideanSpace ℝ (Fin 10)) r) * X r

private lemma totalDegree_innerLinear9 (u : Quadrature.UnitSphere 9) :
    (innerLinear9 u).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun r _ ↦ ?_
  calc
    (C ((u : EuclideanSpace ℝ (Fin 10)) r) * X r).totalDegree
        ≤ (C ((u : EuclideanSpace ℝ (Fin 10)) r)).totalDegree +
          (X r : MvPolynomial (Fin 10) ℝ).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + 1 := by simp [totalDegree_C, totalDegree_X]
    _ = 1 := rfl

private lemma sphereEval_innerLinear9 (u y : Quadrature.UnitSphere 9) :
    sphereEval (innerLinear9 u) y =
      ⟪(u : EuclideanSpace ℝ (Fin 10)), (y : EuclideanSpace ℝ (Fin 10))⟫ := by
  dsimp only [innerLinear9]
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  simp_rw [map_mul, ContinuousMap.coe_mul, Pi.mul_apply, sphereEval_apply, eval_C, eval_X]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]

private lemma sum_inner_moments_23 {x : Fin 23 → Quadrature.UnitSphere 9}
    (hx : Quadrature.IsSphericalDesign 9 3 x) (y₁ y₂ : Quadrature.UnitSphere 9) :
    (∑ k : Fin 23, ⟪(y₁ : EuclideanSpace ℝ (Fin 10)),
        (x k : EuclideanSpace ℝ (Fin 10))⟫ = 0) ∧
      (∑ k : Fin 23, ⟪(y₁ : EuclideanSpace ℝ (Fin 10)),
        (x k : EuclideanSpace ℝ (Fin 10))⟫ ^ 2 = (23 : ℝ) / 10) ∧
      (∑ k : Fin 23, ⟪(y₁ : EuclideanSpace ℝ (Fin 10)),
        (x k : EuclideanSpace ℝ (Fin 10))⟫ ^ 3 = 0) ∧
      (∑ k : Fin 23, ⟪(y₁ : EuclideanSpace ℝ (Fin 10)),
          (x k : EuclideanSpace ℝ (Fin 10))⟫ *
        ⟪(y₂ : EuclideanSpace ℝ (Fin 10)), (x k : EuclideanSpace ℝ (Fin 10))⟫ ^ 2 = 0) := by
  let E := EuclideanSpace ℝ (Fin 10)
  let L₁ := innerLinear9 y₁
  let L₂ := innerLinear9 y₂
  have hL1 : L₁.totalDegree ≤ 1 := totalDegree_innerLinear9 y₁
  have hL2 : L₂.totalDegree ≤ 1 := totalDegree_innerLinear9 y₂
  have hsum_eq (Q : MvPolynomial (Fin 10) ℝ) (hQ : Q.totalDegree ≤ 3) :
      ∑ k : Fin 23, sphereEval Q (x k) =
        (23 : ℝ) * ∫ z, sphereEval Q z ∂(Quadrature.sphereProbMeasure 9) := by
    have hmul := congrArg ((23 : ℝ) * ·) ((Quadrature.isSphericalDesign_iff 9 3 x).mp hx |>.2 Q hQ)
    rw [← mul_assoc, show (23 : ℝ) * ((23 : ℕ) : ℝ)⁻¹ = 1 by norm_num, one_mul] at hmul
    exact hmul.symm
  have h_odd (u v : Quadrature.UnitSphere 9) (m : ℕ) (hm : Odd m) :
      ∫ z : Quadrature.UnitSphere 9,
        ⟪(u : E), (z : E)⟫ * ⟪(v : E), (z : E)⟫ ^ (m - 1)
          ∂(Quadrature.sphereProbMeasure 9) = 0 := by
    have hcont : Continuous (fun z : Quadrature.UnitSphere 9 ↦
        ⟪(u : E), (z : E)⟫ * ⟪(v : E), (z : E)⟫ ^ (m - 1)) :=
      (continuous_const.inner continuous_subtype_val).mul
        ((continuous_const.inner continuous_subtype_val).pow (m - 1))
    refine sphere_neg_integral_odd_9 hcont fun z ↦ ?_
    change ⟪(u : E), -(z : E)⟫ * ⟪(v : E), -(z : E)⟫ ^ (m - 1) =
      -(⟪(u : E), (z : E)⟫ * ⟪(v : E), (z : E)⟫ ^ (m - 1))
    rcases hm with ⟨k, rfl⟩
    rw [show 2 * k + 1 - 1 = 2 * k by omega, inner_neg_right, inner_neg_right, neg_pow,
      pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hsum_eq L₁ (hL1.trans (by omega))
    have hev1 (z : Quadrature.UnitSphere 9) : sphereEval L₁ z = ⟪(y₁ : E), (z : E)⟫ :=
      sphereEval_innerLinear9 y₁ z
    simp_rw [hev1] at h1
    have h0 := h_odd y₁ y₁ 1 odd_one
    simp only [Nat.sub_self, pow_zero, mul_one] at h0
    rw [h1, h0, mul_zero]
  · have h2 := hsum_eq (L₁ ^ 2) ((totalDegree_pow L₁ 2).trans (by omega))
    have hev2 (z : Quadrature.UnitSphere 9) :
        sphereEval (L₁ ^ 2) z = ⟪(y₁ : E), (z : E)⟫ * ⟪(y₁ : E), (z : E)⟫ := by
      rw [map_pow, ContinuousMap.coe_pow, Pi.pow_apply]
      change sphereEval (innerLinear9 y₁) z ^ 2 = _
      rw [sphereEval_innerLinear9 y₁ z, sq]
    simp_rw [hev2, ← sq] at h2
    rw [h2, Quadrature.sphereProbMeasure_def]
    simp_rw [sq, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y₁, one_pow,
      finrank_euclideanSpace_fin]
    norm_num
  · have h3 := hsum_eq (L₁ ^ 3) ((totalDegree_pow L₁ 3).trans (by omega))
    have hev3 (z : Quadrature.UnitSphere 9) :
        sphereEval (L₁ ^ 3) z = ⟪(y₁ : E), (z : E)⟫ * ⟪(y₁ : E), (z : E)⟫ ^ 2 := by
      rw [map_pow, ContinuousMap.coe_pow, Pi.pow_apply]
      change sphereEval (innerLinear9 y₁) z ^ 3 = _
      rw [sphereEval_innerLinear9 y₁ z]; ring
    simp_rw [hev3] at h3
    have hpow3 (k : Fin 23) :
        ⟪(y₁ : E), (x k : E)⟫ ^ 3 = ⟪(y₁ : E), (x k : E)⟫ * ⟪(y₁ : E), (x k : E)⟫ ^ 2 := by ring
    simp_rw [hpow3]
    rw [h3, h_odd y₁ y₁ 3 (by decide), mul_zero]
  · have hdeg : (L₁ * L₂ ^ 2).totalDegree ≤ 3 := (totalDegree_mul _ _).trans <| by
      have := totalDegree_pow L₂ 2; omega
    have hm := hsum_eq (L₁ * L₂ ^ 2) hdeg
    have hevm (z : Quadrature.UnitSphere 9) :
        sphereEval (L₁ * L₂ ^ 2) z = ⟪(y₁ : E), (z : E)⟫ * ⟪(y₂ : E), (z : E)⟫ ^ 2 := by
      rw [map_mul, map_pow, ContinuousMap.coe_mul, ContinuousMap.coe_pow,
        Pi.mul_apply, Pi.pow_apply]
      change sphereEval (innerLinear9 y₁) z * sphereEval (innerLinear9 y₂) z ^ 2 = _
      rw [sphereEval_innerLinear9 y₁ z, sphereEval_innerLinear9 y₂ z]
    simp_rw [hevm] at hm
    rw [hm, h_odd y₁ y₂ 3 (by decide), mul_zero]

private lemma even_sum_card_filter_rel_23 (R : Fin 23 → Fin 23 → Prop) [DecidableRel R]
    (hR_irrefl : ∀ i, ¬ R i i) (hR_symm : ∀ {i j}, R i j → R j i) :
    Even (∑ i : Fin 23, #(Finset.univ.filter (fun j ↦ R i j))) := by
  let Eall := (Finset.univ : Finset (Fin 23 × Fin 23)).filter (fun p ↦ R p.1 p.2)
  let Elt := Eall.filter (fun p ↦ p.1 < p.2)
  let Egt := Eall.filter (fun p ↦ p.2 < p.1)
  have hcard_sum : ∑ i : Fin 23, #(Finset.univ.filter (fun j ↦ R i j)) = #Eall := by
    rw [show ∑ i : Fin 23, #(Finset.univ.filter (fun j ↦ R i j)) =
      #(Finset.univ.sigma fun i : Fin 23 ↦ Finset.univ.filter (fun j ↦ R i j)) by
        simp [Finset.card_sigma]]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        simp [Eall, hp])
      (fun p q _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp ↦ by
        simp only [Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p.1, p.2⟩, by simp [hp], rfl⟩)
  have hE_disj : Disjoint Elt Egt := Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hE_union : Eall = Elt ∪ Egt := by
    ext p
    simp only [Elt, Egt, Eall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl ⟨hp, h⟩
    · exact absurd (h ▸ hp) (hR_irrefl p.1)
    · exact Or.inr ⟨hp, h⟩
  have hswap : #Elt = #Egt := Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      simp only [Elt, Egt, Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hR_symm hp.1, hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun p hp ↦ by
      simp only [Egt, Elt, Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨p.swap, ⟨hR_symm hp.1, hp.2⟩, Prod.swap_swap p⟩)
  rw [hcard_sum, hE_union, Finset.card_union_of_disjoint hE_disj, hswap]; exact ⟨#Egt, by ring⟩

private lemma s9_23_real_bounds {u₁ u₂ w Si Sa : ℝ}
    (hα1 : (39 : ℝ) / 50 ≤ u₁) (hord : u₁ ≤ u₂)
    (hsi : (23 : ℝ) / 10 = 1 ^ 2 + u₁ ^ 2 + u₂ ^ 2 + Si) (hSi_nn : 0 ≤ Si)
    (hw_norm : 0 ≤ 2 + 2 * w - (u₁ + u₂) ^ 2)
    (hsa : (23 : ℝ) / 10 = 1 ^ 2 + u₁ ^ 2 + w ^ 2 + Sa) :
    Si ≤ 52 / 625 ∧ Sa ≤ 6446 / 10000 ∧ (1905 : ℝ) / 10000 ≤ u₁ - u₁ ^ 2 + u₂ * w ^ 2 := by
  have sq_mono {x c : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) : c ^ 2 ≤ x ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x + c)]
  have hu2_ge : (39 / 50 : ℝ) ≤ u₂ := hα1.trans hord
  have hu1_sq_lb : (39 / 50 : ℝ) ^ 2 ≤ u₁ ^ 2 := sq_mono (by norm_num) hα1
  have hu2_sq_lb : (39 / 50 : ℝ) ^ 2 ≤ u₂ ^ 2 := sq_mono (by norm_num) hu2_ge
  have hSi_ub : Si ≤ 52 / 625 := by linarith
  have hu12 : u₁ ^ 2 ≤ u₂ ^ 2 := sq_mono (by linarith) hord
  have hu1_sq_ub : u₁ ^ 2 ≤ 13 / 20 := by linarith
  have hu1_le : u₁ ≤ 81 / 100 := by
    by_contra hgt; rw [not_le] at hgt
    have : (81 / 100 : ℝ) ^ 2 ≤ u₁ ^ 2 := sq_mono (by norm_num) hgt.le
    linarith
  have hu1_diff : (1539 : ℝ) / 10000 ≤ u₁ - u₁ ^ 2 := by
    have hfac : 0 ≤ (81 / 100 - u₁) * (u₁ - 19 / 100) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hsum_sq_lb : (39 / 25 : ℝ) ^ 2 ≤ (u₁ + u₂) ^ 2 :=
    sq_mono (by norm_num) (by linarith)
  have hw_lb : (271 : ℝ) / 1250 ≤ w := by linarith
  have hw_sq_lb : (271 / 1250 : ℝ) ^ 2 ≤ w ^ 2 := sq_mono (by norm_num) hw_lb
  have hSa_ub : Sa ≤ 6446 / 10000 := by linarith
  have hmul_lb : (39 / 50 : ℝ) * (271 / 1250) ^ 2 ≤ u₂ * w ^ 2 := by
    have h1 : (39 / 50 : ℝ) * w ^ 2 ≤ u₂ * w ^ 2 := mul_le_mul_of_nonneg_right hu2_ge (sq_nonneg w)
    have h2 : (39 / 50 : ℝ) * (271 / 1250) ^ 2 ≤ (39 / 50 : ℝ) * w ^ 2 :=
      mul_le_mul_of_nonneg_left hw_sq_lb (by norm_num)
    exact h2.trans h1
  exact ⟨hSi_ub, hSa_ub, by linarith⟩

/-- There is no $23$-point spherical $3$-design on $S^9$. -/
theorem no_three_design_s9_twenty_three :
    ¬ ∃ x : Fin 23 → Quadrature.UnitSphere 9, Quadrature.IsSphericalDesign 9 3 x := by
  classical
  rintro ⟨x, hx⟩
  let E := EuclideanSpace ℝ (Fin 10)
  let α : ℝ := 39 / 50
  let b : ℝ := 4 / 125
  let R : Fin 23 → Fin 23 → Prop := fun i j ↦ i ≠ j ∧ ⟪(x i : E), (x j : E)⟫ ≤ -α
  let deg : Fin 23 → ℕ := fun i ↦ #(Finset.univ.filter fun j ↦ R i j)
  have hdeg_pos (i : Fin 23) : 1 ≤ deg i := by
    by_contra hlt
    have hdeg0 : deg i = 0 := by omega
    have hiso (j : Fin 23) (hji : j ≠ i) : -α ≤ ⟪(x i : E), (x j : E)⟫ := by
      by_contra hlt2; rw [not_le] at hlt2
      have hpos : 0 < deg i := Finset.card_pos.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji.symm, hlt2.le⟩⟩
      omega
    obtain ⟨hlin, hsq, hcub, _⟩ := sum_inner_moments_23 hx (x i) (x i)
    let t : Fin 23 → ℝ := fun j ↦ ⟪(x i : E), (x j : E)⟫
    have hti : t i = 1 := by
      dsimp only [t]; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow]
    have herase (f : ℝ → ℝ) (tot : ℝ) (htot : ∑ j : Fin 23, f (t j) = tot) :
        ∑ j ∈ Finset.univ.erase i, f (t j) = tot - f 1 := by
      have h := Finset.add_sum_erase Finset.univ (fun j ↦ f (t j)) (Finset.mem_univ i)
      rw [hti, htot] at h; linarith
    have h0_erase : ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = 22 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      norm_num
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, (t j + α) * (t j - b) ^ 2 :=
      Finset.sum_nonneg fun j hj ↦
        mul_nonneg (by linarith [hiso j (Finset.mem_erase.mp hj).1]) (sq_nonneg _)
    have hsum_eval : ∑ j ∈ Finset.univ.erase i, (t j + α) * (t j - b) ^ 2 =
        (22 : ℝ) * (α * b ^ 2) - (b ^ 2 - 2 * α * b) +
          ((23 : ℝ) / 10 - 1) * (α - 2 * b) - 1 := by
      simp_rw [show ∀ j : Fin 23, (t j + α) * (t j - b) ^ 2 =
          (α * b ^ 2) * (1 : ℝ) + (b ^ 2 - 2 * α * b) * t j +
            (α - 2 * b) * t j ^ 2 + t j ^ 3 from fun j ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h0_erase, herase (fun u ↦ u) 0 hlin, herase (· ^ 2) _ hsq, herase (· ^ 3) 0 hcub]
      ring
    rw [hsum_eval] at hsum_nonneg
    dsimp only [α, b] at hsum_nonneg
    norm_num at hsum_nonneg
  have hdeg_le (i : Fin 23) : deg i ≤ 1 := by
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_filter] at hj₁ hj₂
    have key (a c : Fin 23) (hia : i ≠ a) (hic : i ≠ c) (hac : a ≠ c)
        (ha_le : (39 : ℝ) / 50 ≤ -⟪(x i : E), (x a : E)⟫)
        (hord : -⟪(x i : E), (x a : E)⟫ ≤ -⟪(x i : E), (x c : E)⟫) : False := by
      let u₁ : ℝ := -⟪(x i : E), (x a : E)⟫
      let u₂ : ℝ := -⟪(x i : E), (x c : E)⟫
      let w : ℝ := ⟪(x a : E), (x c : E)⟫
      let T : Finset (Fin 23) := {i, a, c}
      have hi_nmem : i ∉ ({a, c} : Finset (Fin 23)) := by simp [hia, hic]
      let S : Finset (Fin 23) := Finset.univ \ T
      have hsplit (f : Fin 23 → ℝ) :
          ∑ m : Fin 23, f m = f i + f a + f c + ∑ m ∈ S, f m := by
        have hpart := Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ) (f := f) (Finset.subset_univ T)
        have hT_sum : ∑ m ∈ T, f m = f i + f a + f c := by
          dsimp only [T]; rw [Finset.sum_insert hi_nmem, Finset.sum_pair hac]; ring
        rw [← hpart, hT_sum]; ring
      obtain ⟨_, hsq_i, _, _⟩ := sum_inner_moments_23 hx (x i) (x i)
      obtain ⟨_, hsq_a, _, _⟩ := sum_inner_moments_23 hx (x a) (x a)
      obtain ⟨_, _, _, hmix⟩ := sum_inner_moments_23 hx (x i) (x a)
      have hii : ⟪(x i : E), (x i : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x i), one_pow]
      have haa : ⟪(x a : E), (x a : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x a), one_pow]
      have hcc : ⟪(x c : E), (x c : E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (x c), one_pow]
      let Si : ℝ := ∑ m ∈ S, ⟪(x i : E), (x m : E)⟫ ^ 2
      have hsi : (23 : ℝ) / 10 = 1 ^ 2 + u₁ ^ 2 + u₂ ^ 2 + Si := by
        have hs := hsplit fun m ↦ ⟪(x i : E), (x m : E)⟫ ^ 2
        change ∑ m : Fin 23, ⟪(x i : E), (x m : E)⟫ ^ 2 = _ at hs
        rw [hsq_i, hii, show ⟪(x i : E), (x a : E)⟫ ^ 2 = u₁ ^ 2 by dsimp [u₁]; ring,
          show ⟪(x i : E), (x c : E)⟫ ^ 2 = u₂ ^ 2 by dsimp [u₂]; ring] at hs
        exact hs
      have hSi_nn : 0 ≤ Si := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
      have hw_norm : 0 ≤ 2 + 2 * w - (u₁ + u₂) ^ 2 := by
        have hexp : ‖(x a : E) + (x c : E) + (u₁ + u₂) • (x i : E)‖ ^ 2 =
            2 + 2 * w - (u₁ + u₂) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            haa, hcc, hii]
          have hia' : ⟪(x a : E), (x i : E)⟫ = -u₁ := by
            rw [real_inner_comm]; dsimp [u₁]; ring
          have hic' : ⟪(x c : E), (x i : E)⟫ = -u₂ := by
            rw [real_inner_comm]; dsimp [u₂]; ring
          have hia'' : ⟪(x i : E), (x a : E)⟫ = -u₁ := by dsimp [u₁]; ring
          have hic'' : ⟪(x i : E), (x c : E)⟫ = -u₂ := by dsimp [u₂]; ring
          have hca' : ⟪(x c : E), (x a : E)⟫ = w := by rw [real_inner_comm]
          rw [hia', hic', hia'', hic'', hca']
          dsimp only [w]; ring
        rw [← hexp]; exact sq_nonneg _
      let M : ℝ := ∑ m ∈ S, ⟪(x a : E), (x m : E)⟫ ^ 2
      have hsa : (23 : ℝ) / 10 = 1 ^ 2 + u₁ ^ 2 + w ^ 2 + M := by
        have hs := hsplit fun m ↦ ⟪(x a : E), (x m : E)⟫ ^ 2
        change ∑ m : Fin 23, ⟪(x a : E), (x m : E)⟫ ^ 2 = _ at hs
        rw [hsq_a, haa, show ⟪(x a : E), (x i : E)⟫ ^ 2 = u₁ ^ 2 by
            rw [real_inner_comm]; dsimp [u₁]; ring,
          show ⟪(x a : E), (x c : E)⟫ ^ 2 = w ^ 2 by rfl] at hs
        linarith only [hs]
      obtain ⟨hSi_ub, hM_ub, hLHS_lb⟩ := s9_23_real_bounds ha_le hord hsi hSi_nn hw_norm hsa
      have hm_ub (m : Fin 23) (hm : m ∈ S) : ⟪(x i : E), (x m : E)⟫ ^ 2 ≤ 52 / 625 :=
        (Finset.single_le_sum (fun r _ ↦ sq_nonneg ⟪(x i : E), (x r : E)⟫) hm).trans hSi_ub
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
      have hsm := hsplit fun m ↦ ⟪(x i : E), (x m : E)⟫ * ⟪(x a : E), (x m : E)⟫ ^ 2
      change ∑ m : Fin 23, ⟪(x i : E), (x m : E)⟫ * ⟪(x a : E), (x m : E)⟫ ^ 2 = _ at hsm
      rw [hmix, hii, haa,
        show ⟪(x a : E), (x i : E)⟫ ^ 2 = u₁ ^ 2 by rw [real_inner_comm]; dsimp [u₁]; ring,
        show ⟪(x i : E), (x a : E)⟫ = -u₁ by dsimp [u₁]; ring,
        show ⟪(x i : E), (x c : E)⟫ = -u₂ by dsimp [u₂]; ring] at hsm
      let LHS : ℝ := u₁ - u₁ ^ 2 + u₂ * w ^ 2
      have hLHS_eq : LHS = ∑ m ∈ S, ⟪(x i : E), (x m : E)⟫ * ⟪(x a : E), (x m : E)⟫ ^ 2 := by
        dsimp only [LHS, w]; linarith
      let A : ℝ := ∑ m ∈ S, |⟪(x i : E), (x m : E)⟫| * ⟪(x a : E), (x m : E)⟫ ^ 2
      have hLHS_le_A : LHS ≤ A := by
        rw [hLHS_eq]
        exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have hA_sq : A ^ 2 ≤ (52 / 625) * M ^ 2 := by
        have hLHS_sq_eq : A ^ 2 =
            ∑ m ∈ S, ∑ r ∈ S,
              (|⟪(x i : E), (x m : E)⟫| * ⟪(x a : E), (x m : E)⟫ ^ 2) *
                (|⟪(x i : E), (x r : E)⟫| * ⟪(x a : E), (x r : E)⟫ ^ 2) := by
          dsimp only [A]; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.mul_sum _ _ _
        have hRHS_eq : (52 : ℝ) / 625 * M ^ 2 =
            ∑ m ∈ S, ∑ r ∈ S, (52 / 625 : ℝ) *
              (⟪(x a : E), (x m : E)⟫ ^ 2 * ⟪(x a : E), (x r : E)⟫ ^ 2) := by
          dsimp only [M]; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [hLHS_sq_eq, hRHS_eq]
        refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun r hr ↦ ?_
        have hprod : |⟪(x i : E), (x m : E)⟫| * |⟪(x i : E), (x r : E)⟫| ≤ 52 / 625 := by
          have h1 : |⟪(x i : E), (x m : E)⟫| ^ 2 ≤ 52 / 625 := by
            simpa [sq_abs] using hm_ub m hm
          have h2 : |⟪(x i : E), (x r : E)⟫| ^ 2 ≤ 52 / 625 := by
            simpa [sq_abs] using hm_ub r hr
          have hd2 : 0 ≤ (|⟪(x i : E), (x m : E)⟫| - |⟪(x i : E), (x r : E)⟫|) ^ 2 := sq_nonneg _
          nlinarith
        calc
          |⟪(x i : E), (x m : E)⟫| * ⟪(x a : E), (x m : E)⟫ ^ 2 *
              (|⟪(x i : E), (x r : E)⟫| * ⟪(x a : E), (x r : E)⟫ ^ 2)
              = (|⟪(x i : E), (x m : E)⟫| * |⟪(x i : E), (x r : E)⟫|) *
                  (⟪(x a : E), (x m : E)⟫ ^ 2 * ⟪(x a : E), (x r : E)⟫ ^ 2) := by ring
          _ ≤ (52 / 625 : ℝ) * (⟪(x a : E), (x m : E)⟫ ^ 2 * ⟪(x a : E), (x r : E)⟫ ^ 2) :=
            mul_le_mul_of_nonneg_right hprod (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hLHS_sq : LHS ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) hLHS_le_A 2
      have h1 : (1905 / 10000 : ℝ) ^ 2 ≤ LHS ^ 2 := pow_le_pow_left₀ (by norm_num) hLHS_lb 2
      have h2 : (52 / 625 : ℝ) * M ^ 2 ≤ (52 / 625 : ℝ) * (6446 / 10000) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_nn hM_ub 2) (by norm_num)
      linarith [show (52 / 625 : ℝ) * (6446 / 10000) ^ 2 < (1905 / 10000 : ℝ) ^ 2 by norm_num]
    have h1 : (39 : ℝ) / 50 ≤ -⟪(x i : E), (x j₁ : E)⟫ := by
      dsimp only [R, α] at hj₁; linarith [hj₁.2.2]
    have h2 : (39 : ℝ) / 50 ≤ -⟪(x i : E), (x j₂ : E)⟫ := by
      dsimp only [R, α] at hj₂; linarith [hj₂.2.2]
    rcases le_total (-⟪(x i : E), (x j₁ : E)⟫) (-⟪(x i : E), (x j₂ : E)⟫) with hord | hord
    · exact key j₁ j₂ hj₁.2.1 hj₂.2.1 hj₁₂ h1 hord
    · exact key j₂ j₁ hj₂.2.1 hj₁.2.1 hj₁₂.symm h2 hord
  have heven : Even (∑ i : Fin 23, deg i) := by
    change Even (∑ i : Fin 23, #(Finset.univ.filter fun j ↦ R i j))
    exact even_sum_card_filter_rel_23 R (fun i h ↦ h.1 rfl) fun h ↦
      ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩
  have hsum23 : ∑ i : Fin 23, deg i = 23 := by
    have hall1 (i : Fin 23) : deg i = 1 := by have := hdeg_pos i; have := hdeg_le i; omega
    simp [hall1]
  rw [hsum23] at heven
  exact absurd heven (by decide)

/-- Set-based version: no $23$-point subset of $S^9$ is a spherical $3$-design. -/
theorem no_three_designSet_s9_twenty_three :
    ¬ ∃ X : Finset (Quadrature.UnitSphere 9), IsSphericalDesignSet 9 3 X ∧ #X = 23 := by
  rintro ⟨X, hX, hc⟩
  have hdes := (isSphericalDesignSet_iff_isSphericalDesign 9 3).mp hX
  exact no_three_design_s9_twenty_three
    ⟨fun i ↦ X.equivFin.symm (finCongr hc.symm i),
      (Quadrature.isSphericalDesign_iff 9 3 _).mpr ⟨by omega, fun P hP ↦ by
        have heq := (Quadrature.isSphericalDesign_iff 9 3 _).mp hdes |>.2 P hP
        have hsum : ∑ i : Fin 23, sphereEval P (X.equivFin.symm (finCongr hc.symm i)) =
            ∑ i : Fin #X, sphereEval P (X.equivFin.symm i) :=
          Equiv.sum_comp (finCongr hc.symm) (fun i ↦ sphereEval P (X.equivFin.symm i))
        have hcard : ((23 : ℕ) : ℝ) = (#X : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hc.symm
        rw [hsum, hcard]
        exact heq⟩⟩

end Papers.arxiv_2406_04011

end
