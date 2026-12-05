/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Vilkas, "Left-continuous random walk
   on $\mathbb{Z}$ and the parity of its hitting times", arXiv:2407.06903,
   https://arxiv.org/abs/2407.06903, DOI: https://doi.org/10.1007/s10959-025-01440-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06903.EvenOddHitting
public import Papers.arxiv_2407_06903.SeparableBasics

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.MeasureTheory.Group.Convolution.Integrable
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Separable Random Walks on `ℤ` and `m`-Step Coupling (`arXiv:2407.06903`)

Formalization of negativity probabilities for separable nearly left-continuous random walks and the
multi-step convolution coupling in Section 4 of Timo Vilkas,
*Left-continuous random walk on $\mathbb{Z}$ and the parity of its hitting times*
(`left-continuous_RW.tex`, lines 414--433, `arXiv:2407.06903`).

## Main declarations

* Convolution-square structural lemmas:
  `ae_neg_one_le_of_conv_sq`, `ae_nonneg_conv_sq_of_ae_nonneg`, `integrable_intCast_of_conv_sq`,
  `integral_intCast_conv_sq`, `pos_integral_intCast_of_conv_sq`,
  `eq_of_conv_sq_eq_of_ae_neg_one_le`, `IsSeparable.existsUnique_measure_of_ae_neg_two_le`.
* Path-law coupling for even and `m`-step subsequences on `Measure.infinitePi`:
  `hasLaw_walkFrom_even_infinitePi`, `hasLaw_walkFrom_mul_infinitePi`,
  `isLeftContinuous_infinitePi`.
* Separable-walk negativity formulas and multi-step convolution coupling:
  `corollary_asf_of_conv`, `corollary_asf_of_pair`, `corollary_asf_of_iid`, `corollary_asf`,
  `remark_convolutionPower`.

## Source correspondence

* Section 4, Corollary `\label{asf}` (`left-continuous_RW.tex`, lines 414--425):
  `ae_neg_one_le_of_conv_sq`, `pos_integral_intCast_of_conv_sq`,
  `eq_of_conv_sq_eq_of_ae_neg_one_le`, `IsSeparable.existsUnique_measure_of_ae_neg_two_le`,
  `hasLaw_walkFrom_even_infinitePi`, `corollary_asf_of_conv`, `corollary_asf_of_pair`,
  `corollary_asf_of_iid`, `corollary_asf`.
* Section 4, multi-step convolution Remark (`left-continuous_RW.tex`, lines 427--433):
  `hasLaw_walkFrom_mul_infinitePi`, `isLeftContinuous_infinitePi`, `remark_convolutionPower`.
-/

public section

namespace Papers.arxiv_2407_06903

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

section ConvolutionSquare

/-- If the convolution square `ν ∗ ν` of a measure `ν` on `ℤ` is almost surely bounded below by
`-2`, then `ν` is almost surely bounded below by `-1`. -/
theorem ae_neg_one_le_of_conv_sq {ν : Measure ℤ}
    (h : ∀ᵐ x ∂(ν ∗ ν), (-2 : ℤ) ≤ x) : ∀ᵐ y ∂ν, (-1 : ℤ) ≤ y := by
  rw [ae_iff]
  by_contra hne
  have heq : {y : ℤ | ¬ (-1 : ℤ) ≤ y} = ⋃ m : ℤ, ⋃ (_ : m ≤ -2), ({m} : Set ℤ) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun hy ↦ ⟨y, by omega, rfl⟩, fun ⟨m, hm, hym⟩ ↦ by omega⟩
  rw [heq] at hne
  have hex : ∃ m : ℤ, m ≤ -2 ∧ ν {m} ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hne (measure_iUnion_null fun m ↦ measure_iUnion_null fun hm ↦ hnone m hm)
  obtain ⟨m, hm, hm0⟩ := hex
  have hsq_pos : 0 < (ν ∗ ν) {m + m} := by
    refine lt_of_lt_of_le (ENNReal.mul_pos hm0 hm0) ?_
    rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton (m + m)),
      ← Measure.prod_prod]
    refine measure_mono ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_singleton_iff] at hx hy
    simp [hx, hy]
  have hnull : (ν ∗ ν) {m + m} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp only [Set.mem_ofPred_eq]
    omega
  exact hsq_pos.ne' hnull

/-- If a measure `ν` on `ℤ` is almost surely nonnegative, then its convolution square `ν ∗ ν` is
also almost surely nonnegative. -/
theorem ae_nonneg_conv_sq_of_ae_nonneg {ν : Measure ℤ}
    (h : ∀ᵐ y ∂ν, (0 : ℤ) ≤ y) : ∀ᵐ x ∂(ν ∗ ν), (0 : ℤ) ≤ x := by
  refine Measure.ae_mem_conv_of_ae_mem (S := Set.Ici (0 : ℤ)) (T := Set.Ici (0 : ℤ))
    (C := Set.Ici (0 : ℤ)) measurableSet_Ici ?_ h h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact add_nonneg (Set.mem_Ici.1 hx) (Set.mem_Ici.1 hy)

/-- If `(Int.cast : ℤ → ℝ)` is integrable under `ν ∗ ν`, then it is integrable under `ν`. -/
theorem integrable_intCast_of_conv_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (h : Integrable (Int.cast : ℤ → ℝ) (ν ∗ ν)) : Integrable (Int.cast : ℤ → ℝ) ν := by
  let L : ℤ →+ ℝ := ⟨⟨Int.cast, Int.cast_zero⟩, Int.cast_add⟩
  have hL : Measurable L := Measurable.of_discrete
  have hL_eq : (id ∘ L) = (Int.cast : ℤ → ℝ) := rfl
  have hmap : Integrable (id : ℝ → ℝ) ((ν ∗ ν).map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).2 (hL_eq ▸ h)
  rw [Measure.map_conv_addMonoidHom L hL] at hmap
  have hne : ν.map L ≠ 0 := IsProbabilityMeasure.ne_zero (ν.map L)
  have h_id := ((Measure.integrable_id_conv_iff (ν.map L) (ν.map L) hne hne).1 hmap).1
  exact hL_eq ▸ (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).1 h_id

/-- The first moment of `ν ∗ ν` equals twice the first moment of `ν` when `(Int.cast : ℤ → ℝ)` is
integrable under `ν ∗ ν`. -/
theorem integral_intCast_conv_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (h : Integrable (Int.cast : ℤ → ℝ) (ν ∗ ν)) :
    ∫ x : ℤ, (x : ℝ) ∂(ν ∗ ν) = 2 * ∫ y : ℤ, (y : ℝ) ∂ν := by
  have hν : Integrable (Int.cast : ℤ → ℝ) ν := integrable_intCast_of_conv_sq h
  rw [integral_conv h]
  have h_inner : ∀ x : ℤ, ∫ y : ℤ, ((x + y : ℤ) : ℝ) ∂ν = (x : ℝ) + ∫ y : ℤ, (y : ℝ) ∂ν := by
    intro x
    simp_rw [Int.cast_add]
    rw [integral_add (integrable_const _) hν, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [h_inner]
  rw [integral_add hν (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    two_mul]

/-- If the convolution square `ν ∗ ν` of a probability measure `ν` on `ℤ` has strictly positive
mean, then `ν` has strictly positive mean. -/
theorem pos_integral_intCast_of_conv_sq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (h : 0 < ∫ x : ℤ, (x : ℝ) ∂(ν ∗ ν)) : 0 < ∫ y : ℤ, (y : ℝ) ∂ν := by
  have hint : Integrable (Int.cast : ℤ → ℝ) (ν ∗ ν) := Integrable.of_integral_ne_zero h.ne'
  rw [integral_intCast_conv_sq hint] at h
  linarith

/-- Two probability measures on `ℤ` supported on `[-1, ∞)` almost surely whose convolution squares
agree must be equal. -/
theorem eq_of_conv_sq_eq_of_ae_neg_one_le {ν₁ ν₂ : Measure ℤ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : ∀ᵐ y ∂ν₁, (-1 : ℤ) ≤ y) (h₂ : ∀ᵐ y ∂ν₂, (-1 : ℤ) ≤ y)
    (hconv : ν₁ ∗ ν₁ = ν₂ ∗ ν₂) : ν₁ = ν₂ := by
  let toNatPlusOne : ℤ → ℕ := fun k ↦ (k + 1).toNat
  have htoNat : Measurable toNatPlusOne := Measurable.of_discrete
  let μ₁ : Measure ℕ := ν₁.map toNatPlusOne
  let μ₂ : Measure ℕ := ν₂.map toNatPlusOne
  let subTwo : ℕ → ℤ := fun n ↦ (n : ℤ) - 2
  have hsubTwo : Measurable subTwo := Measurable.of_discrete
  have hmap_sq : ∀ (ν : Measure ℤ) [IsProbabilityMeasure ν], (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) →
      ((ν.map toNatPlusOne) ∗ (ν.map toNatPlusOne)).map subTwo = ν ∗ ν := by
    intro ν _ hν
    rw [Measure.conv, Measure.conv, Measure.map_map hsubTwo measurable_add,
      Measure.map_prod_map ν ν htoNat htoNat,
      Measure.map_map (hsubTwo.comp measurable_add) (htoNat.prodMap htoNat)]
    refine Measure.map_congr ?_
    have hae_prod : ∀ᵐ p : ℤ × ℤ ∂ν.prod ν, (-1 : ℤ) ≤ p.1 ∧ (-1 : ℤ) ≤ p.2 :=
      (Measure.ae_prod_iff_ae_ae MeasurableSet.of_discrete).2 <| by
        filter_upwards [hν] with x hx
        filter_upwards [hν] with y hy
        exact ⟨hx, hy⟩
    filter_upwards [hae_prod] with p hp
    simp only [Function.comp_apply, Prod.map, subTwo, toNatPlusOne]
    omega
  have hμ_conv : μ₁ ∗ μ₁ = μ₂ ∗ μ₂ := by
    have hmap_eq : (μ₁ ∗ μ₁).map subTwo = (μ₂ ∗ μ₂).map subTwo := by
      calc
        (μ₁ ∗ μ₁).map subTwo = ν₁ ∗ ν₁ := hmap_sq ν₁ h₁
        _ = ν₂ ∗ ν₂ := hconv
        _ = (μ₂ ∗ μ₂).map subTwo := (hmap_sq ν₂ h₂).symm
    refine Measure.ext_of_singleton fun n ↦ ?_
    have hpre : subTwo ⁻¹' {subTwo n} = {n} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, subTwo]
      omega
    rw [← hpre, ← Measure.map_apply hsubTwo (measurableSet_singleton _),
      ← Measure.map_apply hsubTwo (measurableSet_singleton _), hmap_eq]
  have h_eqOn_pos : Set.EqOn (TauCeti.Probability.pgf id μ₁)
      (TauCeti.Probability.pgf id μ₂) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht_abs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩
    have hsq : TauCeti.Probability.pgf id μ₁ t ^ 2 = TauCeti.Probability.pgf id μ₂ t ^ 2 := by
      rw [sq, sq, ← Measure.pgf_conv_of_abs_le_one μ₁ μ₁ ht_abs,
        ← Measure.pgf_conv_of_abs_le_one μ₂ μ₂ ht_abs, hμ_conv]
    have hnn₁ : 0 ≤ TauCeti.Probability.pgf id μ₁ t := by
      rw [TauCeti.Probability.pgf_def]
      exact integral_nonneg fun n ↦ pow_nonneg ht.1.le n
    have hnn₂ : 0 ≤ TauCeti.Probability.pgf id μ₂ t := by
      rw [TauCeti.Probability.pgf_def]
      exact integral_nonneg fun n ↦ pow_nonneg ht.1.le n
    exact (sq_eq_sq₀ hnn₁ hnn₂).1 hsq
  have h_ev : TauCeti.Probability.pgf id μ₁ =ᶠ[𝓝 (1 / 2 : ℝ)]
      TauCeti.Probability.pgf id μ₂ :=
    Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)) h_eqOn_pos
  have h_eqOn : Set.EqOn (TauCeti.Probability.pgf id μ₁)
      (TauCeti.Probability.pgf id μ₂) (Set.Ioo (-1 : ℝ) 1) :=
    (TauCeti.Probability.analyticOnNhd_pgf μ₁).eqOn_of_preconnected_of_eventuallyEq
      (TauCeti.Probability.analyticOnNhd_pgf μ₂) isPreconnected_Ioo
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1) h_ev
  have hμ_eq : μ₁ = μ₂ := TauCeti.Probability.measure_eq_of_pgf_eqOn h_eqOn
  let subOne : ℕ → ℤ := fun n ↦ (n : ℤ) - 1
  have hsubOne : Measurable subOne := Measurable.of_discrete
  have hrecover : ∀ (ν : Measure ℤ), (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) →
      (ν.map toNatPlusOne).map subOne = ν := by
    intro ν hν
    rw [Measure.map_map hsubOne htoNat]
    conv_rhs => rw [← Measure.map_id (μ := ν)]
    refine Measure.map_congr ?_
    filter_upwards [hν] with y hy
    simp only [Function.comp_apply, id_eq, subOne, toNatPlusOne]
    omega
  calc
    ν₁ = μ₁.map subOne := (hrecover ν₁ h₁).symm
    _ = μ₂.map subOne := by rw [hμ_eq]
    _ = ν₂ := hrecover ν₂ h₂

/-- A separable `ℤ`-valued random variable almost surely bounded below by `-2` is the
convolution square `ν ∗ ν` of a unique probability measure `ν` on `ℤ` (and this `ν` is
automatically supported on `[-1, ∞)` almost surely). -/
theorem IsSeparable.existsUnique_measure_of_ae_neg_two_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℤ} (hsep : IsSeparable P X) (hX : AEMeasurable X P)
    (hge2 : ∀ᵐ ω ∂P, (-2 : ℤ) ≤ X ω) :
    ∃! ν : Measure ℤ,
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) ∧ ν ∗ ν = P.map X := by
  obtain ⟨ν, hν_prob, hν_conv⟩ := (isSeparable_iff P X).1 hsep
  have hmap_ge2 : ∀ᵐ x ∂(P.map X), (-2 : ℤ) ≤ x :=
    (ae_map_iff hX (measurableSet_Ici : MeasurableSet (Set.Ici (-2 : ℤ)))).2 hge2
  have hν_lc : ∀ᵐ y ∂ν, (-1 : ℤ) ≤ y := ae_neg_one_le_of_conv_sq (hν_conv ▸ hmap_ge2)
  refine ⟨ν, ⟨hν_prob, hν_lc, hν_conv⟩, ?_⟩
  rintro ν' ⟨hν'_prob, hν'_lc, hν'_conv⟩
  exact eq_of_conv_sq_eq_of_ae_neg_one_le hν'_lc hν_lc (hν'_conv.trans hν_conv.symm)

end ConvolutionSquare

section InfinitePiCoupling

private lemma hasLaw_walkFrom_coord_infinitePi (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (k : ℤ) :
    HasLaw (fun (u : ℕ → ℤ) (n : ℕ) ↦ walkFrom (fun j w ↦ w j) k n u) (walkLaw μ k)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  have hcoord : ∀ j : ℕ, Measurable (fun w : ℕ → ℤ ↦ w j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun (fun j (w : ℕ → ℤ) ↦ w j) Pμ :=
    iIndepFun_infinitePi (X := fun _ (x : ℤ) ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ j : ℕ, HasLaw (fun w : ℕ → ℤ ↦ w j) μ Pμ :=
    fun j ↦ ⟨(hcoord j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  exact walkFrom_hasLaw_walkLaw hcoord hindep hlaw k

private lemma sum_range_two_mul (ω : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), ω j = ∑ j ∈ Finset.range n, (ω (2 * j) + ω (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Finset.sum_range_succ]
    simp

/-- Grouping adjacent pairs of i.i.d. increments on `Measure.infinitePi (fun _ ↦ ν)` couples the
even-time subsequence `(S_{2n})` of the `ν`-walk started at `k` to the canonical walk with step law
`ν ∗ ν` started at `k`. -/
theorem hasLaw_walkFrom_even_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν] (k : ℤ) :
    HasLaw (fun (ω : ℕ → ℤ) (n : ℕ) ↦ walkFrom (fun j w ↦ w j) k (2 * n) ω)
      (walkLaw (ν ∗ ν) k) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hmp := measurePreserving_evenOddAdd_infinitePi ν
  have hwalk := hasLaw_walkFrom_coord_infinitePi (ν ∗ ν) k
  have heq : (fun (ω : ℕ → ℤ) (n : ℕ) ↦ walkFrom (fun j w ↦ w j) k (2 * n) ω) =
      (fun u n ↦ walkFrom (fun j w ↦ w j) k n u) ∘
        (fun (ω : ℕ → ℤ) (n : ℕ) ↦ ω (2 * n) + ω (2 * n + 1)) := by
    ext ω n
    simp only [Function.comp_apply, walkFrom_def, sum_range_two_mul]
  rw [heq]
  exact hwalk.comp hmp.hasLaw

private def natMulEquivNat (m : ℕ) (hm : 1 ≤ m) : ℕ × Fin m ≃ ℕ where
  toFun p := m * p.1 + p.2.1
  invFun n := (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
  left_inv := by
    rintro ⟨n, ⟨j, hj⟩⟩
    ext <;> dsimp
    · rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  right_inv n := by
    dsimp
    exact Nat.div_add_mod n m

private lemma hasLaw_sum_range_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    HasLaw (fun ω : ℕ → ℤ ↦ ∑ j ∈ Finset.range m, ω j) (ν.convolutionPower m)
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let Pν := Measure.infinitePi fun _ : ℕ ↦ ν
  have hindep : iIndepFun (fun j (ω : ℕ → ℤ) ↦ ω j) Pν :=
    iIndepFun_infinitePi (X := fun _ (x : ℤ) ↦ x) (fun _ ↦ measurable_id)
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Measure.convolutionPower_zero]
    exact ⟨aemeasurable_const, by simp⟩
  | succ m ih =>
    simp_rw [Finset.sum_range_succ, Measure.convolutionPower_succ]
    have hsum_eq : (∑ j ∈ Finset.range m, fun ω : ℕ → ℤ ↦ ω j) =
        fun ω : ℕ → ℤ ↦ ∑ j ∈ Finset.range m, ω j := by
      ext ω
      simp
    have hind : IndepFun (fun ω : ℕ → ℤ ↦ ∑ j ∈ Finset.range m, ω j)
        (fun ω : ℕ → ℤ ↦ ω m) Pν := by
      rw [← hsum_eq]
      exact hindep.indepFun_finsetSum_of_notMem (fun j ↦ measurable_pi_apply j)
        (Finset.notMem_range_self (n := m))
    have hm_law : HasLaw (fun ω : ℕ → ℤ ↦ ω m) ν Pν :=
      ⟨(measurable_pi_apply m).aemeasurable, Measure.infinitePi_map_eval _ m⟩
    exact hind.hasLaw_add ih hm_law

private lemma map_sum_fin_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    (Measure.infinitePi fun _ : Fin m ↦ ν).map (fun g : Fin m → ℤ ↦ ∑ j : Fin m, g j) =
      ν.convolutionPower m := by
  have hfin : (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun (ω : ℕ → ℤ) (j : Fin m) ↦ ω j.1) =
      Measure.infinitePi fun _ : Fin m ↦ ν :=
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  rw [← hfin, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun g : Fin m → ℤ ↦ ∑ j : Fin m, g j) ∘
      (fun (ω : ℕ → ℤ) (j : Fin m) ↦ ω j.1)) =
      fun ω : ℕ → ℤ ↦ ∑ j ∈ Finset.range m, ω j := by
    ext ω
    simp [Fin.sum_univ_eq_sum_range]
  rw [hcomp]
  exact (hasLaw_sum_range_infinitePi ν m).map_eq

private lemma measurePreserving_blockSum_infinitePi {m : ℕ} (hm : 1 ≤ m) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (ω : ℕ → ℤ) (n : ℕ) ↦ ∑ j : Fin m, ω (m * n + j.1))
      (Measure.infinitePi fun _ : ℕ ↦ ν)
      (Measure.infinitePi fun _ : ℕ ↦ ν.convolutionPower m) := by
  refine ⟨by fun_prop, ?_⟩
  let e := natMulEquivNat m hm
  let φ₁ : (ℕ → ℤ) → (ℕ × Fin m → ℤ) := (MeasurableEquiv.piCongrLeft (fun _ ↦ ℤ) e).symm
  let φ₂ : (ℕ × Fin m → ℤ) → (ℕ → Fin m → ℤ) := MeasurableEquiv.curry ℕ (Fin m) ℤ
  let φ₃ : (ℕ → Fin m → ℤ) → (ℕ → ℤ) := fun f n ↦ ∑ j : Fin m, f n j
  have hcomp : (fun (ω : ℕ → ℤ) (n : ℕ) ↦ ∑ j : Fin m, ω (m * n + j.1)) = φ₃ ∘ φ₂ ∘ φ₁ := by
    ext ω n
    simp [φ₁, φ₂, φ₃, e, natMulEquivNat, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.curry, Equiv.piCongrLeft_symm_apply]
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hφ₃ : Measurable φ₃ := by fun_prop
  have hmap1 : (Measure.infinitePi fun _ : ℕ ↦ ν).map φ₁ =
      Measure.infinitePi fun _ : ℕ × Fin m ↦ ν := by
    have h0 := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ ν) e
    exact ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℤ) e)).mp h0).symm
  have hmap2 : (Measure.infinitePi fun _ : ℕ × Fin m ↦ ν).map φ₂ =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin m ↦ ν := by
    simpa [φ₂] using Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) ↦ ν)
  rw [hcomp, ← Measure.map_map hφ₃ (hφ₂.comp hφ₁), ← Measure.map_map hφ₂ hφ₁, hmap1, hmap2]
  have hmap3 := Measure.infinitePi_map_pi (fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin m ↦ ν)
    (f := fun (_ : ℕ) (g : Fin m → ℤ) ↦ ∑ j : Fin m, g j) (fun _ ↦ by fun_prop)
  rw [hmap3]
  simp only [map_sum_fin_infinitePi]

private lemma sum_range_mul_eq (ω : ℕ → ℤ) (m n : ℕ) :
    ∑ j ∈ Finset.range (m * n), ω j =
      ∑ i ∈ Finset.range n, ∑ j : Fin m, ω (m * i + j.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun x ↦ ω (m * n + x)) m]

/-- Grouping consecutive `m`-element blocks of i.i.d. increments on `Measure.infinitePi (fun _ ↦ ν)`
couples the `m`-step subsequence `(S_{m*n})` of the `ν`-walk started at `k` to the canonical walk
with step law `ν.convolutionPower m` started at `k`. -/
theorem hasLaw_walkFrom_mul_infinitePi {m : ℕ} (hm : 1 ≤ m) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] (k : ℤ) :
    HasLaw (fun (ω : ℕ → ℤ) (n : ℕ) ↦ walkFrom (fun j w ↦ w j) k (m * n) ω)
      (walkLaw (ν.convolutionPower m) k) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  have hmp := measurePreserving_blockSum_infinitePi hm ν
  have hwalk := hasLaw_walkFrom_coord_infinitePi (ν.convolutionPower m) k
  have heq : (fun (ω : ℕ → ℤ) (n : ℕ) ↦ walkFrom (fun j w ↦ w j) k (m * n) ω) =
      (fun u n ↦ walkFrom (fun j w ↦ w j) k n u) ∘
        (fun (ω : ℕ → ℤ) (n : ℕ) ↦ ∑ j : Fin m, ω (m * n + j.1)) := by
    ext ω n
    simp only [Function.comp_apply, walkFrom_def, sum_range_mul_eq]
  rw [heq]
  exact hwalk.comp hmp.hasLaw

/-- The canonical coordinate increments on `Measure.infinitePi (fun _ ↦ ν)` form a
left-continuous sequence whenever `ν` is supported on `[-1, ∞)` almost surely. -/
theorem isLeftContinuous_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) :
    IsLeftContinuous (Measure.infinitePi fun _ : ℕ ↦ ν) (fun j (w : ℕ → ℤ) ↦ w j) := by
  let Pν := Measure.infinitePi fun _ : ℕ ↦ ν
  have hlaw : ∀ n : ℕ, HasLaw (fun w : ℕ → ℤ ↦ w n) ν Pν :=
    fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  rw [isLeftContinuous_def]
  refine ⟨fun n ↦ measurable_pi_apply n,
    iIndepFun_infinitePi (X := fun _ (x : ℤ) ↦ x) (fun _ ↦ measurable_id),
    fun n ↦ (hlaw n).identDistrib (hlaw 0),
    ((hlaw 0).ae_iff Measurable.of_discrete).2 hν⟩

end InfinitePiCoupling

section SeparableCorollary

private lemma evenNegEvent_walkFrom_infinitePi_eq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν_lc : ∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) (hν_drift : 0 < ∫ y : ℤ, (y : ℝ) ∂ν) (k : ℕ) :
    let coord : ℕ → (ℕ → ℤ) → ℤ := fun n w ↦ w n
    (Measure.infinitePi fun _ : ℕ ↦ ν).real (evenNegEvent (walkFrom coord (k : ℤ))) =
      rhoProb (walkLaw ν 0) coord ^ (k + 1) *
        (1 - (sigmaProb (walkLaw ν 0) coord / 2) *
          ((1 - (1 - 2 * rhoOddProb (walkLaw ν 0) coord) ^ (k + 1)) /
            (1 - tauProb (walkLaw ν 0) coord * (1 - tauOddProb (walkLaw ν 0) coord)))) := by
  intro coord
  let Pν := Measure.infinitePi fun _ : ℕ ↦ ν
  have hcm : ∀ n : ℕ, Measurable (coord n) := fun n ↦ measurable_pi_apply n
  have hcindep : iIndepFun coord Pν :=
    iIndepFun_infinitePi (X := fun _ (x : ℤ) ↦ x) (fun _ ↦ measurable_id)
  have hclaw : ∀ n : ℕ, HasLaw (coord n) ν Pν :=
    fun n ↦ ⟨(hcm n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hcident : ∀ n : ℕ, IdentDistrib (coord n) (coord 0) Pν Pν :=
    fun n ↦ (hclaw n).identDistrib (hclaw 0)
  have hcllc : ∀ᵐ ω ∂Pν, (-1 : ℤ) ≤ coord 0 ω :=
    ((hclaw 0).ae_iff Measurable.of_discrete).2 hν_lc
  have hcdrift : 0 < ∫ ω, (coord 0 ω : ℝ) ∂Pν := by
    have heq := (hclaw 0).integral_comp
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).aestronglyMeasurable
    simpa only [Function.comp_def] using heq.symm ▸ hν_drift
  have hsum_law : HasLaw (fun ω n ↦ walkSum coord n ω) (walkLaw ν 0) Pν :=
    walkSum_hasLaw_walkLaw hcm hcindep hclaw
  by_cases hnm : Pν {ω | (0 : ℤ) ≤ coord 0 ω} < 1
  · have hgen := corollary_generalstart_even hcm hcindep hcident hcllc hnm hcdrift k
    rwa [rhoProb_eq_of_hasLaw hsum_law, rhoOddProb_eq_of_hasLaw hsum_law,
      sigmaProb_eq_of_hasLaw hsum_law, tauProb_eq_of_hasLaw hsum_law,
      tauOddProb_eq_of_hasLaw hsum_law] at hgen
  · have h1 : Pν {ω | (0 : ℤ) ≤ coord 0 ω} = 1 :=
      le_antisymm prob_le_one (not_lt.1 hnm)
    have hm0 : MeasurableSet {ω : ℕ → ℤ | (0 : ℤ) ≤ coord 0 ω} :=
      measurableSet_Ici.preimage (hcm 0)
    have hae0 : ∀ᵐ ω ∂Pν, (0 : ℤ) ≤ coord 0 ω :=
      ae_iff.2 ((prob_compl_eq_zero_iff hm0).2 h1)
    have hae_all : ∀ᵐ ω ∂Pν, ∀ n : ℕ, (0 : ℤ) ≤ coord n ω :=
      ae_all_iff.2 fun n ↦ (hcident n).symm.ae_snd measurableSet_Ici hae0
    have hlhs : Pν.real (evenNegEvent (walkFrom coord (k : ℤ))) = 0 := by
      have hsub : evenNegEvent (walkFrom coord (k : ℤ)) ⊆
          {ω | ¬ ∀ n : ℕ, (0 : ℤ) ≤ coord n ω} := by
        intro ω hω h_all
        rw [mem_evenNegEvent_iff] at hω
        obtain ⟨n, _, hn⟩ := hω
        have hsum_nn : (0 : ℤ) ≤ walkFrom coord (k : ℤ) (2 * n) ω := by
          rw [walkFrom_def]
          exact add_nonneg (Int.natCast_nonneg k) (Finset.sum_nonneg fun j _ ↦ h_all j)
        omega
      rw [measureReal_def, measure_mono_null hsub (ae_iff.1 hae_all), ENNReal.toReal_zero]
    have hsum_nn : ∀ᵐ ω ∂Pν, ∀ n : ℕ, (0 : ℤ) ≤ walkSum coord n ω := by
      filter_upwards [hae_all] with ω hω n
      rw [walkSum_def, walkFrom_def, zero_add]
      exact Finset.sum_nonneg fun j _ ↦ hω j
    have hw_nn : ∀ᵐ w ∂walkLaw ν 0, ∀ n : ℕ, (0 : ℤ) ≤ w n := by
      let Snn : Set (ℕ → ℤ) := {w | ∀ n : ℕ, (0 : ℤ) ≤ w n}
      have hSnn : MeasurableSet Snn := by
        have heq : Snn = ⋂ n : ℕ, (fun w : ℕ → ℤ ↦ w n) ⁻¹' Set.Ici 0 := by ext w; simp [Snn]
        rw [heq]
        exact MeasurableSet.iInter fun n ↦ measurableSet_Ici.preimage (measurable_pi_apply n)
      have hcompl : {w : ℕ → ℤ | ¬ ∀ n : ℕ, (0 : ℤ) ≤ w n} = Snnᶜ := rfl
      rw [ae_iff, hcompl, ← hsum_law.map_eq,
        Measure.map_apply_of_aemeasurable hsum_law.aemeasurable hSnn.compl]
      exact ae_iff.1 hsum_nn
    have hrho0 : rhoProb (walkLaw ν 0) coord = 0 := by
      rw [rhoProb_def, measureReal_def]
      have hnull : walkLaw ν 0 {w | hittingNegOne coord w ≠ ⊤} = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 hw_nn)
        intro w hw h_all
        simp only [Set.mem_ofPred_eq] at hw h_all
        refine hw ?_
        rw [hittingNegOne_def, hittingAfter_eq_top_iff]
        intro n _
        have hn := h_all n
        simp only [coord, Set.mem_singleton_iff]
        omega
      rw [hnull, ENNReal.toReal_zero]
    rw [hlhs, hrho0, zero_pow (Nat.succ_ne_zero k), zero_mul]

/-- Negativity probability for a separable random walk on `ℤ` given an explicit convolution
square root `ν`: for an i.i.d. random walk `walkFrom X (k : ℤ)` with positive drift, `X 0 ≥ -2`
almost surely, and `ν ∗ ν = P.map (X 0)`, the probability of ever visiting `(-∞, 0)` at a positive
time equals the even-time formula for the left-continuous `ν`-walk. -/
theorem corollary_asf_of_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hge2 : ∀ᵐ ω ∂P, (-2 : ℤ) ≤ X 0 ω) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : ν ∗ ν = P.map (X 0)) (k : ℕ) :
    P.real (negEvent (walkFrom X (k : ℤ))) =
      rhoProb (walkLaw ν 0) (fun n w ↦ w n) ^ (k + 1) *
        (1 - (sigmaProb (walkLaw ν 0) (fun n w ↦ w n) / 2) *
          ((1 - (1 - 2 * rhoOddProb (walkLaw ν 0) (fun n w ↦ w n)) ^ (k + 1)) /
            (1 - tauProb (walkLaw ν 0) (fun n w ↦ w n) *
              (1 - tauOddProb (walkLaw ν 0) (fun n w ↦ w n))))) := by
  have := hindep.isProbabilityMeasure
  have hmap_ge2 : ∀ᵐ x ∂(P.map (X 0)), (-2 : ℤ) ≤ x :=
    (ae_map_iff (hXm 0).aemeasurable (measurableSet_Ici : MeasurableSet (Set.Ici (-2 : ℤ)))).2 hge2
  have hν_lc : ∀ᵐ y ∂ν, (-1 : ℤ) ≤ y := ae_neg_one_le_of_conv_sq (hν ▸ hmap_ge2)
  have hmap_int : ∫ x : ℤ, (x : ℝ) ∂(ν ∗ ν) = ∫ ω, (X 0 ω : ℝ) ∂P := by
    rw [hν, integral_map (hXm 0).aemeasurable
      (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).aestronglyMeasurable]
  have hν_drift : 0 < ∫ y : ℤ, (y : ℝ) ∂ν := pos_integral_intCast_of_conv_sq (hmap_int ▸ hdrift)
  have hlaw : ∀ n : ℕ, HasLaw (X n) (ν ∗ ν) P :=
    fun n ↦ ⟨(hXm n).aemeasurable, (hident n).map_eq.trans hν.symm⟩
  have hwalkX := walkFrom_hasLaw_walkLaw hXm hindep hlaw (k : ℤ)
  have hwalk2 := hasLaw_walkFrom_even_infinitePi ν (k : ℤ)
  have hcouple : P.real (negEvent (walkFrom X (k : ℤ))) =
      (Measure.infinitePi fun _ : ℕ ↦ ν).real
        (evenNegEvent (walkFrom (fun n w ↦ w n) (k : ℤ))) := by
    rw [measureReal_negEvent_eq_of_hasLaw hwalkX, ← measureReal_negEvent_eq_of_hasLaw hwalk2]
    congr 1
    ext ω
    rw [mem_negEvent_iff, mem_evenNegEvent_iff]
  rw [hcouple]
  exact evenNegEvent_walkFrom_infinitePi_eq hν_lc hν_drift k

/-- Negativity probability for a separable random walk on `ℤ` given an explicit pair of i.i.d.
integer-valued summands `Y₁, Y₂` with `Y₁ + Y₂` distributed as `X 0`. -/
theorem corollary_asf_of_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hge2 : ∀ᵐ ω ∂P, (-2 : ℤ) ≤ X 0 ω) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y₁ Y₂ : Ω' → ℤ} (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hYindep : IndepFun Y₁ Y₂ P') (hYident : IdentDistrib Y₁ Y₂ P' P')
    (hsum : IdentDistrib (Y₁ + Y₂) (X 0) P' P) (k : ℕ) :
    P.real (negEvent (walkFrom X (k : ℤ))) =
      rhoProb (walkLaw (P'.map Y₁) 0) (fun n w ↦ w n) ^ (k + 1) *
        (1 - (sigmaProb (walkLaw (P'.map Y₁) 0) (fun n w ↦ w n) / 2) *
          ((1 - (1 - 2 * rhoOddProb (walkLaw (P'.map Y₁) 0) (fun n w ↦ w n)) ^ (k + 1)) /
            (1 - tauProb (walkLaw (P'.map Y₁) 0) (fun n w ↦ w n) *
              (1 - tauOddProb (walkLaw (P'.map Y₁) 0) (fun n w ↦ w n))))) := by
  have hprobP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hprobY₁ : IsProbabilityMeasure (P'.map Y₁) :=
    (Measure.isProbabilityMeasure_map_iff hY₁.aemeasurable).2 ‹_›
  have hν : (P'.map Y₁) ∗ (P'.map Y₁) = P.map (X 0) := by
    calc
      (P'.map Y₁) ∗ (P'.map Y₁) = (P'.map Y₁) ∗ (P'.map Y₂) := by rw [hYident.map_eq]
      _ = P'.map (Y₁ + Y₂) := (hYindep.map_add_eq_map_conv_map hY₁ hY₂).symm
      _ = P.map (X 0) := hsum.map_eq
  exact corollary_asf_of_conv hXm hindep hident hge2 hdrift (P'.map Y₁) hν k

/-- Negativity probability for a separable random walk on `ℤ` expressed directly in terms of an
auxiliary i.i.d. sequence `(Y_n)` satisfying `Y 0 + Y 1` distributed as `X 0`, with the hitting and
return probabilities `ρ`, `ρ_odd`, `σ`, `τ`, `τ_odd` evaluated on `walkSum Y` under `P'`. -/
theorem corollary_asf_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hge2 : ∀ᵐ ω ∂P, (-2 : ℤ) ≤ X 0 ω) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Y : ℕ → Ω' → ℤ}
    (hYm : ∀ n, Measurable (Y n)) (hYindep : iIndepFun Y P')
    (hYident : ∀ n, IdentDistrib (Y n) (Y 0) P' P')
    (hsum : IdentDistrib (Y 0 + Y 1) (X 0) P' P) (k : ℕ) :
    P.real (negEvent (walkFrom X (k : ℤ))) =
      rhoProb P' (walkSum Y) ^ (k + 1) *
        (1 - (sigmaProb P' (walkSum Y) / 2) *
          ((1 - (1 - 2 * rhoOddProb P' (walkSum Y)) ^ (k + 1)) /
            (1 - tauProb P' (walkSum Y) * (1 - tauOddProb P' (walkSum Y))))) := by
  have := hYindep.isProbabilityMeasure
  have hpair := corollary_asf_of_pair hXm hindep hident hge2 hdrift (hYm 0) (hYm 1)
    (hYindep.indepFun (by decide : (0 : ℕ) ≠ 1)) (hYident 1).symm hsum k
  have hlaw : ∀ n, HasLaw (Y n) (P'.map (Y 0)) P' :=
    fun n ↦ ⟨(hYm n).aemeasurable, (hYident n).map_eq⟩
  have hwalk := walkSum_hasLaw_walkLaw hYm hYindep hlaw
  rwa [← rhoProb_eq_of_hasLaw hwalk, ← rhoOddProb_eq_of_hasLaw hwalk,
    ← sigmaProb_eq_of_hasLaw hwalk, ← tauProb_eq_of_hasLaw hwalk,
    ← tauOddProb_eq_of_hasLaw hwalk] at hpair

/-- Negativity probability for a separable random walk on `ℤ` under `IsSeparable P (X 0)`: there
exists a unique probability measure `ν` on `ℤ` with `ν ∗ ν = P.map (X 0)` (automatically supported
on `[-1, ∞)` almost surely), and the probability that `walkFrom X (k : ℤ)` visits `(-∞, 0)` at a
positive time equals the even-time formula for the left-continuous `ν`-walk. -/
theorem corollary_asf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}
    (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hge2 : ∀ᵐ ω ∂P, (-2 : ℤ) ≤ X 0 ω) (hdrift : 0 < ∫ ω, (X 0 ω : ℝ) ∂P)
    (hsep : IsSeparable P (X 0)) (k : ℕ) :
    ∃! ν : Measure ℤ,
      IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, (-1 : ℤ) ≤ y) ∧ ν ∗ ν = P.map (X 0) ∧
        ∀ [IsProbabilityMeasure ν],
          P.real (negEvent (walkFrom X (k : ℤ))) =
            rhoProb (walkLaw ν 0) (fun n w ↦ w n) ^ (k + 1) *
              (1 - (sigmaProb (walkLaw ν 0) (fun n w ↦ w n) / 2) *
                ((1 - (1 - 2 * rhoOddProb (walkLaw ν 0) (fun n w ↦ w n)) ^ (k + 1)) /
                  (1 - tauProb (walkLaw ν 0) (fun n w ↦ w n) *
                    (1 - tauOddProb (walkLaw ν 0) (fun n w ↦ w n))))) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨ν, ⟨hν_prob, hν_lc, hν_conv⟩, hν_uniq⟩ :=
    hsep.existsUnique_measure_of_ae_neg_two_le (hXm 0).aemeasurable hge2
  refine ⟨ν, ⟨hν_prob, hν_lc, hν_conv, fun [IsProbabilityMeasure ν] ↦ ?_⟩, ?_⟩
  · exact corollary_asf_of_conv hXm hindep hident hge2 hdrift ν hν_conv k
  · rintro ν' ⟨hν'_prob, hν'_lc, hν'_conv, _⟩
    exact hν_uniq ν' ⟨hν'_prob, hν'_lc, hν'_conv⟩

/-- **Multi-step convolution remark**: when `1 ≤ m` and the increment law `P.map (X 0)` is the
`m`-fold convolution power `ν.convolutionPower m`, the probability that `walkFrom X (k : ℤ)` ever
becomes negative equals the probability that the `m`-step subsequence `(S_{m*n})_{n ≥ 1}` of the
canonical walk on `Measure.infinitePi (fun _ ↦ ν)` ever becomes negative. -/
theorem remark_convolutionPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℤ} (hXm : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 1 ≤ m) (hν : P.map (X 0) = ν.convolutionPower m) (k : ℕ) :
    P.real (negEvent (walkFrom X (k : ℤ))) =
      (Measure.infinitePi fun _ : ℕ ↦ ν).real
        {ω | ∃ n : ℕ, 1 ≤ n ∧ walkFrom (fun j w ↦ w j) (k : ℤ) (m * n) ω < 0} := by
  have := hindep.isProbabilityMeasure
  have hlaw : ∀ n : ℕ, HasLaw (X n) (ν.convolutionPower m) P :=
    fun n ↦ ⟨(hXm n).aemeasurable, (hident n).map_eq.trans hν⟩
  have hwalkX := walkFrom_hasLaw_walkLaw hXm hindep hlaw (k : ℤ)
  have hwalkM := hasLaw_walkFrom_mul_infinitePi hm ν (k : ℤ)
  rw [measureReal_negEvent_eq_of_hasLaw hwalkX, ← measureReal_negEvent_eq_of_hasLaw hwalkM,
    negEvent_def]

end SeparableCorollary

end Papers.arxiv_2407_06903
