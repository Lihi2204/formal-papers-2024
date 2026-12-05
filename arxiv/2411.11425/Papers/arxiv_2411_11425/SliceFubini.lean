module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate Slicing and Marginal Fubini Factorizations

This module establishes the measure-preserving coordinate splittings, Fubini factorizations, and
marginal integrability/normalization identities used across Sections 2–4 of Frank Redig and Berend
van Tol, *"Non-equilibrium steady states with a spatial Markov structure"* (`arXiv:2411.11425v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_11425.integral_updateCoord`: Fubini decomposition of an $n$-coordinate
  integral into an outer integral over coordinate `j` and an inner slice integral.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_siteMarginal`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.integral_siteMarginal_eq_one`: Lebesgue
  integrability and unit normalization of every marginal `siteMarginal Λ n j a b`.
* `Papers.arxiv_2411_11425.integral_updateCoord_comp_rev`: reversal covariance of single-site
  slice integrals.
* `Papers.arxiv_2411_11425.integral_prefixTuple_mul_suffixTuple_updateCoord`,
  `Papers.arxiv_2411_11425.integrable_prefixTuple_mul_suffixTuple_updateCoord`: Fubini product
  factorization over prefix and suffix sub-tuples around coordinate `j`.
* `Papers.arxiv_2411_11425.integral_updateCoord_eq_integral_updateTwoCoords`,
  `Papers.arxiv_2411_11425.integral_prefixTuple_mul_suffixTuple_updateTwoCoords_gt`,
  `Papers.arxiv_2411_11425.integral_prefixTuple_mul_suffixTuple_updateTwoCoords_lt`: two-site
  slice Fubini identities for joint/conditional marginals.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily.markov_eq_all`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_updateCoord_of_markov`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMarginal_eq_integral_updateTwoCoords`:
  extension of the multiplicative two-sided Markov equation to all of $\mathbb{R}^n$ and pointwise
  integrability of every coordinate slice.

## Source correspondence

* Section 2 preamble, eq. (3) (`main.tex`, lines 180–186):
  `Papers.arxiv_2411_11425.integral_updateCoord`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.integrable_siteMarginal`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.integral_siteMarginal_eq_one`.
* Definition 2.1 (`\label{eq:two-sided_Markov_def}`, `main.tex`, lines 208–219) and Section 3
  two-site marginals (`main.tex`, lines 508–537):
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.markov_eq_all`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMarginal_eq_integral_updateTwoCoords`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

/-! ### Unordered open interval helpers -/

private lemma pos_of_mem_uIoo {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIoo a b) :
    0 < x :=
  lt_trans (lt_min ha hb) hx.1

private lemma ne_left_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : a ≠ x := by
  rintro rfl
  exact Set.left_notMem_uIoo hx

private lemma ne_right_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) : x ≠ b := by
  rintro rfl
  exact Set.right_notMem_uIoo hx

private lemma uIoo_left_subset_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    Set.uIoo a x ⊆ Set.uIoo a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hx ⊢
    rw [Set.uIoo_of_lt hx.1]
    exact Set.Ioo_subset_Ioo_right hx.2.le
  · simp at hx
  · rw [Set.uIoo_of_gt hba] at hx ⊢
    rw [Set.uIoo_of_gt hx.2]
    exact Set.Ioo_subset_Ioo_left hx.1.le

private lemma uIoo_right_subset_of_mem_uIoo {a b x : ℝ} (hx : x ∈ Set.uIoo a b) :
    Set.uIoo x b ⊆ Set.uIoo a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab] at hx ⊢
    rw [Set.uIoo_of_lt hx.2]
    exact Set.Ioo_subset_Ioo_left hx.1.le
  · simp at hx
  · rw [Set.uIoo_of_gt hba] at hx ⊢
    rw [Set.uIoo_of_gt hx.1]
    exact Set.Ioo_subset_Ioo_right hx.2.le

/-! ### Measure-preserving coordinate splittings and Fubini identities -/

private lemma measurableEquiv_piCongrLeft_symm_apply {α β : Type*} (e : α ≃ β)
    (g : β → ℝ) (a : α) :
    (MeasurableEquiv.piCongrLeft (fun _ : β ↦ ℝ) e).symm g a = g (e a) :=
  rfl

private def singleSliceIdxEquiv {ι : Type*} [DecidableEq ι] (j : ι) :
    Unit ⊕ {k : ι // k ≠ j} ≃ ι where
  toFun
    | Sum.inl () => j
    | Sum.inr k => k.1
  invFun k := if h : k = j then Sum.inl () else Sum.inr ⟨k, h⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr k => by simp [k.2]
  right_inv k := by
    by_cases h : k = j <;> simp [h]

private noncomputable def singleSliceFwdEquiv {ι : Type*} [DecidableEq ι] (j : ι) :
    (ι → ℝ) ≃ᵐ (ℝ × ({k : ι // k ≠ j} → ℝ)) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) (singleSliceIdxEquiv j)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {k : ι // k ≠ j} ↦ ℝ))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ)
      (MeasurableEquiv.refl ({k : ι // k ≠ j} → ℝ)))

private lemma singleSliceFwdEquiv_apply {ι : Type*} [DecidableEq ι] (j : ι) (θ : ι → ℝ) :
    singleSliceFwdEquiv j θ = (θ j, fun k : {k : ι // k ≠ j} ↦ θ k.1) :=
  rfl

private noncomputable def singleSliceMeasurableEquiv {ι : Type*} [DecidableEq ι] (j : ι) :
    (ℝ × ({k : ι // k ≠ j} → ℝ)) ≃ᵐ (ι → ℝ) :=
  (singleSliceFwdEquiv j).symm

private lemma singleSliceMeasurableEquiv_apply_generic {ι : Type*} [DecidableEq ι] (j : ι)
    (p : ℝ × ({k : ι // k ≠ j} → ℝ)) (k : ι) :
    singleSliceMeasurableEquiv j p k = if h : k = j then p.1 else p.2 ⟨k, h⟩ := by
  have heq : singleSliceFwdEquiv j (fun r ↦ if h : r = j then p.1 else p.2 ⟨r, h⟩) = p := by
    rcases p with ⟨x, rest⟩
    rw [singleSliceFwdEquiv_apply]
    exact Prod.ext (by simp) (funext fun ⟨r, hr⟩ ↦ by simp [hr])
  exact congrFun ((singleSliceFwdEquiv j).symm_apply_eq.mpr heq.symm) k

private lemma singleSliceMeasurableEquiv_apply {n : ℕ} (j : Fin n)
    (p : ℝ × ({k : Fin n // k ≠ j} → ℝ)) :
    singleSliceMeasurableEquiv j p = updateCoord j p.1 p.2 := by
  ext k
  rw [updateCoord_def]
  exact singleSliceMeasurableEquiv_apply_generic j p k

private lemma volume_preserving_singleSliceMeasurableEquiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] (j : ι) :
    MeasurePreserving (singleSliceMeasurableEquiv j) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) (singleSliceIdxEquiv j)).symm
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) (singleSliceIdxEquiv j)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ {k : ι // k ≠ j} ↦ ℝ))
      volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact volume_measurePreserving_sumPiEquivProdPi _
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique Unit ℝ)
        (MeasurableEquiv.refl ({k : ι // k ≠ j} → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (volume_preserving_funUnique Unit ℝ).prod (MeasurePreserving.id volume)
  exact ((h3.comp h2).comp h1).symm

/-- Integrating an integrable function `f : (Fin n → ℝ) → ℝ` over `volume` splits via Fubini into an
outer integral over coordinate `j` and an inner integral over the remaining coordinates. -/
theorem integral_updateCoord {n : ℕ} (j : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f volume) :
    ∫ θ, f θ = ∫ x : ℝ, ∫ rest : {k : Fin n // k ≠ j} → ℝ, f (updateCoord j x rest) := by
  have hmp := volume_preserving_singleSliceMeasurableEquiv j
  have hint : Integrable (fun p : ℝ × ({k : Fin n // k ≠ j} → ℝ) ↦
      f (singleSliceMeasurableEquiv j p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (singleSliceMeasurableEquiv j).measurableEmbedding).mpr hf
  rw [← hmp.integral_comp' f, integral_prod _ hint]
  simp_rw [singleSliceMeasurableEquiv_apply]

/-- Pointwise nonnegativity of `siteMarginal Λ n j a b x` for distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.siteMarginal_nonneg {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (x : ℝ) : 0 ≤ siteMarginal Λ n j a b x := by
  rw [siteMarginal_def]
  exact integral_nonneg fun rest ↦ hΛ.apply_nonneg ha hb hab (updateCoord j x rest)

/-- `siteMarginal Λ n j a b x = 0` whenever `x ∉ Set.uIoo a b` for distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.siteMarginal_eq_zero_of_notMem_uIoo
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} (j : Fin n) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : x ∉ Set.uIoo a b) : siteMarginal Λ n j a b x = 0 := by
  have hzero : ∀ rest : {k : Fin n // k ≠ j} → ℝ, Λ n a b (updateCoord j x rest) = 0 := fun rest ↦
    hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨j, by simpa using hx⟩
  simp [siteMarginal_def, hzero]

/-- Joint measurability of `siteMarginal Λ n j` in `(a, b, x) : ℝ × ℝ × ℝ`. -/
theorem IsSiteDensityFamily.measurable_siteMarginal
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} (j : Fin n) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ siteMarginal Λ n j p.1 p.2.1 p.2.2) := by
  have hF : Measurable (fun q : (ℝ × ℝ × ℝ) × ({k : Fin n // k ≠ j} → ℝ) ↦
      Λ n q.1.1 q.1.2.1 (updateCoord j q.1.2.2 q.2)) :=
    (hΛ.measurable n).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
          ((measurable_updateCoord j).comp
            (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))))
  simpa [siteMarginal_def] using hF.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `siteMarginal Λ n j a b` on `ℝ` for fixed boundary parameters `a` and `b`. -/
theorem IsSiteDensityFamily.measurable_siteMarginal_apply
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} (j : Fin n) (a b : ℝ) :
    Measurable (siteMarginal Λ n j a b) :=
  (hΛ.measurable_siteMarginal j).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Lebesgue integrability of `siteMarginal Λ n j a b` on `ℝ` for distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.integrable_siteMarginal
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Integrable (siteMarginal Λ n j a b) volume := by
  have hmp := volume_preserving_singleSliceMeasurableEquiv j
  have hint : Integrable (fun p : ℝ × ({k : Fin n // k ≠ j} → ℝ) ↦
      Λ n a b (singleSliceMeasurableEquiv j p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (singleSliceMeasurableEquiv j).measurableEmbedding).mpr
      (hΛ.integrable ha hb hab)
  have h1 := hint.integral_prod_left
  simp_rw [singleSliceMeasurableEquiv_apply, ← siteMarginal_def] at h1
  exact h1

/-- Unit normalization `∫ x, siteMarginal Λ n j a b x = 1` for distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.integral_siteMarginal_eq_one
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∫ x, siteMarginal Λ n j a b x = 1 := by
  simp_rw [siteMarginal_def, ← integral_updateCoord j (hΛ.integrable ha hb hab)]
  exact hΛ.integral_eq_one (Nat.one_le_of_lt j.isLt) ha hb hab

/-! ### Reversal, prefix/suffix, and two-coordinate Fubini equivalences -/

private def revComplEquiv {n : ℕ} (j : Fin n) :
    {r : Fin n // r ≠ j.rev} ≃ {k : Fin n // k ≠ j} where
  toFun r := ⟨r.1.rev, fun h ↦ r.2 (by simpa using congrArg Fin.rev h)⟩
  invFun k := ⟨k.1.rev, fun h ↦ k.2 (by simpa using congrArg Fin.rev h)⟩
  left_inv r := by ext; simp
  right_inv k := by ext; simp

/-- Reversing coordinates inside the slice integral at `j` shifts the slice index to `j.rev`. -/
theorem integral_updateCoord_comp_rev {n : ℕ} (j : Fin n) (x : ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ rest : {k : Fin n // k ≠ j} → ℝ, f (updateCoord j x rest ∘ Fin.rev)) =
      ∫ rest' : {r : Fin n // r ≠ j.rev} → ℝ, f (updateCoord j.rev x rest') := by
  let e : ({k : Fin n // k ≠ j} → ℝ) ≃ᵐ ({r : Fin n // r ≠ j.rev} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // k ≠ j} ↦ ℝ) (revComplEquiv j)).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : {k : Fin n // k ≠ j} ↦ ℝ)
      (revComplEquiv j)).symm
  have heq : ∀ rest : {k : Fin n // k ≠ j} → ℝ,
      updateCoord j x rest ∘ Fin.rev = updateCoord j.rev x (e rest) := by
    intro rest
    ext r
    by_cases hr : r = j.rev
    · subst hr
      simp
    · have hr' : r.rev ≠ j := fun h ↦ hr (by simpa using congrArg Fin.rev h)
      simp [hr, hr', e, measurableEquiv_piCongrLeft_symm_apply, revComplEquiv]
  simp_rw [heq]
  exact hmp.integral_comp' (fun rest' ↦ f (updateCoord j.rev x rest'))

private def splitCoordEquiv {n : ℕ} (j : Fin n) :
    Fin j.val ⊕ Fin (n - 1 - j.val) ≃ {k : Fin n // k ≠ j} where
  toFun
    | Sum.inl i =>
      ⟨⟨i.val, Nat.lt_trans i.isLt j.isLt⟩,
        fun h ↦ by simp only [Fin.ext_iff] at h; exact Nat.ne_of_lt i.isLt h⟩
    | Sum.inr i =>
      ⟨⟨j.val + 1 + i.val, by omega⟩,
        fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩
  invFun k :=
    if h : k.1.val < j.val then
      Sum.inl ⟨k.1.val, h⟩
    else
      Sum.inr ⟨k.1.val - (j.val + 1), by
        have hlt := k.1.isLt
        have hne : k.1.val ≠ j.val := Fin.val_ne_of_ne k.2
        omega⟩
  left_inv s := by
    rcases s with i | i
    · simp [i.isLt]
    · have hnot : ¬ j.val + 1 + i.val < j.val := by omega
      simp [hnot]
  right_inv k := by
    rcases k with ⟨k, hk⟩
    have hne : k.val ≠ j.val := Fin.val_ne_of_ne hk
    by_cases h : k.val < j.val
    · simp [h]
    · simp only [h, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]
      omega

private noncomputable def prefixSuffixMeasurableEquiv {n : ℕ} (j : Fin n) :
    ({k : Fin n // k ≠ j} → ℝ) ≃ᵐ ((Fin j.val → ℝ) × (Fin (n - 1 - j.val) → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // k ≠ j} ↦ ℝ) (splitCoordEquiv j)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j.val ⊕ Fin (n - 1 - j.val) ↦ ℝ))

private lemma prefixSuffixMeasurableEquiv_apply {n : ℕ} (j : Fin n) (x : ℝ)
    (rest : {k : Fin n // k ≠ j} → ℝ) :
    prefixSuffixMeasurableEquiv j rest =
      (prefixTuple j (updateCoord j x rest), suffixTuple j (updateCoord j x rest)) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have hne : (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n) ≠ j :=
      fun h ↦ by simp only [Fin.ext_iff] at h; exact Nat.ne_of_lt i.isLt h
    change rest (splitCoordEquiv j (Sum.inl i)) = _
    simp [hne, splitCoordEquiv]
  · have hne : (⟨j.val + 1 + i.val, by omega⟩ : Fin n) ≠ j :=
      fun h ↦ by simp only [Fin.ext_iff] at h; omega
    change rest (splitCoordEquiv j (Sum.inr i)) = _
    simp [hne, splitCoordEquiv]

private lemma volume_preserving_prefixSuffixMeasurableEquiv {n : ℕ} (j : Fin n) :
    MeasurePreserving (prefixSuffixMeasurableEquiv j) volume (volume.prod volume) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin n // k ≠ j} ↦ ℝ) (splitCoordEquiv j)).symm
      volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : {k : Fin n // k ≠ j} ↦ ℝ)
      (splitCoordEquiv j)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j.val ⊕ Fin (n - 1 - j.val) ↦ ℝ))
      volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact volume_measurePreserving_sumPiEquivProdPi _
  exact h2.comp h1

/-- Fubini factorization of a prefix-times-suffix product integrated over
`{k : Fin n // k ≠ j} → ℝ`. -/
theorem integral_prefixTuple_mul_suffixTuple_updateCoord {n : ℕ} (j : Fin n)
    (g₁ : (Fin j.val → ℝ) → ℝ) (g₂ : (Fin (n - 1 - j.val) → ℝ) → ℝ) (x : ℝ) :
    (∫ rest : {k : Fin n // k ≠ j} → ℝ,
        g₁ (prefixTuple j (updateCoord j x rest)) *
          g₂ (suffixTuple j (updateCoord j x rest))) =
      (∫ u, g₁ u) * (∫ v, g₂ v) := by
  have hmp := volume_preserving_prefixSuffixMeasurableEquiv j
  have hfun : ∀ rest : {k : Fin n // k ≠ j} → ℝ,
      g₁ (prefixTuple j (updateCoord j x rest)) *
        g₂ (suffixTuple j (updateCoord j x rest)) =
      (fun p : (Fin j.val → ℝ) × (Fin (n - 1 - j.val) → ℝ) ↦ g₁ p.1 * g₂ p.2)
        (prefixSuffixMeasurableEquiv j rest) := fun rest ↦ by
    simp [prefixSuffixMeasurableEquiv_apply j x rest]
  simp_rw [hfun]
  exact (hmp.integral_comp' (fun p ↦ g₁ p.1 * g₂ p.2)).trans (integral_prod_mul g₁ g₂)

/-- Integrability of a prefix-times-suffix product over `{k : Fin n // k ≠ j} → ℝ` when each factor
is integrable on its sub-tuple space. -/
theorem integrable_prefixTuple_mul_suffixTuple_updateCoord {n : ℕ} (j : Fin n)
    {g₁ : (Fin j.val → ℝ) → ℝ} {g₂ : (Fin (n - 1 - j.val) → ℝ) → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) (x : ℝ) :
    Integrable (fun rest : {k : Fin n // k ≠ j} → ℝ ↦
      g₁ (prefixTuple j (updateCoord j x rest)) *
        g₂ (suffixTuple j (updateCoord j x rest))) volume := by
  have hmp := volume_preserving_prefixSuffixMeasurableEquiv j
  have hfun : (fun rest : {k : Fin n // k ≠ j} → ℝ ↦
      g₁ (prefixTuple j (updateCoord j x rest)) *
        g₂ (suffixTuple j (updateCoord j x rest))) =
      (fun p : (Fin j.val → ℝ) × (Fin (n - 1 - j.val) → ℝ) ↦ g₁ p.1 * g₂ p.2) ∘
        prefixSuffixMeasurableEquiv j := by
    ext rest
    simp [prefixSuffixMeasurableEquiv_apply j x rest]
  rw [hfun]
  exact (hmp.integrable_comp_emb (prefixSuffixMeasurableEquiv j).measurableEmbedding).mpr
    (hg₁.mul_prod hg₂)

private def twoCoordRestEquiv {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    {s : {r : Fin n // r ≠ k} // s ≠ ⟨j, hjk⟩} ≃ {r : Fin n // r ≠ j ∧ r ≠ k} where
  toFun s := ⟨s.1.1, ⟨fun h ↦ s.2 (Subtype.ext h), s.1.2⟩⟩
  invFun r := ⟨⟨r.1, r.2.2⟩, fun h ↦ r.2.1 (congrArg Subtype.val h)⟩
  left_inv s := by ext; rfl
  right_inv r := by ext; rfl

/-- When the slice `rest ↦ f (updateCoord k y rest)` is integrable, integrating out a second
coordinate `j ≠ k` expresses the `k`-slice integral as an iterated integral over `x` and `rest2`. -/
theorem integral_updateCoord_eq_integral_updateTwoCoords {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (y : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable (fun rest : {r : Fin n // r ≠ k} → ℝ ↦ f (updateCoord k y rest)) volume) :
    (∫ rest : {r : Fin n // r ≠ k} → ℝ, f (updateCoord k y rest)) =
      ∫ x : ℝ, ∫ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ, f (updateTwoCoords j k x y rest2) := by
  let j' : {r : Fin n // r ≠ k} := ⟨j, hjk⟩
  let e1 := singleSliceMeasurableEquiv j'
  let e2 : ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) ≃ᵐ
      ({s : {r : Fin n // r ≠ k} // s ≠ j'} → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {r : Fin n // r ≠ j ∧ r ≠ k} ↦ ℝ)
      (twoCoordRestEquiv hjk)).symm
  let e : ℝ × ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) ≃ᵐ ({r : Fin n // r ≠ k} → ℝ) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e2).trans e1
  have hmp2 : MeasurePreserving e2 volume volume :=
    (volume_measurePreserving_piCongrLeft _ (twoCoordRestEquiv hjk)).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_singleSliceMeasurableEquiv j').comp ((MeasurePreserving.id volume).prod hmp2)
  have heval : ∀ p : ℝ × ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ),
      updateCoord k y (e p) = updateTwoCoords j k p.1 y p.2 := by
    intro ⟨x, rest2⟩
    ext r
    by_cases hrk : r = k
    · subst hrk
      simp [updateTwoCoords_second hjk]
    · have he1 : e (x, rest2) ⟨r, hrk⟩ =
          if h : (⟨r, hrk⟩ : {r : Fin n // r ≠ k}) = j' then x else e2 rest2 ⟨⟨r, hrk⟩, h⟩ :=
        singleSliceMeasurableEquiv_apply_generic j' (x, e2 rest2) ⟨r, hrk⟩
      by_cases hrj : r = j
      · subst hrj
        simp [hjk, he1, j']
      · have hsne : (⟨r, hrk⟩ : {r : Fin n // r ≠ k}) ≠ j' :=
          fun h ↦ hrj (congrArg Subtype.val h)
        simp [hrk, hrj, hsne, he1, e2, measurableEquiv_piCongrLeft_symm_apply, twoCoordRestEquiv]
  have hint : Integrable (fun p : ℝ × ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) ↦
      f (updateCoord k y (e p))) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hf
  rw [← hmp.integral_comp' (fun rest ↦ f (updateCoord k y rest)), integral_prod _ hint]
  simp_rw [heval]

private def splitTwoCoordsEquivGt {n : ℕ} (j : Fin n) (m : Fin (n - 1 - j.val)) :
    Fin j.val ⊕ {s : Fin (n - 1 - j.val) // s ≠ m} ≃
      {r : Fin n // r ≠ j ∧ r ≠ ⟨j.val + 1 + m.val, by omega⟩} where
  toFun
    | Sum.inl i =>
      ⟨⟨i.val, Nat.lt_trans i.isLt j.isLt⟩,
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; exact Nat.ne_of_lt i.isLt h,
          fun h ↦ by simp only [Fin.ext_iff] at h; omega⟩⟩
    | Sum.inr s =>
      ⟨⟨j.val + 1 + s.1.val, by have := s.1.isLt; omega⟩,
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
          fun h ↦ s.2 (Fin.ext (by simp only [Fin.ext_iff] at h; omega))⟩⟩
  invFun r :=
    if h : r.1.val < j.val then
      Sum.inl ⟨r.1.val, h⟩
    else
      Sum.inr ⟨⟨r.1.val - (j.val + 1), by
        have := r.1.isLt
        have := Fin.val_ne_of_ne r.2.1
        omega⟩, fun hm ↦ r.2.2 <| Fin.ext <| by
          have := r.1.isLt
          have := Fin.val_ne_of_ne r.2.1
          simp only [Fin.ext_iff] at hm ⊢
          omega⟩
  left_inv u := by
    rcases u with i | s
    · simp [i.isLt]
    · have hnot : ¬ j.val + 1 + s.1.val < j.val := by omega
      simp [hnot]
  right_inv r := by
    rcases r with ⟨r, hrj, hrk⟩
    have hnej : r.val ≠ j.val := Fin.val_ne_of_ne hrj
    by_cases h : r.val < j.val
    · simp [h]
    · simp only [h, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]
      omega

/-- Fubini factorization over `{r : Fin n // r ≠ j ∧ r ≠ k} → ℝ` when `k = j + 1 + m > j` lies in
the suffix block of `j`. -/
theorem integral_prefixTuple_mul_suffixTuple_updateTwoCoords_gt
    {n : ℕ} (j : Fin n) (m : Fin (n - 1 - j.val))
    (g₁ : (Fin j.val → ℝ) → ℝ) (g₂ : (Fin (n - 1 - j.val) → ℝ) → ℝ) (x y : ℝ) :
    (∫ rest2 : {r : Fin n // r ≠ j ∧ r ≠ ⟨j.val + 1 + m.val, by omega⟩} → ℝ,
        g₁ (prefixTuple j (updateTwoCoords j ⟨j.val + 1 + m.val, by omega⟩ x y rest2)) *
          g₂ (suffixTuple j (updateTwoCoords j ⟨j.val + 1 + m.val, by omega⟩ x y rest2))) =
      (∫ u, g₁ u) *
        (∫ restSuf : {s : Fin (n - 1 - j.val) // s ≠ m} → ℝ, g₂ (updateCoord m y restSuf)) := by
  let k : Fin n := ⟨j.val + 1 + m.val, by omega⟩
  let eqv := splitTwoCoordsEquivGt j m
  let e : ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) ≃ᵐ
      ((Fin j.val → ℝ) × ({s : Fin (n - 1 - j.val) // s ≠ m} → ℝ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {r : Fin n // r ≠ j ∧ r ≠ k} ↦ ℝ) eqv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi _)
  have hmp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 := (volume_measurePreserving_piCongrLeft
      (fun _ : {r : Fin n // r ≠ j ∧ r ≠ k} ↦ ℝ) eqv).symm
    have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin j.val ⊕ {s : Fin (n - 1 - j.val) // s ≠ m} ↦ ℝ))
        volume (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact volume_measurePreserving_sumPiEquivProdPi _
    exact h2.comp h1
  have hpre : ∀ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      prefixTuple j (updateTwoCoords j k x y rest2) = (e rest2).1 := by
    intro rest2
    ext i
    have hrj : (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n) ≠ j :=
      fun h ↦ by simp only [Fin.ext_iff] at h; exact Nat.ne_of_lt i.isLt h
    have hrk : (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n) ≠ k :=
      fun h ↦ by simp only [Fin.ext_iff, k] at h; have := i.isLt; omega
    change _ = rest2 (eqv (Sum.inl i))
    simp [hrj, hrk, eqv, splitTwoCoordsEquivGt]
  have hsuf : ∀ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      suffixTuple j (updateTwoCoords j k x y rest2) = updateCoord m y (e rest2).2 := by
    intro rest2
    ext i
    by_cases him : i = m
    · subst him
      have hjk : j ≠ k := fun h ↦ by simp only [Fin.ext_iff, k] at h; omega
      simp [k, updateTwoCoords_second hjk]
    · have hrj : (⟨j.val + 1 + i.val, by omega⟩ : Fin n) ≠ j :=
        fun h ↦ by simp only [Fin.ext_iff] at h; omega
      have hrk : (⟨j.val + 1 + i.val, by omega⟩ : Fin n) ≠ k :=
        fun h ↦ him (Fin.ext (by simp only [Fin.ext_iff, k] at h; omega))
      rw [updateCoord_of_ne m y (e rest2).2 him]
      change _ = rest2 (eqv (Sum.inr ⟨i, him⟩))
      simp [hrj, hrk, eqv, splitTwoCoordsEquivGt]
  have hfun : ∀ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      g₁ (prefixTuple j (updateTwoCoords j k x y rest2)) *
        g₂ (suffixTuple j (updateTwoCoords j k x y rest2)) =
      (fun p : (Fin j.val → ℝ) × ({s : Fin (n - 1 - j.val) // s ≠ m} → ℝ) ↦
        g₁ p.1 * g₂ (updateCoord m y p.2)) (e rest2) := fun rest2 ↦ by
    simp [hpre, hsuf]
  change (∫ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      g₁ (prefixTuple j (updateTwoCoords j k x y rest2)) *
        g₂ (suffixTuple j (updateTwoCoords j k x y rest2))) = _
  simp_rw [hfun]
  exact (hmp.integral_comp' (fun p ↦ g₁ p.1 * g₂ (updateCoord m y p.2))).trans
    (integral_prod_mul g₁ (fun restSuf ↦ g₂ (updateCoord m y restSuf)))

private def splitTwoCoordsEquivLt {n : ℕ} (j : Fin n) (m : Fin j.val) :
    {s : Fin j.val // s ≠ m} ⊕ Fin (n - 1 - j.val) ≃
      {r : Fin n // r ≠ j ∧ r ≠ ⟨m.val, Nat.lt_trans m.isLt j.isLt⟩} where
  toFun
    | Sum.inl s =>
      ⟨⟨s.1.val, Nat.lt_trans s.1.isLt j.isLt⟩,
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; exact Nat.ne_of_lt s.1.isLt h,
          fun h ↦ s.2 (Fin.ext (by simp only [Fin.ext_iff] at h; exact h))⟩⟩
    | Sum.inr i =>
      ⟨⟨j.val + 1 + i.val, by omega⟩,
        ⟨fun h ↦ by simp only [Fin.ext_iff] at h; omega,
          fun h ↦ by simp only [Fin.ext_iff] at h; have := m.isLt; omega⟩⟩
  invFun r :=
    if h : r.1.val < j.val then
      Sum.inl ⟨⟨r.1.val, h⟩,
        fun hm ↦ r.2.2 (Fin.ext (by simp only [Fin.ext_iff] at hm ⊢; exact hm))⟩
    else
      Sum.inr ⟨r.1.val - (j.val + 1), by
        have := r.1.isLt
        have := Fin.val_ne_of_ne r.2.1
        omega⟩
  left_inv u := by
    rcases u with s | i
    · simp [s.1.isLt]
    · have hnot : ¬ j.val + 1 + i.val < j.val := by omega
      simp [hnot]
  right_inv r := by
    rcases r with ⟨r, hrj, hrk⟩
    have hnej : r.val ≠ j.val := Fin.val_ne_of_ne hrj
    by_cases h : r.val < j.val
    · simp [h]
    · simp only [h, ↓reduceDIte, Subtype.mk.injEq, Fin.ext_iff]
      omega

/-- Fubini factorization over `{r : Fin n // r ≠ j ∧ r ≠ k} → ℝ` when `k = m < j` lies inside
the prefix block of `j`. -/
theorem integral_prefixTuple_mul_suffixTuple_updateTwoCoords_lt
    {n : ℕ} (j : Fin n) (m : Fin j.val)
    (g₁ : (Fin j.val → ℝ) → ℝ) (g₂ : (Fin (n - 1 - j.val) → ℝ) → ℝ) (x y : ℝ) :
    (∫ rest2 : {r : Fin n // r ≠ j ∧ r ≠ ⟨m.val, Nat.lt_trans m.isLt j.isLt⟩} → ℝ,
        g₁ (prefixTuple j (updateTwoCoords j ⟨m.val, Nat.lt_trans m.isLt j.isLt⟩ x y rest2)) *
          g₂ (suffixTuple j (updateTwoCoords j ⟨m.val, Nat.lt_trans m.isLt j.isLt⟩ x y rest2))) =
      (∫ restPre : {s : Fin j.val // s ≠ m} → ℝ, g₁ (updateCoord m y restPre)) *
        (∫ v, g₂ v) := by
  let k : Fin n := ⟨m.val, Nat.lt_trans m.isLt j.isLt⟩
  let eqv := splitTwoCoordsEquivLt j m
  let e : ({r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) ≃ᵐ
      (({s : Fin j.val // s ≠ m} → ℝ) × (Fin (n - 1 - j.val) → ℝ)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : {r : Fin n // r ≠ j ∧ r ≠ k} ↦ ℝ) eqv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi _)
  have hmp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 := (volume_measurePreserving_piCongrLeft
      (fun _ : {r : Fin n // r ≠ j ∧ r ≠ k} ↦ ℝ) eqv).symm
    have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : {s : Fin j.val // s ≠ m} ⊕ Fin (n - 1 - j.val) ↦ ℝ))
        volume (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact volume_measurePreserving_sumPiEquivProdPi _
    exact h2.comp h1
  have hpre : ∀ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      prefixTuple j (updateTwoCoords j k x y rest2) = updateCoord m y (e rest2).1 := by
    intro rest2
    ext i
    by_cases him : i = m
    · subst him
      have hjk : j ≠ k := fun h ↦ by
        simp only [Fin.ext_iff, k] at h; exact Nat.ne_of_lt i.isLt h.symm
      simp [k, updateTwoCoords_second hjk]
    · have hrj : (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n) ≠ j :=
        fun h ↦ by simp only [Fin.ext_iff] at h; exact Nat.ne_of_lt i.isLt h
      have hrk : (⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ : Fin n) ≠ k :=
        fun h ↦ him (Fin.ext (by simp only [Fin.ext_iff, k] at h; exact h))
      rw [updateCoord_of_ne m y (e rest2).1 him]
      change _ = rest2 (eqv (Sum.inl ⟨i, him⟩))
      simp [hrj, hrk, eqv, splitTwoCoordsEquivLt]
  have hsuf : ∀ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      suffixTuple j (updateTwoCoords j k x y rest2) = (e rest2).2 := by
    intro rest2
    ext i
    have hrj : (⟨j.val + 1 + i.val, by omega⟩ : Fin n) ≠ j :=
      fun h ↦ by simp only [Fin.ext_iff] at h; omega
    have hrk : (⟨j.val + 1 + i.val, by omega⟩ : Fin n) ≠ k :=
      fun h ↦ by simp only [Fin.ext_iff, k] at h; have := m.isLt; omega
    change _ = rest2 (eqv (Sum.inr i))
    simp [hrj, hrk, eqv, splitTwoCoordsEquivLt]
  have hfun : ∀ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      g₁ (prefixTuple j (updateTwoCoords j k x y rest2)) *
        g₂ (suffixTuple j (updateTwoCoords j k x y rest2)) =
      (fun p : ({s : Fin j.val // s ≠ m} → ℝ) × (Fin (n - 1 - j.val) → ℝ) ↦
        g₁ (updateCoord m y p.1) * g₂ p.2) (e rest2) := fun rest2 ↦ by
    simp [hpre, hsuf]
  change (∫ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
      g₁ (prefixTuple j (updateTwoCoords j k x y rest2)) *
        g₂ (suffixTuple j (updateTwoCoords j k x y rest2))) = _
  simp_rw [hfun]
  exact (hmp.integral_comp' (fun p ↦ g₁ (updateCoord m y p.1) * g₂ p.2)).trans
    (integral_prod_mul (fun restPre ↦ g₁ (updateCoord m y restPre)) g₂)

/-! ### Globalized Markov equation and slice integrability -/

/-- Under `IsSiteDensityFamily Λ` and `HasTwoSidedMarkovEq Λ`, the multiplicative Markov
factorization holds for **every** tuple `θ : Fin n → ℝ` (both inside and outside
`(Set.uIoo a b)^n`). -/
theorem IsSiteDensityFamily.markov_eq_all {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hM : HasTwoSidedMarkovEq Λ)
    {n : ℕ} (j : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (θ : Fin n → ℝ) :
    Λ n a b θ =
      siteMarginal Λ n j a b (θ j) *
        Λ j.val a (θ j) (prefixTuple j θ) *
        Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) := by
  by_cases hθ : ∀ i, θ i ∈ Set.uIoo a b
  · exact hM.apply j ha hb hab hθ
  · push Not at hθ
    rw [hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab hθ]
    by_cases hθj : θ j ∈ Set.uIoo a b
    · obtain ⟨i, hi⟩ := hθ
      have hij : i ≠ j := fun h ↦ hi (h ▸ hθj)
      have hpos : 0 < θ j := pos_of_mem_uIoo ha hb hθj
      have hane : a ≠ θ j := ne_left_of_mem_uIoo hθj
      have hbne : θ j ≠ b := ne_right_of_mem_uIoo hθj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hilt | hjlt
      · have hpre : prefixTuple j θ ⟨i.val, hilt⟩ ∉ Set.uIoo a (θ j) := by
          rw [prefixTuple_apply]
          exact fun hm ↦ hi (uIoo_left_subset_of_mem_uIoo hθj hm)
        rw [hΛ.apply_eq_zero_of_notMem_uIoo ha hpos hane ⟨⟨i.val, hilt⟩, hpre⟩]
        simp
      · let q : Fin (n - 1 - j.val) := ⟨i.val - (j.val + 1), by omega⟩
        have hq : suffixTuple j θ q = θ i := by
          rw [suffixTuple_apply]
          congr 1
          ext
          dsimp [q]
          omega
        have hsuf : suffixTuple j θ q ∉ Set.uIoo (θ j) b := by
          rw [hq]
          exact fun hm ↦ hi (uIoo_right_subset_of_mem_uIoo hθj hm)
        rw [hΛ.apply_eq_zero_of_notMem_uIoo hpos hb hbne ⟨q, hsuf⟩]
        simp
    · rw [hΛ.siteMarginal_eq_zero_of_notMem_uIoo j ha hb hab hθj]
      simp

/-- Under `IsSiteDensityFamily Λ` and `HasTwoSidedMarkovEq Λ`, every single-coordinate slice
`rest ↦ Λ n a b (updateCoord k y rest)` is Lebesgue integrable on `{r : Fin n // r ≠ k} → ℝ`
(pointwise for every `y : ℝ`). -/
theorem IsSiteDensityFamily.integrable_updateCoord_of_markov
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hM : HasTwoSidedMarkovEq Λ)
    {n : ℕ} (k : Fin n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (y : ℝ) :
    Integrable (fun rest : {r : Fin n // r ≠ k} → ℝ ↦ Λ n a b (updateCoord k y rest)) volume := by
  by_cases hy : y ∈ Set.uIoo a b
  · have hypos : 0 < y := pos_of_mem_uIoo ha hb hy
    have hane : a ≠ y := ne_left_of_mem_uIoo hy
    have hbne : y ≠ b := ne_right_of_mem_uIoo hy
    have hfun : (fun rest : {r : Fin n // r ≠ k} → ℝ ↦ Λ n a b (updateCoord k y rest)) =
        fun rest ↦ siteMarginal Λ n k a b y *
          (Λ k.val a y (prefixTuple k (updateCoord k y rest)) *
            Λ (n - 1 - k.val) y b (suffixTuple k (updateCoord k y rest))) := by
      ext rest
      simpa [mul_assoc] using hΛ.markov_eq_all hM k ha hb hab (updateCoord k y rest)
    rw [hfun]
    exact (integrable_prefixTuple_mul_suffixTuple_updateCoord k
      (hΛ.integrable ha hypos hane) (hΛ.integrable hypos hb hbne) y).const_mul _
  · have hzero : (fun rest : {r : Fin n // r ≠ k} → ℝ ↦ Λ n a b (updateCoord k y rest)) =
        fun _ ↦ 0 := by
      ext rest
      exact hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨k, by simpa using hy⟩
    rw [hzero]
    exact integrable_zero _ _ _

/-- Under `IsSiteDensityFamily Λ` and `HasTwoSidedMarkovEq Λ`, for any `j ≠ k` and any `y : ℝ`,
the $k$-th marginal `siteMarginal Λ n k a b y` splits as an iterated integral over coordinate `j`
and the remaining `n - 2` coordinates. -/
theorem IsSiteDensityFamily.siteMarginal_eq_integral_updateTwoCoords
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hM : HasTwoSidedMarkovEq Λ)
    {n : ℕ} {j k : Fin n} (hjk : j ≠ k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (y : ℝ) :
    siteMarginal Λ n k a b y =
      ∫ x : ℝ, ∫ rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ,
        Λ n a b (updateTwoCoords j k x y rest2) := by
  rw [siteMarginal_def]
  exact integral_updateCoord_eq_integral_updateTwoCoords hjk y
    (hΛ.integrable_updateCoord_of_markov hM k ha hb hab y)

end Papers.arxiv_2411_11425

end
