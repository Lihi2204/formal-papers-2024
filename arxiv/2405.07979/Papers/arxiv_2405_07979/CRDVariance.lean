module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v1),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07979.CRDBias
public import Papers.arxiv_2405_07979.GeneralBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completely Randomized Designs: Negative Covariance, Variance Proxy, and Variance Bounds

Pairwise treatment-indicator covariance under `CRD(k)`, weak and strict negative covariance for
cluster-disjoint neighborhoods (`lem:crd_var_neg_corr`), exact and bounded variance proxies
`clusterGammaParam` and `gammaParam` (`lem:unit_crd_gamma`), and the `maxOutDegree` /
`maxInDegree` variance bounds (`cor:crd_var_bound`), with a joint `Fin 6` witness (`a2_CRD.tex`).
All proofs rely only on standard Lean axioms.

## Source correspondence & errata

* `a2_CRD.tex` (`arXiv:2405.07979v1`): `eq:covar_with_exp_prod`,
  `lem:crd_var_neg_corr`, `lem:unit_crd_gamma`, `cor:crd_var_bound`. In `a2_CRD.tex:408-417`,
  `γ_i` includes the `|C_i^1| = |C(N_i)| + 1` factor omitted in `5_variance.tex:13`; this module
  provides `card_mul_clusterGammaParam_sq_crd_eq` and both the `cBound^2` and `cBound^3` bounds.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

private lemma memLp_of_fintype {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω}
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ := by
  cases nonempty_fintype Ω
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ ω : Ω, ‖f ω‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

section CRDCovariance

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma parts_ge_two {C : Finpartition (Finset.univ : Finset V)} {K₁ K₂ : C.parts}
    (h : K₁ ≠ K₂) : 2 ≤ #C.parts := by
  rw [← Fintype.card_coe]; exact (Finset.card_pair h).symm.trans_le (Finset.card_le_univ _)

private lemma integral_prod_treatInd_finset_crd {C : Finpartition (Finset.univ : Finset V)}
    {k : ℕ} (hk : k ≤ #C.parts) (S : Finset C.parts) :
    ∫ w, (∏ K ∈ S, treatInd (w K)) ∂crdClusterMeasure C k =
      ∏ l ∈ Finset.range #S, ((k : ℝ) - l) / ((#C.parts : ℝ) - l) := by
  let A : Finset (Finset V) := S.image Subtype.val
  have hA : A ⊆ C.parts := Finset.image_subset_iff.mpr fun K _ ↦ K.2
  have hprod : ∀ w : C.parts → Bool,
      (∏ K ∈ S, treatInd (w K)) = ∏ K ∈ A.attach, treatInd (w ⟨K.1, hA K.2⟩) := fun w ↦
    Finset.prod_bij (fun K hK ↦ (⟨K.1, Finset.mem_image_of_mem _ hK⟩ : A))
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : A ↦ x.1) h))
      (fun ⟨_, hKA⟩ _ ↦ let ⟨K', hK', hK'eq⟩ := Finset.mem_image.mp hKA;
        ⟨K', hK', Subtype.ext hK'eq⟩)
      (fun _ _ ↦ rfl)
  simp_rw [hprod]
  rw [integral_prod_treatInd_crdClusterMeasure_eq_prod hk hA,
    Finset.card_image_of_injective S Subtype.val_injective]

private lemma integral_treatInd_one_crd {C : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hk : k ≤ #C.parts) (K : C.parts) :
    ∫ w, treatInd (w K) ∂crdClusterMeasure C k = (k : ℝ) / (#C.parts : ℝ) := by
  simpa using integral_prod_treatInd_finset_crd hk {K}

private lemma integral_treatInd_two_crd {C : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hk : k ≤ #C.parts) {K₁ K₂ : C.parts} (h12 : K₁ ≠ K₂) :
    ∫ w, treatInd (w K₁) * treatInd (w K₂) ∂crdClusterMeasure C k =
      (k : ℝ) * ((k : ℝ) - 1) / ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1)) := by
  have hS := integral_prod_treatInd_finset_crd hk ({K₁, K₂} : Finset C.parts)
  rw [Finset.card_pair h12, Finset.prod_range_succ, Finset.prod_range_one] at hS
  rw [show (fun w : C.parts → Bool ↦ treatInd (w K₁) * treatInd (w K₂)) =
      fun w ↦ ∏ K ∈ ({K₁, K₂} : Finset C.parts), treatInd (w K) from
    funext fun w ↦ by simp [Finset.prod_insert, h12], hS]
  simp [div_mul_div_comm]

private lemma integral_treatInd_three_crd {C : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hk : k ≤ #C.parts) {K₁ K₂ K₃ : C.parts} (h12 : K₁ ≠ K₂) (h13 : K₁ ≠ K₃) (h23 : K₂ ≠ K₃) :
    ∫ w, treatInd (w K₁) * treatInd (w K₂) * treatInd (w K₃) ∂crdClusterMeasure C k =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
        ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2)) := by
  have hS := integral_prod_treatInd_finset_crd hk ({K₁, K₂, K₃} : Finset C.parts)
  have h1m : K₁ ∉ ({K₂, K₃} : Finset C.parts) := by simp [h12, h13]
  rw [Finset.card_insert_of_notMem h1m, Finset.card_pair h23,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hS
  rw [show (fun w : C.parts → Bool ↦ treatInd (w K₁) * treatInd (w K₂) * treatInd (w K₃)) =
      fun w ↦ ∏ K ∈ ({K₁, K₂, K₃} : Finset C.parts), treatInd (w K) from
    funext fun w ↦ by simp [Finset.prod_insert, h1m, h23, mul_assoc], hS]
  simp [div_mul_div_comm]

private lemma integral_treatInd_four_crd {C : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hk : k ≤ #C.parts) {K₁ K₂ K₃ K₄ : C.parts} (h12 : K₁ ≠ K₂) (h13 : K₁ ≠ K₃)
    (h14 : K₁ ≠ K₄) (h23 : K₂ ≠ K₃) (h24 : K₂ ≠ K₄) (h34 : K₃ ≠ K₄) :
    ∫ w, treatInd (w K₁) * treatInd (w K₂) * treatInd (w K₃) * treatInd (w K₄)
        ∂crdClusterMeasure C k =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) /
        ((#C.parts : ℝ) * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2) *
          ((#C.parts : ℝ) - 3)) := by
  have hS := integral_prod_treatInd_finset_crd hk ({K₁, K₂, K₃, K₄} : Finset C.parts)
  have h1m : K₁ ∉ ({K₂, K₃, K₄} : Finset C.parts) := by simp [h12, h13, h14]
  have h2m : K₂ ∉ ({K₃, K₄} : Finset C.parts) := by simp [h23, h24]
  rw [Finset.card_insert_of_notMem h1m, Finset.card_insert_of_notMem h2m, Finset.card_pair h34,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one] at hS
  rw [show (fun w : C.parts → Bool ↦
      treatInd (w K₁) * treatInd (w K₂) * treatInd (w K₃) * treatInd (w K₄)) =
      fun w ↦ ∏ K ∈ ({K₁, K₂, K₃, K₄} : Finset C.parts), treatInd (w K) from
    funext fun w ↦ by simp [Finset.prod_insert, h1m, h2m, h34, mul_assoc], hS]
  simp [div_mul_div_comm]

/-- Pairwise covariance of distinct cluster treatment indicators under `CRD(k)` (`0 < k < m`):
`cov(w_{K₁}, w_{K₂}) = -k (m - k) / (m^2 (m - 1)) < 0` (`a2_CRD.tex:281`). -/
theorem covariance_treatInd_crdClusterMeasure_ne
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) {K₁ K₂ : C.parts} (hK : K₁ ≠ K₂) :
    covariance (fun w ↦ treatInd (w K₁)) (fun w ↦ treatInd (w K₂)) (crdClusterMeasure C k) =
      -(k : ℝ) * ((#C.parts : ℝ) - k) / ((#C.parts : ℝ) ^ 2 * ((#C.parts : ℝ) - 1)) ∧
      covariance (fun w ↦ treatInd (w K₁)) (fun w ↦ treatInd (w K₂))
        (crdClusterMeasure C k) < 0 := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (parts_ge_two hK); linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < (#C.parts : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have heq : covariance (fun w ↦ treatInd (w K₁)) (fun w ↦ treatInd (w K₂))
      (crdClusterMeasure C k) =
      -(k : ℝ) * ((#C.parts : ℝ) - k) / ((#C.parts : ℝ) ^ 2 * ((#C.parts : ℝ) - 1)) := by
    rw [covariance_eq_sub (memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    change (∫ w, treatInd (w K₁) * treatInd (w K₂) ∂crdClusterMeasure C k) -
      (∫ w, treatInd (w K₁) ∂crdClusterMeasure C k) *
        (∫ w, treatInd (w K₂) ∂crdClusterMeasure C k) = _
    rw [integral_treatInd_two_crd (le_of_lt hkm) hK, integral_treatInd_one_crd (le_of_lt hkm) K₁,
      integral_treatInd_one_crd (le_of_lt hkm) K₂]
    field_simp [hm_pos.ne', hm1_pos.ne']; ring
  exact ⟨heq, heq ▸ div_neg_of_neg_of_pos (by nlinarith) (by positivity)⟩

end CRDCovariance

section Lemma9

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma ne_of_disjoint {α : Type*} {A B : Finset α} (h : Disjoint A B) {x y : α}
    (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun hxy ↦ Finset.disjoint_left.mp h hx (hxy ▸ hy)

private noncomputable def crdCenteredSum (C : Finpartition (Finset.univ : Finset V)) (k : ℕ)
    (A : Finset C.parts) (w : C.parts → Bool) : ℝ :=
  ∑ K ∈ A, (treatInd (w K) - (k : ℝ) / (#C.parts : ℝ))

private noncomputable def crdAlpha (m k d : ℝ) : ℝ :=
  m ^ 2 * (m - 1) / (k * (m - k) * (m - d))

private lemma integral_crdCentered_mul_crdCentered
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {K₁ K₂ : C.parts} (hK : K₁ ≠ K₂) :
    ∫ w, (treatInd (w K₁) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w K₂) - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
      -(k : ℝ) * ((#C.parts : ℝ) - k) / ((#C.parts : ℝ) ^ 2 * ((#C.parts : ℝ) - 1)) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (parts_ge_two hK); linarith
  let p : ℝ := (k : ℝ) / (#C.parts : ℝ)
  rw [show (fun w : C.parts → Bool ↦ (treatInd (w K₁) - p) * (treatInd (w K₂) - p)) =
      fun w ↦ treatInd (w K₁) * treatInd (w K₂) - p * treatInd (w K₁) - p * treatInd (w K₂) +
        p ^ 2 from funext fun _ ↦ by ring]
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_treatInd_two_crd (le_of_lt hkm) hK, integral_treatInd_one_crd (le_of_lt hkm)]
  dsimp only [p]; field_simp [hm_ne, hm1_ne]; ring

private lemma integral_crdCenteredSum_mul_crdCenteredSum_neg
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {A B : Finset C.parts} (hDisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∫ w, crdCenteredSum C k A w * crdCenteredSum C k B w ∂crdClusterMeasure C k < 0 := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  rw [show (fun w ↦ crdCenteredSum C k A w * crdCenteredSum C k B w) = fun w ↦ ∑ K₁ ∈ A,
      ∑ K₂ ∈ B, (treatInd (w K₁) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w K₂) - (k : ℝ) / (#C.parts : ℝ)) from funext fun w ↦ by
    simp only [crdCenteredSum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  rw [Finset.sum_congr rfl fun K₁ h1 ↦ Finset.sum_congr rfl fun K₂ h2 ↦
      integral_crdCentered_mul_crdCentered hk0 hkm (ne_of_disjoint hDisj h1 h2)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨K₁, h1⟩ := hA; obtain ⟨K₂, h2⟩ := hB
  have ha_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨K₁, h1⟩)
  have hb_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨K₂, h2⟩)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < (#C.parts : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (parts_ge_two (ne_of_disjoint hDisj h1 h2)); linarith
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  exact mul_neg_of_pos_of_neg ha_pos (mul_neg_of_pos_of_neg hb_pos
    (div_neg_of_neg_of_pos (by nlinarith) (by positivity)))

private lemma integral_treatInd_mul_crdCentered_self
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {C₀ h' : C.parts} (hC : C₀ ≠ h') :
    ∫ w, treatInd (w h') * (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w h') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
      -(k : ℝ) * ((#C.parts : ℝ) - k) ^ 2 / ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (parts_ge_two hC); linarith
  let p : ℝ := (k : ℝ) / (#C.parts : ℝ)
  rw [show (fun w : C.parts → Bool ↦ treatInd (w h') * (treatInd (w C₀) - p) *
      (treatInd (w h') - p)) =
      fun w ↦ (1 - p) * (treatInd (w C₀) * treatInd (w h')) - p * (1 - p) * treatInd (w h') from
    funext fun w ↦ by
      calc treatInd (w h') * (treatInd (w C₀) - p) * (treatInd (w h') - p)
          = (treatInd (w h') * treatInd (w h')) * (treatInd (w C₀) - p) -
              p * treatInd (w h') * (treatInd (w C₀) - p) := by ring
        _ = _ := by rw [treatInd_mul_self]; ring]
  simp only [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_treatInd_two_crd (le_of_lt hkm) hC, integral_treatInd_one_crd (le_of_lt hkm)]
  dsimp only [p]; field_simp [hm_ne, hm1_ne]; ring

private lemma integral_treatInd_mul_crdCentered_ne
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {h' C₀ C₀' : C.parts} (h1 : h' ≠ C₀) (h2 : h' ≠ C₀') (h3 : C₀ ≠ C₀') :
    ∫ w, treatInd (w h') * (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
      -(k : ℝ) * ((#C.parts : ℝ) - k) * ((#C.parts : ℝ) * k - 2 * (#C.parts : ℝ) + 2 * k) /
        ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2)) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm3 : 3 ≤ #C.parts := by
    have h1m : h' ∉ ({C₀, C₀'} : Finset C.parts) := by simp [h1, h2]
    have hle : #({h', C₀, C₀'} : Finset C.parts) ≤ Fintype.card C.parts := Finset.card_le_univ _
    rwa [Finset.card_insert_of_notMem h1m, Finset.card_pair h3, Fintype.card_coe] at hle
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith
  have hm2_ne : (#C.parts : ℝ) - 2 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith
  let p : ℝ := (k : ℝ) / (#C.parts : ℝ)
  rw [show (fun w : C.parts → Bool ↦ treatInd (w h') * (treatInd (w C₀) - p) *
      (treatInd (w C₀') - p)) =
      fun w ↦ treatInd (w h') * treatInd (w C₀) * treatInd (w C₀') -
        p * (treatInd (w h') * treatInd (w C₀)) - p * (treatInd (w h') * treatInd (w C₀')) +
        p ^ 2 * treatInd (w h') from funext fun _ ↦ by ring]
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_treatInd_three_crd (le_of_lt hkm) h1 h2 h3,
    integral_treatInd_two_crd (le_of_lt hkm) h1, integral_treatInd_two_crd (le_of_lt hkm) h2,
    integral_treatInd_one_crd (le_of_lt hkm)]
  dsimp only [p]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring

private lemma integral_treatInd_mul_crdCenteredSum_neg
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {A B : Finset C.parts} (hDisj : Disjoint A B) (hA : A.Nonempty) {h' : C.parts}
    (hh' : h' ∈ B) :
    ∫ w, treatInd (w h') * crdCenteredSum C k A w * crdCenteredSum C k B w
      ∂crdClusterMeasure C k < 0 := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  rw [show (fun w ↦ treatInd (w h') * crdCenteredSum C k A w * crdCenteredSum C k B w) =
      fun w ↦ ∑ C₀ ∈ A, ∑ C₀' ∈ B, treatInd (w h') *
        (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) from funext fun w ↦ by
    simp only [crdCenteredSum, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  obtain ⟨K₀, hK₀⟩ := hA
  have ha1 : 1 ≤ #A := Finset.card_pos.mpr ⟨K₀, hK₀⟩
  have hb1 : 1 ≤ #B := Finset.card_pos.mpr ⟨h', hh'⟩
  have hle_m : #A + #B ≤ #C.parts := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)
  have ha_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr ha1
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < (#C.parts : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  by_cases hb_eq : #B = 1
  · have hBe : B.erase h' = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hh', hb_eq])
    have hsum_inner : ∀ C₀ ∈ A, (∑ C₀' ∈ B,
        ∫ w, treatInd (w h') * (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
          (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k) =
        -(k : ℝ) * ((#C.parts : ℝ) - k) ^ 2 / ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) := by
      intro C₀ hC₀
      rw [← Finset.add_sum_erase B _ hh', hBe, Finset.sum_empty, add_zero]
      exact integral_treatInd_mul_crdCentered_self hk0 hkm (ne_of_disjoint hDisj hC₀ hh')
    rw [Finset.sum_congr rfl hsum_inner]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
      have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
    exact mul_neg_of_pos_of_neg ha_pos (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos) (sq_pos_of_pos hmk_pos)) (by positivity))
  · have hb2 : 2 ≤ #B := by omega
    have hm3 : 3 ≤ #C.parts := by omega
    have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
      have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith
    have hm2_pos : (0 : ℝ) < (#C.parts : ℝ) - 2 := by
      have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith
    have hsum_inner : ∀ C₀ ∈ A, (∑ C₀' ∈ B,
        ∫ w, treatInd (w h') * (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
          (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k) =
        -(k : ℝ) * ((#C.parts : ℝ) - k) ^ 2 / ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) +
          ((#B : ℝ) - 1) * (-(k : ℝ) * ((#C.parts : ℝ) - k) *
            ((#C.parts : ℝ) * k - 2 * (#C.parts : ℝ) + 2 * k) /
            ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) := by
      intro C₀ hC₀
      rw [← Finset.add_sum_erase B _ hh',
        integral_treatInd_mul_crdCentered_self hk0 hkm (ne_of_disjoint hDisj hC₀ hh'),
        Finset.sum_congr rfl fun C₀' hC₀' ↦ integral_treatInd_mul_crdCentered_ne hk0 hkm
          (ne_of_disjoint hDisj hC₀ hh').symm (Finset.ne_of_mem_erase hC₀').symm
          (ne_of_disjoint hDisj hC₀ (Finset.mem_of_mem_erase hC₀')),
        Finset.sum_const, Finset.card_erase_of_mem hh', nsmul_eq_mul, Nat.cast_sub hb1,
        Nat.cast_one]
    rw [Finset.sum_congr rfl hsum_inner]
    simp only [Finset.sum_const, nsmul_eq_mul]; refine mul_neg_of_pos_of_neg ha_pos ?_
    by_cases hk1 : k = 1
    · subst hk1
      have hbm : (#B : ℝ) - (#C.parts : ℝ) < 0 := by
        have := Nat.cast_lt (α := ℝ).mpr (show #B < #C.parts by omega); linarith
      rw [Nat.cast_one, show -(1 : ℝ) * ((#C.parts : ℝ) - 1) ^ 2 /
            ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) +
          ((#B : ℝ) - 1) * (-(1 : ℝ) * ((#C.parts : ℝ) - 1) *
            ((#C.parts : ℝ) * 1 - 2 * (#C.parts : ℝ) + 2 * 1) /
            ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) =
          ((#B : ℝ) - (#C.parts : ℝ)) / (#C.parts : ℝ) ^ 3 from by
        field_simp [hm_pos.ne', hm1_pos.ne', hm2_pos.ne']; ring]
      exact div_neg_of_neg_of_pos hbm (by positivity)
    · have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hb1r : (0 : ℝ) < (#B : ℝ) - 1 := by
        have := Nat.ofNat_le_cast (α := ℝ).mpr hb2; linarith
      have hlin : 0 < (#C.parts : ℝ) * k - 2 * (#C.parts : ℝ) + 2 * k := by nlinarith
      have ht1 : -(k : ℝ) * ((#C.parts : ℝ) - k) ^ 2 /
          ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos)
          (sq_pos_of_pos hmk_pos)) (by positivity)
      have ht2 : ((#B : ℝ) - 1) * (-(k : ℝ) * ((#C.parts : ℝ) - k) *
          ((#C.parts : ℝ) * k - 2 * (#C.parts : ℝ) + 2 * k) /
          ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) < 0 :=
        mul_neg_of_pos_of_neg hb1r (div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk_pos) hmk_pos) hlin)
          (by positivity))
      linarith

private lemma integral_treatInd_two_mul_crdCentered_self_self
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {h h' : C.parts} (hh : h ≠ h') :
    ∫ w, treatInd (w h) * treatInd (w h') * (treatInd (w h) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w h') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
      (k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) ^ 2 /
        ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (parts_ge_two hh); linarith
  let p : ℝ := (k : ℝ) / (#C.parts : ℝ)
  rw [show (fun w : C.parts → Bool ↦ treatInd (w h) * treatInd (w h') *
      (treatInd (w h) - p) * (treatInd (w h') - p)) =
      fun w ↦ (1 - p) ^ 2 * (treatInd (w h) * treatInd (w h')) from funext fun w ↦ by
    calc treatInd (w h) * treatInd (w h') * (treatInd (w h) - p) * (treatInd (w h') - p)
        = (treatInd (w h) * treatInd (w h) - p * treatInd (w h)) *
            (treatInd (w h') * treatInd (w h') - p * treatInd (w h')) := by ring
      _ = _ := by rw [treatInd_mul_self, treatInd_mul_self]; ring]
  rw [integral_const_mul, integral_treatInd_two_crd (le_of_lt hkm) hh]
  dsimp only [p]; field_simp [hm_ne, hm1_ne]

private lemma integral_treatInd_two_mul_crdCentered_self_ne
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {h h' C₀' : C.parts} (h1 : h ≠ h') (h2 : h ≠ C₀') (h3 : h' ≠ C₀') :
    ∫ w, treatInd (w h) * treatInd (w h') * (treatInd (w h) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
      -2 * (k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) ^ 2 /
        ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2)) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm3 : 3 ≤ #C.parts := by
    have h1m : h ∉ ({h', C₀'} : Finset C.parts) := by simp [h1, h2]
    have hle : #({h, h', C₀'} : Finset C.parts) ≤ Fintype.card C.parts := Finset.card_le_univ _
    rwa [Finset.card_insert_of_notMem h1m, Finset.card_pair h3, Fintype.card_coe] at hle
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith
  have hm2_ne : (#C.parts : ℝ) - 2 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith
  let p : ℝ := (k : ℝ) / (#C.parts : ℝ)
  rw [show (fun w : C.parts → Bool ↦ treatInd (w h) * treatInd (w h') *
      (treatInd (w h) - p) * (treatInd (w C₀') - p)) =
      fun w ↦ (1 - p) * (treatInd (w h) * treatInd (w h') * treatInd (w C₀')) -
        p * (1 - p) * (treatInd (w h') * treatInd (w h)) from funext fun w ↦ by
    calc treatInd (w h) * treatInd (w h') * (treatInd (w h) - p) * (treatInd (w C₀') - p)
        = (treatInd (w h) * treatInd (w h) - p * treatInd (w h)) *
            treatInd (w h') * (treatInd (w C₀') - p) := by ring
      _ = _ := by rw [treatInd_mul_self]; ring]
  simp only [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_treatInd_three_crd (le_of_lt hkm) h1 h2 h3,
    integral_treatInd_two_crd (le_of_lt hkm) h1.symm]
  dsimp only [p]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring

private lemma integral_treatInd_two_mul_crdCentered_ne_ne
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {h h' C₀ C₀' : C.parts} (h12 : h ≠ h') (h13 : h ≠ C₀) (h14 : h ≠ C₀')
    (h23 : h' ≠ C₀) (h24 : h' ≠ C₀') (h34 : C₀ ≠ C₀') :
    ∫ w, treatInd (w h) * treatInd (w h') * (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
        (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
      -(k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) *
          ((#C.parts : ℝ) * k - 6 * (#C.parts : ℝ) + 6 * k) /
        ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) *
          ((#C.parts : ℝ) - 2) * ((#C.parts : ℝ) - 3)) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hm4 : 4 ≤ #C.parts := by
    have h1m : h ∉ ({h', C₀, C₀'} : Finset C.parts) := by simp [h12, h13, h14]
    have h2m : h' ∉ ({C₀, C₀'} : Finset C.parts) := by simp [h23, h24]
    have hle : #({h, h', C₀, C₀'} : Finset C.parts) ≤ Fintype.card C.parts :=
      Finset.card_le_univ _
    rwa [Finset.card_insert_of_notMem h1m, Finset.card_insert_of_notMem h2m,
      Finset.card_pair h34, Fintype.card_coe] at hle
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hm1_ne : (#C.parts : ℝ) - 1 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
  have hm2_ne : (#C.parts : ℝ) - 2 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
  have hm3_ne : (#C.parts : ℝ) - 3 ≠ 0 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
  let p : ℝ := (k : ℝ) / (#C.parts : ℝ)
  rw [show (fun w : C.parts → Bool ↦ treatInd (w h) * treatInd (w h') *
      (treatInd (w C₀) - p) * (treatInd (w C₀') - p)) =
      fun w ↦ treatInd (w h) * treatInd (w h') * treatInd (w C₀) * treatInd (w C₀') -
        p * (treatInd (w h') * treatInd (w h) * treatInd (w C₀)) -
        p * (treatInd (w h) * treatInd (w h') * treatInd (w C₀')) +
        p ^ 2 * (treatInd (w h) * treatInd (w h')) from funext fun _ ↦ by ring]
  simp only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_treatInd_four_crd (le_of_lt hkm) h12 h13 h14 h23 h24 h34,
    integral_treatInd_three_crd (le_of_lt hkm) h12.symm h23 h13,
    integral_treatInd_three_crd (le_of_lt hkm) h12 h14 h24,
    integral_treatInd_two_crd (le_of_lt hkm) h12]
  dsimp only [p]; field_simp [hm_ne, hm1_ne, hm2_ne, hm3_ne]; ring

private lemma crd_four_factor_neg_of_ge_two {a b k m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ m) (hk : 2 ≤ k) (hkm : k < m) :
    -1 + (m : ℝ) * (m - 1) * (k - 1) * (m - 2 * a - 2 * b + 2) /
        (k * (m - 2) * (m - a) * (m - b)) -
      m * (m - 1) * (k - 1) * (m * k - 6 * m + 6 * k) * (a - 1) * (b - 1) /
        (k * (m - k) * (m - 2) * (m - 3) * (m - a) * (m - b)) < 0 := by
  have hm4 : 4 ≤ m := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by omega) hk
  have hmk_pos : (0 : ℝ) < (m : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
  have hm3_pos : (0 : ℝ) < (m : ℝ) - 3 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
  have hma_pos : (0 : ℝ) < (m : ℝ) - a := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hmb_pos : (0 : ℝ) < (m : ℝ) - b := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  let x : ℝ := (a : ℝ) - 2; let y : ℝ := (b : ℝ) - 2
  let z : ℝ := (m : ℝ) - a - b; let t : ℝ := (k : ℝ) - 2
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast ha)
  have hy : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast hb)
  have hz : 0 ≤ z := by have : (a : ℝ) + b ≤ m := (by exact_mod_cast hab); dsimp [z]; linarith
  have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hk)
  let c2 : ℝ := z ^ 3 * (x * y) + z ^ 2 * (3 * x ^ 2 * y + x * (3 * y ^ 2 + 16 * y + 6) +
      6 * y + 2) + z * (3 * x ^ 3 * y + x ^ 2 * (6 * y ^ 2 + 32 * y + 12) +
      x * (3 * y ^ 3 + 32 * y ^ 2 + 103 * y + 56) + 12 * y ^ 2 + 56 * y + 36) + (x ^ 4 * y +
      x ^ 3 * (3 * y ^ 2 + 16 * y + 6) + x ^ 2 * (3 * y ^ 3 + 32 * y ^ 2 + 97 * y + 54) +
      x * (y ^ 4 + 16 * y ^ 3 + 97 * y ^ 2 + 226 * y + 136) + 6 * y ^ 3 + 54 * y ^ 2 + 136 * y + 88)
  let c1 : ℝ := z ^ 4 * (x + y) + z ^ 3 * (4 * x ^ 2 + x * (6 * y + 10) + 4 * y ^ 2 + 10 * y + 6) +
    z ^ 2 * (6 * x ^ 3 + x ^ 2 * (12 * y + 30) + x * (12 * y ^ 2 + 48 * y + 49) + 6 * y ^ 3 +
      30 * y ^ 2 + 49 * y + 28) + z * (4 * x ^ 4 + x ^ 3 * (10 * y + 30) + x ^ 2 * (12 * y ^ 2 +
      66 * y + 80) + x * (10 * y ^ 3 + 66 * y ^ 2 + 168 * y + 120) + 4 * y ^ 4 + 30 * y ^ 3 +
      80 * y ^ 2 + 120 * y + 64) + (x ^ 5 + x ^ 4 * (3 * y + 10) + x ^ 3 * (4 * y ^ 2 + 28 * y +
      37) + x ^ 2 * (4 * y ^ 3 + 36 * y ^ 2 + 119 * y + 92) + x * (3 * y ^ 4 + 28 * y ^ 3 +
      119 * y ^ 2 + 256 * y + 160) + y ^ 5 + 10 * y ^ 4 + 37 * y ^ 3 + 92 * y ^ 2 + 160 * y + 96)
  let c0 : ℝ := z ^ 4 + z ^ 3 * (4 * x + 4 * y + 9) + z ^ 2 * (6 * x ^ 2 + x * (10 * y + 29) +
      6 * y ^ 2 + 29 * y + 36) + z * (4 * x ^ 3 + x ^ 2 * (8 * y + 31) + x * (8 * y ^ 2 + 42 * y +
      72) + 4 * y ^ 3 + 31 * y ^ 2 + 72 * y + 64) + (x ^ 4 + x ^ 3 * (2 * y + 11) + x ^ 2 *
      (2 * y ^ 2 + 13 * y + 36) + x * (2 * y ^ 3 + 13 * y ^ 2 + 32 * y + 48) + y ^ 4 + 11 * y ^ 3 +
      36 * y ^ 2 + 48 * y + 32)
  have hP : 0 < t ^ 2 * c2 + t * c1 + (x + y + z + 1) * c0 := by dsimp [c2, c1, c0]; positivity
  rw [show -1 + (m : ℝ) * (m - 1) * (k - 1) * (m - 2 * a - 2 * b + 2) /
        (k * (m - 2) * (m - a) * (m - b)) -
      m * (m - 1) * (k - 1) * (m * k - 6 * m + 6 * k) * (a - 1) * (b - 1) /
        (k * (m - k) * (m - 2) * (m - 3) * (m - a) * (m - b)) =
      -(t ^ 2 * c2 + t * c1 + (x + y + z + 1) * c0) /
        ((k : ℝ) * (m - k) * (m - 2) * (m - 3) * (m - a) * (m - b)) from by
    dsimp [c2, c1, c0, x, y, z, t]
    field_simp [hk_pos.ne', hmk_pos.ne', hm2_pos.ne', hm3_pos.ne', hma_pos.ne', hmb_pos.ne']; ring]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hP) (by positivity)

private lemma crd_one_ge2_neg {m k y : ℝ} (hk2 : 2 ≤ k) (hmk : 0 < m - k) (hm1 : 0 < m - 1)
    (hm2 : 0 < m - 2) (hy2 : 2 ≤ y) (hmy : 0 < m - y) :
    crdAlpha m k 1 * crdAlpha m k y *
        (k * (k - 1) * (m - k) ^ 2 / (m ^ 3 * (m - 1)) +
          (y - 1) * (-2 * k * (k - 1) * (m - k) ^ 2 / (m ^ 3 * (m - 1) * (m - 2)))) - 1 < 0 := by
  have hk_pos : 0 < k := by linarith
  have hm_pos : 0 < m := by linarith
  rw [show crdAlpha m k 1 * crdAlpha m k y *
      (k * (k - 1) * (m - k) ^ 2 / (m ^ 3 * (m - 1)) +
        (y - 1) * (-2 * k * (k - 1) * (m - k) ^ 2 / (m ^ 3 * (m - 1) * (m - 2)))) - 1 =
      (-(m - 2) ^ 2 - 4 * (k - 1) - (y - 2) * (m * (k - 2) + 2 * k)) /
        (k * (m - 2) * (m - y)) from by
    dsimp [crdAlpha]
    field_simp [hk_pos.ne', hmk.ne', hm1.ne', hm2.ne', hmy.ne', hm_pos.ne']; ring]
  have hprod : 0 ≤ (y - 2) * (m * (k - 2) + 2 * k) :=
    mul_nonneg (sub_nonneg.mpr hy2) (by nlinarith)
  have hsq : 0 ≤ (m - 2) ^ 2 := sq_nonneg _
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private lemma integral_treatInd_two_mul_crdCenteredSum_sub_one_neg
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {A B : Finset C.parts} (hDisj : Disjoint A B) {h h' : C.parts} (hh : h ∈ A) (hh' : h' ∈ B) :
    crdAlpha (#C.parts) k #A * crdAlpha (#C.parts) k #B *
        (∫ w, treatInd (w h) * treatInd (w h') * crdCenteredSum C k A w *
          crdCenteredSum C k B w ∂crdClusterMeasure C k) - 1 < 0 := by
  have h12 : h ≠ h' := ne_of_disjoint hDisj hh hh'
  have hle_m : #A + #B ≤ #C.parts := by
    rw [← Finset.card_union_of_disjoint hDisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)
  have ha1 : 1 ≤ #A := Finset.card_pos.mpr ⟨h, hh⟩
  have hb1 : 1 ≤ #B := Finset.card_pos.mpr ⟨h', hh'⟩
  have hm2 : 2 ≤ #C.parts := by omega
  by_cases hk1 : k = 1
  · subst hk1
    have hint0 : ∫ w, treatInd (w h) * treatInd (w h') * crdCenteredSum C 1 A w *
        crdCenteredSum C 1 B w ∂crdClusterMeasure C 1 = 0 := by
      rw [integral_crdClusterMeasure]
      rw [Finset.sum_congr rfl fun S hS ↦ by
        obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
        have hzero : treatInd (subsetToClusterTreat C S h) *
            treatInd (subsetToClusterTreat C S h') = 0 := by
          by_cases h1 : h.1 ∈ S <;> by_cases h2 : h'.1 ∈ S
          · have hle := (Finset.card_pair (Subtype.coe_ne_coe.mpr h12)).symm.trans_le
              (Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)))
            omega
          · simp [h2]
          · simp [h1]
          · simp [h1]
        rw [hzero, zero_mul, zero_mul], Finset.sum_const_zero, mul_zero]
    rw [hint0, mul_zero, zero_sub]; norm_num
  · have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
    have hk2 : 2 ≤ k := by omega
    rw [show (fun w ↦ treatInd (w h) * treatInd (w h') * crdCenteredSum C k A w *
          crdCenteredSum C k B w) =
        fun w ↦ ∑ C₀ ∈ A, ∑ C₀' ∈ B,
          treatInd (w h) * treatInd (w h') * (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
            (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) from funext fun w ↦ by
      simp only [crdCenteredSum, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hsplit : ∀ f : C.parts → C.parts → ℝ,
        (∑ C₀ ∈ A, ∑ C₀' ∈ B, f C₀ C₀') =
          f h h' + (∑ C₀' ∈ B.erase h', f h C₀') + (∑ C₀ ∈ A.erase h, f C₀ h') +
            ∑ C₀ ∈ A.erase h, ∑ C₀' ∈ B.erase h', f C₀ C₀' := fun f ↦ by
      rw [← Finset.add_sum_erase A _ hh, ← Finset.add_sum_erase B _ hh']
      simp_rw [← Finset.add_sum_erase B _ hh']; rw [Finset.sum_add_distrib]; ring
    rw [hsplit]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have hmk_pos : (0 : ℝ) < (#C.parts : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
    have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
      have := Nat.ofNat_le_cast (α := ℝ).mpr hm2; linarith
    have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
    have h00 := integral_treatInd_two_mul_crdCentered_self_self hk0 hkm h12
    have hrow : ∀ {X Y : Finset C.parts} {x y : C.parts}, Disjoint X Y → x ∈ X → y ∈ Y →
        (∑ z ∈ Y.erase y, ∫ w, treatInd (w x) * treatInd (w y) *
          (treatInd (w x) - (k : ℝ) / (#C.parts : ℝ)) *
          (treatInd (w z) - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k) =
        ((#Y : ℝ) - 1) * (-2 * (k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) ^ 2 /
          ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) :=
      fun {X Y x y} hXY hx hy ↦ by
        by_cases hy1 : #Y = 1
        · have hYe : Y.erase y = ∅ :=
            Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hy, hy1])
          rw [hYe, hy1]; simp
        · rw [Finset.sum_congr rfl fun z hz ↦ integral_treatInd_two_mul_crdCentered_self_ne hk0 hkm
              (ne_of_disjoint hXY hx hy) (ne_of_disjoint hXY hx (Finset.mem_of_mem_erase hz))
              (Finset.ne_of_mem_erase hz).symm,
            Finset.sum_const, Finset.card_erase_of_mem hy, nsmul_eq_mul,
            Nat.cast_sub (Finset.card_pos.mpr ⟨y, hy⟩), Nat.cast_one]
    have h01 := hrow hDisj hh hh'
    have h10 : (∑ C₀ ∈ A.erase h, ∫ w, treatInd (w h) * treatInd (w h') *
          (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
          (treatInd (w h') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k) =
        ((#A : ℝ) - 1) * (-2 * (k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) ^ 2 /
          ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) := by
      rw [Finset.sum_congr rfl fun C₀ hC₀ ↦ by
        rw [show (fun w : C.parts → Bool ↦ treatInd (w h) * treatInd (w h') *
            (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
            (treatInd (w h') - (k : ℝ) / (#C.parts : ℝ))) =
            fun w ↦ treatInd (w h') * treatInd (w h) *
            (treatInd (w h') - (k : ℝ) / (#C.parts : ℝ)) *
            (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) from funext fun _ ↦ by ring]]
      exact hrow hDisj.symm hh' hh
    by_cases ha_eq : #A = 1 <;> by_cases hb_eq : #B = 1
    · have hAe : A.erase h = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hh, ha_eq])
      have hBe : B.erase h' = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hh', hb_eq])
      simp only [hAe, hBe, Finset.sum_empty, Finset.sum_const_zero, add_zero, h00, ha_eq, hb_eq,
        Nat.cast_one]
      rw [show crdAlpha (#C.parts) k 1 * crdAlpha (#C.parts) k 1 *
          ((k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) ^ 2 /
            ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1))) - 1 =
          -((#C.parts : ℝ) - k) / ((k : ℝ) * ((#C.parts : ℝ) - 1)) from by
        dsimp [crdAlpha]; field_simp [hk_pos.ne', hmk_pos.ne', hm1_pos.ne', hm_pos.ne']; ring]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    · have hAe : A.erase h = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hh, ha_eq])
      simp only [hAe, Finset.sum_empty, add_zero, h00, h01, ha_eq, Nat.cast_one]
      have hm3 : 3 ≤ #C.parts := by omega
      exact crd_one_ge2_neg (by exact_mod_cast hk2) hmk_pos hm1_pos
        (by have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith)
        (by exact_mod_cast (show 2 ≤ #B by omega)) (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
    · have hBe : B.erase h' = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hh', hb_eq])
      simp only [hBe, Finset.sum_empty, Finset.sum_const_zero, add_zero, h00, h10, hb_eq,
        Nat.cast_one]
      rw [mul_comm (crdAlpha (#C.parts) k #A)]
      have hm3 : 3 ≤ #C.parts := by omega
      exact crd_one_ge2_neg (by exact_mod_cast hk2) hmk_pos hm1_pos
        (by have := Nat.ofNat_le_cast (α := ℝ).mpr hm3; linarith)
        (by exact_mod_cast (show 2 ≤ #A by omega)) (sub_pos.mpr (Nat.cast_lt.mpr (by omega)))
    · have ha2 : 2 ≤ #A := by omega
      have hb2 : 2 ≤ #B := by omega
      have hm4 : 4 ≤ #C.parts := by omega
      have hm2_pos : (0 : ℝ) < (#C.parts : ℝ) - 2 := by
        have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
      have hm3_pos : (0 : ℝ) < (#C.parts : ℝ) - 3 := by
        have := Nat.ofNat_le_cast (α := ℝ).mpr hm4; linarith
      have hma_pos : (0 : ℝ) < (#C.parts : ℝ) - #A := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
      have hmb_pos : (0 : ℝ) < (#C.parts : ℝ) - #B := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
      have h11 : ∑ C₀ ∈ A.erase h, ∑ C₀' ∈ B.erase h',
          ∫ w, treatInd (w h) * treatInd (w h') *
            (treatInd (w C₀) - (k : ℝ) / (#C.parts : ℝ)) *
            (treatInd (w C₀') - (k : ℝ) / (#C.parts : ℝ)) ∂crdClusterMeasure C k =
          ((#A : ℝ) - 1) * ((#B : ℝ) - 1) * (-(k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) *
            ((#C.parts : ℝ) * k - 6 * (#C.parts : ℝ) + 6 * k) /
            ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2) *
              ((#C.parts : ℝ) - 3))) := by
        rw [Finset.sum_congr rfl fun C₀ hC₀ ↦ Finset.sum_congr rfl fun C₀' hC₀' ↦
          integral_treatInd_two_mul_crdCentered_ne_ne hk0 hkm h12 (Finset.ne_of_mem_erase hC₀).symm
            (ne_of_disjoint hDisj hh (Finset.mem_of_mem_erase hC₀'))
            (ne_of_disjoint hDisj (Finset.mem_of_mem_erase hC₀) hh').symm
            (Finset.ne_of_mem_erase hC₀').symm
            (ne_of_disjoint hDisj (Finset.mem_of_mem_erase hC₀) (Finset.mem_of_mem_erase hC₀'))]
        simp [Finset.sum_const, Finset.card_erase_of_mem hh, Finset.card_erase_of_mem hh',
          Nat.cast_sub ha1, Nat.cast_sub hb1]; ring
      rw [h00, h01, h10, h11, show crdAlpha (#C.parts) k #A * crdAlpha (#C.parts) k #B *
          ((k : ℝ) * ((k : ℝ) - 1) * ((#C.parts : ℝ) - k) ^ 2 /
            ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1)) +
            ((#B : ℝ) - 1) * (-2 * k * (k - 1) * ((#C.parts : ℝ) - k) ^ 2 /
              ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) +
            ((#A : ℝ) - 1) * (-2 * k * (k - 1) * ((#C.parts : ℝ) - k) ^ 2 /
              ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2))) +
            ((#A : ℝ) - 1) * ((#B : ℝ) - 1) * (-k * (k - 1) * ((#C.parts : ℝ) - k) *
              ((#C.parts : ℝ) * k - 6 * (#C.parts : ℝ) + 6 * k) /
              ((#C.parts : ℝ) ^ 3 * ((#C.parts : ℝ) - 1) * ((#C.parts : ℝ) - 2) *
                ((#C.parts : ℝ) - 3)))) - 1 =
          -1 + (#C.parts : ℝ) * (#C.parts - 1) * (k - 1) * (#C.parts - 2 * #A - 2 * #B + 2) /
              (k * (#C.parts - 2) * (#C.parts - #A) * (#C.parts - #B)) -
            #C.parts * (#C.parts - 1) * (k - 1) * (#C.parts * k - 6 * #C.parts + 6 * k) *
              (#A - 1) * (#B - 1) /
              (k * (#C.parts - k) * (#C.parts - 2) * (#C.parts - 3) * (#C.parts - #A) *
                (#C.parts - #B)) from by
        dsimp [crdAlpha]
        field_simp [hk_pos.ne', hmk_pos.ne', hm1_pos.ne', hm2_pos.ne', hm3_pos.ne', hm_pos.ne',
          hma_pos.ne', hmb_pos.ne']; ring]
      exact crd_four_factor_neg_of_ge_two ha2 hb2 hle_m hk2 hkm

private def clusterNbhdParts (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) : Finset C.parts :=
  Finset.univ.filter fun K : C.parts ↦ K.1 ∈ clusterNbhd G C i

private lemma card_clusterNbhdParts (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    #(clusterNbhdParts G C i) = #(clusterNbhd G C i) :=
  Finset.card_bij (fun K _ ↦ K.1) (fun _ hK ↦ (Finset.mem_filter.mp hK).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun K hK ↦ ⟨⟨K, subset_parts_of_mem_clusterNbhd hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, rfl⟩

private lemma sum_attach_clusterNbhd_eq {α : Type*} [AddCommMonoid α] (G : Digraph V)
    [DecidableRel G.Adj] (C : Finpartition (Finset.univ : Finset V)) (i : V) (f : C.parts → α) :
    (∑ K ∈ (clusterNbhd G C i).attach, f ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) =
      ∑ K ∈ clusterNbhdParts G C i, f K :=
  Finset.sum_bij (fun K _ ↦ (⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩ : C.parts))
    (fun K _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : C.parts ↦ x.1) h))
    (fun K hK ↦ ⟨⟨K.1, (Finset.mem_filter.mp hK).2⟩, Finset.mem_attach _ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma covariance_clusterUnitEst_crd_nonpos_of_nonempty {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) {i j : V}
    (hprod_nn : ∀ (u₁ : clusterSubsets G C 1 i) (u₂ : clusterSubsets G C 1 j),
      0 ≤ xVec G C Y 1 i u₁ * xVec G C Y 1 j u₂)
    (hi : (clusterNbhd G C i).Nonempty) (hj : (clusterNbhd G C j).Nonempty)
    (hDisj : Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) :
    (0 < xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩ *
        xVec G C Y 1 j ⟨∅, empty_mem_clusterSubsets G C 1 j⟩ →
      covariance (clusterUnitEst G C Y (crdClusterMeasure C k) 1 i)
        (clusterUnitEst G C Y (crdClusterMeasure C k) 1 j) (crdClusterMeasure C k) < 0) ∧
    covariance (clusterUnitEst G C Y (crdClusterMeasure C k) 1 i)
      (clusterUnitEst G C Y (crdClusterMeasure C k) 1 j) (crdClusterMeasure C k) ≤ 0 := by
  let A := clusterNbhdParts G C i; let B := clusterNbhdParts G C j
  let α₁ := crdAlpha (#C.parts) k #A; let α₂ := crdAlpha (#C.parts) k #B
  let x0i := xVec G C Y 1 i ⟨∅, empty_mem_clusterSubsets G C 1 i⟩
  let x0j := xVec G C Y 1 j ⟨∅, empty_mem_clusterSubsets G C 1 j⟩
  let x1i (h : C.parts) : ℝ :=
    if hh : h.1 ∈ clusterNbhd G C i then
      xVec G C Y 1 i ⟨{h.1}, singleton_mem_clusterSubsets_one hh⟩ else 0
  let x1j (h' : C.parts) : ℝ :=
    if hh' : h'.1 ∈ clusterNbhd G C j then
      xVec G C Y 1 j ⟨{h'.1}, singleton_mem_clusterSubsets_one hh'⟩ else 0
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hAi : A.Nonempty := let ⟨K, hK⟩ := hi; ⟨⟨K, subset_parts_of_mem_clusterNbhd hK⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩
  have hBj : B.Nonempty := let ⟨K, hK⟩ := hj; ⟨⟨K, subset_parts_of_mem_clusterNbhd hK⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩
  have hle_m : #A + #B ≤ #C.parts := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_coe _)
  have ha1 : 1 ≤ #A := Finset.card_pos.mpr hAi
  have hb1 : 1 ≤ #B := Finset.card_pos.mpr hBj
  have hdi_lt : #(clusterNbhd G C i) < #C.parts := by
    rw [← card_clusterNbhdParts]; change #A < #C.parts; omega
  have hdj_lt : #(clusterNbhd G C j) < #C.parts := by
    rw [← card_clusterNbhdParts]; change #B < #C.parts; omega
  have hY_eq : ∀ u : V, ∀ w : C.parts → Bool, Y u (clusterToUnit C w) =
      xVec G C Y 1 u ⟨∅, empty_mem_clusterSubsets G C 1 u⟩ + ∑ K ∈ clusterNbhdParts G C u,
        (if hK : K.1 ∈ clusterNbhd G C u then
          xVec G C Y 1 u ⟨{K.1}, singleton_mem_clusterSubsets_one hK⟩ else 0) * treatInd (w K) :=
    fun u w ↦ by
      rw [outcome_clusterToUnit_eq hNI hLow u w, dotProduct, sum_clusterSubsets_one,
        wTilde_empty, one_mul, ← sum_attach_clusterNbhd_eq]
      congr 1; refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [wTilde_singleton_one, dite_eq_left K.2, mul_comm]
  have hest_eq : ∀ {u : V}, #(clusterNbhd G C u) < #C.parts → ∀ w : C.parts → Bool,
      clusterUnitEst G C Y (crdClusterMeasure C k) 1 u w =
        crdAlpha (#C.parts) k #(clusterNbhdParts G C u) *
          (Y u (clusterToUnit C w) * crdCenteredSum C k (clusterNbhdParts G C u) w) :=
    fun {u} hult w ↦ by
      rw [clusterUnitEst_crd_of_lt Y hk0 hkm hult w, card_clusterNbhdParts]
      dsimp only [crdAlpha, crdCenteredSum]; rw [← sum_attach_clusterNbhd_eq]; ring
  have hint_eq : ∀ u : V, #(clusterNbhd G C u) < #C.parts →
      ∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 u w ∂crdClusterMeasure C k =
        ∑ K ∈ clusterNbhdParts G C u, if hK : K.1 ∈ clusterNbhd G C u then
          xVec G C Y 1 u ⟨{K.1}, singleton_mem_clusterSubsets_one hK⟩ else 0 := fun u hult ↦ by
    rw [integral_clusterUnitEst_crd_of_lt hk0 hkm hNI hLow hult, dotProduct, sum_clusterSubsets_one,
      psiVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add,
      ← sum_attach_clusterNbhd_eq]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [psiVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.singleton_ne_empty _)),
      one_mul, dite_eq_left K.2]
  have hexp : covariance (clusterUnitEst G C Y (crdClusterMeasure C k) 1 i)
        (clusterUnitEst G C Y (crdClusterMeasure C k) 1 j) (crdClusterMeasure C k) =
      (α₁ * α₂ * ∫ w, crdCenteredSum C k A w * crdCenteredSum C k B w ∂crdClusterMeasure C k) *
          (x0i * x0j) +
        (∑ h' ∈ B, (α₁ * α₂ * ∫ w, treatInd (w h') * crdCenteredSum C k A w *
            crdCenteredSum C k B w ∂crdClusterMeasure C k) * (x0i * x1j h')) +
        (∑ h ∈ A, (α₁ * α₂ * ∫ w, treatInd (w h) * crdCenteredSum C k A w *
            crdCenteredSum C k B w ∂crdClusterMeasure C k) * (x1i h * x0j)) +
        ∑ h ∈ A, ∑ h' ∈ B,
          (α₁ * α₂ * ∫ w, treatInd (w h) * treatInd (w h') * crdCenteredSum C k A w *
            crdCenteredSum C k B w ∂crdClusterMeasure C k - 1) * (x1i h * x1j h') := by
    rw [covariance_eq_sub (memLp_of_fintype _ 2) (memLp_of_fintype _ 2)]
    change (∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w *
        clusterUnitEst G C Y (crdClusterMeasure C k) 1 j w ∂crdClusterMeasure C k) -
      (∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w ∂crdClusterMeasure C k) *
        (∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 j w ∂crdClusterMeasure C k) = _
    rw [hint_eq i hdi_lt, hint_eq j hdj_lt]
    change (∫ w, clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w *
        clusterUnitEst G C Y (crdClusterMeasure C k) 1 j w ∂crdClusterMeasure C k) -
      (∑ h ∈ A, x1i h) * (∑ h' ∈ B, x1j h') = _
    rw [show (fun w ↦ clusterUnitEst G C Y (crdClusterMeasure C k) 1 i w *
        clusterUnitEst G C Y (crdClusterMeasure C k) 1 j w) =
      fun w ↦ (α₁ * α₂ * (crdCenteredSum C k A w * crdCenteredSum C k B w)) * (x0i * x0j) +
        (∑ h' ∈ B, (α₁ * α₂ * (treatInd (w h') * crdCenteredSum C k A w *
          crdCenteredSum C k B w)) * (x0i * x1j h')) +
        (∑ h ∈ A, (α₁ * α₂ * (treatInd (w h) * crdCenteredSum C k A w *
          crdCenteredSum C k B w)) * (x1i h * x0j)) +
        ∑ h ∈ A, ∑ h' ∈ B, (α₁ * α₂ * (treatInd (w h) * treatInd (w h') *
          crdCenteredSum C k A w * crdCenteredSum C k B w)) * (x1i h * x1j h') from
      funext fun w ↦ by
        rw [hest_eq hdi_lt w, hest_eq hdj_lt w, hY_eq i w, hY_eq j w]
        let sA : ℝ := ∑ h ∈ A, x1i h * treatInd (w h)
        let sB : ℝ := ∑ h' ∈ B, x1j h' * treatInd (w h')
        let K : ℝ := α₁ * α₂ * (crdCenteredSum C k A w * crdCenteredSum C k B w)
        change α₁ * ((x0i + sA) * crdCenteredSum C k A w) *
            (α₂ * ((x0j + sB) * crdCenteredSum C k B w)) = _
        have hrew : α₁ * ((x0i + sA) * crdCenteredSum C k A w) *
            (α₂ * ((x0j + sB) * crdCenteredSum C k B w)) =
            K * (x0i * x0j) + K * (x0i * sB) + K * (sA * x0j) + K * (sA * sB) := by ring
        rw [hrew]
        dsimp only [K, sA, sB]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [integral_add Integrable.of_finite Integrable.of_finite]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
      integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
      integral_mul_const, integral_const_mul, mul_assoc (α₁ * α₂),
      Finset.sum_mul, sub_eq_add_neg, add_assoc]
    congr 3; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < (#C.parts : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hα₁ : 0 < α₁ := by
    have : (0 : ℝ) < (#C.parts : ℝ) - (#A : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (by omega : #A < #C.parts))
    dsimp only [α₁, crdAlpha]; positivity
  have hα₂ : 0 < α₂ := by
    have : (0 : ℝ) < (#C.parts : ℝ) - (#B : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (by omega : #B < #C.parts))
    dsimp only [α₂, crdAlpha]; positivity
  have hc0 : α₁ * α₂ *
      (∫ w, crdCenteredSum C k A w * crdCenteredSum C k B w ∂crdClusterMeasure C k) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hα₁ hα₂)
      (integral_crdCenteredSum_mul_crdCenteredSum_neg hk0 hkm hAB hAi hBj)
  have hx1i : ∀ h ∈ A, 0 ≤ x1i h * x0j := fun h hh ↦ by
    dsimp only [x1i, x0j]; rw [dite_eq_left (Finset.mem_filter.mp hh).2]; exact hprod_nn _ _
  have hx1j : ∀ h' ∈ B, 0 ≤ x0i * x1j h' := fun h' hh' ↦ by
    dsimp only [x0i, x1j]; rw [dite_eq_left (Finset.mem_filter.mp hh').2]; exact hprod_nn _ _
  have hx11 : ∀ h ∈ A, ∀ h' ∈ B, 0 ≤ x1i h * x1j h' := fun h hh h' hh' ↦ by
    dsimp only [x1i, x1j]
    rw [dite_eq_left (Finset.mem_filter.mp hh).2, dite_eq_left (Finset.mem_filter.mp hh').2]
    exact hprod_nn _ _
  have ht2 : ∑ h' ∈ B, (α₁ * α₂ * ∫ w, treatInd (w h') * crdCenteredSum C k A w *
      crdCenteredSum C k B w ∂crdClusterMeasure C k) * (x0i * x1j h') ≤ 0 :=
    Finset.sum_nonpos fun h' hh' ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg (mul_pos hα₁ hα₂)
        (integral_treatInd_mul_crdCenteredSum_neg hk0 hkm hAB hAi hh')).le (hx1j h' hh')
  have ht3 : ∑ h ∈ A, (α₁ * α₂ * ∫ w, treatInd (w h) * crdCenteredSum C k A w *
      crdCenteredSum C k B w ∂crdClusterMeasure C k) * (x1i h * x0j) ≤ 0 :=
    Finset.sum_nonpos fun h hh ↦ mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg (mul_pos hα₁ hα₂) (by
        rw [show (fun w ↦ treatInd (w h) * crdCenteredSum C k A w * crdCenteredSum C k B w) =
          fun w ↦ treatInd (w h) * crdCenteredSum C k B w * crdCenteredSum C k A w from
          funext fun _ ↦ by ring]
        exact integral_treatInd_mul_crdCenteredSum_neg hk0 hkm hAB.symm hBj hh)).le (hx1i h hh)
  have ht4 : ∑ h ∈ A, ∑ h' ∈ B, (α₁ * α₂ * ∫ w, treatInd (w h) * treatInd (w h') *
      crdCenteredSum C k A w * crdCenteredSum C k B w ∂crdClusterMeasure C k - 1) *
      (x1i h * x1j h') ≤ 0 :=
    Finset.sum_nonpos fun h hh ↦ Finset.sum_nonpos fun h' hh' ↦ mul_nonpos_of_nonpos_of_nonneg
      (integral_treatInd_two_mul_crdCenteredSum_sub_one_neg hk0 hkm hAB hh hh').le
      (hx11 h hh h' hh')
  refine ⟨fun h00 ↦ ?_, ?_⟩
  · have ht1 : (α₁ * α₂ * ∫ w, crdCenteredSum C k A w * crdCenteredSum C k B w
        ∂crdClusterMeasure C k) * (x0i * x0j) < 0 := mul_neg_of_neg_of_pos hc0 h00
    linarith
  · have ht1 : (α₁ * α₂ * ∫ w, crdCenteredSum C k A w * crdCenteredSum C k B w
        ∂crdClusterMeasure C k) * (x0i * x0j) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc0.le (hprod_nn _ _)
    linarith

/-- Weak Lemma 9 (`lem:crd_var_neg_corr`): under `CRD(k)` (`0 < k < m`), neighborhood
interference, `β = 1` interactions, and `HasConstantClusterSign`, units with disjoint cluster
neighborhoods have nonpositive estimator covariance (`≤ 0`). -/
theorem covariance_clusterUnitEst_crd_nonpos {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hSign : HasConstantClusterSign G C Y)
    {i j : V} (hDisj : Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) :
    covariance (clusterUnitEst G C Y (crdClusterMeasure C k) 1 i)
      (clusterUnitEst G C Y (crdClusterMeasure C k) 1 j) (crdClusterMeasure C k) ≤ 0 := by
  by_cases hi : (clusterNbhd G C i).Nonempty
  · by_cases hj : (clusterNbhd G C j).Nonempty
    · refine (covariance_clusterUnitEst_crd_nonpos_of_nonempty hk0 hkm hNI hLow (fun u₁ u₂ ↦ by
        rcases hasConstantClusterSign_iff.mp hSign with hp | hn
        · exact mul_nonneg (hp i u₁) (hp j u₂)
        · exact mul_nonneg_of_nonpos_of_nonpos (hn i u₁) (hn j u₂)) hi hj hDisj).2
    · rw [Finset.not_nonempty_iff_eq_empty] at hj
      have hj_lt : #(clusterNbhd G C j) < #C.parts := by rw [hj, Finset.card_empty]; omega
      have hzero : clusterUnitEst G C Y (crdClusterMeasure C k) 1 j = 0 := funext fun w ↦ by
        have hsum : ∑ K ∈ (clusterNbhd G C j).attach,
            (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) -
              (k : ℝ) / (#C.parts : ℝ)) = 0 :=
          Finset.sum_eq_zero fun K _ ↦ False.elim (Finset.notMem_empty K.1 (hj ▸ K.2))
        rw [Pi.zero_apply, clusterUnitEst_crd_of_lt Y hk0 hkm hj_lt w, hsum, mul_zero, mul_zero]
      rw [hzero, covariance_zero_right]
  · rw [Finset.not_nonempty_iff_eq_empty] at hi
    have hi_lt : #(clusterNbhd G C i) < #C.parts := by rw [hi, Finset.card_empty]; omega
    have hzero : clusterUnitEst G C Y (crdClusterMeasure C k) 1 i = 0 := funext fun w ↦ by
      have hsum : ∑ K ∈ (clusterNbhd G C i).attach,
          (treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd K.2⟩) -
            (k : ℝ) / (#C.parts : ℝ)) = 0 :=
        Finset.sum_eq_zero fun K _ ↦ False.elim (Finset.notMem_empty K.1 (hi ▸ K.2))
      rw [Pi.zero_apply, clusterUnitEst_crd_of_lt Y hk0 hkm hi_lt w, hsum, mul_zero, mul_zero]
    rw [hzero, covariance_zero_left]

/-- Strict Lemma 9 (`lem:crd_var_neg_corr`): under `CRD(k)` (`0 < k < m`), neighborhood
interference, `β = 1` interactions, `HasStrictConstantClusterSign`, and nonempty cluster
neighborhoods, units with disjoint cluster neighborhoods have strictly negative covariance. -/
theorem covariance_clusterUnitEst_crd_neg {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hSign : HasStrictConstantClusterSign G C Y)
    {i j : V} (hi : (clusterNbhd G C i).Nonempty) (hj : (clusterNbhd G C j).Nonempty)
    (hDisj : Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) :
    covariance (clusterUnitEst G C Y (crdClusterMeasure C k) 1 i)
      (clusterUnitEst G C Y (crdClusterMeasure C k) 1 j) (crdClusterMeasure C k) < 0 := by
  have hpos : ∀ (u₁ : clusterSubsets G C 1 i) (u₂ : clusterSubsets G C 1 j),
      0 < xVec G C Y 1 i u₁ * xVec G C Y 1 j u₂ := fun u₁ u₂ ↦ by
    rcases hasStrictConstantClusterSign_iff.mp hSign with hp | hn
    · exact mul_pos (hp i u₁) (hp j u₂)
    · exact mul_pos_of_neg_of_neg (hn i u₁) (hn j u₂)
  exact (covariance_clusterUnitEst_crd_nonpos_of_nonempty hk0 hkm hNI hLow
    (fun u₁ u₂ ↦ (hpos u₁ u₂).le) hi hj hDisj).1 (hpos _ _)

/-- Corollary of strict Lemma 9 (`lem:crd_var_neg_corr`) when units have self-loops. -/
theorem covariance_clusterUnitEst_crd_neg_of_refl {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hSign : HasStrictConstantClusterSign G C Y)
    {i j : V} (hii : G.Adj i i) (hjj : G.Adj j j)
    (hDisj : Disjoint (clusterNbhd G C i) (clusterNbhd G C j)) :
    covariance (clusterUnitEst G C Y (crdClusterMeasure C k) 1 i)
      (clusterUnitEst G C Y (crdClusterMeasure C k) 1 j) (crdClusterMeasure C k) < 0 :=
  covariance_clusterUnitEst_crd_neg hk0 hkm hNI hLow hSign
    ⟨C.part i, mem_clusterNbhd_iff.mpr ⟨i, mem_inNbhd_iff.mpr hii, rfl⟩⟩
    ⟨C.part j, mem_clusterNbhd_iff.mpr ⟨j, mem_inNbhd_iff.mpr hjj, rfl⟩⟩ hDisj

end Lemma9

section Lemma10

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact formula for `clusterGammaParam^2` under `CRD(k)` (`0 < k < m`) in the invertible
regime `#(clusterNbhd G C i) < #C.parts` (`lem:unit_crd_gamma`, `a2_CRD.tex:436`). -/
theorem clusterGammaParam_sq_crd_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) :
    clusterGammaParam G C (crdClusterMeasure C k) 1 i ^ 2 =
      (#(clusterNbhd G C i) : ℝ) * ((#C.parts : ℝ) - 1) /
        (((k : ℝ) / (#C.parts : ℝ)) * (1 - (k : ℝ) / (#C.parts : ℝ)) *
          ((#C.parts : ℝ) - #(clusterNbhd G C i))) := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  rw [clusterGammaParam_sq, dotProduct, sum_clusterSubsets_one]
  simp_rw [pinv_clusterDesignMatrix_crd_mulVec_psiVec_of_lt hk0 hkm hd, psiVec_apply,
    Finset.singleton_ne_empty]
  simp only [↓reduceIte, zero_mul, zero_add, one_mul, Finset.sum_const, Finset.card_attach,
    nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  have hm_ne : (#C.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hk0 hkm).ne'
  have hmk_ne : (#C.parts : ℝ) - k ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hkm)).ne'
  have hmd_ne : (#C.parts : ℝ) - #(clusterNbhd G C i) ≠ 0 :=
    (sub_pos.mpr (Nat.cast_lt.mpr hd)).ne'
  field_simp [hk_ne, hm_ne, hmk_ne, hmd_ne]

/-- Unit-level `gammaParam G (crdGcrMeasure C k) 1 i ^ 2` agrees with the exact `CRD(k)`
variance-proxy formula when `#(clusterNbhd G C i) < #C.parts`. -/
theorem gammaParam_sq_crdGcrMeasure_of_lt {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) < #C.parts) :
    gammaParam G (crdGcrMeasure C k) 1 i ^ 2 =
      (#(clusterNbhd G C i) : ℝ) * ((#C.parts : ℝ) - 1) /
        (((k : ℝ) / (#C.parts : ℝ)) * (1 - (k : ℝ) / (#C.parts : ℝ)) *
          ((#C.parts : ℝ) - #(clusterNbhd G C i))) := by
  have := isProbabilityMeasure_crdGcrMeasure (le_of_lt hkm)
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  rw [gammaParam_sq, thetaVec_pinv_designMatrix_eq_integral_sq, integral_crdGcrMeasure]
  simp_rw [pinv_designMatrix_crdGcrMeasure_mulVec_thetaVec_dotProduct_of_lt hk0 hkm hd]
  rw [← psiVec_pinv_clusterDesignMatrix_eq_integral_sq, ← clusterGammaParam_sq,
    clusterGammaParam_sq_crd_of_lt hk0 hkm hd]

/-- Exact formula for `clusterGammaParam^2` under `CRD(k)` (`0 < k < m`) in the singular
boundary case `#(clusterNbhd G C i) = #C.parts` (`lem:unit_crd_gamma`, `a2_CRD.tex:450`). -/
theorem clusterGammaParam_sq_crd_of_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i : V} (hd : #(clusterNbhd G C i) = #C.parts) :
    clusterGammaParam G C (crdClusterMeasure C k) 1 i ^ 2 =
      (#C.parts : ℝ) ^ 2 * (k : ℝ) ^ 2 / ((k : ℝ) ^ 2 + (#C.parts : ℝ)) ^ 2 := by
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  rw [clusterGammaParam_sq, dotProduct, sum_clusterSubsets_one]
  simp_rw [pinv_clusterDesignMatrix_crd_mulVec_psiVec_of_eq hk0 hkm hd, psiVec_apply,
    Finset.singleton_ne_empty]
  simp only [↓reduceIte, zero_mul, zero_add, one_mul, Finset.sum_const, Finset.card_attach, hd,
    nsmul_eq_mul]; ring

/-- Displayed `lem:unit_crd_gamma` formula (`a2_CRD.tex:408-417`) including the `#(clusterSubsets G
C 1 i) = #(clusterNbhd G C i) + 1` factor. -/
theorem card_mul_clusterGammaParam_sq_crd_eq {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    (i : V) :
    (#(clusterSubsets G C 1 i) : ℝ) * clusterGammaParam G C (crdClusterMeasure C k) 1 i ^ 2 =
      if #(clusterNbhd G C i) < #C.parts then
        ((#(clusterNbhd G C i) : ℝ) + 1) * (#(clusterNbhd G C i) : ℝ) * ((#C.parts : ℝ) - 1) /
          (((k : ℝ) / (#C.parts : ℝ)) * (1 - (k : ℝ) / (#C.parts : ℝ)) *
            ((#C.parts : ℝ) - #(clusterNbhd G C i)))
      else
        ((#C.parts : ℝ) + 1) * (#C.parts : ℝ) ^ 2 * (k : ℝ) ^ 2 /
          ((k : ℝ) ^ 2 + (#C.parts : ℝ)) ^ 2 := by
  rw [card_clusterSubsets_one, Nat.cast_add, Nat.cast_one]
  by_cases hd : #(clusterNbhd G C i) < #C.parts
  · simp only [hd, ↓reduceIte, clusterGammaParam_sq_crd_of_lt hk0 hkm hd]; ring
  · have hdeq : #(clusterNbhd G C i) = #C.parts :=
      le_antisymm (card_clusterNbhd_le_parts G C i) (Nat.le_of_not_lt hd)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd), clusterGammaParam_sq_crd_of_eq hk0 hkm hdeq,
      hdeq]; ring

/-- Monotonicity upper bound (`a2_CRD.tex:420`): if `#(clusterNbhd G C i) ≤ cBound < #C.parts`,
`clusterGammaParam^2` is bounded by the `cBound` formula. -/
theorem clusterGammaParam_sq_crd_le_of_le {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k cBound : ℕ}
    (hk0 : 0 < k) (hkm : k < #C.parts) {i : V} (hd : #(clusterNbhd G C i) ≤ cBound)
    (hc : cBound < #C.parts) :
    clusterGammaParam G C (crdClusterMeasure C k) 1 i ^ 2 ≤
      (cBound : ℝ) * ((#C.parts : ℝ) - 1) /
        (((k : ℝ) / (#C.parts : ℝ)) * (1 - (k : ℝ) / (#C.parts : ℝ)) *
          ((#C.parts : ℝ) - cBound)) := by
  rw [clusterGammaParam_sq_crd_of_lt hk0 hkm (lt_of_le_of_lt hd hc)]
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hm1_nn : (0 : ℝ) ≤ (#C.parts : ℝ) - 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have h1p_pos : (0 : ℝ) < 1 - (k : ℝ) / (#C.parts : ℝ) := by
    rw [sub_pos, div_lt_one hm_pos]; exact Nat.cast_lt.mpr hkm
  have hmc_pos : (0 : ℝ) < (#C.parts : ℝ) - cBound := sub_pos.mpr (Nat.cast_lt.mpr hc)
  have hmd_pos : (0 : ℝ) < (#C.parts : ℝ) - #(clusterNbhd G C i) :=
    sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_lt hd hc))
  have hd_le : (#(clusterNbhd G C i) : ℝ) ≤ cBound := Nat.cast_le.mpr hd
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hd_le hm1_nn) (by positivity)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hd_le _) (mul_nonneg (by positivity) h1p_pos.le))

/-- Non-monotonicity drop at the singular boundary (`a2_CRD.tex:455`): for all `0 < k < #C.parts`,
`clusterGammaParam^2` at `#(clusterNbhd G C i) = #C.parts` is strictly smaller than at
`#(clusterNbhd G C j) = #C.parts - 1`. -/
theorem clusterGammaParam_sq_crd_eq_lt_of_pred {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k : ℕ} (hk0 : 0 < k) (hkm : k < #C.parts)
    {i j : V} (hi : #(clusterNbhd G C i) = #C.parts)
    (hj : #(clusterNbhd G C j) = #C.parts - 1) :
    clusterGammaParam G C (crdClusterMeasure C k) 1 i ^ 2 <
      clusterGammaParam G C (crdClusterMeasure C k) 1 j ^ 2 := by
  have hj_lt : #(clusterNbhd G C j) < #C.parts := by omega
  rw [clusterGammaParam_sq_crd_of_eq hk0 hkm hi, clusterGammaParam_sq_crd_of_lt hk0 hkm hj_lt, hj]
  have hm2 : 2 ≤ #C.parts := by omega
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (lt_trans hk0 hkm)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmk_pos : (0 : ℝ) < (#C.parts : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkm)
  have hm1_pos : (0 : ℝ) < (#C.parts : ℝ) - 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr hm2; linarith
  have hk_le : (k : ℝ) ≤ (#C.parts : ℝ) - 1 := by
    have := Nat.cast_le (α := ℝ).mpr (show k ≤ #C.parts - 1 by omega)
    rwa [Nat.cast_sub (le_trans (by omega) hm2), Nat.cast_one] at this
  rw [Nat.cast_sub (le_trans (by omega) hm2), Nat.cast_one,
    show (#C.parts - 1 : ℝ) * ((#C.parts : ℝ) - 1) / (((k : ℝ) / (#C.parts : ℝ)) *
      (1 - (k : ℝ) / (#C.parts : ℝ)) * ((#C.parts : ℝ) - ((#C.parts : ℝ) - 1))) =
      (#C.parts : ℝ) ^ 2 * ((#C.parts : ℝ) - 1) ^ 2 / ((k : ℝ) * ((#C.parts : ℝ) - k)) from by
      field_simp [hm_pos.ne', hk_pos.ne', hmk_pos.ne']; ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (k : ℝ) ^ 2 ≤ ((#C.parts : ℝ) - 1) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_le 2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have h2 : (k : ℝ) * ((#C.parts : ℝ) - k) < ((k : ℝ) ^ 2 + (#C.parts : ℝ)) ^ 2 := by nlinarith
  have h3 := lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hk_pos))
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  nlinarith [sq_pos_of_pos hm_pos]

end Lemma10

section Corollary4

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_not_disjoint_clusterNbhd_le (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {N cBound : ℕ}
    (hN : ∀ K ∈ C.parts, #K ≤ N) (hc : ∀ i : V, #(clusterNbhd G C i) ≤ cBound) :
    #((Finset.univ ×ˢ Finset.univ).filter
        fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)) ≤
      Fintype.card V * cBound * N * maxOutDegree G := by
  let f := fun i : V ↦ (clusterNbhd G C i).biUnion fun K ↦
    K.biUnion fun u ↦ (outNbhd G u).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hsub : (Finset.univ ×ˢ Finset.univ).filter
      (fun q : V × V ↦ ¬ Disjoint (clusterNbhd G C q.1) (clusterNbhd G C q.2)) ⊆
      Finset.univ.biUnion f := by
    intro ⟨i, j⟩ hmem
    obtain ⟨K, hKi, hKj⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hmem).2
    obtain ⟨u, huj, huK⟩ := mem_clusterNbhd_iff.mp hKj
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨K, hKi, Finset.mem_biUnion.mpr ⟨u, (C.part_eq_iff_mem
        (subset_parts_of_mem_clusterNbhd hKj)).mp huK,
        Finset.mem_map.mpr ⟨j, mem_outNbhd_iff.mpr (mem_inNbhd_iff.mp huj), rfl⟩⟩⟩⟩
  calc _ ≤ #(Finset.univ.biUnion f) := Finset.card_le_card hsub
    _ ≤ ∑ i : V, #(f i) := Finset.card_biUnion_le
    _ ≤ ∑ _i : V, cBound * N * maxOutDegree G := Finset.sum_le_sum fun i _ ↦ by
      calc #(f i) ≤ ∑ K ∈ clusterNbhd G C i, #(K.biUnion fun u ↦
            (outNbhd G u).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) :=
          Finset.card_biUnion_le
        _ ≤ ∑ K ∈ clusterNbhd G C i, ∑ u ∈ K, #(outNbhd G u) :=
          Finset.sum_le_sum fun K _ ↦ Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun u _ ↦ (Finset.card_map _).le)
        _ ≤ ∑ K ∈ clusterNbhd G C i, ∑ _u ∈ K, maxOutDegree G :=
          Finset.sum_le_sum fun K _ ↦ Finset.sum_le_sum fun u _ ↦ card_outNbhd_le_maxOutDegree G u
        _ ≤ ∑ _K ∈ clusterNbhd G C i, N * maxOutDegree G := Finset.sum_le_sum fun K hK ↦ by
          simpa [Finset.sum_const] using
            Nat.mul_le_mul_right (maxOutDegree G) (hN K (subset_parts_of_mem_clusterNbhd hK))
        _ ≤ cBound * (N * maxOutDegree G) := by
          simpa [Finset.sum_const] using Nat.mul_le_mul_right (N * maxOutDegree G) (hc i)
        _ = cBound * N * maxOutDegree G := (mul_assoc _ _ _).symm
    _ = Fintype.card V * cBound * N * maxOutDegree G := by simp [Finset.sum_const, mul_assoc]

private lemma crd_gamma_term_le {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {k cBound : ℕ}
    (hk0 : 0 < k) (hkHalf : (k : ℝ) / (#C.parts : ℝ) < 1 / 2)
    (hc : ∀ i : V, #(clusterNbhd G C i) ≤ cBound) (hcm : cBound < #C.parts) (i j : V) :
    clusterGammaParam G C (crdClusterMeasure C k) 1 i *
        clusterGammaParam G C (crdClusterMeasure C k) 1 j ≤
      2 * ((cBound : ℝ) * (1 / ((k : ℝ) / (#C.parts : ℝ))) *
        ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound))) := by
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hkm : k < #C.parts := by
    have : (k : ℝ) < 1 / 2 * (#C.parts : ℝ) := (div_lt_iff₀ hm_pos).mp hkHalf
    exact_mod_cast (by linarith : (k : ℝ) < #C.parts)
  have h1p_gt : 1 / 2 < 1 - (k : ℝ) / (#C.parts : ℝ) := by linarith
  have h1p_pos : 0 < 1 - (k : ℝ) / (#C.parts : ℝ) := by linarith
  have hmc_pos : (0 : ℝ) < (#C.parts : ℝ) - cBound := sub_pos.mpr (Nat.cast_lt.mpr hcm)
  have hm1_nn : (0 : ℝ) ≤ (#C.parts : ℝ) - 1 := by
    have := Nat.ofNat_le_cast (α := ℝ).mpr (show 2 ≤ #C.parts by omega); linarith
  let R : ℝ := (cBound : ℝ) * ((#C.parts : ℝ) - 1) /
    (((k : ℝ) / (#C.parts : ℝ)) * (1 - (k : ℝ) / (#C.parts : ℝ)) * ((#C.parts : ℝ) - cBound))
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hprod_le : clusterGammaParam G C (crdClusterMeasure C k) 1 i *
      clusterGammaParam G C (crdClusterMeasure C k) 1 j ≤ R := le_of_sq_le_sq (by
    rw [mul_pow, sq R]
    exact mul_le_mul (clusterGammaParam_sq_crd_le_of_le hk0 hkm (hc i) hcm)
      (clusterGammaParam_sq_crd_le_of_le hk0 hkm (hc j) hcm) (sq_nonneg _) hR_nn) hR_nn
  have h1 : R ≤ (cBound : ℝ) * (#C.parts : ℝ) /
      ((1 / 2 : ℝ) * (((k : ℝ) / (#C.parts : ℝ)) * ((#C.parts : ℝ) - cBound))) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
      (by positivity) (by
        have := mul_le_mul_of_nonneg_right h1p_gt.le
          (show 0 ≤ ((k : ℝ) / (#C.parts : ℝ)) * ((#C.parts : ℝ) - cBound) by positivity)
        linarith)
  exact hprod_le.trans (h1.trans_eq (by
    field_simp [hm_pos.ne', hk_pos.ne', hmc_pos.ne']))

/-- Corollary 4 (`cor:crd_var_bound`, `a2_CRD.tex:461-473`) for `clusterTteHat` over a general
interference digraph, proving both the tighter `cBound^2` bound and the paper's `cBound^3`
bound with explicit constant `2`. -/
theorem variance_clusterTteHat_crd_le_maxOutDegree {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k N cBound : ℕ}
    {B : ℝ} (hk0 : 0 < k) (hkHalf : (k : ℝ) / (#C.parts : ℝ) < 1 / 2)
    (hN : ∀ K ∈ C.parts, #K ≤ N) (hc : ∀ i : V, #(clusterNbhd G C i) ≤ cBound)
    (hcm : cBound < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hB : HasBoundedOutcomes Y B)
    (hSign : HasConstantClusterSign G C Y) :
    variance (clusterTteHat G C Y (crdClusterMeasure C k) 1) (crdClusterMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 2 * (N : ℝ) * (maxOutDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) ∧
      variance (clusterTteHat G C Y (crdClusterMeasure C k) 1) (crdClusterMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 3 * (N : ℝ) * (maxOutDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) := by
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (by omega)
  have hkm : k < #C.parts := by
    have : (k : ℝ) < 1 / 2 * (#C.parts : ℝ) := (div_lt_iff₀ hm_pos).mp hkHalf
    exact_mod_cast (by linarith : (k : ℝ) < #C.parts)
  have := isProbabilityMeasure_crdClusterMeasure (le_of_lt hkm)
  let D : V → V → Prop := fun i j ↦ ¬ Disjoint (clusterNbhd G C i) (clusterNbhd G C j)
  have hvar := variance_clusterTteHat_le_of_covariance_nonpos (C := C) (ν := crdClusterMeasure C k)
    hB 1 D fun i j hnot ↦
      covariance_clusterUnitEst_crd_nonpos hk0 hkm hNI hLow hSign (not_not.mp hnot)
  let M : ℝ := 2 * ((cBound : ℝ) * (1 / ((k : ℝ) / (#C.parts : ℝ))) *
    ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)))
  let S := (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ D p.1 p.2)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hmc_pos : (0 : ℝ) < (#C.parts : ℝ) - cBound := sub_pos.mpr (Nat.cast_lt.mpr hcm)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hcard : (#S : ℝ) ≤ (Fintype.card V : ℝ) * cBound * N * maxOutDegree G := by
    exact_mod_cast card_not_disjoint_clusterNbhd_le G C hN hc
  have hsum_le : ∑ p ∈ S, clusterGammaParam G C (crdClusterMeasure C k) 1 p.1 *
      clusterGammaParam G C (crdClusterMeasure C k) 1 p.2 ≤
      ((Fintype.card V : ℝ) * cBound * N * maxOutDegree G) * M :=
    (Finset.sum_le_sum fun p _ ↦ crd_gamma_term_le hk0 hkHalf hc hcm p.1 p.2).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hM_nn)
  have htight : variance (clusterTteHat G C Y (crdClusterMeasure C k) 1)
      (crdClusterMeasure C k) ≤
      2 * (B ^ 2 / (Fintype.card V : ℝ)) *
        ((cBound : ℝ) ^ 2 * (N : ℝ) * (maxOutDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
        ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) := by
    by_cases hV0 : Fintype.card V = 0
    · simpa [hV0] using hvar.trans (by simp [hV0] : B ^ 2 / (Fintype.card V : ℝ) ^ 2 *
        ∑ p ∈ S, clusterGammaParam G C (crdClusterMeasure C k) 1 p.1 *
          clusterGammaParam G C (crdClusterMeasure C k) 1 p.2 ≤ 0)
    · have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
      exact hvar.trans ((mul_le_mul_of_nonneg_left hsum_le
        (div_nonneg (sq_nonneg B) (sq_nonneg _))).trans_eq (by
          dsimp only [M]; field_simp [hV_pos.ne', hm_pos.ne', hk_pos.ne', hmc_pos.ne']))
  refine ⟨htight, htight.trans ?_⟩
  by_cases hc0 : cBound = 0
  · subst hc0; simp
  · have hc1 : (1 : ℝ) ≤ cBound := by exact_mod_cast Nat.pos_of_ne_zero hc0
    have hc2_le : (cBound : ℝ) ^ 2 ≤ (cBound : ℝ) ^ 3 := by nlinarith
    gcongr

/-- Corollary 4 (`cor:crd_var_bound`) transferred to the unit-level `tteHat` under `crdGcrMeasure
C k`. -/
theorem variance_tteHat_crdGcrMeasure_le_maxOutDegree {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} {k N cBound : ℕ}
    {B : ℝ} (hk0 : 0 < k) (hkHalf : (k : ℝ) / (#C.parts : ℝ) < 1 / 2)
    (hN : ∀ K ∈ C.parts, #K ≤ N) (hc : ∀ i : V, #(clusterNbhd G C i) ≤ cBound)
    (hcm : cBound < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hB : HasBoundedOutcomes Y B)
    (hSign : HasConstantClusterSign G C Y) :
    variance (tteHat G Y (crdGcrMeasure C k) 1) (crdGcrMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 2 * (N : ℝ) * (maxOutDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) ∧
      variance (tteHat G Y (crdGcrMeasure C k) 1) (crdGcrMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 3 * (N : ℝ) * (maxOutDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) := by
  have hm_pos : (0 : ℝ) < #C.parts := Nat.cast_pos.mpr (by omega)
  have hkm : k < #C.parts := by
    have : (k : ℝ) < 1 / 2 * (#C.parts : ℝ) := (div_lt_iff₀ hm_pos).mp hkHalf
    exact_mod_cast (by linarith : (k : ℝ) < #C.parts)
  have hcomp : tteHat G Y (crdGcrMeasure C k) 1 ∘ clusterToUnit C =
      clusterTteHat G C Y (crdClusterMeasure C k) 1 := funext fun w ↦
    tteHat_crdGcrMeasure_clusterToUnit_eq_of_lt Y hk0 hkm (fun i ↦ lt_of_le_of_lt (hc i) hcm) w
  have hmap : variance (tteHat G Y (crdGcrMeasure C k) 1) (crdGcrMeasure C k) =
      variance (clusterTteHat G C Y (crdClusterMeasure C k) 1)
        (crdClusterMeasure C k) := by
    nth_rw 2 [crdGcrMeasure_def]
    rw [ProbabilityTheory.variance_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aemeasurable, hcomp]
  rw [hmap]
  exact variance_clusterTteHat_crd_le_maxOutDegree hk0 hkHalf hN hc hcm hNI hLow hB hSign

/-- Symmetric-graph Corollary 4 for `clusterTteHat` (`maxOutDegree G = maxInDegree G`). -/
theorem variance_clusterTteHat_crd_le_of_isSymmetric {G : Digraph V} [DecidableRel G.Adj]
    (hSymm : G.IsSymmetric) {C : Finpartition (Finset.univ : Finset V)}
    {Y : V → (V → Bool) → ℝ} {k N cBound : ℕ} {B : ℝ}
    (hk0 : 0 < k) (hkHalf : (k : ℝ) / (#C.parts : ℝ) < 1 / 2)
    (hN : ∀ K ∈ C.parts, #K ≤ N) (hc : ∀ i : V, #(clusterNbhd G C i) ≤ cBound)
    (hcm : cBound < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hB : HasBoundedOutcomes Y B)
    (hSign : HasConstantClusterSign G C Y) :
    variance (clusterTteHat G C Y (crdClusterMeasure C k) 1) (crdClusterMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 2 * (N : ℝ) * (maxInDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) ∧
      variance (clusterTteHat G C Y (crdClusterMeasure C k) 1) (crdClusterMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 3 * (N : ℝ) * (maxInDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) := by
  rw [← maxOutDegree_eq_maxInDegree_of_isSymmetric hSymm]
  exact variance_clusterTteHat_crd_le_maxOutDegree hk0 hkHalf hN hc hcm hNI hLow hB hSign

/-- Symmetric-graph Corollary 4 for unit-level `tteHat` under `crdGcrMeasure C k`. -/
theorem variance_tteHat_crdGcrMeasure_le_of_isSymmetric {G : Digraph V} [DecidableRel G.Adj]
    (hSymm : G.IsSymmetric) {C : Finpartition (Finset.univ : Finset V)}
    {Y : V → (V → Bool) → ℝ} {k N cBound : ℕ} {B : ℝ}
    (hk0 : 0 < k) (hkHalf : (k : ℝ) / (#C.parts : ℝ) < 1 / 2)
    (hN : ∀ K ∈ C.parts, #K ≤ N) (hc : ∀ i : V, #(clusterNbhd G C i) ≤ cBound)
    (hcm : cBound < #C.parts) (hNI : HasNeighborhoodInterference G Y)
    (hLow : HasLowOrderInteractions G Y 1) (hB : HasBoundedOutcomes Y B)
    (hSign : HasConstantClusterSign G C Y) :
    variance (tteHat G Y (crdGcrMeasure C k) 1) (crdGcrMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 2 * (N : ℝ) * (maxInDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) ∧
      variance (tteHat G Y (crdGcrMeasure C k) 1) (crdGcrMeasure C k) ≤
        2 * (B ^ 2 / (Fintype.card V : ℝ)) *
          ((cBound : ℝ) ^ 3 * (N : ℝ) * (maxInDegree G : ℝ) / ((k : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - cBound)) := by
  rw [← maxOutDegree_eq_maxInDegree_of_isSymmetric hSymm]
  exact variance_tteHat_crdGcrMeasure_le_maxOutDegree hk0 hkHalf hN hc hcm hNI hLow hB hSign

/-- Intended-domain joint non-vacuity witness on `Fin 6` partitioned into `m = 3` clusters
`{{0, 1}, {2, 3}, {4, 5}}`, `k = 1`, symmetric graph with self-loops and cross-cluster edges
(`#(clusterNbhd G C i) = 2 < 3`), and strictly positive `β = 1` outcome model. -/
theorem crd_var_bound_joint_witness :
    let G : Digraph (Fin 6) :=
      { Adj := fun a b ↦ (a.val / 2 = b.val / 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
          (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) }
    let C : Finpartition (Finset.univ : Finset (Fin 6)) :=
      { parts := {{0, 1}, {2, 3}, {4, 5}}, supIndep := by decide,
        sup_parts := by decide, bot_notMem := by decide }
    let Y : Fin 6 → (Fin 6 → Bool) → ℝ :=
      fun i z ↦ 1 + (2 : ℝ) * ((#(inNbhd G i) : ℝ))⁻¹ * ∑ j ∈ inNbhd G i, treatInd (z j)
    G.IsSymmetric ∧ #C.parts = 3 ∧ ((1 : ℝ) / (#C.parts : ℝ) < 1 / 2) ∧
      (∀ K ∈ C.parts, #K ≤ 2) ∧ (∀ i : Fin 6, #(clusterNbhd G C i) = 2) ∧
      HasNeighborhoodInterference G Y ∧ HasLowOrderInteractions G Y 1 ∧
      HasBoundedOutcomes Y 3 ∧ HasStrictConstantClusterSign G C Y ∧
      0 < totalTreatmentEffect Y ∧
      variance (clusterTteHat G C Y (crdClusterMeasure C 1) 1) (crdClusterMeasure C 1) ≤
        2 * ((3 : ℝ) ^ 2 / (Fintype.card (Fin 6) : ℝ)) *
          ((2 : ℝ) ^ 2 * (2 : ℝ) * (maxOutDegree G : ℝ) / ((1 : ℝ) / (#C.parts : ℝ))) *
          ((#C.parts : ℝ) / ((#C.parts : ℝ) - 2)) := by
  intro G C Y
  have hSymm : G.IsSymmetric := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [G]
  have hm : #C.parts = 3 := by decide
  have hkHalf : (1 : ℝ) / (#C.parts : ℝ) < 1 / 2 := by rw [hm]; norm_num
  have hN : ∀ K ∈ C.parts, #K ≤ 2 := by decide
  have hin : ∀ i : Fin 6, inNbhd G i =
      ![{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {2, 3, 4}, {3, 4, 5}, {1, 4, 5}] i := fun i ↦ by
    fin_cases i <;> (dsimp; ext j; fin_cases j <;> simp [mem_inNbhd_iff, G])
  have hin_card : ∀ i : Fin 6, #(inNbhd G i) = 3 := fun i ↦ by
    rw [hin i]; fin_cases i <;> decide
  have hpart : ∀ j : Fin 6,
      C.part j = ![{0, 1}, {0, 1}, {2, 3}, {2, 3}, {4, 5}, {4, 5}] j := fun j ↦ by
    fin_cases j <;> exact C.part_eq_of_mem (by decide) (by decide)
  have hcnbhd_eq : ∀ i : Fin 6, clusterNbhd G C i =
      ![{{0, 1}, {2, 3}}, {{0, 1}, {4, 5}}, {{0, 1}, {2, 3}},
        {{2, 3}, {4, 5}}, {{2, 3}, {4, 5}}, {{0, 1}, {4, 5}}] i := fun i ↦ by
    fin_cases i <;> (dsimp; rw [clusterNbhd_def, clusterImage_def, hin]; ext K; simp [hpart])
  have hcnbhd : ∀ i : Fin 6, #(clusterNbhd G C i) = 2 := fun i ↦ by
    rw [hcnbhd_eq i]; fin_cases i <;> decide
  have hNI : HasNeighborhoodInterference G Y := hasNeighborhoodInterference_iff.mpr
    fun i z z' hzz' ↦ by
      dsimp only [Y]; congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [hzz' j hj]
  have hc_eq : ∀ i : Fin 6, ∀ S : Finset (Fin 6), S ⊆ inNbhd G i →
      monomialCoeff G Y i S = if S = ∅ then 1 else if #S = 1 then (2 : ℝ) / 3 else 0 :=
    fun i S hS ↦ by
      let c : Finset (Fin 6) → ℝ := fun T ↦ if T = ∅ then 1 else if #T = 1 then 2 / 3 else 0
      refine monomialCoeff_eq_of_outcome_eq_sum (c := c) (fun z ↦ ?_) hS
      dsimp only [Y]; rw [hin_card i]
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (inNbhd G i))]
      simp only [c, ↓reduceIte, Finset.prod_empty, mul_one]; congr 1
      have hsing : ((inNbhd G i).powerset.erase ∅).filter (fun T ↦ #T = 1) =
          (inNbhd G i).powersetCard 1 := by
        ext T; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
          Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hT⟩, hc1⟩ ↦ ⟨hT, hc1⟩,
          fun ⟨hT, hc1⟩ ↦ ⟨⟨(Finset.card_pos.mp (by omega)).ne_empty, hT⟩, hc1⟩⟩
      have hzero : ∑ T ∈ ((inNbhd G i).powerset.erase ∅).filter (fun T ↦ ¬ #T = 1),
          (if T = ∅ then (1 : ℝ) else if #T = 1 then 2 / 3 else 0) *
            ∏ j ∈ T, treatInd (z j) = 0 :=
        Finset.sum_eq_zero fun T hT ↦ by
          have hT' := Finset.mem_filter.mp hT; simp [(Finset.mem_erase.mp hT'.1).1, hT'.2]
      rw [← Finset.sum_filter_add_sum_filter_not ((inNbhd G i).powerset.erase ∅) (fun T ↦ #T = 1)
          _, hzero, add_zero, hsing, Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : ({j} : Finset (Fin 6)) ≠ ∅ := Finset.singleton_ne_empty j
      simp only [Function.Embedding.coeFn_mk, hne, ↓reduceIte, Finset.card_singleton,
        Finset.prod_singleton]; norm_num
  have hLow : HasLowOrderInteractions G Y 1 := hasLowOrderInteractions_iff.mpr fun i S hS hgt ↦ by
    rw [hc_eq i S hS]
    have h1 : S ≠ ∅ := (Finset.card_pos.mp (by omega)).ne_empty
    have h2 : #S ≠ 1 := by omega
    simp [h1, h2]
  have hB : HasBoundedOutcomes Y 3 := hasBoundedOutcomes_iff.mpr fun i z ↦ by
    dsimp only [Y]; rw [hin_card i]
    have hsum_nn : 0 ≤ ∑ j ∈ inNbhd G i, treatInd (z j) :=
      Finset.sum_nonneg fun j _ ↦ treatInd_nonneg _
    have hsum_le : ∑ j ∈ inNbhd G i, treatInd (z j) ≤ 3 :=
      (Finset.sum_le_sum fun j _ ↦ treatInd_le_one _).trans (by simp [hin_card i])
    rw [abs_of_nonneg (by positivity)]; norm_num at *; linarith
  have hSign : HasStrictConstantClusterSign G C Y := hasStrictConstantClusterSign_iff.mpr
    (Or.inl fun i U ↦ by
      rw [xVec_apply]
      obtain ⟨u | K, rfl⟩ := (clusterSubsetsOneEquiv G C i).surjective U
      · simp only [clusterSubsetsOneEquiv_inl]
        have hflt : (nbhdSubsets G 1 i).filter (fun S ↦ clusterImage C S = ∅) = {∅} := by
          ext S; simp only [Finset.mem_filter, mem_nbhdSubsets_iff, clusterImage_eq_empty_iff,
            Finset.mem_singleton]
          exact ⟨And.right, fun h ↦ by subst h; simp⟩
        rw [hflt, Finset.sum_singleton, hc_eq i ∅ (Finset.empty_subset _)]; norm_num
      · simp only [clusterSubsetsOneEquiv_inr]
        have hpos_mem : ∀ S ∈ (nbhdSubsets G 1 i).filter (fun S ↦ clusterImage C S = {K.1}),
            monomialCoeff G Y i S = (2 : ℝ) / 3 := fun S hS ↦ by
          obtain ⟨hS1, hSim⟩ := Finset.mem_filter.mp hS
          obtain ⟨hSN, hScard⟩ := mem_nbhdSubsets_iff.mp hS1
          have hSne : S ≠ ∅ := fun h0 ↦ by
            rw [h0, clusterImage_empty] at hSim; exact Finset.singleton_ne_empty K.1 hSim.symm
          have hSc1 : #S = 1 := le_antisymm hScard
            (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne))
          rw [hc_eq i S hSN, ite_eq_right_iff.mpr (fun h ↦ absurd h hSne),
            ite_eq_left_iff.mpr (fun h ↦ absurd hSc1 h)]
        obtain ⟨j, hjN, hjK⟩ := mem_clusterNbhd_iff.mp K.2
        have hne_flt :
            ((nbhdSubsets G 1 i).filter (fun S ↦ clusterImage C S = {K.1})).Nonempty :=
          ⟨{j}, Finset.mem_filter.mpr ⟨mem_nbhdSubsets_iff.mpr
            ⟨Finset.singleton_subset_iff.mpr hjN, by simp⟩, by simp [clusterImage_def, hjK]⟩⟩
        rw [Finset.sum_congr rfl hpos_mem, Finset.sum_const, nsmul_eq_mul]
        exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne_flt)) (by norm_num))
  have htte : 0 < totalTreatmentEffect Y := by
    rw [totalTreatmentEffect_def]
    simp_rw [show ∀ i : Fin 6, Y i allTreat - Y i allControl = 2 from fun i ↦ by
      dsimp only [Y]; rw [hin_card i]; simp [hin_card i]]
    norm_num
  have hvar := (variance_clusterTteHat_crd_le_maxOutDegree (G := G) (C := C) (Y := Y)
    (k := 1) (N := 2) (cBound := 2) (B := 3) Nat.one_pos
    (by simpa [Nat.cast_one] using hkHalf) hN (fun i ↦ (hcnbhd i).le) (by rw [hm]; norm_num)
    hNI hLow hB hSign.hasConstantClusterSign).1
  refine ⟨hSymm, hm, hkHalf, hN, hcnbhd, hNI, hLow, hB, hSign, htte, ?_⟩
  simpa using hvar

end Corollary4

end Papers.arxiv_2405_07979
