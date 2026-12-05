module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18690.Defs
public import Papers.arxiv_2404_18690.Preliminaries
public import Papers.arxiv_2404_18690.Estimates
public import Papers.arxiv_2404_18690.SpectralityCase1
public import Papers.arxiv_2404_18690.SpectralityCase2
public import Papers.arxiv_2404_18690.Examples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Main Theorems and Remaining Examples

Formalizes the main theorems and remaining examples of Yali Zheng and Yingqing Xiao,
*"On the spectrality of a class of Moran measures"* (`arXiv:2404.18690`,
`main.tex`), entirely under standard Lean axioms:

* **Theorem 1.1 (`\label{thm 1.4}`, `main.tex:164-166`)**: `theorem1_1_isSpectralMeasure`,
  `theorem1_1_paperLambda_spectrum`, and `theorem1_1`, combining Case 1 (`SpectralityCase1`) and
  Case 2 (`SpectralityCase2`).
* **Example 4.2 (`\label{ex 5.4}`, `main.tex:812-827`)**: `ex42P`, `ex42D`,
  `ex42_not_satisfiesT3_one`, `isSpectralPair_moranPartial_ex42`, and
  `example4_2_isSpectralMeasure`.
* **Moran attractor support and Theorem 4.4 (`\label{thm 1.5}`, `main.tex:849-860`)**:
  `moranAttractor`, `moranAttractor_eq_unitCube_of_complete_digits`,
  `isTopologicalSupport_unitCube_restrict`,
  `moranMeasure_eq_restrict_unitCube_of_satisfiesT23Relaxed`, `theorem4_4_relaxed`, and
  `theorem4_4`.
* **Example 4.5 (`main.tex:863-880`)**: `ex45P`, `ex45D`, and `example4_5`, combining
  `theorem4_4_relaxed` with the repaired normalized tiling-set uniqueness from `Examples`.
* **Joint non-vacuity witnesses**: `nonvacuity_theorem1_1_case1`, `nonvacuity_theorem1_1_case2`,
  and `nonvacuity_theorem4_4`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators Pointwise

namespace Papers.arxiv_2404_18690

/-! ### 0. Local One-Dimensional Geometry Helpers -/

private lemma vec1_coord_eq (x : EuclideanSpace ℝ (Fin 1)) : vec1 (x 0) = x := by
  rw [← vec1Equiv_apply, ← vec1Equiv_symm_apply]
  exact vec1Equiv.apply_symm_apply x

private lemma measurePreserving_vec1 :
    MeasurePreserving vec1 (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hcomp := h2.comp h1
  have hfn : ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) = vec1 := by
    funext x; ext i; simp [vec1_apply]
  rwa [hfn] at hcomp

private lemma measurableSet_vec1_image {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (vec1 '' s) := by
  have himg : vec1 '' s = vec1Equiv.symm ⁻¹' s := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, vec1Equiv_symm_apply]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ by simpa [← htx] using ht, fun hx ↦ ⟨x 0, hx, vec1_coord_eq x⟩⟩
  rw [himg]
  exact hs.preimage vec1Equiv.symm.continuous.measurable

private lemma volume_vec1_image_of_measurableSet {s : Set ℝ} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (vec1 '' s) = (volume : Measure ℝ) s := by
  rw [← measurePreserving_vec1.map_eq,
    Measure.map_apply measurable_vec1 (measurableSet_vec1_image hs),
    Set.preimage_image_eq s vec1_injective]

/-! ### 1. Theorem 1.1 (`\label{thm 1.4}`, `main.tex:164-166`) -/

/-- Under the hypotheses **(T1)–(T3)** with infinitely many digit sets of cardinality at least
three, the dual-tower set `paperLambda p D σ` is a spectrum of `moranMeasure p D` for every sign
choice $\sigma \in \{-1, 1\}^{\mathbb{N}}$. -/
theorem theorem1_1_paperLambda_spectrum {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) (hinf : {n : ℕ | 3 ≤ (D n).card}.Infinite)
    {σ : ℕ → ℤ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    IsSpectralPair (moranMeasure p D) (paperLambda p D σ) :=
  isSpectralPair_paperLambda_of_infinite_card_ge_three hT hinf hσ

/-- Under the hypotheses **(T1)–(T3)**, the Moran measure `moranMeasure p D` is a spectral
measure. -/
theorem theorem1_1_isSpectralMeasure {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT123 p D) :
    IsSpectralMeasure (moranMeasure p D) := by
  rcases Set.finite_or_infinite {n : ℕ | 3 ≤ (D n).card} with hfin | hinf
  · exact isSpectralMeasure_of_finite_card_ge_three hT hfin
  · exact (isSpectralMeasure_iff _).mpr
      ⟨paperLambda p D (fun _ ↦ 1),
        theorem1_1_paperLambda_spectrum hT hinf (fun _ ↦ Or.inl rfl)⟩

/-- Combined statement of Theorem 1.1: under **(T1)–(T3)**, `moranMeasure p D` is a spectral
measure, and whenever infinitely many digit sets have cardinality at least three,
`paperLambda p D σ` is a spectrum for every $\sigma \in \{-1, 1\}^{\mathbb{N}}$. -/
theorem theorem1_1 {p : ℕ → ℤ} {D : ℕ → Finset ℤ} (hT : SatisfiesT123 p D) :
    IsSpectralMeasure (moranMeasure p D) ∧
      ({n : ℕ | 3 ≤ (D n).card}.Infinite →
        ∀ σ : ℕ → ℤ, (∀ j, σ j = 1 ∨ σ j = -1) →
          IsSpectralPair (moranMeasure p D) (paperLambda p D σ)) :=
  ⟨theorem1_1_isSpectralMeasure hT, fun hinf _ hσ ↦ theorem1_1_paperLambda_spectrum hT hinf hσ⟩

/-! ### 2. Example 4.2 (`\label{ex 5.4}`, `main.tex:812-827`) -/

/-- Scaling sequence $p_0 = 4$, $p_1 = 9$, $p_n = 4$ ($n \ge 2$) for Example 4.2. -/
def ex42P : ℕ → ℤ
  | 0 => 4
  | 1 => 9
  | _ + 2 => 4

@[simp] lemma ex42P_zero : ex42P 0 = 4 := by rfl
@[simp] lemma ex42P_one : ex42P 1 = 9 := by rfl
@[simp] lemma ex42P_add_two (n : ℕ) : ex42P (n + 2) = 4 := by rfl

/-- Digit sequence $\mathcal{D}_0 = \{0, 1\}$, $\mathcal{D}_1 = \{0, 2\}$,
$\mathcal{D}_n = \{0, 1\}$ ($n \ge 2$) for Example 4.2. -/
def ex42D : ℕ → Finset ℤ
  | 0 => {0, 1}
  | 1 => {0, 2}
  | _ + 2 => {0, 1}

@[simp] lemma ex42D_zero : ex42D 0 = {0, 1} := by rfl
@[simp] lemma ex42D_one : ex42D 1 = {0, 2} := by rfl
@[simp] lemma ex42D_add_two (n : ℕ) : ex42D (n + 2) = {0, 1} := by rfl

/-- The second factor $(p_1, \mathcal{D}_1) = (9, \{0, 2\})$ of Example 4.2 violates condition
**(T3)** because $2 \nmid 9 / \gcd(2, 9)$. -/
theorem ex42_not_satisfiesT3_one : ¬ SatisfiesT3 (ex42P 1) (ex42D 1) := by
  intro h
  have h2 : (2 : ℤ) ∣ 9 := h.card_eq.2
  omega

private lemma ex42P_ne_zero (k : ℕ) : ex42P k ≠ 0 := by
  match k with
  | 0 => decide
  | 1 => decide
  | _ + 2 => rw [ex42P_add_two]; decide

private lemma ex42D_nonempty (k : ℕ) : (ex42D k).Nonempty := by
  match k with
  | 0 => simp
  | 1 => simp
  | _ + 2 => simp

private lemma norm_fourierMeasure_moranPartial_ex42_sq (t : ℝ) :
    ‖fourierMeasure (moranPartial ex42P ex42D 2) (vec1 t)‖ ^ 2 =
      Real.cos (Real.pi * t / 4) ^ 2 * Real.cos (Real.pi * t / 18) ^ 2 := by
  rw [fourierMeasure_moranPartial ex42P_ne_zero ex42D_nonempty 2 t, Finset.prod_range_succ,
    Finset.prod_range_one]
  have hP1 : scaleProd ex42P 1 = 4 := by
    rw [scaleProd_succ, scaleProd_zero, ex42P_zero]; norm_num
  have hP2 : scaleProd ex42P 2 = 36 := by
    rw [scaleProd_succ, hP1, ex42P_one]; norm_num
  rw [hP1, hP2, ex42D_zero, ex42D_one, norm_mul, mul_pow,
    norm_maskPoly_pair_eq_abs_cos (by decide : (1 : ℤ) ≠ 0) (by decide : (4 : ℤ) ≠ 0),
    norm_maskPoly_pair_eq_abs_cos (by decide : (2 : ℤ) ≠ 0) (by decide : (36 : ℤ) ≠ 0),
    sq_abs, sq_abs]
  congr 2
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- The set $\{0, 9, 18, 27\}$ is a finite spectrum of the two-step partial convolution
`moranPartial ex42P ex42D 2`. -/
theorem isSpectralPair_moranPartial_ex42 :
    IsSpectralPair (moranPartial ex42P ex42D 2)
      ((fun m : ℤ ↦ vec1 (m : ℝ)) '' (({0, 9, 18, 27} : Finset ℤ) : Set ℤ)) := by
  have : IsProbabilityMeasure (moranPartial ex42P ex42D 2) :=
    isProbabilityMeasure_moranPartial ex42D_nonempty 2
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ
  have hcoe :
      ((fun m : ℤ ↦ vec1 (m : ℝ)) '' (({0, 9, 18, 27} : Finset ℤ) : Set ℤ)) =
        ((({0, 9, 18, 27} : Finset ℤ).image (fun m : ℤ ↦ vec1 (m : ℝ)) :
          Finset (EuclideanSpace ℝ (Fin 1))) : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [Finset.coe_image]
  rw [hcoe, spectralSum_eq_sum_of_finset,
    Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (vec1_injective h))]
  set x : ℝ := ξ 0
  have hξ : ξ = vec1 x := (vec1_coord_eq ξ).symm
  have hterm : ∀ m : ℤ,
      ‖fourierMeasure (moranPartial ex42P ex42D 2) (ξ + vec1 (m : ℝ))‖ ^ 2 =
        Real.cos (Real.pi * (x + (m : ℝ)) / 4) ^ 2 *
          Real.cos (Real.pi * (x + (m : ℝ)) / 18) ^ 2 := fun m ↦ by
    rw [hξ, ← vec1_add, norm_fourierMeasure_moranPartial_ex42_sq]
  simp_rw [hterm]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc18_4 : Real.cos (Real.pi * (x + ((18 : ℤ) : ℝ)) / 4) ^ 2 =
      Real.sin (Real.pi * x / 4) ^ 2 := by
    have harg : Real.pi * (x + ((18 : ℤ) : ℝ)) / 4 =
        (Real.pi * x / 4 + Real.pi / 2) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two, neg_sq]
  have hc18_18 : Real.cos (Real.pi * (x + ((18 : ℤ) : ℝ)) / 18) ^ 2 =
      Real.cos (Real.pi * x / 18) ^ 2 := by
    have harg : Real.pi * (x + ((18 : ℤ) : ℝ)) / 18 = Real.pi * x / 18 + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi, neg_sq]
  have hc9_18 : Real.cos (Real.pi * (x + ((9 : ℤ) : ℝ)) / 18) ^ 2 =
      Real.sin (Real.pi * x / 18) ^ 2 := by
    have harg : Real.pi * (x + ((9 : ℤ) : ℝ)) / 18 = Real.pi * x / 18 + Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, neg_sq]
  have hc27_4 : Real.cos (Real.pi * (x + ((27 : ℤ) : ℝ)) / 4) ^ 2 =
      Real.sin (Real.pi * (x + ((9 : ℤ) : ℝ)) / 4) ^ 2 := by
    have harg : Real.pi * (x + ((27 : ℤ) : ℝ)) / 4 =
        (Real.pi * (x + ((9 : ℤ) : ℝ)) / 4 + Real.pi / 2) + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two, neg_sq]
  have hc27_18 : Real.cos (Real.pi * (x + ((27 : ℤ) : ℝ)) / 18) ^ 2 =
      Real.sin (Real.pi * x / 18) ^ 2 := by
    have harg : Real.pi * (x + ((27 : ℤ) : ℝ)) / 18 =
        (Real.pi * x / 18 + Real.pi / 2) + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi, neg_sq, Real.cos_add_pi_div_two, neg_sq]
  rw [Int.cast_zero, add_zero, hc18_4, hc18_18, hc9_18, hc27_4, hc27_18]
  have h1 := Real.cos_sq_add_sin_sq (Real.pi * x / 4)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * (x + ((9 : ℤ) : ℝ)) / 4)
  have h3 := Real.cos_sq_add_sin_sq (Real.pi * x / 18)
  nlinarith

/-- Example 4.2: even though $(p_1, \mathcal{D}_1) = (9, \{0, 2\})$ fails **(T3)**, the Moran
measure `moranMeasure ex42P ex42D` is a spectral measure. -/
theorem example4_2_isSpectralMeasure : IsSpectralMeasure (moranMeasure ex42P ex42D) := by
  have hp2 : ∀ k, 2 ≤ |ex42P k| := fun k ↦ by
    match k with
    | 0 => decide
    | 1 => decide
    | _ + 2 => rw [ex42P_add_two]; decide
  have hbound : ∀ k, ∀ d ∈ ex42D k, |(d : ℝ)| / |(ex42P k : ℝ)| ≤ 1 := fun k d hd ↦ by
    match k with
    | 0 =>
      rw [ex42D_zero] at hd
      rw [ex42P_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    | 1 =>
      rw [ex42D_one] at hd
      rw [ex42P_one]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
    | n + 2 =>
      rw [ex42D_add_two] at hd
      rw [ex42P_add_two]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num
  have htail_p : ∀ k, 1 < ex42P (2 + k) := fun k ↦ by
    rw [show 2 + k = k + 2 by omega, ex42P_add_two]; norm_num
  have htail_t3 : ∀ k, SatisfiesT3 (ex42P (2 + k)) (ex42D (2 + k)) := fun k ↦ by
    rw [show 2 + k = k + 2 by omega, ex42P_add_two, ex42D_add_two]
    exact satisfiesT3_iff.mpr ⟨1, 0, 1, by decide, by decide, by decide, odd_one, by decide, rfl⟩
  obtain ⟨Λ', hΛ'⟩ := exists_int_spectrum_of_satisfiesT3 htail_p htail_t3
  exact (isSpectralMeasure_iff _).mpr
    ⟨_, isSpectralPair_moranMeasure_glue_int hp2 ex42D_nonempty zero_le_one hbound 2
      isSpectralPair_moranPartial_ex42 hΛ'⟩

/-! ### 3. Moran Attractor Support and Theorem 4.4 (`\label{thm 1.5}`, `main.tex:849-860`) -/

/-- The geometric Moran attractor (digit-expansion support set)
$T(\mathcal{P}, \mathcal{D}) = \{\sum_{n=0}^{\infty} d_n / P_{n+1} : d_n \in \mathcal{D}_n\}$
in `EuclideanSpace ℝ (Fin 1)`. -/
def moranAttractor (p : ℕ → ℤ) (D : ℕ → Finset ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ d : ℕ → ℤ, (∀ n, d n ∈ D n) ∧
    x = vec1 (∑' n : ℕ, (d n : ℝ) / (scaleProd p (n + 1) : ℝ))}

lemma moranAttractor_def (p : ℕ → ℤ) (D : ℕ → Finset ℤ) :
    moranAttractor p D =
      {x | ∃ d : ℕ → ℤ, (∀ n, d n ∈ D n) ∧
        x = vec1 (∑' n : ℕ, (d n : ℝ) / (scaleProd p (n + 1) : ℝ))} := by
  rfl

@[simp] lemma mem_moranAttractor_iff {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ moranAttractor p D ↔
      ∃ d : ℕ → ℤ, (∀ n, d n ∈ D n) ∧
        x = vec1 (∑' n : ℕ, (d n : ℝ) / (scaleProd p (n + 1) : ℝ)) := by
  rfl

private lemma tendsto_inv_scaleProd_zero {p : ℕ → ℤ} (hp : ∀ k, 1 < p k) :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (scaleProd p n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  · have hP : (0 : ℝ) < (scaleProd p n : ℝ) := by
      exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) n
    exact div_nonneg zero_le_one hP.le
  · have h2 : (2 : ℝ) ^ n ≤ (scaleProd p n : ℝ) := by
      exact_mod_cast two_pow_le_scaleProd hp n
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (pow_pos (by norm_num) n) h2

private lemma sum_range_pred_div_scaleProd {p : ℕ → ℤ} (hp : ∀ k, 1 < p k) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((p k - 1 : ℤ) : ℝ) / (scaleProd p (k + 1) : ℝ) =
      1 - 1 / (scaleProd p n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hPn : (scaleProd p n : ℝ) ≠ 0 := by
      exact_mod_cast scaleProd_ne_zero (fun k ↦ by linarith [hp k]) n
    have hpn : (p n : ℝ) ≠ 0 := by
      exact_mod_cast (show p n ≠ 0 by linarith [hp n])
    rw [scaleProd_succ, Int.cast_mul, Int.cast_sub, Int.cast_one]
    field_simp [hPn, hpn]
    ring

private lemma hasSum_pred_div_scaleProd {p : ℕ → ℤ} (hp : ∀ k, 1 < p k) :
    HasSum (fun k : ℕ ↦ ((p k - 1 : ℤ) : ℝ) / (scaleProd p (k + 1) : ℝ)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [sum_range_pred_div_scaleProd hp]
    simpa using tendsto_const_nhds.sub (tendsto_inv_scaleProd_zero hp)
  · intro k
    have hnum : (0 : ℝ) ≤ ((p k - 1 : ℤ) : ℝ) := by
      exact_mod_cast (show (0 : ℤ) ≤ p k - 1 by linarith [hp k])
    have hden : (0 : ℝ) < (scaleProd p (k + 1) : ℝ) := by
      exact_mod_cast scaleProd_pos (fun j ↦ by linarith [hp j]) (k + 1)
    exact div_nonneg hnum hden.le

/-- When every digit set is the complete residue system $\{0, 1, \dots, p_k - 1\}$ with
$p_k > 1$, the Moran attractor `moranAttractor p D` equals the unit interval `unitCube 1`. -/
theorem moranAttractor_eq_unitCube_of_complete_digits {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hp : ∀ k, 1 < p k)
    (hD : ∀ k, D k = (Finset.range (p k).toNat).image Int.ofNat) :
    moranAttractor p D = unitCube 1 := by
  have hmax_sum : HasSum (fun k : ℕ ↦ ((p k - 1 : ℤ) : ℝ) / (scaleProd p (k + 1) : ℝ)) 1 :=
    hasSum_pred_div_scaleProd hp
  ext x
  rw [mem_moranAttractor_iff, mem_unitCube_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hterm_nn : ∀ k : ℕ, 0 ≤ (d k : ℝ) / (scaleProd p (k + 1) : ℝ) := fun k ↦ by
      have hk := hd k
      rw [hD k, Finset.mem_image] at hk
      rcases hk with ⟨j, _, hjd⟩
      have hden : (0 : ℝ) < (scaleProd p (k + 1) : ℝ) := by
        exact_mod_cast scaleProd_pos (fun r ↦ by linarith [hp r]) (k + 1)
      rw [← hjd, Int.ofNat_eq_natCast]
      exact div_nonneg (by exact_mod_cast Nat.zero_le j) hden.le
    have hterm_le : ∀ k : ℕ,
        (d k : ℝ) / (scaleProd p (k + 1) : ℝ) ≤
          ((p k - 1 : ℤ) : ℝ) / (scaleProd p (k + 1) : ℝ) := fun k ↦ by
      have hk := hd k
      rw [hD k, Finset.mem_image] at hk
      rcases hk with ⟨j, hj, hjd⟩
      rw [Finset.mem_range] at hj
      have hden : (0 : ℝ) < (scaleProd p (k + 1) : ℝ) := by
        exact_mod_cast scaleProd_pos (fun r ↦ by linarith [hp r]) (k + 1)
      have hle_int : d k ≤ p k - 1 := by
        have hpk := hp k
        rw [← hjd, Int.ofNat_eq_natCast]
        omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle_int) hden.le
    have hsumm : Summable (fun k : ℕ ↦ (d k : ℝ) / (scaleProd p (k + 1) : ℝ)) :=
      Summable.of_nonneg_of_le hterm_nn hterm_le hmax_sum.summable
    intro i
    rw [vec1_apply]
    refine ⟨tsum_nonneg hterm_nn, ?_⟩
    exact (hsumm.tsum_le_tsum hterm_le hmax_sum.summable).trans_eq hmax_sum.tsum_eq
  · intro hx
    set t : ℝ := x 0
    have ht0 : 0 ≤ t := (hx 0).1
    have ht1 : t ≤ 1 := (hx 0).2
    have hxvec : x = vec1 t := (vec1_coord_eq x).symm
    rcases eq_or_lt_of_le ht1 with ht_eq | ht_lt
    · refine ⟨fun k ↦ p k - 1, fun k ↦ ?_, ?_⟩
      · rw [hD k, Finset.mem_image]
        refine ⟨(p k).toNat - 1, Finset.mem_range.mpr (by have := hp k; omega), ?_⟩
        have := hp k
        dsimp only
        rw [Int.ofNat_eq_natCast]
        omega
      · rw [hxvec, ht_eq, hmax_sum.tsum_eq]
    · let a : ℕ → ℤ := fun n ↦ ⌊t * (scaleProd p n : ℝ)⌋
      let d : ℕ → ℤ := fun n ↦ a (n + 1) - p n * a n
      have ha0 : a 0 = 0 := by
        simp only [a, scaleProd_zero, Int.cast_one, mul_one]
        exact Int.floor_eq_zero_iff.mpr ⟨ht0, ht_lt⟩
      have hd_bounds : ∀ n : ℕ, 0 ≤ d n ∧ d n < p n := fun n ↦ by
        have hpn_pos : (0 : ℝ) < (p n : ℝ) := by
          exact_mod_cast (show (0 : ℤ) < p n by linarith [hp n])
        have hlo : (a n : ℝ) ≤ t * (scaleProd p n : ℝ) := Int.floor_le _
        have hhi : t * (scaleProd p n : ℝ) < (a n : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul_lo : ((p n * a n : ℤ) : ℝ) ≤ t * (scaleProd p (n + 1) : ℝ) := by
          rw [scaleProd_succ, Int.cast_mul, Int.cast_mul]
          nlinarith
        have hmul_hi : t * (scaleProd p (n + 1) : ℝ) < ((p n * a n + p n : ℤ) : ℝ) := by
          rw [scaleProd_succ, Int.cast_mul, Int.cast_add, Int.cast_mul]
          nlinarith
        have ha_ge : p n * a n ≤ a (n + 1) := Int.le_floor.mpr hmul_lo
        have ha_lt : a (n + 1) < p n * a n + p n := by
          have h1 : (a (n + 1) : ℝ) < ((p n * a n + p n : ℤ) : ℝ) :=
            lt_of_le_of_lt (Int.floor_le _) hmul_hi
          exact_mod_cast h1
        exact ⟨by dsimp only [d]; omega, by dsimp only [d]; omega⟩
      have hpart : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, (d k : ℝ) / (scaleProd p (k + 1) : ℝ) =
            (a n : ℝ) / (scaleProd p n : ℝ) := fun n ↦ by
        induction n with
        | zero => simp [ha0]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hPn : (scaleProd p n : ℝ) ≠ 0 := by
            exact_mod_cast scaleProd_ne_zero (fun k ↦ by linarith [hp k]) n
          have hpn : (p n : ℝ) ≠ 0 := by
            exact_mod_cast (show p n ≠ 0 by linarith [hp n])
          simp only [d, scaleProd_succ, Int.cast_sub, Int.cast_mul]
          field_simp [hPn, hpn]
          ring
      have htend :
          Tendsto (fun n : ℕ ↦ (a n : ℝ) / (scaleProd p n : ℝ)) atTop (𝓝 t) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub (tendsto_inv_scaleProd_zero hp) :
            Tendsto (fun n : ℕ ↦ t - 1 / (scaleProd p n : ℝ)) atTop (𝓝 t))
          tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
        · have hPn : (0 : ℝ) < (scaleProd p n : ℝ) := by
            exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) n
          have hhi : t * (scaleProd p n : ℝ) < (a n : ℝ) + 1 := Int.lt_floor_add_one _
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hPn]
          linarith
        · have hPn : (0 : ℝ) < (scaleProd p n : ℝ) := by
            exact_mod_cast scaleProd_pos (fun k ↦ by linarith [hp k]) n
          rw [div_le_iff₀ hPn]
          exact Int.floor_le _
      have hhas : HasSum (fun k : ℕ ↦ (d k : ℝ) / (scaleProd p (k + 1) : ℝ)) t := by
        rw [hasSum_iff_tendsto_nat_of_nonneg]
        · simpa only [hpart] using htend
        · intro k
          have hden : (0 : ℝ) < (scaleProd p (k + 1) : ℝ) := by
            exact_mod_cast scaleProd_pos (fun r ↦ by linarith [hp r]) (k + 1)
          exact div_nonneg (by exact_mod_cast (hd_bounds k).1) hden.le
      refine ⟨d, fun k ↦ ?_, ?_⟩
      · rw [hD k, Finset.mem_image]
        have ⟨h0, hlt⟩ := hd_bounds k
        refine ⟨(d k).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        exact Int.toNat_of_nonneg h0
      · rw [hxvec, hhas.tsum_eq]

/-- The unit interval `unitCube 1` is the exact measure-theoretic topological support of Lebesgue
measure restricted to `unitCube 1`. -/
theorem isTopologicalSupport_unitCube_restrict (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ unitCube 1 ↔
      ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → x ∈ U →
        0 < (volume.restrict (unitCube 1)) U := by
  constructor
  · intro hx U hU hxU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    set t : ℝ := x 0
    have ht0 : 0 ≤ t := (mem_unitCube_iff.mp hx 0).1
    have ht1 : t ≤ 1 := (mem_unitCube_iff.mp hx 0).2
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    let I : Set ℝ := if t ≤ 1 / 2 then Set.Ioo t (t + δ) else Set.Ioo (t - δ) t
    have hI_meas : MeasurableSet I := by
      dsimp only [I]; split_ifs <;> exact measurableSet_Ioo
    have hI_vol : (volume : Measure ℝ) I = ENNReal.ofReal δ := by
      dsimp only [I]
      split_ifs <;> rw [Real.volume_Ioo] <;> congr 1 <;> ring
    have hI_sub : vec1 '' I ⊆ U ∩ unitCube 1 := by
      rintro _ ⟨u, hu, rfl⟩
      have hdist_cube : |u - t| < δ ∧ u ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [I] at hu
        split_ifs at hu with hle
        · rcases hu with ⟨h1, h2⟩
          exact ⟨by rw [abs_of_pos (by linarith)]; linarith, ⟨by linarith, by linarith⟩⟩
        · push Not at hle
          rcases hu with ⟨h1, h2⟩
          exact ⟨by rw [abs_of_neg (by linarith)]; linarith, ⟨by linarith, by linarith⟩⟩
      refine ⟨hball ?_, mem_unitCube_iff.mpr fun i ↦ by rw [vec1_apply]; exact hdist_cube.2⟩
      rw [Metric.mem_ball, ← vec1_coord_eq x, dist_vec1]
      linarith [hdist_cube.1]
    rw [Measure.restrict_apply hU.measurableSet]
    have hpos : (0 : ℝ≥0∞) < volume (vec1 '' I) := by
      rw [volume_vec1_image_of_measurableSet hI_meas, hI_vol]
      exact ENNReal.ofReal_pos.mpr hδ
    exact lt_of_lt_of_le hpos (measure_mono hI_sub)
  · intro hsupp
    by_contra hnot
    have hopen : IsOpen (unitCube 1)ᶜ := (isClosed_unitCube 1).isOpen_compl
    have hpos := hsupp (unitCube 1)ᶜ hopen hnot
    rw [Measure.restrict_apply hopen.measurableSet, Set.compl_inter_self, measure_empty] at hpos
    exact lt_irrefl _ hpos

private lemma complete_digits_of_satisfiesT23Relaxed {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT23Relaxed p D) (hcard : ∀ n, ((D n).card : ℤ) = p n) (n : ℕ) :
    D n = (Finset.range (p n).toNat).image Int.ofNat := by
  rcases hT.step n with h2 | h3
  · have hp3 : p n = 3 := by rw [← hcard n, h2.card_eq.1]; norm_num
    rcases satisfiesT2Step_iff.mp h2 with ⟨a, b, ha, hab, _, _, _, hD⟩
    have hbp : (b : ℝ) / (p n : ℝ) ≤ 2 / 3 := hT.t2_bound n a b ha hab hD
    rw [hp3] at hbp ⊢
    have hb_le : b ≤ 2 := by
      have : (b : ℝ) ≤ 2 := by norm_num at hbp; linarith
      exact_mod_cast this
    have ha1 : a = 1 := by omega
    have hb2 : b = 2 := by omega
    rw [hD, ha1, hb2]
    decide
  · have hp2 : p n = 2 := by rw [← hcard n, h3.card_eq.1]; norm_num
    rcases satisfiesT3_iff.mp h3 with ⟨d, _, _, hd_pos, hd_lt, _, _, _, hD⟩
    rw [hp2] at hd_lt ⊢
    have hd1 : d = 1 := by omega
    rw [hD, hd1]
    decide

/-- Under the relaxed conditions **(T2')**–**(T3)** with `#(D n) = p n` for all `n`, every digit
set is the complete residue system `{0, ..., p n - 1}`, so `moranMeasure p D` equals Lebesgue
measure on `unitCube 1` and `moranAttractor p D = unitCube 1`. -/
theorem moranMeasure_eq_restrict_unitCube_of_satisfiesT23Relaxed
    {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT23Relaxed p D) (hcard : ∀ n, ((D n).card : ℤ) = p n) :
    moranMeasure p D = volume.restrict (unitCube 1) ∧ moranAttractor p D = unitCube 1 :=
  ⟨moranMeasure_eq_restrict_unitCube_of_complete_digits hT.one_lt_p
      (complete_digits_of_satisfiesT23Relaxed hT hcard),
    moranAttractor_eq_unitCube_of_complete_digits hT.one_lt_p
      (complete_digits_of_satisfiesT23Relaxed hT hcard)⟩

/-- Relaxed form of Theorem 4.4 allowing $b_n / p_n \le 2 / 3$ (covering $(\{0, 1, 2\}, 3)$ in
Example 4.5): if `SatisfiesT23Relaxed p D` and `#(D n) = p n` for all `n`, then
`moranMeasure p D` is Lebesgue measure restricted to its support `moranAttractor p D`, has
spectrum $\mathbb{Z}$, and `moranAttractor p D` tiles $\mathbb{R}$ by $\mathbb{Z}$. -/
theorem theorem4_4_relaxed {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT23Relaxed p D) (hcard : ∀ n, ((D n).card : ℤ) = p n) :
    moranMeasure p D = volume.restrict (moranAttractor p D) ∧
      IsSpectralPair (moranMeasure p D) (Set.range (zLatticeVec (d := 1))) ∧
      TilesSpaceBy (moranAttractor p D) (Set.range (zLatticeVec (d := 1))) ∧
      IsTranslationalTile (moranAttractor p D) := by
  obtain ⟨hmeas, hattr⟩ := moranMeasure_eq_restrict_unitCube_of_satisfiesT23Relaxed hT hcard
  refine ⟨by rw [hmeas, hattr], ?_, ?_, ?_⟩
  · rw [hmeas]
    exact isSpectralPair_restrict_unitCube 1
  · rw [hattr]
    simpa using tilesSpaceBy_unitCube_vadd 0
  · rw [hattr]
    exact isTranslationalTile_unitCube 1

/-- Literal statement of Theorem 4.4 (`\label{thm 1.5}`, `main.tex:849-860`): under **(T2)** and
**(T3)** with `#(D n) = p n` for all `n`, `moranMeasure p D` is Lebesgue measure restricted to
its support `moranAttractor p D`, has spectrum $\mathbb{Z}$, and `moranAttractor p D` tiles
$\mathbb{R}$ by $\mathbb{Z}$. -/
theorem theorem4_4 {p : ℕ → ℤ} {D : ℕ → Finset ℤ}
    (hT : SatisfiesT23 p D) (hcard : ∀ n, ((D n).card : ℤ) = p n) :
    moranMeasure p D = volume.restrict (moranAttractor p D) ∧
      IsSpectralPair (moranMeasure p D) (Set.range (zLatticeVec (d := 1))) ∧
      TilesSpaceBy (moranAttractor p D) (Set.range (zLatticeVec (d := 1))) ∧
      IsTranslationalTile (moranAttractor p D) :=
  theorem4_4_relaxed hT.toRelaxed hcard

/-! ### 4. Example 4.5 (`main.tex:863-880`) -/

/-- Alternating scaling sequence $p_{2k} = 2$, $p_{2k+1} = 3$ for Example 4.5. -/
def ex45P (n : ℕ) : ℤ := if Even n then 2 else 3

/-- Alternating digit sequence $\mathcal{D}_{2k} = \{0, 1\}$, $\mathcal{D}_{2k+1} = \{0, 1, 2\}$
for Example 4.5. -/
def ex45D (n : ℕ) : Finset ℤ := if Even n then {0, 1} else {0, 1, 2}

lemma ex45P_def (n : ℕ) : ex45P n = if Even n then 2 else 3 := by rfl

lemma ex45D_def (n : ℕ) : ex45D n = if Even n then {0, 1} else {0, 1, 2} := by rfl

@[simp] lemma ex45P_even {n : ℕ} (hn : Even n) : ex45P n = 2 := by simp [ex45P_def, hn]

@[simp] lemma ex45P_odd {n : ℕ} (hn : Odd n) : ex45P n = 3 := by
  simp [ex45P_def, Nat.not_even_iff_odd.mpr hn]

@[simp] lemma ex45D_even {n : ℕ} (hn : Even n) : ex45D n = {0, 1} := by simp [ex45D_def, hn]

@[simp] lemma ex45D_odd {n : ℕ} (hn : Odd n) : ex45D n = {0, 1, 2} := by
  simp [ex45D_def, Nat.not_even_iff_odd.mpr hn]

private lemma ex45_satisfiesT23Relaxed : SatisfiesT23Relaxed ex45P ex45D := by
  rw [satisfiesT23Relaxed_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n a b ha hab hD ↦ ?_⟩
  · rcases Nat.even_or_odd n with hn | hn
    · rw [ex45P_even hn]; norm_num
    · rw [ex45P_odd hn]; norm_num
  · rcases Nat.even_or_odd n with hn | hn
    · rw [ex45P_even hn, ex45D_even hn]
      exact Or.inr (satisfiesT3_iff.mpr
        ⟨1, 0, 1, by decide, by decide, by decide, odd_one, by decide, rfl⟩)
    · rw [ex45P_odd hn, ex45D_odd hn]
      exact Or.inl (satisfiesT2Step_iff.mpr
        ⟨1, 2, by decide, by decide, by decide, Or.inl (by decide), by decide, rfl⟩)
  · rcases Nat.even_or_odd n with hn | hn
    · rw [ex45D_even hn] at hD
      have hcard := congrArg Finset.card hD
      have h3 : ({0, a, b} : Finset ℤ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab.ne]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      rw [h3] at hcard
      norm_num at hcard
    · rw [ex45P_odd hn]
      rw [ex45D_odd hn] at hD
      have hb_mem : b ∈ ({0, 1, 2} : Finset ℤ) := by rw [hD]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      have hb2 : b = 2 := by omega
      rw [hb2]
      norm_num

private lemma ex45_card_eq (n : ℕ) : ((ex45D n).card : ℤ) = ex45P n := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [ex45D_even hn, ex45P_even hn]; decide
  · rw [ex45D_odd hn, ex45P_odd hn]; decide

/-- Example 4.5 (`main.tex:863-880`): for the alternating sequence `(2, {0, 1})` and
`(3, {0, 1, 2})`, `moranMeasure ex45P ex45D` equals Lebesgue measure on `unitCube 1`, its
attractor support is `unitCube 1`, $\mathbb{Z}$ is both a spectrum of the measure and a tiling
set of its support, and $\mathbb{Z}$ is the unique tiling set containing `0`. -/
theorem example4_5 :
    moranMeasure ex45P ex45D = volume.restrict (unitCube 1) ∧
      moranAttractor ex45P ex45D = unitCube 1 ∧
      IsSpectralPair (moranMeasure ex45P ex45D) (Set.range (zLatticeVec (d := 1))) ∧
      TilesSpaceBy (moranAttractor ex45P ex45D) (Set.range (zLatticeVec (d := 1))) ∧
      ∀ T : Set (EuclideanSpace ℝ (Fin 1)),
        TilesSpaceBy (moranAttractor ex45P ex45D) T →
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ T →
        T = Set.range (zLatticeVec (d := 1)) := by
  obtain ⟨hmeas, hattr⟩ :=
    moranMeasure_eq_restrict_unitCube_of_satisfiesT23Relaxed ex45_satisfiesT23Relaxed ex45_card_eq
  obtain ⟨_, hsp, htile, _⟩ := theorem4_4_relaxed ex45_satisfiesT23Relaxed ex45_card_eq
  refine ⟨hmeas, hattr, hsp, htile, fun T hT h0 ↦ ?_⟩
  rw [hattr] at hT
  exact tilesSpaceBy_unitCube_eq_zLattice_of_zero_mem hT h0

/-! ### 5. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for Theorem 1.1 (Case 1): exhibits a sequence `(p, D)` satisfying
**(T1)–(T3)** simultaneously containing **(T3)** steps, **(T2)** steps, and infinitely many
**(T1)** steps of unbounded cardinality. -/
theorem nonvacuity_theorem1_1_case1 :
    ∃ p D, SatisfiesT123 p D ∧ {n | 3 ≤ (D n).card}.Infinite ∧
      (∀ M : ℕ, ∃ n, M < (D n).card) ∧
      (∃ n, SatisfiesT2Step (p n) (D n)) ∧
      (∃ n, SatisfiesT3 (p n) (D n)) := by
  let p : ℕ → ℤ := fun
    | 0 => 4
    | 1 => 6
    | k + 2 => 2 * ((k + 4 : ℕ) : ℤ)
  let D : ℕ → Finset ℤ := fun
    | 0 => {0, 1}
    | 1 => {0, 1, 2}
    | k + 2 => (Finset.range (k + 4)).image Int.ofNat
  have hcard_tail : ∀ k : ℕ, (D (k + 2)).card = k + 4 := fun k ↦ by
    dsimp only [D]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range]
  have ht3_zero : SatisfiesT3 (p 0) (D 0) :=
    satisfiesT3_iff.mpr ⟨1, 0, 1, by decide, by decide, by decide, odd_one, by decide, rfl⟩
  have ht2_one : SatisfiesT2Step (p 1) (D 1) :=
    satisfiesT2Step_iff.mpr
      ⟨1, 2, by decide, by decide, by decide, Or.inl (by decide), by decide, rfl⟩
  have ht1_tail : ∀ k : ℕ, SatisfiesT1 (p (k + 2)) (D (k + 2)) := fun k ↦
    satisfiesT1_iff.mpr
      ⟨k + 4, by omega, rfl, ⟨2, by dsimp only [p]; ring⟩, by dsimp only [p]; omega⟩
  have hT : SatisfiesT123 p D := by
    rw [satisfiesT123_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, ⟨1 / 2, by norm_num, fun n a b ha hab hD ↦ ?_⟩⟩
    · match n with
      | 0 => decide
      | 1 => decide
      | k + 2 => dsimp only [p]; omega
    · match n with
      | 0 => exact Or.inr (Or.inr ht3_zero)
      | 1 => exact Or.inr (Or.inl ht2_one)
      | k + 2 => exact Or.inl (ht1_tail k)
    · have h3 : ({0, a, b} : Finset ℤ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab.ne]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      match n with
      | 0 =>
        have hc := congrArg Finset.card hD
        rw [h3] at hc
        norm_num [D] at hc
      | 1 =>
        have hb_mem : b ∈ ({0, 1, 2} : Finset ℤ) := by dsimp only [D] at hD; rw [hD]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        have hb2 : b = 2 := by omega
        dsimp only [p]
        rw [hb2]
        norm_num
      | k + 2 =>
        have hc := congrArg Finset.card hD
        rw [hcard_tail k, h3] at hc
        omega
  refine ⟨p, D, hT, ?_, fun M ↦ ⟨M + 2, by rw [hcard_tail M]; omega⟩, ⟨1, ht2_one⟩, ⟨0, ht3_zero⟩⟩
  refine Set.infinite_of_forall_exists_gt fun m ↦ ⟨m + 2, ?_, by omega⟩
  change 3 ≤ (D (m + 2)).card
  rw [hcard_tail m]
  omega

/-- Joint non-vacuity witness for Theorem 1.1 (Case 2): exhibits a sequence `(p, D)` satisfying
**(T1)–(T3)** with finitely many steps of cardinality at least three, yet containing both a
**(T1)** step and a **(T2)** step. -/
theorem nonvacuity_theorem1_1_case2 :
    ∃ p D, SatisfiesT123 p D ∧ {n | 3 ≤ (D n).card}.Finite ∧
      (∃ n, SatisfiesT1 (p n) (D n)) ∧
      (∃ n, SatisfiesT2Step (p n) (D n)) := by
  let p : ℕ → ℤ := fun
    | 0 => 8
    | 1 => 6
    | _ + 2 => 4
  let D : ℕ → Finset ℤ := fun
    | 0 => (Finset.range 4).image Int.ofNat
    | 1 => {0, 1, 2}
    | _ + 2 => {0, 1}
  have ht1_zero : SatisfiesT1 (p 0) (D 0) :=
    satisfiesT1_iff.mpr ⟨4, by decide, rfl, by decide, by decide⟩
  have ht2_one : SatisfiesT2Step (p 1) (D 1) :=
    satisfiesT2Step_iff.mpr
      ⟨1, 2, by decide, by decide, by decide, Or.inl (by decide), by decide, rfl⟩
  have ht3_tail : ∀ k : ℕ, SatisfiesT3 (p (k + 2)) (D (k + 2)) := fun _ ↦ by
    dsimp only [p, D]
    exact satisfiesT3_iff.mpr ⟨1, 0, 1, by decide, by decide, by decide, odd_one, by decide, rfl⟩
  have hT : SatisfiesT123 p D := by
    rw [satisfiesT123_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, ⟨1 / 2, by norm_num, fun n a b ha hab hD ↦ ?_⟩⟩
    · match n with
      | 0 => decide
      | 1 => decide
      | _ + 2 => dsimp only [p]; decide
    · match n with
      | 0 => exact Or.inl ht1_zero
      | 1 => exact Or.inr (Or.inl ht2_one)
      | k + 2 => exact Or.inr (Or.inr (ht3_tail k))
    · have h3 : ({0, a, b} : Finset ℤ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hab.ne]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
      match n with
      | 0 =>
        have hc := congrArg Finset.card hD
        rw [h3] at hc
        have h4 : (D 0).card = 4 := by decide
        omega
      | 1 =>
        have hb_mem : b ∈ ({0, 1, 2} : Finset ℤ) := by dsimp only [D] at hD; rw [hD]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        have hb2 : b = 2 := by omega
        dsimp only [p]
        rw [hb2]
        norm_num
      | _ + 2 =>
        have hc := congrArg Finset.card hD
        rw [h3] at hc
        norm_num [D] at hc
  refine ⟨p, D, hT, ?_, ⟨0, ht1_zero⟩, ⟨1, ht2_one⟩⟩
  refine (Set.finite_Iio 2).subset fun n hn ↦ ?_
  change 3 ≤ (D n).card at hn
  match n with
  | 0 => exact Set.mem_Iio.mpr (by decide)
  | 1 => exact Set.mem_Iio.mpr (by decide)
  | k + 2 =>
    have hc : (D (k + 2)).card = 2 := by dsimp only [D]; decide
    omega

/-- Joint non-vacuity witness for the literal statement of Theorem 4.4 (`SatisfiesT23 p D`
together with `#(D n) = p n` for all `n`). -/
theorem nonvacuity_theorem4_4 :
    ∃ p D, SatisfiesT23 p D ∧ ∀ n, ((D n).card : ℤ) = p n := by
  refine ⟨fun _ ↦ 2, fun _ ↦ {0, 1}, ?_, fun _ ↦ by dsimp only; decide⟩
  rw [satisfiesT23_iff]
  refine ⟨fun _ ↦ by decide, fun _ ↦ Or.inr (satisfiesT3_iff.mpr
    ⟨1, 0, 1, by decide, by decide, by decide, odd_one, by decide, rfl⟩),
    ⟨0, by norm_num, fun _ a b ha hab hD ↦ ?_⟩⟩
  have h3 : ({0, a, b} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hab.ne]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
  have hc := congrArg Finset.card hD
  rw [h3] at hc
  norm_num at hc

end Papers.arxiv_2404_18690
