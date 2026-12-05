module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan D. Sokal, James Walrad,
   "Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi,
   \infty)$", arXiv:2404.12131, https://arxiv.org/abs/2404.12131. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.WallContinuedFraction
public import Papers.arxiv_2404_12131.Defs

/-!
# Wall's Theorem on `[0, ξ]` (Theorem 1)

This module formalizes Theorem 1 of Sokal–Walrad (`arXiv:2404.12131`) under
standard Lean axioms: the equivalence `(a) ↔ (b) ↔ (c)` characterizing Stieltjes moment sequences
supported in `[0, ξ]` (`ξ ≥ 0`), uniqueness of the representing measure, and the dominance proof
of `(c) → (a)` from Footnote 2 (`g₀ ∈ (0, 1]` dominated by `g₀ = 0`).

## Main declarations

- `Papers.arxiv_2404_12131.unique_representing_measure_Icc`,
  `Papers.arxiv_2404_12131.unique_representing_measure_support_Icc`,
  `Papers.arxiv_2404_12131.representsStieltjesMoment_Ioi_eq_zero_iff_support_subset_Icc`
- `Papers.arxiv_2404_12131.wall_a_iff_b`, `Papers.arxiv_2404_12131.wall_b_iff_c`,
  `Papers.arxiv_2404_12131.wall_a_iff_c`, `Papers.arxiv_2404_12131.wall_tfae`,
  `Papers.arxiv_2404_12131.wall_a_iff_b_support`, `Papers.arxiv_2404_12131.wall_tfae_support`

## Source correspondence

- `main.tex` (`arXiv:2404.12131`):
  - Theorem 1: `wall_a_iff_b`, `wall_b_iff_c`, `wall_a_iff_c`, `wall_tfae`,
    `wall_a_iff_b_support`, `wall_tfae_support`, `unique_representing_measure_Icc`,
    `unique_representing_measure_support_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12131

open Filter MeasureTheory PaperLib Topology
open scoped PowerSeries

/-- For a Stieltjes representing measure `ρ`, assigning zero mass to `(ξ, ∞)` is equivalent to
having topological support contained in `[0, ξ]`. -/
theorem representsStieltjesMoment_Ioi_eq_zero_iff_support_subset_Icc {ξ : ℝ}
    {ρ : Measure ℝ} {a : ℕ → ℝ} (hρ : RepresentsStieltjesMoment ρ a) :
    ρ (Set.Ioi ξ) = 0 ↔ ρ.support ⊆ Set.Icc 0 ξ := by
  constructor
  · intro hIoi
    refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hρ.measure_Iio_zero hIoi)
    rcases lt_or_ge x 0 with h | h
    · exact Or.inl h
    · right
      by_contra hle
      exact hx ⟨h, not_lt.mp hle⟩
  · intro hsupp
    refine measure_mono_null (fun x (hx : ξ < x) ↦ ?_) ρ.measure_compl_support
    exact fun hxs ↦ (not_le_of_gt hx) (hsupp hxs).2

/-- Uniqueness in Theorem 1(a): if a Borel measure `ρ₁` represents `a` on `[0, ∞)` and assigns
zero mass to `(ξ, ∞)`, then any other Stieltjes representing measure `ρ₂` for `a` equals `ρ₁`.
-/
theorem unique_representing_measure_Icc {ξ : ℝ} {ρ₁ ρ₂ : Measure ℝ} {a : ℕ → ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hIoi₁ : ρ₁ (Set.Ioi ξ) = 0)
    (hρ₂ : RepresentsStieltjesMoment ρ₂ a) :
    ρ₁ = ρ₂ :=
  MeasureTheory.unique_representsStieltjesMoment_Icc hρ₁ hIoi₁ hρ₂

/-- Uniqueness in Theorem 1(a) in terms of topological support: if `ρ₁` represents `a` on
`[0, ∞)` with `ρ₁.support ⊆ [0, ξ]`, then any other Stieltjes representing measure `ρ₂` equals
`ρ₁`. -/
theorem unique_representing_measure_support_Icc {ξ : ℝ} {ρ₁ ρ₂ : Measure ℝ} {a : ℕ → ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hsupp₁ : ρ₁.support ⊆ Set.Icc 0 ξ)
    (hρ₂ : RepresentsStieltjesMoment ρ₂ a) :
    ρ₁ = ρ₂ :=
  unique_representing_measure_Icc hρ₁
    ((representsStieltjesMoment_Ioi_eq_zero_iff_support_subset_Icc hρ₁).mpr hsupp₁) hρ₂

/-- Theorem 1 `(a) ↔ (b)`: `a` has a Stieltjes representing measure supported in `[0, ξ]` iff
there exist `c ≥ 0` and `g : ℕ → [0, 1]` with `g 0 = 0` such that
`mk a = C c * sFraction (wallAlphaCoeff ξ g)`. -/
theorem wall_a_iff_b {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ (Set.Ioi ξ) = 0) ↔
      ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g) := by
  simpa [wallAlphaCoeff_def] using
    MeasureTheory.exists_representsStieltjesMoment_Icc_iff_wallSFrac (a := a) hξ

private lemma measure_Ioi_eq_zero_of_le_mul_pow {ρ : Measure ℝ} {a : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ a) {ξ c : ℝ} (hξ : 0 ≤ ξ)
    (hle : ∀ n : ℕ, a n ≤ c * ξ ^ n) :
    ρ (Set.Ioi ξ) = 0 := by
  have := hρ.isFiniteMeasure
  have hae : ∀ᵐ x ∂ρ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    convert hρ.measure_Iio_zero using 2
    ext x; simp
  rcases eq_or_lt_of_le hξ with rfl | hξ_pos
  · have ha1 : a 1 ≤ 0 := by simpa using hle 1
    have hint : Integrable (fun x : ℝ ↦ x) ρ := by simpa using hρ.integrable_pow 1
    have h1 : ∫ x : ℝ, x ∂ρ = a 1 := by simpa using hρ.integral_pow_eq 1
    have h0 : ∫ x : ℝ, x ∂ρ = 0 := le_antisymm (h1.le.trans ha1) (integral_nonneg_of_ae hae)
    have hae_zero : ∀ᵐ x ∂ρ, x = 0 := (integral_eq_zero_iff_of_nonneg_ae hae hint).mp h0
    refine measure_mono_null (fun x (hx : 0 < x) ↦ hx.ne') (ae_iff.mp hae_zero)
  · have hIci : ∀ ε > (0 : ℝ), ρ (Set.Ici (ξ + ε)) = 0 := fun ε hε ↦ by
      have hmul_le : ∀ n : ℕ, (ξ + ε) ^ n * ρ.real (Set.Ici (ξ + ε)) ≤ c * ξ ^ n := fun n ↦ by
        have h1 : (ξ + ε) ^ n * ρ.real (Set.Ici (ξ + ε)) ≤
            ∫ x in Set.Ici (ξ + ε), x ^ n ∂ρ := by
          rw [mul_comm, ← smul_eq_mul, ← MeasureTheory.setIntegral_const]
          exact setIntegral_mono_on
            (integrableOn_const (C := (ξ + ε) ^ n) (hs := (measure_lt_top ρ _).ne))
            (hρ.integrable_pow n).integrableOn measurableSet_Ici fun x hx ↦
            pow_le_pow_left₀ (by linarith) hx n
        have h2 : ∫ x in Set.Ici (ξ + ε), x ^ n ∂ρ ≤ ∫ x : ℝ, x ^ n ∂ρ :=
          setIntegral_le_integral (hρ.integrable_pow n) (hae.mono fun x hx ↦ pow_nonneg hx n)
        exact h1.trans (h2.trans ((hρ.integral_pow_eq n).symm ▸ hle n))
      have hreal_le : ∀ n : ℕ, ρ.real (Set.Ici (ξ + ε)) ≤ c * (ξ / (ξ + ε)) ^ n := fun n ↦ by
        have hpos : 0 < (ξ + ε) ^ n := pow_pos (by linarith) n
        rw [div_pow, mul_div_assoc', le_div_iff₀ hpos, mul_comm]
        exact hmul_le n
      have hratio : ξ / (ξ + ε) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have htend : Tendsto (fun n : ℕ ↦ c * (ξ / (ξ + ε)) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hξ (by linarith)) hratio)
      have hreal0 : ρ.real (Set.Ici (ξ + ε)) = 0 :=
        le_antisymm (ge_of_tendsto htend (Eventually.of_forall hreal_le)) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top ρ _)
    have hEq : Set.Ioi ξ = ⋃ k : ℕ, Set.Ici (ξ + ((k : ℝ) + 1)⁻¹) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨k, by rw [one_div] at hk; linarith⟩
      · have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        linarith
    rw [hEq]
    exact measure_iUnion_null fun k ↦ hIci _ (by positivity)

/-- Theorem 1 `(c) → (a)` via the dominance argument of Footnote 2: replacing `g 0 ∈ (0, 1]` by `0`
only increases `wallAlphaCoeff ξ g 0` while fixing higher coefficients, giving `a n ≤ c * ξ ^ n`
and forcing support in `[0, ξ]`. -/
theorem wall_c_implies_a {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ}
    (hc : ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
      PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)) :
    ∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ (Set.Ioi ξ) = 0 := by
  rcases hc with ⟨c, g, hc_nn, hgcc, ha_s⟩
  have hα_nn : ∀ k, 0 ≤ wallAlphaCoeff ξ g k :=
    wallAlphaCoeff_nonneg hξ (fun j ↦ (hgcc j).1) (fun j ↦ (hgcc j).2)
  obtain ⟨ρ, hρ⟩ := exists_representsStieltjesMoment_of_sFraction hc_nn hα_nn ha_s
  let g' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else g k
  have hg'0 : g' 0 = 0 := rfl
  have hg'cc : ∀ k, g' k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    cases k with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ k => simpa [g'] using hgcc (k + 1)
  have hα_le : ∀ k, wallAlphaCoeff ξ g k ≤ wallAlphaCoeff ξ g' k := fun k ↦ by
    cases k with
    | zero =>
      simp only [wallAlphaCoeff_apply, sub_zero, g', Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      have hg1 : 0 ≤ g 1 := (hgcc 1).1
      have hg0 : 0 ≤ g 0 := (hgcc 0).1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self 1 hg0) hξ) hg1
    | succ k =>
      simp [wallAlphaCoeff_apply, g']
  let a' : ℕ → ℝ := fun n ↦ PowerSeries.coeff n
    (PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g'))
  have ha'_s : PowerSeries.mk a' =
      PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g') := by
    ext n; simp [a']
  obtain ⟨ρ', hρ', hIoi'⟩ := (wall_a_iff_b hξ).mpr ⟨c, g', hc_nn, hg'0, hg'cc, ha'_s⟩
  have ha'_le : ∀ n : ℕ, a' n ≤ c * ξ ^ n := fun n ↦ by
    have := hρ'.isFiniteMeasure
    have hae' : ∀ᵐ x ∂ρ', x ∈ Set.Icc 0 ξ := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hρ'.measure_Iio_zero hIoi')
      rcases lt_or_ge x 0 with h | h
      · exact Or.inl h
      · right; by_contra hle; exact hx ⟨h, not_lt.mp hle⟩
    have hpow_le : ∀ᵐ x ∂ρ', x ^ n ≤ ξ ^ n :=
      hae'.mono fun x hx ↦ pow_le_pow_left₀ hx.1 hx.2 n
    have hint_le : ∫ x : ℝ, x ^ n ∂ρ' ≤ ∫ _ : ℝ, ξ ^ n ∂ρ' :=
      integral_mono_ae (hρ'.integrable_pow n) (integrable_const _) hpow_le
    have h0 : ρ'.real Set.univ = c := by
      have ha0 : a' 0 = c := by simp [a']
      simpa [ha0] using hρ'.integral_pow_eq 0
    rw [hρ'.integral_pow_eq n, integral_const, smul_eq_mul, h0] at hint_le
    exact hint_le
  have ha_le : ∀ n : ℕ, a n ≤ c * ξ ^ n := fun n ↦ by
    have h1 : a n = c * PowerSeries.coeff n (PowerSeries.sFraction (wallAlphaCoeff ξ g)) := by
      simpa using congrArg (PowerSeries.coeff n) ha_s
    have h2 : a' n = c * PowerSeries.coeff n (PowerSeries.sFraction (wallAlphaCoeff ξ g')) := by
      simp [a']
    have hmono := PowerSeries.coeff_sFraction_mono hα_nn hα_le n
    rw [h1]
    exact (mul_le_mul_of_nonneg_left hmono hc_nn).trans (h2 ▸ ha'_le n)
  exact ⟨ρ, hρ, measure_Ioi_eq_zero_of_le_mul_pow hρ hξ ha_le⟩

/-- Theorem 1 `(b) ↔ (c)`: relaxing `g 0 = 0` to `g 0 ∈ [0, 1]` yields an equivalent condition. -/
theorem wall_b_iff_c {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    (∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)) ↔
      (∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)) :=
  ⟨fun ⟨c, g, hc, _, hgcc, ha⟩ ↦ ⟨c, g, hc, hgcc, ha⟩,
    fun hc ↦ (wall_a_iff_b hξ).mp (wall_c_implies_a hξ hc)⟩

/-- Theorem 1 `(a) ↔ (c)`. -/
theorem wall_a_iff_c {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ (Set.Ioi ξ) = 0) ↔
      (∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)) :=
  (wall_a_iff_b hξ).trans (wall_b_iff_c hξ)

/-- **Theorem 1 (Wall 1940)**: full three-way equivalence `(a) ↔ (b) ↔ (c)` characterizing
Stieltjes moment sequences supported in `[0, ξ]` for `ξ ≥ 0`. -/
theorem wall_tfae {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℕ → ℝ) :
    List.TFAE
      [ ∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ (Set.Ioi ξ) = 0
      , ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)
      , ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)
      ] := by
  tfae_have 1 ↔ 2 := wall_a_iff_b hξ
  tfae_have 2 ↔ 3 := wall_b_iff_c hξ
  tfae_finish

/-- Theorem 1 `(a) ↔ (b)` stated explicitly with topological support `ρ.support ⊆ Set.Icc 0 ξ`
and uniqueness of `ρ` among Stieltjes representing measures for `a`. -/
theorem wall_a_iff_b_support {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ} :
    (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ.support ⊆ Set.Icc 0 ξ ∧
        ∀ ρ₂ : Measure ℝ, RepresentsStieltjesMoment ρ₂ a → ρ = ρ₂) ↔
      ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
        PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g) := by
  constructor
  · rintro ⟨ρ, hρ, hsupp, _⟩
    exact (wall_a_iff_b hξ).mp
      ⟨ρ, hρ, (representsStieltjesMoment_Ioi_eq_zero_iff_support_subset_Icc hρ).mpr hsupp⟩
  · intro hb
    obtain ⟨ρ, hρ, hIoi⟩ := (wall_a_iff_b hξ).mpr hb
    exact ⟨ρ, hρ, (representsStieltjesMoment_Ioi_eq_zero_iff_support_subset_Icc hρ).mp hIoi,
      fun ρ₂ hρ₂ ↦ unique_representing_measure_Icc hρ hIoi hρ₂⟩

/-- **Theorem 1 (Wall 1940)** stated with explicit topological support `ρ.support ⊆ [0, ξ]` and
uniqueness in `(a)`. -/
theorem wall_tfae_support {ξ : ℝ} (hξ : 0 ≤ ξ) (a : ℕ → ℝ) :
    List.TFAE
      [ ∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a ∧ ρ.support ⊆ Set.Icc 0 ξ ∧
          ∀ ρ₂ : Measure ℝ, RepresentsStieltjesMoment ρ₂ a → ρ = ρ₂
      , ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ g 0 = 0 ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)
      , ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, g k ∈ Set.Icc (0 : ℝ) 1) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction (wallAlphaCoeff ξ g)
      ] := by
  tfae_have 1 ↔ 2 := wall_a_iff_b_support hξ
  tfae_have 2 ↔ 3 := wall_b_iff_c hξ
  tfae_finish

end Papers.arxiv_2404_12131
