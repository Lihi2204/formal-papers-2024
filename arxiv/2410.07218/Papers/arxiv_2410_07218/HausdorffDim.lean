module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Ponte Bejarano, Juan Carlos Ponte
   Bejarano, Alexis Rodriguez Carranza, Eddy Cristiam Mirando Ramos, "Estimaci\'on de la
   dimensi\'on de Hausdorff por dimensi\'on de conteo por cajas y dimensi\'on de informaci\'on",
   arXiv:2410.07218 (v1), https://arxiv.org/abs/2410.07218. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff Measure and Hausdorff Dimension on `EuclideanSpace ℝ (Fin n)`

This module formalizes Section 2.1 of Ponte Bejarano et al. (`arXiv:2410.07218v1`) on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms, bridging the paper's `δ`-cover premeasure
$H_\delta^s(A)$ and Hausdorff measure $H^s(A)$ to Mathlib's `MeasureTheory.Measure.hausdorffMeasure`
(`μH[s]`) and `MeasureTheory.dimH`.

## Main Definitions and Results

* `Papers.arxiv_2410_07218.IsDeltaCover`: countable cover of `A ⊆ EuclideanSpace ℝ (Fin n)` by
  subsets of extended diameter at most `ENNReal.ofReal δ`.
* `Papers.arxiv_2410_07218.hausdorffPremeasure`: the `δ`-approximate `s`-dimensional Hausdorff
  premeasure $H_\delta^s(A)$, shown antitone in `δ > 0` and converging upward as `δ → 0⁺` to
  `μH[s] A`.
* `Papers.arxiv_2410_07218.hausdorffPremeasure_le_mul_hausdorffPremeasure`,
  `Papers.arxiv_2410_07218.hausdorffMeasure_eq_zero_of_lt`: scaling comparison for `s ≤ t` and
  vanishing of `μH[t] A` when `μH[s] A < ⊤` and `s < t`.
* `Papers.arxiv_2410_07218.hausdorffPremeasure_mul_le_hausdorffPremeasure`,
  `Papers.arxiv_2410_07218.com1_part_b_counterexample`,
  `Papers.arxiv_2410_07218.hausdorffMeasure_eq_top_of_gt`: reverse scaling for `t < s`,
  counterexample on `{0} ⊂ EuclideanSpace ℝ (Fin 2)` showing `μH[s] A < ⊤` alone does not imply
  `μH[t] A = ⊤` when `μH[s] A = 0`, and the sharp repair assuming `0 < μH[s] A`.
* `Papers.arxiv_2410_07218.dimH_eq_sInf_hausdorffMeasure_zero`,
  `Papers.arxiv_2410_07218.dimH_eq_sSup_hausdorffMeasure_top`,
  `Papers.arxiv_2410_07218.hausdorffMeasure_eq_top_of_lt_dimH`,
  `Papers.arxiv_2410_07218.hausdorffMeasure_eq_zero_of_dimH_lt`: threshold characterizations of
  `dimH A`.
* `Papers.arxiv_2410_07218.hausdorffPremeasure_image_le_of_lipschitzWith`,
  `Papers.arxiv_2410_07218.hausdorffMeasure_image_le_of_lipschitzWith`,
  `Papers.arxiv_2410_07218.dimH_image_le_of_lipschitzWith`: behavior of $H_\delta^s$, `μH[s]`,
  and `dimH` under Lipschitz maps with constant `c > 0`.
* `Papers.arxiv_2410_07218.dimH_iUnion_nat`: countable stability of Hausdorff dimension.
-/

@[expose] public section

namespace Papers.arxiv_2410_07218

open scoped ENNReal NNReal MeasureTheory
open Set Metric MeasureTheory MeasureTheory.Measure Filter

noncomputable section

/-! ### `δ`-Covers and the Hausdorff Premeasure -/

/-- A countable family `U : ℕ → Set (EuclideanSpace ℝ (Fin n))` is a `δ`-cover of `A` if it covers
`A` and every member has extended diameter at most `ENNReal.ofReal δ`. -/
def IsDeltaCover {n : ℕ} (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A ⊆ ⋃ i, U i ∧ ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `IsDeltaCover`. -/
theorem isDeltaCover_def {n : ℕ} (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    IsDeltaCover δ A U ↔ A ⊆ ⋃ i, U i ∧ ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal δ :=
  Iff.rfl

/-- Characterization of `IsDeltaCover` as a covering condition together with an extended-diameter
bound. -/
@[simp, grind =]
theorem isDeltaCover_iff {n : ℕ} {δ : ℝ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} :
    IsDeltaCover δ A U ↔ A ⊆ ⋃ i, U i ∧ ∀ i, Metric.ediam (U i) ≤ ENNReal.ofReal δ :=
  Iff.rfl

/-- The `δ`-approximate `s`-dimensional Hausdorff premeasure `H_δ^s(A)` of a subset
`A ⊆ EuclideanSpace ℝ (Fin n)`. -/
def hausdorffPremeasure {n : ℕ} (s δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : IsDeltaCover δ A U),
    ∑' i, ⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s

/-- Definitional unfolding of `hausdorffPremeasure`. -/
theorem hausdorffPremeasure_def {n : ℕ} (s δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    hausdorffPremeasure s δ A =
      ⨅ (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : IsDeltaCover δ A U),
        ∑' i, ⨆ _ : (U i).Nonempty, Metric.ediam (U i) ^ s :=
  rfl

/-- The Hausdorff premeasure `hausdorffPremeasure s δ A` is antitone in the mesh bound `δ > 0`. -/
theorem hausdorffPremeasure_anti_delta {n : ℕ} (s : ℝ) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) (A : Set (EuclideanSpace ℝ (Fin n))) :
    hausdorffPremeasure s δ₂ A ≤ hausdorffPremeasure s δ₁ A := by
  have _ := hδ₁
  have hof : ENNReal.ofReal δ₁ ≤ ENNReal.ofReal δ₂ := ENNReal.ofReal_le_ofReal hδ
  refine iInf₂_mono' fun U hU => ⟨U, ⟨hU.1, fun i => (hU.2 i).trans hof⟩, le_rfl⟩

/-- For `0 < s`, Mathlib's `s`-dimensional Hausdorff measure `μH[s] A` coincides with the supremum
over `δ > 0` of `hausdorffPremeasure s δ A`. -/
theorem hausdorffMeasure_eq_iSup_hausdorffPremeasure {n : ℕ} {s : ℝ} (hs : 0 < s)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    μH[s] A = ⨆ (δ : ℝ) (_ : 0 < δ), hausdorffPremeasure s δ A := by
  have _ := hs
  rw [hausdorffMeasure_apply]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun r hr => ?_
    rcases eq_top_or_lt_top r with rfl | hrtop
    · refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
      refine le_iInf fun U => le_iInf fun hU => ?_
      exact iInf₂_le_of_le U hU.1 (iInf_le_of_le (fun _ => le_top) le_rfl)
    · have hδ : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hrtop.ne
      refine le_iSup₂_of_le r.toReal hδ ?_
      have hof : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hrtop.ne
      refine le_iInf fun U => le_iInf fun hU => ?_
      exact iInf₂_le_of_le U hU.1 (iInf_le_of_le (fun i => hof ▸ hU.2 i) le_rfl)
  · refine iSup₂_le fun δ hδ => ?_
    refine le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) ?_
    refine le_iInf fun U => le_iInf fun hU1 => le_iInf fun hU2 => ?_
    exact iInf₂_le_of_le U ⟨hU1, hU2⟩ le_rfl

/-! ### Monotonicity in the Dimension Parameter -/

/-- Scaling inequality between `δ`-approximate Hausdorff premeasures for `0 ≤ s ≤ t` and
`0 < δ`: `H_δ^t(A) ≤ δ^{t - s} H_δ^s(A)`. -/
theorem hausdorffPremeasure_le_mul_hausdorffPremeasure {n : ℕ} {s t δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hδ : 0 < δ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    hausdorffPremeasure t δ A ≤ ENNReal.ofReal (δ ^ (t - s)) * hausdorffPremeasure s δ A := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hpow_pos : 0 < δ ^ (t - s) := Real.rpow_pos_of_pos hδ (t - s)
  have hc0 : ENNReal.ofReal (δ ^ (t - s)) ≠ 0 := (ENNReal.ofReal_pos.mpr hpow_pos).ne'
  have hctop : ENNReal.ofReal (δ ^ (t - s)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hausdorffPremeasure_def, hausdorffPremeasure_def, ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun U => ?_
  rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun hU => ?_
  refine iInf₂_le_of_le U hU ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  refine iSup_le fun hne => ?_
  rw [ciSup_pos hne]
  set d := Metric.ediam (U i)
  rcases eq_or_ne d 0 with hd0 | hd0
  · rcases eq_or_lt_of_le (hs.trans hst) with ht0 | htpos
    · have hs0 : s = 0 := le_antisymm (ht0 ▸ hst) hs
      simp [hd0, hs0, ← ht0]
    · simp [hd0, ENNReal.zero_rpow_of_pos htpos]
  · have hdtop : d ≠ ⊤ := ((hU.2 i).trans_lt ENNReal.ofReal_lt_top).ne
    have hts_eq : t = (t - s) + s := (sub_add_cancel t s).symm
    calc
      d ^ t = d ^ ((t - s) + s) := by rw [← hts_eq]
      _ = d ^ (t - s) * d ^ s := ENNReal.rpow_add _ _ hd0 hdtop
      _ ≤ (ENNReal.ofReal δ) ^ (t - s) * d ^ s := by
        gcongr
        exact hU.2 i
      _ = ENNReal.ofReal (δ ^ (t - s)) * d ^ s := by
        rw [ENNReal.ofReal_rpow_of_pos hδ]

/-- If `0 ≤ s < t` and `μH[s] A < ⊤`, then `μH[t] A = 0`. -/
theorem hausdorffMeasure_eq_zero_of_lt {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hfin : μH[s] A < ⊤) :
    μH[t] A = 0 := by
  have ht : 0 < t := hs.trans_lt hst
  rw [hausdorffMeasure_eq_iSup_hausdorffPremeasure ht, ← nonpos_iff_eq_zero, iSup₂_le_iff]
  intro δ hδ
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  have hsub : 0 < t - s := sub_pos.mpr hst
  have hle : ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      hausdorffPremeasure t δ A ≤ ENNReal.ofReal (δ' ^ (t - s)) * μH[s] A := by
    intro δ' hδ' hδ'δ
    calc
      hausdorffPremeasure t δ A ≤ hausdorffPremeasure t δ' A :=
        hausdorffPremeasure_anti_delta t hδ' hδ'δ A
      _ ≤ ENNReal.ofReal (δ' ^ (t - s)) * hausdorffPremeasure s δ' A :=
        hausdorffPremeasure_le_mul_hausdorffPremeasure hs hst.le hδ' A
      _ ≤ ENNReal.ofReal (δ' ^ (t - s)) * μH[s] A := by
        gcongr
        rw [hausdorffMeasure_apply]
        refine le_iSup₂_of_le (ENNReal.ofReal δ') (ENNReal.ofReal_pos.mpr hδ') ?_
        refine le_iInf fun U => le_iInf fun hU1 => le_iInf fun hU2 => ?_
        exact iInf₂_le_of_le U ⟨hU1, hU2⟩ le_rfl
  rcases eq_top_or_lt_top ε with rfl | hεtop
  · exact le_top
  rcases eq_or_ne (μH[s] A) 0 with h0 | hne0
  · exact (hle δ hδ le_rfl).trans (by simp [h0])
  · have hmul_ne_top : ε / μH[s] A ≠ ⊤ := ENNReal.div_ne_top hεtop.ne hne0
    have hmul_pos : 0 < ε / μH[s] A := ENNReal.div_pos hε.ne' hfin.ne
    set c : ℝ := (ε / μH[s] A).toReal
    have hc : 0 < c := ENNReal.toReal_pos hmul_pos.ne' hmul_ne_top
    set δ' : ℝ := min δ (c ^ (t - s)⁻¹)
    have hδ' : 0 < δ' := lt_min hδ (Real.rpow_pos_of_pos hc _)
    calc
      hausdorffPremeasure t δ A ≤ ENNReal.ofReal (δ' ^ (t - s)) * μH[s] A :=
        hle δ' hδ' (min_le_left _ _)
      _ ≤ ENNReal.ofReal ((c ^ (t - s)⁻¹) ^ (t - s)) * μH[s] A := by
        gcongr
        exact min_le_right _ _
      _ = ENNReal.ofReal c * μH[s] A := by
        rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ hsub.ne', Real.rpow_one]
      _ = (ε / μH[s] A) * μH[s] A := by
        rw [ENNReal.ofReal_toReal hmul_ne_top]
      _ = ε := ENNReal.div_mul_cancel hne0 hfin.ne

/-- Reverse premeasure scaling for `0 ≤ t < s` and `0 < δ`:
`δ^{t - s} H_δ^s(A) ≤ H_δ^t(A)`. -/
theorem hausdorffPremeasure_mul_le_hausdorffPremeasure {n : ℕ} {s t δ : ℝ}
    (ht : 0 ≤ t) (hts : t < s) (hδ : 0 < δ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    ENNReal.ofReal (δ ^ (t - s)) * hausdorffPremeasure s δ A ≤ hausdorffPremeasure t δ A := by
  have h1 := hausdorffPremeasure_le_mul_hausdorffPremeasure ht hts.le hδ A
  have hmul : ENNReal.ofReal (δ ^ (t - s)) * ENNReal.ofReal (δ ^ (s - t)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.rpow_add hδ]
    ring_nf
    simp
  calc
    ENNReal.ofReal (δ ^ (t - s)) * hausdorffPremeasure s δ A
      ≤ ENNReal.ofReal (δ ^ (t - s)) *
          (ENNReal.ofReal (δ ^ (s - t)) * hausdorffPremeasure t δ A) := by
        gcongr
    _ = (ENNReal.ofReal (δ ^ (t - s)) * ENNReal.ofReal (δ ^ (s - t))) *
          hausdorffPremeasure t δ A := by
        rw [mul_assoc]
    _ = hausdorffPremeasure t δ A := by
        rw [hmul, one_mul]

/-- Counterexample on `A = {0} ⊂ EuclideanSpace ℝ (Fin 2)` with `s = 1` and `t = 1 / 2`:
`t < s` and `μH[s] A < ⊤`, yet `μH[t] A ≠ ⊤` because `μH[s] A = 0`. -/
theorem com1_part_b_counterexample :
    (1 / 2 : ℝ) < 1 ∧
      μH[(1 : ℝ)] ({0} : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ ∧
      μH[(1 / 2 : ℝ)] ({0} : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 1)
    simp
  · have := nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 2⁻¹)
    simp

/-- Sharp lower-dimension blowup: if `t < s` and `0 < μH[s] A`, then `μH[t] A = ⊤`. -/
theorem hausdorffMeasure_eq_top_of_gt {n : ℕ} {s t : ℝ} (hts : t < s)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hpos : 0 < μH[s] A) :
    μH[t] A = ⊤ :=
  (hausdorffMeasure_zero_or_top hts A).resolve_left hpos.ne'

/-! ### Hausdorff Dimension Characterizations -/

/-- Hausdorff dimension as the infimum of exponents `s ≥ 0` with `μH[s] A = 0`. -/
theorem dimH_eq_sInf_hausdorffMeasure_zero {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    dimH A = sInf {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ ENNReal.ofReal s = r ∧ μH[s] A = 0} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro r ⟨s, hs, rfl, h0⟩
    let d : ℝ≥0 := ⟨s, hs⟩
    have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal s := ENNReal.ofReal_coe_nnreal.symm
    rw [← hd_eq, dimH_eq_iInf]
    exact iInf₂_le d h0
  · rw [dimH_eq_iInf]
    refine le_iInf₂ fun d hd => ?_
    exact sInf_le ⟨(d : ℝ), d.coe_nonneg, ENNReal.ofReal_coe_nnreal, hd⟩

/-- Hausdorff dimension as the supremum of exponents `s ≥ 0` with `μH[s] A = ⊤`. -/
theorem dimH_eq_sSup_hausdorffMeasure_top {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    dimH A = sSup {r : ℝ≥0∞ | ∃ s : ℝ, 0 ≤ s ∧ ENNReal.ofReal s = r ∧ μH[s] A = ⊤} := by
  refine le_antisymm ?_ ?_
  · refine dimH_le fun d hd => ?_
    exact le_sSup ⟨(d : ℝ), d.coe_nonneg, ENNReal.ofReal_coe_nnreal, hd⟩
  · refine sSup_le ?_
    rintro r ⟨s, hs, rfl, htop⟩
    let d : ℝ≥0 := ⟨s, hs⟩
    have hd_eq : (d : ℝ≥0∞) = ENNReal.ofReal s := ENNReal.ofReal_coe_nnreal.symm
    rw [← hd_eq]
    exact le_dimH_of_hausdorffMeasure_eq_top htop

/-- Below the Hausdorff dimension (`0 ≤ s` and `ENNReal.ofReal s < dimH A`), the `s`-dimensional
Hausdorff measure is infinite. -/
theorem hausdorffMeasure_eq_top_of_lt_dimH {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ} (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < dimH A) :
    μH[s] A = ⊤ := by
  lift s to ℝ≥0 using hs
  rw [ENNReal.ofReal_coe_nnreal] at hlt
  exact hausdorffMeasure_of_lt_dimH hlt

/-- Above the Hausdorff dimension (`dimH A < ENNReal.ofReal s`), the `s`-dimensional Hausdorff
measure vanishes. -/
theorem hausdorffMeasure_eq_zero_of_dimH_lt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {s : ℝ} (hgt : dimH A < ENNReal.ofReal s) :
    μH[s] A = 0 := by
  have hs : 0 ≤ s := (ENNReal.ofReal_pos.mp (pos_of_gt hgt)).le
  lift s to ℝ≥0 using hs
  rw [ENNReal.ofReal_coe_nnreal] at hgt
  exact hausdorffMeasure_of_dimH_lt hgt

/-! ### Lipschitz Maps and Countable Unions -/

/-- For a `c`-Lipschitz map `f` (`0 < c`) and `0 ≤ s`, `0 < δ`,
`H_{cδ}^s(f(A)) ≤ c^s H_δ^s(A)`. -/
theorem hausdorffPremeasure_image_le_of_lipschitzWith {n : ℕ} {c : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith c f)
    (hc : 0 < c) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    hausdorffPremeasure s ((c : ℝ) * δ) (f '' A) ≤
      ENNReal.ofReal ((c : ℝ) ^ s) * hausdorffPremeasure s δ A := by
  have _ := hδ
  have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hc0 : ENNReal.ofReal ((c : ℝ) ^ s) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc_real s)).ne'
  have hctop : ENNReal.ofReal ((c : ℝ) ^ s) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hausdorffPremeasure_def, hausdorffPremeasure_def, ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun U => ?_
  rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  refine le_iInf fun hU => ?_
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => f '' (A ∩ U i)
  have hV : IsDeltaCover ((c : ℝ) * δ) (f '' A) V := by
    refine ⟨?_, fun i => ?_⟩
    · rw [← image_iUnion, ← inter_iUnion, inter_eq_left.mpr hU.1]
    · calc
        Metric.ediam (f '' (A ∩ U i)) ≤ (c : ℝ≥0∞) * Metric.ediam (A ∩ U i) :=
          hf.ediam_image_le _
        _ ≤ (c : ℝ≥0∞) * Metric.ediam (U i) := by
          gcongr
          exact inter_subset_right
        _ ≤ (c : ℝ≥0∞) * ENNReal.ofReal δ := by
          gcongr
          exact hU.2 i
        _ = ENNReal.ofReal ((c : ℝ) * δ) := by
          rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  refine iInf₂_le_of_le V hV ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  refine iSup_le fun hVi => ?_
  have hUi : (U i).Nonempty := hVi.of_image.mono inter_subset_right
  rw [ciSup_pos hUi]
  have hdiam : Metric.ediam (V i) ≤ (c : ℝ≥0∞) * Metric.ediam (U i) :=
    (hf.ediam_image_le _).trans (mul_le_mul_right (Metric.ediam_mono inter_subset_right) _)
  calc
    Metric.ediam (V i) ^ s ≤ ((c : ℝ≥0∞) * Metric.ediam (U i)) ^ s :=
      ENNReal.rpow_le_rpow hdiam hs
    _ = (c : ℝ≥0∞) ^ s * Metric.ediam (U i) ^ s :=
      ENNReal.mul_rpow_of_nonneg _ _ hs
    _ = ENNReal.ofReal ((c : ℝ) ^ s) * Metric.ediam (U i) ^ s := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hc_real]

/-- For a `c`-Lipschitz map `f` (`0 < c`) and `0 < s`, `μH[s] (f '' A) ≤ c^s * μH[s] A`. -/
theorem hausdorffMeasure_image_le_of_lipschitzWith {n : ℕ} {c : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith c f)
    (hc : 0 < c) {s : ℝ} (hs : 0 < s) (A : Set (EuclideanSpace ℝ (Fin n))) :
    μH[s] (f '' A) ≤ ENNReal.ofReal ((c : ℝ) ^ s) * μH[s] A := by
  have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  rw [hausdorffMeasure_eq_iSup_hausdorffPremeasure hs (f '' A),
    hausdorffMeasure_eq_iSup_hausdorffPremeasure hs A]
  refine iSup₂_le fun ε hε => ?_
  set δ : ℝ := ε / (c : ℝ)
  have hδ : 0 < δ := div_pos hε hc_real
  have hε_eq : (c : ℝ) * δ = ε := mul_div_cancel₀ ε hc_real.ne'
  calc
    hausdorffPremeasure s ε (f '' A)
      = hausdorffPremeasure s ((c : ℝ) * δ) (f '' A) := by rw [hε_eq]
    _ ≤ ENNReal.ofReal ((c : ℝ) ^ s) * hausdorffPremeasure s δ A :=
      hausdorffPremeasure_image_le_of_lipschitzWith hf hc hs.le hδ A
    _ ≤ ENNReal.ofReal ((c : ℝ) ^ s) * ⨆ (r : ℝ) (_ : 0 < r), hausdorffPremeasure s r A := by
      gcongr
      exact le_iSup₂ (f := fun r (_ : 0 < r) => hausdorffPremeasure s r A) δ hδ

/-- A `c`-Lipschitz map `f` (`0 < c`) does not increase Hausdorff dimension:
`dimH (f '' A) ≤ dimH A`. -/
theorem dimH_image_le_of_lipschitzWith {n : ℕ} {c : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith c f)
    (hc : 0 < c) (A : Set (EuclideanSpace ℝ (Fin n))) :
    dimH (f '' A) ≤ dimH A := by
  refine dimH_le fun d hd => ?_
  rcases eq_zero_or_pos d with rfl | hd0
  · exact zero_le
  · have hmeas := hausdorffMeasure_image_le_of_lipschitzWith hf hc (NNReal.coe_pos.mpr hd0) A
    rw [hd, top_le_iff] at hmeas
    have hA : μH[(d : ℝ)] A = ⊤ := by
      contrapose! hmeas
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmeas
    exact le_dimH_of_hausdorffMeasure_eq_top hA

/-- Countable stability of Hausdorff dimension:
`dimH (⋃ j : ℕ, A j) = ⨆ j : ℕ, dimH (A j)`. -/
theorem dimH_iUnion_nat {n : ℕ} (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    dimH (⋃ j : ℕ, A j) = ⨆ j : ℕ, dimH (A j) :=
  dimH_iUnion A

end

end Papers.arxiv_2410_07218
