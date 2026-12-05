module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.OneDimLongRangeBoxes

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod


/-!
# Competing 1D Long-Range Growth: Lower Bound (`thm:1d long-range`)

Formalizes the probabilistic lower bound of Theorem `thm:1d long-range` for competing 1D
growth on `ℤ × ℤ` with horizontal blue neighborhood `horizNbhd τ` (`1 ≤ τ`) and vertical
red neighborhood `vertNbhd ρ` (`1 ≤ ρ`) at arbitrary relative red period `r > 0` and
`q = a * p ^ γ` with `γ = 1 / τ + ρ / (ρ + 1)`:
- `oneDimLongRange_lower_pos`: `0 < liminf_{p → 0⁺} P_{p, a p^γ}(0 is eventually blue)`
- `oneDimLongRange_lower_tendsto_one`: `liminf → 1` as `a → 0⁺`.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 276-282; Section 4,
lines 1091-1145), generalized from `r = 1` to arbitrary `r > 0`, building on the deterministic
gap-protection criterion in `Papers.arxiv-2405.14723.OneDimLongRangeBoxes`.

## Formalization Notes

See `OneDimLongRangeBoxes` and `Papers/arxiv_2405_14723/README.md` (`## Formalization Notes`)
for the `main.tex:1093` `δ / (τ p)` repair.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section OneDimLongRangeLowerBound

private abbrev bSigma (S : Set (ℤ × ℤ)) : MeasurableSpace (ℤ × ℤ → Bool) :=
  TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z) S
private abbrev offAxisSigma := bSigma {z : ℤ × ℤ | z.2 ≠ 0}
private abbrev axisSigma := bSigma {z : ℤ × ℤ | z.2 = 0}
private lemma offAxis_le {s : Set (ℤ × ℤ → Bool)} (hs : MeasurableSet[offAxisSigma] s) :
    MeasurableSet s := TauCeti.Probability.blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _ hs
private lemma axis_le {s : Set (ℤ × ℤ → Bool)} (hs : MeasurableSet[axisSigma] s) :
    MeasurableSet s := TauCeti.Probability.blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _ hs
private lemma measurable_of_offAxis {α : Type*} [MeasurableSpace α]
    {f : (ℤ × ℤ → Bool) → α} (hf : Measurable[offAxisSigma] f) : Measurable f :=
  fun _ ht ↦ offAxis_le (hf ht)
private lemma measurableSet_coord_true {S : Set (ℤ × ℤ)} {z : ℤ × ℤ} (hz : z ∈ S) :
    MeasurableSet[bSigma S] ((fun β : ℤ × ℤ → Bool ↦ β z) ⁻¹' {true}) :=
  (measurableSet_singleton true).preimage
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun w (β : ℤ × ℤ → Bool) ↦ β w) hz)
private noncomputable def gapHeight (ρ N : ℕ) (r : ℝ) (g : ℤ × ℤ) : ℤ :=
  ((⌈(ρ : ℝ) / r⌉₊ + 2 : ℕ) : ℤ) * ((g.2 - g.1).toNat + 1 : ℤ) * (N : ℤ)
private lemma one_sub_half_mul_le_one_sub_pow (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnp : (n : ℝ) * p ≤ 1) : (n : ℝ) * p / 2 ≤ 1 - (1 - p) ^ n := by
  have hquad : (1 - p) ^ n ≤ 1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 / 2 := by
    clear hnp; induction n with | zero => simp | succ n ih =>
      rw [pow_succ']; linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp1),
        show 0 ≤ p ^ 2 / 2 + p * ((n : ℝ) * p) ^ 2 / 2 by positivity,
        show (1 - ((n + 1 : ℕ) : ℝ) * p + (((n + 1 : ℕ) : ℝ) * p) ^ 2 / 2) - (1 - p) *
          (1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 / 2) = p ^ 2 / 2 + p * ((n : ℝ) * p) ^ 2 / 2 by
          push_cast; ring]
  have : ((n : ℝ) * p) ^ 2 ≤ (n : ℝ) * p := by nlinarith [mul_nonneg (Nat.cast_nonneg n) hp0]
  linarith
private lemma measurableSet_bSigma_row (a b y : ℤ) : MeasurableSet[bSigma {z : ℤ × ℤ | z.2 = y}]
    {β : ℤ × ℤ → Bool | ∃ x ∈ Finset.Icc a b, β (x, y) = true} :=
  (show {β : ℤ × ℤ → Bool | ∃ x ∈ Finset.Icc a b, β (x, y) = true} = ⋃ x ∈ Finset.Icc a b,
    (fun β : ℤ × ℤ → Bool ↦ β (x, y)) ⁻¹' {true} by ext; simp) ▸
    @Finset.measurableSet_biUnion _ _ (bSigma {z : ℤ × ℤ | z.2 = y}) _ _ fun x _ ↦
      measurableSet_coord_true (show (x, y) ∈ {z : ℤ × ℤ | z.2 = y} from rfl)
private lemma half_box_fail_le_quarter (pU : unitInterval) {N ρ : ℕ} (hρ : 1 ≤ ρ)
    (h2ρN : 2 * ρ ≤ N) (hpN : (pU : ℝ) * (N : ℝ) ≤ 1)
    (hN_rpow : 4 * (ρ : ℝ) ≤ (N : ℝ) * (pU : ℝ) ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) (k yBase : ℤ) :
    let μB := bernoulliHomMeasure (ℤ × ℤ) pU
    μB.real {βB | ¬ ∃ y₀ ∈ Finset.Icc yBase (yBase + (N : ℤ) - (ρ : ℤ)), ∀ i ∈ Finset.range ρ,
      ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1), βB (x, y₀ + (i : ℤ)) = true} ≤
      1 / 4 := by
  intro μB; let p : ℝ := (pU : ℝ); have hp0 : 0 ≤ p := pU.2.1
  let rowEv : ℤ → Set (ℤ × ℤ → Bool) := fun y ↦
    {βB | ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1), βB (x, y) = true}
  have hrow_ge (y : ℤ) : p * (N : ℝ) / 2 ≤ μB.real (rowEv y) := by
    let F := (Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1)).image (fun x ↦ (x, y))
    have hcard : F.card = N := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Int.card_Icc,
        show (k + 1) * (N : ℤ) - 1 + 1 - k * N = (N : ℤ) by ring]; omega
    rw [show rowEv y = {βB : ℤ × ℤ → Bool | ∃ z ∈ F, βB z = true} by ext; simp [rowEv, F],
      bernoulliHomMeasure_real_exists_true, hcard, mul_comm p N]
    exact one_sub_half_mul_le_one_sub_pow N hp0 pU.2.2 (by linarith)
  let stripEv : ℤ → Set (ℤ × ℤ → Bool) := fun y₀ ↦ ⋂ i ∈ Finset.range ρ, rowEv (y₀ + (i : ℤ))
  have hstrip_block (y₀ : ℤ) :
      MeasurableSet[bSigma {z : ℤ × ℤ | y₀ ≤ z.2 ∧ z.2 < y₀ + (ρ : ℤ)}] (stripEv y₀) :=
    @Finset.measurableSet_biInter _ _ _ _ _ fun i hi ↦ TauCeti.Probability.blockSigma_mono
      (fun _ hz ↦ by rw [Finset.mem_range] at hi; rw [Set.mem_ofPred_eq] at hz ⊢; omega) _
      (measurableSet_bSigma_row _ _ _)
  have hstrip_ge (y₀ : ℤ) : (p * (N : ℝ) / 2) ^ ρ ≤ μB.real (stripEv y₀) := by
    have hind := bernoulliHomMeasure_iIndepSet_of_disjoint pU
      (fun i : ℕ ↦ {z : ℤ × ℤ | z.2 = y₀ + (i : ℤ)}) (fun _ _ hij ↦ Set.disjoint_left.mpr
        fun _ h1 h2 ↦ hij (by rw [Set.mem_ofPred_eq] at h1 h2; omega))
      (fun i ↦ rowEv (y₀ + (i : ℤ))) (fun i ↦ measurableSet_bSigma_row _ _ _)
    rw [show stripEv y₀ = ⋂ i ∈ Finset.range ρ, rowEv (y₀ + (i : ℤ)) from rfl,
      measureReal_def, hind.meas_biInter (Finset.range ρ), ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    exact (by rw [Finset.prod_const, Finset.card_range] :
        (p * (N : ℝ) / 2) ^ ρ = ∏ _ ∈ Finset.range ρ, (p * (N : ℝ) / 2)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hrow_ge _)
  let m : ℕ := N / ρ; let yStart : ℕ → ℤ := fun j ↦ yBase + ((j * ρ : ℕ) : ℤ)
  have hm_real : (N : ℝ) / (2 * (ρ : ℝ)) ≤ (m : ℝ) := (div_le_iff₀ (by positivity)).mpr (by
    have h1 : N < m * ρ + ρ := Nat.lt_div_mul_add (a := N) hρ
    have h2 : ρ ≤ m * ρ := Nat.le_mul_of_pos_left ρ (Nat.div_pos (by omega) hρ)
    exact_mod_cast (by omega : N ≤ m * ρ + m * ρ).trans_eq (by ring))
  have hind_m := bernoulliHomMeasure_iIndepSet_of_disjoint pU
    (fun j : ℕ ↦ {z : ℤ × ℤ | yStart j ≤ z.2 ∧ z.2 < yStart j + (ρ : ℤ)})
    (fun j₁ j₂ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Set.mem_ofPred_eq] at h1 h2; dsimp only [yStart] at h1 h2; push_cast at h1 h2
      rcases lt_or_gt_of_ne hij with h | h <;>
        nlinarith [show (1 : ℤ) ≤ ρ by omega, (by omega : (j₁ : ℤ) + 1 ≤ j₂ ∨ (j₂ : ℤ) + 1 ≤ j₁)])
    (fun j ↦ (stripEv (yStart j))ᶜ) (fun j ↦ (hstrip_block (yStart j)).compl)
  have hsub_fail : {βB : ℤ × ℤ → Bool | ¬ ∃ y₀ ∈ Finset.Icc yBase (yBase + (N : ℤ) - (ρ : ℤ)),
      ∀ i ∈ Finset.range ρ, ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1),
        βB (x, y₀ + (i : ℤ)) = true} ⊆ ⋂ j ∈ Finset.range m, (stripEv (yStart j))ᶜ := by
    intro βB hfail; rw [Set.mem_iInter₂]; intro j hj hstrip
    have hmul : j * ρ + ρ ≤ N := by simpa [Nat.add_one_mul] using
      (Nat.mul_le_mul_right ρ (Finset.mem_range.mp hj)).trans (Nat.div_mul_le_self N ρ)
    exact hfail ⟨yStart j, Finset.mem_Icc.mpr ⟨by dsimp only [yStart]; omega,
      by dsimp only [yStart]; omega⟩, Set.mem_iInter₂.mp hstrip⟩
  have hexp_ge4 : 4 ≤ (m : ℝ) * (p * (N : ℝ) / 2) ^ ρ := by
    have hpow_bd : (4 * (ρ : ℝ)) ^ (ρ + 1) ≤ (N : ℝ) ^ (ρ + 1) * p ^ ρ :=
      (pow_le_pow_left₀ (by positivity) hN_rpow _).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp0, ← Real.rpow_natCast p]
        congr 2; push_cast; field_simp)
    have h4_le : 4 * (2 ^ (ρ + 1) * (ρ : ℝ)) ≤ (4 * (ρ : ℝ)) ^ (ρ + 1) := by
      have h2 := (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ 2 ≤ 2 ^ (ρ + 1))
      have h1 := one_le_pow₀ (by exact_mod_cast hρ : (1 : ℝ) ≤ ρ) (n := ρ)
      rw [show (4 * (ρ : ℝ)) ^ (ρ + 1) = (2 ^ (ρ + 1) * (ρ : ℝ) ^ ρ) * (2 ^ (ρ + 1) * ρ) by
        rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ]; ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    exact (((le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (ρ + 1) * ρ)).mpr
        (h4_le.trans hpow_bd)).trans_eq (by rw [div_pow, mul_pow, pow_succ]; ring)).trans
      (mul_le_mul_of_nonneg_right hm_real (by positivity))
  have hexp_quarter : Real.exp (-(m : ℝ) * (p * (N : ℝ) / 2) ^ ρ) ≤ 1 / 4 := by
    have he4 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := (by norm_num : (16 : ℝ) = 2 ^ 4).trans_le
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4)
    linarith [Real.exp_le_exp.mpr (by linarith : -(m : ℝ) * (p * (N : ℝ) / 2) ^ ρ ≤ -4),
      show Real.exp (-4) = ((Real.exp 1) ^ 4)⁻¹ by rw [Real.exp_neg, ← Real.exp_nat_mul]; simp,
      inv_anti₀ (by norm_num : (0 : ℝ) < 16) he4]
  have hpt (j : ℕ) (_ : j ∈ Finset.range m) :
      μB.real (stripEv (yStart j))ᶜ ≤ 1 - (p * (N : ℝ) / 2) ^ ρ := by
    rw [probReal_compl_eq_one_sub (TauCeti.Probability.blockSigma_le _
      (fun _ _ ↦ measurable_pi_apply _) _ (hstrip_block (yStart j)))]
    linarith [hstrip_ge (yStart j)]
  have hpow1 : (p * (N : ℝ) / 2) ^ ρ ≤ 1 :=
    pow_le_one₀ (by positivity) (by dsimp only [p]; linarith)
  exact (measureReal_mono hsub_fail).trans (by
    rw [measureReal_def, hind_m.meas_biInter (Finset.range m), ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    exact (((Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) hpt).trans_eq (by simp)).trans
      ((one_sub_pow_le_exp_neg hpow1 m).trans_eq (by congr 1; ring))).trans hexp_quarter)
private lemma oneDimBoxSuccessBool_prob_ge_half (pU : unitInterval) {N ρ : ℕ} (hρ : 1 ≤ ρ)
    (h2ρN : 2 * ρ ≤ N) (hpN : (pU : ℝ) * (N : ℝ) ≤ 1)
    (hN_rpow : 4 * (ρ : ℝ) ≤ (N : ℝ) * (pU : ℝ) ^ ((ρ : ℝ) / ((ρ : ℝ) + 1))) (k : ℤ) :
    1 / 2 ≤ (bernoulliHomMeasure (ℤ × ℤ) pU).real {βB | oneDimBoxSuccessBool N ρ k βB} := by
  let μB := bernoulliHomMeasure (ℤ × ℤ) pU
  let failBox : ℤ → Set (ℤ × ℤ → Bool) := fun yB ↦
    {βB | ¬ ∃ y₀ ∈ Finset.Icc yB (yB + (N : ℤ) - (ρ : ℤ)), ∀ i ∈ Finset.range ρ,
      ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1), βB (x, y₀ + (i : ℤ)) = true}
  have hsub : {βB | ¬ oneDimBoxSuccessBool N ρ k βB} ⊆ failBox 1 ∪ failBox (-(N : ℤ)) := by
    intro βB hnot; rw [Set.mem_ofPred_eq, oneDimBoxSuccessBool_iff] at hnot
    by_contra hnb; rw [Set.mem_union] at hnb; push Not at hnb
    simp only [failBox, Set.mem_ofPred_eq, not_not] at hnb
    obtain ⟨⟨yT, hyTm, hT⟩, ⟨yB, hyBm, hB⟩⟩ := hnb; rw [Finset.mem_Icc] at hyTm hyBm
    exact hnot ⟨⟨yT, hyTm.1, by omega, hT⟩, ⟨yB, hyBm.1, by omega, hB⟩⟩
  have hcompl := probReal_compl_eq_one_sub (μ := μB) (measurableSet_oneDimBoxSuccessBool N ρ k)
  change μB.real {βB | ¬ oneDimBoxSuccessBool N ρ k βB} = _ at hcompl
  have h1 := half_box_fail_le_quarter pU hρ h2ρN hpN hN_rpow k 1
  have h2 := half_box_fail_le_quarter pU hρ h2ρN hpN hN_rpow k (-(N : ℤ))
  linarith [(measureReal_mono (μ := μB) hsub).trans (measureReal_union_le (μ := μB) _ _)]
private noncomputable def waitTime (P : ℕ → (ℤ × ℤ → Bool) → Prop) (βB : ℤ × ℤ → Bool) : ℕ :=
  sInf {ℓ : ℕ | P ℓ βB}
private noncomputable def oneDimMomentBound (τ : ℕ) : ℝ :=
  ∑' m : ℕ, ((m + 1 : ℝ) ^ (τ + 1)) * (1 / 2 : ℝ) ^ m
private lemma summable_oneDimMomentBound (τ : ℕ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (τ + 1)) * (1 / 2 : ℝ) ^ m) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (τ + 1)
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).comp_injective Nat.succ_injective
  rw [show (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (τ + 1)) * (1 / 2 : ℝ) ^ m) =
      fun m ↦ 2 * ((fun n : ℕ ↦ (n : ℝ) ^ (τ + 1) * (1 / 2 : ℝ) ^ n) ∘ Nat.succ) m by
    ext m; simp only [Function.comp_apply, Nat.cast_succ, pow_succ]; ring]
  exact hs.mul_left 2
private lemma one_le_oneDimMomentBound (τ : ℕ) : 1 ≤ oneDimMomentBound τ := by
  simpa [oneDimMomentBound] using
    (summable_oneDimMomentBound τ).le_tsum 0 fun _ _ ↦ by positivity
private lemma waitTime_blockSigma_properties (pU : unitInterval) (τ : ℕ)
    (P : ℕ → (ℤ × ℤ → Bool) → Prop) (S : ℕ → Set (ℤ × ℤ))
    (hS_sub : ∀ ℓ : ℕ, S ℓ ⊆ {z : ℤ × ℤ | z.2 ≠ 0})
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hP_block : ∀ ℓ : ℕ, MeasurableSet[bSigma (S ℓ)] {βB : ℤ × ℤ → Bool | P ℓ βB})
    (hP_prob : ∀ ℓ : ℕ, 1 / 2 ≤ (bernoulliHomMeasure (ℤ × ℤ) pU).real {βB | P ℓ βB}) :
    let μB := bernoulliHomMeasure (ℤ × ℤ) pU
    MeasurableSet[offAxisSigma] {βB | ∃ ℓ : ℕ, P ℓ βB} ∧
    Measurable[offAxisSigma] (waitTime P) ∧ μB {βB | ∃ ℓ : ℕ, P ℓ βB}ᶜ = 0 ∧
    ∫⁻ βB, ((waitTime P βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1) ∂μB ≤
      ENNReal.ofReal (oneDimMomentBound τ) := by
  intro μB
  have hm_off (ℓ : ℕ) : MeasurableSet[offAxisSigma] {βB : ℤ × ℤ → Bool | P ℓ βB} :=
    TauCeti.Probability.blockSigma_mono (hS_sub ℓ) _ (hP_block ℓ)
  have hhas_block : MeasurableSet[offAxisSigma] {βB | ∃ ℓ : ℕ, P ℓ βB} :=
    (show {βB : ℤ × ℤ → Bool | ∃ ℓ : ℕ, P ℓ βB} = ⋃ ℓ : ℕ, {βB | P ℓ βB} by ext; simp) ▸
      @MeasurableSet.iUnion _ _ offAxisSigma _ _ hm_off
  have heq_m (m : ℕ) : {βB | waitTime P βB = m} =
      if m = 0 then {βB | P 0 βB} ∪ {βB | ∃ ℓ : ℕ, P ℓ βB}ᶜ
      else (⋂ ℓ ∈ Finset.range m, {βB | P ℓ βB}ᶜ) ∩ {βB | P m βB} := by
    split_ifs with hm0
    · subst hm0; ext βB; simp only [waitTime, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_compl_iff, Nat.sInf_eq_zero, Set.eq_empty_iff_forall_notMem, not_exists]
    · ext βB; simp only [waitTime, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff]
      refine ⟨fun hs ↦ ?_, fun ⟨hnot, hm⟩ ↦ le_antisymm (Nat.sInf_le hm)
        (le_csInf ⟨m, hm⟩ fun ℓ hℓ ↦ by_contra fun hlt ↦ hnot ℓ (not_le.mp hlt) hℓ)⟩
      have hne : ({ℓ : ℕ | P ℓ βB}).Nonempty := by_contra fun hem ↦ hm0
        (by rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at hs; exact hs.symm)
      exact ⟨fun ℓ hℓ hP ↦ absurd (hs ▸ Nat.sInf_le hP) (not_le_of_gt hℓ),
        Set.mem_ofPred_eq.mp (hs ▸ Nat.sInf_mem hne)⟩
  have hwait_block_eq (m : ℕ) : MeasurableSet[offAxisSigma] {βB | waitTime P βB = m} := by
    rw [heq_m m]; split_ifs
    exacts [(hm_off 0).union hhas_block.compl, (@Finset.measurableSet_biInter _ _ offAxisSigma _ _
      fun ℓ _ ↦ (hm_off ℓ).compl).inter (hm_off m)]
  have hwait_meas_off : Measurable[offAxisSigma] (waitTime P) := fun s _ ↦
    (show waitTime P ⁻¹' s = ⋃ m ∈ s, {βB | waitTime P βB = m} by ext; simp) ▸
      MeasurableSet.biUnion (m := offAxisSigma) s.to_countable fun m _ ↦ hwait_block_eq m
  have hind := bernoulliHomMeasure_iIndepSet_of_disjoint pU S hS_disj
    (fun ℓ ↦ {βB | P ℓ βB}ᶜ) (fun ℓ ↦ (hP_block ℓ).compl)
  have hinter_le (m : ℕ) : μB (⋂ ℓ ∈ Finset.range m, {βB | P ℓ βB}ᶜ) ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    rw [hind.meas_biInter (Finset.range m)]
    refine (Finset.prod_le_prod (g := fun _ ↦ (1 / 2 : ℝ≥0∞)) fun ℓ _ ↦ ?_).trans_eq (by simp)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μB _), ← measureReal_def]
    exact (ENNReal.ofReal_le_ofReal (show μB.real {βB | P ℓ βB}ᶜ ≤ 1 / 2 by
      dsimp only [μB]; rw [probReal_compl_eq_one_sub (offAxis_le (hm_off ℓ))]
      linarith [hP_prob ℓ])).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  have hhas_zero : μB {βB | ∃ ℓ : ℕ, P ℓ βB}ᶜ = 0 := nonpos_iff_eq_zero.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
      (Filter.Eventually.of_forall fun m ↦ (measure_mono fun _ hno ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hno
        exact Set.mem_iInter₂.mpr fun ℓ _ hP ↦ hno ⟨ℓ, hP⟩).trans (hinter_le m)))
  have hge_le (m : ℕ) : μB {βB | waitTime P βB = m} ≤ (1 / 2 : ℝ≥0∞) ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simpa using (measure_mono (Set.subset_univ _) : μB _ ≤ μB Set.univ)
    · rw [heq_m m]; split_ifs with hm0
      exacts [absurd hm0 hm_pos.ne', (measure_mono Set.inter_subset_left).trans (hinter_le m)]
  let f : ℕ → (ℤ × ℤ → Bool) → ℝ≥0∞ := fun m ↦
    {βB' | waitTime P βB' = m}.indicator (fun _ ↦ ((m + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1))
  refine ⟨hhas_block, hwait_meas_off, hhas_zero, ?_⟩
  rw [show (fun βB ↦ ((waitTime P βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1)) = fun βB ↦ ∑' m : ℕ, f m βB by
      ext βB; rw [tsum_eq_single (waitTime P βB) fun b' hb' ↦ by simp [f, hb'.symm]]; simp [f],
    lintegral_tsum fun m ↦
      (measurable_const.indicator (offAxis_le (hwait_block_eq m))).aemeasurable]
  refine (tsum_le_tsum fun m ↦ ?_).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_oneDimMomentBound τ)).symm
  dsimp only [f]; rw [lintegral_indicator_const (offAxis_le (hwait_block_eq m))]
  exact (mul_le_mul_right (hge_le m) _).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]; push_cast; ring)
private lemma markov_nat_compl_le {μ : Measure (ℤ × ℤ → Bool)} [IsFiniteMeasure μ]
    {f : (ℤ × ℤ → Bool) → ℕ} {B T ε : ℝ} (hfm : Measurable f) (hT : 0 < T) (hB0 : 0 ≤ B)
    (hBT : B / T ≤ ε) (hint : ∫⁻ βB, (f βB : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal B) :
    μ.real {βB | (f βB : ℝ) ≤ T}ᶜ ≤ ε := by
  have hsub : {βB | (f βB : ℝ) ≤ T}ᶜ ⊆ {βB | ENNReal.ofReal T ≤ (f βB : ℝ≥0∞)} := fun _ h ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at h
    rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((mul_meas_ge_le_lintegral (measurable_from_top.comp hfm) (ENNReal.ofReal T)).trans hint)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.le, ENNReal.toReal_ofReal hB0,
    ← measureReal_def] at hreal
  change T * μ.real {βB | ENNReal.ofReal T ≤ (f βB : ℝ≥0∞)} ≤ B at hreal
  exact (measureReal_mono hsub).trans (((le_div_iff₀ hT).mpr (by linarith)).trans hBT)
private lemma measurableSet_bSigma_col (x a b : ℤ) : MeasurableSet[bSigma {z : ℤ × ℤ | z.1 = x}]
    {β : ℤ × ℤ → Bool | ∃ y ∈ Finset.Icc a b, β (x, y) = true} :=
  (show {β : ℤ × ℤ → Bool | ∃ y ∈ Finset.Icc a b, β (x, y) = true} = ⋃ y ∈ Finset.Icc a b,
    (fun β : ℤ × ℤ → Bool ↦ β (x, y)) ⁻¹' {true} by ext; simp) ▸
    @Finset.measurableSet_biUnion _ _ (bSigma {z : ℤ × ℤ | z.1 = x}) _ _ fun y _ ↦
      measurableSet_coord_true (show (x, y) ∈ {z : ℤ × ℤ | z.1 = x} from rfl)
private lemma bernoulli_col_real_le (q'U : unitInterval) (x : ℤ) (H : ℕ) :
    (bernoulliHomMeasure (ℤ × ℤ) q'U).real
        {βR | ∃ y ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), βR (x, y) = true} ≤
      ((2 * H + 1 : ℕ) : ℝ) * (q'U : ℝ) := by
  rw [show {βR : ℤ × ℤ → Bool | ∃ y ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), βR (x, y) = true} =
      ⋃ y ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), {βR : ℤ × ℤ → Bool | βR (x, y) = true} by ext; simp]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp_rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]; congr 2; omega
private noncomputable def badCol0Set (H₀ : ℕ) : Set (ℤ × ℤ → Bool) :=
  {βR | ∃ y ∈ Finset.Icc (-(H₀ : ℤ)) (H₀ : ℤ), βR (0, y) = true}
private lemma measurableSet_badCol0Set (H₀ : ℕ) : MeasurableSet (badCol0Set H₀) :=
  TauCeti.Probability.blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _
    (measurableSet_bSigma_col 0 _ _)
private noncomputable def badGapRedSet (N τ C_gap : ℕ) (g : ℤ × ℤ) : Set (ℤ × ℤ → Bool) :=
  let H : ℕ := C_gap * ((g.2 - g.1).toNat + 1) * N
  {βR | ∃ x₀ ∈ Finset.Icc (g.1 * (N : ℤ)) ((g.2 + 1) * (N : ℤ) - 1),
    x₀ + (τ : ℤ) - 1 ≤ (g.2 + 1) * (N : ℤ) - 1 ∧
    ∀ j ∈ Finset.range τ, ∃ y ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), βR (x₀ + (j : ℤ), y) = true}
private lemma measurableSet_badGapRedSet (N τ C_gap : ℕ) (g : ℤ × ℤ) :
    MeasurableSet (badGapRedSet N τ C_gap g) := by
  let H : ℕ := C_gap * ((g.2 - g.1).toNat + 1) * N
  rw [show badGapRedSet N τ C_gap g =
      ⋃ x₀ ∈ (Finset.Icc (g.1 * (N : ℤ)) ((g.2 + 1) * (N : ℤ) - 1)).filter
        (fun x₀ ↦ x₀ + (τ : ℤ) - 1 ≤ (g.2 + 1) * (N : ℤ) - 1),
      ⋂ j ∈ Finset.range τ, ⋃ y ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (fun βR : ℤ × ℤ → Bool ↦ βR (x₀ + (j : ℤ), y)) ⁻¹' {true} by
    ext βR; simp only [badGapRedSet, H, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_filter, exists_prop, and_assoc]]
  exact Finset.measurableSet_biUnion _ fun x₀ _ ↦ Finset.measurableSet_biInter _ fun j _ ↦
    Finset.measurableSet_biUnion _ fun y _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply (x₀ + (j : ℤ), y))
private lemma badGapRedSet_real_le (q'U : unitInterval) {N τ C_gap : ℕ} (hC : 1 ≤ C_gap)
    (hN : 1 ≤ N) {g : ℤ × ℤ} (hg : g.1 < g.2) :
    let H : ℕ := C_gap * ((g.2 - g.1).toNat + 1) * N
    (bernoulliHomMeasure (ℤ × ℤ) q'U).real (badGapRedSet N τ C_gap g) ≤
      (((g.2 - g.1).toNat + 1 : ℕ) : ℝ) * (N : ℝ) * (3 * (H : ℝ) * (q'U : ℝ)) ^ τ := by
  intro H; let μR := bernoulliHomMeasure (ℤ × ℤ) q'U
  have hH_ge1 : 1 ≤ H := Nat.mul_pos (Nat.mul_pos hC (by omega)) hN
  let colEv : ℤ → Set (ℤ × ℤ → Bool) := fun x ↦
    {βR | ∃ y ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), βR (x, y) = true}
  have hcol_le (x : ℤ) : μR.real (colEv x) ≤ 3 * (H : ℝ) * (q'U : ℝ) :=
    (bernoulli_col_real_le q'U x H).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast show 2 * H + 1 ≤ 3 * H by omega) q'U.2.1)
  have hstrip_le (x₀ : ℤ) :
      μR.real (⋂ j ∈ Finset.range τ, colEv (x₀ + (j : ℤ))) ≤ (3 * (H : ℝ) * (q'U : ℝ)) ^ τ := by
    have hind := bernoulliHomMeasure_iIndepSet_of_disjoint q'U
      (fun j : ℕ ↦ {z : ℤ × ℤ | z.1 = x₀ + (j : ℤ)}) (fun _ _ hij ↦ Set.disjoint_left.mpr
        fun _ h1 h2 ↦ hij (by rw [Set.mem_ofPred_eq] at h1 h2; omega))
      (fun j ↦ colEv (x₀ + (j : ℤ))) (fun j ↦ measurableSet_bSigma_col _ _ _)
    rw [measureReal_def, hind.meas_biInter (Finset.range τ), ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    exact (Finset.prod_le_prod₀ (s := Finset.range τ) (fun _ _ ↦ measureReal_nonneg)
      fun j _ ↦ hcol_le (x₀ + (j : ℤ))).trans_eq (by simp)
  let I := Finset.Icc (g.1 * (N : ℤ)) ((g.2 + 1) * (N : ℤ) - 1)
  have hcardI : (I.card : ℝ) = (((g.2 - g.1).toNat + 1 : ℕ) : ℝ) * (N : ℝ) := by
    have h1 : (g.2 + 1) * (N : ℤ) - 1 + 1 - g.1 * (N : ℤ) =
        ((((g.2 - g.1).toNat + 1) * N : ℕ) : ℤ) := by
      nth_rw 1 [show g.2 = g.1 + ((g.2 - g.1).toNat : ℤ) by omega]; push_cast; ring
    dsimp only [I]; rw [Int.card_Icc, h1, Int.toNat_natCast]; push_cast; rfl
  exact ((measureReal_mono (show badGapRedSet N τ C_gap g ⊆
        ⋃ x₀ ∈ I, ⋂ j ∈ Finset.range τ, colEv (x₀ + (j : ℤ)) from fun _ ⟨x₀, hx₀, _, hfor⟩ ↦
      Set.mem_iUnion₂.mpr ⟨x₀, hx₀, Set.mem_iInter₂.mpr fun j hj ↦ hfor j hj⟩)
    (measure_ne_top μR _)).trans (measureReal_biUnion_finset_le _ _)).trans
    ((Finset.sum_le_sum fun x₀ _ ↦ hstrip_le x₀).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcardI]))
private noncomputable def waitL (N ρ : ℕ) : (ℤ × ℤ → Bool) → ℕ :=
  waitTime (fun ℓ βB ↦ oneDimBoxSuccessBool N ρ (-(ℓ : ℤ)) βB)
private noncomputable def waitR (N ρ : ℕ) (k : ℤ) : (ℤ × ℤ → Bool) → ℕ :=
  waitTime (fun ℓ βB ↦ oneDimBoxSuccessBool N ρ (k + (ℓ : ℤ)) βB)
private lemma waitL_spec {N ρ : ℕ} {βB : ℤ × ℤ → Bool}
    (h : ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (-(ℓ : ℤ)) βB) :
    oneDimBoxSuccessBool N ρ (-(waitL N ρ βB : ℤ)) βB :=
  Nat.sInf_mem (s := {ℓ : ℕ | oneDimBoxSuccessBool N ρ (-(ℓ : ℤ)) βB}) h
private lemma waitR_spec {N ρ : ℕ} {k : ℤ} {βB : ℤ × ℤ → Bool}
    (h : ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (k + (ℓ : ℤ)) βB) :
    oneDimBoxSuccessBool N ρ (k + (waitR N ρ k βB : ℤ)) βB :=
  Nat.sInf_mem (s := {ℓ : ℕ | oneDimBoxSuccessBool N ρ (k + (ℓ : ℤ)) βB}) h
private noncomputable def gap0Of (N ρ : ℕ) (βB : ℤ × ℤ → Bool) : ℤ × ℤ :=
  (-(waitL N ρ βB : ℤ), 1 + (waitR N ρ 1 βB : ℤ))
private noncomputable def gapAtOf (N ρ : ℕ) (k : ℤ) (βB : ℤ × ℤ → Bool) : ℤ × ℤ :=
  (k, k + 1 + (waitR N ρ (k + 1) βB : ℤ))
private noncomputable def goodBoxIndices (N ρ K₀ : ℕ) (βB : ℤ × ℤ → Bool) : Finset ℤ :=
  @Finset.filter _ (fun k ↦ oneDimBoxSuccessBool N ρ k βB) (Classical.decPred _)
    (Finset.Icc (1 : ℤ) ((K₀ : ℤ) - 1))
private noncomputable def gapsOf (N ρ K₀ : ℕ) (βB : ℤ × ℤ → Bool) : Finset (ℤ × ℤ) :=
  insert (gap0Of N ρ βB) ((goodBoxIndices N ρ K₀ βB).image (fun k ↦ gapAtOf N ρ k βB))
private noncomputable def badRedExact (N τ C_gap K₀ ρ : ℕ) (βB : ℤ × ℤ → Bool) :
    Set (ℤ × ℤ → Bool) :=
  badCol0Set (C_gap * (((gap0Of N ρ βB).2 - (gap0Of N ρ βB).1).toNat + 1) * N) ∪
    ⋃ g ∈ gapsOf N ρ K₀ βB, badGapRedSet N τ C_gap g
private noncomputable def oneDimCErr (ρ τ : ℕ) (r ε_m : ℝ) : ℝ :=
  (3 * ((⌈(ρ : ℝ) / r⌉₊ + 2 : ℕ) : ℝ)) ^ τ * 2 ^ (τ + 1) * (4 * oneDimMomentBound τ / ε_m) * 2 *
    (16 * (ρ : ℝ)) ^ τ
private lemma measurableSet_badRedExact_pair (N τ C_gap K₀ ρ : ℕ)
    (hWL : Measurable (waitL N ρ)) (hWR : ∀ k : ℤ, Measurable (waitR N ρ k)) :
    MeasurableSet
      {w : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) | w.2 ∈ badRedExact N τ C_gap K₀ ρ w.1} := by
  let S₀ : ℕ → ℕ → Set (ℤ × ℤ → Bool) := fun mL mR ↦
    {βB | waitL N ρ βB = mL ∧ waitR N ρ 1 βB = mR}
  have hmR (k : ℤ) (m : ℕ) : MeasurableSet {βB | waitR N ρ k βB = m} :=
    hWR k (measurableSet_singleton m)
  have hmS (mL mR : ℕ) : MeasurableSet (S₀ mL mR) :=
    (hWL (measurableSet_singleton mL)).inter (hmR 1 mR)
  rw [show {w : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) | w.2 ∈ badRedExact N τ C_gap K₀ ρ w.1} =
      (⋃ (mL : ℕ) (mR : ℕ), (S₀ mL mR) ×ˢ badCol0Set (C_gap * (mL + mR + 2) * N)) ∪
      (⋃ (mL : ℕ) (mR : ℕ), (S₀ mL mR) ×ˢ badGapRedSet N τ C_gap (-(mL : ℤ), 1 + (mR : ℤ))) ∪
      ⋃ k ∈ Finset.Icc (1 : ℤ) ((K₀ : ℤ) - 1), ⋃ m : ℕ,
        ({βB | oneDimBoxSuccessBool N ρ k βB ∧ waitR N ρ (k + 1) βB = m}) ×ˢ
          badGapRedSet N τ C_gap (k, k + 1 + (m : ℤ)) by
    ext ⟨βB, βR⟩
    simp only [Set.mem_ofPred_eq, badRedExact, Set.mem_union, Set.mem_iUnion, Set.mem_prod,
      exists_prop, gapsOf, goodBoxIndices, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      S₀]
    have hlen : ((gap0Of N ρ βB).2 - (gap0Of N ρ βB).1).toNat + 1 =
        waitL N ρ βB + waitR N ρ 1 βB + 2 := by dsimp only [gap0Of]; omega
    constructor
    · rintro (hcol | ⟨g, rfl | ⟨k, ⟨hkI, hksuc⟩, rfl⟩, hgap⟩)
      exacts [Or.inl (Or.inl ⟨_, _, ⟨rfl, rfl⟩, by simpa [hlen] using hcol⟩),
        Or.inl (Or.inr ⟨_, _, ⟨rfl, rfl⟩, hgap⟩), Or.inr ⟨k, hkI, _, ⟨hksuc, rfl⟩, hgap⟩]
    · rintro ((⟨mL, mR, ⟨rfl, rfl⟩, hcol⟩ | ⟨mL, mR, ⟨rfl, rfl⟩, hgap⟩) |
          ⟨k, hkI, m, ⟨hksuc, rfl⟩, hgap⟩)
      exacts [Or.inl (by simpa [hlen] using hcol), Or.inr ⟨gap0Of N ρ βB, Or.inl rfl, hgap⟩,
        Or.inr ⟨gapAtOf N ρ k βB, Or.inr ⟨k, ⟨hkI, hksuc⟩, rfl⟩, hgap⟩]]
  exact ((MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (hmS _ _).prod (measurableSet_badCol0Set _)).union
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      (hmS _ _).prod (measurableSet_badGapRedSet N τ C_gap _))).union
    (Finset.measurableSet_biUnion _ fun k _ ↦ MeasurableSet.iUnion fun m ↦
      ((measurableSet_oneDimBoxSuccessBool N ρ k).inter (hmR (k + 1) m)).prod
        (measurableSet_badGapRedSet N τ C_gap _))
private lemma measurableSet_badRedExact (N τ C_gap K₀ ρ : ℕ) (βB : ℤ × ℤ → Bool) :
    MeasurableSet (badRedExact N τ C_gap K₀ ρ βB) :=
  (measurableSet_badCol0Set _).union
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_badGapRedSet N τ C_gap _)
private lemma badRedExact_real_le {ρ τ N K₀ C_gap : ℕ} (_ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    (hC : 1 ≤ C_gap) (hN : 1 ≤ N) (_ : 1 ≤ K₀) {p ε_m a δ : ℝ} (hp : 0 < p) (hε0 : 0 < ε_m)
    (ha : 0 < a) (hδ : 0 < δ) (q'U : unitInterval)
    (hN_up : (N : ℝ) ≤ 8 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)))
    (hq'_bd : (q'U : ℝ) ≤ 2 * a * p ^ (1 / (τ : ℝ)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)))
    (htau_bd : p ^ (1 / (τ : ℝ)) ≤
      ε_m / (3 * (C_gap : ℝ) * (4 * oneDimMomentBound τ / ε_m) * (8 * (ρ : ℝ)) * (2 * a)))
    (hK₀_le : (K₀ : ℝ) ≤ 2 * δ / (p * (N : ℝ))) {βB : ℤ × ℤ → Bool}
    (hcol0 : ((waitL N ρ βB + 1 + (waitR N ρ 1 βB + 1) : ℕ) : ℝ) ≤
      4 * oneDimMomentBound τ / ε_m)
    (hwait : (((waitL N ρ βB + 1) ^ (τ + 1) +
      ∑ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ), (waitR N ρ k βB + 1) ^ (τ + 1) : ℕ) : ℝ) ≤
      4 * (K₀ : ℝ) * oneDimMomentBound τ / ε_m) :
    (bernoulliHomMeasure (ℤ × ℤ) q'U).real (badRedExact N τ C_gap K₀ ρ βB) ≤ ε_m +
      (3 * (C_gap : ℝ)) ^ τ * 2 ^ (τ + 1) * (4 * oneDimMomentBound τ / ε_m) * 2 *
        (16 * (ρ : ℝ)) ^ τ * δ * a ^ τ := by
  classical
  let M_tau : ℝ := oneDimMomentBound τ; let μR := bernoulliHomMeasure (ℤ × ℤ) q'U
  have hM_pos : 0 < M_tau := lt_of_lt_of_le zero_lt_one (one_le_oneDimMomentBound τ)
  have hq'0 : 0 ≤ (q'U : ℝ) := q'U.2.1
  have hNq'_le : (N : ℝ) * (q'U : ℝ) ≤ 16 * (ρ : ℝ) * a * p ^ (1 / (τ : ℝ)) :=
    (mul_le_mul hN_up hq'_bd hq'0 (by positivity)).trans_eq (by
      have hs : p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) = 1 := by
        rw [← Real.rpow_add hp, neg_div, neg_add_cancel, Real.rpow_zero]
      linear_combination 16 * (ρ : ℝ) * a * p ^ (1 / (τ : ℝ)) * hs)
  have hcol0_bd : μR.real
      (badCol0Set (C_gap * (((gap0Of N ρ βB).2 - (gap0Of N ρ βB).1).toNat + 1) * N)) ≤
      ε_m := by
    let L₀ : ℕ := ((gap0Of N ρ βB).2 - (gap0Of N ρ βB).1).toNat + 1
    have hcol0' : (L₀ : ℝ) ≤ 4 * M_tau / ε_m := by
      simpa [show L₀ = waitL N ρ βB + 1 + (waitR N ρ 1 βB + 1) by dsimp only [L₀, gap0Of]; omega]
        using hcol0
    have hH1 : 1 ≤ C_gap * L₀ * N := Nat.mul_pos (Nat.mul_pos hC (by dsimp only [L₀]; omega)) hN
    have h3H : ((2 * (C_gap * L₀ * N) + 1 : ℕ) : ℝ) ≤
        3 * (C_gap : ℝ) * (4 * M_tau / ε_m) * (N : ℝ) :=
      ((by exact_mod_cast (by omega : 2 * (C_gap * L₀ * N) + 1 ≤ 3 * (C_gap * L₀ * N)) :
        _ ≤ ((3 * (C_gap * L₀ * N) : ℕ) : ℝ)).trans_eq (by push_cast; ring)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcol0' (by positivity))
          (Nat.cast_nonneg N))
    have hK_pos : 0 < 3 * (C_gap : ℝ) * (4 * M_tau / ε_m) * (8 * (ρ : ℝ)) * (2 * a) := by
      positivity
    have hbad0 : μR.real (badCol0Set (C_gap * L₀ * N)) ≤
        3 * (C_gap : ℝ) * (4 * M_tau / ε_m) * (N : ℝ) * (q'U : ℝ) :=
      (bernoulli_col_real_le q'U 0 (C_gap * L₀ * N)).trans (mul_le_mul_of_nonneg_right h3H hq'0)
    nlinarith [mul_le_mul_of_nonneg_left hNq'_le
        (by positivity : 0 ≤ 3 * (C_gap : ℝ) * (4 * M_tau / ε_m)),
      (mul_le_mul_of_nonneg_left htau_bd hK_pos.le).trans_eq (mul_div_cancel₀ _ hK_pos.ne')]
  have hlen_sum : ∑ g ∈ gapsOf N ρ K₀ βB, (((g.2 - g.1).toNat + 1 : ℕ) : ℝ) ^ (τ + 1) ≤
      2 ^ (τ + 1) * (((waitL N ρ βB + 1) ^ (τ + 1) +
        ∑ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ), (waitR N ρ k βB + 1) ^ (τ + 1) : ℕ) : ℝ) := by
    have h0_bd : ((((gap0Of N ρ βB).2 - (gap0Of N ρ βB).1).toNat + 1 : ℕ) : ℝ) ^ (τ + 1) ≤
        2 ^ (τ + 1) * (((waitL N ρ βB + 1 : ℕ) : ℝ) ^ (τ + 1) +
          ((waitR N ρ 1 βB + 1 : ℕ) : ℝ) ^ (τ + 1)) := by
      rw [show ((gap0Of N ρ βB).2 - (gap0Of N ρ βB).1).toNat + 1 =
        (waitL N ρ βB + 1) + (waitR N ρ 1 βB + 1) by dsimp only [gap0Of]; omega, Nat.cast_add]
      rcases le_total ((waitL N ρ βB + 1 : ℕ) : ℝ) ((waitR N ρ 1 βB + 1 : ℕ) : ℝ) with h | h
      · exact ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans_eq (mul_pow _ _ _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
      · exact ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans_eq (mul_pow _ _ _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
    have hins : gap0Of N ρ βB ∉ (goodBoxIndices N ρ K₀ βB).image (fun k ↦ gapAtOf N ρ k βB) := by
      simp only [goodBoxIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      rintro ⟨k, _, heq⟩; simp only [gapAtOf, gap0Of, Prod.ext_iff] at heq; omega
    have hsum_img : ∑ g ∈ (goodBoxIndices N ρ K₀ βB).image (fun k ↦ gapAtOf N ρ k βB),
        (((g.2 - g.1).toNat + 1 : ℕ) : ℝ) ^ (τ + 1) ≤
        ∑ k ∈ Finset.Icc (1 : ℤ) ((K₀ : ℤ) - 1),
          2 ^ (τ + 1) * ((waitR N ρ (k + 1) βB + 1 : ℕ) : ℝ) ^ (τ + 1) :=
      (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [show ((gapAtOf N ρ k βB).2 - (gapAtOf N ρ k βB).1).toNat + 1 =
            waitR N ρ (k + 1) βB + 2 by dsimp only [gapAtOf]; omega]
          exact (pow_le_pow_left₀ (by positivity) (by push_cast; linarith :
            ((waitR N ρ (k + 1) βB + 2 : ℕ) : ℝ) ≤
              2 * ((waitR N ρ (k + 1) βB + 1 : ℕ) : ℝ)) _).trans_eq (mul_pow _ _ _)))
    have hshift : ∑ k ∈ Finset.Icc (1 : ℤ) ((K₀ : ℤ) - 1),
        ((waitR N ρ (k + 1) βB + 1 : ℕ) : ℝ) ^ (τ + 1) +
        ((waitR N ρ 1 βB + 1 : ℕ) : ℝ) ^ (τ + 1) =
        ∑ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ), ((waitR N ρ k βB + 1 : ℕ) : ℝ) ^ (τ + 1) := by
      rw [show Finset.Icc (1 : ℤ) (K₀ : ℤ) = insert 1
          ((Finset.Icc (1 : ℤ) ((K₀ : ℤ) - 1)).image (· + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        exact ⟨fun ⟨h1, _⟩ ↦ (eq_or_lt_of_le h1).imp (·.symm)
            fun _ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by ring⟩,
          fun h ↦ by rcases h with rfl | ⟨_, _, rfl⟩ <;> constructor <;> omega⟩,
        Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ by omega)]; ring
    rw [gapsOf, Finset.sum_insert hins]
    exact (add_le_add h0_bd hsum_img).trans_eq (by
      rw [← Finset.mul_sum]; push_cast at hshift ⊢; rw [← hshift]; ring)
  have hterm (g : ℤ × ℤ) (hg : g ∈ gapsOf N ρ K₀ βB) : μR.real (badGapRedSet N τ C_gap g) ≤
      (3 * (C_gap : ℝ)) ^ τ * (N : ℝ) ^ (τ + 1) * (q'U : ℝ) ^ τ *
        (((g.2 - g.1).toNat + 1 : ℕ) : ℝ) ^ (τ + 1) := by
    have hglt : g.1 < g.2 := by
      rw [gapsOf, Finset.mem_insert] at hg; rcases hg with rfl | hg'
      · dsimp only [gap0Of]; omega
      · rcases Finset.mem_image.mp hg' with ⟨k, _, rfl⟩; dsimp only [gapAtOf]; omega
    exact (badGapRedSet_real_le q'U hC hN hglt).trans_eq (by simp only [Nat.cast_mul]; ring)
  have hNq_pow : (N : ℝ) ^ τ * (q'U : ℝ) ^ τ ≤ (16 * (ρ : ℝ) * a) ^ τ * p :=
    ((mul_pow _ _ _).symm.trans_le (pow_le_pow_left₀ (by positivity) hNq'_le τ)).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp.le,
        one_div_mul_cancel (by positivity), Real.rpow_one])
  have hKN_bd : (K₀ : ℝ) * (N : ℝ) ≤ 2 * δ / p := (mul_le_mul_of_nonneg_right hK₀_le
    (Nat.cast_nonneg N)).trans_eq (by field_simp [hp.ne', show (N : ℝ) ≠ 0 by positivity])
  refine (measureReal_union_le _ _).trans (add_le_add hcol0_bd
    ((measureReal_biUnion_finset_le _ _).trans ?_))
  refine (((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (hlen_sum.trans (mul_le_mul_of_nonneg_left hwait
      (by positivity))) (by positivity))).trans ?_
  rw [show (3 * (C_gap : ℝ)) ^ τ * (N : ℝ) ^ (τ + 1) * (q'U : ℝ) ^ τ *
      (2 ^ (τ + 1) * (4 * (K₀ : ℝ) * M_tau / ε_m)) = (3 * (C_gap : ℝ)) ^ τ * 2 ^ (τ + 1) *
      (4 * M_tau / ε_m) * (((K₀ : ℝ) * (N : ℝ)) * ((N : ℝ) ^ τ * (q'U : ℝ) ^ τ)) by
    rw [pow_succ']; ring]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hKN_bd hNq_pow (by positivity) (by positivity))
    (by positivity)).trans_eq (by
    rw [show (16 * (ρ : ℝ) * a) ^ τ = (16 * (ρ : ℝ)) ^ τ * a ^ τ from mul_pow _ _ _]
    dsimp only [M_tau]; field_simp [hp.ne'])

private lemma goodPair_eventuallyBlue {ρ τ N M₀ K₀ C_gap : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) (hC : C_gap = ⌈(ρ : ℝ) / r⌉₊ + 2) (hτN : τ ≤ N) (hK₀ : 1 ≤ K₀)
    (hM₀ : (M₀ : ℤ) < (K₀ : ℤ) * (N : ℤ)) {βB βR coin : ℤ × ℤ → Bool}
    (hax : ∃ x ∈ Finset.Icc (0 : ℤ) (M₀ : ℤ), βB (x, 0) = true)
    (hhasL : ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (-(ℓ : ℤ)) βB)
    (hhasR : ∀ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ),
      ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (k + (ℓ : ℤ)) βB)
    (hnoRed : βR ∉ badRedExact N τ C_gap K₀ ρ βB) :
    eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r (blueFirstCombine βB βR) coin (0, 0) := by
  classical
  obtain ⟨xSeed, hxSeed, hβB_seed⟩ := hax
  have hxSeed_nat : xSeed.toNat ≤ M₀ := by rw [Finset.mem_Icc] at hxSeed; omega
  have hω_seed : blueFirstCombine βB βR ((xSeed.toNat : ℤ), 0) = .blue := by
    rw [show (xSeed.toNat : ℤ) = xSeed from Int.toNat_of_nonneg (Finset.mem_Icc.mp hxSeed).1,
      blueFirstCombine_apply, hβB_seed]; rfl
  have hbox_omega (k : ℤ) (hk : oneDimBoxSuccessBool N ρ k βB) :
      oneDimBoxSuccessBool N ρ k (fun z ↦ decide (blueFirstCombine βB βR z = .blue)) := by
    rw [oneDimBoxSuccessBool_iff] at hk ⊢; rcases hk with ⟨hT, hB⟩; constructor <;>
      [obtain ⟨y₀, h1, h2, hr⟩ := hT; obtain ⟨y₀, h1, h2, hr⟩ := hB] <;>
      exact ⟨y₀, h1, h2, fun i hi ↦ let ⟨x, hx, hbx⟩ := hr i hi
        ⟨x, hx, by rw [decide_eq_true_iff, blueFirstCombine_apply, hbx]; rfl⟩⟩
  have hβR_of_red (z : ℤ × ℤ) (h : blueFirstCombine βB βR z = .red) : βR z = true := by
    rw [blueFirstCombine_apply] at h; split_ifs at h with _ h2; exact h2
  have hH_eq (g : ℤ × ℤ) : gapHeight ρ N r g = ((C_gap * ((g.2 - g.1).toNat + 1) * N : ℕ) : ℤ) :=
    by dsimp only [gapHeight]; rw [hC]; push_cast; rfl
  have hnoRed_col0 : ∀ y ∈ Finset.Icc (-gapHeight ρ N r (gap0Of N ρ βB))
      (gapHeight ρ N r (gap0Of N ρ βB)), blueFirstCombine βB βR (0, y) ≠ .red := fun y hy hr ↦
    hnoRed (Or.inl ⟨y, hH_eq (gap0Of N ρ βB) ▸ hy, hβR_of_red (0, y) hr⟩)
  have hnoRed_gaps (g : ℤ × ℤ) (hg : g ∈ gapsOf N ρ K₀ βB) : g.1 < g.2 ∧
      oneDimBoxSuccessBool N ρ g.1 (fun z ↦ decide (blueFirstCombine βB βR z = .blue)) ∧
      oneDimBoxSuccessBool N ρ g.2 (fun z ↦ decide (blueFirstCombine βB βR z = .blue)) ∧
      ∀ x₀ : ℤ, g.1 * (N : ℤ) ≤ x₀ → x₀ + (τ : ℤ) - 1 ≤ (g.2 + 1) * (N : ℤ) - 1 →
        ∃ j ∈ Finset.range τ, ∀ y ∈ Finset.Icc (-gapHeight ρ N r g) (gapHeight ρ N r g),
          blueFirstCombine βB βR (x₀ + (j : ℤ), y) ≠ .red := by
    have hLg : g.1 < g.2 ∧ oneDimBoxSuccessBool N ρ g.1 βB ∧ oneDimBoxSuccessBool N ρ g.2 βB := by
      rw [gapsOf, Finset.mem_insert] at hg; rcases hg with rfl | hg'
      · exact ⟨by dsimp only [gap0Of]; omega, waitL_spec hhasL,
          waitR_spec (hhasR 1 (Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hK₀⟩))⟩
      · rcases Finset.mem_image.mp hg' with ⟨k, hk, rfl⟩
        rw [goodBoxIndices, Finset.mem_filter, Finset.mem_Icc] at hk
        exact ⟨by dsimp only [gapAtOf]; omega, hk.2,
          waitR_spec (hhasR (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩
    refine ⟨hLg.1, hbox_omega g.1 hLg.2.1, hbox_omega g.2 hLg.2.2, fun x₀ hx0L hx0R ↦ ?_⟩
    by_contra hnot; push Not at hnot; apply hnoRed; right
    exact Set.mem_iUnion₂.mpr ⟨g, hg, x₀, Finset.mem_Icc.mpr
      ⟨hx0L, by have : (1 : ℤ) ≤ (τ : ℤ) := Int.ofNat_le.mpr hτ; omega⟩, hx0R,
      fun j hj ↦ let ⟨y, hy, hred⟩ := hnot j hj; ⟨y, hH_eq g ▸ hy, hβR_of_red _ hred⟩⟩
  have hcover (k : ℤ) (_ : 0 ≤ k) (hkK : k < (K₀ : ℤ)) :
      ∃ g ∈ gapsOf N ρ K₀ βB, g.1 ≤ k ∧ k < g.2 := by
    by_cases hlt_first : k < (gap0Of N ρ βB).2
    · exact ⟨gap0Of N ρ βB, Finset.mem_insert_self _ _, by dsimp only [gap0Of]; omega, hlt_first⟩
    · let S := (Finset.Icc ((gap0Of N ρ βB).2) k).filter (fun j ↦ oneDimBoxSuccessBool N ρ j βB)
      have hne : S.Nonempty := ⟨(gap0Of N ρ βB).2, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          waitR_spec (hhasR 1 (Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hK₀⟩))⟩⟩
      let k₁ := S.max' hne; have hk₁_m := Finset.mem_filter.mp (Finset.max'_mem S hne)
      have hk₁_I := Finset.mem_Icc.mp hk₁_m.1
      have hgap0_ge1 : 1 ≤ (gap0Of N ρ βB).2 := by dsimp only [gap0Of]; omega
      refine ⟨gapAtOf N ρ k₁ βB, Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hgap0_ge1 hk₁_I.1, by omega⟩,
          hk₁_m.2⟩, rfl⟩), hk₁_I.2, ?_⟩
      by_contra hnot; push Not at hnot
      have hlt_k₁ : k₁ < (gapAtOf N ρ k₁ βB).2 := by dsimp only [gapAtOf]; omega
      exact absurd (Finset.le_max' S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_trans hk₁_I.1 hlt_k₁.le, hnot⟩,
          waitR_spec (hhasR (k₁ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩))
        (not_le_of_gt hlt_k₁)
  exact oneDimLongRange_eventuallyBlue_of_safe hρ hτ hr hτN hM₀ hxSeed_nat coin hω_seed
    (gapsOf N ρ K₀ βB) hnoRed_gaps hcover ⟨gap0Of N ρ βB, Finset.mem_insert_self _ _,
      by dsimp only [gap0Of]; omega, by dsimp only [gap0Of]; omega, hnoRed_col0⟩
private lemma oneDimLongRange_eventually_prod_lower {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r δ ε_m a : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hε0 : 0 < ε_m) (hε1 : ε_m < 1) (ha : 0 < a) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 - (ε_m + oneDimCErr ρ τ r ε_m * δ * a ^ τ)) * ((1 - Real.exp (-δ)) * (1 - ε_m)) ≤
        (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
          {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)} := by
  let C_gap : ℕ := ⌈(ρ : ℝ) / r⌉₊ + 2; let M_tau : ℝ := oneDimMomentBound τ
  let γ : ℝ := 1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1); let F := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hM_pos : 0 < M_tau := lt_of_lt_of_le zero_lt_one (one_le_oneDimMomentBound τ)
  have ht_id : Filter.Tendsto (fun p : ℝ ↦ p) F (nhds 0) := nhdsWithin_le_nhds
  have ht_q : Filter.Tendsto (fun p : ℝ ↦ a * p ^ γ) F (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (ht_id.rpow_const_nhds_zero (by positivity))
  filter_upwards [eventually_mem_nhdsWithin,
    ht_id.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    ht_q.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (ht_id.rpow_const_nhds_zero (by positivity : 0 < (ρ : ℝ) / ((ρ : ℝ) + 1))).eventually_le_const
      (by positivity : 0 < 4 * (ρ : ℝ) / max (max (τ : ℝ) (2 * (ρ : ℝ))) 1),
    (ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / ((ρ : ℝ) + 1))).eventually_le_const
      (by positivity : 0 < min 1 δ / (8 * (ρ : ℝ))),
    (ht_id.rpow_const_nhds_zero (by positivity : 0 < 1 / (τ : ℝ))).eventually_le_const
      (by positivity :
        0 < ε_m / (3 * (C_gap : ℝ) * (4 * M_tau / ε_m) * (8 * (ρ : ℝ)) * (2 * a)))]
    with p hp_mem hp_half hq_half hr1_bd hr2_bd htau_bd
  have hp : 0 < p := hp_mem; have hp1 : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  let q : ℝ := a * p ^ γ; have hq0 : 0 ≤ q := by positivity
  let pU : unitInterval := ⟨p, hp.le, hp1.le⟩
  let q'U : unitInterval := ⟨q / (1 - p), div_nonneg hq0 (sub_pos.mpr hp1).le,
    (div_le_one (sub_pos.mpr hp1)).mpr (by linarith)⟩
  let N : ℕ := max τ ⌈4 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))⌉₊
  have hp1_pos : 0 < p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := Real.rpow_pos_of_pos hp _
  have h4ρ_ge : max (max (τ : ℝ) (2 * (ρ : ℝ))) 1 ≤
      4 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ hp1_pos]
    exact (mul_le_mul_of_nonneg_left hr1_bd (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hN_ceil : ⌈4 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1))⌉₊ = N := (max_eq_right (by
    exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans
      (h4ρ_ge.trans (Nat.le_ceil _)))).symm
  have hN_lo : 4 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) ≤ (N : ℝ) := hN_ceil ▸ Nat.le_ceil _
  have hN_rpow : 4 * (ρ : ℝ) ≤ (N : ℝ) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) :=
    (div_le_iff₀ hp1_pos).mp (by rwa [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv] at hN_lo)
  have hN_upper : (N : ℝ) ≤ 8 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    have := (le_max_right _ _).trans h4ρ_ge
    rw [← hN_ceil]; linarith [Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 4 * (ρ : ℝ) * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)))]
  have h2ρN : 2 * ρ ≤ N := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans (h4ρ_ge.trans hN_lo)
  have hτN : τ ≤ N := le_max_left _ _; have hN_pos : 1 ≤ N := le_trans hτ hτN
  have hpN_bd : p * (N : ℝ) ≤ min 1 δ := by
    have hsum : p * p ^ (-(ρ : ℝ) / ((ρ : ℝ) + 1)) = p ^ (1 / ((ρ : ℝ) + 1)) := by
      nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_add hp]; congr 1
      field_simp [show (ρ : ℝ) + 1 ≠ 0 by positivity]; ring
    exact ((mul_le_mul_of_nonneg_left hN_upper hp.le).trans_eq (by rw [← hsum]; ring)).trans
      ((mul_le_mul_of_nonneg_left hr2_bd (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
  have hbox_half :=
    oneDimBoxSuccessBool_prob_ge_half pU hρ h2ρN (hpN_bd.trans (min_le_left _ _)) hN_rpow
  let M₀ : ℕ := ⌊δ / p⌋₊; let K₀ : ℕ := M₀ / N + 1; have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
  have hM₀_lt : (M₀ : ℤ) < (K₀ : ℤ) * (N : ℤ) := by exact_mod_cast
    (by simpa [K₀, Nat.add_mul] using Nat.lt_div_mul_add (a := M₀) hN_pos : M₀ < K₀ * N)
  have hK₀_le : (K₀ : ℝ) ≤ 2 * δ / (p * (N : ℝ)) := by
    have hdiv : ((M₀ / N : ℕ) : ℝ) ≤ (M₀ : ℝ) / (N : ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self M₀ N)
    linarith [show (K₀ : ℝ) = ((M₀ / N : ℕ) : ℝ) + 1 by push_cast [K₀]; rfl,
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity))
        (Nat.cast_nonneg N)).trans_eq (div_div δ p N),
      (one_le_div (by positivity)).mpr (hpN_bd.trans (min_le_right _ _)),
      show 2 * δ / (p * (N : ℝ)) = δ / (p * (N : ℝ)) + δ / (p * (N : ℝ)) by ring]
  let μB := bernoulliHomMeasure (ℤ × ℤ) pU; let μR := bernoulliHomMeasure (ℤ × ℤ) q'U
  let E_axis : Set (ℤ × ℤ → Bool) := {βB | ∃ x ∈ Finset.Icc (0 : ℤ) (M₀ : ℤ), βB (x, 0) = true}
  have hE_axis_m : MeasurableSet[axisSigma] E_axis := measurableSet_bSigma_row 0 M₀ 0
  have hE_axis_prob : 1 - Real.exp (-δ) ≤ μB.real E_axis := by
    let F_ax := (Finset.Icc (0 : ℤ) (M₀ : ℤ)).image (·, (0 : ℤ))
    have hcard : F_ax.card = M₀ + 1 := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Int.card_Icc]; omega
    have hδ_le : δ ≤ (F_ax.card : ℝ) * p := (div_le_iff₀ hp).mp
      ((Nat.lt_floor_add_one (δ / p)).le.trans_eq (by rw [hcard]; push_cast; rfl))
    rw [show E_axis = {βB | ∃ z ∈ F_ax, βB z = true} by ext; simp [E_axis, F_ax]]
    exact le_trans (by linarith [Real.exp_le_exp.mpr (by linarith : -(pU : ℝ) * F_ax.card ≤ -δ)])
      (bernoulliHomMeasure_real_exists_true_ge pU F_ax)
  have hW_dir (f : ℕ → ℤ) (hf : Function.Injective f) :=
    waitTime_blockSigma_properties pU τ (fun ℓ βB ↦ oneDimBoxSuccessBool N ρ (f ℓ) βB)
      (fun ℓ ↦ ((oneDimTopBox N (f ℓ) ∪ oneDimBotBox N (f ℓ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
      (fun _ ↦ oneDimBoxPair_subset_offAxis N _)
      (fun _ _ h ↦ disjoint_oneDimBoxPair_of_ne (hf.ne h))
      (fun _ ↦ measurableSet_blockSigma_oneDimBoxSuccessBool N ρ _) (fun _ ↦ hbox_half _)
  have hW_left := hW_dir (fun ℓ ↦ -(ℓ : ℤ)) (fun _ _ h ↦ by dsimp only at h; omega)
  have hW_right (k : ℤ) := hW_dir (fun ℓ ↦ k + (ℓ : ℤ)) (fun _ _ h ↦ by dsimp only at h; omega)
  let S_col0 : (ℤ × ℤ → Bool) → ℕ := fun βB ↦ waitL N ρ βB + 1 + (waitR N ρ 1 βB + 1)
  let S_wait : (ℤ × ℤ → Bool) → ℕ := fun βB ↦ (waitL N ρ βB + 1) ^ (τ + 1) +
    ∑ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ), (waitR N ρ k βB + 1) ^ (τ + 1)
  let E_hasL : Set (ℤ × ℤ → Bool) := {βB | ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (-(ℓ : ℤ)) βB}
  let E_hasR : Set (ℤ × ℤ → Bool) :=
    ⋂ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ), {βB | ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (k + (ℓ : ℤ)) βB}
  let E_col0 : Set (ℤ × ℤ → Bool) := {βB | (S_col0 βB : ℝ) ≤ 4 * M_tau / ε_m}
  let E_wait : Set (ℤ × ℤ → Bool) := {βB | (S_wait βB : ℝ) ≤ 4 * (K₀ : ℝ) * M_tau / ε_m}
  let E_boxes : Set (ℤ × ℤ → Bool) := E_hasL ∩ E_hasR ∩ E_col0 ∩ E_wait
  have hS_col0_m : Measurable[offAxisSigma] S_col0 :=
    (hW_left.2.1.add measurable_const).add ((hW_right 1).2.1.add measurable_const)
  have hS_wait_m : Measurable[offAxisSigma] S_wait :=
    (hW_left.2.1.add measurable_const).pow_const _ |>.add
      (Finset.measurable_sum _ fun k _ ↦ ((hW_right k).2.1.add measurable_const).pow_const _)
  have hE_boxes_m : MeasurableSet[offAxisSigma] E_boxes :=
    ((hW_left.1.inter (@Finset.measurableSet_biInter _ _ offAxisSigma _
        (Finset.Icc (1 : ℤ) (K₀ : ℤ)) fun k _ ↦ (hW_right k).1)).inter
      (hS_col0_m (Set.to_countable {n : ℕ | (n : ℝ) ≤ 4 * M_tau / ε_m}).measurableSet)).inter
    (hS_wait_m (Set.to_countable {n : ℕ | (n : ℝ) ≤ 4 * (K₀ : ℝ) * M_tau / ε_m}).measurableSet)
  have hE_boxes_prob : 1 - ε_m ≤ μB.real E_boxes := by
    have hhasL_0 : μB.real E_hasLᶜ = 0 := by
      dsimp only [E_hasL]; rw [measureReal_def, hW_left.2.2.1, ENNReal.toReal_zero]
    have hhasR_0 : μB.real E_hasRᶜ = 0 := le_antisymm (by
      rw [show E_hasRᶜ = ⋃ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ),
          ({βB : ℤ × ℤ → Bool | ∃ ℓ : ℕ, oneDimBoxSuccessBool N ρ (k + (ℓ : ℤ)) βB})ᶜ by
        ext; simp [E_hasR]]
      exact (measureReal_biUnion_finset_le _ _).trans_eq (Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [μB]; rw [measureReal_def, (hW_right k).2.2.1, ENNReal.toReal_zero]))
      measureReal_nonneg
    have hmL : Measurable (fun βB ↦ ((waitL N ρ βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1)) :=
      (measurable_from_top.comp ((measurable_of_offAxis hW_left.2.1).add_const 1)).pow_const _
    have hmR (k : ℤ) : Measurable (fun βB ↦ ((waitR N ρ k βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1)) :=
      (measurable_from_top.comp
        ((measurable_of_offAxis (hW_right k).2.1).add_const 1)).pow_const _
    have hlint_col0 : ∫⁻ βB, (S_col0 βB : ℝ≥0∞) ∂μB ≤ ENNReal.ofReal (2 * M_tau) :=
      (lintegral_mono fun βB ↦ show (S_col0 βB : ℝ≥0∞) ≤
          ((waitL N ρ βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1) +
          ((waitR N ρ 1 βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1) by
        dsimp only [S_col0]; push_cast; exact_mod_cast
          Nat.add_le_add (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)).trans
        (by rw [lintegral_add_left hmL, two_mul, ENNReal.ofReal_add (by linarith) (by linarith)]
            exact add_le_add hW_left.2.2.2 (hW_right 1).2.2.2)
    have hlint_wait : ∫⁻ βB, (S_wait βB : ℝ≥0∞) ∂μB ≤ ENNReal.ofReal (2 * (K₀ : ℝ) * M_tau) := by
      rw [show (fun βB ↦ (S_wait βB : ℝ≥0∞)) = fun βB ↦
            ((waitL N ρ βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1) +
              ∑ k ∈ Finset.Icc (1 : ℤ) (K₀ : ℤ),
                ((waitR N ρ k βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1) by
          ext; dsimp only [S_wait]; push_cast; rfl,
        lintegral_add_left hmL, lintegral_finsetSum (Finset.Icc (1 : ℤ) (K₀ : ℤ))
          (f := fun k βB ↦ ((waitR N ρ k βB + 1 : ℕ) : ℝ≥0∞) ^ (τ + 1)) (fun k _ ↦ hmR k)]
      refine (add_le_add hW_left.2.2.2 (Finset.sum_le_sum fun k _ ↦ (hW_right k).2.2.2)).trans ?_
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
        show ((K₀ : ℤ) + 1 - 1).toNat = K₀ by omega, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hM_pos.le (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [show (1 : ℝ) ≤ K₀ by exact_mod_cast hK₀_pos])
    have hc0 := markov_nat_compl_le (T := 4 * M_tau / ε_m) (ε := ε_m / 2)
      (measurable_of_offAxis hS_col0_m) (by positivity) (by positivity)
      (by rw [show 2 * M_tau / (4 * M_tau / ε_m) = ε_m / 2 by field_simp [hM_pos.ne']; ring])
      hlint_col0
    have hcw := markov_nat_compl_le (T := 4 * (K₀ : ℝ) * M_tau / ε_m) (ε := ε_m / 2)
      (measurable_of_offAxis hS_wait_m) (by positivity) (by positivity)
      (by rw [show 2 * (K₀ : ℝ) * M_tau / (4 * (K₀ : ℝ) * M_tau / ε_m) = ε_m / 2 by
        field_simp [show (K₀ : ℝ) ≠ 0 by positivity, hM_pos.ne']; ring]) hlint_wait
    have hsub : E_boxesᶜ ⊆ E_hasLᶜ ∪ E_hasRᶜ ∪ E_col0ᶜ ∪ E_waitᶜ := fun _ h ↦ by
      simp only [E_boxes, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at h ⊢; tauto
    have hcompl_le : μB.real E_boxesᶜ ≤ ε_m := (measureReal_mono hsub).trans (by
      linarith [measureReal_union_le (μ := μB) (E_hasLᶜ ∪ E_hasRᶜ ∪ E_col0ᶜ) E_waitᶜ,
        measureReal_union_le (μ := μB) (E_hasLᶜ ∪ E_hasRᶜ) E_col0ᶜ,
        measureReal_union_le (μ := μB) E_hasLᶜ E_hasRᶜ])
    rw [probReal_compl_eq_one_sub (offAxis_le hE_boxes_m)] at hcompl_le; linarith
  have hE_axis_boxes : (1 - Real.exp (-δ)) * (1 - ε_m) ≤ μB.real (E_axis ∩ E_boxes) := by
    have hind := (indep_axis_blockSigma_offAxis pU).indepSet_of_measurableSet hE_axis_m hE_boxes_m
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
    exact mul_le_mul hE_axis_prob hE_boxes_prob (by linarith)
      (le_trans (by linarith [Real.exp_le_one_iff.mpr (by linarith : -δ ≤ 0)]) hE_axis_prob)
  let E_good : Set ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) :=
    {w | w.1 ∈ E_axis ∧ w.1 ∈ E_boxes ∧ w.2 ∉ badRedExact N τ C_gap K₀ ρ w.1}
  have hE_good_meas : MeasurableSet E_good :=
    (show E_good = ((E_axis ∩ E_boxes) ×ˢ Set.univ) ∩ ({w : (ℤ × ℤ → Bool) × (ℤ × ℤ → Bool) |
        w.2 ∈ badRedExact N τ C_gap K₀ ρ w.1})ᶜ by ext; simp [E_good]; tauto) ▸
      (((axis_le hE_axis_m).inter (offAxis_le hE_boxes_m)).prod MeasurableSet.univ).inter
        (measurableSet_badRedExact_pair N τ C_gap K₀ ρ (measurable_of_offAxis hW_left.2.1)
          fun k ↦ measurable_of_offAxis (hW_right k).2.1).compl
  have hq'_bd : (q'U : ℝ) ≤ 2 * a * p ^ (1 / (τ : ℝ)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
    have hq2 : q / (1 - p) ≤ 2 * q :=
      (div_le_div_of_nonneg_left hq0 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq
        (by ring)
    have hqr : q = a * p ^ (1 / (τ : ℝ)) * p ^ ((ρ : ℝ) / ((ρ : ℝ) + 1)) := by
      dsimp only [q, γ]; rw [Real.rpow_add hp, mul_assoc]
    change q / (1 - p) ≤ _; linarith
  have hE_good_prob :
      (1 - (ε_m + oneDimCErr ρ τ r ε_m * δ * a ^ τ)) * ((1 - Real.exp (-δ)) * (1 - ε_m)) ≤
        (μB.prod μR).real E_good := by
    let bnd : ℝ := ε_m + oneDimCErr ρ τ r ε_m * δ * a ^ τ
    have hprod_ge : ENNReal.ofReal (1 - bnd) * μB (E_axis ∩ E_boxes) ≤ μB.prod μR E_good := by
      rw [Measure.prod_apply hE_good_meas, ← setLIntegral_const _ (ENNReal.ofReal (1 - bnd))]
      refine (setLIntegral_mono' ((axis_le hE_axis_m).inter (offAxis_le hE_boxes_m))
        fun βB ⟨hax, hbox⟩ ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      have hcol0 := hbox.1.2; have hwait := hbox.2; rw [Set.mem_ofPred_eq] at hcol0 hwait
      rw [show Prod.mk βB ⁻¹' E_good = (badRedExact N τ C_gap K₀ ρ βB)ᶜ by
          ext; simp [E_good, hax, hbox], ← ENNReal.ofReal_toReal (measure_ne_top μR _),
        ← measureReal_def,
        probReal_compl_eq_one_sub (measurableSet_badRedExact N τ C_gap K₀ ρ βB)]
      have := badRedExact_real_le hρ hτ (by omega : 1 ≤ C_gap) hN_pos hK₀_pos hp hε0 ha hδ q'U
        hN_upper hq'_bd htau_bd hK₀_le hcol0 hwait
      exact ENNReal.ofReal_le_ofReal (by dsimp only [bnd, oneDimCErr]; linarith)
    have htoReal := ENNReal.toReal_mono (measure_ne_top (μB.prod μR) _) hprod_ge
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def] at htoReal
    have h0 : 0 ≤ (1 - Real.exp (-δ)) * (1 - ε_m) :=
      mul_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -δ ≤ 0)]) (by linarith)
    rcases le_total (1 - bnd) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg h0).trans measureReal_nonneg
    · exact (mul_le_mul le_rfl hE_axis_boxes h0 hpos).trans ((mul_le_mul_of_nonneg_right
        (ENNReal.toReal_ofReal hpos).ge measureReal_nonneg).trans htoReal)
  let comb : ((ℤ × ℤ → Bool) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Bool) →
      (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) := fun w ↦ (blueFirstCombine w.1.1 w.1.2, w.2)
  let BlueEv : Set ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) :=
    {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}
  have hE_eq : (growthMeasure p q).real BlueEv =
      ((μB.prod μR).prod fairCoinMeasure).real (comb ⁻¹' BlueEv) := by
    rw [← map_blueFirstCombine_prod_eq_growthMeasure (pU := pU) (q'U := q'U) hp1 rfl rfl]
    exact map_measureReal_apply ((measurable_blueFirstCombine.comp measurable_fst).prodMk
      measurable_snd) (measurableSet_eventuallyBlue _ _ hr (0, 0))
  have hprod_eq : (μB.prod μR).real E_good =
      ((μB.prod μR).prod fairCoinMeasure).real (E_good ×ˢ Set.univ) := by
    simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one]
  exact hE_good_prob.trans (hprod_eq ▸ hE_eq ▸ measureReal_mono
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨hax, ⟨⟨⟨hhasL, hhasR⟩, _⟩, _⟩, hnoRed⟩, _⟩ ↦
      goodPair_eventuallyBlue hρ hτ hr rfl hτN hK₀_pos hM₀_lt hax hhasL
        (fun k hk ↦ Set.mem_iInter₂.mp hhasR k hk) hnoRed)
private lemma nhdsWithin_Ioi_zero_neBot' : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
private lemma growthMeasure_real_eventuallyBlue_le_one (B R : Finset (ℤ × ℤ)) (r : ℝ)
    {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (growthMeasure p (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
        {u | eventuallyBlue B R r u.1 u.2 (0, 0)} ≤ 1 := by
  have ht : Filter.Tendsto (fun p : ℝ ↦ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    nhdsWithin_le_nhds
  have hq : Filter.Tendsto (fun p : ℝ ↦ a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul (ht.rpow_const_nhds_zero (by positivity))
  filter_upwards [eventually_mem_nhdsWithin, ht.eventually_le_const (by norm_num :
      (0 : ℝ) < 1 / 2), hq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with p hp _ _
  have := isProbabilityMeasure_growthMeasure (p := p)
    (q := a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1))) (Set.mem_Ioi.mp hp).le
    (mul_nonneg ha.le (Real.rpow_nonneg (Set.mem_Ioi.mp hp).le _)) (by linarith)
  exact measureReal_le_one

/-- Lower bound for `thm:1d long-range`: for `1 ≤ ρ`, `1 ≤ τ`, `r > 0`, `a > 0`, and
`γ = 1 / τ + ρ / (ρ + 1)`, `liminf_{p → 0⁺} P_{p, a p^γ}(0 is eventually blue) > 0`. -/
theorem oneDimLongRange_lower_pos {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    0 < Filter.liminf (fun p ↦ (growthMeasure p
        (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have := nhdsWithin_Ioi_zero_neBot'; have hM1 := one_le_oneDimMomentBound τ
  let ε_m : ℝ := 1 / 4; let C_err : ℝ := oneDimCErr ρ τ r ε_m
  let δ : ℝ := (1 / 4) / (C_err * a ^ τ + 1)
  let c : ℝ := (1 / 2) * ((1 - Real.exp (-δ)) * (3 / 4))
  have hCerr0 : 0 ≤ C_err := by dsimp only [C_err, oneDimCErr, ε_m]; positivity
  have h_err : C_err * δ * a ^ τ ≤ 1 / 4 := by
    rw [show C_err * δ * a ^ τ = (1 / 4) * (C_err * a ^ τ / (C_err * a ^ τ + 1)) by
      dsimp only [δ]; ring]
    linarith [(div_le_one (by positivity : 0 < C_err * a ^ τ + 1)).mpr
      (by linarith : C_err * a ^ τ ≤ C_err * a ^ τ + 1)]
  have hexp := Real.exp_lt_one_iff.mpr (by linarith [show 0 < δ by positivity] : -δ < 0)
  refine lt_of_lt_of_le (b := c) (by dsimp only [c]; nlinarith)
    (Filter.le_liminf_of_le (Filter.isBoundedUnder_of_eventually_le
      (growthMeasure_real_eventuallyBlue_le_one _ _ r hρ hτ ha)).isCoboundedUnder_ge ?_)
  filter_upwards [oneDimLongRange_eventually_prod_lower hρ hτ hr (by positivity : 0 < δ)
    (by norm_num : 0 < ε_m) (by norm_num : ε_m < 1) ha] with p hp
  exact (by dsimp only [c, ε_m]; nlinarith : c ≤
    (1 - (ε_m + C_err * δ * a ^ τ)) * ((1 - Real.exp (-δ)) * (1 - ε_m))).trans hp

/-- Asymptotic convergence in `thm:1d long-range`: for `1 ≤ ρ`, `1 ≤ τ`, and `r > 0`,
`liminf_{p → 0⁺} P_{p, a p^γ}(0 is eventually blue) → 1` as `a → 0⁺`. -/
theorem oneDimLongRange_lower_tendsto_one {ρ τ : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ)
    {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun a ↦ Filter.liminf (fun p ↦ (growthMeasure p
        (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
      {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)})
      (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have := nhdsWithin_Ioi_zero_neBot'; rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  let ε_m : ℝ := min (η / 8) (1 / 4); let δ : ℝ := 1 / ε_m
  have hε0 : 0 < ε_m := lt_min (by positivity) (by norm_num)
  have hε1 : ε_m < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ : 0 < δ := by positivity
  have hexp_δ : Real.exp (-δ) ≤ ε_m := by
    rw [Real.exp_neg]; linarith [inv_anti₀ (by positivity : (0 : ℝ) < δ + 1)
      (Real.add_one_le_exp δ), inv_anti₀ hδ (by linarith : δ ≤ δ + 1),
      show δ⁻¹ = ε_m by dsimp only [δ]; simp]
  have hM1 := one_le_oneDimMomentBound τ; let C_err : ℝ := oneDimCErr ρ τ r ε_m
  have hCerr0 : 0 ≤ C_err := by dsimp only [C_err, oneDimCErr]; positivity
  refine ⟨min 1 (ε_m / (C_err * δ + 1)), lt_min one_pos (by positivity), fun {a} ha_m ha_d ↦ ?_⟩
  have ha : 0 < a := Set.mem_Ioi.mp ha_m
  have ha_lt : a < min 1 (ε_m / (C_err * δ + 1)) := by
    simpa [Real.dist_eq, abs_of_pos ha] using ha_d
  have h_err_bd : C_err * δ * a ^ τ ≤ ε_m :=
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one ha.le (ha_lt.le.trans (min_le_left _ _))
      (by omega)) (by positivity)).trans ((by nlinarith : C_err * δ * a ≤
        (C_err * δ + 1) * a).trans ((mul_le_mul_of_nonneg_left (ha_lt.le.trans (min_le_right _ _))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))))
  let f : ℝ → ℝ := fun p ↦ (growthMeasure p
    (a * p ^ (1 / (τ : ℝ) + (ρ : ℝ) / ((ρ : ℝ) + 1)))).real
    {u | eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r u.1 u.2 (0, 0)}
  have hle1_ev := growthMeasure_real_eventuallyBlue_le_one (horizNbhd τ) (vertNbhd ρ) r hρ hτ ha
  have hlim_le : Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) ≤ 1 :=
    Filter.liminf_le_of_le (Filter.isBoundedUnder_of_eventually_ge
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)) fun _ hb ↦
      let ⟨_, hp1, hp2⟩ := (hb.and hle1_ev).exists; hp2.trans' hp1
  have hlim_ge : 1 - 4 * ε_m ≤ Filter.liminf f (nhdsWithin 0 (Set.Ioi 0)) := by
    have hεm_le : ε_m ≤ 1 / 4 := min_le_right _ _
    have hprod2 : (1 - 2 * ε_m) * ((1 - ε_m) * (1 - ε_m)) ≤
        (1 - (ε_m + C_err * δ * a ^ τ)) * ((1 - Real.exp (-δ)) * (1 - ε_m)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by positivity) (by linarith)
    have hlow : 1 - 4 * ε_m ≤
        (1 - (ε_m + C_err * δ * a ^ τ)) * ((1 - Real.exp (-δ)) * (1 - ε_m)) := by
      linarith [show 0 ≤ ε_m ^ 2 * (5 - 2 * ε_m) by nlinarith [sq_nonneg ε_m],
        show (1 - 2 * ε_m) * ((1 - ε_m) * (1 - ε_m)) - (1 - 4 * ε_m) =
          ε_m ^ 2 * (5 - 2 * ε_m) by ring]
    refine Filter.le_liminf_of_le
      (Filter.isBoundedUnder_of_eventually_le hle1_ev).isCoboundedUnder_ge ?_
    filter_upwards [oneDimLongRange_eventually_prod_lower hρ hτ hr hδ hε0 hε1 ha] with p hp
    exact hlow.trans hp
  have hεη : ε_m ≤ η / 8 := min_le_left _ _; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end OneDimLongRangeLowerBound

end Papers.arxiv_2405_14723
