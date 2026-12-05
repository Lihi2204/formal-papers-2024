module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Fernanda M.
   Vasconcellos, "Li-Yorke Chaotic Weighted Composition Operators", arXiv:2407.19091,
   https://arxiv.org/abs/2407.19091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.LiYorke
public import PaperLib.MeasureTheory.Measure.Semifinite
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Weighted Composition Operators on $L^p(\mu)$ Spaces and Li--Yorke Chaos

Formalization of Section 3 (before `CorLY2`) of Bernardes and Vasconcellos, "Li-Yorke Chaotic
Weighted Composition Operators", using only standard Lean axioms:

- Semifinite multiplier characterization (`memLp_mul_iff_memLp_top`) and non-semifinite
  counterexample (`memLp_mul_of_infinite_measure_singletons`, `non_semifinite_wf2_counterexample`).
- Bimeasurable maps (`IsBimeasurable`), `LpBoundednessCondition`, `weightedCompLpOp`,
  `norm_weightedCompLpOp_le`, and `exists_weightedCompLpOp_iff`.
- Iterated weights (`wIterLp`), weighted measures (`weightedMeasure`),
  `weightedCompLpOp_pow_ae_apply`, and `lemmaC`.
- Li--Yorke chaos characterizations (`mainLY`, `mainLY_iff_liminf`, `compLpOp`, `corLY1`,
  `remarkLY2`) and non-vacuity witnesses on $(\mathbb{Z}, \mathrm{count})$.

## Source correspondence

Corresponds to Section `\ref{Section3}` (before `\ref{CorLY2}`) of
`main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19091

open Dynamics Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

section Helpers

private lemma hp_toReal_pos {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le hp1.out).ne' hp_top

private lemma eLpNorm_enorm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {g : X → E}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g p μ ^ p.toReal = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans_le hp1.out).ne' hp_top hg,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (hp_toReal_pos hp_top)]

private lemma lp_norm_rpow_eq_lintegral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (φ : Lp E p μ) :
    ‖φ‖ₑ ^ p.toReal = ∫⁻ x, ‖(φ : X → E) x‖ₑ ^ p.toReal ∂μ := by
  rw [Lp.eNorm_def]; exact eLpNorm_enorm_rpow_eq_lintegral hp_top (Lp.aestronglyMeasurable φ)

private lemma tendsto_zero_iff_enorm_rpow {E : Type*} [NormedAddCommGroup E] {ι : Type*}
    {l : Filter ι} {u : ι → E} {r : ℝ} (hr : 0 < r) :
    Tendsto u l (nhds 0) ↔ Tendsto (fun j ↦ ‖u j‖ₑ ^ r) l (nhds 0) := by
  constructor
  · intro hu
    have he : Tendsto (fun j ↦ ‖u j‖ₑ) l (nhds 0) := by
      simpa only [ofReal_norm, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_zero_iff_norm_tendsto_zero.mp hu)
    have hcomp : Tendsto (fun j ↦ ‖u j‖ₑ ^ r) l (nhds ((0 : ℝ≥0∞) ^ r)) :=
      ((ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto).comp he
    rwa [ENNReal.zero_rpow_of_pos hr] at hcomp
  · intro he
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [he.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε r)))] with j hj
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le] at hj
    have hpow := (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε r)).mp hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra! hle; exact not_le_of_gt hpow (Real.rpow_le_rpow hε.le hle hr.le)

private lemma enorm_indicatorConstLp_rpow_le {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {B : Set X} (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤)
    (hr : 0 < p.toReal) : ‖indicatorConstLp p hB hBfin (1 : 𝕜)‖ₑ ^ p.toReal ≤ μ B := by
  have h1 : ‖indicatorConstLp p hB hBfin (1 : 𝕜)‖ₑ ≤ μ B ^ (1 / p.toReal) := by
    simpa using eNorm_indicatorConstLp_le (α := X) (E := 𝕜) (μ := μ)
      (p := p) (hs := hB) (hμs := hBfin) (c := (1 : 𝕜))
  have h2 := ENNReal.rpow_le_rpow h1 hr.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at h2

private lemma enorm_rpow_le_of_norm_le {E : Type*} [NormedAddCommGroup E] {x : E} {M r : ℝ}
    (hr : 0 ≤ r) (hx : ‖x‖ ≤ M) : ‖x‖ₑ ^ r ≤ ENNReal.ofReal M ^ r :=
  ENNReal.rpow_le_rpow (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx) hr

private lemma ofReal_rpow_le_enorm_of_le {E : Type*} [NormedAddCommGroup E] {x : E} {M r : ℝ}
    (hr : 0 ≤ r) (hx : M ≤ ‖x‖) : ENNReal.ofReal M ^ r ≤ ‖x‖ₑ ^ r :=
  ENNReal.rpow_le_rpow (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hx) hr

end Helpers

section SemifiniteMultipliers

/-- For a semifinite measure $\mu$, a measurable weight $w : X \to \mathbb{K}$ satisfies
$\varphi \cdot w \in L^p(\mu)$ for every $\varphi \in L^p(\mu)$ iff $w \in L^\infty(\mu)$. -/
theorem memLp_mul_iff_memLp_top {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    [IsSemifinite μ] {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜}
    (hw : Measurable w) :
    (∀ φ : Lp 𝕜 p μ, MemLp (fun x : X ↦ (φ : X → 𝕜) x * w x) p μ) ↔ MemLp w ⊤ μ := by
  refine ⟨fun hmul ↦ ?_, fun hw_top φ ↦ (Lp.memLp φ).mul hw_top⟩
  by_contra hw_not
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  let A : ℕ → Set X := fun n ↦ {x : X | ((n + 1 : ℝ) ^ 2) ≤ ‖w x‖ ∧ ‖w x‖ < ((n + 2 : ℝ) ^ 2)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (measurableSet_le measurable_const hw.norm).inter (measurableSet_lt hw.norm measurable_const)
  have hA_disj : Pairwise (Disjoint on A) := fun m n hmn ↦ Set.disjoint_left.mpr fun x hm hn ↦ by
    rcases lt_or_gt_of_ne hmn with h | h
    · have : (m + 2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ n + 1)
      nlinarith [hm.2, hn.1, (by positivity : (0 : ℝ) ≤ m + 2)]
    · have : (n + 2 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ m + 1)
      nlinarith [hn.2, hm.1, (by positivity : (0 : ℝ) ≤ n + 2)]
  have hEss_not : ¬ eLpNormEssSup w μ < ⊤ := by
    simpa [MemLp, eLpNorm_exponent_top hw.aestronglyMeasurable] using hw_not
  let I : Set ℕ := {n : ℕ | 0 < μ (A n)}
  have hI_inf : I.Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro N
    let C₀ : ℝ≥0 := ((N + 2 : ℝ≥0) ^ 2)
    have hC₀ : (C₀ : ℝ) = ((N + 2 : ℝ) ^ 2) := by push_cast [C₀]; rfl
    have hnot_ae : ¬ ∀ᵐ x ∂μ, ‖w x‖₊ ≤ C₀ :=
      fun hC ↦ hEss_not (eLpNormEssSup_lt_top_of_ae_nnNorm_bound hC)
    rw [ae_iff] at hnot_ae
    have hpos : 0 < μ {x : X | ((N + 2 : ℝ) ^ 2) < ‖w x‖} := pos_iff_ne_zero.mpr fun h0 ↦
      hnot_ae <| by simpa only [← coe_nnNorm, NNReal.coe_lt_coe, not_le, ← hC₀] using h0
    have hcov : {x : X | ((N + 2 : ℝ) ^ 2) < ‖w x‖} ⊆ ⋃ n > N, A n := fun x hx ↦ by
      let m := Nat.floor (Real.sqrt ‖w x‖)
      have hm_pos : N + 2 ≤ m := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
        (by exact_mod_cast ((Real.lt_sqrt (by positivity)).mpr hx).le)
      refine Set.mem_iUnion.mpr ⟨m - 1, Set.mem_iUnion.mpr ⟨by omega, ?_, ?_⟩⟩
      · rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by rw [Nat.cast_sub (by omega)]; simp]
        nlinarith [Nat.floor_le (Real.sqrt_nonneg ‖w x‖), Real.mul_self_sqrt (norm_nonneg (w x))]
      · rw [show ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 by rw [Nat.cast_sub (by omega)]; ring]
        simpa [Real.mul_self_sqrt (norm_nonneg (w x)), sq] using
          mul_self_lt_mul_self (Real.sqrt_nonneg _) (Nat.lt_floor_add_one (Real.sqrt ‖w x‖))
    by_contra! hnone
    exact (hpos.trans_le (measure_mono hcov)).ne' (measure_iUnion_null fun n ↦
      measure_iUnion_null fun hn ↦
        by_contra fun h0 ↦ not_le_of_gt hn (hnone n (pos_iff_ne_zero.mpr h0)))
  have hB_ex : ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ B ⊆ A n ∧
      (n ∈ I → 0 < μ B ∧ μ B < ⊤) ∧ (n ∉ I → B = ∅) := fun n ↦ by
    by_cases hn : n ∈ I
    · obtain ⟨B, hBm, hBA, hBp, hBf⟩ := IsSemifinite.exists_pos_lt_top (hA_meas n) hn
      exact ⟨B, hBm, hBA, fun _ ↦ ⟨hBp, hBf⟩, fun h ↦ absurd hn h⟩
    · exact ⟨∅, MeasurableSet.empty, empty_subset _, fun h ↦ absurd h hn, fun _ ↦ rfl⟩
  choose B hB_meas hBA hB_mem hB_notMem using hB_ex
  have hB_fin : ∀ n : ℕ, μ (B n) < ⊤ := fun n ↦ by
    by_cases hn : n ∈ I
    · exact (hB_mem n hn).2
    · simp [hB_notMem n hn]
  have hB_disj : Pairwise (Disjoint on B) := fun m n hmn ↦ (hA_disj hmn).mono (hBA m) (hBA n)
  let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ 2 * μ.real (B n) ^ (1 / p.toReal))⁻¹
  let φ_seq : ℕ → Lp 𝕜 p μ := fun n ↦ indicatorConstLp p (hB_meas n) (hB_fin n).ne ((c n : ℝ) : 𝕜)
  have hφ_norm : ∀ n : ℕ, ‖φ_seq n‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    rw [norm_indicatorConstLp hp0 hp_top, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    by_cases hn0 : μ.real (B n) = 0
    · rw [hn0, Real.zero_rpow (one_div_ne_zero hr_pos.ne'), mul_zero]; positivity
    · have hpos_r : 0 < μ.real (B n) ^ (1 / p.toReal) :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn0)) _
      dsimp only [c]; rw [mul_inv, mul_assoc, inv_mul_cancel₀ hpos_r.ne', mul_one, one_div]
  have hφ_sum : Summable φ_seq := Summable.of_norm_bounded (by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)) hφ_norm
  let φ : Lp 𝕜 p μ := ∑' n : ℕ, φ_seq n
  have hφ_res : ∀ m : ℕ, (φ : X → 𝕜) =ᵐ[μ.restrict (B m)] (φ_seq m : X → 𝕜) := fun m ↦ by
    have h_tend_norm : Tendsto (fun N : ℕ ↦
        eLpNorm ((φ : X → 𝕜) - ⇑(∑ n ∈ Finset.range N, φ_seq n)) p μ) atTop (𝓝 0) :=
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ φ).mp hφ_sum.hasSum.tendsto_sum_nat).congr
        fun N ↦ by rw [← neg_sub (φ : X → 𝕜), eLpNorm_neg]
    have h_tend_res : Tendsto (fun _ : ℕ ↦
        eLpNorm ((φ : X → 𝕜) - (φ_seq m : X → 𝕜)) p (μ.restrict (B m))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_norm
        (Eventually.of_forall fun _ ↦ bot_le) (Filter.eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩)
      have hS_eq : (⇑(∑ n ∈ Finset.range N, φ_seq n) : X → 𝕜) =ᵐ[μ.restrict (B m)]
          (φ_seq m : X → 𝕜) := by
        have hsub_ae : ∀ n ∈ ((Finset.range N).erase m : Set ℕ),
            (φ_seq n : X → 𝕜) =ᵐ[μ.restrict (B m)] 0 := fun n hn ↦ by
          have hcoe : (φ_seq n : X → 𝕜) =ᵐ[μ] (B n).indicator (fun _ ↦ ((c n : ℝ) : 𝕜)) :=
            indicatorConstLp_coeFn
          filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem (hB_meas m)] with x hxe hxm
          rw [hxe, Set.indicator_of_notMem
            (Set.disjoint_right.mp (hB_disj (Finset.ne_of_mem_erase hn)) hxm)]; rfl
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_fun_finsetSum (Finset.range N) φ_seq),
          (ae_ball_iff ((Finset.range N).erase m).countable_toSet).mpr hsub_ae] with x hxS hx0
        have hmN : m ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [hxS, ← Finset.add_sum_erase (Finset.range N) (fun n ↦ (φ_seq n : X → 𝕜) x) hmN,
          Finset.sum_eq_zero hx0, add_zero]
      exact (eLpNorm_congr_ae (EventuallyEq.rfl.sub hS_eq.symm)) ▸
        eLpNorm_mono_measure _ Measure.restrict_le_self
    filter_upwards [(eLpNorm_eq_zero_iff hp0).mp
      (tendsto_nhds_unique tendsto_const_nhds h_tend_res)] with x hx using sub_eq_zero.mp hx
  have hmem_mul := hmul φ
  have hmul_lt : ∫⁻ x, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ < ⊤ :=
    (eLpNorm_enorm_rpow_eq_lintegral hp_top hmem_mul.aestronglyMeasurable) ▸
      ENNReal.rpow_lt_top_of_nonneg hr_pos.le hmem_mul.eLpNorm_ne_top
  have hterm_ge : ∀ m ∈ I, 1 ≤ ∫⁻ x in B m, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ := fun m hmI ↦ by
    have hBm_pos : 0 < μ.real (B m) := ENNReal.toReal_pos (hB_mem m hmI).1.ne' (hB_mem m hmI).2.ne
    have hcoe : (φ_seq m : X → 𝕜) =ᵐ[μ] (B m).indicator (fun _ ↦ ((c m : ℝ) : 𝕜)) :=
      indicatorConstLp_coeFn
    have hae_eq : ∀ᵐ x ∂(μ.restrict (B m)),
        (μ.real (B m))⁻¹ ≤ ‖(φ : X → 𝕜) x * w x‖ ^ p.toReal := by
      filter_upwards [hφ_res m, ae_restrict_of_ae hcoe,
        ae_restrict_mem (hB_meas m)] with x hx1 hx2 hxB
      have hmul_ge : μ.real (B m) ^ (-(1 / p.toReal)) ≤ ‖(φ : X → 𝕜) x * w x‖ := by
        rw [show (φ : X → 𝕜) x = ((c m : ℝ) : 𝕜) by rw [hx1, hx2, Set.indicator_of_mem hxB],
          norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        have hc_eq : c m * ((m + 1 : ℝ) ^ 2) = μ.real (B m) ^ (-(1 / p.toReal)) := by
          dsimp only [c]; rw [mul_inv, mul_comm (((m + 1 : ℝ) ^ 2)⁻¹), mul_assoc,
            inv_mul_cancel₀ (by positivity), mul_one, Real.rpow_neg hBm_pos.le]
        exact hc_eq ▸ mul_le_mul_of_nonneg_left (hBA m hxB).1 (by positivity)
      have hrpow := Real.rpow_le_rpow (by positivity) hmul_ge hr_pos.le
      rwa [← Real.rpow_mul hBm_pos.le, one_div, neg_mul,
        inv_mul_cancel₀ hr_pos.ne', Real.rpow_neg_one] at hrpow
    have heq_one : ENNReal.ofReal ((μ.real (B m))⁻¹) * μ (B m) = 1 := by
      rw [← ENNReal.ofReal_toReal (hB_mem m hmI).2.ne, ← ENNReal.ofReal_mul (by positivity)]
      exact show ENNReal.ofReal ((μ.real (B m))⁻¹ * μ.real (B m)) = 1 by
        rw [inv_mul_cancel₀ hBm_pos.ne', ENNReal.ofReal_one]
    rw [← heq_one, ← setLIntegral_const (B m)]
    refine lintegral_mono_ae (hae_eq.mono fun x hx ↦ ?_)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
    exact ENNReal.ofReal_le_ofReal hx
  obtain ⟨k, hk⟩ := exists_nat_gt (∫⁻ x, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ).toReal
  obtain ⟨F, hFI, hFcard⟩ := hI_inf.exists_subset_card_eq k
  have hF_le : (k : ℝ≥0∞) ≤ ∫⁻ x, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ := calc
    (k : ℝ≥0∞) = ∑ _m ∈ F, (1 : ℝ≥0∞) := by simp [hFcard]
      _ ≤ ∑ m ∈ F, ∫⁻ x in B m, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ :=
          Finset.sum_le_sum fun m hm ↦ hterm_ge m (hFI hm)
      _ = ∫⁻ x in (⋃ m ∈ F, B m), ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ :=
          (lintegral_biUnion_finset (fun m _ n _ hmn ↦ hB_disj hmn) (fun m _ ↦ hB_meas m) _).symm
      _ ≤ ∫⁻ x, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _
  have hk_lt : ∫⁻ x, ‖(φ : X → 𝕜) x * w x‖ₑ ^ p.toReal ∂μ < (k : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_natCast] using (ENNReal.lt_ofReal_iff_toReal_lt hmul_lt.ne).mpr hk
  exact not_le_of_gt hk_lt hF_le

/-- Explicit weight taking value $(n + 1 : \mathbb{K})$ at $x_n$ and $1$ off the range of $x$. -/
noncomputable def nonSemifiniteWeight {𝕜 X : Type*} [One 𝕜] [NatCast 𝕜] [Add 𝕜]
    (x : ℕ → X) (z : X) : 𝕜 :=
  @dite _ (∃ n : ℕ, z = x n) (Classical.propDecidable _)
    (fun h ↦ ((Classical.choose h : ℕ) : 𝕜) + 1) (fun _ ↦ 1)

/-- Definitional equality for `nonSemifiniteWeight`. -/
lemma nonSemifiniteWeight_def {𝕜 X : Type*} [One 𝕜] [NatCast 𝕜] [Add 𝕜] (x : ℕ → X) :
    nonSemifiniteWeight (𝕜 := 𝕜) x = fun z ↦
      @dite _ (∃ n : ℕ, z = x n) (Classical.propDecidable _)
        (fun h ↦ ((Classical.choose h : ℕ) : 𝕜) + 1) (fun _ ↦ 1) := by
  funext z; unfold nonSemifiniteWeight; rfl

/-- Evaluation of `nonSemifiniteWeight` at `x n` when `x` is injective. -/
@[simp] lemma nonSemifiniteWeight_apply_seq {𝕜 X : Type*} [One 𝕜] [NatCast 𝕜] [Add 𝕜] {x : ℕ → X}
    (hx : Function.Injective x) (n : ℕ) : nonSemifiniteWeight (𝕜 := 𝕜) x (x n) = (n : 𝕜) + 1 := by
  rw [nonSemifiniteWeight_def]; dsimp only
  split_ifs with h
  · congr 1; exact congrArg Nat.cast (hx (Classical.choose_spec h).symm)
  · exact absurd ⟨n, rfl⟩ h

/-- Evaluation of `nonSemifiniteWeight` outside the range of `x`. -/
@[simp] lemma nonSemifiniteWeight_apply_notMem {𝕜 X : Type*} [One 𝕜] [NatCast 𝕜] [Add 𝕜]
    {x : ℕ → X} {z : X} (hz : z ∉ Set.range x) : nonSemifiniteWeight (𝕜 := 𝕜) x z = 1 := by
  rw [nonSemifiniteWeight_def]; dsimp only
  split_ifs with h
  · exact absurd h fun ⟨n, hn⟩ ↦ hz ⟨n, hn.symm⟩
  · rfl

/-- If $(x_n)$ is injective with measurable singletons of infinite $\mu$-measure, then
`nonSemifiniteWeight x` is measurable and not in $L^\infty(\mu)$, yet $\varphi \cdot w \in
L^p(\mu)$ for every $\varphi \in L^p(\mu)$. -/
theorem memLp_mul_of_infinite_measure_singletons {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {x : ℕ → X}
    (hx_inj : Function.Injective x)
    (hx_meas : ∀ n : ℕ, MeasurableSet ({x n} : Set X) ∧ μ {x n} = ⊤) :
    Measurable (nonSemifiniteWeight (𝕜 := 𝕜) x) ∧
      ¬ MemLp (nonSemifiniteWeight (𝕜 := 𝕜) x) ⊤ μ ∧
      ∀ φ : Lp 𝕜 p μ, MemLp (fun z : X ↦ (φ : X → 𝕜) z * nonSemifiniteWeight (𝕜 := 𝕜) x z) p μ := by
  classical
  let w : X → 𝕜 := nonSemifiniteWeight (𝕜 := 𝕜) x
  have hw_meas : Measurable w := fun s _ ↦ by
    have hpre : w ⁻¹' s = (if (1 : 𝕜) ∈ s then (Set.range x)ᶜ else ∅) ∪
        ⋃ n ∈ {n : ℕ | ((n : 𝕜) + 1) ∈ s}, ({x n} : Set X) := by
      ext z; by_cases hz : z ∈ Set.range x
      · rcases hz with ⟨n, rfl⟩; simp [w, nonSemifiniteWeight_apply_seq hx_inj, hx_inj.eq_iff]
      · simp only [Set.mem_preimage, w, nonSemifiniteWeight_apply_notMem hz, Set.mem_union,
          Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
        by_cases h1 : (1 : 𝕜) ∈ s
        · simp only [h1, ↓reduceIte, Set.mem_compl_iff, hz, not_false_eq_true, true_or]
        · simp only [h1, ↓reduceIte, Set.mem_empty_iff_false, false_or, false_iff, not_exists,
            not_and]
          exact fun n _ hzx ↦ hz ⟨n, hzx.symm⟩
    have hrange : MeasurableSet (Set.range x) :=
      (show Set.range x = ⋃ n : ℕ, ({x n} : Set X) by ext z; simp [eq_comm]) ▸
        MeasurableSet.iUnion fun n ↦ (hx_meas n).1
    rw [hpre]
    exact MeasurableSet.union (by split_ifs <;> [exact hrange.compl; exact .empty])
      (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ (hx_meas n).1)
  have hw_not_top : ¬ MemLp w ⊤ μ := fun hw_top ↦ by
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
      (by simpa [MemLp, eLpNorm_exponent_top hw_meas.aestronglyMeasurable] using hw_top)
    obtain ⟨n, hn⟩ := exists_nat_gt (C : ℝ)
    have hsub : ({x n} : Set X) ⊆ {z : X | C < ‖w z‖₊} := by
      rintro z rfl; change (C : ℝ) < ‖nonSemifiniteWeight (𝕜 := 𝕜) x (x n)‖
      rw [nonSemifiniteWeight_apply_seq hx_inj n,
        show ((n : 𝕜) + 1) = (((n : ℝ) + 1 : ℝ) : 𝕜) by simp, RCLike.norm_ofReal,
        abs_of_nonneg (by positivity)]
      linarith
    exact ENNReal.top_ne_zero ((hx_meas n).2.symm.trans (measure_mono_null hsub
      (by simpa [not_le] using ae_iff.mp (Filter.eventually_map.mp hC))))
  refine ⟨hw_meas, hw_not_top, fun φ ↦ ?_⟩
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  have hφ_zero : ∀ n : ℕ, (φ : X → 𝕜) (x n) = 0 := fun n ↦ by
    by_contra hne
    have hcongr : ∫⁻ z in ({x n} : Set X), ‖(φ : X → 𝕜) z‖ₑ ^ p.toReal ∂μ =
        ∫⁻ _ in ({x n} : Set X), (‖(φ : X → 𝕜) (x n)‖ₑ ^ p.toReal) ∂μ :=
      setLIntegral_congr_fun (hx_meas n).1 fun z hz ↦ by obtain rfl : z = x n := hz; rfl
    have htop_int : ∫⁻ z in ({x n} : Set X), ‖(φ : X → 𝕜) z‖ₑ ^ p.toReal ∂μ = ⊤ := by
      rw [hcongr, setLIntegral_const, (hx_meas n).2,
        ENNReal.mul_top (ENNReal.rpow_pos (eNorm_pos.mpr hne) eNorm_ne_top).ne']
    have hfin_int : ∫⁻ z in ({x n} : Set X), ‖(φ : X → 𝕜) z‖ₑ ^ p.toReal ∂μ < ⊤ :=
      (setLIntegral_le_lintegral _ _).trans_lt (lp_norm_rpow_eq_lintegral hp_top φ ▸
        ENNReal.rpow_lt_top_of_nonneg hr_pos.le (Lp.eNorm_def φ ▸ Lp.eLpNorm_ne_top φ))
    exact hfin_int.ne htop_int
  have heq_fn : (fun z : X ↦ (φ : X → 𝕜) z * nonSemifiniteWeight (𝕜 := 𝕜) x z) = (φ : X → 𝕜) := by
    ext z; by_cases hz : z ∈ Set.range x
    · rcases hz with ⟨n, rfl⟩; simp [hφ_zero n]
    · simp [nonSemifiniteWeight_apply_notMem hz]
  rw [heq_fn]; exact Lp.memLp φ

/-- Explicit non-semifinite counterexample showing that the semifiniteness hypothesis in
`memLp_mul_iff_memLp_top` cannot be omitted. -/
theorem non_semifinite_wf2_counterexample {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (w : X → ℝ),
      Measurable w ∧ ¬ MemLp w ⊤ μ ∧
        ∀ φ : Lp ℝ p μ, MemLp (fun z : X ↦ (φ : X → ℝ) z * w z) p μ :=
  ⟨ℕ, inferInstance, (⊤ : Measure ℕ), nonSemifiniteWeight id,
    memLp_mul_of_infinite_measure_singletons hp_top Function.injective_id fun n ↦
      ⟨measurableSet_singleton n, OuterMeasure.top_apply (Set.singleton_nonempty n)⟩⟩

end SemifiniteMultipliers

section WeightedCompositionOp

/-- A self-map $f : X \to X$ is bimeasurable if $f$ is measurable and maps measurable sets to
measurable sets. -/
def IsBimeasurable {X : Type*} [MeasurableSpace X] (f : X → X) : Prop :=
  Measurable f ∧ ∀ A : Set X, MeasurableSet A → MeasurableSet (f '' A)

/-- Definitional equality for `IsBimeasurable`. -/
lemma isBimeasurable_def {X : Type*} [MeasurableSpace X] (f : X → X) :
    IsBimeasurable f = (Measurable f ∧ ∀ A : Set X, MeasurableSet A → MeasurableSet (f '' A)) := by
  unfold IsBimeasurable; rfl

/-- Characterization of `IsBimeasurable`. -/
@[simp, grind =] lemma isBimeasurable_iff {X : Type*} [MeasurableSpace X] {f : X → X} :
    IsBimeasurable f ↔ Measurable f ∧ ∀ A : Set X, MeasurableSet A → MeasurableSet (f '' A) := by
  rw [isBimeasurable_def]

/-- A bimeasurable map is measurable. -/
lemma IsBimeasurable.measurable {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : IsBimeasurable f) : Measurable f := (isBimeasurable_iff.mp hf).1

/-- A bimeasurable map sends measurable sets to measurable sets. -/
lemma IsBimeasurable.image {X : Type*} [MeasurableSpace X] {f : X → X} (hf : IsBimeasurable f)
    {A : Set X} (hA : MeasurableSet A) : MeasurableSet (f '' A) :=
  (isBimeasurable_iff.mp hf).2 A hA

/-- The identity map is bimeasurable. -/
lemma IsBimeasurable.id {X : Type*} [MeasurableSpace X] : IsBimeasurable (id : X → X) :=
  isBimeasurable_iff.mpr ⟨measurable_id, fun _ hA ↦ by simpa using hA⟩

/-- Composition of bimeasurable maps is bimeasurable. -/
lemma IsBimeasurable.comp {X : Type*} [MeasurableSpace X] {g f : X → X}
    (hg : IsBimeasurable g) (hf : IsBimeasurable f) : IsBimeasurable (g ∘ f) :=
  isBimeasurable_iff.mpr ⟨hg.measurable.comp hf.measurable, fun _ hA ↦
    Set.image_comp g f _ ▸ hg.image (hf.image hA)⟩

/-- Iterates of a bimeasurable map are bimeasurable. -/
lemma IsBimeasurable.iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : IsBimeasurable f) : ∀ n : ℕ, IsBimeasurable (f^[n])
  | 0 => IsBimeasurable.id
  | n + 1 => Function.iterate_succ f n ▸ (hf.iterate n).comp hf

/-- The $L^p(\mu)$-boundedness condition for $C_{w,f}$: $\exists c > 0$ such that
$\int_A |w|^p \, d\mu \le c \, \mu(f(A))$ for every measurable set $A$. -/
def LpBoundednessCondition {X 𝕜 : Type*} [MeasurableSpace X] [NormedRing 𝕜]
    (μ : Measure X) (p : ℝ≥0∞) (w : X → 𝕜) (f : X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Set X, MeasurableSet A →
    ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A)

/-- Definitional equality for `LpBoundednessCondition`. -/
lemma lpBoundednessCondition_def {X 𝕜 : Type*} [MeasurableSpace X] [NormedRing 𝕜]
    (μ : Measure X) (p : ℝ≥0∞) (w : X → 𝕜) (f : X → X) :
    LpBoundednessCondition μ p w f = (∃ c : ℝ, 0 < c ∧ ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A)) := by
  unfold LpBoundednessCondition; rfl

/-- Characterization of `LpBoundednessCondition`. -/
@[simp, grind =] lemma lpBoundednessCondition_iff {X 𝕜 : Type*} [MeasurableSpace X] [NormedRing 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} {w : X → 𝕜} {f : X → X} :
    LpBoundednessCondition μ p w f ↔ ∃ c : ℝ, 0 < c ∧ ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A) := by
  rw [lpBoundednessCondition_def]

private lemma lintegral_comp_mul_w_le {X 𝕜 : Type*} [MeasurableSpace X] [NormedRing 𝕜]
    [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {μ : Measure X} {p : ℝ≥0∞} {w : X → 𝕜}
    (hw : Measurable w) {f : X → X} (hf : Measurable f) {c : ℝ}
    (hbound : ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A))
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (f x) * ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * ∫⁻ y, g y ∂μ := by
  let ν := μ.withDensity (fun x ↦ ‖w x‖ₑ ^ p.toReal)
  have hmap : Measure.map f ν ≤ ENNReal.ofReal c • μ := Measure.le_iff.mpr fun S hS ↦ by
    rw [Measure.map_apply hf hS, withDensity_apply _ (hf hS), smul_apply, smul_eq_mul]
    exact (hbound _ (hf hS)).trans
      (mul_le_mul_right (measure_mono (Set.image_preimage_subset f S)) _)
  calc ∫⁻ x, g (f x) * ‖w x‖ₑ ^ p.toReal ∂μ
      = ∫⁻ x, ‖w x‖ₑ ^ p.toReal * g (f x) ∂μ := by simp_rw [mul_comm]
    _ = ∫⁻ x, g (f x) ∂ν :=
          (lintegral_withDensity_eq_lintegral_mul μ (hw.eNorm.pow_const p.toReal)
            (hg.comp hf)).symm
    _ = ∫⁻ y, g y ∂(Measure.map f ν) := (lintegral_map hg hf).symm
    _ ≤ ENNReal.ofReal c * ∫⁻ y, g y ∂μ := by
          simpa only [lintegral_smul_measure, smul_eq_mul] using lintegral_mono' hmap le_rfl

private lemma weightedComp_ae_eq_zero_of_null {X 𝕜 : Type*} [MeasurableSpace X] [NormedRing 𝕜]
    [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {μ : Measure X} {p : ℝ≥0∞} {w : X → 𝕜}
    (hw : Measurable w) {f : X → X} (hf : Measurable f) (hc : LpBoundednessCondition μ p w f)
    {N : Set X} (hN : MeasurableSet N) (hN0 : μ N = 0) : ∀ᵐ x ∂μ, f x ∈ N → w x = 0 := by
  obtain ⟨c, _, hbound⟩ := lpBoundednessCondition_iff.mp hc
  have h0 : ∫⁻ x in f ⁻¹' N, ‖w x‖ₑ ^ p.toReal ∂μ = 0 := le_antisymm ((hbound (f ⁻¹' N)
    (hf hN)).trans_eq (by rw [measure_mono_null (Set.image_preimage_subset f N) hN0, mul_zero]))
    bot_le
  have hae : ∀ᵐ x ∂(μ.restrict (f ⁻¹' N)), ‖w x‖ₑ ^ p.toReal = 0 :=
    (lintegral_eq_zero_iff (hw.eNorm.pow_const p.toReal)).mp h0
  rw [ae_restrict_iff' (hf hN)] at hae
  filter_upwards [hae] with x hx hfx
  rcases ENNReal.rpow_eq_zero_iff.mp (hx hfx) with ⟨hw0, _⟩ | ⟨htop, _⟩
  · exact eNorm_eq_zero.mp hw0
  · exact absurd htop eNorm_ne_top

private lemma weightedComp_ae_congr {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {w : X → 𝕜} (hw : Measurable w) {f : X → X} (hf : Measurable f)
    (hc : LpBoundednessCondition μ p w f) {φ₁ φ₂ : X → 𝕜} (hφ : φ₁ =ᵐ[μ] φ₂) :
    (fun x : X ↦ φ₁ (f x) * w x) =ᵐ[μ] fun x : X ↦ φ₂ (f x) * w x := by
  filter_upwards [weightedComp_ae_eq_zero_of_null hw hf hc
    (measurableSet_toMeasurable μ {y | φ₁ y ≠ φ₂ y})
    (by rw [measure_toMeasurable]; exact ae_iff.mp hφ)] with x hx
  by_cases hfx : f x ∈ toMeasurable μ {y : X | φ₁ y ≠ φ₂ y}
  · simp [hx hfx]
  · rw [show φ₁ (f x) = φ₂ (f x) from by_contra fun hne ↦ hfx (subset_toMeasurable μ _ hne)]

private lemma eLpNorm_weightedComp_le_of_bound {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜}
    (hw : Measurable w) {f : X → X} (hf : Measurable f) {c : ℝ} (hc0 : 0 < c)
    (hbound : ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A))
    {φ : X → 𝕜} (hφ : AEStronglyMeasurable φ μ) :
    AEStronglyMeasurable (fun x : X ↦ φ (f x) * w x) μ ∧
      eLpNorm (fun x : X ↦ φ (f x) * w x) p μ ≤
        ENNReal.ofReal (c ^ (1 / p.toReal)) * eLpNorm φ p μ := by
  have hc : LpBoundednessCondition μ p w f := lpBoundednessCondition_iff.mpr ⟨c, hc0, hbound⟩
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  let φ₀ : X → 𝕜 := hφ.mk φ
  have hφ₀_meas : Measurable φ₀ := hφ.stronglyMeasurable_mk.measurable
  have hcomp_ae := weightedComp_ae_congr hw hf hc hφ.ae_eq_mk
  have haes : AEStronglyMeasurable (fun x : X ↦ φ (f x) * w x) μ :=
    ((hφ₀_meas.comp hf).mul hw).aestronglyMeasurable.congr hcomp_ae.symm
  refine ⟨haes, ?_⟩
  have hpow_le : eLpNorm (fun x : X ↦ φ (f x) * w x) p μ ^ p.toReal ≤
      (ENNReal.ofReal (c ^ (1 / p.toReal)) * eLpNorm φ p μ) ^ p.toReal := by
    calc eLpNorm (fun x : X ↦ φ (f x) * w x) p μ ^ p.toReal
        = ∫⁻ x, ‖φ (f x) * w x‖ₑ ^ p.toReal ∂μ := eLpNorm_enorm_rpow_eq_lintegral hp_top haes
      _ = ∫⁻ x, ‖φ₀ (f x) * w x‖ₑ ^ p.toReal ∂μ :=
            lintegral_congr_ae (hcomp_ae.mono fun _ hx ↦ congrArg (‖·‖ₑ ^ p.toReal) hx)
      _ = ∫⁻ x, ‖φ₀ (f x)‖ₑ ^ p.toReal * ‖w x‖ₑ ^ p.toReal ∂μ :=
            lintegral_congr fun _ ↦ by rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
      _ ≤ ENNReal.ofReal c * ∫⁻ y, ‖φ₀ y‖ₑ ^ p.toReal ∂μ :=
            lintegral_comp_mul_w_le hw hf hbound (hφ₀_meas.eNorm.pow_const p.toReal)
      _ = ENNReal.ofReal c * ∫⁻ y, ‖φ y‖ₑ ^ p.toReal ∂μ :=
            congrArg (ENNReal.ofReal c * ·) (lintegral_congr_ae
              (hφ.ae_eq_mk.symm.mono fun _ hx ↦ congrArg (‖·‖ₑ ^ p.toReal) hx))
      _ = ENNReal.ofReal c * eLpNorm φ p μ ^ p.toReal := by
            rw [eLpNorm_enorm_rpow_eq_lintegral hp_top hφ]
      _ = (ENNReal.ofReal (c ^ (1 / p.toReal)) * eLpNorm φ p μ) ^ p.toReal := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc0.le _) hr_pos.le,
              ← Real.rpow_mul hc0.le, one_div, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
  have hpow_inv := ENNReal.rpow_le_rpow hpow_le (inv_nonneg.mpr hr_pos.le)
  rwa [ENNReal.rpow_rpow_inv hr_pos.ne', ENNReal.rpow_rpow_inv hr_pos.ne'] at hpow_inv

/-- Under `LpBoundednessCondition`, every $\varphi \in L^p(\mu)$ satisfies
$(\varphi \circ f) \cdot w \in L^p(\mu)$. -/
theorem memLp_weightedComp {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f)
    {φ : X → 𝕜} (hφ : MemLp φ p μ) : MemLp (fun x : X ↦ φ (f x) * w x) p μ := by
  obtain ⟨c, hc0, hbound⟩ := lpBoundednessCondition_iff.mp hc
  exact (eLpNorm_weightedComp_le_of_bound hp_top hw hf.measurable hc0 hbound
    hφ.aestronglyMeasurable).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)

private lemma norm_toLp_weightedComp_le {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : Measurable f) {c : ℝ} (hc0 : 0 < c)
    (hbound : ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A))
    {φ : Lp 𝕜 p μ} (hmem : MemLp (fun x : X ↦ (φ : X → 𝕜) (f x) * w x) p μ) :
    ‖hmem.toLp (fun x : X ↦ (φ : X → 𝕜) (f x) * w x)‖ ≤ c ^ (1 / p.toReal) * ‖φ‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top φ))
    (eLpNorm_weightedComp_le_of_bound hp_top hw hf hc0 hbound (Lp.aestronglyMeasurable φ)).2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc0.le _)] at htoReal

/-- The bounded linear weighted composition operator $C_{w,f} : L^p(\mu) \to_L[\mathbb{K}] L^p(\mu)$
defined by $C_{w,f}(\varphi) = (\varphi \circ f) \cdot w$. -/
noncomputable def weightedCompLpOp {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f) :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  let hc' := lpBoundednessCondition_iff.mp hc
  let mkOp (φ : Lp 𝕜 p μ) : Lp 𝕜 p μ :=
    (memLp_weightedComp hp_top hw hf hc (Lp.memLp φ)).toLp (fun x ↦ (φ : X → 𝕜) (f x) * w x)
  LinearMap.mkContinuous
    { toFun := mkOp
      map_add' := fun φ₁ φ₂ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_weightedComp hp_top hw hf hc (Lp.memLp (φ₁ + φ₂))),
          MemLp.coeFn_toLp (memLp_weightedComp hp_top hw hf hc (Lp.memLp φ₁)),
          MemLp.coeFn_toLp (memLp_weightedComp hp_top hw hf hc (Lp.memLp φ₂)),
          weightedComp_ae_congr hw hf.measurable hc (Lp.coeFn_add φ₁ φ₂),
          Lp.coeFn_add (mkOp φ₁) (mkOp φ₂)] with x hx1 hx2 hx3 hxa hxs
        change (mkOp (φ₁ + φ₂) : X → 𝕜) x = ((mkOp φ₁ + mkOp φ₂ : Lp 𝕜 p μ) : X → 𝕜) x
        rw [hxs, Pi.add_apply, hx1, hxa, Pi.add_apply, add_mul, hx2, hx3]
      map_smul' := fun r φ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (memLp_weightedComp hp_top hw hf hc (Lp.memLp (r • φ))),
          MemLp.coeFn_toLp (memLp_weightedComp hp_top hw hf hc (Lp.memLp φ)),
          weightedComp_ae_congr hw hf.measurable hc (Lp.coeFn_smul r φ),
          Lp.coeFn_smul r (mkOp φ)] with x hx1 hx2 hxs hxsm
        change (mkOp (r • φ) : X → 𝕜) x = ((RingHom.id 𝕜 r • mkOp φ : Lp 𝕜 p μ) : X → 𝕜) x
        simp only [RingHom.id_apply]
        rw [hxsm, Pi.smul_apply, smul_eq_mul, hx1, hxs, Pi.smul_apply, smul_eq_mul,
          mul_assoc, hx2] }
    ((Classical.choose hc') ^ (1 / p.toReal)) fun φ ↦
      norm_toLp_weightedComp_le hp_top hw hf.measurable (Classical.choose_spec hc').1
        (Classical.choose_spec hc').2 (memLp_weightedComp hp_top hw hf hc (Lp.memLp φ))

/-- Pointwise a.e. evaluation of `weightedCompLpOp` on an element of $L^p(\mu)$. -/
@[simp] theorem weightedCompLpOp_ae_apply {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f) (φ : Lp 𝕜 p μ) :
    (weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc φ : X → 𝕜) =ᵐ[μ]
      fun x : X ↦ (φ : X → 𝕜) (f x) * w x := by
  unfold weightedCompLpOp
  exact MemLp.coeFn_toLp (memLp_weightedComp hp_top hw hf hc (Lp.memLp φ))

/-- Pointwise a.e. evaluation of `weightedCompLpOp` on any `MemLp` representative. -/
lemma weightedCompLpOp_ae_apply_memLp {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f)
    {φ : X → 𝕜} (hφ : MemLp φ p μ) :
    (weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc (hφ.toLp φ) : X → 𝕜) =ᵐ[μ]
      fun x : X ↦ φ (f x) * w x :=
  (weightedCompLpOp_ae_apply hp_top hw hf hc (hφ.toLp φ)).trans
    (weightedComp_ae_congr hw hf.measurable hc (MemLp.coeFn_toLp hφ))

/-- Operator norm bound $\|C_{w,f}\| \le c^{1/p}$ for any constant $c > 0$ witnessing
`LpBoundednessCondition`. -/
theorem norm_weightedCompLpOp_le {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f) {c : ℝ}
    (hc0 : 0 < c) (hbound : ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A)) :
    ‖weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc‖ ≤ c ^ (1 / p.toReal) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hc0.le _) fun φ ↦ ?_
  have hmem := memLp_weightedComp hp_top hw hf hc (Lp.memLp φ)
  rw [show weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc φ = hmem.toLp _ from
    Lp.ext ((weightedCompLpOp_ae_apply hp_top hw hf hc φ).trans (MemLp.coeFn_toLp hmem).symm)]
  exact norm_toLp_weightedComp_le hp_top hw hf.measurable hc0 hbound hmem

/-- Characterization of when $\varphi \mapsto (\varphi \circ f) \cdot w$ induces a well-defined
bounded linear operator on $L^p(\mu)$ (quantifying over all $\mathcal{L}^p(\mu)$ representatives
for well-definedness on $L^p$-equivalence classes). -/
theorem exists_weightedCompLpOp_iff {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) :
    (∃ T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ, ∀ (φ : X → 𝕜) (hφ : MemLp φ p μ),
      (T (hφ.toLp φ) : X → 𝕜) =ᵐ[μ] fun x ↦ φ (f x) * w x) ↔
      LpBoundednessCondition μ p w f := by
  refine ⟨?_, fun hc ↦ ⟨weightedCompLpOp hp_top hw hf hc,
    fun φ hφ ↦ weightedCompLpOp_ae_apply_memLp hp_top hw hf hc hφ⟩⟩
  rintro ⟨T, hT⟩
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  refine lpBoundednessCondition_iff.mpr ⟨max (‖T‖ ^ p.toReal) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun A hA ↦ ?_⟩
  by_cases hFA_top : μ (f '' A) = ⊤
  · rw [hFA_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne']; exact le_top
  · have hFA_meas := hf.image hA
    let φ : X → 𝕜 := (f '' A).indicator (fun _ ↦ 1)
    have hφ : MemLp φ p μ := memLp_indicator_const p hFA_meas.nullMeasurableSet 1 (.inr hFA_top)
    have hle_op : ‖T (hφ.toLp φ)‖ₑ ^ p.toReal ≤
        ‖T‖ₑ ^ p.toReal * ‖hφ.toLp φ‖ₑ ^ p.toReal := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
      refine ENNReal.rpow_le_rpow ?_ hr_pos.le
      simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg T)] using
        ENNReal.ofReal_le_ofReal (T.le_opNorm (hφ.toLp φ))
    have hT_le : ‖T‖ₑ ^ p.toReal ≤ ENNReal.ofReal (max (‖T‖ ^ p.toReal) 1) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg T) hr_pos.le]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    calc ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ
        = ∫⁻ x in A, ‖φ (f x) * w x‖ₑ ^ p.toReal ∂μ := setLIntegral_congr_fun hA fun x hx ↦ by
            simp [φ, Set.indicator_of_mem (Set.mem_image_of_mem f hx)]
      _ ≤ ∫⁻ x, ‖(T (hφ.toLp φ) : X → 𝕜) x‖ₑ ^ p.toReal ∂μ :=
            (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr_ae
              ((hT φ hφ).mono fun x hx ↦ by dsimp only; rw [hx]))
      _ = ‖T (hφ.toLp φ)‖ₑ ^ p.toReal := (lp_norm_rpow_eq_lintegral hp_top _).symm
      _ ≤ ENNReal.ofReal (max (‖T‖ ^ p.toReal) 1) * μ (f '' A) := hle_op.trans (mul_le_mul hT_le
            (enorm_indicatorConstLp_rpow_le hFA_meas hFA_top hr_pos) bot_le bot_le)

end WeightedCompositionOp

section IteratedWeightsAndMeasures

/-- Iterated weight product $\prod_{k=0}^{n-1} w(f^k(x))$. -/
def wIterLp {X 𝕜 : Type*} [CommMonoid 𝕜] (w : X → 𝕜) (f : X → X) (n : ℕ) (x : X) : 𝕜 :=
  ∏ k ∈ Finset.range n, w (f^[k] x)

/-- Definitional equality for `wIterLp`. -/
lemma wIterLp_def {X 𝕜 : Type*} [CommMonoid 𝕜] (w : X → 𝕜) (f : X → X) (n : ℕ) :
    wIterLp w f n = fun x ↦ ∏ k ∈ Finset.range n, w (f^[k] x) := by unfold wIterLp; rfl

/-- At `n = 0`, `wIterLp` equals `1`. -/
@[simp] lemma wIterLp_zero {X 𝕜 : Type*} [CommMonoid 𝕜] (w : X → 𝕜) (f : X → X) (x : X) :
    wIterLp w f 0 x = 1 := by rw [wIterLp_def]; exact Finset.prod_range_zero _

/-- At `n = 1`, `wIterLp` equals `w`. -/
lemma wIterLp_one {X 𝕜 : Type*} [CommMonoid 𝕜] (w : X → 𝕜) (f : X → X) (x : X) :
    wIterLp w f 1 x = w x := by rw [wIterLp_def]; simp

/-- Step recurrence `wIterLp w f (n + 1) x = wIterLp w f n x * w (f^[n] x)`. -/
@[simp] lemma wIterLp_succ {X 𝕜 : Type*} [CommMonoid 𝕜] (w : X → 𝕜) (f : X → X) (n : ℕ) (x : X) :
    wIterLp w f (n + 1) x = wIterLp w f n x * w (f^[n] x) := by
  rw [wIterLp_def, wIterLp_def]; exact Finset.prod_range_succ _ n

/-- Shift recurrence `wIterLp w f (n + 1) x = wIterLp w f n (f x) * w x`. -/
lemma wIterLp_succ' {X 𝕜 : Type*} [CommMonoid 𝕜] (w : X → 𝕜) (f : X → X) (n : ℕ) (x : X) :
    wIterLp w f (n + 1) x = wIterLp w f n (f x) * w x := by
  rw [wIterLp_def, wIterLp_def]; dsimp only
  rw [Finset.prod_range_succ', Function.iterate_zero, id_eq]
  simp_rw [Function.iterate_succ_apply]

/-- Iterated weight for the constant weight `1`. -/
@[simp] lemma wIterLp_const_one {X 𝕜 : Type*} [CommMonoid 𝕜] (f : X → X) (n : ℕ) (x : X) :
    wIterLp (fun _ : X ↦ (1 : 𝕜)) f n x = 1 := by rw [wIterLp_def]; simp

/-- Measurability of `wIterLp w f n`. -/
lemma measurable_wIterLp {X 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace 𝕜] [CommMonoid 𝕜]
    [MeasurableMul₂ 𝕜] {w : X → 𝕜} (hw : Measurable w) {f : X → X} (hf : Measurable f)
    (n : ℕ) : Measurable (wIterLp w f n) := by
  induction n with
  | zero =>
      rw [show wIterLp w f 0 = fun _ ↦ (1 : 𝕜) from funext (wIterLp_zero w f)]
      exact measurable_const
  | succ n ih =>
      rw [show wIterLp w f (n + 1) = fun x ↦ wIterLp w f n x * w (f^[n] x) from
        funext (wIterLp_succ w f n)]
      exact ih.mul (hw.comp (hf.iterate n))

/-- The $n$-th weighted measure $\mu_n(A) := \int_A |w_n|^p \, d\mu$ associated to $\mu$, $w$,
and $f$. -/
noncomputable def weightedMeasure {X 𝕜 : Type*} [MeasurableSpace X] [NormedCommRing 𝕜]
    (μ : Measure X) (p : ℝ≥0∞) (w : X → 𝕜) (f : X → X) (n : ℕ) : Measure X :=
  μ.withDensity (fun x ↦ ‖wIterLp w f n x‖ₑ ^ p.toReal)

/-- Definitional equality for `weightedMeasure`. -/
lemma weightedMeasure_def {X 𝕜 : Type*} [MeasurableSpace X] [NormedCommRing 𝕜]
    (μ : Measure X) (p : ℝ≥0∞) (w : X → 𝕜) (f : X → X) (n : ℕ) :
    weightedMeasure μ p w f n = μ.withDensity (fun x ↦ ‖wIterLp w f n x‖ₑ ^ p.toReal) := by
  unfold weightedMeasure; rfl

/-- Evaluation of `weightedMeasure` on a measurable set $A$. -/
@[simp] theorem weightedMeasure_apply {X 𝕜 : Type*} [MeasurableSpace X] [NormedCommRing 𝕜]
    (μ : Measure X) (p : ℝ≥0∞) (w : X → 𝕜) (f : X → X) (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) :
    weightedMeasure μ p w f n A = ∫⁻ x in A, ‖wIterLp w f n x‖ₑ ^ p.toReal ∂μ := by
  rw [weightedMeasure_def, withDensity_apply _ hA]

/-- At `n = 0`, `weightedMeasure μ p w f 0 = μ`. -/
@[simp] theorem weightedMeasure_zero {X 𝕜 : Type*} [MeasurableSpace X] [NormedCommRing 𝕜]
    [NormOneClass 𝕜] (μ : Measure X) (p : ℝ≥0∞) (w : X → 𝕜) (f : X → X) :
    weightedMeasure μ p w f 0 = μ := by
  rw [weightedMeasure_def]; simp [wIterLp_zero]

/-- For the constant weight `1`, `weightedMeasure` coincides with `μ`. -/
@[simp] theorem weightedMeasure_const_one {X 𝕜 : Type*} [MeasurableSpace X] [NormedCommRing 𝕜]
    [NormOneClass 𝕜] (μ : Measure X) (p : ℝ≥0∞) (f : X → X) (n : ℕ) :
    weightedMeasure μ p (fun _ : X ↦ (1 : 𝕜)) f n = μ := by
  rw [weightedMeasure_def]; simp [wIterLp_const_one]

/-- Pointwise a.e. formula for iterates of `weightedCompLpOp` on any `MemLp` representative. -/
theorem weightedCompLpOp_pow_ae_apply_memLp {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f)
    (n : ℕ) {φ : X → 𝕜} (hφ : MemLp φ p μ) :
    (((weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc ^ n) (hφ.toLp φ) : Lp 𝕜 p μ) :
        X → 𝕜) =ᵐ[μ] fun x : X ↦ wIterLp w f n x * φ (f^[n] x) := by
  let T := weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc
  induction n with
  | zero => filter_upwards [MemLp.coeFn_toLp hφ] with x hx; simp [hx]
  | succ n ih =>
      filter_upwards [weightedCompLpOp_ae_apply hp_top hw hf hc ((T ^ n) (hφ.toLp φ)),
        weightedComp_ae_congr hw hf.measurable hc ih] with x hx1 hx2
      rw [show (T ^ (n + 1)) (hφ.toLp φ) = T ((T ^ n) (hφ.toLp φ)) from
        by rw [pow_succ', mul_apply_eq_comp], hx1, hx2, wIterLp_succ', Function.iterate_succ_apply]
      ring

/-- Pointwise a.e. formula for iterates of `weightedCompLpOp`. -/
theorem weightedCompLpOp_pow_ae_apply {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f)
    (n : ℕ) (φ : Lp 𝕜 p μ) :
    (((weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc ^ n) φ : Lp 𝕜 p μ) : X → 𝕜) =ᵐ[μ]
      fun x : X ↦ wIterLp w f n x * (φ : X → 𝕜) (f^[n] x) := by
  simpa only [Lp.toLp_coeFn] using
    weightedCompLpOp_pow_ae_apply_memLp hp_top hw hf hc n (Lp.memLp φ)

/-- Exact relation between `‖(C_{w,f})^n (χ_B)‖_p^p` and `μ_n(f^{-n}(B))`. -/
theorem enorm_weightedCompLpOp_pow_indicator_rpow {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f)
    (n : ℕ) {B : Set X} (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤) :
    ‖(weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc ^ n)
        (indicatorConstLp p hB hBfin (1 : 𝕜))‖ₑ ^ p.toReal =
      weightedMeasure μ p w f n (f^[n] ⁻¹' B) := by
  let ψ : X → 𝕜 := B.indicator (fun _ ↦ 1)
  have hψ : MemLp ψ p μ := memLp_indicator_const p hB.nullMeasurableSet 1 (.inr hBfin)
  have hpre : MeasurableSet (f^[n] ⁻¹' B) := (hf.measurable.iterate n) hB
  rw [show indicatorConstLp p hB hBfin (1 : 𝕜) = hψ.toLp ψ from rfl,
    lp_norm_rpow_eq_lintegral hp_top, weightedMeasure_apply _ _ _ _ _ hpre,
    ← lintegral_indicator hpre]
  refine lintegral_congr_ae ((weightedCompLpOp_pow_ae_apply_memLp hp_top hw hf hc n hψ).mono
    fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx]
  by_cases hxB : f^[n] x ∈ B <;>
    simp [ψ, show x ∈ f^[n] ⁻¹' B ↔ f^[n] x ∈ B from Iff.rfl, hxB, hp_toReal_pos hp_top]

/-- Upper bound $\mu_n(A) \le c^n \mu(f^n(A))$ for all measurable sets $A$ and $n \ge 1$. -/
theorem lemmaC {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w) {f : X → X}
    (hf : IsBimeasurable f) {c : ℝ} (hc0 : 0 < c)
    (hbound : ∀ A : Set X, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ p.toReal ∂μ ≤ ENNReal.ofReal c * μ (f '' A))
    {A : Set X} (hA : MeasurableSet A) (n : ℕ) (hn : 1 ≤ n) :
    weightedMeasure μ p w f n A ≤ (ENNReal.ofReal c) ^ n * μ (f^[n] '' A) := by
  rcases n with _ | m; · exact absurd hn (by omega)
  by_cases htop : μ (f^[m + 1] '' A) = ⊤
  · rw [htop, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hc0).ne')]; exact le_top
  have hc : LpBoundednessCondition μ p w f := lpBoundednessCondition_iff.mpr ⟨c, hc0, hbound⟩
  let T := weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  have hFA_meas := (hf.iterate (m + 1)).image hA
  let g := indicatorConstLp p hFA_meas htop (1 : 𝕜)
  have hT_pow_norm (k : ℕ) : ‖T ^ k‖ ≤ ‖T‖ ^ k := by
    induction k with
    | zero => rw [pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    | succ j ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ih
          (norm_nonneg T))
  have hTn_le : ‖(T ^ (m + 1)) g‖ₑ ≤ ‖T‖ₑ ^ (m + 1) * ‖g‖ₑ := by
    simpa only [← ofReal_norm, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg T) _),
      ENNReal.ofReal_pow (norm_nonneg T)] using ENNReal.ofReal_le_ofReal
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hT_pow_norm (m + 1)) (norm_nonneg g)))
  have hpow_le : ‖(T ^ (m + 1)) g‖ₑ ^ p.toReal ≤
      (‖T‖ₑ ^ p.toReal) ^ (m + 1) * (‖g‖ₑ ^ p.toReal) := by
    have h1 := ENNReal.rpow_le_rpow hTn_le hr_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le] at h1
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm ((m + 1 : ℕ) : ℝ)] using h1
  have hT_pow : ‖T‖ₑ ^ p.toReal ≤ ENNReal.ofReal c := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg T) hr_pos.le]
    have h2 := Real.rpow_le_rpow (norm_nonneg T)
      (norm_weightedCompLpOp_le hp_top hw hf hc hc0 hbound) hr_pos.le
    rw [← Real.rpow_mul hc0.le, one_div, inv_mul_cancel₀ hr_pos.ne', Real.rpow_one] at h2
    exact ENNReal.ofReal_le_ofReal h2
  calc weightedMeasure μ p w f (m + 1) A
      ≤ ‖(T ^ (m + 1)) g‖ₑ ^ p.toReal := by
          rw [enorm_weightedCompLpOp_pow_indicator_rpow hp_top hw hf hc (m + 1) hFA_meas htop]
          exact measure_mono (Set.subset_preimage_image (f^[m + 1]) A)
    _ ≤ (ENNReal.ofReal c) ^ (m + 1) * μ (f^[m + 1] '' A) := hpow_le.trans
          (mul_le_mul (pow_le_pow_left' hT_pow (m + 1))
            (enorm_indicatorConstLp_rpow_le hFA_meas htop hr_pos) bot_le bot_le)

end IteratedWeightsAndMeasures

section LiYorkeCharacterization

private lemma exists_zpow_le_lt {r : ℝ} (hr : 0 < r) :
    ∃ i : ℤ, (2 : ℝ) ^ (i - 1) ≤ r ∧ r < (2 : ℝ) ^ i := by
  let k : ℤ := ⌊Real.logb 2 r⌋
  have hlog : (2 : ℝ) ^ Real.logb 2 r = r := Real.rpow_logb (by norm_num) (by norm_num) hr
  refine ⟨k + 1, ?_, ?_⟩
  · have h :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.floor_le (Real.logb 2 r))
    simpa [← Real.rpow_intCast, show ((k + 1 - 1 : ℤ) : ℝ) = (k : ℝ) by push_cast; ring, hlog]
      using h
  · have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (Int.lt_floor_add_one (Real.logb 2 r))
    simpa [← Real.rpow_intCast, show ((k + 1 : ℤ) : ℝ) = k + 1 by push_cast; rfl, hlog] using h

/-- Characterization of Li--Yorke chaos for weighted composition operators $C_{w,f}$ on
$L^p(\mu)$. -/
theorem mainLY {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [hp1 : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w) {f : X → X}
    (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f) :
    IsLiYorkeChaotic (weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc) ↔
      ∃ (ι : Type) (_ : Nonempty ι) (_ : Countable ι) (B : ι → Set X),
        (∀ i : ι, MeasurableSet (B i) ∧ 0 < μ (B i) ∧ μ (B i) < ⊤) ∧
        (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
          ∀ i : ι, Tendsto (fun j : ℕ ↦ weightedMeasure μ p w f (n j) (f^[n j] ⁻¹' B i))
            atTop (nhds 0)) ∧
        ⨆ (i : ι) (n : ℕ), weightedMeasure μ p w f (n + 1) (f^[n + 1] ⁻¹' B i) / μ (B i) = ⊤ := by
  let T := weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.out).ne'
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  constructor
  · intro hchaos
    have : IsFrechetSpace 𝕜 (Lp 𝕜 p μ) := IsFrechetSpace.of_normed
    obtain ⟨ψ, hψ_irr⟩ := (isLiYorkeChaotic_iff_exists_isIrregularVector T).mp hchaos
    let B : ℤ → Set X := fun i ↦
      {x : X | (2 : ℝ) ^ (i - 1) ≤ ‖(ψ : X → 𝕜) x‖ ∧ ‖(ψ : X → 𝕜) x‖ < (2 : ℝ) ^ i}
    have hψ_meas : Measurable (ψ : X → 𝕜) := (Lp.stronglyMeasurable ψ).measurable
    have hB_meas (i : ℤ) : MeasurableSet (B i) :=
      (measurableSet_le measurable_const hψ_meas.norm).inter
        (measurableSet_lt hψ_meas.norm measurable_const)
    have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (i : ℤ) ≤ j - 1 := by omega
        exact not_le_of_gt (hi.2.trans_le (zpow_le_zpow_right₀ (by norm_num) hle)) hj.1
      · have hle : (j : ℤ) ≤ i - 1 := by omega
        exact not_le_of_gt (hj.2.trans_le (zpow_le_zpow_right₀ (by norm_num) hle)) hi.1
    have hB_union : (⋃ i : ℤ, B i) = {x : X | 0 < ‖(ψ : X → 𝕜) x‖} := by
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hi, _⟩ ↦ lt_of_lt_of_le (zpow_pos (by norm_num) _) hi, exists_zpow_le_lt⟩
    have hψ_sum : ∑' i : ℤ, ∫⁻ x in B i, ‖(ψ : X → 𝕜) x‖ₑ ^ p.toReal ∂μ = ‖ψ‖ₑ ^ p.toReal := by
      rw [← lintegral_iUnion hB_meas hB_disj, hB_union, lp_norm_rpow_eq_lintegral hp_top ψ,
        ← lintegral_indicator (measurableSet_lt measurable_const hψ_meas.norm)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : 0 < ‖(ψ : X → 𝕜) x‖
      · rw [Set.indicator_of_mem hx]
      · have h0 : (ψ : X → 𝕜) x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hx) (norm_nonneg _))
        rw [Set.indicator_of_notMem hx, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hr_pos]
    let ι : Type := {i : ℤ // 0 < μ (B i)}
    have hι_ne : Nonempty ι := by
      by_contra hno
      have hsum0 : ‖ψ‖ₑ ^ p.toReal = 0 := by
        rw [← hψ_sum, tsum_eq_zero_iff]
        exact fun i ↦ setLIntegral_measure_zero _ _
          (by_contra fun h ↦ hno ⟨⟨i, pos_iff_ne_zero.mpr h⟩⟩)
      rcases ENNReal.rpow_eq_zero_iff.mp hsum0 with ⟨h0, _⟩ | ⟨htop, _⟩
      · exact hψ_irr.ne_zero (eNorm_eq_zero.mp h0)
      · exact eNorm_ne_top htop
    have hc_pos (i : ℤ) : 0 < ENNReal.ofReal ((2 : ℝ) ^ (i - 1)) ^ p.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num) _)) ENNReal.ofReal_ne_top
    have hc_ne_top (i : ℤ) : ENNReal.ofReal ((2 : ℝ) ^ (i - 1)) ^ p.toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top
    have hB_prop (i : ι) : MeasurableSet (B i.1) ∧ 0 < μ (B i.1) ∧ μ (B i.1) < ⊤ := by
      refine ⟨hB_meas i.1, i.2, ?_⟩
      have hmul_le : ENNReal.ofReal ((2 : ℝ) ^ (i.1 - 1)) ^ p.toReal * μ (B i.1) ≤
          ‖ψ‖ₑ ^ p.toReal :=
        (setLIntegral_const (B i.1) _).symm ▸ (setLIntegral_mono' (hB_meas i.1) fun _ hx ↦
          ofReal_rpow_le_enorm_of_le hr_pos.le hx.1).trans
          (lp_norm_rpow_eq_lintegral hp_top ψ ▸ setLIntegral_le_lintegral _ _)
      by_contra hnot_lt
      rw [top_le_iff.mp (not_lt.mp hnot_lt), ENNReal.mul_top (hc_pos i.1).ne'] at hmul_le
      exact (ENNReal.rpow_lt_top_of_nonneg hr_pos.le eNorm_ne_top).ne (top_le_iff.mp hmul_le)
    obtain ⟨m, hm_mono, hm_lim⟩ := mem_nullOrbitSet_iff.mp hψ_irr.1
    let n : ℕ → ℕ := fun j ↦ m (j + 1)
    have hn_mono : StrictMono n := fun _ _ h ↦ hm_mono (by omega)
    have hn_pos (j : ℕ) : 1 ≤ n j :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hm_mono (Nat.zero_lt_succ j)))
    have hn_lim_meas (i : ι) :
        Tendsto (fun j : ℕ ↦ weightedMeasure μ p w f (n j) (f^[n j] ⁻¹' B i.1)) atTop (nhds 0) := by
      let c_i := ENNReal.ofReal ((2 : ℝ) ^ (i.1 - 1)) ^ p.toReal
      have hle_j (j : ℕ) : weightedMeasure μ p w f (n j) (f^[n j] ⁻¹' B i.1) ≤
          c_i⁻¹ * ‖(T ^ (n j)) ψ‖ₑ ^ p.toReal := by
        have hpre := (hf.measurable.iterate (n j)) (hB_meas i.1)
        have h_mul_le : c_i * weightedMeasure μ p w f (n j) (f^[n j] ⁻¹' B i.1) ≤
            ‖(T ^ (n j)) ψ‖ₑ ^ p.toReal := by
          rw [weightedMeasure_apply _ _ _ _ _ hpre, ← lintegral_const_mul' _ _ (hc_ne_top i.1)]
          calc ∫⁻ x in f^[n j] ⁻¹' B i.1, c_i * ‖wIterLp w f (n j) x‖ₑ ^ p.toReal ∂μ
              ≤ ∫⁻ x in f^[n j] ⁻¹' B i.1,
                  ‖wIterLp w f (n j) x * (ψ : X → 𝕜) (f^[n j] x)‖ₑ ^ p.toReal ∂μ :=
                setLIntegral_mono' hpre fun x hx ↦ by
                  have h2 := ofReal_rpow_le_enorm_of_le hr_pos.le hx.1
                  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, mul_comm]; gcongr
            _ ≤ ∫⁻ x, ‖wIterLp w f (n j) x * (ψ : X → 𝕜) (f^[n j] x)‖ₑ ^ p.toReal ∂μ :=
                setLIntegral_le_lintegral _ _
            _ = ‖(T ^ (n j)) ψ‖ₑ ^ p.toReal := by
                rw [lp_norm_rpow_eq_lintegral hp_top]
                exact lintegral_congr_ae ((weightedCompLpOp_pow_ae_apply hp_top hw hf hc (n j)
                  ψ).symm.mono fun _ hx ↦ congrArg (‖·‖ₑ ^ p.toReal) hx)
        calc weightedMeasure μ p w f (n j) (f^[n j] ⁻¹' B i.1)
            = c_i⁻¹ * (c_i * weightedMeasure μ p w f (n j) (f^[n j] ⁻¹' B i.1)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (hc_pos i.1).ne' (hc_ne_top i.1), one_mul]
          _ ≤ c_i⁻¹ * ‖(T ^ (n j)) ψ‖ₑ ^ p.toReal := mul_le_mul_right h_mul_le _
      have h_rhs : Tendsto (fun j : ℕ ↦ c_i⁻¹ * ‖(T ^ (n j)) ψ‖ₑ ^ p.toReal) atTop (nhds 0) := by
        simpa [mul_zero] using ENNReal.Tendsto.const_mul
          ((tendsto_zero_iff_enorm_rpow hr_pos).mp (hm_lim.comp (tendsto_add_atTop_nat 1)))
          (Or.inr (ENNReal.inv_ne_top.mpr (hc_pos i.1).ne'))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
        (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall hle_j)
    have hsup_top :
        ⨆ (i : ι) (k : ℕ), weightedMeasure μ p w f (k + 1) (f^[k + 1] ⁻¹' B i.1) / μ (B i.1) =
          ⊤ := by
      by_contra hne_top
      let β := ⨆ (i : ι) (k : ℕ),
        weightedMeasure μ p w f (k + 1) (f^[k + 1] ⁻¹' B i.1) / μ (B i.1)
      have hβ_lt : β < ⊤ := lt_top_iff_ne_top.mpr hne_top
      obtain ⟨c, hc0, hbound⟩ := lpBoundednessCondition_iff.mp hc
      have h_all (i : ℤ) (k : ℕ) :
          weightedMeasure μ p w f (k + 1) (f^[k + 1] ⁻¹' B i) ≤ β * μ (B i) := by
        by_cases hpos : 0 < μ (B i)
        · exact (ENNReal.div_le_iff_le_mul (Or.inl hpos.ne')
            (Or.inl (hB_prop ⟨i, hpos⟩).2.2.ne)).mp
            (le_iSup_of_le ⟨i, hpos⟩ (le_iSup_of_le k le_rfl))
        · have hC := lemmaC hp_top hw hf hc0 hbound ((hf.measurable.iterate (k + 1)) (hB_meas i))
            (k + 1) (Nat.succ_pos k)
          rw [measure_mono_null (Set.image_preimage_subset _ _) (nonpos_iff_eq_zero.mp
            (not_lt.mp hpos)), mul_zero] at hC
          exact hC.trans bot_le
      have h_orbit_bound (k : ℕ) :
          ‖(T ^ (k + 1)) ψ‖ₑ ^ p.toReal ≤ (2 : ℝ≥0∞) ^ p.toReal * β * ‖ψ‖ₑ ^ p.toReal := by
        let m := k + 1
        have hmeas_m (i : ℤ) : MeasurableSet (f^[m] ⁻¹' B i) :=
          (hf.measurable.iterate m) (hB_meas i)
        have hunion_m : (⋃ i : ℤ, f^[m] ⁻¹' B i) = {x : X | 0 < ‖(ψ : X → 𝕜) (f^[m] x)‖} := by
          ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
          exact ⟨fun ⟨i, hi, _⟩ ↦ lt_of_lt_of_le (zpow_pos (by norm_num) _) hi, exists_zpow_le_lt⟩
        calc ‖(T ^ m) ψ‖ₑ ^ p.toReal
            = ∫⁻ x, ‖wIterLp w f m x * (ψ : X → 𝕜) (f^[m] x)‖ₑ ^ p.toReal ∂μ := by
                rw [lp_norm_rpow_eq_lintegral hp_top]
                exact lintegral_congr_ae ((weightedCompLpOp_pow_ae_apply hp_top hw hf hc m ψ).mono
                  fun _ hx ↦ congrArg (‖·‖ₑ ^ p.toReal) hx)
          _ = ∫⁻ x in (⋃ i : ℤ, f^[m] ⁻¹' B i),
                ‖wIterLp w f m x * (ψ : X → 𝕜) (f^[m] x)‖ₑ ^ p.toReal ∂μ := by
                have hS : MeasurableSet {x : X | 0 < ‖(ψ : X → 𝕜) (f^[m] x)‖} :=
                  measurableSet_lt measurable_const (hψ_meas.comp (hf.measurable.iterate m)).norm
                rw [hunion_m, ← lintegral_indicator hS]
                refine lintegral_congr fun x ↦ ?_
                by_cases hx : 0 < ‖(ψ : X → 𝕜) (f^[m] x)‖
                · rw [Set.indicator_of_mem hx]
                · have h0 : (ψ : X → 𝕜) (f^[m] x) = 0 :=
                    norm_eq_zero.mp (le_antisymm (not_lt.mp hx) (norm_nonneg _))
                  rw [Set.indicator_of_notMem hx, h0, mul_zero, eNorm_zero,
                    ENNReal.zero_rpow_of_pos hr_pos]
          _ = ∑' i : ℤ, ∫⁻ x in f^[m] ⁻¹' B i,
                ‖wIterLp w f m x * (ψ : X → 𝕜) (f^[m] x)‖ₑ ^ p.toReal ∂μ :=
                lintegral_iUnion hmeas_m (fun _ _ hij ↦ (hB_disj hij).preimage _) _
          _ ≤ ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ i) ^ p.toReal *
                weightedMeasure μ p w f m (f^[m] ⁻¹' B i) := tsum_le_tsum fun i ↦ by
                  rw [weightedMeasure_apply _ _ _ _ _ (hmeas_m i), ← lintegral_const_mul' _ _
                    (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)]
                  refine setLIntegral_mono' (hmeas_m i) fun x hx ↦ ?_
                  have hle2 := enorm_rpow_le_of_norm_le hr_pos.le hx.2.le
                  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, mul_comm]; gcongr
          _ ≤ ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ i) ^ p.toReal * (β * μ (B i)) :=
                tsum_le_tsum fun i ↦ mul_le_mul_right (h_all i k) _
          _ = (2 : ℝ≥0∞) ^ p.toReal * β *
                ∑' i : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (i - 1)) ^ p.toReal * μ (B i) := by
                rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun i ↦ ?_
                rw [show (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ (i - 1) by
                  rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring,
                  ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
                  ENNReal.ofReal_ofNat]; ring
          _ ≤ (2 : ℝ≥0∞) ^ p.toReal * β * ‖ψ‖ₑ ^ p.toReal := mul_le_mul_right
                ((tsum_le_tsum fun i ↦ (setLIntegral_const (B i) _).symm ▸
                  setLIntegral_mono' (hB_meas i) fun _ hx ↦
                    ofReal_rpow_le_enorm_of_le hr_pos.le hx.1).trans_eq hψ_sum) _
      let M_enn : ℝ≥0∞ := max ((2 : ℝ≥0∞) ^ p.toReal * β * ‖ψ‖ₑ ^ p.toReal) (‖ψ‖ₑ ^ p.toReal)
      have hM_lt : M_enn < ⊤ := max_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hr_pos.le (by simp)) hβ_lt)
        (ENNReal.rpow_lt_top_of_nonneg hr_pos.le eNorm_ne_top))
        (ENNReal.rpow_lt_top_of_nonneg hr_pos.le eNorm_ne_top)
      apply ((isIrregularVector_iff_norm T ψ).mp hψ_irr).2
      refine ⟨(M_enn ^ (1 / p.toReal)).toReal, ?_⟩; rintro _ ⟨j, rfl⟩
      have hj_le : ‖(T ^ j) ψ‖ₑ ^ p.toReal ≤ M_enn := by
        cases j with
        | zero => simp only [pow_zero, one_apply_eq_self]; exact le_max_right _ _
        | succ k => exact (h_orbit_bound k).trans (le_max_left _ _)
      have hj_rpow := ENNReal.rpow_le_rpow hj_le (inv_nonneg.mpr hr_pos.le)
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one,
        ← ofReal_norm] at hj_rpow
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), one_div] using ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hr_pos.le) hM_lt.ne) hj_rpow
    exact ⟨ι, hι_ne, inferInstance, fun i ↦ B i.1, hB_prop, ⟨n, hn_mono, hn_pos, hn_lim_meas⟩,
      hsup_top⟩
  · rintro ⟨ι, _, _, B, hB_prop, ⟨n, hn_mono, _, hn_lim⟩, hsup⟩
    let g : ι → Lp 𝕜 p μ := fun i ↦ indicatorConstLp p (hB_prop i).1 (hB_prop i).2.2.ne (1 : 𝕜)
    let S₀ : Submodule 𝕜 (Lp 𝕜 p μ) := Submodule.span 𝕜 (Set.range g)
    let Y : Submodule 𝕜 (Lp 𝕜 p μ) := S₀.topologicalClosure
    have : IsFrechetSpace 𝕜 (Lp 𝕜 p μ) := IsFrechetSpace.of_normed
    have : IsFrechetSpace 𝕜 Y := IsFrechetSpace.submodule_of_isClosed S₀.isClosed_topologicalClosure
    have : BaireSpace Y := IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := Y)
    have : Nonempty Y := ⟨0⟩
    let F : ℕ → Y →L[𝕜] Lp 𝕜 p μ := fun m ↦ (T ^ m).comp Y.subtypeL
    have hS₀_null : ∀ y ∈ S₀, Tendsto (fun j : ℕ ↦ (T ^ (n j)) y) atTop (nhds 0) := fun y hy ↦ by
      refine Submodule.span_induction ?_ (by simpa only [map_zero] using tendsto_const_nhds)
        (fun _ _ _ _ ha hb ↦ by simpa only [map_add, add_zero] using ha.add hb)
        (fun r _ _ ha ↦ by simpa only [map_smul, smul_zero] using ha.const_smul r) hy
      rintro _ ⟨i, rfl⟩; rw [tendsto_zero_iff_enorm_rpow hr_pos]
      exact (hn_lim i).congr fun j ↦ (enorm_weightedCompLpOp_pow_indicator_rpow hp_top hw hf hc
        (n j) (hB_prop i).1 (hB_prop i).2.2.ne).symm
    have hdense_null : Dense
        {y : Y | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k : ℕ ↦ F (φ k) y) atTop (nhds 0)} := by
      have hdense_pre : Dense (Subtype.val ⁻¹' (S₀ : Set (Lp 𝕜 p μ)) : Set Y) := by
        rw [dense_iff_closure_eq]; ext ⟨y, hy⟩
        simp only [Set.mem_univ, iff_true, mem_closure_iff_nhds]; intro V hV
        rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hV
        obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.mp hV
        obtain ⟨z, hzW, hzS₀⟩ := mem_closure_iff_nhds.mp (hy : y ∈ closure (S₀ : Set _)) W hW
        exact ⟨⟨z, S₀.le_topologicalClosure hzS₀⟩, hWV hzW, hzS₀⟩
      exact hdense_pre.mono fun y hy ↦ ⟨n, hn_mono, hS₀_null y.1 hy⟩
    have hres_null := residual_setOf_tendsto_subseq_zero (fun m ↦ (F m).continuous) hdense_null
    have hunb : ∀ C : ℝ, ∃ m : ℕ, ∃ y : Y, ‖y‖ ≤ 1 ∧ C < ‖F m y‖ := fun C ↦ by
      let M : ℝ := max C 0
      obtain ⟨i, hi_sup⟩ := lt_iSup_iff.mp (hsup ▸ (ENNReal.ofReal_lt_top :
        ENNReal.ofReal (M ^ p.toReal) < ⊤))
      obtain ⟨m, hm_lt⟩ := lt_iSup_iff.mp hi_sup
      have hBi_pos : 0 < μ.real (B i) := ENNReal.toReal_pos (hB_prop i).2.1.ne' (hB_prop i).2.2.ne
      let r : ℝ := μ.real (B i) ^ (-(1 / p.toReal))
      let yLp : Lp 𝕜 p μ := (r : 𝕜) • g i
      have hy_mem : yLp ∈ Y :=
        S₀.le_topologicalClosure (S₀.smul_mem (r : 𝕜) (Submodule.subset_span ⟨i, rfl⟩))
      have hy_norm : ‖(⟨yLp, hy_mem⟩ : Y)‖ ≤ 1 := by
        change ‖yLp‖ ≤ 1; dsimp only [yLp, r]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          norm_indicatorConstLp hp0 hp_top, norm_one, one_mul, Real.rpow_neg hBi_pos.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hBi_pos _).ne']
      refine ⟨m + 1, ⟨yLp, hy_mem⟩, hy_norm, (le_max_left C 0).trans_lt ?_⟩
      have hF_enorm : ‖F (m + 1) ⟨yLp, hy_mem⟩‖ₑ ^ p.toReal =
          weightedMeasure μ p w f (m + 1) (f^[m + 1] ⁻¹' B i) / μ (B i) := by
        rw [show F (m + 1) ⟨yLp, hy_mem⟩ = (r : 𝕜) • (T ^ (m + 1)) (g i) by simp [F, yLp],
          eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
          enorm_weightedCompLpOp_pow_indicator_rpow hp_top hw hf hc (m + 1) (hB_prop i).1
            (hB_prop i).2.2.ne, div_eq_mul_inv, mul_comm]
        congr 1; dsimp only [r]
        rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le, ← Real.rpow_mul hBi_pos.le,
          one_div, neg_mul, inv_mul_cancel₀ hr_pos.ne', Real.rpow_neg_one,
          ENNReal.ofReal_inv_of_pos hBi_pos, Measure.real_def,
          ENNReal.ofReal_toReal (hB_prop i).2.2.ne]
      by_contra! hle
      have hle_e : ‖F (m + 1) ⟨yLp, hy_mem⟩‖ₑ ^ p.toReal ≤ ENNReal.ofReal (M ^ p.toReal) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hle hr_pos.le)
      exact not_lt_of_ge (hF_enorm ▸ hle_e) hm_lt
    obtain ⟨y, hy_null, hy_unb⟩ := (dense_of_mem_residual
      (Filter.inter_mem hres_null (residual_setOf_not_bddAbove_of_unbounded F hunb))).nonempty
    exact ((isIrregularVector_iff_norm T (y : Lp 𝕜 p μ)).mpr ⟨hy_null, hy_unb⟩).isLiYorkeChaotic

/-- Variant of `mainLY` replacing the common subsequence converging to $0$ by
$\liminf_{n \to \infty} \mu_n(f^{-n}(B_i)) = 0$ for each $i \in I$. -/
theorem mainLY_iff_liminf {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {w : X → 𝕜} (hw : Measurable w)
    {f : X → X} (hf : IsBimeasurable f) (hc : LpBoundednessCondition μ p w f) :
    IsLiYorkeChaotic (weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc) ↔
      ∃ (ι : Type) (_ : Nonempty ι) (_ : Countable ι) (B : ι → Set X),
        (∀ i : ι, MeasurableSet (B i) ∧ 0 < μ (B i) ∧ μ (B i) < ⊤) ∧
        (∀ i : ι, Filter.liminf
          (fun n : ℕ ↦ weightedMeasure μ p w f (n + 1) (f^[n + 1] ⁻¹' B i)) atTop = 0) ∧
        ⨆ (i : ι) (n : ℕ), weightedMeasure μ p w f (n + 1) (f^[n + 1] ⁻¹' B i) / μ (B i) = ⊤ := by
  let T := weightedCompLpOp (𝕜 := 𝕜) (p := p) hp_top hw hf hc
  have hr_pos : 0 < p.toReal := hp_toReal_pos hp_top
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  constructor
  · intro hchaos
    obtain ⟨ι, hne, hcnt, B, hB_prop, ⟨n, hn_mono, hn_pos, hn_lim⟩, hsup⟩ :=
      (mainLY hp_top hw hf hc).mp hchaos
    refine ⟨ι, hne, hcnt, B, hB_prop, fun i ↦ le_antisymm ?_ bot_le, hsup⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_atTop.mpr fun N ↦ ?_)
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      ((hn_lim i).eventually (Iio_mem_nhds (by exact_mod_cast hε : (0 : ℝ≥0∞) < ε)))
    let j := max J N + 1
    refine ⟨n j - 1, ?_, ?_⟩
    · have hNj : N + 1 ≤ n j := (Nat.succ_le_succ (le_max_right J N)).trans (hn_mono.id_le j)
      omega
    · rw [Nat.sub_add_cancel (hn_pos j)]
      exact (hJ j (le_trans (le_max_left J N) (Nat.le_succ _))).le
  · rintro ⟨ι, hne, hcnt, B, hB_prop, hliminf, hsup⟩
    by_cases hall : ∀ i : ι,
        Tendsto (fun n : ℕ ↦ weightedMeasure μ p w f (n + 1) (f^[n + 1] ⁻¹' B i)) atTop (nhds 0)
    · exact (mainLY hp_top hw hf hc).mpr ⟨ι, hne, hcnt, B, hB_prop,
        ⟨fun n ↦ n + 1, fun _ _ ↦ Nat.succ_lt_succ, fun _ ↦ Nat.succ_pos _, hall⟩, hsup⟩
    · push Not at hall; obtain ⟨k, hk_not⟩ := hall
      let φ : Lp 𝕜 p μ := indicatorConstLp p (hB_prop k).1 (hB_prop k).2.2.ne (1 : 𝕜)
      have h_pow_eq (n : ℕ) : ‖(T ^ (n + 1)) φ‖ₑ ^ p.toReal =
          weightedMeasure μ p w f (n + 1) (f^[n + 1] ⁻¹' B k) :=
        enorm_weightedCompLpOp_pow_indicator_rpow hp_top hw hf hc (n + 1)
          (hB_prop k).1 (hB_prop k).2.2.ne
      refine IsSemiIrregularVector.isLiYorkeChaotic ⟨?_, fun htend ↦ hk_not
        (((tendsto_zero_iff_enorm_rpow hr_pos).mp (htend.comp (tendsto_add_atTop_nat 1))).congr
          h_pow_eq)⟩
      rw [mem_nullOrbitSet_iff_frequently]; intro V hV
      obtain ⟨δ, hδ_pos, hδV⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨g, hg_lim, hg_top⟩ := exists_seq_tendsto_liminf
        (u := fun n ↦ weightedMeasure μ p w f (n + 1) (f^[n + 1] ⁻¹' B k)) (f := atTop)
      rw [hliminf k] at hg_lim; rw [Filter.frequently_atTop]; intro N
      obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (hg_lim.eventually (Iio_mem_nhds
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hδ_pos) p.toReal))))
      obtain ⟨J₂, hJ₂⟩ := Filter.eventually_atTop.mp (hg_top.eventually (Ici_mem_atTop N))
      let J := max J₁ J₂
      refine ⟨g J + 1, le_trans (hJ₂ J (le_max_right J₁ J₂)) (Nat.le_succ _), hδV ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have he_lt : ‖(T ^ (g J + 1)) φ‖ₑ ^ p.toReal < ENNReal.ofReal ((δ / 2) ^ p.toReal) :=
        (h_pow_eq (g J)).symm ▸ hJ₁ J (le_max_left J₁ J₂)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le] at he_lt
      have hpow_lt := (ENNReal.ofReal_lt_ofReal_iff
        (Real.rpow_pos_of_pos (half_pos hδ_pos) _)).mp he_lt
      refine lt_trans ?_ (half_lt_self hδ_pos)
      by_contra! hle
      exact not_le_of_gt hpow_lt (Real.rpow_le_rpow (half_pos hδ_pos).le hle hr_pos.le)

/-- For the constant weight `1`, `LpBoundednessCondition` reduces to $\mu(A) \le c \, \mu(f(A))$. -/
theorem lpBoundednessCondition_const_one {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {f : X → X} :
    LpBoundednessCondition μ p (fun _ : X ↦ (1 : 𝕜)) f ↔
      ∃ c : ℝ, 0 < c ∧ ∀ A : Set X, MeasurableSet A → μ A ≤ ENNReal.ofReal c * μ (f '' A) := by
  rw [lpBoundednessCondition_iff]; simp only [eNorm_one, ENNReal.one_rpow, setLIntegral_one]

/-- The unweighted composition operator $C_f(\varphi) = \varphi \circ f$ on $L^p(\mu)$. -/
noncomputable def compLpOp {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {f : X → X} (hf : IsBimeasurable f)
    (hc : LpBoundednessCondition μ p (fun _ : X ↦ (1 : 𝕜)) f) :
    Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
  weightedCompLpOp hp_top measurable_const hf hc

/-- Definitional equality for `compLpOp`. -/
lemma compLpOp_def {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {f : X → X} (hf : IsBimeasurable f)
    (hc : LpBoundednessCondition μ p (fun _ : X ↦ (1 : 𝕜)) f) :
    compLpOp (𝕜 := 𝕜) (p := p) hp_top hf hc = weightedCompLpOp hp_top measurable_const hf hc := by
  unfold compLpOp; rfl

/-- Pointwise a.e. evaluation of `compLpOp`. -/
@[simp] theorem compLpOp_ae_apply {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {f : X → X} (hf : IsBimeasurable f)
    (hc : LpBoundednessCondition μ p (fun _ : X ↦ (1 : 𝕜)) f) (φ : Lp 𝕜 p μ) :
    (compLpOp (𝕜 := 𝕜) (p := p) hp_top hf hc φ : X → 𝕜) =ᵐ[μ] fun x : X ↦ (φ : X → 𝕜) (f x) := by
  rw [compLpOp_def]
  simpa only [mul_one] using weightedCompLpOp_ae_apply hp_top measurable_const hf hc φ

/-- Characterization of Li--Yorke chaos for unweighted composition operators $C_f$ on $L^p(\mu)$
(Bernardes--Darji--Pires 2020, Theorem 1.1). -/
theorem corLY1 {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {f : X → X} (hf : IsBimeasurable f)
    (hc : LpBoundednessCondition μ p (fun _ : X ↦ (1 : 𝕜)) f) :
    IsLiYorkeChaotic (compLpOp (𝕜 := 𝕜) (p := p) hp_top hf hc) ↔
      ∃ (ι : Type) (_ : Nonempty ι) (_ : Countable ι) (B : ι → Set X),
        (∀ i : ι, MeasurableSet (B i) ∧ 0 < μ (B i) ∧ μ (B i) < ⊤) ∧
        (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ j : ℕ, 1 ≤ n j) ∧
          ∀ i : ι, Tendsto (fun j : ℕ ↦ μ (f^[n j] ⁻¹' B i)) atTop (nhds 0)) ∧
        ⨆ (i : ι) (n : ℕ), μ (f^[n + 1] ⁻¹' B i) / μ (B i) = ⊤ := by
  rw [compLpOp_def]
  simpa only [weightedMeasure_const_one] using mainLY hp_top measurable_const hf hc

/-- Variant of `corLY1` using $\liminf_{n \to \infty} \mu(f^{-n}(B_i)) = 0$. -/
theorem remarkLY2 {X 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) {f : X → X} (hf : IsBimeasurable f)
    (hc : LpBoundednessCondition μ p (fun _ : X ↦ (1 : 𝕜)) f) :
    IsLiYorkeChaotic (compLpOp (𝕜 := 𝕜) (p := p) hp_top hf hc) ↔
      ∃ (ι : Type) (_ : Nonempty ι) (_ : Countable ι) (B : ι → Set X),
        (∀ i : ι, MeasurableSet (B i) ∧ 0 < μ (B i) ∧ μ (B i) < ⊤) ∧
        (∀ i : ι, Filter.liminf (fun n : ℕ ↦ μ (f^[n + 1] ⁻¹' B i)) atTop = 0) ∧
        ⨆ (i : ι) (n : ℕ), μ (f^[n + 1] ⁻¹' B i) / μ (B i) = ⊤ := by
  rw [compLpOp_def]
  simpa only [weightedMeasure_const_one] using mainLY_iff_liminf hp_top measurable_const hf hc

end LiYorkeCharacterization

section NonVacuityWitnesses

/-- Positive non-vacuity witness: the weighted shift on $L^2(\mathbb{Z}, \mathrm{count})$ with
$f(j) = j + 1$ and $w(j) = 1/2$ for $j < 0$, $w(j) = 2$ for $j \ge 0$ is Li--Yorke chaotic. -/
theorem exists_liYorkeChaotic_weightedCompLpOp :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (w : X → ℝ) (hw : Measurable w) (f : X → X) (hf : IsBimeasurable f)
      (hc : LpBoundednessCondition μ 2 w f),
      IsLiYorkeChaotic (weightedCompLpOp (𝕜 := ℝ) (p := 2) (by simp) hw hf hc) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let w : ℤ → ℝ := fun j ↦ if j < 0 then (1 / 2 : ℝ) else 2
  let f : ℤ → ℤ := (· + 1)
  have hf : IsBimeasurable f := isBimeasurable_iff.mpr ⟨by measurability, fun _ _ ↦ trivial⟩
  have hf_iter (m : ℕ) (x : ℤ) : f^[m] x = x + m := by
    induction m generalizing x with
    | zero => simp
    | succ m ih => simp only [Function.iterate_succ_apply, f, ih, Nat.cast_add, Nat.cast_one]; ring
  have hc : LpBoundednessCondition (Measure.count : Measure ℤ) 2 w f := by
    refine lpBoundednessCondition_iff.mpr ⟨4, by norm_num, fun A hA ↦ ?_⟩
    rw [Measure.count_injective_image (fun _ _ h ↦ add_right_cancel h), ENNReal.toReal_ofNat,
      show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num, ← setLIntegral_const A (4 : ℝ≥0∞)]
    refine setLIntegral_mono' hA fun x _ ↦ ?_
    have hwx : ‖w x‖ₑ ≤ 2 := by
      dsimp only [w]; rw [← ofReal_norm]; split_ifs
      · simpa only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_ofNat]
          using ENNReal.ofReal_le_ofReal (by norm_num : (1 / 2 : ℝ) ≤ 2)
      · simp
    exact (ENNReal.rpow_le_rpow hwx (by norm_num)).trans_eq
      (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num)
  refine ⟨ℤ, inferInstance, Measure.count, w, by measurability, f, hf, hc, ?_⟩
  rw [mainLY]
  let B : ℕ → Set ℤ := fun i ↦ ({(i : ℤ)} : Set ℤ)
  have hpre_eq (i m : ℕ) : f^[m] ⁻¹' B i = ({(i : ℤ) - (m : ℤ)} : Set ℤ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, B, hf_iter]; omega
  refine ⟨ℕ, inferInstance, inferInstance, B,
    fun i ↦ ⟨measurableSet_singleton _, by simp [B], by simp [B]⟩,
    ⟨fun j ↦ j + 1, fun _ _ ↦ Nat.succ_lt_succ, fun _ ↦ Nat.succ_pos _, fun i ↦ ?_⟩, ?_⟩
  · have hmeas_formula (m : ℕ) (him : i ≤ m) :
        weightedMeasure (Measure.count : Measure ℤ) 2 w f m (f^[m] ⁻¹' B i) =
          (2 : ℝ≥0∞) ^ (4 * i) * (1 / 4 : ℝ≥0∞) ^ m := by
      rw [hpre_eq i m, weightedMeasure_apply _ _ _ _ _ (measurableSet_singleton _),
        lintegral_singleton, ENNReal.toReal_ofNat, Measure.count_singleton, mul_one]
      let x₀ : ℤ := (i : ℤ) - (m : ℤ)
      have hw_prod : wIterLp w f m x₀ = (1 / 2 : ℝ) ^ (m - i) * (2 : ℝ) ^ i := by
        rw [wIterLp_def]; dsimp only
        conv_lhs => rw [← Nat.sub_add_cancel him, Finset.prod_range_add]
        have h1 : ∀ k ∈ Finset.range (m - i), w (f^[k] x₀) = 1 / 2 := fun k hk ↦ by
          rw [Finset.mem_range] at hk; rw [hf_iter]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp only [x₀]; omega) h
        have h2 : ∀ k ∈ Finset.range i, w (f^[m - i + k] x₀) = 2 := fun k hk ↦ by
          rw [Finset.mem_range] at hk; rw [hf_iter]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp only [x₀]; omega)
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range,
          Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_range]
      have hpow_eq : ((1 / 2 : ℝ) ^ (m - i) * (2 : ℝ) ^ i) ^ (2 : ℝ) =
          (2 : ℝ) ^ (4 * i) * (1 / 4 : ℝ) ^ m := by
        rw [Real.rpow_two]; simp only [one_div, inv_pow, mul_pow, ← pow_mul]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; field_simp
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hw_prod, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hpow_eq,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal 2 = 2 by norm_num,
        show ENNReal.ofReal (1 / 4) = (1 / 4 : ℝ≥0∞) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]]
    have h_prod : Tendsto (fun j : ℕ ↦ (2 : ℝ≥0∞) ^ (4 * i) * (1 / 4 : ℝ≥0∞) ^ (j + 1))
        atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul
        ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
          (tendsto_add_atTop_nat 1)) (Or.inr (ENNReal.pow_ne_top (by norm_num)))
    exact h_prod.congr' (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ici i,
      Filter.Ici_mem_atTop i, fun j (hj : i ≤ j) ↦
        (hmeas_formula (j + 1) (Nat.le_succ_of_le hj)).symm⟩)
  · refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt c.toReal (by norm_num : (1 : ℝ) < 4)
    have hcm : c < (4 : ℝ≥0∞) ^ (m + 1) := by
      rw [← ENNReal.ofReal_toReal hc.ne, ← show ENNReal.ofReal ((4 : ℝ) ^ (m + 1)) =
        (4 : ℝ≥0∞) ^ (m + 1) by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)))
    refine hcm.trans_le (le_iSup_of_le (m + 1) (le_iSup_of_le m ?_))
    rw [hpre_eq (m + 1) (m + 1), sub_self,
      weightedMeasure_apply _ _ _ _ _ (measurableSet_singleton _), lintegral_singleton]
    simp only [B, ENNReal.toReal_ofNat, Measure.count_singleton, div_one, mul_one]
    have hw_prod : wIterLp w f (m + 1) 0 = (2 : ℝ) ^ (m + 1) := by
      rw [wIterLp_def]; dsimp only
      have hterm : ∀ k ∈ Finset.range (m + 1), w (f^[k] 0) = 2 := fun k _ ↦ by
        rw [hf_iter]; simp [w]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
    rw [hw_prod, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      show ((2 : ℝ) ^ (m + 1)) ^ (2 : ℝ) = (4 : ℝ) ^ (m + 1) by
        rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]; norm_num,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- Negative non-vacuity witness: the scaling operator $\varphi \mapsto \frac{1}{2}\varphi$ on
$L^2(\mathbb{Z}, \mathrm{count})$ is not Li--Yorke chaotic. -/
theorem exists_not_liYorkeChaotic_weightedCompLpOp :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X)
      (w : X → ℝ) (hw : Measurable w) (f : X → X) (hf : IsBimeasurable f)
      (hc : LpBoundednessCondition μ 2 w f),
      ¬ IsLiYorkeChaotic (weightedCompLpOp (𝕜 := ℝ) (p := 2) (by simp) hw hf hc) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let w : ℤ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hbound : ∀ A : Set ℤ, MeasurableSet A →
      ∫⁻ x in A, ‖w x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂Measure.count ≤
        ENNReal.ofReal 1 * Measure.count (id '' A) := fun A hA ↦ by
    rw [Set.image_id, ENNReal.ofReal_one, ← setLIntegral_const A 1]
    refine setLIntegral_mono' hA fun _ _ ↦ ENNReal.rpow_le_one ?_ ENNReal.toReal_nonneg
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  have hc : LpBoundednessCondition (Measure.count : Measure ℤ) 2 w id :=
    lpBoundednessCondition_iff.mpr ⟨1, one_pos, hbound⟩
  refine ⟨ℤ, inferInstance, Measure.count, w, measurable_const, id, IsBimeasurable.id, hc, ?_⟩
  have hnorm : ‖weightedCompLpOp (𝕜 := ℝ) (p := 2) (by simp) measurable_const
      IsBimeasurable.id hc‖ ≤ 1 := by
    simpa using norm_weightedCompLpOp_le (by simp) measurable_const IsBimeasurable.id hc one_pos
      hbound
  have : IsFrechetSpace ℝ (Lp ℝ 2 (Measure.count : Measure ℤ)) := IsFrechetSpace.of_normed
  have : Uncountable ℝ := uncountable_of_rcLike ℝ
  rw [isLiYorkeChaotic_iff_exists_isIrregularVector]; rintro ⟨ψ, hψ⟩
  refine ((isIrregularVector_iff_norm _ ψ).mp hψ).2 ⟨‖ψ‖, ?_⟩; rintro _ ⟨n, rfl⟩
  induction n with
  | zero => simp
  | succ m ih =>
      dsimp only; rw [pow_succ', mul_apply_eq_comp]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans ih)

end NonVacuityWitnesses

end Papers.arxiv_2407_19091
