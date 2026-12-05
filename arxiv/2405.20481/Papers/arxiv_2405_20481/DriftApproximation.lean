module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Przybyłowicz, Michał Sobieraj, "On
   the randomized Euler scheme for SDEs with integral-form drift", arXiv:2405.20481,
   https://arxiv.org/abs/2405.20481. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.BurkholderDavisGundy
public import Papers.arxiv_2405_20481.Defs

import PaperLib.Probability.Martingale.Transform.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-!
# Monte Carlo Drift Approximation `L^p` Bounds for `arXiv:2405.20481`

Vector-valued discrete Burkholder–Davis–Gundy / Marcinkiewicz–Zygmund bounds for i.i.d. Monte
Carlo averages of integral-form drifts `a(x) = ∫ H(t, x) dμ(t)` and independent random-argument
composition bounds, corresponding to Lemma 3 (`lem_a_diff`) of Przybyłowicz and Sobieraj
(arXiv:2405.20481). All results in this module are proved under standard Lean axioms.

## Main declarations

- `monteCarloBdgConst`, `monteCarloBdgConst_def`, `monteCarloBdgConst_pos`,
  `monteCarloBdgConst_rpow`, `driftApproxConst`, `driftApproxConst_def`,
  `driftApproxConst_nonneg`.
- `integral_rpow_norm_iid_mean_sub_le`: `L^p` moment bound for i.i.d. vector sample means via
  coordinatewise martingales and the discrete BDG inequality.
- `monteCarlo_fixed_x_moment_bound`, `monteCarlo_fixed_x_LpNorm_bound`: fixed-argument Monte
  Carlo `L^p` drift approximation bounds.
- `memLp_drift_mc_diff_of_indep`, `drift_mc_moment_bound_of_indep`,
  `drift_mc_LpNorm_bound_of_indep`: independent random-argument Monte Carlo `L^p` drift
  approximation bounds via Tonelli/Fubini on the product law.
- `memLp_H_comp_of_indep`, `LpNorm_H_comp_of_indep`, `integral_rpow_norm_H_comp_of_indep`:
  single-sample independent-argument `L^p` moment bounds for `H(ξ₁, X)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2405_20481

/-! ### 1. Constants and Elementary Algebraic Inequalities -/

/-- Vector-valued discrete BDG / Marcinkiewicz–Zygmund constant in dimension `d` and exponent
`p`. -/
def monteCarloBdgConst (d : ℕ) (p : ℝ) : ℝ :=
  ((max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p) ^ (1 / p)

/-- Definitional unfolding of `monteCarloBdgConst`. -/
theorem monteCarloBdgConst_def (d : ℕ) (p : ℝ) :
    monteCarloBdgConst d p =
      ((max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p) ^ (1 / p) := by
  unfold monteCarloBdgConst
  rfl

/-- `monteCarloBdgConst d p` is strictly positive for all `d` and `p`. -/
theorem monteCarloBdgConst_pos (d : ℕ) (p : ℝ) : 0 < monteCarloBdgConst d p := by
  rw [monteCarloBdgConst_def]
  refine Real.rpow_pos_of_pos (mul_pos ?_ (MeasureTheory.discreteBdgConst_pos p)) _
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _

/-- Raising `monteCarloBdgConst d p` to the `p`-th power recovers the moment-level BDG factor. -/
theorem monteCarloBdgConst_rpow (d : ℕ) {p : ℝ} (hp : 0 < p) :
    (monteCarloBdgConst d p) ^ p =
      (max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p := by
  rw [monteCarloBdgConst_def, one_div]
  refine Real.rpow_inv_rpow ?_ hp.ne'
  exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
    (MeasureTheory.discreteBdgConst_pos p).le

/-- Drift approximation constant depending only on `d`, `K`, `p`, and `‖L‖_p`. -/
def driftApproxConst (d : ℕ) (K p Lnorm : ℝ) : ℝ :=
  2 * monteCarloBdgConst d p * max (K ^ (1 / p)) Lnorm

/-- Definitional unfolding of `driftApproxConst`. -/
theorem driftApproxConst_def (d : ℕ) (K p Lnorm : ℝ) :
    driftApproxConst d K p Lnorm =
      2 * monteCarloBdgConst d p * max (K ^ (1 / p)) Lnorm := by
  unfold driftApproxConst
  rfl

/-- `driftApproxConst` is nonnegative whenever `0 ≤ K`. -/
theorem driftApproxConst_nonneg (d : ℕ) {K p Lnorm : ℝ} (hK : 0 ≤ K) :
    0 ≤ driftApproxConst d K p Lnorm := by
  rw [driftApproxConst_def]
  have hmax : 0 ≤ max (K ^ (1 / p)) Lnorm :=
    le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  exact mul_nonneg (mul_nonneg (by norm_num) (monteCarloBdgConst_pos d p).le) hmax

/-- Superadditivity of `t ↦ t ^ q` on `[0, ∞)` for `1 ≤ q`. -/
private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  have hS : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have hzero : ∀ i ∈ s, f i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm i hi
    have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    calc
      ∑ i ∈ s, (f i) ^ q = ∑ i ∈ s, (0 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hq0]
      _ = 0 := Finset.sum_const_zero
      _ ≤ (∑ i ∈ s, f i) ^ q := Real.rpow_nonneg hS q
  · set S := ∑ i ∈ s, f i
    have hdiv : ∑ i ∈ s, (f i / S) ^ q ≤ 1 := by
      calc
        ∑ i ∈ s, (f i / S) ^ q ≤ ∑ i ∈ s, (f i / S) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have h0 : 0 ≤ f i / S := div_nonneg (hf i hi) hSpos.le
          have h1 : f i / S ≤ 1 :=
            (div_le_one hSpos).mpr (Finset.single_le_sum hf hi)
          exact Real.rpow_le_self_of_le_one h0 h1 hq
        _ = (∑ i ∈ s, f i) / S := (Finset.sum_div s f S).symm
        _ = 1 := div_self hSpos.ne'
    have hmul : (∑ i ∈ s, (f i / S) ^ q) * S ^ q ≤ 1 * S ^ q :=
      mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hSpos.le q)
    rw [one_mul, Finset.sum_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Real.div_rpow (hf i hi) hSpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSpos q).ne']

/-- Convexity inequality `(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)` for `1 ≤ p` and
`a, b ≥ 0`. -/
private theorem add_rpow_le_two_rpow_mul {a b p : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  let f : Fin 2 → ℝ := ![a, b]
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ) (f := f) hp
    (fun i _ ↦ by fin_cases i <;> simpa [f])
  simpa [f, Fin.sum_univ_two] using h

/-- For `x : EuclideanSpace ℝ (Fin d)` and `2 ≤ p`, `‖x‖ ^ p` is bounded by
`(d : ℝ) ^ (p / 2 - 1) * ∑ r, |x.ofLp r| ^ p`. -/
private theorem euclidean_norm_rpow_le_sum {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ p ≤ (d : ℝ) ^ (p / 2 - 1) * ∑ r : Fin d, |x.ofLp r| ^ p := by
  have hq : 1 ≤ p / 2 := by linarith
  have hnorm_sq : ‖x‖ ^ (2 : ℝ) = ∑ r : Fin d, |x.ofLp r| ^ (2 : ℝ) := by
    have hsq := EuclideanSpace.norm_sq_eq x
    have h2 : ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℕ) := Real.rpow_natCast ‖x‖ 2
    rw [h2, hsq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Real.rpow_natCast _ 2).symm
  have hpow : ‖x‖ ^ p = (‖x‖ ^ (2 : ℝ)) ^ (p / 2) := by
    rw [← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  rw [hpow, hnorm_sq]
  have hsum := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin d)))
    (f := fun r : Fin d ↦ |x.ofLp r| ^ (2 : ℝ)) hq
    (fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  refine hsum.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

/-- Natural filtration generated by the first `i` elements of a sequence `Y : ℕ → Ω → E`. -/
private def seqFiltration {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
    (Y : ℕ → Ω → E) (hY : ∀ j, Measurable (Y j)) : Filtration ℕ mΩ where
  seq i := ⨆ (j : ℕ) (_ : j < i), MeasurableSpace.comap (Y j) inferInstance
  mono' _ _ hle :=
    iSup_le fun j ↦ iSup_le fun hj ↦ le_iSup₂_of_le j (lt_of_lt_of_le hj hle) le_rfl
  le' _ := iSup_le fun j ↦ iSup_le fun _ ↦ (hY j).comap_le

/-- Coordinatewise partial sums of centered independent vectors form a discrete martingale with
respect to `seqFiltration Y`. -/
private theorem martingale_coord_partialSum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {m₀ : EuclideanSpace ℝ (Fin d)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y P)
    (hY_int : ∀ j, Integrable (Y j) P)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = m₀)
    (r : Fin d) :
    Martingale
      (fun i ω ↦ ∑ j ∈ Finset.range i, ((Y j ω).ofLp r - m₀.ofLp r))
      (seqFiltration Y hY_meas) P := by
  let ℋ := seqFiltration Y hY_meas
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj r
  let z : ℕ → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.range i, ((Y j ω).ofLp r - m₀.ofLp r)
  have hcoord_meas : ∀ j, Measurable[MeasurableSpace.comap (Y j) inferInstance]
      (fun ω ↦ (Y j ω).ofLp r - m₀.ofLp r) := fun j ↦ by
    have h1 : Measurable[MeasurableSpace.comap (Y j) inferInstance] (Y j) :=
      comap_measurable (Y j)
    exact (proj.continuous.measurable.comp h1).sub measurable_const
  have hadp : StronglyAdapted ℋ z := by
    intro i
    refine (Finset.measurable_sum (Finset.range i) fun j hj ↦ ?_).stronglyMeasurable
    have hlt : j < i := Finset.mem_range.mp hj
    have hle : MeasurableSpace.comap (Y j) inferInstance ≤ ℋ i :=
      le_iSup₂_of_le j hlt le_rfl
    exact (hcoord_meas j).mono hle le_rfl
  have hint_step : ∀ j, Integrable (fun ω ↦ (Y j ω).ofLp r - m₀.ofLp r) P := fun j ↦
    (proj.integrable_comp (hY_int j)).sub (integrable_const _)
  have hint : ∀ i, Integrable (z i) P := fun i ↦
    integrable_finsetSum _ fun j _ ↦ hint_step j
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun i ↦ ?_
  have hsub : z (i + 1) - z i = fun ω ↦ (Y i ω).ofLp r - m₀.ofLp r := by
    ext ω
    simp only [Pi.sub_apply, z, Finset.sum_range_succ, add_sub_cancel_left]
  rw [hsub]
  have hind : Indep (MeasurableSpace.comap (Y i) inferInstance) (ℋ i) P := by
    let m : ℕ → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (Y j) inferInstance
    have hm_le : ∀ j, m j ≤ mΩ := fun j ↦ (hY_meas j).comap_le
    have hdisj : Disjoint ({i} : Set ℕ) {j : ℕ | j < i} := by
      rw [Set.disjoint_left]
      intro j hj1 hj2
      exact (ne_of_lt hj2) (Set.mem_singleton_iff.mp hj1)
    have hsup : Indep (⨆ j ∈ ({i} : Set ℕ), m j) (⨆ j ∈ ({j : ℕ | j < i} : Set ℕ), m j) P :=
      indep_iSup_of_disjoint hm_le hY_indep hdisj
    have hleft : m i ≤ ⨆ j ∈ ({i} : Set ℕ), m j :=
      le_iSup₂_of_le i (Set.mem_singleton i) le_rfl
    have hright : ℋ i ≤ ⨆ j ∈ ({j : ℕ | j < i} : Set ℕ), m j :=
      iSup_le fun j ↦ iSup_le fun hj ↦ le_iSup₂_of_le j hj le_rfl
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hleft) hright
  have hcond := condExp_indep_eq (hY_meas i).comap_le (ℋ.le i)
    (hcoord_meas i).stronglyMeasurable hind
  have hmean0 : ∫ ω, ((Y i ω).ofLp r - m₀.ofLp r) ∂P = 0 := by
    have hpi : Integrable (fun ω ↦ (Y i ω).ofLp r) P := proj.integrable_comp (hY_int i)
    rw [integral_sub hpi (integrable_const _), integral_const, probReal_univ, one_smul]
    have hproj : ∫ ω, (Y i ω).ofLp r ∂P = proj (∫ ω, Y i ω ∂P) :=
      proj.integral_comp_comm (hY_int i)
    rw [hproj, hY_mean i]
    simp [proj]
  filter_upwards [hcond] with ω hω
  rw [hω, hmean0]
  rfl

/-! ### 2. Fixed-`x` i.i.d. Vector Monte Carlo `L^p` Bounds -/

/-- `L^p` moment bound for the sample mean of `M` mutually independent centered random vectors in
`ℝ^d` (`2 ≤ p`, `1 ≤ M`), proved via coordinatewise martingales and the discrete BDG inequality. -/
theorem integral_rpow_norm_iid_mean_sub_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {d M : ℕ} {p V : ℝ} {m₀ : EuclideanSpace ℝ (Fin d)}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_indep : iIndepFun Y P)
    (hY_memLp : ∀ j, MemLp (Y j) (ENNReal.ofReal p) P)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = m₀)
    (hY_moment : ∀ j < M, ∫ ω, ‖Y j ω - m₀‖ ^ p ∂P ≤ V) :
    ∫ ω, ‖(M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, Y j ω) - m₀‖ ^ p ∂P ≤
      (max (d : ℝ) 1) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p * V *
        (M : ℝ) ^ (-(p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hV_nonneg : 0 ≤ V := le_trans
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hY_moment 0 (lt_of_lt_of_le Nat.zero_lt_one hM))
  by_cases hd : d = 0
  · subst hd
    have hzero : ∀ ω, ‖(M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, Y j ω) - m₀‖ ^ p = 0 := fun ω ↦ by
      have heq : (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, Y j ω) - m₀ = 0 := Subsingleton.elim _ _
      simp [heq, Real.zero_rpow hp0.ne']
    rw [integral_congr_ae (.of_forall hzero), integral_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
      (MeasureTheory.discreteBdgConst_pos p).le) hV_nonneg) (Real.rpow_nonneg hMpos.le _)
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hd
    have hmax_d : max (d : ℝ) 1 = (d : ℝ) := max_eq_left hd1
    have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
    have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
      (hY_memLp j).integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ Y j ω - m₀
    let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ ∑ j ∈ Finset.range i, X j ω
    have hX_memLp : ∀ j, MemLp (X j) (ENNReal.ofReal p) P := fun j ↦
      (hY_memLp j).sub (memLp_const m₀)
    have hX_rpow_int : ∀ j, Integrable (fun ω ↦ ‖X j ω‖ ^ p) P := fun j ↦ by
      simpa [ENNReal.toReal_ofReal hp0.le] using
        (hX_memLp j).integrable_norm_rpow hpne0 hpTop
    have hZ_memLp : MemLp (Z M) (ENNReal.ofReal p) P :=
      memLp_finsetSum (Finset.range M) fun j _ ↦ hX_memLp j
    have hZ_rpow_int : Integrable (fun ω ↦ ‖Z M ω‖ ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp0.le] using hZ_memLp.integrable_norm_rpow hpne0 hpTop
    have hmean_rewrite : ∀ ω,
        (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, Y j ω) - m₀ = (M : ℝ)⁻¹ • Z M ω := fun ω ↦ by
      have hsum : Z M ω = (∑ j ∈ Finset.range M, Y j ω) - (M : ℝ) • m₀ := by
        simp only [Z, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
    have hscale :
        ∫ ω, ‖(M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, Y j ω) - m₀‖ ^ p ∂P =
          (M : ℝ) ^ (-p) * ∫ ω, ‖Z M ω‖ ^ p ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hmean_rewrite ω, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hMpos.le),
        Real.mul_rpow (inv_nonneg.mpr hMpos.le) (norm_nonneg _), Real.inv_rpow hMpos.le,
        ← Real.rpow_neg hMpos.le]
    have hcoord_rpow_int : ∀ r : Fin d, Integrable (fun ω ↦ |(Z M ω).ofLp r| ^ p) P := fun r ↦ by
      refine hZ_rpow_int.mono' ?_ (.of_forall fun ω ↦ ?_)
      · exact ((continuous_abs.measurable.comp ((EuclideanSpace.proj r).continuous.measurable.comp
          (Finset.measurable_sum _ fun j _ ↦ (hY_meas j).sub measurable_const))).pow_const
          p).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z M ω) r
    have hqv_eq : ∀ (r : Fin d) (ω : Ω),
        quadraticVariation (fun i ω' ↦ ∑ j ∈ Finset.range i, ((Y j ω').ofLp r - m₀.ofLp r)) M ω =
          ∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ) := fun r ω ↦ by
      rw [quadraticVariation_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs]
      exact (Real.rpow_natCast _ 2).symm
    have hqv_int : ∀ r : Fin d, Integrable
        (fun ω ↦ quadraticVariation
          (fun i ω' ↦ ∑ j ∈ Finset.range i, ((Y j ω').ofLp r - m₀.ofLp r)) M ω ^ (p / 2)) P := by
      intro r
      have hdom : Integrable
          (fun ω ↦ (M : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range M, ‖X j ω‖ ^ p) P :=
        (integrable_finsetSum _ fun j _ ↦ hX_rpow_int j).const_mul _
      refine hdom.mono' ?_ (.of_forall fun ω ↦ ?_)
      · have hmeas : Measurable (fun ω ↦ ∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) :=
          Finset.measurable_sum _ fun j _ ↦
            (continuous_abs.measurable.comp ((EuclideanSpace.proj r).continuous.measurable.comp
              ((hY_meas j).sub measurable_const))).pow_const 2
        exact (hmeas.pow_const (p / 2)).aestronglyMeasurable.congr
          (.of_forall fun ω ↦ by dsimp only; rw [hqv_eq r ω])
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg _ _ _) _), hqv_eq r ω]
        have hstep1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
          (s := Finset.range M) (f := fun j ↦ |(X j ω).ofLp r| ^ (2 : ℝ)) hq
          (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        rw [Finset.card_range] at hstep1
        refine hstep1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (Real.rpow_nonneg hMpos.le _))
        rw [← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X j ω) r
    have hbdg_coord : ∀ r : Fin d,
        ∫ ω, |(Z M ω).ofLp r| ^ p ∂P ≤
          MeasureTheory.discreteBdgConst p *
            ∫ ω, (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) ∂P := by
      intro r
      let z : ℕ → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.range i, ((Y j ω).ofLp r - m₀.ofLp r)
      have hmart : Martingale z (seqFiltration Y hY_meas) P :=
        martingale_coord_partialSum hY_meas hY_indep hY_int hY_mean r
      have hz0 : z 0 =ᵐ[P] 0 := .of_forall fun ω ↦ by simp [z]
      have hbdg := hmart.integral_abs_rpow_le_quadraticVariation hz0 hp1 M (hqv_int r)
      have hzM : ∀ ω, (Z M ω).ofLp r = z M ω := fun ω ↦ by
        simp [Z, z, X]
      rw [show ∫ ω, |(Z M ω).ofLp r| ^ p ∂P = ∫ ω, |z M ω| ^ p ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hzM ω])]
      refine hbdg.trans_eq ?_
      congr 1
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hqv_eq r ω])
    have hqv_rpow_int : ∀ r : Fin d,
        Integrable (fun ω ↦ (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2)) P :=
      fun r ↦ (hqv_int r).congr (.of_forall fun ω ↦ by dsimp only; rw [hqv_eq r ω])
    have hsum_qv_le : ∀ ω,
        ∑ r : Fin d, (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) ≤
          (M : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range M, ‖X j ω‖ ^ p := fun ω ↦ by
      have h1 :
          ∑ r : Fin d, (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) ≤
            (∑ r : Fin d, ∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) :=
        sum_rpow_le_rpow_sum Finset.univ _ hq
          (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hswap :
          ∑ r : Fin d, ∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ) =
            ∑ j ∈ Finset.range M, ‖X j ω‖ ^ (2 : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq := EuclideanSpace.norm_sq_eq (X j ω)
        rw [show ‖X j ω‖ ^ (2 : ℝ) = ‖X j ω‖ ^ (2 : ℕ) from Real.rpow_natCast _ 2, hsq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact Real.rpow_natCast _ 2
      have h2 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := Finset.range M) (f := fun j ↦ ‖X j ω‖ ^ (2 : ℝ)) hq
        (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      rw [Finset.card_range] at h2
      refine h1.trans ?_
      rw [hswap]
      refine h2.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
    have hZ_bound :
        ∫ ω, ‖Z M ω‖ ^ p ∂P ≤
          (d : ℝ) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p *
            ((M : ℝ) ^ (p / 2 - 1) * ((M : ℝ) * V)) := by
      have h1 :
          ∫ ω, ‖Z M ω‖ ^ p ∂P ≤
            (d : ℝ) ^ (p / 2 - 1) * ∑ r : Fin d, ∫ ω, |(Z M ω).ofLp r| ^ p ∂P := by
        calc
          ∫ ω, ‖Z M ω‖ ^ p ∂P
            ≤ ∫ ω, (d : ℝ) ^ (p / 2 - 1) * ∑ r : Fin d, |(Z M ω).ofLp r| ^ p ∂P :=
              integral_mono hZ_rpow_int
                ((integrable_finsetSum _ fun r _ ↦ hcoord_rpow_int r).const_mul _)
                (fun ω ↦ euclidean_norm_rpow_le_sum hp (Z M ω))
          _ = (d : ℝ) ^ (p / 2 - 1) * ∫ ω, ∑ r : Fin d, |(Z M ω).ofLp r| ^ p ∂P :=
              integral_const_mul _ _
          _ = (d : ℝ) ^ (p / 2 - 1) * ∑ r : Fin d, ∫ ω, |(Z M ω).ofLp r| ^ p ∂P := by
              rw [integral_finsetSum _ fun r _ ↦ hcoord_rpow_int r]
      have h2 :
          ∑ r : Fin d, ∫ ω, |(Z M ω).ofLp r| ^ p ∂P ≤
            MeasureTheory.discreteBdgConst p *
              ((M : ℝ) ^ (p / 2 - 1) * ((M : ℝ) * V)) := by
        calc
          ∑ r : Fin d, ∫ ω, |(Z M ω).ofLp r| ^ p ∂P
            ≤ ∑ r : Fin d, MeasureTheory.discreteBdgConst p *
                ∫ ω, (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) ∂P :=
              Finset.sum_le_sum fun r _ ↦ hbdg_coord r
          _ = MeasureTheory.discreteBdgConst p *
                ∑ r : Fin d,
                  ∫ ω, (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) ∂P := by
              rw [Finset.mul_sum]
          _ = MeasureTheory.discreteBdgConst p *
                ∫ ω, ∑ r : Fin d,
                  (∑ j ∈ Finset.range M, |(X j ω).ofLp r| ^ (2 : ℝ)) ^ (p / 2) ∂P := by
              rw [← integral_finsetSum _ fun r _ ↦ hqv_rpow_int r]
          _ ≤ MeasureTheory.discreteBdgConst p *
                ∫ ω, (M : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range M, ‖X j ω‖ ^ p ∂P :=
              mul_le_mul_of_nonneg_left
                (integral_mono (integrable_finsetSum _ fun r _ ↦ hqv_rpow_int r)
                  ((integrable_finsetSum _ fun j _ ↦ hX_rpow_int j).const_mul _)
                  hsum_qv_le)
                (MeasureTheory.discreteBdgConst_pos p).le
          _ = MeasureTheory.discreteBdgConst p *
                ((M : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range M, ∫ ω, ‖X j ω‖ ^ p ∂P) := by
              rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hX_rpow_int j]
          _ ≤ MeasureTheory.discreteBdgConst p *
                ((M : ℝ) ^ (p / 2 - 1) * ((M : ℝ) * V)) := by
              gcongr
              · exact (MeasureTheory.discreteBdgConst_pos p).le
              · calc
                  ∑ j ∈ Finset.range M, ∫ ω, ‖X j ω‖ ^ p ∂P
                    ≤ ∑ _j ∈ Finset.range M, V :=
                      Finset.sum_le_sum fun j hj ↦ hY_moment j (Finset.mem_range.mp hj)
                  _ = (M : ℝ) * V := by simp
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    rw [hscale, hmax_d]
    have hMexp : (M : ℝ) ^ (-p) * ((M : ℝ) ^ (p / 2 - 1) * (M : ℝ)) = (M : ℝ) ^ (-(p / 2)) := by
      have h1 : (M : ℝ) ^ (p / 2 - 1) * (M : ℝ) = (M : ℝ) ^ (p / 2) := by
        conv_rhs => rw [show p / 2 = (p / 2 - 1) + 1 by ring]
        rw [Real.rpow_add hMpos, Real.rpow_one]
      rw [h1, ← Real.rpow_add hMpos]
      congr 1
      ring
    calc
      (M : ℝ) ^ (-p) * ∫ ω, ‖Z M ω‖ ^ p ∂P
        ≤ (M : ℝ) ^ (-p) *
            ((d : ℝ) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p *
              ((M : ℝ) ^ (p / 2 - 1) * ((M : ℝ) * V))) :=
          mul_le_mul_of_nonneg_left hZ_bound (Real.rpow_nonneg hMpos.le _)
      _ = (d : ℝ) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p * V *
            ((M : ℝ) ^ (-p) * ((M : ℝ) ^ (p / 2 - 1) * (M : ℝ))) := by ring
      _ = (d : ℝ) ^ (p / 2 - 1) * MeasureTheory.discreteBdgConst p * V * (M : ℝ) ^ (-(p / 2)) := by
          rw [hMexp]

/-- Pointwise fixed-`x` bound on `LpNorm μ p (fun t ↦ H t x)` in terms of `K ^ (1 / p)` and
`LpNorm μ p L`. -/
private theorem LpNorm_H_eval_le {τ : Type*} [MeasurableSpace τ] {d : ℕ} {μ : Measure τ}
    {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    LpNorm μ p (fun t ↦ H t x) ≤ max (K ^ (1 / p)) (LpNorm μ p L) * (1 + ‖x‖) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h0_le : LpNorm μ p (fun t ↦ H t 0) ≤ K ^ (1 / p) := by
    rw [LpNorm_def]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hH.origin_moment_le (by positivity)
  refine (fact_basic_properties_i hp hH hL x).trans ?_
  gcongr

/-- Fixed-`x` `p`-th moment bound for the Monte Carlo approximation of `driftOf μ H x`. -/
theorem monteCarlo_fixed_x_moment_bound
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d M : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → τ}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_map : ∀ j, P.map (ξ j) = μ)
    (hξ_indep : iIndepFun ξ P)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖driftOf μ H x - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) x)‖ ^ p ∂P ≤
      (driftApproxConst d K p (LpNorm μ p L)) ^ p * (1 + ‖x‖) ^ p * (M : ℝ) ^ (-(p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hξ_map 0]
    exact (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ H (ξ j ω) x
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hH.measurable_eval x).comp (hξ_meas j)
  have hY_indep : iIndepFun Y P := hξ_indep.comp (fun _ ↦ fun t ↦ H t x)
    (fun _ ↦ hH.measurable_eval x)
  have hY_memLp : ∀ j, MemLp (Y j) (ENNReal.ofReal p) P := fun j ↦ by
    have hμ_mem : MemLp (fun t ↦ H t x) (ENNReal.ofReal p) μ := hH.memLp_eval hp0 hL x
    rw [← hξ_map j] at hμ_mem
    exact hμ_mem.comp_of_map (hξ_meas j).aemeasurable
  have hY_mean : ∀ j, ∫ ω, Y j ω ∂P = driftOf μ H x := fun j ↦
    (driftOf_eq_integral_comp (hξ_meas j) (hξ_map j)
      (hH.measurable_eval x).stronglyMeasurable).symm
  set C₀ := max (K ^ (1 / p)) (LpNorm μ p L)
  have hC₀ : 0 ≤ C₀ := le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hY_moment : ∀ j < M,
      ∫ ω, ‖Y j ω - driftOf μ H x‖ ^ p ∂P ≤ (2 * C₀ * (1 + ‖x‖)) ^ p := by
    intro j _
    have hsub_lp : LpNorm P p (fun ω ↦ Y j ω - driftOf μ H x) ≤ 2 * C₀ * (1 + ‖x‖) := by
      have htri : LpNorm P p (fun ω ↦ Y j ω - driftOf μ H x) ≤
          LpNorm P p (Y j) + LpNorm P p (fun _ ↦ -driftOf μ H x) := by
        simpa [sub_eq_add_neg] using LpNorm_add_le hp1 (hY_memLp j) (memLp_const (-driftOf μ H x))
      have h1 : LpNorm P p (Y j) ≤ C₀ * (1 + ‖x‖) := by
        rw [LpNorm_comp_eq_map (hξ_meas j) (hξ_map j) (hH.measurable_eval x).stronglyMeasurable]
        exact LpNorm_H_eval_le hp1 hH hL x
      have h2 : LpNorm P p (fun _ ↦ -driftOf μ H x) ≤ C₀ * (1 + ‖x‖) := by
        rw [LpNorm_const hp0, norm_neg]
        have h0_le : LpNorm μ p (fun t ↦ H t 0) ≤ K ^ (1 / p) := by
          rw [LpNorm_def]
          exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hH.origin_moment_le (by positivity)
        refine (fact_basic_properties_iii hp1 hH hL x).trans ?_
        dsimp only [C₀]
        gcongr
      linarith
    rw [← LpNorm_rpow_eq hp0]
    exact Real.rpow_le_rpow (LpNorm_nonneg P p _) hsub_lp hp0.le
  have hbdg := integral_rpow_norm_iid_mean_sub_le hM hp hY_meas hY_indep hY_memLp hY_mean hY_moment
  have hrev :
      ∫ ω, ‖driftOf μ H x - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) x)‖ ^ p ∂P =
        ∫ ω, ‖(M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, Y j ω) - driftOf μ H x‖ ^ p ∂P :=
    integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
  rw [hrev]
  refine hbdg.trans_eq ?_
  rw [driftApproxConst_def,
    Real.mul_rpow (mul_nonneg (by norm_num) (monteCarloBdgConst_pos d p).le) hC₀,
    Real.mul_rpow (by norm_num) (monteCarloBdgConst_pos d p).le,
    monteCarloBdgConst_rpow d hp0,
    Real.mul_rpow (mul_nonneg (by norm_num) hC₀) (by positivity),
    Real.mul_rpow (by norm_num) hC₀]
  ring

/-- Fixed-`x` `L^p` norm bound for the Monte Carlo approximation of `driftOf μ H x`. -/
theorem monteCarlo_fixed_x_LpNorm_bound
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d M : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → τ}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_map : ∀ j, P.map (ξ j) = μ)
    (hξ_indep : iIndepFun ξ P)
    (x : EuclideanSpace ℝ (Fin d)) :
    LpNorm P p (fun ω ↦ driftOf μ H x - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) x)) ≤
      driftApproxConst d K p (LpNorm μ p L) * (1 + ‖x‖) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  have hC : 0 ≤ driftApproxConst d K p (LpNorm μ p L) := driftApproxConst_nonneg d hK
  have hmom := monteCarlo_fixed_x_moment_bound hM hp hH hL hξ_meas hξ_map hξ_indep x
  rw [LpNorm_def]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hmom (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hMpos.le _),
    Real.mul_rpow (Real.rpow_nonneg hC _) (Real.rpow_nonneg (by positivity) _),
    one_div, Real.rpow_rpow_inv hC hp0.ne', Real.rpow_rpow_inv (by positivity) hp0.ne',
    ← Real.rpow_mul hMpos.le]
  congr 2
  field_simp [hp0.ne']

/-! ### 3. Independent Random-Argument Monte Carlo `L^p` Bounds -/

/-- `lintegral` bound for the Monte Carlo drift error evaluated at an independent random vector `X`,
proved via product-measure Tonelli (`lintegral_prod`). -/
private theorem lintegral_enorm_rpow_drift_mc_diff_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d M : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_map : ∀ j, P.map (ξ j) = μ)
    (hξ_indep : iIndepFun ξ P)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hIndep : Indep (⨆ j : ℕ, MeasurableSpace.comap (ξ j) inferInstance)
      (MeasurableSpace.comap X inferInstance) P) :
    ∫⁻ ω, ‖driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ₑ ^ p ∂P ≤
      ENNReal.ofReal ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
        (∫ ω, (1 + ‖X ω‖) ^ p ∂P) * (M : ℝ) ^ (-(p / 2))) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hξ_map 0]
    exact (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  have hC : 0 ≤ driftApproxConst d K p (LpNorm μ p L) := driftApproxConst_nonneg d hK
  let Ξ : Ω → (Fin M → τ) := fun ω j ↦ ξ j ω
  have hΞ_meas : Measurable Ξ := measurable_pi_iff.mpr fun j ↦ hξ_meas j
  have hIndep_XΞ : IndepFun X Ξ P := by
    let mξ : MeasurableSpace Ω := ⨆ j : ℕ, MeasurableSpace.comap (ξ j) inferInstance
    have hΞ_mξ : Measurable[mξ] Ξ :=
      (@measurable_pi_iff Ω (Fin M) (fun _ ↦ τ) mξ _ _).mpr fun j ↦
        (comap_measurable (ξ j)).mono (le_iSup (fun k ↦ MeasurableSpace.comap (ξ k) inferInstance)
          (j : ℕ)) le_rfl
    have hle : MeasurableSpace.comap Ξ inferInstance ≤ mξ :=
      @Measurable.comap_le Ω (Fin M → τ) mξ _ _ hΞ_mξ
    exact indep_of_indep_of_le_right hIndep.symm hle
  have hprod : P.map (fun ω ↦ (X ω, Ξ ω)) = (P.map X).prod (P.map Ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hΞ_meas.aemeasurable).mp hIndep_XΞ
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hPΞ_prob : IsProbabilityMeasure (P.map Ξ) :=
    (Measure.isProbabilityMeasure_map_iff hΞ_meas.aemeasurable).mpr inferInstance
  let F : EuclideanSpace ℝ (Fin d) × (Fin M → τ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ driftOf μ H z.1 - (M : ℝ)⁻¹ • (∑ j : Fin M, H (z.2 j) z.1)
  have hF_meas : Measurable F := by
    refine ((measurable_driftOf hp1 hH hL).comp measurable_fst).sub ?_
    refine (continuous_const_smul (M : ℝ)⁻¹).measurable.comp ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hpair : Measurable (fun z : EuclideanSpace ℝ (Fin d) × (Fin M → τ) ↦ (z.2 j, z.1)) :=
      ((measurable_pi_apply j).comp measurable_snd).prodMk measurable_fst
    exact hH.measurable.comp hpair
  have hF_comp : ∀ ω,
      driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω)) =
        F (X ω, Ξ ω) := fun ω ↦ by
    simp only [F, Ξ]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ H (ξ j ω) (X ω)) M]
  have hlin_F :
      ∫⁻ ω, ‖F (X ω, Ξ ω)‖ₑ ^ p ∂P =
        ∫⁻ x, (∫⁻ u, ‖F (x, u)‖ₑ ^ p ∂(P.map Ξ)) ∂(P.map X) := by
    have hmap := lintegral_map (μ := P) (hF_meas.eNorm.pow_const p) (hX_meas.prodMk hΞ_meas)
    rw [← hmap, hprod]
    exact lintegral_prod (fun z ↦ ‖F z‖ₑ ^ p) (hF_meas.eNorm.pow_const p).aemeasurable
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ u, ‖F (x, u)‖ₑ ^ p ∂(P.map Ξ) ≤
        ENNReal.ofReal ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
          (1 + ‖x‖) ^ p * (M : ℝ) ^ (-(p / 2))) := by
    intro x
    have hFx_meas : Measurable (fun u : Fin M → τ ↦ ‖F (x, u)‖ₑ ^ p) :=
      (hF_meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const p
    rw [lintegral_map hFx_meas hΞ_meas]
    have hmem_x : MemLp (fun ω ↦ F (x, Ξ ω)) (ENNReal.ofReal p) P := by
      have hsum_mem : MemLp (fun ω ↦ ∑ j : Fin M, H (Ξ ω j) x) (ENNReal.ofReal p) P := by
        refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
        have hμ_mem : MemLp (fun t ↦ H t x) (ENNReal.ofReal p) μ := hH.memLp_eval hp0 hL x
        rw [← hξ_map j] at hμ_mem
        exact hμ_mem.comp_of_map (hξ_meas j).aemeasurable
      exact (memLp_const (driftOf μ H x)).sub (hsum_mem.const_smul (M : ℝ)⁻¹)
    have hint_x : Integrable (fun ω ↦ ‖F (x, Ξ ω)‖ ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp0.le] using hmem_x.integrable_norm_rpow hpne0 hpTop
    have hofReal : ∫⁻ ω, ‖F (x, Ξ ω)‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, ‖F (x, Ξ ω)‖ ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_x
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (fun ω ↦ ‖F (x, Ξ ω)‖ ^ p) =
        fun ω ↦ ‖driftOf μ H x - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) x)‖ ^ p := by
      ext ω
      simp only [F, Ξ]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ H (ξ j ω) x) M]
    rw [heq]
    exact monteCarlo_fixed_x_moment_bound hM hp hH hL hξ_meas hξ_map hξ_indep x
  have h1X_memLp : MemLp (fun ω ↦ 1 + ‖X ω‖) (ENNReal.ofReal p) P :=
    (memLp_const (1 : ℝ)).add hX_memLp.norm
  have h1X_int : Integrable (fun ω ↦ (1 + ‖X ω‖) ^ p) P := by
    have h := h1X_memLp.integrable_norm_rpow hpne0 hpTop
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)])
  have houter_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
        (1 + ‖x‖) ^ p * (M : ℝ) ^ (-(p / 2)))) :=
    (((continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
      (fun _ ↦ Or.inr hp0.le))).mul continuous_const).measurable).ennreal_ofReal
  calc
    ∫⁻ ω, ‖driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ₑ ^ p ∂P
      = ∫⁻ ω, ‖F (X ω, Ξ ω)‖ₑ ^ p ∂P := lintegral_congr fun ω ↦ by rw [hF_comp ω]
    _ = ∫⁻ x, (∫⁻ u, ‖F (x, u)‖ₑ ^ p ∂(P.map Ξ)) ∂(P.map X) := hlin_F
    _ ≤ ∫⁻ x, ENNReal.ofReal ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
          (1 + ‖x‖) ^ p * (M : ℝ) ^ (-(p / 2))) ∂(P.map X) :=
        lintegral_mono hinner
    _ = ∫⁻ ω, ENNReal.ofReal ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
          (1 + ‖X ω‖) ^ p * (M : ℝ) ^ (-(p / 2))) ∂P :=
        lintegral_map houter_meas hX_meas
    _ = ENNReal.ofReal (∫ ω, (driftApproxConst d K p (LpNorm μ p L)) ^ p *
          (1 + ‖X ω‖) ^ p * (M : ℝ) ^ (-(p / 2)) ∂P) := by
        refine (ofReal_integral_eq_lintegral_ofReal
          ((h1X_int.const_mul _).mul_const _) (.of_forall fun ω ↦ ?_)).symm
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg hMpos.le _)
    _ = ENNReal.ofReal ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
          (∫ ω, (1 + ‖X ω‖) ^ p ∂P) * (M : ℝ) ^ (-(p / 2))) := by
        rw [integral_mul_const, integral_const_mul]

/-- The Monte Carlo drift error evaluated at an independent `L^p` random vector `X` belongs to
`L^p(P)`. -/
theorem memLp_drift_mc_diff_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d M : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_map : ∀ j, P.map (ξ j) = μ)
    (hξ_indep : iIndepFun ξ P)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hIndep : Indep (⨆ j : ℕ, MeasurableSpace.comap (ξ j) inferInstance)
      (MeasurableSpace.comap X inferInstance) P) :
    MemLp (fun ω ↦ driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω)))
      (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hξ_map 0]
    exact (Measure.isProbabilityMeasure_map_iff (hξ_meas 0).aemeasurable).mpr inferInstance
  have hmeas : Measurable
      (fun ω ↦ driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))) := by
    refine ((measurable_driftOf hp1 hH hL).comp hX_meas).sub ?_
    refine (continuous_const_smul (M : ℝ)⁻¹).measurable.comp ?_
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact hH.measurable.comp ((hξ_meas j).prodMk hX_meas)
  change eLpNorm _ _ _ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne0 hpTop hmeas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hlin := lintegral_enorm_rpow_drift_mc_diff_of_indep hM hp hH hL
    hξ_meas hξ_map hξ_indep hX_meas hX_memLp hIndep
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne

/-- `p`-th moment bound for the Monte Carlo drift error evaluated at an independent `L^p` random
vector `X`. -/
theorem drift_mc_moment_bound_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d M : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_map : ∀ j, P.map (ξ j) = μ)
    (hξ_indep : iIndepFun ξ P)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hIndep : Indep (⨆ j : ℕ, MeasurableSpace.comap (ξ j) inferInstance)
      (MeasurableSpace.comap X inferInstance) P) :
    ∫ ω, ‖driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ ^ p ∂P ≤
      (driftApproxConst d K p (LpNorm μ p L)) ^ p *
        (∫ ω, (1 + ‖X ω‖) ^ p ∂P) * (M : ℝ) ^ (-(p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  have hC : 0 ≤ driftApproxConst d K p (LpNorm μ p L) := driftApproxConst_nonneg d hK
  have hmem := memLp_drift_mc_diff_of_indep hM hp hH hL
    hξ_meas hξ_map hξ_indep hX_meas hX_memLp hIndep
  have hint : Integrable
      (fun ω ↦
        ‖driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hmem.integrable_norm_rpow hpne0 hpTop
  have hlin := lintegral_enorm_rpow_drift_mc_diff_of_indep hM hp hH hL
    hξ_meas hξ_map hξ_indep hX_meas hX_memLp hIndep
  have hofReal :
      ∫⁻ ω, ‖driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ₑ ^ p ∂P =
        ENNReal.ofReal (∫ ω,
          ‖driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hofReal] at hlin
  have hrhs_nonneg :
      0 ≤ (driftApproxConst d K p (LpNorm μ p L)) ^ p *
        (∫ ω, (1 + ‖X ω‖) ^ p ∂P) * (M : ℝ) ^ (-(p / 2)) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hMpos.le _)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp hlin

/-- `L^p` norm bound for the Monte Carlo drift error evaluated at an independent `L^p` random
vector `X` (the key estimate of Lemma 3 `lem_a_diff`). -/
theorem drift_mc_LpNorm_bound_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d M : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 1 ≤ M) (hp : 2 ≤ p)
    (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_map : ∀ j, P.map (ξ j) = μ)
    (hξ_indep : iIndepFun ξ P)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hIndep : Indep (⨆ j : ℕ, MeasurableSpace.comap (ξ j) inferInstance)
      (MeasurableSpace.comap X inferInstance) P) :
    LpNorm P p
      (fun ω ↦ driftOf μ H (X ω) - (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))) ≤
      driftApproxConst d K p (LpNorm μ p L) * (1 + LpNorm P p X) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  have hC : 0 ≤ driftApproxConst d K p (LpNorm μ p L) := driftApproxConst_nonneg d hK
  have hmom := drift_mc_moment_bound_of_indep hM hp hH hL
    hξ_meas hξ_map hξ_indep hX_meas hX_memLp hIndep
  have h1X_lp : (∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) ≤ 1 + LpNorm P p X := by
    have heq : (∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) = LpNorm P p (fun ω ↦ 1 + ‖X ω‖) := by
      rw [LpNorm_def]
      congr 1
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)])
    rw [heq]
    have htri := LpNorm_add_le hp1 (memLp_const (1 : ℝ)) hX_memLp.norm
    have h1 : LpNorm P p (fun _ : Ω ↦ (1 : ℝ)) = 1 := by
      rw [LpNorm_const hp0]
      norm_num
    have h2 : LpNorm P p (fun ω ↦ ‖X ω‖) = LpNorm P p X := by
      simp [LpNorm_def]
    linarith
  rw [LpNorm_def]
  calc
    (∫ ω, ‖driftOf μ H (X ω) -
        (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, H (ξ j ω) (X ω))‖ ^ p ∂P) ^ (1 / p)
      ≤ ((driftApproxConst d K p (LpNorm μ p L)) ^ p *
          (∫ ω, (1 + ‖X ω‖) ^ p ∂P) * (M : ℝ) ^ (-(p / 2))) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hmom (by positivity)
    _ = driftApproxConst d K p (LpNorm μ p L) *
          (∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC _)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg hMpos.le _),
          Real.mul_rpow (Real.rpow_nonneg hC _)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _),
          one_div, Real.rpow_rpow_inv hC hp0.ne', ← Real.rpow_mul hMpos.le, ← one_div]
        congr 2
        field_simp [hp0.ne']
    _ ≤ driftApproxConst d K p (LpNorm μ p L) * (1 + LpNorm P p X) * (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
        gcongr

/-! ### 4. Independent-Sample Single-Term `L^p` Bounds -/

/-- `lintegral` bound for a single composition `ω ↦ H (ξ₁ ω) (X ω)` when `X` and `ξ₁` are
independent. -/
private theorem lintegral_enorm_rpow_H_comp_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ₁ : Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hξ₁_meas : Measurable ξ₁) (hξ₁_map : P.map ξ₁ = μ)
    (hIndep : IndepFun X ξ₁ P) :
    ∫⁻ ω, ‖H (ξ₁ ω) (X ω)‖ₑ ^ p ∂P ≤
      ENNReal.ofReal ((max (K ^ (1 / p)) (LpNorm μ p L)) ^ p * ∫ ω, (1 + ‖X ω‖) ^ p ∂P) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hξ₁_map]
    exact (Measure.isProbabilityMeasure_map_iff hξ₁_meas.aemeasurable).mpr inferInstance
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  set C₀ := max (K ^ (1 / p)) (LpNorm μ p L)
  have hC₀ : 0 ≤ C₀ := le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hprod : P.map (fun ω ↦ (X ω, ξ₁ ω)) = (P.map X).prod μ := by
    rw [← hξ₁_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hξ₁_meas.aemeasurable).mp
      hIndep
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  let G : EuclideanSpace ℝ (Fin d) × τ → EuclideanSpace ℝ (Fin d) := fun z ↦ H z.2 z.1
  have hG_meas : Measurable G := hH.measurable.comp measurable_swap
  have hlin_G :
      ∫⁻ ω, ‖H (ξ₁ ω) (X ω)‖ₑ ^ p ∂P = ∫⁻ x, (∫⁻ t, ‖H t x‖ₑ ^ p ∂μ) ∂(P.map X) := by
    have hmap := lintegral_map (μ := P) (hG_meas.eNorm.pow_const p) (hX_meas.prodMk hξ₁_meas)
    rw [← hmap, hprod]
    exact lintegral_prod (fun z ↦ ‖G z‖ₑ ^ p) (hG_meas.eNorm.pow_const p).aemeasurable
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ t, ‖H t x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (C₀ ^ p * (1 + ‖x‖) ^ p) := by
    intro x
    have hmem_x : MemLp (fun t ↦ H t x) (ENNReal.ofReal p) μ := hH.memLp_eval hp0 hL x
    have hint_x : Integrable (fun t ↦ ‖H t x‖ ^ p) μ := by
      simpa [ENNReal.toReal_ofReal hp0.le] using hmem_x.integrable_norm_rpow hpne0 hpTop
    have hofReal : ∫⁻ t, ‖H t x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ t, ‖H t x‖ ^ p ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_x
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun t ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [hofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← LpNorm_rpow_eq hp0, ← Real.mul_rpow hC₀ (by positivity)]
    exact Real.rpow_le_rpow (LpNorm_nonneg μ p _) (LpNorm_H_eval_le hp hH hL x) hp0.le
  have h1X_memLp : MemLp (fun ω ↦ 1 + ‖X ω‖) (ENNReal.ofReal p) P :=
    (memLp_const (1 : ℝ)).add hX_memLp.norm
  have h1X_int : Integrable (fun ω ↦ (1 + ‖X ω‖) ^ p) P := by
    have h := h1X_memLp.integrable_norm_rpow hpne0 hpTop
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (by positivity)])
  have houter_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (C₀ ^ p * (1 + ‖x‖) ^ p)) :=
    ((continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
      (fun _ ↦ Or.inr hp0.le))).measurable).ennreal_ofReal
  calc
    ∫⁻ ω, ‖H (ξ₁ ω) (X ω)‖ₑ ^ p ∂P
      = ∫⁻ x, (∫⁻ t, ‖H t x‖ₑ ^ p ∂μ) ∂(P.map X) := hlin_G
    _ ≤ ∫⁻ x, ENNReal.ofReal (C₀ ^ p * (1 + ‖x‖) ^ p) ∂(P.map X) := lintegral_mono hinner
    _ = ∫⁻ ω, ENNReal.ofReal (C₀ ^ p * (1 + ‖X ω‖) ^ p) ∂P := lintegral_map houter_meas hX_meas
    _ = ENNReal.ofReal (∫ ω, C₀ ^ p * (1 + ‖X ω‖) ^ p ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (h1X_int.const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg hC₀ _)
            (Real.rpow_nonneg (by positivity) _))).symm
    _ = ENNReal.ofReal (C₀ ^ p * ∫ ω, (1 + ‖X ω‖) ^ p ∂P) := by
        rw [integral_const_mul]

/-- If `X ∈ L^p(P)` is independent of `ξ₁ ~ μ` and `H ∈ InClassA μ L K p`, then
`ω ↦ H (ξ₁ ω) (X ω)` belongs to `L^p(P)`. -/
theorem memLp_H_comp_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ₁ : Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hξ₁_meas : Measurable ξ₁) (hξ₁_map : P.map ξ₁ = μ)
    (hIndep : IndepFun X ξ₁ P) :
    MemLp (fun ω ↦ H (ξ₁ ω) (X ω)) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun ω ↦ H (ξ₁ ω) (X ω)) :=
    hH.measurable.comp (hξ₁_meas.prodMk hX_meas)
  change eLpNorm _ _ _ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne0 hpTop hmeas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hlin := lintegral_enorm_rpow_H_comp_of_indep hp hH hL
    hX_meas hX_memLp hξ₁_meas hξ₁_map hIndep
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top).ne

/-- `L^p` norm bound for `ω ↦ H (ξ₁ ω) (X ω)` when `X ∈ L^p(P)` is independent of `ξ₁ ~ μ`. -/
theorem LpNorm_H_comp_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ₁ : Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hξ₁_meas : Measurable ξ₁) (hξ₁_map : P.map ξ₁ = μ)
    (hIndep : IndepFun X ξ₁ P) :
    LpNorm P p (fun ω ↦ H (ξ₁ ω) (X ω)) ≤
      max (K ^ (1 / p)) (LpNorm μ p L) * (1 + LpNorm P p X) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  set C₀ := max (K ^ (1 / p)) (LpNorm μ p L)
  have hC₀ : 0 ≤ C₀ := le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hmem := memLp_H_comp_of_indep hp hH hL hX_meas hX_memLp hξ₁_meas hξ₁_map hIndep
  have hint : Integrable (fun ω ↦ ‖H (ξ₁ ω) (X ω)‖ ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hmem.integrable_norm_rpow hpne0 hpTop
  have hlin := lintegral_enorm_rpow_H_comp_of_indep hp hH hL
    hX_meas hX_memLp hξ₁_meas hξ₁_map hIndep
  have hofReal :
      ∫⁻ ω, ‖H (ξ₁ ω) (X ω)‖ₑ ^ p ∂P = ENNReal.ofReal (∫ ω, ‖H (ξ₁ ω) (X ω)‖ ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hofReal] at hlin
  have hmom : ∫ ω, ‖H (ξ₁ ω) (X ω)‖ ^ p ∂P ≤ C₀ ^ p * ∫ ω, (1 + ‖X ω‖) ^ p ∂P :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hC₀ _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))).mp hlin
  have h1X_lp : (∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) ≤ 1 + LpNorm P p X := by
    have heq : (∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) = LpNorm P p (fun ω ↦ 1 + ‖X ω‖) := by
      rw [LpNorm_def]
      congr 1
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg (by positivity)])
    rw [heq]
    have htri := LpNorm_add_le hp (memLp_const (1 : ℝ)) hX_memLp.norm
    have h1 : LpNorm P p (fun _ : Ω ↦ (1 : ℝ)) = 1 := by
      rw [LpNorm_const hp0]
      norm_num
    have h2 : LpNorm P p (fun ω ↦ ‖X ω‖) = LpNorm P p X := by
      simp [LpNorm_def]
    linarith
  rw [LpNorm_def]
  calc
    (∫ ω, ‖H (ξ₁ ω) (X ω)‖ ^ p ∂P) ^ (1 / p)
      ≤ (C₀ ^ p * ∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hmom (by positivity)
    _ = C₀ * (∫ ω, (1 + ‖X ω‖) ^ p ∂P) ^ (1 / p) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hC₀ _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _),
          one_div, Real.rpow_rpow_inv hC₀ hp0.ne']
    _ ≤ C₀ * (1 + LpNorm P p X) := mul_le_mul_of_nonneg_left h1X_lp hC₀

/-- `p`-th moment bound for `ω ↦ H (ξ₁ ω) (X ω)` when `X ∈ L^p(P)` is independent of `ξ₁ ~ μ`. -/
theorem integral_rpow_norm_H_comp_of_indep
    {Ω τ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace τ]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure τ}
    {d : ℕ} {L : τ → ℝ} {K p : ℝ}
    {H : τ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ξ₁ : Ω → τ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hp : 1 ≤ p) (hH : InClassA μ L K p H) (hL : MemLp L (ENNReal.ofReal p) μ)
    (hX_meas : Measurable X) (hX_memLp : MemLp X (ENNReal.ofReal p) P)
    (hξ₁_meas : Measurable ξ₁) (hξ₁_map : P.map ξ₁ = μ)
    (hIndep : IndepFun X ξ₁ P) :
    ∫ ω, ‖H (ξ₁ ω) (X ω)‖ ^ p ∂P ≤
      (2 : ℝ) ^ (p - 1) * (max (K ^ (1 / p)) (LpNorm μ p L)) ^ p *
        (1 + ∫ ω, ‖X ω‖ ^ p ∂P) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hK : 0 ≤ K :=
    le_trans (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hH.origin_moment_le
  set C₀ := max (K ^ (1 / p)) (LpNorm μ p L)
  have hC₀ : 0 ≤ C₀ := le_trans (Real.rpow_nonneg hK _) (le_max_left _ _)
  have hlp := LpNorm_H_comp_of_indep hp hH hL hX_meas hX_memLp hξ₁_meas hξ₁_map hIndep
  rw [← LpNorm_rpow_eq hp0]
  calc
    (LpNorm P p (fun ω ↦ H (ξ₁ ω) (X ω))) ^ p
      ≤ (C₀ * (1 + LpNorm P p X)) ^ p :=
        Real.rpow_le_rpow (LpNorm_nonneg P p _) hlp hp0.le
    _ = C₀ ^ p * (1 + LpNorm P p X) ^ p := Real.mul_rpow hC₀ (by linarith [LpNorm_nonneg P p X])
    _ ≤ C₀ ^ p * ((2 : ℝ) ^ (p - 1) * ((1 : ℝ) ^ p + (LpNorm P p X) ^ p)) :=
        mul_le_mul_of_nonneg_left
          (add_rpow_le_two_rpow_mul hp zero_le_one (LpNorm_nonneg P p X))
          (Real.rpow_nonneg hC₀ _)
    _ = (2 : ℝ) ^ (p - 1) * C₀ ^ p * (1 + ∫ ω, ‖X ω‖ ^ p ∂P) := by
        rw [Real.one_rpow, LpNorm_rpow_eq hp0]
        ring

end Papers.arxiv_2405_20481

end
