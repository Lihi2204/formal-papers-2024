module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2403_03537.MethodOfTypes

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Stochastic Orders, Quadratic Stochastic Taylor Expansion, and Empirical Simplex CLT

Formalizes stochastic orders $o_P$ / $O_P$, tightness, Slutsky transfer (`intro.tex`, lines 98–105),
second-order stochastic Taylor expansion (`apdxA_divcon.tex`, `Proposition \ref{rvprop}`), and the
multivariate CLT for empirical simplex coordinates (`apdxA_divcon.tex`,
`\eqref{eq:rviid}`–`\eqref{eq:ts4a}`) for `arXiv:2403.03537`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_03537

/-! ### 1. Stochastic Orders `o_P` and `O_P` -/

section StochasticOrders

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Type*} [SeminormedAddCommGroup E]

/-- Stochastic little-$o$ relation $X_n = o_P(a_n)$ across probability spaces `(Ω n, P n)`:
for every `ε > 0`, `(P n).real {ω | ε < ‖X n ω‖ / a n} → 0` as `n → ∞`. -/
def IsLittleOInProb (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n ↦ (P n).real { ω | ε < ‖X n ω‖ / a n }) Filter.atTop (𝓝 0)

/-- Definitional expansion of `IsLittleOInProb`. -/
theorem isLittleOInProb_def (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) :
    IsLittleOInProb P X a = (∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun n ↦ (P n).real { ω | ε < ‖X n ω‖ / a n }) Filter.atTop (𝓝 0)) := by
  rw [IsLittleOInProb]

/-- Stochastic big-$O$ relation $X_n = O_P(a_n)$ across probability spaces `(Ω n, P n)`:
for every `ε > 0`, there exist `M > 0` and `N : ℕ` such that for all `n ≥ N`,
`(P n).real {ω | M < ‖X n ω‖ / a n} ≤ ε`. -/
def IsBigOInProb (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N, (P n).real { ω | M < ‖X n ω‖ / a n } ≤ ε

/-- Definitional expansion of `IsBigOInProb`. -/
theorem isBigOInProb_def (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → E) (a : ℕ → ℝ) :
    IsBigOInProb P X a = (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N,
      (P n).real { ω | M < ‖X n ω‖ / a n } ≤ ε) := by
  rw [IsBigOInProb]

/-- Eventual congruence of `IsLittleOInProb` in both the random sequence and the scaling rate. -/
theorem IsLittleOInProb.congr_eventually {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} {a b : ℕ → ℝ} (hX : IsLittleOInProb P X a)
    (hXY : ∀ᶠ n in atTop, (∀ ω, X n ω = Y n ω) ∧ a n = b n) : IsLittleOInProb P Y b :=
  fun ε hε ↦ (hX ε hε).congr' <|
    hXY.mono fun n ⟨hx, ha⟩ ↦ by dsimp only; congr 1; ext ω; simp [hx ω, ha]

/-- Eventual congruence of `IsBigOInProb` in both the random sequence and the scaling rate. -/
theorem IsBigOInProb.congr_eventually {P : (n : ℕ) → Measure (Ω n)}
    {X Y : (n : ℕ) → Ω n → E} {a b : ℕ → ℝ} (hX : IsBigOInProb P X a)
    (hXY : ∀ᶠ n in atTop, (∀ ω, X n ω = Y n ω) ∧ a n = b n) : IsBigOInProb P Y b := fun ε hε ↦ by
  obtain ⟨M, hM, N₁, hN₁⟩ := hX ε hε; obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hXY
  refine ⟨M, hM, max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hx, ha⟩ := hN₂ n (le_of_max_le_right hn)
  rw [show { ω : Ω n | M < ‖Y n ω‖ / b n } = { ω : Ω n | M < ‖X n ω‖ / a n } by
    ext ω; simp [hx ω, ha]]
  exact hN₁ n (le_of_max_le_left hn)

/-- Negation stability of `IsLittleOInProb`. -/
theorem IsLittleOInProb.neg {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ}
    (hX : IsLittleOInProb P X a) : IsLittleOInProb P (fun n ω ↦ -X n ω) a := by
  simpa [IsLittleOInProb] using hX

/-- Negation stability of `IsBigOInProb`. -/
theorem IsBigOInProb.neg {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ}
    (hX : IsBigOInProb P X a) : IsBigOInProb P (fun n ω ↦ -X n ω) a := by
  simpa [IsBigOInProb] using hX

private lemma add_div_subset {α F : Type*} [SeminormedAddCommGroup F] (u v : α → F) (c r : ℝ)
    (hc : 0 < c) :
    { ω | c < ‖u ω + v ω‖ / r } ⊆ { ω | c / 2 < ‖u ω‖ / r } ∪ { ω | c / 2 < ‖v ω‖ / r } :=
  fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt r 0 with hr | hr
    · exact False.elim
        (not_le_of_gt (hc.trans hω) (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hr))
    · by_contra! hnot
      have htri : ‖u ω + v ω‖ / r ≤ ‖u ω‖ / r + ‖v ω‖ / r := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (norm_add_le (u ω) (v ω)) hr.le
      linarith [hnot.1, hnot.2]

/-- Additive closure of `IsLittleOInProb` at a common rate `a`. -/
theorem IsLittleOInProb.add {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (hX : IsLittleOInProb P X a)
    (hY : IsLittleOInProb P Y a) : IsLittleOInProb P (fun n ω ↦ X n ω + Y n ω) a := fun ε hε ↦
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (add_div_subset (X n) (Y n) ε (a n) hε)).trans
      (measureReal_union_le _ _))
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))

/-- Subtraction closure of `IsLittleOInProb` at a common rate `a`. -/
theorem IsLittleOInProb.sub {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (hX : IsLittleOInProb P X a)
    (hY : IsLittleOInProb P Y a) : IsLittleOInProb P (fun n ω ↦ X n ω - Y n ω) a := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Additive closure of `IsBigOInProb` at a common rate `a`. -/
theorem IsBigOInProb.add {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (hX : IsBigOInProb P X a)
    (hY : IsBigOInProb P Y a) : IsBigOInProb P (fun n ω ↦ X n ω + Y n ω) a := fun ε hε ↦ by
  obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨2 * max M₁ M₂, by positivity, max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub : { ω | 2 * max M₁ M₂ < ‖X n ω + Y n ω‖ / a n } ⊆
      { ω | M₁ < ‖X n ω‖ / a n } ∪ { ω | M₂ < ‖Y n ω‖ / a n } :=
    (add_div_subset (X n) (Y n) (2 * max M₁ M₂) (a n) (by positivity)).trans <|
      Set.union_subset_union
        (fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [le_max_left M₁ M₂])
        (fun _ hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; linarith [le_max_right M₁ M₂])
  calc (P n).real { ω | 2 * max M₁ M₂ < ‖X n ω + Y n ω‖ / a n }
      ≤ (P n).real { ω | M₁ < ‖X n ω‖ / a n } + (P n).real { ω | M₂ < ‖Y n ω‖ / a n } :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₁ n (le_of_max_le_left hn)) (hN₂ n (le_of_max_le_right hn))
    _ = ε := add_halves ε

/-- Subtraction closure of `IsBigOInProb` at a common rate `a`. -/
theorem IsBigOInProb.sub {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X Y : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (hX : IsBigOInProb P X a)
    (hY : IsBigOInProb P Y a) : IsBigOInProb P (fun n ω ↦ X n ω - Y n ω) a := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Constant real scalar multiplication preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.const_smul [NormedSpace ℝ E] {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (c : ℝ) (hX : IsLittleOInProb P X a) :
    IsLittleOInProb P (fun n ω ↦ c • X n ω) a := fun ε hε ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · refine tendsto_const_nhds.congr fun n ↦ ?_; dsimp only
    rw [Set.eq_empty_of_forall_notMem (s := { ω : Ω n | ε < ‖(0 : ℝ) • X n ω‖ / a n })
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq, zero_smul, norm_zero, zero_div] at hω; linarith,
      measureReal_empty]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hX (ε / |c|) (div_pos hε hc_pos)).congr fun n ↦ ?_; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, mul_div_assoc, div_lt_iff₀' hc_pos]

/-- Constant real scalar multiplication preserves `IsBigOInProb`. -/
theorem IsBigOInProb.const_smul [NormedSpace ℝ E] {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (c : ℝ) (hX : IsBigOInProb P X a) :
    IsBigOInProb P (fun n ω ↦ c • X n ω) a := fun ε hε ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨1, zero_lt_one, 0, fun n _ ↦ ?_⟩
    rw [Set.eq_empty_of_forall_notMem (s := { ω : Ω n | (1 : ℝ) < ‖(0 : ℝ) • X n ω‖ / a n })
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq, zero_smul, norm_zero, zero_div] at hω; linarith,
      measureReal_empty]; exact hε.le
  · have hc_pos : 0 < |c| := abs_pos.mpr hc; obtain ⟨M, hM, N, hN⟩ := hX ε hε
    refine ⟨|c| * M, mul_pos hc_pos hM, N, fun n hn ↦ ?_⟩
    rw [show { ω : Ω n | |c| * M < ‖c • X n ω‖ / a n } = { ω : Ω n | M < ‖X n ω‖ / a n } by
      ext ω; simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, mul_div_assoc,
        mul_lt_mul_iff_right₀ hc_pos]]; exact hN n hn

/-- Inverse-rate normalization: if `X = o_P(a)` and `0 < a n` eventually, then
`(a n)⁻¹ • X n = o_P(1)`. -/
theorem IsLittleOInProb.inv_smul_one [NormedSpace ℝ E] {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (hX : IsLittleOInProb P X a)
    (ha : ∀ᶠ n in atTop, 0 < a n) :
    IsLittleOInProb P (fun n ω ↦ (a n)⁻¹ • X n ω) (fun _ ↦ 1) := fun ε hε ↦
  (hX ε hε).congr' <| ha.mono fun n han ↦ by
    dsimp only; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, div_one, norm_smul, norm_inv, Real.norm_of_nonneg han.le,
      inv_mul_eq_div]

/-- Inverse-rate normalization: if `X = O_P(a)` and `0 < a n` eventually, then
`(a n)⁻¹ • X n = O_P(1)`. -/
theorem IsBigOInProb.inv_smul_one [NormedSpace ℝ E] {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Ω n → E} {a : ℕ → ℝ} (hX : IsBigOInProb P X a)
    (ha : ∀ᶠ n in atTop, 0 < a n) :
    IsBigOInProb P (fun n ω ↦ (a n)⁻¹ • X n ω) (fun _ ↦ 1) := fun ε hε ↦ by
  obtain ⟨M, hM, N₁, hN₁⟩ := hX ε hε; obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ha
  refine ⟨M, hM, max N₁ N₂, fun n hn ↦ ?_⟩; have han : 0 < a n := hN₂ n (le_of_max_le_right hn)
  rw [show { ω : Ω n | M < ‖(a n)⁻¹ • X n ω‖ / 1 } = { ω : Ω n | M < ‖X n ω‖ / a n } by
    ext ω; simp only [Set.mem_ofPred_eq, div_one, norm_smul, norm_inv, Real.norm_of_nonneg han.le,
      inv_mul_eq_div]]; exact hN₁ n (le_of_max_le_left hn)

/-- Every `o_P(a_n)` sequence is `O_P(a_n)`. -/
theorem IsLittleOInProb.isBigOInProb {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → E}
    {a : ℕ → ℝ} (hX : IsLittleOInProb P X a) : IsBigOInProb P X a := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hX 1 zero_lt_one).eventually (gt_mem_nhds hε))
  exact ⟨1, zero_lt_one, N, fun n hn ↦ (hN n hn).le⟩

/-- **Rate damping**: if `X = O_P(a)`, `0 < a n` for all `n`, and `a =o[atTop] b`, then
`X = o_P(b)`. -/
theorem isLittleOInProb_of_isBigOInProb_of_isLittleO {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {X : (n : ℕ) → Ω n → E} {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hX : IsBigOInProb P X a) (hab : a =o[atTop] b) :
    IsLittleOInProb P X b := fun ε hε ↦ by
  rw [Metric.tendsto_nhds]; intro γ hγ; obtain ⟨M, hM, N₁, hN₁⟩ := hX (γ / 2) (half_pos hγ)
  let c : ℝ := ε / (2 * M)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hab.bound (by positivity : 0 < c))
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have hsub : { ω : Ω n | ε < ‖X n ω‖ / b n } ⊆ { ω : Ω n | M < ‖X n ω‖ / a n } := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rcases le_or_gt (b n) 0 with hb | hb
    · exact False.elim
        (not_le_of_gt (hε.trans hω) (div_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hb))
    · by_contra! hle
      have han : a n ≤ c * b n := by
        simpa [Real.norm_of_nonneg (ha n).le, Real.norm_of_nonneg hb.le] using
          hN₂ n (le_of_max_le_right hn)
      have hcb : M * (c * b n) = (ε / 2) * b n := by dsimp [c]; field_simp [hM.ne']
      have hdiv : ‖X n ω‖ / b n ≤ ε / 2 := (div_le_iff₀ hb).mpr <|
        ((div_le_iff₀ (ha n)).mp hle).trans ((mul_le_mul_of_nonneg_left han hM.le).trans_eq hcb)
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (hN₁ n (le_of_max_le_left hn))).trans_lt (half_lt_self hγ)

end StochasticOrders

section ScalarStochasticOrders

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- For positive scaling rates `0 < a n`, scalar `IsLittleOInProb P X a` is equivalent to
`(P n).real {ω | ε < |X n ω / a n|} → 0` for all `ε > 0`. -/
theorem isLittleOInProb_real_iff {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → ℝ}
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) : IsLittleOInProb P X a ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real { ω | ε < |X n ω / a n| }) atTop (𝓝 0) :=
  forall₂_congr fun ε _ ↦ by
    simp_rw [show ∀ n, { ω : Ω n | ε < ‖X n ω‖ / a n } = { ω : Ω n | ε < |X n ω / a n| } from
      fun n ↦ by ext ω; simp [abs_div, abs_of_pos (ha n), Real.norm_eq_abs]]

/-- For positive scaling rates `0 < a n`, scalar `IsBigOInProb P X a` is equivalent to uniform
eventually small tail probabilities `(P n).real {ω | M < |X n ω / a n|} ≤ ε`. -/
theorem isBigOInProb_real_iff {P : (n : ℕ) → Measure (Ω n)} {X : (n : ℕ) → Ω n → ℝ}
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) : IsBigOInProb P X a ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ N : ℕ, ∀ n ≥ N,
        (P n).real { ω | M < |X n ω / a n| } ≤ ε :=
  forall₂_congr fun _ _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ forall₂_congr fun n _ ↦ by
      rw [show { ω : Ω n | M < ‖X n ω‖ / a n } = { ω : Ω n | M < |X n ω / a n| } by
        ext ω; simp [abs_div, abs_of_pos (ha n), Real.norm_eq_abs]]

end ScalarStochasticOrders

/-! ### 2. Tightness, Slutsky Transfer, and Second-Order Stochastic Taylor Expansion -/

section TightnessSlutskyAndTaylor

/-- **Tightness of convergent-in-distribution Euclidean sequences**: if
`V : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)` converges in distribution as `n → ∞`, then
`V = O_P(1)`. -/
theorem isBigOInProb_one_of_tendstoInDistribution {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)} {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hVZ : TendstoInDistribution V atTop Z P P') :
    IsBigOInProb P V (fun _ ↦ 1) := fun ε hε ↦ by
  let μZ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨P'.map Z, inferInstance⟩
  let C : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun M ↦ {x | ((M : ℝ) + 1) ≤ ‖x‖}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone C := fun a b hab _ hx ↦ by
    dsimp only [C, Set.mem_ofPred_eq] at hx ⊢
    linarith [show (a : ℝ) ≤ (b : ℝ) from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
      Set.mem_ofPred_eq, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖; exact ⟨M, by linarith⟩
  have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure (EuclideanSpace ℝ (Fin d))) (C M))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μZ : Measure (EuclideanSpace ℝ (Fin d))) _⟩
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  let R : ℝ := (M : ℝ) + 1
  have hlimsup : (atTop.limsup fun n ↦ ((⟨(P n).map (V n), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure _) (C M)) ≤
      (μZ : Measure (EuclideanSpace ℝ (Fin d))) (C M) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hVZ.tendsto (hC_closed M)
  have hlt : (atTop.limsup fun n ↦ ((P n).map (V n)) (C M)) < ENNReal.ofReal ε :=
    hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
  refine ⟨R, by positivity, N, fun n hn ↦ ?_⟩
  have hmap : ((P n).map (V n)) (C M) = (P n) {ω | R ≤ ‖V n ω‖} :=
    Measure.map_apply_of_aemeasurable (hVZ.forall_aemeasurable n) (hC_closed M).measurableSet
  refine (measureReal_mono fun ω hω ↦ ?_).trans (ENNReal.toReal_lt_of_lt_ofReal (hmap ▸ hN n hn)).le
  simp only [Set.mem_ofPred_eq, div_one] at hω ⊢; exact hω.le

/-- **Slutsky perturbation transfer via `IsLittleOInProb`**: if `Y_n → Z` in distribution, each
`X_n` is `(P n)`-almost everywhere measurable, and `X_n - Y_n = o_P(1)`, then `X_n → Z` in
distribution. -/
theorem tendstoInDistribution_of_isLittleOInProb_sub {E Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X Y : (n : ℕ) → Ω n → E} {Z : Ω' → E}
    (hYZ : TendstoInDistribution Y atTop Z P P') (hX : ∀ n, AEMeasurable (X n) (P n))
    (hXY : IsLittleOInProb P (fun n ω ↦ X n ω - Y n ω) (fun _ ↦ 1)) :
    TendstoInDistribution X atTop Z P P' :=
  MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hYZ hX fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, dist_eq_norm, div_one] at hω ⊢; linarith)
      (hXY (ε / 2) (half_pos hε))

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ ℓ : Fin d, v ℓ • EuclideanSpace.single ℓ (1 : ℝ) := by
  ext j
  have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
    (fun ℓ : Fin d ↦ v ℓ • EuclideanSpace.single ℓ (1 : ℝ)) Finset.univ
  change EuclideanSpace.proj j v =
    EuclideanSpace.proj j (∑ ℓ : Fin d, v ℓ • EuclideanSpace.single ℓ (1 : ℝ))
  rw [hproj]; simp [EuclideanSpace.proj, PiLp.single_apply]

private lemma taylorRemainder2_eq_coord_expansion {d : ℕ}
    {Ω_set : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω_set) (ha : a ∈ Ω_set)
    (hg : ContDiffOn ℝ 2 g Ω_set) (x : EuclideanSpace ℝ (Fin d)) :
    g x - (g a + ∑ ℓ : Fin d, fderiv ℝ g a (EuclideanSpace.single ℓ 1) * (x ℓ - a ℓ) +
        (1 / 2 : ℝ) * ∑ ℓ : Fin d, ∑ m : Fin d,
          fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a
            (EuclideanSpace.single ℓ 1) * (x ℓ - a ℓ) * (x m - a m)) =
      ContDiff.taylorRemainder2 g a (x - a) := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g) a :=
    ((hg.contDiffAt (hΩ.mem_nhds ha)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  let h : EuclideanSpace ℝ (Fin d) := x - a
  have hlin : fderiv ℝ g a h =
      ∑ ℓ : Fin d, fderiv ℝ g a (EuclideanSpace.single ℓ 1) * (x ℓ - a ℓ) := by
    conv_lhs => rw [euclideanSpace_eq_sum_single h, map_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hquad : fderiv ℝ (fderiv ℝ g) a h h =
      ∑ ℓ : Fin d, ∑ m : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a
          (EuclideanSpace.single ℓ 1) * (x ℓ - a ℓ) * (x m - a m) := by
    have hfderiv_partial (ℓ m : Fin d) :
        fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a
            (EuclideanSpace.single ℓ 1) =
          fderiv ℝ (fderiv ℝ g) a (EuclideanSpace.single ℓ 1) (EuclideanSpace.single m 1) := by
      let evm := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ))
      have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1))
          (evm.comp (fderiv ℝ (fderiv ℝ g) a)) a := evm.hasFDerivAt.comp a hd2.hasFDerivAt
      rw [hcomp.fderiv]; rfl
    let B := fderiv ℝ (fderiv ℝ g) a
    have hB_right (u : EuclideanSpace ℝ (Fin d)) :
        B u h = ∑ m : Fin d, B u (EuclideanSpace.single m 1) * (x m - a m) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single h, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    let L1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := B.flip h
    have hB_left : B h h = ∑ ℓ : Fin d, B (EuclideanSpace.single ℓ 1) h * (x ℓ - a ℓ) := by
      change L1 h = _
      conv_lhs => rw [euclideanSpace_eq_sum_single h, map_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [show fderiv ℝ (fderiv ℝ g) a h h = B h h from rfl, hB_left]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hB_right (EuclideanSpace.single ℓ 1), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hfderiv_partial ℓ m]; dsimp [B]; ring
  rw [ContDiff.taylorRemainder2_def, add_sub_cancel a x, hlin, hquad, smul_eq_mul]; ring

/-- **Multivariate quadratic stochastic Taylor expansion**: if `X_n = a + O_P(r_n)` in
`EuclideanSpace ℝ (Fin d)` for a positive sequence `r_n → 0` and `g` is `C²` on an open
neighborhood `Ω_set` of `a`, then the second-order Taylor remainder of `g(X_n)` around `a` is
`o_P(r_n^2)`. -/
theorem stochastic_taylor_two {d : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)} {a : EuclideanSpace ℝ (Fin d)} {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hX : IsBigOInProb P (fun n ω ↦ X n ω - a) r)
    {Ω_set : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω_set) (ha : a ∈ Ω_set)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g Ω_set) :
    IsLittleOInProb P
      (fun n ω ↦ g (X n ω) -
        (g a + ∑ ℓ : Fin d, fderiv ℝ g a (EuclideanSpace.single ℓ 1) * (X n ω ℓ - a ℓ) +
          (1 / 2 : ℝ) * ∑ ℓ : Fin d, ∑ m : Fin d,
            fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a
              (EuclideanSpace.single ℓ 1) * (X n ω ℓ - a ℓ) * (X n ω m - a m)))
      (fun n ↦ (r n) ^ 2) := by
  simp_rw [taylorRemainder2_eq_coord_expansion hΩ ha hg]
  obtain ⟨ρ₀, hρ₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ a ha
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) a :=
    ((((hg.contDiffAt (hΩ.mem_nhds ha)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuousAt)
  intro ε hε; rw [Metric.tendsto_nhds]; intro γ hγ
  obtain ⟨M, hM, N₁, hN₁⟩ := hX (γ / 2) (half_pos hγ)
  let η : ℝ := ε / (2 * M ^ 2); have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont2 (2 * η) (by positivity)
  let δ : ℝ := min ρ₀ δ₁; have hδ_pos : 0 < δ := lt_min hρ₀_pos hδ₁_pos
  have hpeano {h : EuclideanSpace ℝ (Fin d)} (hh : ‖h‖ < δ) :
      ‖ContDiff.taylorRemainder2 g a h‖ ≤ η * ‖h‖ ^ 2 := by
    have hseg : segment ℝ a (a + h) ⊆ Ω_set :=
      ((convex_ball a δ).segment_subset (Metric.mem_ball_self hδ_pos)
        (by simpa [dist_eq_norm] using hh)).trans
        ((Metric.ball_subset_ball (min_le_left ρ₀ δ₁)).trans hball_sub)
    have hosc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fderiv ℝ g) (a + t • h) - fderiv ℝ (fderiv ℝ g) a‖ ≤ 2 * η := fun t ht ↦ by
      have hdist : dist (a + t • h) a < δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
          (hh.trans_le (min_le_right ρ₀ δ₁))
      have hb := hδ₁ hdist; rw [dist_eq_norm] at hb; exact hb.le
    exact (ContDiff.norm_taylorRemainder2_le_of_contDiffOn hΩ hg hseg hosc).trans_eq (by ring)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((by simpa using hr_zero.const_mul M : Tendsto (fun n ↦ M * r n) atTop (𝓝 0)).eventually
      (gt_mem_nhds hδ_pos))
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
  have hrn_pos : 0 < r n := hr_pos n
  have hsub : { ω : Ω n | ε < ‖ContDiff.taylorRemainder2 g a (X n ω - a)‖ / (r n) ^ 2 } ⊆
      { ω : Ω n | M < ‖X n ω - a‖ / r n } := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hle
    have hnorm_le : ‖X n ω - a‖ ≤ M * r n := (div_le_iff₀ hrn_pos).mp hle
    have hrem : ‖ContDiff.taylorRemainder2 g a (X n ω - a)‖ ≤ (ε / 2) * (r n) ^ 2 :=
      (hpeano (hnorm_le.trans_lt (hN₂ n (le_of_max_le_right hn)))).trans <|
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
          hη_pos.le).trans_eq (by dsimp [η]; field_simp [hM.ne'])
    linarith [(div_le_iff₀ (sq_pos_of_pos hrn_pos)).mpr hrem]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (hN₁ n (le_of_max_le_left hn))).trans_lt (half_lt_self hγ)

end TightnessSlutskyAndTaylor

/-! ### 3. Multivariate Central Limit Theorem for Empirical Simplex Coordinates -/

section EmpiricalCoordinateCLT

/-- The `(k - 1)`-dimensional Euclidean coordinate vector
$\tilde{\mathbf{P}}_{z^n} = (\tilde{P}_{z^n}(0), \ldots, \tilde{P}_{z^n}(k - 2))^{\mathsf{T}}$ of
an empirical type for `2 ≤ k`. -/
def empiricalCoordVec {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (z : Fin n → Fin k) :
    EuclideanSpace ℝ (Fin (k - 1)) :=
  (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦
    (empiricalPMF (by omega) n z ⟨i.val, by omega⟩).toReal

/-- Definitional expansion of `empiricalCoordVec`. -/
theorem empiricalCoordVec_def {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (z : Fin n → Fin k) :
    empiricalCoordVec hk n z = (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦
      (empiricalPMF (by omega) n z ⟨i.val, by omega⟩).toReal := by rw [empiricalCoordVec]

@[simp, grind =]
theorem empiricalCoordVec_apply {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (z : Fin n → Fin k)
    (i : Fin (k - 1)) :
    empiricalCoordVec hk n z i = (empiricalPMF (by omega) n z ⟨i.val, by omega⟩).toReal := by
  simp [empiricalCoordVec]

/-- For `1 ≤ n`, coordinate `i` of `empiricalCoordVec hk n z` equals
`empiricalCount z ⟨i.val, _⟩ / n`. -/
theorem empiricalCoordVec_apply_of_one_le {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    (z : Fin n → Fin k) (i : Fin (k - 1)) :
    empiricalCoordVec hk n z i = (empiricalCount z ⟨i.val, by omega⟩ : ℝ) / (n : ℝ) :=
  toReal_empiricalPMF_apply_of_one_le (by omega) hn z ⟨i.val, by omega⟩

/-- The `(k - 1)`-dimensional Euclidean coordinate vector
$\mathbf{P} = (P_0, \ldots, P_{k - 2})^{\mathsf{T}}$ of `P : PMF (Fin k)`. -/
def pmfCoordVec {k : ℕ} (P : PMF (Fin k)) : EuclideanSpace ℝ (Fin (k - 1)) :=
  (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦ (P ⟨i.val, by omega⟩).toReal

/-- Definitional expansion of `pmfCoordVec`. -/
theorem pmfCoordVec_def {k : ℕ} (P : PMF (Fin k)) : pmfCoordVec P =
    (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm fun i ↦ (P ⟨i.val, by omega⟩).toReal := by
  rw [pmfCoordVec]

@[simp, grind =]
theorem pmfCoordVec_apply {k : ℕ} (P : PMF (Fin k)) (i : Fin (k - 1)) :
    pmfCoordVec P i = (P ⟨i.val, by omega⟩).toReal := by simp [pmfCoordVec]

/-- The `(k - 1) × (k - 1)` categorical covariance matrix $\Sigma_{\mathbf{P}}^{-1}$ with diagonal
entries $P_i(1 - P_i)$ and off-diagonal entries $-P_i P_j$. -/
def categoricalCovMatrix {k : ℕ} (P : PMF (Fin k)) : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
  fun i j ↦ if i = j then (P ⟨i.val, by omega⟩).toReal * (1 - (P ⟨i.val, by omega⟩).toReal)
    else -(P ⟨i.val, by omega⟩).toReal * (P ⟨j.val, by omega⟩).toReal

/-- Definitional expansion of `categoricalCovMatrix`. -/
theorem categoricalCovMatrix_def {k : ℕ} (P : PMF (Fin k)) : categoricalCovMatrix P = fun i j ↦
    if i = j then (P ⟨i.val, by omega⟩).toReal * (1 - (P ⟨i.val, by omega⟩).toReal)
    else -(P ⟨i.val, by omega⟩).toReal * (P ⟨j.val, by omega⟩).toReal := by
  ext i j; simp [categoricalCovMatrix]

@[simp, grind =]
theorem categoricalCovMatrix_apply {k : ℕ} (P : PMF (Fin k)) (i j : Fin (k - 1)) :
    categoricalCovMatrix P i j =
      if i = j then (P ⟨i.val, by omega⟩).toReal * (1 - (P ⟨i.val, by omega⟩).toReal)
      else -(P ⟨i.val, by omega⟩).toReal * (P ⟨j.val, by omega⟩).toReal := by
  simp [categoricalCovMatrix]

/-- Diagonal entry of `categoricalCovMatrix P`. -/
theorem categoricalCovMatrix_apply_self {k : ℕ} (P : PMF (Fin k)) (i : Fin (k - 1)) :
    categoricalCovMatrix P i i =
      (P ⟨i.val, by omega⟩).toReal * (1 - (P ⟨i.val, by omega⟩).toReal) := by simp

/-- Off-diagonal entry of `categoricalCovMatrix P` for `i ≠ j`. -/
theorem categoricalCovMatrix_apply_of_ne {k : ℕ} (P : PMF (Fin k)) {i j : Fin (k - 1)}
    (hij : i ≠ j) : categoricalCovMatrix P i j =
      -(P ⟨i.val, by omega⟩).toReal * (P ⟨j.val, by omega⟩).toReal := by simp [hij]

/-- The categorical covariance matrix `categoricalCovMatrix P` is symmetric. -/
theorem isSymm_categoricalCovMatrix {k : ℕ} (P : PMF (Fin k)) :
    (categoricalCovMatrix P).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.transpose_apply, hij, Ne.symm hij]; ring

private def categoricalIndicatorVec {k : ℕ} (hk : 2 ≤ k) (a : Fin k) :
    EuclideanSpace ℝ (Fin (k - 1)) :=
  (WithLp.equiv 2 (Fin (k - 1) → ℝ)).symm (fun i ↦ if a = ⟨i.val, by omega⟩ then (1 : ℝ) else 0)

private lemma memLp_categoricalIndicatorVec_eval {k : ℕ} (hk : 2 ≤ k) (P : PMF (Fin k)) :
    MemLp (fun ω : ℕ → Fin k ↦ categoricalIndicatorVec hk (ω 0)) 2
      (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) := by
  refine MemLp.of_bound ((measurable_of_countable (categoricalIndicatorVec hk)).comp
    (measurable_pi_apply 0)).aestronglyMeasurable (k : ℝ) (ae_of_all _ fun ω ↦ ?_)
  have hsq : ‖categoricalIndicatorVec hk (ω 0)‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i : Fin (k - 1), ‖categoricalIndicatorVec hk (ω 0) i‖ ^ 2
        ≤ ∑ _i : Fin (k - 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            dsimp [categoricalIndicatorVec]; split_ifs <;> norm_num
      _ = ((k - 1 : ℕ) : ℝ) := by simp
      _ ≤ (k : ℝ) ^ 2 := by
            have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; nlinarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma integral_categoricalIndicatorVec_eval {k : ℕ} (hk : 2 ≤ k) (P : PMF (Fin k)) :
    ∫ ω, categoricalIndicatorVec hk (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ P.toMeasure) =
      pmfCoordVec P := by
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure; ext i
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    ((memLp_categoricalIndicatorVec_eval hk P).integrable one_le_two)
  change EuclideanSpace.proj i (∫ ω, categoricalIndicatorVec hk (ω 0) ∂μ_inf) = pmfCoordVec P i
  rw [← hproj]
  let fi : Fin k → ℝ := fun a ↦ categoricalIndicatorVec hk a i
  have hmap_int : ∫ ω, fi (ω 0) ∂μ_inf = ∫ a, fi a ∂(μ_inf.map (Function.eval 0)) :=
    (integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_countable fi).aestronglyMeasurable).symm
  change ∫ ω, fi (ω 0) ∂μ_inf = pmfCoordVec P i
  rw [hmap_int, (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.toMeasure) 0).map_eq,
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, measureReal_def, pmfCoordVec_apply]
  simp_rw [fun a : Fin k ↦ PMF.toMeasure_apply_singleton P a (measurableSet_singleton a),
    fi, categoricalIndicatorVec]
  change (∑ a : Fin k, (P a).toReal * if a = ⟨i.val, _⟩ then (1 : ℝ) else 0) = _; simp

private lemma covMatrix_categoricalIndicatorVec_eval {k : ℕ} (hk : 2 ≤ k) (P : PMF (Fin k)) :
    TauCeti.covMatrix ((Measure.infinitePi fun _ : ℕ ↦ P.toMeasure).map
      (fun ω : ℕ → Fin k ↦ categoricalIndicatorVec hk (ω 0))) = categoricalCovMatrix P := by
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  ext i j; rw [covMatrix_map_apply (memLp_categoricalIndicatorVec_eval hk P) i j]
  let f : Fin k → ℝ := fun a ↦ if a = ⟨i.val, by omega⟩ then 1 else 0
  let g : Fin k → ℝ := fun a ↦ if a = ⟨j.val, by omega⟩ then 1 else 0
  have hcov_map : cov[fun ω : ℕ → Fin k ↦ categoricalIndicatorVec hk (ω 0) i,
        fun ω : ℕ → Fin k ↦ categoricalIndicatorVec hk (ω 0) j; μ_inf] =
      cov[f, g; P.toMeasure] := by
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.toMeasure) 0).map_eq,
      covariance_map_fun (measurable_of_countable f).aestronglyMeasurable
        (measurable_of_countable g).aestronglyMeasurable (measurable_pi_apply 0).aemeasurable]; rfl
  have hsing (a : Fin k) : P.toMeasure.real {a} = (P a).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton P a (measurableSet_singleton a)]
  have hint_f : ∫ a, f a ∂P.toMeasure = (P ⟨i.val, by omega⟩).toReal := by
    rw [integral_fintype Integrable.of_finite]; simp [f, smul_eq_mul, hsing]
  have hint_g : ∫ a, g a ∂P.toMeasure = (P ⟨j.val, by omega⟩).toReal := by
    rw [integral_fintype Integrable.of_finite]; simp [g, smul_eq_mul, hsing]
  rw [hcov_map, covariance, hint_f, hint_g, integral_fintype Integrable.of_finite]
  set pi := (P ⟨i.val, by omega⟩).toReal; set pj := (P ⟨j.val, by omega⟩).toReal
  simp_rw [smul_eq_mul, hsing]
  have hexp : (∑ a : Fin k, (P a).toReal * ((f a - pi) * (g a - pj))) =
      (∑ a : Fin k, (P a).toReal * (f a * g a)) - pi * pj := by
    have hlin : (∑ a : Fin k, (P a).toReal * ((f a - pi) * (g a - pj))) =
        (∑ a : Fin k, (P a).toReal * (f a * g a)) - pj * (∑ a : Fin k, (P a).toReal * f a) -
          pi * (∑ a : Fin k, (P a).toReal * g a) + (pi * pj) * ∑ a : Fin k, (P a).toReal := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, show ∑ a : Fin k, (P a).toReal * f a = pi by simp [f, pi],
      show ∑ a : Fin k, (P a).toReal * g a = pj by simp [g, pj], PMF.sum_toReal_eq_one]; ring
  rw [hexp, categoricalCovMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    simp_rw [show ∀ a : Fin k, f a * g a = f a from fun a ↦ by dsimp [f, g]; split_ifs <;> ring]
    rw [show ∑ a : Fin k, (P a).toReal * f a = pi by simp [f, pi]]; ring
  · have hne_fin : (⟨i.val, by omega⟩ : Fin k) ≠ ⟨j.val, by omega⟩ := fun h ↦
      hij (Fin.ext (congrArg (fun x : Fin k ↦ x.val) h))
    have hfg : ∀ a : Fin k, f a * g a = 0 := fun a ↦ by
      dsimp [f, g]; by_cases hai : a = ⟨i.val, by omega⟩
      · subst hai; simp [hne_fin]
      · simp [hai]
    simp [hij, hfg, pi, pj]

/-- The categorical covariance matrix `categoricalCovMatrix P` is symmetric positive
semidefinite. -/
theorem posSemidef_categoricalCovMatrix {k : ℕ} (P : PMF (Fin k)) :
    (categoricalCovMatrix P).PosSemidef := by
  rcases lt_or_ge k 2 with hk | hk
  · have : IsEmpty (Fin (k - 1)) := by rw [Fin.isEmpty_iff]; omega
    exact ⟨isSymm_categoricalCovMatrix P, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
  · exact covMatrix_categoricalIndicatorVec_eval hk P ▸
      posSemidef_covMatrix_map (memLp_categoricalIndicatorVec_eval hk P)

private lemma infinitePi_map_prefix {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun (ω : ℕ → α) (ℓ : Fin n) ↦ ω ℓ.val) =
      Measure.pi (fun _ : Fin n ↦ μ) := by
  let e : Fin n ≃ Finset.range n :=
    { toFun := fun ℓ ↦ ⟨ℓ.val, Finset.mem_range.mpr ℓ.isLt⟩
      invFun := fun j ↦ ⟨j.val, Finset.mem_range.mp j.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let g : (Finset.range n → α) → (Fin n → α) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Finset.range n ↦ α) e).symm
  have hcomp : (fun (ω : ℕ → α) (ℓ : Fin n) ↦ ω ℓ.val) = g ∘ (Finset.range n).restrict := rfl
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply j.1), Measure.infinitePi_map_restrict]
  exact (measurePreserving_piCongrLeft (fun _ : Finset.range n ↦ μ) e).symm.map_eq

/-- **Multivariate central limit theorem for empirical simplex coordinates**: for `2 ≤ k` and any
distribution `P : PMF (Fin k)`, the scaled coordinate fluctuations
`√n • (empiricalCoordVec hk n z - pmfCoordVec P)` under `P^n` converge in distribution as `n → ∞`
to `multivariateGaussian 0 (categoricalCovMatrix P)`. -/
theorem tendstoInDistribution_sqrt_smul_empiricalCoordVec_sub {k : ℕ} (hk : 2 ≤ k)
    (P : PMF (Fin k)) :
    TendstoInDistribution
      (fun n (z : Fin n → Fin k) ↦ √(n : ℝ) • (empiricalCoordVec hk n z - pmfCoordVec P))
      atTop id (fun n ↦ Measure.pi fun _ : Fin n ↦ P.toMeasure)
      (multivariateGaussian 0 (categoricalCovMatrix P)) := by
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ P.toMeasure
  let X (m : ℕ) (ω : ℕ → Fin k) : EuclideanSpace ℝ (Fin (k - 1)) :=
    categoricalIndicatorVec hk (ω m)
  have heval_indep : iIndepFun (fun m (ω : ℕ → Fin k) ↦ ω m) μ_inf := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun m ↦ measurable_pi_apply m),
      show (fun (ω : ℕ → Fin k) m ↦ ω m) = id from rfl, Measure.map_id]
    exact congrArg Measure.infinitePi
      (funext fun m ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.toMeasure) m).map_eq.symm)
  have hindep : iIndepFun X μ_inf :=
    heval_indep.comp (fun _ ↦ categoricalIndicatorVec hk) (fun _ ↦ measurable_of_countable _)
  have hident (m : ℕ) : IdentDistrib (X m) (X 0) μ_inf μ_inf :=
    (⟨(measurable_pi_apply m).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.toMeasure) m).map_eq.trans
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.toMeasure) 0).map_eq.symm⟩ :
      IdentDistrib (Function.eval m) (Function.eval 0) μ_inf μ_inf).comp
      (measurable_of_countable (categoricalIndicatorVec hk))
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin (k - 1)) → EuclideanSpace ℝ (Fin (k - 1)))
      (multivariateGaussian 0 (TauCeti.covMatrix (μ_inf.map (X 0))))
      (multivariateGaussian 0 (categoricalCovMatrix P)) :=
    covMatrix_categoricalIndicatorVec_eval hk P ▸ HasLaw.id
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hindep hident (memLp_categoricalIndicatorVec_eval hk P) hZ
  rw [integral_categoricalIndicatorVec_eval hk P] at hclt
  let F (n : ℕ) (z : Fin n → Fin k) : EuclideanSpace ℝ (Fin (k - 1)) :=
    √(n : ℝ) • (empiricalCoordVec hk n z - pmfCoordVec P)
  have hF_meas (n : ℕ) : Measurable (F n) := measurable_of_countable (F n)
  have hpt (n : ℕ) (ω : ℕ → Fin k) :
      (√(n : ℝ))⁻¹ • (∑ m ∈ Finset.range n, X m ω - (n : ℝ) • pmfCoordVec P) =
        F n (fun ℓ : Fin n ↦ ω ℓ.val) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsum_eq : ∑ m ∈ Finset.range n, X m ω =
          (n : ℝ) • empiricalCoordVec hk n (fun ℓ : Fin n ↦ ω ℓ.val) := by
        ext i
        have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun m ↦ X m ω) (Finset.range n)
        change EuclideanSpace.proj i (∑ m ∈ Finset.range n, X m ω) = _
        rw [hproj]
        change ∑ m ∈ Finset.range n, (X m ω) i =
          (n : ℝ) * empiricalCoordVec hk n (fun ℓ : Fin n ↦ ω ℓ.val) i
        dsimp only [X, categoricalIndicatorVec]
        rw [empiricalCoordVec_apply_of_one_le hk hn, mul_div_cancel₀ _ hn_pos.ne',
          cast_empiricalCount_eq_sum_ite]
        exact (Fin.sum_univ_eq_sum_range
          (fun m ↦ if ω m = ⟨i.val, by omega⟩ then (1 : ℝ) else 0) n).symm
      have hsqrt : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
        calc (√(n : ℝ))⁻¹ * (n : ℝ) = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = √(n : ℝ) := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hn_pos).ne' _
      rw [hsum_eq, ← smul_sub, smul_smul, hsqrt]
  refine ⟨fun n ↦ (hF_meas n).aemeasurable, aemeasurable_id,
    hclt.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  change μ_inf.map (fun ω ↦ (√(n : ℝ))⁻¹ •
      (∑ m ∈ Finset.range n, X m ω - (n : ℝ) • pmfCoordVec P)) =
    (Measure.pi fun _ : Fin n ↦ P.toMeasure).map (F n)
  simp_rw [hpt]
  change μ_inf.map ((F n) ∘ fun (ω : ℕ → Fin k) (ℓ : Fin n) ↦ ω ℓ.val) = _
  rw [← Measure.map_map (hF_meas n) (measurable_pi_iff.mpr fun ℓ ↦ measurable_pi_apply ℓ.val),
    infinitePi_map_prefix P.toMeasure n]

/-- **$\sqrt{n}$-rate stochastic boundedness of empirical simplex coordinates**: for `2 ≤ k` and
any `P : PMF (Fin k)`, `empiricalCoordVec hk n z - pmfCoordVec P = O_P(1 / √n)`. -/
theorem isBigOInProb_empiricalCoordVec_sub {k : ℕ} (hk : 2 ≤ k) (P : PMF (Fin k)) :
    IsBigOInProb (fun n ↦ Measure.pi fun _ : Fin n ↦ P.toMeasure)
      (fun n z ↦ empiricalCoordVec hk n z - pmfCoordVec P) (fun n ↦ 1 / √(n : ℝ)) := fun ε hε ↦ by
  obtain ⟨M, hM, N, hN⟩ := isBigOInProb_one_of_tendstoInDistribution
    (tendstoInDistribution_sqrt_smul_empiricalCoordVec_sub hk P) ε hε
  refine ⟨M, hM, max N 1, fun n hn ↦ ?_⟩
  have hsqrt_pos : 0 < √(n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.one_pos.trans_le (le_of_max_le_right hn)))
  rw [show { z : Fin n → Fin k |
        M < ‖empiricalCoordVec hk n z - pmfCoordVec P‖ / (1 / √(n : ℝ)) } =
      { z : Fin n → Fin k |
        M < ‖√(n : ℝ) • (empiricalCoordVec hk n z - pmfCoordVec P)‖ / 1 } by
    ext z; simp only [Set.mem_ofPred_eq, div_one, norm_smul, Real.norm_of_nonneg hsqrt_pos.le,
      one_div, div_inv_eq_mul, mul_comm]]
  exact hN n (le_of_max_le_left hn)

/-- Strictly-positive-rate companion to `isBigOInProb_empiricalCoordVec_sub` using
`r n = if n = 0 then 1 else 1 / √n` (directly composable with `stochastic_taylor_two`). -/
theorem isBigOInProb_empiricalCoordVec_sub_posRate {k : ℕ} (hk : 2 ≤ k) (P : PMF (Fin k)) :
    IsBigOInProb (fun n ↦ Measure.pi fun _ : Fin n ↦ P.toMeasure)
      (fun n z ↦ empiricalCoordVec hk n z - pmfCoordVec P)
      (fun n ↦ if n = 0 then 1 else 1 / √(n : ℝ)) :=
  (isBigOInProb_empiricalCoordVec_sub hk P).congr_eventually <|
    (eventually_ge_atTop 1).mono fun n hn ↦ ⟨fun _ ↦ rfl, by simp [show n ≠ 0 by omega]⟩

end EmpiricalCoordinateCLT

/-! ### 4. Joint Non-Vacuity Witness on the Ternary Alphabet `Fin 3` -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on the ternary alphabet `Fin 3`: exhibits a strictly
positive distribution `P : PMF (Fin 3)` (`∀ i, P i ≠ 0`) with nontrivial coordinate mean
`pmfCoordVec P ≠ 0` and positive diagonal covariance, together with a smooth nonlinear test
function `g : EuclideanSpace ℝ (Fin 2) → ℝ` on an open neighborhood of `pmfCoordVec P`, jointly
satisfying boundary concentration, empirical coordinate CLT, `O_P(1 / √n)` concentration, and
second-order stochastic Taylor remainder `o_P(1 / (n + 1))`. -/
theorem exists_empiricalTypes_clt_and_taylor_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : PMF (Fin 3)) (g : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ i : Fin 3, P i ≠ 0) ∧ pmfCoordVec P ≠ 0 ∧ 0 < categoricalCovMatrix P 0 0 ∧
        ContDiffOn ℝ 2 g Set.univ ∧
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P.toMeasure).real
          { z : Fin n → Fin 3 | ∃ i : Fin 3, empiricalPMF (by omega) n z i = 0 }) atTop (𝓝 0) ∧
        TendstoInDistribution (fun n (z : Fin n → Fin 3) ↦
            √(n : ℝ) • (empiricalCoordVec (by omega) n z - pmfCoordVec P))
          atTop id (fun n ↦ Measure.pi fun _ : Fin n ↦ P.toMeasure)
          (multivariateGaussian 0 (categoricalCovMatrix P)) ∧
        IsLittleOInProb (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
          (fun n z ↦
            let Xn := empiricalCoordVec (by omega) (n + 1) z; let a := pmfCoordVec P
            g Xn - (g a + ∑ ℓ : Fin 2, fderiv ℝ g a (EuclideanSpace.single ℓ 1) * (Xn ℓ - a ℓ) +
              (1 / 2 : ℝ) * ∑ ℓ : Fin 2, ∑ m : Fin 2,
                fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single m 1)) a
                  (EuclideanSpace.single ℓ 1) * (Xn ℓ - a ℓ) * (Xn m - a m)))
          (fun n ↦ (1 / √((n + 1 : ℕ) : ℝ)) ^ 2) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0⟩
  let w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  have hw_sum : ∑ i : Fin 3, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [w],
      Fin.sum_univ_three]; norm_num [w]
  let P : PMF (Fin 3) := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) hw_sum
  have hP_ne (i : Fin 3) : P i ≠ 0 := by
    change ENNReal.ofReal (w i) ≠ 0; fin_cases i <;> norm_num [w]
  have hP0_real : (P 0).toReal = 1 / 2 := by
    change (ENNReal.ofReal (w 0)).toReal = 1 / 2; norm_num [w]
  have hcoord_ne : pmfCoordVec P ≠ 0 := fun h ↦ by
    have h0 : pmfCoordVec P 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [pmfCoordVec_apply] at h0; change (P 0).toReal = 0 at h0; linarith [hP0_real]
  have hcov_pos : 0 < categoricalCovMatrix P 0 0 := by
    rw [categoricalCovMatrix_apply_self]; change 0 < (P 0).toReal * (1 - (P 0).toReal)
    linarith [show (P 0).toReal * (1 - (P 0).toReal) = 1 / 4 by rw [hP0_real]; ring]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 3 + x 0 * x 1 ^ 2
  have hg_smooth : ContDiff ℝ 2 g := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact ((p0.contDiff.pow 3).add (p0.contDiff.mul (p1.contDiff.pow 2)) :
      ContDiff ℝ 2 fun x ↦ (p0 x) ^ 3 + p0 x * (p1 x) ^ 2)
  let r : ℕ → ℝ := fun n ↦ 1 / √((n + 1 : ℕ) : ℝ)
  have hr_pos (n : ℕ) : 0 < r n := one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa [r, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp <|
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hbigO_shift : IsBigOInProb (fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ P.toMeasure)
      (fun n z ↦ empiricalCoordVec (by omega) (n + 1) z - pmfCoordVec P) r := fun ε hε ↦ by
    obtain ⟨M, hM, N, hN⟩ := isBigOInProb_empiricalCoordVec_sub (by omega : 2 ≤ 3) P ε hε
    exact ⟨M, hM, N, fun n hn ↦ hN (n + 1) (by omega)⟩
  exact ⟨hnt, P, g, hP_ne, hcoord_ne, hcov_pos, hg_smooth.contDiffOn,
    tendsto_measureReal_pi_exists_empiricalPMF_eq_zero (by omega) hP_ne,
    tendstoInDistribution_sqrt_smul_empiricalCoordVec_sub (by omega) P,
    stochastic_taylor_two hr_pos hr_zero hbigO_shift isOpen_univ (Set.mem_univ _)
      hg_smooth.contDiffOn⟩

end NonVacuityWitness

end Papers.arxiv_2403_03537
end
