module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Frechet
public import Papers.arxiv_2403_16590.Identifiability

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2403_16590.StationarityUniqueness
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Davis–Resnick Super-Efficient Estimator for Stationary Max-ARMA(p, q) Processes

Formalizes the Davis–Resnick (1989) properties and super-efficient estimator
(`Sections/inference.tex`, §5.2, lines 59–62, `arXiv:2403.16590v1`):
conditional transition in `Max-ARMA(1, 0)`, almost-sure ratio lower bound, `davisResnickEst`,
positive attaining probability, geometric rate of convergence, and convergence in probability.
No errata in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Fréchet Tail Helpers and Max-ARMA(1, 0) Conditional Transition -/

section HelpersAndOneZero

private lemma frechet_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {s : ℝ}
    (hY : HasLaw Y (frechetScaleMeasure 1 s) P) : ∀ᵐ ω ∂P, 0 < Y ω := by
  refine ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top P _)).mp ?_)
  rw [show {ω | ¬ 0 < Y ω} = {ω | Y ω ≤ 0} by ext ω; simp,
    hY.measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
  change (frechetScaleMeasure 1 s).real (Set.Iic 0) = 0
  rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]

private lemma frechet_measureReal_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hY : HasLaw Y (frechetScaleMeasure 1 s) P) : P.real {ω | Y ω ≤ c} = Real.exp (-s / c) := by
  rw [hY.measureReal_eq (p := fun y ↦ y ≤ c) measurableSet_Iic]
  let _ := isProbabilityMeasure_frechetScaleMeasure one_pos hs
  change (frechetScaleMeasure 1 s).real (Set.Iic c) = _
  rw [← cdf_eq_real, cdf_frechetScaleMeasure_of_pos one_pos hs hc, Real.rpow_neg_one, inv_div]
  congr 2; ring

private lemma frechet_measureReal_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hY : HasLaw Y (frechetScaleMeasure 1 s) P) :
    P.real {ω | c < Y ω} = 1 - Real.exp (-s / c) := by
  rw [show {ω | c < Y ω} = (Y ⁻¹' Set.Iic c)ᶜ by ext ω; simp,
    measureReal_compl₀ (hY.aemeasurable.nullMeasurableSet_preimage measurableSet_Iic),
    probReal_univ]
  exact congrArg (1 - ·) (frechet_measureReal_Iic hs hc hY)

private lemma frechet_measureReal_Ioi_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hY : HasLaw Y (frechetScaleMeasure 1 s) P) : P.real {ω | c < Y ω} ≤ s / c := by
  rw [frechet_measureReal_Ioi hs hc hY, neg_div]; linarith [Real.add_one_le_exp (-(s / c))]

private lemma frechet_measureReal_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b)
    (hY : HasLaw Y (frechetScaleMeasure 1 s) P) :
    P.real {ω | Y ω ∈ Set.Ioc a b} = Real.exp (-s / b) - Real.exp (-s / a) := by
  have hm := hY.aemeasurable.nullMeasurableSet_preimage (s := Set.Ioc a b) measurableSet_Ioc
  have hd : Disjoint (Y ⁻¹' Set.Iic a) (Y ⁻¹' Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
  have h1 : P.real (Y ⁻¹' Set.Iic a) + P.real (Y ⁻¹' Set.Ioc a b) =
      P.real (Y ⁻¹' Set.Iic b) := by
    rw [← measureReal_union₀ hm hd.aedisjoint, ← Set.preimage_union,
      Set.Iic_union_Ioc_eq_Iic hab.le]
  change P.real {ω | Y ω ≤ a} + P.real {ω | Y ω ∈ Set.Ioc a b} = P.real {ω | Y ω ≤ b} at h1
  linarith [frechet_measureReal_Iic hs ha hY, frechet_measureReal_Iic hs (ha.trans hab) hY]

/-- For a stationary `Max-ARMA(1, 0)` process (`X_{t+1} = max(α_1 X_t, Z_{t+1})`) with
`Fréchet(σ)` marginals, `P(X_{t+1} = α_1 X_t | X_t > u) → 1` as `u → ∞`. -/
theorem tendsto_prob_eq_alpha_mul_given_gt_one_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : ℤ → Ω → ℝ} {α : Fin 1 → ℝ} {β : Fin 1 → ℝ} {γ σ : ℝ}
    (hX : IsMaxArmaProcess P X Z (le_refl 1) α β γ) (hstat_X : IsTwoSidedStationary P X)
    (hσ : 0 < σ) (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P) (t : ℤ) :
    Tendsto (fun u : ℝ ↦
        P.real {ω | u < X t ω ∧ X (t + 1) ω = α 0 * X t ω} / P.real {ω | u < X t ω})
      atTop (𝓝 1) := by
  obtain ⟨hP, hc, hγ, _, hZ, _, hrec, hindXZ⟩ :=
    (isMaxArmaProcess_iff P X Z (le_refl 1) α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP
  have hα0 : 0 < α 0 := by simpa using hc.alpha_last_pos
  have hXt : HasLaw (X t) (frechetScaleMeasure 1 σ) P := hstat_X.hasLaw_eq hX0 t
  have hrec_eq : ∀ᵐ ω ∂P, X (t + 1) ω = max (α 0 * X t ω) (Z (t + 1) ω) := by
    rw [isMaxArmaRecursion_iff] at hrec; filter_upwards [hrec (t + 1)] with ω hω
    rw [hω, show Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 1 ↦ α i * X (t + 1 - (i.1 + 1)) ω) = α 0 * X t ω from
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [Fin.eq_zero j]; simp) (by simp),
      show Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 1 ↦ β j * Z (t + 1 - j.1) ω) = Z (t + 1) ω from
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [Fin.eq_zero j, hc.beta_zero]; simp)
        (by simp [hc.beta_zero])]
  have hden_pos : ∀ {u : ℝ}, 0 < u → 0 < P.real {ω | u < X t ω} := fun hu ↦ by
    rw [frechet_measureReal_Ioi hσ hu hXt, sub_pos, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hσ) hu
  have hZ_lim : Tendsto (fun u : ℝ ↦ Real.exp (-γ / (α 0 * u))) atTop (𝓝 1) := by
    simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hα0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hZ_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    have hmono : P.real {ω | u < X t ω ∧ Z (t + 1) ω ≤ α 0 * u} ≤
        P.real {ω | u < X t ω ∧ X (t + 1) ω = α 0 * X t ω} := by
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [hrec_eq] with ω hω ⟨huX, hZu⟩
      exact ⟨huX, by rw [hω, max_eq_left (hZu.trans (mul_le_mul_of_nonneg_left huX.le hα0.le))]⟩
    have hmul : P.real {ω | u < X t ω ∧ Z (t + 1) ω ≤ α 0 * u} =
        P.real {ω | u < X t ω} * P.real {ω | Z (t + 1) ω ≤ α 0 * u} := by
      rw [show {ω | u < X t ω ∧ Z (t + 1) ω ≤ α 0 * u} =
            X t ⁻¹' Set.Ioi u ∩ Z (t + 1) ⁻¹' Set.Iic (α 0 * u) from rfl,
        measureReal_def, (hindXZ t (t + 1) (by omega)).measure_inter_preimage_eq_mul _ _
          measurableSet_Ioi measurableSet_Iic, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]; rfl
    rw [hmul, frechet_measureReal_Iic hγ (mul_pos hα0 hu) (hZ (t + 1))] at hmono
    exact (le_div_iff₀ (hden_pos hu)).mpr (by linarith)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
    exact (div_le_one (hden_pos hu)).mpr (measureReal_mono fun _ hω ↦ hω.1)

end HelpersAndOneZero

/-! ### 2. Ratio Lower Bound and Davis–Resnick Estimator -/

section Estimator

/-- For any `Max-ARMA(p, q)` process, almost surely `X_{t - (i + 1)} > 0` and
`α_i ≤ X_t / X_{t - (i + 1)}` for every `i : Fin p` and `t : ℤ`. -/
theorem ae_alpha_le_div_of_isMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ : ℝ}
    (hX : IsMaxArmaProcess P X Z hp α β γ) (i : Fin p) (t : ℤ) :
    ∀ᵐ ω ∂P, 0 < X (t - (i.1 + 1)) ω ∧ α i ≤ X t ω / X (t - (i.1 + 1)) ω := by
  obtain ⟨hP, hc, _, _, hZ, _, hrec, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP; rw [isMaxArmaRecursion_iff] at hrec
  let s : ℤ := t - ((i.1 : ℤ) + 1)
  filter_upwards [hrec t, hrec s, frechet_ae_pos (hZ s)] with ω hω_t hω_s hω_Zs
  have hXs_pos : 0 < X s ω := hω_Zs.trans_le (by
    rw [hω_s]; exact le_max_of_le_right ((le_of_eq (by simp [hc.beta_zero])).trans
      (Finset.le_sup' (f := fun j : Fin (q + 1) ↦ β j * Z (s - j.1) ω) (Finset.mem_univ 0))))
  have hmul_le : α i * X s ω ≤ X t ω := hω_t ▸ le_max_of_le_left
    (Finset.le_sup' (f := fun k : Fin p ↦ α k * X (t - (k.1 + 1)) ω) (Finset.mem_univ i))
  exact ⟨hXs_pos, (le_div_iff₀ hXs_pos).mpr hmul_le⟩

/-- Davis–Resnick super-efficient estimator `min_{i + 2 ≤ t ≤ n} (X_t / X_{t - (i + 1)})` for
`α_i` from observations `X_1, ..., X_n` (`i.1 + 2 ≤ n`), returning `0` when `n < i.1 + 2`. -/
noncomputable def davisResnickEst {Ω : Type*} (X : ℤ → Ω → ℝ) {p : ℕ} (n : ℕ) (i : Fin p)
    (ω : Ω) : ℝ :=
  if h : i.1 + 2 ≤ n then
    (Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ)).inf'
      (Finset.nonempty_Icc.mpr (by exact_mod_cast h)) fun t ↦ X t ω / X (t - (i.1 + 1)) ω
  else 0

/-- Definitional unfolding of `davisResnickEst`. -/
theorem davisResnickEst_def {Ω : Type*} (X : ℤ → Ω → ℝ) {p : ℕ} (n : ℕ) (i : Fin p) (ω : Ω) :
    davisResnickEst X n i ω =
      if h : i.1 + 2 ≤ n then
        (Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ)).inf'
          (Finset.nonempty_Icc.mpr (by exact_mod_cast h)) fun t ↦ X t ω / X (t - (i.1 + 1)) ω
      else 0 := by rfl

/-- Below the minimum sample size `n < i.1 + 2`, `davisResnickEst` evaluates to `0`. -/
@[simp] theorem davisResnickEst_of_lt {Ω : Type*} (X : ℤ → Ω → ℝ) {p : ℕ} {n : ℕ} {i : Fin p}
    (hn : n < i.1 + 2) (ω : Ω) : davisResnickEst X n i ω = 0 := by
  rw [davisResnickEst_def, dite_eq_right_iff]; intro h; omega

/-- When `i.1 + 2 ≤ n`, `davisResnickEst` equals the finite infimum over
`Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ)`. -/
theorem davisResnickEst_of_le {Ω : Type*} (X : ℤ → Ω → ℝ) {p : ℕ} {n : ℕ} {i : Fin p}
    (hn : i.1 + 2 ≤ n) (ω : Ω) :
    davisResnickEst X n i ω =
      (Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ)).inf'
        (Finset.nonempty_Icc.mpr (by exact_mod_cast hn)) fun t ↦ X t ω / X (t - (i.1 + 1)) ω := by
  rw [davisResnickEst_def]; split_ifs; rfl

/-- Lower bound characterization for `davisResnickEst` when `i.1 + 2 ≤ n`. -/
theorem le_davisResnickEst_iff {Ω : Type*} (X : ℤ → Ω → ℝ) {p : ℕ} {n : ℕ} {i : Fin p}
    (hn : i.1 + 2 ≤ n) (c : ℝ) (ω : Ω) :
    c ≤ davisResnickEst X n i ω ↔
      ∀ t ∈ Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ), c ≤ X t ω / X (t - (i.1 + 1)) ω := by
  rw [davisResnickEst_of_le X hn ω]
  exact ⟨fun h t ht ↦ h.trans (Finset.inf'_le _ ht), fun h ↦ Finset.le_inf' _ _ h⟩

/-- Upper bound on `davisResnickEst` from any time index `t ∈ Finset.Icc ((i.1 : ℤ) + 2) n`. -/
theorem davisResnickEst_le_of_mem {Ω : Type*} (X : ℤ → Ω → ℝ) {p : ℕ} {n : ℕ} {i : Fin p}
    (hn : i.1 + 2 ≤ n) {t : ℤ} (ht : t ∈ Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ)) (ω : Ω) :
    davisResnickEst X n i ω ≤ X t ω / X (t - (i.1 + 1)) ω := by
  rw [davisResnickEst_of_le X hn ω]; exact Finset.inf'_le _ ht

private lemma aemeasurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ t ∈ s, AEMeasurable (f t) P) :
    AEMeasurable (fun ω ↦ s.inf' hs fun t ↦ f t ω) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    simp_rw [Finset.inf'_cons hs]
    exact (hf a (Finset.mem_cons_self _ _)).inf (ih fun t ht ↦ hf t (Finset.mem_cons_of_mem ht))

/-- `davisResnickEst X n i` is `AEMeasurable` when every coordinate `X t` is `AEMeasurable`. -/
theorem aemeasurable_davisResnickEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, AEMeasurable (X t) P) {p : ℕ} (n : ℕ) (i : Fin p) :
    AEMeasurable (davisResnickEst X n i) P := by
  by_cases hn : i.1 + 2 ≤ n
  · rw [show davisResnickEst X n i = fun ω ↦ (Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ)).inf'
        (Finset.nonempty_Icc.mpr (by exact_mod_cast hn))
        fun t ↦ X t ω / X (t - (i.1 + 1)) ω from funext (davisResnickEst_of_le X hn)]
    exact aemeasurable_finset_inf' _ _ _ fun t _ ↦ (hX t).div (hX _)
  · rw [funext (davisResnickEst_of_lt X (Nat.lt_of_not_ge hn))]; exact aemeasurable_const

private lemma davisResnickEst_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℤ → Ω → ℝ} (hXY : ∀ t : ℤ, X t =ᵐ[P] Y t) {p : ℕ} (n : ℕ) (i : Fin p) :
    davisResnickEst X n i =ᵐ[P] davisResnickEst Y n i := by
  by_cases hn : i.1 + 2 ≤ n
  · filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.Icc ((i.1 : ℤ) + 2) n))).mpr
      fun t _ ↦ (hXY t).and (hXY _)] with ω hω
    rw [davisResnickEst_of_le X hn ω, davisResnickEst_of_le Y hn ω]
    exact le_antisymm
      (Finset.le_inf' _ _ fun t ht ↦ by
        rw [← (hω t ht).1, ← (hω t ht).2]; exact Finset.inf'_le _ ht)
      (Finset.le_inf' _ _ fun t ht ↦ by
        rw [(hω t ht).1, (hω t ht).2]; exact Finset.inf'_le _ ht)
  · filter_upwards with ω; simp [davisResnickEst_of_lt _ (Nat.lt_of_not_ge hn)]

/-- For `i.1 + 2 ≤ n`, the Davis–Resnick estimator satisfies `α_i ≤ davisResnickEst X n i` almost
surely. -/
theorem ae_alpha_le_davisResnickEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ : ℝ}
    (hX : IsMaxArmaProcess P X Z hp α β γ) {n : ℕ} (i : Fin p) (hn : i.1 + 2 ≤ n) :
    ∀ᵐ ω ∂P, α i ≤ davisResnickEst X n i ω := by
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.Icc ((i.1 : ℤ) + 2) n))).mpr
    fun t _ ↦ (ae_alpha_le_div_of_isMaxArmaProcess hX i t).mono fun _ h ↦ h.2] with ω hω
  exact (le_davisResnickEst_iff X hn (α i) ω).mpr hω

end Estimator

/-! ### 3. Positive Attaining Probabilities -/

section PositiveProbability

private lemma measurable_blockSigma_Zmask {Ω : Type*} {p q : ℕ} (hp : 1 ≤ p)
    (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Zmk : ℤ → Ω → ℝ} (q : ℤ → Prop) [DecidablePred q]
    (u : ℤ) :
    Measurable[TauCeti.Probability.blockSigma Zmk {s | q s}]
      (causalMaxArma hp α β (fun s ω ↦ if q s then Zmk s ω else 0) u) := by
  let Φ : (↥({s | q s} : Set ℤ) → ℝ) → ℝ :=
    causalMaxArma hp α β (fun s y ↦ if hs : q s then y ⟨s, hs⟩ else 0) u
  have hΦ : Measurable Φ := measurable_causalMaxArma hp α β (fun s ↦ by
    by_cases hs : q s <;> simp only [hs, ↓reduceDIte]
    exacts [measurable_pi_apply (⟨s, hs⟩ : ↥{s | q s}), measurable_const]) u
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict,
    show causalMaxArma hp α β (fun s ω ↦ if q s then Zmk s ω else 0) u =
        fun ω ↦ Φ (fun x ↦ Zmk x.1 ω) from funext fun ω ↦ by
      simp only [Φ, causalMaxArma_apply]
      exact congrArg iSup (funext fun d ↦ by by_cases hd : q (u - (d : ℤ)) <;> simp [hd])]
  exact hΦ.comp (Measurable.of_comap_le le_rfl)

private lemma exists_lag_eq_alpha_mul_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p}
    (hi : IsArCoeffIdentifiable hp α β i) :
    ∃ τ : ℕ, i.1 + 1 ≤ τ ∧ 0 < α i ∧ 0 < gammaSeq hp α β τ ∧
      0 < gammaSeq hp α β (τ - (i.1 + 1)) ∧
      gammaSeq hp α β τ = α i * gammaSeq hp α β (τ - (i.1 + 1)) := by
  obtain ⟨τ, hlt⟩ := (isArCoeffIdentifiable_iff_exists_gammaSeq_lt hc i).mp hi
  obtain ⟨ja, hja, hval⟩ := exists_mem_eq_gammaSeq hp α β τ
  have hja_mem := mem_maxArmaIndexSet.mp hja
  have hai_pos : 1 ≤ (ja.2 i).1 := by
    by_contra! hai0
    have hprod_eq : ∏ k : Fin p, Function.update α i 0 k ^ (ja.2 k).1 =
        ∏ k : Fin p, α k ^ (ja.2 k).1 := Finset.prod_congr rfl fun k _ ↦ by
      by_cases hk : k = i <;> [subst hk; rw [Function.update_of_ne hk]]
      simp [Nat.lt_one_iff.mp hai0]
    have hle := le_gammaSeq_of_mem hp (Function.update α i 0) β hja
    rw [hprod_eq, hval] at hle; exact hlt.not_ge hle
  have hγτ_pos : 0 < gammaSeq hp α β τ := by
    refine lt_of_le_of_lt ?_ hlt; obtain ⟨jb, hjb⟩ := maxArmaIndexSet_nonempty hp q τ
    have hα' : ∀ k, 0 ≤ Function.update α i 0 k :=
      fun k ↦ by by_cases hk : k = i <;> simp [hk, hc.alpha_nonneg k]
    exact (mul_nonneg (hc.beta_nonneg jb.1) (Finset.prod_nonneg fun k _ ↦
      pow_nonneg (hα' k) _)).trans (le_gammaSeq_of_mem hp (Function.update α i 0) β hjb)
  have hterm_le : (i.1 + 1) * (ja.2 i).1 ≤ τ :=
    (Finset.single_le_sum (f := fun k : Fin p ↦ (k.1 + 1) * (ja.2 k).1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have hi_le : i.1 + 1 ≤ τ := (Nat.le_mul_of_pos_right _ hai_pos).trans hterm_le
  set r := τ - (i.1 + 1)
  have hsub_le : (ja.2 i).1 - 1 ≤ r := by
    have hmul : (i.1 + 1) * ((ja.2 i).1 - 1) + (i.1 + 1) = (i.1 + 1) * (ja.2 i).1 := by
      rw [← mul_add_one, Nat.sub_add_cancel hai_pos]
    have := Nat.le_mul_of_pos_left ((ja.2 i).1 - 1) (Nat.add_pos_right i.1 zero_lt_one); omega
  let b : Fin p → Fin (r + 1) := fun k ↦ if hk : k = i then ⟨(ja.2 k).1 - 1, by rw [hk]; omega⟩
    else ⟨(ja.2 k).1, by
      have h1 := Nat.le_mul_of_pos_left (ja.2 k).1 (Nat.add_pos_right k.1 zero_lt_one)
      have h2 := Finset.add_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k) (Ne.symm hk)
      have h3 : i.1 + 1 ≤ (i.1 + 1) * (ja.2 i).1 := Nat.le_mul_of_pos_right _ hai_pos
      have hsum_le : ∑ m : Fin p, (m.1 + 1) * (ja.2 m).1 ≤ τ := by omega
      exact Nat.lt_succ_of_le (Nat.le_sub_of_add_le (by linarith))⟩
  have hbi_eq : (ja.2 i).1 = (b i).1 + 1 := by simp [b]; omega
  have hb_er : ∀ k ∈ Finset.univ.erase i, (b k).1 = (ja.2 k).1 := fun k hk ↦ by
    simp [b, (Finset.mem_erase.mp hk).1]
  have hsum_b : ∑ k : Fin p, (k.1 + 1) * (b k).1 + (i.1 + 1) =
      ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 := by
    have her := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl fun k hk ↦
      congrArg (fun m ↦ (k.1 + 1) * m) (hb_er k hk)
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (k.1 + 1) * (b k).1) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (k.1 + 1) * (ja.2 k).1) (Finset.mem_univ i),
      her, hbi_eq]; ring
  have hmem_r : (ja.1, b) ∈ maxArmaIndexSet p q r := by rw [mem_maxArmaIndexSet]; dsimp; omega
  have hprod : (∏ k : Fin p, α k ^ (ja.2 k).1) = α i * ∏ k : Fin p, α k ^ (b k).1 := by
    have her := Finset.prod_congr (s₁ := Finset.univ.erase i) rfl fun k hk ↦
      congrArg (α k ^ ·) (hb_er k hk)
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (ja.2 k).1) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (b k).1) (Finset.mem_univ i),
      her, hbi_eq, pow_succ']; ring
  have heq : gammaSeq hp α β τ = α i * gammaSeq hp α β r := by
    refine le_antisymm ?_
      (by simpa [r, Nat.sub_add_cancel hi_le] using alpha_mul_gammaSeq_le hp α β i r)
    exact (by rw [← hval, hprod]; ring :
      gammaSeq hp α β τ = α i * (β ja.1 * ∏ k : Fin p, α k ^ (b k).1)).trans_le
      (mul_le_mul_of_nonneg_left (le_gammaSeq_of_mem hp α β hmem_r) (hc.alpha_nonneg i))
  exact ⟨τ, hi_le,
    by by_contra! h; rw [le_antisymm h (hc.alpha_nonneg i), zero_mul] at heq; linarith, hγτ_pos,
    by by_contra! h; rw [le_antisymm h (gammaSeq_nonneg hc r), mul_zero] at heq; linarith, heq⟩

/-- When `α_i` is identifiable in a stationary `Max-ARMA(p, q)` process with `Fréchet(σ)`
marginals, `P(X_t = α_i X_{t - (i + 1)}) > 0` at every time `t : ℤ`. -/
theorem prob_eq_alpha_mul_pos_of_isArCoeffIdentifiable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} {γ σ : ℝ} (hX : IsMaxArmaProcess P X Z hp α β γ)
    (hstat_X : IsTwoSidedStationary P X) (hσ : 0 < σ)
    (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P)
    {i : Fin p} (hi : IsArCoeffIdentifiable hp α β i) (t : ℤ) :
    0 < P.real {ω | X t ω = α i * X (t - (i.1 + 1)) ω} := by
  obtain ⟨hstat, _, hae⟩ :=
    isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ hX0
  obtain ⟨hP, hc, hγ, hind, hZ, _, _, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP
  let Zmk : ℤ → Ω → ℝ := fun s ↦ (hZ s).aemeasurable.mk (Z s)
  have hZmk_ae : ∀ s, Z s =ᵐ[P] Zmk s := fun s ↦ (hZ s).aemeasurable.ae_eq_mk
  have hZmk_meas : ∀ s, Measurable (Zmk s) := fun s ↦ (hZ s).aemeasurable.measurable_mk
  have hZmk_ind : iIndepFun Zmk P := (iIndepFun_congr hZmk_ae).mp hind
  have hZmk_law s : HasLaw (Zmk s) (frechetScaleMeasure 1 γ) P := (hZ s).congr (hZmk_ae s).symm
  let Y : ℤ → Ω → ℝ := causalMaxArma hp α β Zmk
  have hXY : ∀ s, X s =ᵐ[P] Y s := fun s ↦ (hae s).trans (causalMaxArma_ae_eq hp α β hZmk_ae s)
  obtain ⟨τ, _, _, hγτ_pos, hγr_pos, hγ_eq_mul⟩ := exists_lag_eq_alpha_mul_gammaSeq hc hi
  let r : ℕ := τ - (i.1 + 1); let s₀ : ℤ := t - (τ : ℤ)
  let C₀ : ℝ := max (1 / gammaSeq hp α β τ) (1 / gammaSeq hp α β r) + 1
  have hC₀ : 0 < C₀ := by positivity
  let Zoff : ℤ → Ω → ℝ := fun s ω ↦ if s ≠ s₀ then Zmk s ω else 0
  let t' : ℤ := t - ((i.1 : ℤ) + 1)
  let A : Set Ω := {ω | Zmk s₀ ω ∈ Set.Ioc C₀ (2 * C₀)}
  let B : Set Ω := {ω | causalMaxArma hp α β Zoff t ω ≤ 1 ∧ causalMaxArma hp α β Zoff t' ω ≤ 1}
  have hAB_eq : P.real (A ∩ B) = P.real A * P.real B := by
    have hb := (Indep_iff _ _ P).mp (TauCeti.Probability.indep_blockSigma_of_disjoint
      hZmk_ind hZmk_meas (Set.disjoint_singleton_left.mpr (by simp))) A B
      (measurableSet_Ioc.preimage
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zmk) (Set.mem_singleton s₀)))
      (((measurable_blockSigma_Zmask hp α β (· ≠ s₀) t) measurableSet_Iic).inter
        ((measurable_blockSigma_Zmask hp α β (· ≠ s₀) t') measurableSet_Iic))
    simp only [measureReal_def, hb, ENNReal.toReal_mul]
  have hPA : 0 < P.real A := by
    rw [frechet_measureReal_Ioc hγ hC₀ (by linarith) (hZmk_law s₀), sub_pos, Real.exp_lt_exp,
      neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hγ hC₀ (by linarith)
  have hpos_ae : ∀ᵐ ω ∂P, ∀ s : ℤ, 0 < Zmk s ω :=
    ae_all_iff.mpr fun s ↦ frechet_ae_pos (hZmk_law s)
  have hZoff_bdd (u : ℤ) (ω : Ω) :
      BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * Zmk (u - d) ω) →
      BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * Zoff (u - d) ω) := fun ⟨M, hM⟩ ↦ by
    refine ⟨max M 0, ?_⟩; rintro _ ⟨d, rfl⟩
    by_cases h : u - (d : ℤ) = s₀ <;> simp [Zoff, h, (hM ⟨d, rfl⟩).trans (le_max_left _ _)]
  have hPB : 0 < P.real B := by
    let k : Fin 2 → ℤ := ![t, t']
    have hB₀_pos : 0 < P.real {ω | Y t ω ≤ 1 ∧ Y t' ω ≤ 1} := by
      rw [show {ω | Y t ω ≤ 1 ∧ Y t' ω ≤ 1} = {ω | ∀ j : Fin 2, Y (k j) ω ≤ (fun _ ↦ 1) j}
          by ext ω; simp [Fin.forall_fin_two, k],
        measureReal_forall_causalMaxArma_le hstat hγ hZmk_ind hZmk_law k (fun _ ↦ one_pos)]
      exact Real.exp_pos _
    refine hB₀_pos.trans_le (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
    filter_upwards [ae_bddAbove_causalMaxArma_terms hstat hγ hZmk_law t,
      ae_bddAbove_causalMaxArma_terms hstat hγ hZmk_law t', hpos_ae] with ω hbt hbt' hpos ⟨h1, h2⟩
    have hsub (u : ℤ) (hbu : BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * Zmk (u - d) ω)) :
        causalMaxArma hp α β Zoff u ω ≤ Y u ω := by
      dsimp only [Y]; rw [causalMaxArma_apply, causalMaxArma_apply]
      refine ciSup_le_iff (hZoff_bdd u ω hbu) |>.mpr fun d ↦ (mul_le_mul_of_nonneg_left
        (by by_cases h : u - (d : ℤ) = s₀ <;> simp [Zoff, h, (hpos _).le])
        (gammaSeq_nonneg hc d)).trans (le_ciSup hbu d)
    exact ⟨(hsub t hbt).trans h1, (hsub t' hbt').trans h2⟩
  have hsub : A ∩ B ≤ᵐ[P] {ω | X t ω = α i * X t' ω} := by
    filter_upwards [hXY t, hXY t', hpos_ae,
      ae_bddAbove_causalMaxArma_terms hstat hγ hZmk_law t,
      ae_bddAbove_causalMaxArma_terms hstat hγ hZmk_law t'] with ω hXt hXt' hpos hbt hbt' ⟨hA, hB⟩
    have hZ_gt (d₀ : ℕ) (hd₀ : d₀ = τ ∨ d₀ = r) : 1 < gammaSeq hp α β d₀ * Zmk s₀ ω := by
      have hpos_d : 0 < gammaSeq hp α β d₀ := hd₀.elim (· ▸ hγτ_pos) (· ▸ hγr_pos)
      have hlt_C : 1 / gammaSeq hp α β d₀ < C₀ := by
        rcases hd₀ with h | h <;> rw [h] <;> dsimp [C₀] <;>
          linarith [le_max_left (1 / gammaSeq hp α β τ) (1 / gammaSeq hp α β r),
            le_max_right (1 / gammaSeq hp α β τ) (1 / gammaSeq hp α β r)]
      exact (mul_one_div_cancel hpos_d.ne').symm.trans_lt
        (mul_lt_mul_of_pos_left (hlt_C.trans hA.1) hpos_d)
    have hY_eq (u : ℤ) (d₀ : ℕ) (hidx : u - (d₀ : ℤ) = s₀)
        (hgt : 1 < gammaSeq hp α β d₀ * Zmk s₀ ω)
        (hbu : BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * Zmk (u - d) ω))
        (hZoff_le : causalMaxArma hp α β Zoff u ω ≤ 1) :
        Y u ω = gammaSeq hp α β d₀ * Zmk s₀ ω := by
      dsimp only [Y]; refine le_antisymm ?_
        (by rw [causalMaxArma_apply, ← hidx]; exact le_ciSup hbu d₀)
      rw [causalMaxArma_apply, ciSup_le_iff hbu]; intro d
      by_cases hd : d = d₀
      · subst hd; rw [hidx]
      have hne : u - (d : ℤ) ≠ s₀ := by omega
      exact ((show gammaSeq hp α β d * Zmk (u - d) ω ≤ causalMaxArma hp α β Zoff u ω by
        rw [show Zmk (u - d) ω = Zoff (u - d) ω by simp [Zoff, hne], causalMaxArma_apply]
        exact le_ciSup (hZoff_bdd u ω hbu) d).trans hZoff_le).trans hgt.le
    have hYt := hY_eq t τ rfl (hZ_gt τ (Or.inl rfl)) hbt hB.1
    have hYt' := hY_eq t' r (by dsimp [t', s₀, r]; omega) (hZ_gt r (Or.inr rfl)) hbt' hB.2
    rw [hXt, hXt', hYt, hYt', hγ_eq_mul]; ring
  exact (by rw [hAB_eq]; exact mul_pos hPA hPB : 0 < P.real (A ∩ B)).trans_le
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))

/-- For `i.1 + 2 ≤ n` and identifiable `α_i`, the Davis–Resnick estimator attains `α_i` with
strictly positive probability. -/
theorem prob_davisResnickEst_eq_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ σ : ℝ}
    (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X) (hσ : 0 < σ)
    (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P)
    {i : Fin p} (hi : IsArCoeffIdentifiable hp α β i) {n : ℕ} (hn : i.1 + 2 ≤ n) :
    0 < P.real {ω | davisResnickEst X n i ω = α i} := by
  obtain ⟨hP, _, _, _, _, _, _, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP
  refine (prob_eq_alpha_mul_pos_of_isArCoeffIdentifiable hX hstat_X hσ hX0 hi n).trans_le
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_))
  filter_upwards [ae_alpha_le_div_of_isMaxArmaProcess hX i n,
    ae_alpha_le_davisResnickEst hX i hn] with ω ⟨hXpos, _⟩ hle heq
  exact le_antisymm ((davisResnickEst_le_of_mem X hn (Finset.mem_Icc.mpr
    ⟨by exact_mod_cast hn, le_rfl⟩) ω).trans_eq
    (by rw [heq]; exact mul_div_cancel_right₀ (α i) hXpos.ne')) hle

end PositiveProbability

/-! ### 4. Geometric Rate of Convergence -/

section GeometricRate

private lemma isStationaryMaxArmaCoeffs_one {r₁ : ℝ} (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) :
    IsStationaryMaxArmaCoeffs (le_refl 1) ![r₁] ![1] := by
  rw [isStationaryMaxArmaCoeffs_iff, isMaxArmaCoeffs_iff]
  exact ⟨⟨fun k ↦ by fin_cases k; exact hr₁.1.le, by simpa using hr₁.1, rfl,
    fun m ↦ by fin_cases m; exact zero_le_one, by norm_num⟩, fun k ↦ by fin_cases k; exact hr₁.2⟩

private lemma gammaSeq_one_one {r₁ : ℝ} (d : ℕ) : gammaSeq (le_refl 1) ![r₁] ![1] d = r₁ ^ d :=
  gammaSeq_one_zero (show (![(1 : ℝ)] : Fin 1 → ℝ) 0 = 1 from rfl) d

private lemma gammaSeq_le_const_mul_pow {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ d : ℕ, gammaSeq hp α β d ≤ B₀ * r₁ ^ d := by
  have hc := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1; set r₀ := alphaMax hp α
  have hr₀_pos : 0 < r₀ := hc.alphaMax_pos; have hr₀_lt : r₀ < 1 := h.alphaMax_lt_one
  let r₁ : ℝ := r₀ ^ ((1 : ℝ) / (p : ℝ))
  have hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hr₀_pos _, Real.rpow_lt_one hr₀_pos.le hr₀_lt (by positivity)⟩
  let B₀ : ℝ := max 1 (betaMax β * r₀ ^ (-(q : ℝ) / p - 1))
  refine ⟨r₁, hr₁_mem, B₀, le_max_left _ _, fun d ↦ ?_⟩
  have hk_real : ((d : ℝ) - q) / p - 1 ≤ (((d - q) / p : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hp)]
    have hcast : (d : ℝ) ≤ (((d - q) / p + 1 : ℕ) : ℝ) * p + q := by
      exact_mod_cast (show d ≤ ((d - q) / p + 1) * p + q by
        have := Nat.div_add_mod (d - q) p; have := Nat.mod_lt (d - q) hp
        rw [add_one_mul, mul_comm ((d - q) / p) p]; omega)
    push_cast at hcast; linarith
  have hpow : r₀ ^ ((d - q) / p) ≤ r₀ ^ (-(q : ℝ) / p - 1) * r₁ ^ d := calc
    r₀ ^ ((d - q) / p) = r₀ ^ (((d - q) / p : ℕ) : ℝ) := (Real.rpow_natCast r₀ _).symm
    _ ≤ r₀ ^ (((d : ℝ) - q) / p - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hr₀_pos hr₀_lt.le hk_real
    _ = r₀ ^ (-(q : ℝ) / p - 1) * r₁ ^ d := by
        rw [show ((d : ℝ) - q) / p - 1 = (-(q : ℝ) / p - 1) + ((1 : ℝ) / p) * (d : ℝ) by ring,
          Real.rpow_add hr₀_pos, Real.rpow_mul hr₀_pos.le, Real.rpow_natCast]
  calc gammaSeq hp α β d ≤ betaMax β * r₀ ^ ((d - q) / p) := gammaSeq_le_betaMax_mul_pow h d
    _ ≤ (betaMax β * r₀ ^ (-(q : ℝ) / p - 1)) * r₁ ^ d := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hc.betaMax_pos.le
    _ ≤ B₀ * r₁ ^ d := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr₁_mem.1.le d)

private lemma measurable_finset_sup' {Ω ι : Type*} {m : MeasurableSpace Ω} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ x ∈ s, Measurable[m] (f x)) :
    Measurable[m] (fun ω ↦ s.sup' hs fun x ↦ f x ω) := by
  refine measurable_of_Iic fun c ↦ ?_
  rw [show (fun ω ↦ s.sup' hs fun x ↦ f x ω) ⁻¹' Set.Iic c = ⋂ x ∈ s, f x ⁻¹' Set.Iic c by
    ext ω; simp [Finset.sup'_le_iff]]
  exact MeasurableSet.biInter (Finset.countable_toSet s) fun x hx ↦ (hf x hx) measurableSet_Iic

private lemma card_sum_ge_of_all_fail {K : ℕ} {G : ℕ → Prop} [DecidablePred G] {R : ℕ → ℕ}
    {succ : ℕ → Prop} (hfail : ∀ k ∈ Finset.Icc 1 K, ¬ succ k)
    (hcov : ∀ k ∈ Finset.Icc 1 K, G k → (∀ j < k, R j ≤ k - j - 1) → succ k) :
    let W : ℕ → ℕ := fun j ↦ if j = 0 then R 0 else R j + (if ¬ G j then 1 else 0)
    K ≤ ∑ j ∈ Finset.range (K + 1), min (W j) K := by
  intro W
  let T (j : ℕ) : Finset ℕ := ((if j = 0 then ∅ else if ¬ G j then {j} else ∅) ∪
    Finset.Icc (j + 1) (j + R j)) ∩ Finset.Icc 1 K
  have hT_le (j : ℕ) : (T j).card ≤ min (W j) K := by
    refine le_min ((Finset.card_le_card Finset.inter_subset_left).trans
      ((Finset.card_union_le _ _).trans ?_))
      ((Finset.card_le_card Finset.inter_subset_right).trans (by simp))
    dsimp [W]; by_cases hj : j = 0
    · subst hj; simp [Nat.card_Icc]
    · by_cases hG : G j <;> simp [hj, hG, Nat.card_Icc]; omega
  have hsub : Finset.Icc 1 K ⊆ (Finset.range (K + 1)).biUnion T := fun k hk ↦ by
    have hkm := Finset.mem_Icc.mp hk; rw [Finset.mem_biUnion]
    by_cases hGk : G k
    · obtain ⟨j, hjk, _⟩ : ∃ j < k, ¬ R j ≤ k - j - 1 := by
        by_contra! hall; exact hfail k hk (hcov k hk hGk hall)
      exact ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hk⟩⟩
    · exact ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (by simp [show k ≠ 0 by omega, hGk]), hk⟩⟩
  exact (by simp : K = (Finset.Icc 1 K).card).trans_le ((Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ hT_le j)))

private lemma integral_prod_range_of_blockSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zmk : ℤ → Ω → ℝ} (hZmk_meas : ∀ s : ℤ, Measurable (Zmk s)) (hZmk_ind : iIndepFun Zmk P)
    {B : ℕ → Set ℤ} (hB_disj : Pairwise fun j k ↦ Disjoint (B j) (B k)) {f : ℕ → Ω → ℝ}
    (hf : ∀ j : ℕ, Measurable[TauCeti.Probability.blockSigma Zmk (B j)] (f j)) (m : ℕ) :
    ∫ ω, (∏ j ∈ Finset.range m, f j ω) ∂P = ∏ j ∈ Finset.range m, ∫ ω, f j ω ∂P := by
  let _ : IsProbabilityMeasure P := hZmk_ind.isProbabilityMeasure
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.prod_range_succ]
    let S : Set ℤ := ⋃ j ∈ Finset.range m, B j
    have hU : Measurable[TauCeti.Probability.blockSigma Zmk S]
        (fun ω ↦ ∏ j ∈ Finset.range m, f j ω) :=
      Finset.measurable_prod (m := TauCeti.Probability.blockSigma Zmk S) (Finset.range m)
        fun j hj ↦ (hf j).mono
          (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hj)) le_rfl
    have hind := TauCeti.Probability.indepFun_of_measurable_blockSigma
      (hZmk_ind.precomp Subtype.coe_injective) (fun r _ ↦ hZmk_meas r)
      (Set.disjoint_iUnion₂_left.mpr fun j hj ↦ hB_disj (Finset.mem_range.mp hj).ne)
      hU (hf m)
    have hle T := TauCeti.Probability.blockSigma_le T fun s _ ↦ hZmk_meas s
    rw [hind.integral_fun_mul_eq_mul_integral (hU.mono (hle S) le_rfl).aestronglyMeasurable
      ((hf m).mono (hle (B m)) le_rfl).aestronglyMeasurable, ih]

private lemma block_good_forces_eq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {i : Fin p} {τ L₁ : ℕ}
    (hi_le : i.1 + 1 ≤ τ) (hγτ_pos : 0 < gammaSeq hp α β τ)
    (hγr_pos : 0 < gammaSeq hp α β (τ - (i.1 + 1)))
    (hγ_eq : gammaSeq hp α β τ = α i * gammaSeq hp α β (τ - (i.1 + 1)))
    {r₁ B₀ : ℝ} (hr₁_mem : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hB₀ : 0 < B₀)
    (hdecay : ∀ d : ℕ, gammaSeq hp α β d ≤ B₀ * r₁ ^ d)
    {C₀ ε₀ : ℝ} (hC₀_1 : 2 * (B₀ / r₁ ^ (i.1 + 1)) < gammaSeq hp α β τ * C₀)
    (hC₀_2 : 2 * (B₀ / r₁ ^ (i.1 + 1)) < gammaSeq hp α β (τ - (i.1 + 1)) * C₀)
    (hε₀ : ∀ d : ℕ, gammaSeq hp α β d * ε₀ ≤ B₀ / r₁ ^ (i.1 + 1))
    {z : ℤ → ℝ} (hz_pos : ∀ s : ℤ, 0 < z s) (k : ℕ) (hk : 1 ≤ k) :
    let L₀ := τ + 1; let L := L₁ + L₀
    let a : ℕ → ℤ := fun j ↦ ((i.1 + 1 : ℕ) : ℤ) + (j : ℤ) * (L : ℤ)
    let E : ℕ → ℝ := fun j ↦ match j with
      | 0 => ⨆ d : ℕ, r₁ ^ d * z (a 0 - d)
      | j' + 1 => (Finset.range L).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
          fun d ↦ r₁ ^ d * z (a (j' + 1) - d)
    BddAbove (Set.range fun d : ℕ ↦ r₁ ^ d * z (a 0 - d)) →
    BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * z (a k - d)) →
    BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * z (a k - ((i.1 : ℤ) + 1) - d)) →
    (∀ d ∈ Finset.Ico L₀ L, r₁ ^ d * z (a k - d) ≤ 1) →
    (C₀ < z (a k - τ) ∧ z (a k - τ) ≤ 2 * C₀) →
    (∀ d ∈ Finset.range τ, z (a k - d) ≤ ε₀) →
    (∀ j < k, E j ≤ (r₁⁻¹) ^ (L₁ + (k - j - 1) * L)) →
    (⨆ d : ℕ, gammaSeq hp α β d * z (a k - d)) =
      α i * ⨆ d : ℕ, gammaSeq hp α β d * z (a k - ((i.1 : ℤ) + 1) - d) := by
  intro L₀ L a E hb0 hbt hbt' hcool hact1 hact2 hpast
  let r := τ - (i.1 + 1); let B₁ := B₀ / r₁ ^ (i.1 + 1)
  have hr₁_pos : 0 < r₁ := hr₁_mem.1; have hr₁_lt : r₁ < 1 := hr₁_mem.2
  have hB₁_pos : 0 < B₁ := by positivity
  have hL_pos : 0 < L := by dsimp [L, L₀]; omega
  have hterm_le : ∀ d : ℕ, d ≠ τ → ∀ c : ℕ, c ≤ d → c + (i.1 + 1) ≥ d →
      gammaSeq hp α β c * z (a k - d) ≤ B₁ := by
    intro d _ c hcd _; have hz_nn : 0 ≤ z (a k - d) := (hz_pos _).le
    by_cases hdt : d < τ
    · exact (mul_le_mul_of_nonneg_left (hact2 d (Finset.mem_range.mpr hdt))
        (gammaSeq_nonneg hc c)).trans (hε₀ c)
    · by_cases hdL : d < L
      · have hpow_c : r₁ ^ c ≤ r₁ ^ d / r₁ ^ (i.1 + 1) := by
          rw [le_div_iff₀ (pow_pos hr₁_pos _), ← pow_add]
          exact pow_le_pow_of_le_one hr₁_pos.le hr₁_lt.le (by omega)
        have h1 : gammaSeq hp α β c * z (a k - d) ≤ B₁ * (r₁ ^ d * z (a k - d)) := by
          calc _ ≤ (B₀ * (r₁ ^ d / r₁ ^ (i.1 + 1))) * z (a k - d) :=
                mul_le_mul_of_nonneg_right ((hdecay c).trans (by gcongr)) hz_nn
            _ = _ := by dsimp [B₁]; ring
        exact h1.trans (mul_le_of_le_one_right hB₁_pos.le
          (hcool d (Finset.mem_Ico.mpr ⟨by dsimp [L₀]; omega, hdL⟩)))
      · have hbound_past : ∀ j < k, ∀ d' : ℕ, d = (k - j) * L + d' →
            r₁ ^ d' * z (a j - d') ≤ E j → gammaSeq hp α β c * z (a k - d) ≤ B₁ := by
          intro j hjk d' hd_eq hE_mem
          have hidx : a k - (d : ℤ) = a j - (d' : ℤ) := by
            have hk_sub : (k : ℤ) - ((k - j : ℕ) : ℤ) = (j : ℤ) := by omega
            dsimp [a]; rw [hd_eq]; push_cast; linear_combination (L : ℤ) * hk_sub
          have hpow_c : r₁ ^ c ≤ (r₁ ^ ((k - j) * L) * r₁ ^ d') / r₁ ^ (i.1 + 1) := by
            rw [le_div_iff₀ (pow_pos hr₁_pos _), ← pow_add, ← pow_add]
            exact pow_le_pow_of_le_one hr₁_pos.le hr₁_lt.le (by omega)
          have hpow_past : r₁ ^ ((k - j) * L) * E j ≤ 1 := by
            have h1 : 1 ≤ k - j := by omega
            have h2 : (1 + (k - j - 1)) * L = (k - j) * L := by rw [Nat.add_sub_cancel' h1]
            have hle_exp : L₁ + (k - j - 1) * L ≤ (k - j) * L := by dsimp [L]; nlinarith
            have hE_nn : 0 ≤ E j :=
              (mul_nonneg (pow_nonneg hr₁_pos.le _) (hz_pos _).le).trans hE_mem
            exact (mul_le_mul (pow_le_pow_of_le_one hr₁_pos.le hr₁_lt.le hle_exp) (hpast j hjk)
              hE_nn (by positivity)).trans_eq
              (by rw [← mul_pow, mul_inv_cancel₀ hr₁_pos.ne', one_pow])
          have h1 : gammaSeq hp α β c * z (a k - d) ≤
              B₁ * (r₁ ^ ((k - j) * L) * (r₁ ^ d' * z (a j - d'))) := by
            calc _ ≤ (B₀ * ((r₁ ^ ((k - j) * L) * r₁ ^ d') / r₁ ^ (i.1 + 1))) * z (a k - d) :=
                  mul_le_mul_of_nonneg_right ((hdecay c).trans (by gcongr)) hz_nn
              _ = _ := by rw [hidx]; dsimp [B₁]; ring
          exact h1.trans (mul_le_of_le_one_right hB₁_pos.le
            ((mul_le_mul_of_nonneg_left hE_mem (by positivity)).trans hpow_past))
        rcases lt_or_ge d (k * L) with hdk | hdk
        · have hm1 : 1 ≤ d / L := Nat.div_pos (Nat.le_of_not_lt hdL) hL_pos
          have hmk : d / L < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hd_eq : d = (k - (k - d / L)) * L + d % L := by
            have := Nat.div_add_mod d L; rw [Nat.sub_sub_self hmk.le, mul_comm]; omega
          obtain ⟨j', hj'⟩ : ∃ j', k - d / L = j' + 1 := ⟨k - d / L - 1, by omega⟩
          refine hbound_past (k - d / L) (by omega) (d % L) hd_eq (by
            rw [hj']; exact Finset.le_sup' (s := Finset.range L)
              (fun s ↦ r₁ ^ s * z (a (j' + 1) - s)) (Finset.mem_range.mpr (Nat.mod_lt d hL_pos)))
        · exact hbound_past 0 hk (d - k * L)
            (by rw [Nat.sub_zero]; exact (Nat.add_sub_cancel' hdk).symm)
            (by simpa [E] using le_ciSup hb0 (d - k * L))
  have htrig1 := hC₀_1.trans (mul_lt_mul_of_pos_left hact1.1 hγτ_pos)
  have htrig2 := hC₀_2.trans (mul_lt_mul_of_pos_left hact1.1 hγr_pos)
  have hsup1 : (⨆ d : ℕ, gammaSeq hp α β d * z (a k - d)) = gammaSeq hp α β τ * z (a k - τ) :=
    le_antisymm (ciSup_le_iff hbt |>.mpr fun d ↦ by
      by_cases hd : d = τ
      · subst hd; rfl
      · exact ((hterm_le d hd d le_rfl (by omega)).trans (by linarith)).trans htrig1.le)
      (le_ciSup hbt τ)
  have hidx_r : a k - ((i.1 : ℤ) + 1) - (r : ℤ) = a k - (τ : ℤ) := by dsimp [r]; omega
  have hsup2 : (⨆ d : ℕ, gammaSeq hp α β d * z (a k - ((i.1 : ℤ) + 1) - d)) =
      gammaSeq hp α β r * z (a k - τ) := by
    refine le_antisymm (ciSup_le_iff hbt' |>.mpr fun d₂ ↦ ?_) (hidx_r ▸ le_ciSup hbt' r)
    by_cases hd₂ : d₂ = r
    · subst hd₂; rw [hidx_r]
    · rw [show a k - ((i.1 : ℤ) + 1) - (d₂ : ℤ) = a k - ((d₂ + (i.1 + 1) : ℕ) : ℤ) by
        push_cast; ring]
      exact ((hterm_le (d₂ + (i.1 + 1)) (by dsimp [r]; omega) d₂ (by omega) le_rfl).trans
        (by linarith)).trans htrig2.le
  rw [hsup1, hsup2, hγ_eq, mul_assoc]

private lemma sum_halves_le_two (K : ℕ) : ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m ≤ 2 := by
  have heq : ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

private lemma prob_envelope_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Zmk : ℤ → Ω → ℝ} {γ r₁ : ℝ} (hγ : 0 < γ)
    (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hZmk_ind : iIndepFun Zmk P)
    (hZmk_law : ∀ s : ℤ, HasLaw (Zmk s) (frechetScaleMeasure 1 γ) P) (s : ℤ) {M : ℝ}
    (hM : 0 < M) :
    P.real {ω | M < causalMaxArma (le_refl 1) ![r₁] ![1] Zmk s ω} ≤ (γ / (1 - r₁)) / M := by
  have htsum : ∑' τ : ℕ, gammaSeq (le_refl 1) ![r₁] ![1] τ = (1 - r₁)⁻¹ := by
    simp_rw [gammaSeq_one_one]; exact tsum_geometric_of_lt_one hr₁.1.le hr₁.2
  have hlaw := hasLaw_causalMaxArma (isStationaryMaxArmaCoeffs_one hr₁) hγ hZmk_ind hZmk_law s
  rw [htsum, ← div_eq_mul_inv] at hlaw
  exact frechet_measureReal_Ioi_le (div_pos hγ (sub_pos.mpr hr₁.2)) hM hlaw

private lemma u_pow_min_sub_one_eq_sum {u : ℝ} {K w : ℕ} :
    u ^ min w K - 1 = ∑ m ∈ Finset.range K, if m < w then u ^ (m + 1) - u ^ m else 0 := by
  have hsplit : ∑ m ∈ Finset.range (min w K), (u ^ (m + 1) - u ^ m) = u ^ min w K - 1 := by
    induction min w K with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, ih]; ring
  rw [← hsplit, ← show (Finset.range K).filter (· < w) = Finset.range (min w K) by
    ext m; simp [Finset.mem_range, lt_min_iff, and_comm], Finset.sum_filter]

private lemma mem_block_prob_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Zmk : ℤ → Ω → ℝ} {γ r₁ C₀ ε₀ : ℝ} (hγ : 0 < γ)
    (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hC₀ : 0 < C₀) (hε₀ : 0 < ε₀)
    (hZmk_ind : iIndepFun Zmk P)
    (hZmk_law : ∀ s : ℤ, HasLaw (Zmk s) (frechetScaleMeasure 1 γ) P) {τ L₁ : ℕ} (t : ℤ) :
    let L := L₁ + (τ + 1)
    let p_star := Real.exp (-γ / (1 - r₁)) *
      ((Real.exp (-γ / (2 * C₀)) - Real.exp (-γ / C₀)) * (Real.exp (-γ / ε₀)) ^ τ)
    p_star ≤ P.real {ω | (∀ d ∈ Finset.Ico (τ + 1) L, r₁ ^ d * Zmk (t - d) ω ≤ 1) ∧
      Zmk (t - τ) ω ∈ Set.Ioc C₀ (2 * C₀) ∧ ∀ d ∈ Finset.range τ, Zmk (t - d) ω ≤ ε₀} := by
  intro L p_star
  let T : ℕ → Set ℝ := fun d ↦
    if d = τ then Set.Ioc C₀ (2 * C₀) else if d < τ then Set.Iic ε₀ else Set.Iic ((r₁ ^ d)⁻¹)
  have hT_meas : ∀ d : ℕ, MeasurableSet (T d) := fun d ↦ by
    dsimp [T]; split_ifs <;> first | exact measurableSet_Ioc | exact measurableSet_Iic
  have hev : {ω | (∀ d ∈ Finset.Ico (τ + 1) L, r₁ ^ d * Zmk (t - d) ω ≤ 1) ∧
        Zmk (t - τ) ω ∈ Set.Ioc C₀ (2 * C₀) ∧ ∀ d ∈ Finset.range τ, Zmk (t - d) ω ≤ ε₀} =
      ⋂ d ∈ Finset.range L, (fun ω ↦ Zmk (t - d) ω) ⁻¹' T d := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range,
      Finset.mem_Ico]
    have hinv (d : ℕ) : Zmk (t - d) ω ≤ (r₁ ^ d)⁻¹ ↔ r₁ ^ d * Zmk (t - d) ω ≤ 1 := by
      rw [← one_div, le_div_iff₀ (pow_pos hr₁.1 d), mul_comm]
    refine ⟨fun ⟨hc, ha1, ha2⟩ d hd ↦ ?_, fun H ↦ ⟨fun d ⟨h1, h2⟩ ↦ ?_, ?_, fun d hd ↦ ?_⟩⟩
    · dsimp [T]; split_ifs with h1 h2
      exacts [h1 ▸ ha1, ha2 d h2, (hinv d).mpr (hc d ⟨by omega, hd⟩)]
    · have hm := H d h2; dsimp [T] at hm
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega] at hm
      exact (hinv d).mp hm
    · simpa [T] using H τ (by dsimp [L]; omega)
    · have hm := H d (by dsimp [L]; omega); dsimp [T] at hm
      rwa [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd hd h] at hm
  let Zs : ℕ → Ω → ℝ := fun d ω ↦ Zmk (t - d) ω
  have hinj : Function.Injective (fun d : ℕ ↦ t - (d : ℤ)) := fun a b h ↦ by dsimp at h; omega
  have hbi := (hZmk_ind.precomp hinj).meas_biInter (S := Finset.range L)
    (s := fun d ↦ Zs d ⁻¹' T d) fun d _ ↦ ⟨T d, hT_meas d, rfl⟩
  rw [hev, measureReal_def, hbi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  rw [show Finset.range L = Finset.range (τ + 1) ∪ Finset.Ico (τ + 1) L by ext d; simp [L]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), Finset.prod_range_succ]
  have hact1 : P.real (Zs τ ⁻¹' T τ) = Real.exp (-γ / (2 * C₀)) - Real.exp (-γ / C₀) := by
    rw [show T τ = Set.Ioc C₀ (2 * C₀) by simp [T]]
    exact frechet_measureReal_Ioc hγ hC₀ (by linarith) (hZmk_law _)
  have hact2 : ∏ d ∈ Finset.range τ, P.real (Zs d ⁻¹' T d) = (Real.exp (-γ / ε₀)) ^ τ := by
    have hterm : ∀ d ∈ Finset.range τ, P.real (Zs d ⁻¹' T d) = Real.exp (-γ / ε₀) := fun d hd ↦ by
      have hd' := Finset.mem_range.mp hd
      rw [show T d = Set.Iic ε₀ by simp [T, hd'.ne, hd']]
      exact frechet_measureReal_Iic hγ hε₀ (hZmk_law _)
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  have hcool : Real.exp (-γ / (1 - r₁)) ≤ ∏ d ∈ Finset.Ico (τ + 1) L, P.real (Zs d ⁻¹' T d) := by
    have hterm : ∀ d ∈ Finset.Ico (τ + 1) L,
        P.real (Zs d ⁻¹' T d) = Real.exp (-γ * r₁ ^ d) := fun d hd ↦ by
      have hTd : T d = Set.Iic ((r₁ ^ d)⁻¹) := by
        rw [Finset.mem_Ico] at hd; dsimp [T]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
      rw [hTd]; change P.real {ω | Zmk (t - d) ω ≤ (r₁ ^ d)⁻¹} = _
      rw [frechet_measureReal_Iic hγ (inv_pos.mpr (pow_pos hr₁.1 d)) (hZmk_law _), div_inv_eq_mul]
    rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_le_exp,
      neg_div, neg_mul, neg_le_neg_iff, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr₁.1.le hr₁.2).sum_le_tsum _
      (fun d _ ↦ pow_nonneg hr₁.1.le d) |>.trans_eq
      (tsum_geometric_of_lt_one hr₁.1.le hr₁.2)) hγ.le
  rw [hact1, hact2]
  have hp1 : 0 ≤ (Real.exp (-γ / (2 * C₀)) - Real.exp (-γ / C₀)) * (Real.exp (-γ / ε₀)) ^ τ := by
    refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) (pow_nonneg (Real.exp_pos _).le _)
    rw [neg_div, neg_div, neg_le_neg_iff]; exact div_le_div_of_nonneg_left hγ.le hC₀ (by linarith)
  exact (mul_le_mul_of_nonneg_right hcool hp1).trans_eq (by ring)

/-- **Geometric Rate of Convergence (`Sections/inference.tex` L62)**:
For a stationary `Max-ARMA(p, q)` process with `Fréchet(σ)` marginals and identifiable `α_i`,
there exist `C > 0` and `ρ ∈ [0, 1)` such that
`P(davisResnickEst X n i ≠ α_i) ≤ C ρ^n` for all `n ≥ i.1 + 2`. -/
theorem exists_geom_bound_davisResnickEst_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ σ : ℝ}
    (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X) (hσ : 0 < σ)
    (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P)
    {i : Fin p} (hi : IsArCoeffIdentifiable hp α β i) :
    ∃ C > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ n : ℕ, i.1 + 2 ≤ n → P.real {ω | davisResnickEst X n i ω ≠ α i} ≤ C * ρ ^ n := by
  obtain ⟨hstat, _, hae⟩ :=
    isStationaryMaxArmaCoeffs_and_gammaParam_of_isMaxArmaProcess hX hstat_X hσ hX0
  obtain ⟨hP, hc, hγ, hind, hZ, _, _, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP
  let Zmk : ℤ → Ω → ℝ := fun s ↦ (hZ s).aemeasurable.mk (Z s)
  have hZmk_ae : ∀ s, Z s =ᵐ[P] Zmk s := fun s ↦ (hZ s).aemeasurable.ae_eq_mk
  have hZmk_meas : ∀ s, Measurable (Zmk s) := fun s ↦ (hZ s).aemeasurable.measurable_mk
  have hZmk_ind : iIndepFun Zmk P := (iIndepFun_congr hZmk_ae).mp hind
  have hZmk_law s : HasLaw (Zmk s) (frechetScaleMeasure 1 γ) P := (hZ s).congr (hZmk_ae s).symm
  let Y : ℤ → Ω → ℝ := causalMaxArma hp α β Zmk
  have hXY : ∀ s, X s =ᵐ[P] Y s := fun s ↦ (hae s).trans (causalMaxArma_ae_eq hp α β hZmk_ae s)
  obtain ⟨τ, hi_le, _, hγτ_pos, hγr_pos, hγ_eq_mul⟩ := exists_lag_eq_alpha_mul_gammaSeq hc hi
  obtain ⟨r₁, hr₁_mem, B₀, hB₀, hdecay⟩ := gammaSeq_le_const_mul_pow hstat
  have hr₁_pos : 0 < r₁ := hr₁_mem.1; have hr₁_lt : r₁ < 1 := hr₁_mem.2
  let L₀ : ℕ := τ + 1; let B₁ : ℝ := B₀ / r₁ ^ (i.1 + 1)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀; have hB₁_pos : 0 < B₁ := by positivity
  let C₀ : ℝ := max (2 * B₁ / gammaSeq hp α β τ) (2 * B₁ / gammaSeq hp α β (τ - (i.1 + 1))) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hC₀_1 : 2 * B₁ < gammaSeq hp α β τ * C₀ :=
    (div_lt_iff₀' hγτ_pos).mp ((le_max_left _ _).trans_lt (lt_add_one _))
  have hC₀_2 : 2 * B₁ < gammaSeq hp α β (τ - (i.1 + 1)) * C₀ :=
    (div_lt_iff₀' hγr_pos).mp ((le_max_right _ _).trans_lt (lt_add_one _))
  let ε₀ : ℝ := B₁ / (betaMax β + 1)
  have hε₀_pos : 0 < ε₀ := div_pos hB₁_pos (by linarith [hc.betaMax_pos])
  have hε₀_le : ∀ d : ℕ, gammaSeq hp α β d * ε₀ ≤ B₁ := fun d ↦ by
    dsimp [ε₀]; rw [mul_div_assoc', div_le_iff₀ (by linarith [hc.betaMax_pos]), mul_comm B₁ _]
    exact mul_le_mul_of_nonneg_right (by linarith [gammaSeq_le_betaMax hstat d]) hB₁_pos.le
  let C_E : ℝ := γ / (1 - r₁); have hCE_pos : 0 < C_E := div_pos hγ (sub_pos.mpr hr₁_lt)
  let p_star : ℝ := Real.exp (-γ / (1 - r₁)) *
    ((Real.exp (-γ / (2 * C₀)) - Real.exp (-γ / C₀)) * (Real.exp (-γ / ε₀)) ^ τ)
  have hC₀_exp : Real.exp (-γ / C₀) < Real.exp (-γ / (2 * C₀)) := Real.exp_lt_exp.mpr (by
    rw [neg_div, neg_div, neg_lt_neg_iff]; exact div_lt_div_of_pos_left hγ hC₀_pos (by linarith))
  have hp_pos : 0 < p_star :=
    mul_pos (Real.exp_pos _) (mul_pos (sub_pos.mpr hC₀_exp) (pow_pos (Real.exp_pos _) _))
  have hp_le1 : p_star ≤ 1 := (mem_block_prob_good hγ hr₁_mem hC₀_pos hε₀_pos hZmk_ind
    hZmk_law (L₁ := 0) 0).trans measureReal_le_one
  obtain ⟨L₁_raw, hL₁_raw⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_pos.le hr₁_lt).eventually (Iio_mem_nhds
      (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
        (div_pos (div_pos hp_pos (by norm_num : (0 : ℝ) < 12)) hCE_pos))))
  let L₁ : ℕ := max 1 L₁_raw
  obtain ⟨hr₁_L₁_lt, hCE_L₁_lt⟩ := lt_min_iff.mp (hL₁_raw L₁ (le_max_right 1 L₁_raw))
  have hCE_L₁_p : C_E * r₁ ^ L₁ ≤ p_star / 12 := ((lt_div_iff₀' hCE_pos).mp hCE_L₁_lt).le
  let L : ℕ := L₁ + L₀; have hL_pos : 0 < L := by dsimp [L, L₀]; omega
  have hr₁_L_14 : r₁ ^ L ≤ 1 / 4 :=
    (pow_le_pow_of_le_one hr₁_pos.le hr₁_lt.le (by dsimp [L]; omega : L₁ ≤ L)).trans hr₁_L₁_lt.le
  let ρ₀ : ℝ := 1 - p_star / 12
  have hρ₀_mem : ρ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ρ₀]; linarith, by dsimp [ρ₀]; linarith⟩
  let ρ : ℝ := ρ₀ ^ ((1 : ℝ) / (L : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hρ₀_mem.1 _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one hρ₀_mem.1.le hρ₀_mem.2 (by positivity)
  let C : ℝ := 2 * (ρ⁻¹) ^ (i.1 + 1 + L)
  refine ⟨C, by positivity, ρ, ⟨hρ_pos.le, hρ_lt⟩, fun n hn ↦ ?_⟩
  let K : ℕ := (n - (i.1 + 1)) / L
  have hgeom_bridge : 2 * ρ₀ ^ K ≤ C * ρ ^ n := by
    have hn_le : n ≤ K * L + (i.1 + 1 + L) := by
      have hdiv := Nat.div_add_mod (n - (i.1 + 1)) L
      have := Nat.mod_lt (n - (i.1 + 1)) hL_pos; rw [mul_comm L K] at hdiv; omega
    have hρ_L : ρ ^ L = ρ₀ := by
      dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ₀_mem.1.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hL_pos.ne'), Real.rpow_one]
    have hρ_pow : ρ₀ ^ K ≤ (ρ⁻¹) ^ (i.1 + 1 + L) * ρ ^ n := calc
      ρ₀ ^ K = ρ ^ (K * L) := by rw [← hρ_L, ← pow_mul, mul_comm]
      _ = (ρ⁻¹) ^ (i.1 + 1 + L) * (ρ ^ (i.1 + 1 + L) * ρ ^ (K * L)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
      _ ≤ (ρ⁻¹) ^ (i.1 + 1 + L) * ρ ^ n := by
          rw [← pow_add, add_comm (i.1 + 1 + L)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hn_le)
            (by positivity)
    dsimp [C]; linarith
  by_cases hK : K = 0
  · rw [hK, pow_zero, mul_one] at hgeom_bridge
    exact measureReal_le_one.trans (by linarith)
  have hK_pos : 1 ≤ K := Nat.pos_of_ne_zero hK
  let a : ℕ → ℤ := fun j ↦ ((i.1 + 1 : ℕ) : ℤ) + (j : ℤ) * (L : ℤ)
  let B : ℕ → Set ℤ := fun j ↦ match j with
    | 0 => Set.Iic (a 0) | j' + 1 => Set.Ioc (a j') (a (j' + 1))
  have hB_disj : Pairwise fun j k ↦ Disjoint (B j) (B k) := by
    have hlt (j k : ℕ) (hjk : j < k) : Disjoint (B j) (B k) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine Set.disjoint_left.mpr fun s hsj hsk ↦ ?_
      have ha_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → a m₁ ≤ a m₂ := fun _ _ hm ↦ by dsimp [a]; gcongr
      cases j with
      | zero => exact not_lt.mpr (hsj.trans (ha_mono 0 k' (Nat.zero_le k'))) hsk.1
      | succ j' => exact not_lt.mpr (hsj.2.trans (ha_mono (j' + 1) k' (by omega))) hsk.1
    exact fun j k hne ↦ hne.lt_or_gt.elim (hlt j k) fun h ↦ (hlt k j h).symm
  let E : ℕ → Ω → ℝ := fun j ω ↦ match j with
    | 0 => causalMaxArma (le_refl 1) ![r₁] ![1] Zmk (a 0) ω
    | j' + 1 => (Finset.range L).sup' ⟨0, Finset.mem_range.mpr hL_pos⟩
        fun d ↦ r₁ ^ d * Zmk (a (j' + 1) - d) ω
  have hE_meas : ∀ j : ℕ, Measurable[TauCeti.Probability.blockSigma Zmk (B j)] (E j) := by
    rintro (_ | j')
    · rw [show E 0 = causalMaxArma (le_refl 1) ![r₁] ![1]
          (fun s ω ↦ if s ≤ a 0 then Zmk s ω else 0) (a 0) from funext fun ω ↦ by
        simp only [E, causalMaxArma_apply]
        exact congrArg iSup (funext fun d ↦ by simp [show a 0 - (d : ℤ) ≤ a 0 by omega])]
      exact measurable_blockSigma_Zmask (le_refl 1) ![r₁] ![1] (· ≤ a 0) (a 0)
    · refine measurable_finset_sup' _ ⟨0, Finset.mem_range.mpr hL_pos⟩ _ fun d hd ↦
        measurable_const.mul (TauCeti.Probability.measurable_blockSigma_of_mem (by
          rw [Finset.mem_range] at hd; dsimp [B, a]; exact ⟨by nlinarith, by omega⟩))
  have hE_tail : ∀ j : ℕ, ∀ M > 0, P.real {ω | M < E j ω} ≤ C_E / M := by
    rintro (_ | j') M hM
    · exact prob_envelope_gt_le hγ hr₁_mem hZmk_ind hZmk_law (a 0) hM
    · refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
        (prob_envelope_gt_le hγ hr₁_mem hZmk_ind hZmk_law (a (j' + 1)) hM)
      filter_upwards [ae_bddAbove_causalMaxArma_terms (isStationaryMaxArmaCoeffs_one hr₁_mem)
        hγ hZmk_law (a (j' + 1))] with ω hbdd hlt
      refine hlt.trans_le (Finset.sup'_le _ _ fun d _ ↦ ?_)
      rw [causalMaxArma_apply]; simpa [gammaSeq_one_one] using le_ciSup hbdd d
  classical
  let R_cap : ℕ → Ω → ℕ := fun j ω ↦
    ((Finset.range K).filter fun m ↦ (r₁⁻¹) ^ (L₁ + m * L) < E j ω).card
  have hR_meas (j : ℕ) : Measurable[TauCeti.Probability.blockSigma Zmk (B j)] (R_cap j) := by
    simp_rw [R_cap, Finset.card_filter]
    exact Finset.measurable_sum (m := TauCeti.Probability.blockSigma Zmk (B j)) (Finset.range K)
      fun _ _ ↦ Measurable.ite (measurableSet_lt measurable_const (hE_meas j))
        measurable_const measurable_const
  have hr_inv_mono : ∀ a b : ℕ, a ≤ b → (r₁⁻¹) ^ (L₁ + a * L) ≤ (r₁⁻¹) ^ (L₁ + b * L) :=
    fun a b hab ↦ pow_le_pow_right₀ (one_le_inv₀ hr₁_pos |>.mpr hr₁_lt.le) (by nlinarith)
  have hR_tail (j m : ℕ) :
      P.real {ω | m + 1 ≤ R_cap j ω} ≤ C_E * r₁ ^ L₁ * (r₁ ^ L) ^ m := by
    refine ((measureReal_mono (s₁ := {ω | m + 1 ≤ R_cap j ω})
      (s₂ := {ω | (r₁⁻¹) ^ (L₁ + m * L) < E j ω})
      fun ω (hω : m + 1 ≤ R_cap j ω) ↦ ?_).trans
      (hE_tail j ((r₁⁻¹) ^ (L₁ + m * L)) (by positivity))).trans_eq
      (by rw [div_eq_mul_inv, inv_pow, inv_inv, pow_add, pow_mul]; ring)
    change (r₁⁻¹) ^ (L₁ + m * L) < E j ω; by_contra! hle
    have hsub_r : (Finset.range K).filter (fun s ↦ (r₁⁻¹) ^ (L₁ + s * L) < E j ω) ⊆
        Finset.range m := fun s hs ↦ by
      rw [Finset.mem_filter] at hs; rw [Finset.mem_range]; by_contra! hlt
      exact hs.2.not_ge (hle.trans (hr_inv_mono m s hlt))
    have hcard := (Finset.card_le_card hsub_r).trans_eq (Finset.card_range m)
    dsimp [R_cap] at hω; omega
  have hR_le_imp (j : ℕ) (ω : Ω) (m : ℕ) (hm : m ∈ Finset.range K) (hRm : R_cap j ω ≤ m) :
      E j ω ≤ (r₁⁻¹) ^ (L₁ + m * L) := by
    by_contra! hlt; have hm_lt : m + 1 ≤ K := Finset.mem_range.mp hm
    have hsub_r : Finset.range (m + 1) ⊆
        (Finset.range K).filter fun s ↦ (r₁⁻¹) ^ (L₁ + s * L) < E j ω := fun s hs ↦ by
      rw [Finset.mem_range] at hs; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (hr_inv_mono s m (by omega)).trans_lt hlt⟩
    exact absurd ((Finset.card_range (m + 1)).symm.trans_le (Finset.card_le_card hsub_r))
      (Nat.not_le_of_gt (Nat.lt_succ_of_le hRm))
  let G : ℕ → Ω → Prop := fun k ω ↦
    (∀ d ∈ Finset.Ico L₀ L, r₁ ^ d * Zmk (a k - d) ω ≤ 1) ∧
      Zmk (a k - τ) ω ∈ Set.Ioc C₀ (2 * C₀) ∧ ∀ d ∈ Finset.range τ, Zmk (a k - d) ω ≤ ε₀
  have hG_meas (k : ℕ) (hk : 1 ≤ k) :
      MeasurableSet[TauCeti.Probability.blockSigma Zmk (B k)] {ω | G k ω} := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hZ_m (d : ℕ) (hd : d < L) : Measurable[TauCeti.Probability.blockSigma Zmk (B (k' + 1))]
        (fun ω ↦ Zmk (a (k' + 1) - d) ω) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zmk)
        (by dsimp [B, a]; exact ⟨by nlinarith, by omega⟩)
    rw [show {ω | G (k' + 1) ω} =
        (⋂ d ∈ Finset.Ico L₀ L, (fun ω ↦ r₁ ^ d * Zmk (a (k' + 1) - d) ω) ⁻¹' Set.Iic 1) ∩
        ((fun ω ↦ Zmk (a (k' + 1) - τ) ω) ⁻¹' Set.Ioc C₀ (2 * C₀) ∩
        ⋂ d ∈ Finset.range τ, (fun ω ↦ Zmk (a (k' + 1) - d) ω) ⁻¹' Set.Iic ε₀) by ext ω; simp [G]]
    exact (MeasurableSet.biInter (Finset.countable_toSet (Finset.Ico L₀ L)) fun d hd ↦
      (measurable_const.mul (hZ_m d (Finset.mem_Ico.mp hd).2)) measurableSet_Iic).inter
      (((hZ_m τ (by dsimp [L, L₀]; omega)) measurableSet_Ioc).inter
      (MeasurableSet.biInter (Finset.countable_toSet (Finset.range τ)) fun d hd ↦
        (hZ_m d (by have := Finset.mem_range.mp hd; dsimp [L, L₀]; omega)) measurableSet_Iic))
  let W : ℕ → Ω → ℕ := fun j ω ↦
    if j = 0 then R_cap 0 ω else R_cap j ω + (if ¬ G j ω then 1 else 0)
  have hW_meas : ∀ j : ℕ, Measurable[TauCeti.Probability.blockSigma Zmk (B j)] (W j) := by
    rintro (_ | j')
    · simpa [W] using hR_meas 0
    · simp only [W, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (hR_meas (j' + 1)).add (Measurable.ite (hG_meas (j' + 1) (by omega)).compl
        measurable_const measurable_const)
  let f : ℕ → Ω → ℝ := fun j ω ↦ (3 / 2 : ℝ) ^ min (W j ω) K
  have hle_b (j : ℕ) := TauCeti.Probability.blockSigma_le (B j) fun s _ ↦ hZmk_meas s
  have hf_meas (j : ℕ) : Measurable[TauCeti.Probability.blockSigma Zmk (B j)] (f j) :=
    measurable_from_top.comp ((hW_meas j).min measurable_const)
  have hf_amb (j : ℕ) : Measurable (f j) := (hf_meas j).mono (hle_b j) le_rfl
  have hR_amb (j : ℕ) : Measurable (R_cap j) := (hR_meas j).mono (hle_b j) le_rfl
  have hint_pow (g : Ω → ℕ) (hg : Measurable g) :
      Integrable (fun ω ↦ (3 / 2 : ℝ) ^ min (g ω) K) P :=
    Integrable.of_bound (measurable_from_top.comp (hg.min measurable_const)).aestronglyMeasurable
      ((3 / 2 : ℝ) ^ K) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) _)]
        exact pow_le_pow_right₀ (by norm_num) (min_le_right _ _))
  have hf_int (j : ℕ) : Integrable (f j) P := hint_pow (W j) ((hW_meas j).mono (hle_b j) le_rfl)
  have hint_R_diff (j : ℕ) : Integrable (fun ω ↦ (3 / 2 : ℝ) ^ min (R_cap j ω) K - 1) P :=
    (hint_pow (R_cap j) (hR_amb j)).sub (integrable_const 1)
  have hsum_R_int (j : ℕ) : ∫ ω, ((3 / 2 : ℝ) ^ min (R_cap j ω) K - 1) ∂P ≤ C_E * r₁ ^ L₁ := by
    have hm_set (m : ℕ) : MeasurableSet {ω' : Ω | m + 1 ≤ R_cap j ω'} :=
      (hR_amb j) (measurableSet_Ici (a := m + 1))
    simp_rw [show ∀ ω : Ω, (3 / 2 : ℝ) ^ min (R_cap j ω) K - 1 = ∑ m ∈ Finset.range K,
        {ω' : Ω | m + 1 ≤ R_cap j ω'}.indicator (fun _ ↦ (1 / 2 : ℝ) * (3 / 2) ^ m) ω from
      fun ω ↦ u_pow_min_sub_one_eq_sum.trans (Finset.sum_congr rfl fun m _ ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, pow_succ]
        split_ifs <;> first | omega | ring)]
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ (integrable_const _).indicator (hm_set m)]
    have hterm (m : ℕ) (_ : m ∈ Finset.range K) :
        ∫ ω, {ω' : Ω | m + 1 ≤ R_cap j ω'}.indicator
          (fun _ ↦ (1 / 2 : ℝ) * (3 / 2) ^ m) ω ∂P ≤
          (1 / 2 : ℝ) * (C_E * r₁ ^ L₁) * (1 / 2 : ℝ) ^ m := by
      rw [integral_indicator_const _ (hm_set m), smul_eq_mul]
      have hur : (3 / 2 : ℝ) * r₁ ^ L ≤ 1 / 2 := by linarith [hr₁_L_14]
      refine (mul_le_mul_of_nonneg_right (hR_tail j m) (by positivity)).trans ?_
      rw [show C_E * r₁ ^ L₁ * (r₁ ^ L) ^ m * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m) =
          (1 / 2 : ℝ) * (C_E * r₁ ^ L₁) * ((3 / 2 : ℝ) * r₁ ^ L) ^ m by rw [mul_pow]; ring]
      gcongr
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_halves_le_two K) (by positivity)).trans_eq (by ring)
  have hf0_bound : ∫ ω, f 0 ω ∂P ≤ 2 := by
    simp_rw [show ∀ ω : Ω, f 0 ω = 1 + ((3 / 2 : ℝ) ^ min (R_cap 0 ω) K - 1) by
      intro ω; simp [f, W]]
    rw [integral_add (integrable_const 1) (hint_R_diff 0), integral_const, smul_eq_mul,
      probReal_univ, mul_one]; linarith [hsum_R_int 0, hCE_L₁_p, hp_le1]
  have hfk_bound : ∀ k ∈ Finset.range K, (2 / 3 : ℝ) * ∫ ω, f (k + 1) ω ∂P ≤ ρ₀ := fun k _ ↦ by
    let j := k + 1
    have hj1 : 1 ≤ j := by omega
    let S : Set Ω := {ω | G j ω ∧ R_cap j ω = 0}
    have hGR_amb : MeasurableSet S :=
      (hle_b j _ (hG_meas j hj1)).inter ((hR_amb j) (measurableSet_singleton 0))
    have hGR_prob : p_star / 2 ≤ P.real S := by
      have h1 := (measureReal_mono (s₁ := {ω | G j ω}) (s₂ := S ∪ {ω | 1 ≤ R_cap j ω})
        fun ω hG ↦ (Nat.eq_zero_or_pos (R_cap j ω)).imp (fun h0 ↦ ⟨hG, h0⟩) id).trans
        (measureReal_union_le (μ := P) S {ω | 1 ≤ R_cap j ω})
      have h2 := hR_tail j 0; simp only [pow_zero, mul_one] at h2
      linarith [mem_block_prob_good hγ hr₁_mem hC₀_pos hε₀_pos hZmk_ind hZmk_law
        (τ := τ) (L₁ := L₁) (a j), hCE_L₁_p]
    have hpt (ω : Ω) : (2 / 3 : ℝ) * f j ω ≤
        1 - (1 / 3 : ℝ) * S.indicator (fun _ ↦ (1 : ℝ)) ω +
          ((3 / 2 : ℝ) ^ min (R_cap j ω) K - 1) := by
      dsimp [f, W]
      by_cases hGR : ω ∈ S
      · have hW0 : R_cap j ω + (if ¬ G j ω then 1 else 0) = 0 := by simp [hGR.1, hGR.2]
        rw [hW0, hGR.2, Nat.zero_min, pow_zero, mul_one, Set.indicator_of_mem hGR]; norm_num
      · have hW_le : min (R_cap j ω + if ¬ G j ω then 1 else 0) K ≤ min (R_cap j ω) K + 1 := by
          split_ifs <;> omega
        have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hW_le
        rw [pow_succ] at hpow; rw [Set.indicator_of_notMem hGR, mul_zero, sub_zero]; linarith
    have hint_I := ((integrable_const (1 : ℝ) (μ := P)).indicator hGR_amb).const_mul (1 / 3 : ℝ)
    have hint_R1 : Integrable (fun ω ↦ (1 : ℝ) - 1 / 3 * S.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_const (1 : ℝ) (μ := P)).sub hint_I
    have hint := integral_mono ((hf_int j).const_mul _) (hint_R1.add (hint_R_diff j)) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hint_R1 (hint_R_diff j),
      integral_sub (integrable_const 1) hint_I, integral_const_mul,
      integral_indicator_const _ hGR_amb, smul_eq_mul, mul_one, integral_const, smul_eq_mul,
      probReal_univ, mul_one] at hint
    dsimp only [ρ₀]; linarith [hsum_R_int j, hCE_L₁_p, hGR_prob]
  have hprod_bound : (2 / 3 : ℝ) ^ K * ∫ ω, (∏ j ∈ Finset.range (K + 1), f j ω) ∂P ≤
      2 * ρ₀ ^ K := by
    rw [integral_prod_range_of_blockSigma hZmk_meas hZmk_ind hB_disj hf_meas (K + 1),
      Finset.prod_range_succ',
      show (2 / 3 : ℝ) ^ K * ((∏ k ∈ Finset.range K, ∫ ω, f (k + 1) ω ∂P) * ∫ ω, f 0 ω ∂P) =
        (∫ ω, f 0 ω ∂P) * ∏ k ∈ Finset.range K, ((2 / 3 : ℝ) * ∫ ω, f (k + 1) ω ∂P) by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; ring]
    have hfk_nn : ∀ k ∈ Finset.range K, 0 ≤ (2 / 3 : ℝ) * ∫ ω, f (k + 1) ω ∂P := fun k _ ↦
      mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ by dsimp [f]; positivity)
    exact mul_le_mul hf0_bound (by simpa using Finset.prod_le_prod₀ hfk_nn hfk_bound)
      (Finset.prod_nonneg hfk_nn) (by norm_num)
  have hY_k : ∀ᵐ ω ∂P, ∀ k ∈ Finset.Icc 1 K,
      BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * Zmk (a k - d) ω) ∧
      BddAbove (Set.range fun d : ℕ ↦ gammaSeq hp α β d * Zmk (a k - ((i.1 : ℤ) + 1) - d) ω) ∧
      0 < Y (a k - ((i.1 : ℤ) + 1)) ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      (ae_bddAbove_causalMaxArma_terms hstat hγ hZmk_law (a k)).and
        ((ae_bddAbove_causalMaxArma_terms hstat hγ hZmk_law (a k - ((i.1 : ℤ) + 1))).and
          (ae_pos_causalMaxArma hstat hγ hZmk_law (a k - ((i.1 : ℤ) + 1))))
  have hsub_fail : {ω | davisResnickEst X n i ω ≠ α i} ≤ᵐ[P]
      {ω | (3 / 2 : ℝ) ^ K ≤ ∏ j ∈ Finset.range (K + 1), f j ω} := by
    filter_upwards [davisResnickEst_ae_eq hXY n i,
      (ae_alpha_le_davisResnickEst hX i hn).mp
        ((davisResnickEst_ae_eq hXY n i).mono fun _ heq hle ↦ heq ▸ hle),
      ae_all_iff.mpr fun s ↦ frechet_ae_pos (hZmk_law s),
      (ae_bddAbove_causalMaxArma_terms (isStationaryMaxArmaCoeffs_one hr₁_mem)
        hγ hZmk_law (a 0)).mono fun _ hω ↦ by simpa [gammaSeq_one_one] using hω,
      hY_k] with ω hEst_eq hEst_le hpos hb0 hYk hne
    rw [hEst_eq] at hne
    have hfail : ∀ k ∈ Finset.Icc 1 K, ¬ (Y (a k) ω = α i * Y (a k - ((i.1 : ℤ) + 1)) ω) := by
      intro k hk heq; have hkm := Finset.mem_Icc.mp hk
      have hak_mem : a k ∈ Finset.Icc ((i.1 : ℤ) + 2) (n : ℤ) := by
        have := (Nat.le_div_iff_mul_le hL_pos).mp hkm.2
        have h2kL : 2 ≤ k * L := by
          simpa using Nat.mul_le_mul hkm.1 (by dsimp [L, L₀]; omega : 2 ≤ L)
        rw [Finset.mem_Icc]; dsimp [a]; constructor <;> omega
      exact hne (le_antisymm ((davisResnickEst_le_of_mem Y hn hak_mem ω).trans_eq
        (by rw [heq]; exact mul_div_cancel_right₀ (α i) (hYk k hk).2.2.ne')) hEst_le)
    have hcov : ∀ k ∈ Finset.Icc 1 K, G k ω → (∀ j < k, R_cap j ω ≤ k - j - 1) →
        Y (a k) ω = α i * Y (a k - ((i.1 : ℤ) + 1)) ω := fun k hk hGk hpast_R ↦ by
      have hkm := Finset.mem_Icc.mp hk
      simpa only [Y, causalMaxArma_apply] using
        block_good_forces_eq hc hi_le hγτ_pos hγr_pos hγ_eq_mul hr₁_mem hB₀_pos hdecay
          hC₀_1 hC₀_2 hε₀_le hpos k hkm.1 hb0 (hYk k hk).1 (hYk k hk).2.1
          hGk.1 hGk.2.1 hGk.2.2 fun j hjk ↦ by
        simpa only [E, causalMaxArma_apply, gammaSeq_one_one] using
          hR_le_imp j ω (k - j - 1) (Finset.mem_range.mpr (by omega)) (hpast_R j hjk)
    exact (pow_le_pow_right₀ (by norm_num) (card_sum_ge_of_all_fail hfail hcov)).trans_eq
      (by simp only [f, W, ← Finset.prod_pow_eq_pow_sum])
  have hprod_int_P : Integrable (fun ω ↦ ∏ j ∈ Finset.range (K + 1), f j ω) P :=
    Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦
      (hf_amb j).aestronglyMeasurable) ((3 / 2 : ℝ) ^ (K * (K + 1))) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ by dsimp [f]; positivity)]
      exact (Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (by norm_num) _) fun j _ ↦
        pow_le_pow_right₀ (by norm_num) (min_le_right _ _)).trans_eq
        (by rw [Finset.prod_const, Finset.card_range, ← pow_mul]))
  have hmarkov := mul_le_mul_of_nonneg_left (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ Finset.prod_nonneg fun j _ ↦ by dsimp [f]; positivity)
    hprod_int_P ((3 / 2 : ℝ) ^ K)) (by positivity : (0 : ℝ) ≤ (2 / 3) ^ K)
  rw [← mul_assoc, ← mul_pow, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_pow,
    one_mul] at hmarkov
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_fail)).trans
    (hmarkov.trans (hprod_bound.trans hgeom_bridge))

/-- As `n → ∞`, `P(davisResnickEst X n i = α_i) → 1` whenever `α_i` is identifiable in a
stationary `Max-ARMA(p, q)` process with `Fréchet(σ)` marginals. -/
theorem tendsto_prob_davisResnickEst_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Z : ℤ → Ω → ℝ} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ} {γ σ : ℝ}
    (hX : IsMaxArmaProcess P X Z hp α β γ) (hstat_X : IsTwoSidedStationary P X) (hσ : 0 < σ)
    (hX0 : HasLaw (X 0) (frechetScaleMeasure 1 σ) P)
    {i : Fin p} (hi : IsArCoeffIdentifiable hp α β i) :
    Tendsto (fun n : ℕ ↦ P.real {ω | davisResnickEst X n i ω = α i}) atTop (𝓝 1) := by
  obtain ⟨hP, _, _, _, _, hX_meas, _, _⟩ := (isMaxArmaProcess_iff P X Z hp α β γ).mp hX
  let _ : IsProbabilityMeasure P := hP
  obtain ⟨C, _, ρ, hρ_mem, hgeom⟩ := exists_geom_bound_davisResnickEst_ne hX hstat_X hσ hX0 hi
  have hne_zero : Tendsto (fun n : ℕ ↦ P.real {ω | davisResnickEst X n i ω ≠ α i})
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1 hρ_mem.2).const_mul C)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨i.1 + 2, fun n hn ↦ hgeom n hn⟩)
  have heq (n : ℕ) : P.real {ω | davisResnickEst X n i ω = α i} =
      1 - P.real {ω | davisResnickEst X n i ω ≠ α i} := by
    have hns : NullMeasurableSet {ω | davisResnickEst X n i ω ≠ α i} P :=
      ((aemeasurable_davisResnickEst hX_meas n i).nullMeasurableSet_preimage
        (measurableSet_singleton (α i))).compl
    rw [show {ω | davisResnickEst X n i ω = α i} = {ω | davisResnickEst X n i ω ≠ α i}ᶜ by
        ext ω; simp,
      measureReal_compl₀ hns, probReal_univ]
  simp_rw [heq]; simpa using tendsto_const_nhds.sub hne_zero

end GeometricRate

end Papers.arxiv_2403_16590
