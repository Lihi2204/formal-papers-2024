module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "The (n,k) game with
   heterogeneous agents", arXiv:2409.09364, https://arxiv.org/abs/2409.09364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2409_09364.Synchronous
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Synchronous $(n, k)$ Game: Binomial Coupling and Normal Waiting-Time Bounds

This module formalizes the unlabelled Lemma in Section 3 of Hsin-Lun Li, *"The $(n,k)$ game with
heterogeneous agents"* (`arXiv:2409.09364`, lines 128–137):
1. Coupling the heterogeneous independent Bernoulli($p_i$) synchronous round distribution with
   homogeneous $\mathrm{Binomial}(n - n_r, p_{\min})$ and $\mathrm{Binomial}(n - n_r, p_{\max})$
   tail probabilities to sandwich the exact average number of rounds $\mathbb{E}[T] + 1 = 1 / q$
   between $1 / \mathrm{binomialTailProb}(n - n_r, k, p_{\max})$ and
   $1 / \mathrm{binomialTailProb}(n - n_r, k, p_{\min})$.
2. Quantitative Berry–Esseen normal tail approximation
   $p_{\mathrm{norm}}(m, k, p) = 1 - \Phi\bigl((k - m p)/\sqrt{m p (1 - p)}\bigr)$ with explicit
   error bound $28 / \sqrt{m p (1 - p)}$, yielding both finite-sample and asymptotic
   ($n - n_r \to \infty$) waiting-time bounds between $1 / p_{\max}$ and $1 / p_{\min}$.

## Main declarations

- `Papers.arxiv_2409_09364.binomialTailProb`: upper binomial tail probability
  $\sum_{j=k}^m \binom{m}{j} p^j (1 - p)^{m - j}$.
- `Papers.arxiv_2409_09364.nonRejectorMinProb`,
  `Papers.arxiv_2409_09364.nonRejectorMaxProb`: minimum and maximum success probabilities over
  non-rejectors.
- `Papers.arxiv_2409_09364.average_rounds_sandwich_binomial`,
  `Papers.arxiv_2409_09364.average_rounds_sandwich_nonRejectorMinMax`: exact finite-$n$
  coupling sandwich for $\mathbb{E}[T] + 1$.
- `Papers.arxiv_2409_09364.normalTailApprox`,
  `Papers.arxiv_2409_09364.abs_binomialTailProb_sub_normalTailApprox_le`: quantitative
  Berry–Esseen normal approximation to the binomial tail.
- `Papers.arxiv_2409_09364.average_rounds_sandwich_normalApprox`,
  `Papers.arxiv_2409_09364.tendsto_average_rounds_sandwich_normalApprox`: finite-sample and
  large-$(n - n_r)$ normal waiting-time sandwich (unlabelled Lemma, lines 135–137).

## Source correspondence

- `main.tex`, lines 128–137 (unlabelled Lemma).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_09364

open Filter MeasureTheory ProbabilityTheory ENNReal
open scoped Topology

public section

/-! ### Binomial Upper Tail and Connection to `ProbabilityTheory.binomial` -/

/-- Upper binomial tail probability $\sum_{j=k}^{m} \binom{m}{j} p^j (1 - p)^{m - j}$. -/
@[expose] noncomputable def binomialTailProb (m k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)

theorem binomialTailProb_def (m k : ℕ) (p : ℝ) :
    binomialTailProb m k p =
      ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) :=
  rfl

theorem binomialTailProb_nonneg (m k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialTailProb m k p := by
  rw [binomialTailProb_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Identification of `binomialTailProb m k p.1` with
`(ProbabilityTheory.binomial m p).real {j | k ≤ j}`. -/
theorem binomialTailProb_eq_binomial_real (m k : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial m p).real {j : ℕ | k ≤ j} = binomialTailProb m k p.1 := by
  have hmeas_sum : ∀ (s : Finset ℕ) (f : ℕ → Measure ℕ) (A : Set ℕ),
      (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
    intro s f A
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [measureReal_def, ProbabilityTheory.binomial_eq_sum_dirac, hmeas_sum]
  have hsub : Finset.Icc k m ⊆ Finset.Iic m := Finset.Icc_subset_Iic_self
  rw [← Finset.sum_subset hsub]
  · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.mem_ofPred_eq, Set.indicator_apply, Pi.one_apply]
    have hterm : ∀ j ∈ Finset.Icc k m,
        ENNReal.ofReal ((m.choose j : ℝ) * p.1 ^ j * (1 - p.1) ^ (m - j)) *
          (if k ≤ j then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal ((m.choose j : ℝ) * p.1 ^ j * (1 - p.1) ^ (m - j)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      simp [hj.1]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ ProbabilityTheory.binomial_nonneg)]
    · rfl
    · intro j _
      exact ProbabilityTheory.binomial_nonneg
  · intro j hj hnot
    rw [Finset.mem_Iic] at hj
    rw [Finset.mem_Icc, not_and_or] at hnot
    have hlt : j < k := by omega
    simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, not_le.mpr hlt]

theorem binomialTailProb_le_one (m k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTailProb m k p ≤ 1 := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  rw [← binomialTailProb_eq_binomial_real m k pI]
  exact measure_real_le_one _ _

theorem binomialTailProb_eq_one_of_zero (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTailProb m 0 p = 1 := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  rw [← binomialTailProb_eq_binomial_real m 0 pI]
  have huniv : {j : ℕ | 0 ≤ j} = Set.univ := by
    ext j; simp
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

theorem binomialTailProb_pos {m k : ℕ} (hk : k ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < binomialTailProb m k p := by
  rw [binomialTailProb_def]
  have hm_mem : m ∈ Finset.Icc k m := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  have hsingle : (m.choose m : ℝ) * p ^ m * (1 - p) ^ (m - m) ≤
      ∑ j ∈ Finset.Icc k m, (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) :=
    Finset.single_le_sum (f := fun j ↦ (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j))
      (fun j _ ↦ ProbabilityTheory.binomial_nonneg (n := m) (k := j) (p := ⟨p, hp0.le, hp1⟩))
      hm_mem
  have hval : (m.choose m : ℝ) * p ^ m * (1 - p) ^ (m - m) = p ^ m := by
    simp
  rw [hval] at hsingle
  exact lt_of_lt_of_le (pow_pos hp0 m) hsingle

/-! ### Threshold Coupling and Finite-$n$ Binomial Sandwich -/

private noncomputable def unitIntervalMeas : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unitIntervalMeas := by
  refine ⟨?_⟩
  rw [unitIntervalMeas, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private noncomputable def unitCubeMeas (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ unitIntervalMeas

private instance (m : ℕ) : IsProbabilityMeasure (unitCubeMeas m) := by
  dsimp only [unitCubeMeas]
  infer_instance

private noncomputable def threshCfg {m : ℕ} (q : Fin m → ℝ) (u : Fin m → ℝ) : Fin m → Bool :=
  fun i ↦ decide (u i ≤ q i)

private lemma measurable_threshCfg {m : ℕ} (q : Fin m → ℝ) : Measurable (threshCfg q) := by
  refine Measurable.of_eval fun i ↦ ?_
  dsimp only [threshCfg]
  have hite : (fun u : Fin m → ℝ ↦ decide (u i ≤ q i)) =
      fun u : Fin m → ℝ ↦ if u i ≤ q i then true else false := by
    ext u; by_cases h : u i ≤ q i <;> simp [h]
  rw [hite]
  exact Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply i))
    measurable_const measurable_const

private lemma unitIntervalMeas_Iic_eq {r : ℝ} (hr1 : r ≤ 1) :
    unitIntervalMeas (Set.Iic r) = ENNReal.ofReal r := by
  rw [unitIntervalMeas, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic r ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hr1⟩
  rw [hinter, Real.volume_Icc, sub_zero]

private lemma unitIntervalMeas_Ioi_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitIntervalMeas (Set.Ioi r) = ENNReal.ofReal (1 - r) := by
  have hcompl : Set.Ioi r = (Set.Iic r)ᶜ := Set.compl_Iic.symm
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, unitIntervalMeas_Iic_eq hr1,
    ENNReal.ofReal_sub 1 hr0, ENNReal.ofReal_one]

private lemma map_threshCfg_unitCubeMeas {m : ℕ} {q : Fin m → ℝ}
    (hq : ∀ i : Fin m, 0 ≤ q i ∧ q i ≤ 1) :
    (unitCubeMeas m).map (threshCfg q) =
      (syncInitPMF (fun _ : Fin m ↦ false) q).toMeasure := by
  classical
  refine Measure.ext fun s _ ↦ ?_
  have hs_fin : (s : Set (Fin m → Bool)) =
      ((Finset.univ.filter fun y : Fin m → Bool ↦ y ∈ s) : Set (Fin m → Bool)) := by
    ext y; simp
  rw [hs_fin, measure_finset_eq_sum_singleton, measure_finset_eq_sum_singleton]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.map_apply (measurable_threshCfg q) (MeasurableSet.singleton y),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y), syncInitPMF_apply]
  have hpre : threshCfg q ⁻¹' {y} =
      Set.pi Set.univ fun i : Fin m ↦ if y i = true then Set.Iic (q i) else Set.Ioi (q i) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      funext_iff, threshCfg]
    refine forall_congr' fun i ↦ ?_
    cases hy : y i <;> simp
  rw [hpre, unitCubeMeas, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := hq i
  cases hy : y i
  · simp [unitIntervalMeas_Ioi_eq h0 h1, InformationTheory.bernoulliPMF_apply_false h0 h1]
  · simp [unitIntervalMeas_Iic_eq h1, InformationTheory.bernoulliPMF_apply_true h0 h1]

private lemma map_opinionCount_binomProduct {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((syncInitPMF (fun _ : Fin m ↦ false) (fun _ : Fin m ↦ p)).toMeasure).map opinionCount =
      ProbabilityTheory.binomial m ⟨p, hp0, hp1⟩ := by
  classical
  induction m with
  | zero =>
    refine Measure.ext fun s _ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ProbabilityTheory.binomial_zero, PMF.toMeasure_apply_fintype,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have huniv0 : (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ ↦ false} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim y (fun _ ↦ false)
    rw [huniv0, Finset.sum_singleton]
    have hop0 : opinionCount (fun _ : Fin 0 ↦ false) = 0 := by
      simp [opinionCount_def]
    simp [hop0, syncInitPMF_apply, Set.indicator_apply]
  | succ m ih =>
    refine Measure.ext fun s _ ↦ ?_
    have hs_eq : (s : Set ℕ) = ⋃ r ∈ s, ({r} : Set ℕ) := by
      ext r; simp
    rw [hs_eq,
      measure_biUnion s.to_countable (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ MeasurableSet.singleton _),
      measure_biUnion s.to_countable (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ MeasurableSet.singleton _)]
    refine tsum_congr fun ⟨r, _⟩ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton r),
      PMF.toMeasure_apply_fintype, ProbabilityTheory.binomial_singleton]
    have hsplit :
        (∑ y : Fin (m + 1) → Bool,
          (opinionCount ⁻¹' ({r} : Set ℕ)).indicator
            (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) y) =
        (∑ b : Bool, ∑ y' : Fin m → Bool,
          (opinionCount ⁻¹' ({r} : Set ℕ)).indicator
            (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) (Fin.cons b y')) := by
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ Bool).sum_comp,
        Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply]
    rw [hsplit, Fintype.sum_bool]
    have hcons_count (b : Bool) (y' : Fin m → Bool) :
        opinionCount (Fin.cons b y') = (if b then 1 else 0) + opinionCount y' := by
      simp only [opinionCount_def, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
    have hcons_pmf (b : Bool) (y' : Fin m → Bool) :
        syncInitPMF (fun _ ↦ false) (fun _ ↦ p) (Fin.cons b y') =
          InformationTheory.bernoulliPMF p b *
            syncInitPMF (fun _ ↦ false) (fun _ ↦ p) y' := by
      simp [syncInitPMF_apply, Fin.prod_univ_succ]
    have hfalse_sum :
        (∑ y' : Fin m → Bool,
          (opinionCount ⁻¹' ({r} : Set ℕ)).indicator
            (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) (Fin.cons false y')) =
        ENNReal.ofReal ((1 - p) * ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r))) := by
      have hih_r := congrFun (congrArg DFunLike.coe ih) {r}
      rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton r),
        PMF.toMeasure_apply_fintype, ProbabilityTheory.binomial_singleton] at hih_r
      have hcongr : ∀ y' : Fin m → Bool,
          (opinionCount ⁻¹' ({r} : Set ℕ)).indicator
            (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) (Fin.cons false y') =
          InformationTheory.bernoulliPMF p false *
            (opinionCount ⁻¹' ({r} : Set ℕ)).indicator
              (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) y' := fun y' ↦ by
        rw [Set.indicator_apply, Set.indicator_apply, hcons_pmf]
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hcons_count, Bool.false_eq_true,
          ↓reduceIte, zero_add]
        split_ifs <;> ring
      simp_rw [hcongr, ← Finset.mul_sum]
      rw [hih_r, InformationTheory.bernoulliPMF_apply_false hp0 hp1,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1)]
    have htrue_sum :
        (∑ y' : Fin m → Bool,
          (opinionCount ⁻¹' ({r} : Set ℕ)).indicator
            (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) (Fin.cons true y')) =
        if r = 0 then 0 else
          ENNReal.ofReal
            (p * ((m.choose (r - 1) : ℝ) * p ^ (r - 1) * (1 - p) ^ (m - (r - 1)))) := by
      cases r with
      | zero =>
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun y' _ ↦ ?_
        rw [Set.indicator_apply]
        simp [hcons_count]
      | succ s =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hih_s := congrFun (congrArg DFunLike.coe ih) {s}
        rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton s),
          PMF.toMeasure_apply_fintype, ProbabilityTheory.binomial_singleton] at hih_s
        have hcongr : ∀ y' : Fin m → Bool,
            (opinionCount ⁻¹' ({s + 1} : Set ℕ)).indicator
              (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) (Fin.cons true y') =
            InformationTheory.bernoulliPMF p true *
              (opinionCount ⁻¹' ({s} : Set ℕ)).indicator
                (syncInitPMF (fun _ ↦ false) (fun _ ↦ p)) y' := fun y' ↦ by
          rw [Set.indicator_apply, Set.indicator_apply, hcons_pmf]
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hcons_count, ↓reduceIte]
          have hiff : 1 + opinionCount y' = s + 1 ↔ opinionCount y' = s := by omega
          simp only [hiff]
          split_ifs <;> ring
        simp_rw [hcongr, ← Finset.mul_sum]
        rw [hih_s, InformationTheory.bernoulliPMF_apply_true hp0 hp1, ← ENNReal.ofReal_mul hp0]
    rw [htrue_sum, hfalse_sum]
    cases r with
    | zero =>
      simp only [↓reduceIte, zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
        Nat.sub_zero]
      ring_nf
    | succ s =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      let pI : unitInterval := ⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩
      rw [← ENNReal.ofReal_add
        (mul_nonneg hp0 (ProbabilityTheory.binomial_nonneg (n := m) (k := s) (p := pI)))
        (mul_nonneg (sub_nonneg.mpr hp1)
          (ProbabilityTheory.binomial_nonneg (n := m) (k := s + 1) (p := pI)))]
      dsimp only [pI]
      congr 1
      by_cases hsm : s ≤ m
      · rcases lt_or_eq_of_le hsm with hlt | heq
        · have hsub1 : m + 1 - (s + 1) = m - s := by omega
          have hsub2 : m - s = (m - (s + 1)) + 1 := by omega
          rw [Nat.choose_succ_succ, Nat.cast_add, hsub1]
          simp only [Nat.succ_eq_add_one]
          rw [pow_succ', hsub2, pow_succ']
          ring
        · subst heq
          rw [Nat.choose_succ_succ, Nat.cast_add,
            Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
          simp [pow_succ']
      · have hs1 : m < s := not_le.mp hsm
        rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < s + 1),
          Nat.choose_eq_zero_of_lt hs1,
          Nat.choose_eq_zero_of_lt (by omega : m < s + 1)]
        simp

theorem binomProductPMF_decided_real_eq (m k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((syncInitPMF (fun _ : Fin m ↦ false) (fun _ : Fin m ↦ p)).toMeasure.real
      {y : Fin m → Bool | k ≤ opinionCount y}) = binomialTailProb m k p := by
  let pI : unitInterval := ⟨p, hp0, hp1⟩
  have hmap := map_opinionCount_binomProduct (m := m) hp0 hp1
  have hpre : {y : Fin m → Bool | k ≤ opinionCount y} = opinionCount ⁻¹' {j : ℕ | k ≤ j} := rfl
  rw [measureReal_def, hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    hmap, ← measureReal_def, binomialTailProb_eq_binomial_real m k pI]

private lemma binomProductPMF_decided_mono {m : ℕ} {q₁ q₂ : Fin m → ℝ}
    (hq₁ : ∀ i : Fin m, 0 ≤ q₁ i ∧ q₁ i ≤ 1) (hq₂ : ∀ i : Fin m, 0 ≤ q₂ i ∧ q₂ i ≤ 1)
    (hle : ∀ i : Fin m, q₁ i ≤ q₂ i) (k : ℕ) :
    (syncInitPMF (fun _ : Fin m ↦ false) q₁).toMeasure.real {y | k ≤ opinionCount y} ≤
      (syncInitPMF (fun _ : Fin m ↦ false) q₂).toMeasure.real {y | k ≤ opinionCount y} := by
  rw [← map_threshCfg_unitCubeMeas hq₁, ← map_threshCfg_unitCubeMeas hq₂,
    measureReal_def, measureReal_def,
    Measure.map_apply (measurable_threshCfg q₁) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_threshCfg q₂) MeasurableSet.of_discrete]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun u hu ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, opinionCount_def] at hu ⊢
  refine hu.trans (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, threshCfg, decide_eq_true_eq] at hi ⊢
  exact hi.trans (hle i)

private noncomputable def nonRejectorEquiv {n : ℕ} (isRejector : Fin n → Bool) :
    Fin (n - rejectorCount isRejector) ≃ nonRejectorSet isRejector :=
  (finCongr (card_nonRejectorSet isRejector).symm).trans (nonRejectorSet isRejector).equivFin.symm

private lemma syncInitPMF_decided_eq_nonRejector_prod {n k : ℕ}
    (isRejector : Fin n → Bool) (p : Fin n → ℝ) :
    (syncInitPMF isRejector p).toMeasure.real {x | decided k x} =
      (syncInitPMF (fun _ : Fin (n - rejectorCount isRejector) ↦ false)
        (fun j ↦ p ((nonRejectorEquiv isRejector j).1))).toMeasure.real
        {y | k ≤ opinionCount y} := by
  classical
  let e := nonRejectorEquiv isRejector
  let proj : (Fin n → Bool) → (Fin (n - rejectorCount isRejector) → Bool) :=
    fun x j ↦ x (e j).1
  have hproj_map :
      (syncInitPMF isRejector p).toMeasure.map proj =
        (syncInitPMF (fun _ : Fin (n - rejectorCount isRejector) ↦ false)
          (fun j ↦ p (e j).1)).toMeasure := by
    refine Measure.ext fun s _ ↦ ?_
    have hs_fin : (s : Set (Fin (n - rejectorCount isRejector) → Bool)) =
        ((Finset.univ.filter fun y ↦ y ∈ s) : Set _) := by
      ext y; simp
    rw [hs_fin, measure_finset_eq_sum_singleton, measure_finset_eq_sum_singleton]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton y),
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y),
      PMF.toMeasure_apply_fintype]
    let x_y : Fin n → Bool := fun i ↦
      if hi : i ∈ nonRejectorSet isRejector then y (e.symm ⟨i, hi⟩) else false
    have hsum_single :
        (∑ x : Fin n → Bool, (proj ⁻¹' {y}).indicator (syncInitPMF isRejector p) x) =
          (proj ⁻¹' {y}).indicator (syncInitPMF isRejector p) x_y := by
      refine Finset.sum_eq_single_of_mem
        (f := fun x : Fin n → Bool ↦ (proj ⁻¹' {y}).indicator (syncInitPMF isRejector p) x)
        x_y (Finset.mem_univ x_y) fun x _ hne ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hmem
      · have hex_rej : ∃ i : Fin n, isRejector i = true ∧ x i = true := by
          by_contra hall
          push Not at hall
          apply hne
          ext i
          by_cases hi : i ∈ nonRejectorSet isRejector
          · have hji := congrFun hmem (e.symm ⟨i, hi⟩)
            simp only [proj, Equiv.apply_symm_apply] at hji
            dsimp only [x_y]
            split_ifs
            exact hji
          · have hrej : isRejector i = true := by
              rw [nonRejectorSet_def, Finset.mem_filter] at hi
              cases hr : isRejector i
              · exact absurd ⟨Finset.mem_univ i, hr⟩ hi
              · rfl
            have hxf : x i = false := Bool.eq_false_of_not_eq_true (hall i hrej)
            dsimp only [x_y]
            split_ifs
            exact hxf
        obtain ⟨i, hrej, hxt⟩ := hex_rej
        rw [syncInitPMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hrej, hxt])
      · rfl
    have hx_mem : x_y ∈ proj ⁻¹' {y} := by
      ext j
      have hj_mem : (e j).1 ∈ nonRejectorSet isRejector := (e j).2
      dsimp only [proj, x_y]
      split_ifs
      exact congrArg y (e.symm_apply_apply j)
    rw [hsum_single, Set.indicator_of_mem hx_mem, syncInitPMF_apply, syncInitPMF_apply,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin n ↦ i ∈ nonRejectorSet isRejector)]
    have hrej_one :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ nonRejectorSet isRejector),
          syncAgentPMF (isRejector i) (p i) (x_y i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hrej : isRejector i = true := by
        have hnot_mem : i ∉ nonRejectorSet isRejector := hi.2
        rw [nonRejectorSet_def, Finset.mem_filter] at hnot_mem
        cases hr : isRejector i
        · exact absurd ⟨Finset.mem_univ i, hr⟩ hnot_mem
        · rfl
      dsimp only [x_y]
      rw [dite_eq_right fun hif ↦ absurd hif hi.2]
      simp [hrej]
    have hnonrej_eq :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ nonRejectorSet isRejector),
          syncAgentPMF (isRejector i) (p i) (x_y i)) =
        ∏ j : Fin (n - rejectorCount isRejector), syncAgentPMF false (p (e j).1) (y j) := by
      refine Finset.prod_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter
          (fun i : Fin n ↦ i ∈ nonRejectorSet isRejector)) ↦
          e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ heq
        exact Subtype.ext_iff.mp (e.symm.injective heq)
      · intro j _
        refine ⟨(e j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e j).2⟩, ?_⟩
        simp
      · intro i hi
        have hi_mem : i ∈ nonRejectorSet isRejector := (Finset.mem_filter.mp hi).2
        have hfalse : isRejector i = false := (Finset.mem_filter.mp hi_mem).2
        have hp_eq : p i = p (e (e.symm ⟨i, hi_mem⟩)).1 := by simp
        simp [x_y, hi_mem, hfalse, hp_eq]
    rw [hnonrej_eq, hrej_one, mul_one]
  have hdec_eq :
      (syncInitPMF isRejector p).toMeasure {x | decided k x} =
        ((syncInitPMF isRejector p).toMeasure.map proj) {y | k ≤ opinionCount y} := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hzero : syncInitPMF isRejector p x = 0
    · rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs <;> simp [hzero]
    · have hno_rej : ∀ i : Fin n, isRejector i = true → x i = false := by
        intro i hrej
        by_contra hxt
        have hxt' : x i = true := Bool.eq_true_of_not_eq_false hxt
        apply hzero
        rw [syncInitPMF_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hrej, hxt'])
      have hcount_eq : opinionCount x = opinionCount (proj x) := by
        simp only [opinionCount_def]
        refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter fun i ↦ x i = true) ↦
            e.symm ⟨i, by
              rw [nonRejectorSet_def, Finset.mem_filter]
              refine ⟨Finset.mem_univ i, ?_⟩
              cases hr : isRejector i
              · rfl
              · exfalso
                have hxf := hno_rej i hr
                have hxt := (Finset.mem_filter.mp hi).2
                simp [hxf] at hxt⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, Equiv.apply_symm_apply]
          exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq
          exact Subtype.ext_iff.mp (e.symm.injective heq)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj] at hj
          refine ⟨(e j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
          simp
      have hiff : decided k x ↔ proj x ∈ {y | k ≤ opinionCount y} := by
        rw [decided_iff, Set.mem_ofPred_eq, hcount_eq]
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · rfl
  rw [measureReal_def, hdec_eq, hproj_map, ← measureReal_def]

/-- Minimum success probability among non-rejectors (`isRejector i = false`). -/
@[expose] noncomputable def nonRejectorMinProb {n : ℕ} (isRejector : Fin n → Bool)
    (p : Fin n → ℝ) (hne : (nonRejectorSet isRejector).Nonempty) : ℝ :=
  (nonRejectorSet isRejector).inf' hne p

/-- Maximum success probability among non-rejectors (`isRejector i = false`). -/
@[expose] noncomputable def nonRejectorMaxProb {n : ℕ} (isRejector : Fin n → Bool)
    (p : Fin n → ℝ) (hne : (nonRejectorSet isRejector).Nonempty) : ℝ :=
  (nonRejectorSet isRejector).sup' hne p

theorem nonRejectorMinProb_le_and_le_nonRejectorMaxProb {n : ℕ} (isRejector : Fin n → Bool)
    (p : Fin n → ℝ) (hne : (nonRejectorSet isRejector).Nonempty)
    {i : Fin n} (hi : isRejector i = false) :
    nonRejectorMinProb isRejector p hne ≤ p i ∧ p i ≤ nonRejectorMaxProb isRejector p hne := by
  have hmem : i ∈ nonRejectorSet isRejector := by
    rw [nonRejectorSet_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, hi⟩
  exact ⟨Finset.inf'_le p hmem, Finset.le_sup' p hmem⟩

/-- Coupling sandwich for the single-round decision probability $q$ in terms of homogeneous
$\mathrm{Binomial}(n - n_r, p_{\min})$ and $\mathrm{Binomial}(n - n_r, p_{\max})$ upper tails. -/
theorem syncInitPMF_decided_sandwich_binomial {n k : ℕ} {isRejector : Fin n → Bool}
    {p : Fin n → ℝ} {pMin pMax : ℝ}
    (hpMin : 0 ≤ pMin) (hp_le : pMin ≤ pMax) (hpMax : pMax ≤ 1)
    (hp : ∀ i : Fin n, isRejector i = false → pMin ≤ p i ∧ p i ≤ pMax) :
    binomialTailProb (n - rejectorCount isRejector) k pMin ≤
      (syncInitPMF isRejector p).toMeasure.real {x | decided k x} ∧
    (syncInitPMF isRejector p).toMeasure.real {x | decided k x} ≤
      binomialTailProb (n - rejectorCount isRejector) k pMax := by
  let m := n - rejectorCount isRejector
  let e := nonRejectorEquiv isRejector
  let q : Fin m → ℝ := fun j ↦ p (e j).1
  have hq_bounds (j : Fin m) : pMin ≤ q j ∧ q j ≤ pMax := by
    have hj_mem : (e j).1 ∈ nonRejectorSet isRejector := (e j).2
    exact hp (e j).1 (Finset.mem_filter.mp hj_mem).2
  have hpMin1 : pMin ≤ 1 := hp_le.trans hpMax
  have hpMax0 : 0 ≤ pMax := hpMin.trans hp_le
  rw [syncInitPMF_decided_eq_nonRejector_prod,
    ← binomProductPMF_decided_real_eq m k hpMin hpMin1,
    ← binomProductPMF_decided_real_eq m k hpMax0 hpMax]
  exact ⟨binomProductPMF_decided_mono (fun _ ↦ ⟨hpMin, hpMin1⟩)
      (fun j ↦ ⟨hpMin.trans (hq_bounds j).1, (hq_bounds j).2.trans hpMax⟩)
      (fun j ↦ (hq_bounds j).1) k,
    binomProductPMF_decided_mono
      (fun j ↦ ⟨hpMin.trans (hq_bounds j).1, (hq_bounds j).2.trans hpMax⟩)
      (fun _ ↦ ⟨hpMax0, hpMax⟩) (fun j ↦ (hq_bounds j).2) k⟩

/-- **Exact finite-$n$ binomial coupling sandwich for the average number of rounds**:
when $k \leq n - n_r$ and $0 < p_{\min} \leq p_i \leq p_{\max} \leq 1$ for all non-rejectors,
$$
\frac{1}{\mathrm{binomialTailProb}(n - n_r, k, p_{\max})}
\leq \mathbb{E}[T] + 1
\leq \frac{1}{\mathrm{binomialTailProb}(n - n_r, k, p_{\min})}.
$$ -/
theorem average_rounds_sandwich_binomial {n k : ℕ} {isRejector : Fin n → Bool}
    {p : Fin n → ℝ} {pMin pMax : ℝ}
    (hk : k ≤ n - rejectorCount isRejector)
    (hpMin : 0 < pMin) (hp_le : pMin ≤ pMax) (hpMax : pMax ≤ 1)
    (hp : ∀ i : Fin n, isRejector i = false → pMin ≤ p i ∧ p i ≤ pMax) :
    1 / binomialTailProb (n - rejectorCount isRejector) k pMax ≤
      (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 ∧
    (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 ≤
      1 / binomialTailProb (n - rejectorCount isRejector) k pMin := by
  have hp_pos : ∀ i : Fin n, isRejector i = false → 0 < p i ∧ p i ≤ 1 := fun i hi ↦
    ⟨lt_of_lt_of_le hpMin (hp i hi).1, (hp i hi).2.trans hpMax⟩
  have hq_pos : 0 < (syncInitPMF isRejector p).toMeasure.real {x | decided k x} :=
    syncInitPMF_decided_pos hk hp_pos
  have hsand := syncInitPMF_decided_sandwich_binomial (k := k) hpMin.le hp_le hpMax hp
  have hpMin1 : pMin ≤ 1 := hp_le.trans hpMax
  have htail_min_pos : 0 < binomialTailProb (n - rejectorCount isRejector) k pMin :=
    binomialTailProb_pos hk hpMin hpMin1
  rw [integral_syncDecisionTimeNat_add_one hq_pos]
  exact ⟨one_div_le_one_div_of_le hq_pos hsand.2,
    one_div_le_one_div_of_le htail_min_pos hsand.1⟩

/-- Specialization of `average_rounds_sandwich_binomial` to `nonRejectorMinProb` and
`nonRejectorMaxProb`. -/
theorem average_rounds_sandwich_nonRejectorMinMax {n k : ℕ} {isRejector : Fin n → Bool}
    {p : Fin n → ℝ} (hne : (nonRejectorSet isRejector).Nonempty)
    (hk : k ≤ n - rejectorCount isRejector)
    (hp : ∀ i : Fin n, isRejector i = false → 0 < p i ∧ p i ≤ 1) :
    1 / binomialTailProb (n - rejectorCount isRejector) k
        (nonRejectorMaxProb isRejector p hne) ≤
      (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 ∧
    (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 ≤
      1 / binomialTailProb (n - rejectorCount isRejector) k
        (nonRejectorMinProb isRejector p hne) := by
  have ⟨i₀, hi₀_mem⟩ := hne
  have hi₀ : isRejector i₀ = false := (Finset.mem_filter.mp hi₀_mem).2
  have hpMin_pos : 0 < nonRejectorMinProb isRejector p hne := by
    rw [nonRejectorMinProb, Finset.lt_inf'_iff]
    intro i hi
    exact (hp i (Finset.mem_filter.mp hi).2).1
  have hpMax_le : nonRejectorMaxProb isRejector p hne ≤ 1 := by
    rw [nonRejectorMaxProb, Finset.sup'_le_iff]
    intro i hi
    exact (hp i (Finset.mem_filter.mp hi).2).2
  have hbounds := nonRejectorMinProb_le_and_le_nonRejectorMaxProb isRejector p hne hi₀
  exact average_rounds_sandwich_binomial hk hpMin_pos (hbounds.1.trans hbounds.2) hpMax_le
    fun i hi ↦ nonRejectorMinProb_le_and_le_nonRejectorMaxProb isRejector p hne hi

/-! ### Quantitative Berry–Esseen Normal Tail Approximation (`main.tex`, lines 128–137) -/

/-- Normal tail approximation $1 - \Phi\bigl((k - m p)/\sqrt{m p (1 - p)}\bigr)$ appearing in the
unlabelled Lemma at `arXiv:2409.09364`, lines 130–131. -/
@[expose] noncomputable def normalTailApprox (m k : ℕ) (p : ℝ) : ℝ :=
  1 - cdf (gaussianReal 0 1) (((k : ℝ) - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p)))

theorem normalTailApprox_def (m k : ℕ) (p : ℝ) :
    normalTailApprox m k p =
      1 - cdf (gaussianReal 0 1) (((k : ℝ) - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p))) :=
  rfl

/-- Standard normal CDF $\Phi$ is $1$-Lipschitz: $|\Phi(y) - \Phi(x)| \leq |y - x|$. -/
theorem abs_cdf_gaussianReal_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x| ≤ |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact this y x (le_of_not_ge hxy)
  have hmono : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) y :=
    (cdf (gaussianReal 0 1)).mono hxy
  have hdiff_set : Set.Iic y \ Set.Iic x = Set.Ioc x y := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
    exact and_comm
  rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hxy),
    cdf_eq_real, cdf_eq_real,
    ← MeasureTheory.measureReal_sdiff (Set.Iic_subset_Iic.mpr hxy) measurableSet_Iic,
    hdiff_set, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc x y),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      gaussianPDFReal_nonneg 0 1 _)]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc x y) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  calc (∫ t in Set.Ioc x y, gaussianPDFReal 0 1 t)
      ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_const
          measurableSet_Ioc fun t _ ↦ ?_
        rw [gaussianPDFReal_def]
        dsimp only
        have hpi : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) :=
          Real.one_le_sqrt.mpr (by norm_num; nlinarith [Real.two_le_pi])
        have hinv : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ hpi
        have hexp : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hsq : 0 ≤ (t - 0) ^ 2 := sq_nonneg _
          norm_num
          linarith
        calc (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
              Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
            ≤ 1 * 1 := mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one
          _ = 1 := mul_one 1
    _ = y - x := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), smul_eq_mul, mul_one]

/-- **Quantitative Berry–Esseen approximation for the upper binomial tail**:
for every $m \geq 1$, $k \in \mathbb{N}$, and $p \in (0, 1)$,
$$
|\mathrm{binomialTailProb}(m, k, p) - \mathrm{normalTailApprox}(m, k, p)|
\leq \frac{28}{\sqrt{m p (1 - p)}}.
$$ -/
theorem abs_binomialTailProb_sub_normalTailApprox_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    |binomialTailProb m k p - normalTailApprox m k p| ≤
      28 / √((m : ℝ) * p * (1 - p)) := by
  classical
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  let ρBool : Measure Bool := (InformationTheory.bernoulliPMF p).toMeasure
  let toReal : Bool → ℝ := fun b ↦ if b then 1 else 0
  let ρ : Measure ℝ := ρBool.map toReal
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  let PBool : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ ρBool
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hρ_int {f : ℝ → ℝ} (hf : Measurable f) :
      ∫ x, f x ∂ρ = p * f 1 + (1 - p) * f 0 := by
    rw [integral_map (Measurable.of_discrete (α := Bool)).aemeasurable hf.aestronglyMeasurable,
      integral_fintype (Integrable.of_finite (μ := ρBool)), Fintype.sum_bool]
    simp only [ρBool, measureReal_def, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
      toReal, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
      InformationTheory.bernoulliPMF_apply_true hp0.le hp1.le,
      InformationTheory.bernoulliPMF_apply_false hp0.le hp1.le,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le)]
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P := by
    have hint_ρ : Integrable (fun u : ℝ ↦ |u| ^ 3) ρ := by
      dsimp only [ρ]
      rw [integrable_map_measure (f := toReal) (g := fun u : ℝ ↦ |u| ^ 3)
        (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (Measurable.of_discrete (α := Bool)).aemeasurable]
      exact Integrable.of_finite (μ := ρBool)
    refine (integrable_map_measure (continuous_abs.pow 3).measurable.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp ?_
    rw [(hmp 0).map_eq]
    exact hint_ρ
  have hmean : P[X 0] = p := by
    have hm0 := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hm0
    rw [← hm0, hρ_int (f := fun y : ℝ ↦ y) measurable_id]
    linarith
  have hvar : Var[X 0; P] = p * (1 - p) := by
    have hX0_aem : AEMeasurable (X 0) P := (measurable_pi_apply 0).aemeasurable
    rw [variance_eq_integral hX0_aem, hmean]
    have hsq := integral_map (μ := P) (φ := X 0) hX0_aem
      (f := fun u : ℝ ↦ (u - p) ^ 2) ((measurable_id.sub_const p).pow_const 2).aestronglyMeasurable
    rw [(hmp 0).map_eq] at hsq
    rw [← hsq, hρ_int (f := fun y : ℝ ↦ (y - p) ^ 2) ((measurable_id.sub_const p).pow_const 2)]
    linarith [show p * (1 - p) ^ 2 + (1 - p) * (0 - p) ^ 2 = p * (1 - p) by ring]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hvar_pos : 0 < Var[X 0; P] := by
    rw [hvar]; exact mul_pos hp0 h1p_pos
  have hcube_le : ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P ≤ p * (1 - p) := by
    rw [hmean]
    have hc := integral_map (μ := P) (φ := X 0) (measurable_pi_apply 0).aemeasurable
      (f := fun u : ℝ ↦ |u - p| ^ 3)
      ((continuous_abs.comp
        (continuous_id.sub continuous_const)).pow 3).measurable.aestronglyMeasurable
    rw [(hmp 0).map_eq] at hc
    rw [← hc,
      hρ_int (f := fun y : ℝ ↦ |y - p| ^ 3)
        ((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).measurable,
      abs_of_pos h1p_pos, show (0 : ℝ) - p = -p by ring, abs_neg, abs_of_pos hp0]
    have hquad : p ^ 2 + (1 - p) ^ 2 ≤ 1 := by nlinarith [mul_pos hp0 h1p_pos]
    calc p * (1 - p) ^ 3 + (1 - p) * p ^ 3
        = p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) := by ring
      _ ≤ p * (1 - p) * 1 := mul_le_mul_of_nonneg_left hquad (mul_pos hp0 h1p_pos).le
      _ = p * (1 - p) := mul_one _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : 0 < √((m : ℝ) * p * (1 - p)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hm_pos hp0) h1p_pos)
  have hscale_eq : √Var[X 0; P] * √(m : ℝ) = √((m : ℝ) * p * (1 - p)) := by
    rw [hvar, ← Real.sqrt_mul (mul_pos hp0 h1p_pos).le]
    congr 1; ring
  have hbe_bound :
      27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(m : ℝ)) ≤
        27 / √((m : ℝ) * p * (1 - p)) := by
    have hden3 : (√Var[X 0; P]) ^ 3 * √(m : ℝ) =
        (p * (1 - p)) * √((m : ℝ) * p * (1 - p)) := by
      calc (√Var[X 0; P]) ^ 3 * √(m : ℝ)
          = (√Var[X 0; P]) ^ 2 * (√Var[X 0; P] * √(m : ℝ)) := by ring
        _ = Var[X 0; P] * √((m : ℝ) * p * (1 - p)) := by
            rw [Real.sq_sqrt hvar_pos.le, hscale_eq]
        _ = (p * (1 - p)) * √((m : ℝ) * p * (1 - p)) := by rw [hvar]
    rw [hden3]
    have hvp : 0 < p * (1 - p) := mul_pos hp0 h1p_pos
    calc 27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((p * (1 - p)) * √((m : ℝ) * p * (1 - p)))
        ≤ 27 * (p * (1 - p)) / ((p * (1 - p)) * √((m : ℝ) * p * (1 - p))) := by
          gcongr
      _ = 27 / √((m : ℝ) * p * (1 - p)) := by
          field_simp [hvp.ne', hden_pos.ne']
  have hbe_pt (z : ℝ) :
      |P.real {ω | (√((m : ℝ) * p * (1 - p)))⁻¹ * ∑ j ∈ Finset.range m, (X j ω - p) ≤ z} -
        cdf (gaussianReal 0 1) z| ≤ 27 / √((m : ℝ) * p * (1 - p)) := by
    have hsup := ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
      hind hident hint3 hvar_pos hm
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(m : ℝ))⁻¹ *
          ∑ j ∈ Finset.range m, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      calc |P.real _ - cdf (gaussianReal 0 1) x|
          ≤ |P.real _| + |cdf (gaussianReal 0 1) x| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            ((abs_of_nonneg measureReal_nonneg).trans_le (measure_real_le_one _ _))
            ((abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _))
        _ = 2 := by norm_num
    have hle := le_csSup hbdd ⟨z, rfl⟩
    dsimp only at hle
    rw [hscale_eq, hmean] at hle hsup
    rw [hmean] at hbe_bound
    exact (hle.trans hsup).trans hbe_bound
  have hmap_inf : PBool.map (fun ω : ℕ → Bool ↦ fun j : ℕ ↦ toReal (ω j)) = P :=
    Measure.infinitePi_map_pi (Y := fun _ : ℕ ↦ ℝ) (f := fun _ : ℕ ↦ toReal)
      (μ := fun _ : ℕ ↦ ρBool) (fun _ ↦ Measurable.of_discrete)
  have hsum_law (u : ℝ) :
      P.real {ω | ∑ j ∈ Finset.range m, X j ω ≤ u} =
        (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ u} := by
    let projB : (ℕ → Bool) → (Fin m → Bool) := fun ω i ↦ ω i.1
    have hprojB_map :
        PBool.map projB =
          (syncInitPMF (fun _ : Fin m ↦ false) (fun _ : Fin m ↦ p)).toMeasure := by
      refine Measure.ext fun s _ ↦ ?_
      have hs_fin : (s : Set (Fin m → Bool)) =
          ((Finset.univ.filter fun y ↦ y ∈ s) : Set _) := by
        ext y; simp
      rw [hs_fin, measure_finset_eq_sum_singleton, measure_finset_eq_sum_singleton]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
          (MeasurableSet.singleton y),
        PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton y), syncInitPMF_apply]
      have hpre : projB ⁻¹' {y} =
          Set.pi ((Finset.range m : Finset ℕ) : Set ℕ)
            fun j : ℕ ↦ if hj : j < m then {y ⟨j, hj⟩} else Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
          Finset.mem_range, projB]
        constructor
        · intro h j hj
          have hji := congrFun h ⟨j, hj⟩
          simp [hj, hji]
        · intro h
          ext i
          have hi := h i.1 i.2
          simpa [i.2] using hi
      dsimp only [PBool]
      rw [hpre,
        Measure.infinitePi_pi (μ := fun _ : ℕ ↦ ρBool)
          (fun j _ ↦ by split_ifs <;> exact MeasurableSet.of_discrete),
        ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [i.2, ρBool]
    have hsum_pre :
        (fun ω : ℕ → Bool ↦ fun j : ℕ ↦ toReal (ω j)) ⁻¹'
          {ω | ∑ j ∈ Finset.range m, X j ω ≤ u} =
        (opinionCount ∘ projB) ⁻¹' {j : ℕ | (j : ℝ) ≤ u} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, X, toReal,
        opinionCount_def, projB]
      rw [← Fin.sum_univ_eq_sum_range]
      have hcast :
          (∑ i : Fin m, (if ω i.1 = true then (1 : ℝ) else 0)) =
            (((Finset.univ.filter fun i : Fin m ↦ ω i.1 = true).card : ℕ) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases ω i.1 <;> simp
      rw [hcast]
    have hmeas_sum : Measurable (fun ω : ℕ → ℝ ↦ ∑ j ∈ Finset.range m, X j ω) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
    have htoReal_meas : Measurable toReal := Measurable.of_discrete
    have hmeas_φ : Measurable (fun ω : ℕ → Bool ↦ fun j : ℕ ↦ toReal (ω j)) :=
      Measurable.of_eval fun j ↦
        htoReal_meas.comp (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) j)
    have hmeas_set : MeasurableSet {ω : ℕ → ℝ | ∑ j ∈ Finset.range m, X j ω ≤ u} :=
      measurableSet_Iic.preimage hmeas_sum
    have hP_map_eq : P {ω | ∑ j ∈ Finset.range m, X j ω ≤ u} =
        (PBool.map (fun ω : ℕ → Bool ↦ fun j : ℕ ↦ toReal (ω j)))
          {ω | ∑ j ∈ Finset.range m, X j ω ≤ u} := by
      rw [hmap_inf]
    rw [measureReal_def, hP_map_eq,
      Measure.map_apply hmeas_φ hmeas_set,
      hsum_pre,
      ← Measure.map_apply
        (Measurable.of_discrete.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1))
        MeasurableSet.of_discrete,
      ← Measure.map_map Measurable.of_discrete (Measurable.of_eval fun i ↦ measurable_pi_apply i.1),
      hprojB_map, map_opinionCount_binomProduct (m := m) hp0.le hp1.le, ← measureReal_def]
  have hstd_iff (u : ℝ) :
      {ω : ℕ → ℝ | (√((m : ℝ) * p * (1 - p)))⁻¹ * ∑ j ∈ Finset.range m, (X j ω - p) ≤
        (u - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p))} =
      {ω : ℕ → ℝ | ∑ j ∈ Finset.range m, X j ω ≤ u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [div_eq_inv_mul, mul_le_mul_iff_of_pos_left (inv_pos.mpr hden_pos)]
    constructor <;> intro h <;> linarith
  cases k with
  | zero =>
    rw [binomialTailProb_eq_one_of_zero m hp0.le hp1.le, normalTailApprox_def, Nat.cast_zero,
      _root_.sub_sub_cancel, abs_of_nonneg (cdf_nonneg _ _)]
    by_cases hvar_small : (m : ℝ) * p * (1 - p) ≤ 1
    · have hsq_le1 : √((m : ℝ) * p * (1 - p)) ≤ 1 := Real.sqrt_le_one.mpr hvar_small
      calc cdf (gaussianReal 0 1) (((0 : ℝ) - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p)))
          ≤ 1 := cdf_le_one _ _
        _ ≤ 28 / 1 := by norm_num
        _ ≤ 28 / √((m : ℝ) * p * (1 - p)) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hsq_le1
    · push Not at hvar_small
      let z₀ := ((0 : ℝ) - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p))
      have hbe0 := hbe_pt z₀
      rw [hstd_iff 0, hsum_law 0] at hbe0
      have hbin0 : (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ 0} = (1 - p) ^ m := by
        have hset0 : {j : ℕ | (j : ℝ) ≤ 0} = ({0} : Set ℕ) := by
          ext j; simp
        rw [hset0, ProbabilityTheory.binomial_real_zero]
      rw [hbin0] at hbe0
      have hpow_le : (1 - p) ^ m ≤ 1 / √((m : ℝ) * p * (1 - p)) := by
        have hbern : 1 + (m : ℝ) * (p / (1 - p)) ≤ (1 + p / (1 - p)) ^ m :=
          one_add_mul_le_pow (by linarith [div_nonneg hp0.le h1p_pos.le]) m
        have h1add : 1 + p / (1 - p) = (1 - p)⁻¹ := by
          field_simp [h1p_pos.ne']
          ring
        rw [h1add, inv_pow] at hbern
        have hinv_le : (1 - p) ^ m ≤ (1 + (m : ℝ) * (p / (1 - p)))⁻¹ := by
          rw [← inv_inv ((1 - p) ^ m)]
          exact inv_anti₀ (by positivity) hbern
        have hden_le : (m : ℝ) * p * (1 - p) ≤ 1 + (m : ℝ) * (p / (1 - p)) := by
          have h1p_le1 : 1 - p ≤ 1 := by linarith
          have h1p_inv : 1 ≤ (1 - p)⁻¹ := (one_le_inv₀ h1p_pos).mpr h1p_le1
          calc (m : ℝ) * p * (1 - p)
              ≤ (m : ℝ) * p * 1 := mul_le_mul_of_nonneg_left h1p_le1 (mul_pos hm_pos hp0).le
            _ ≤ (m : ℝ) * p * (1 - p)⁻¹ :=
                mul_le_mul_of_nonneg_left h1p_inv (mul_pos hm_pos hp0).le
            _ = (m : ℝ) * (p / (1 - p)) := by rw [div_eq_mul_inv]; ring
            _ ≤ 1 + (m : ℝ) * (p / (1 - p)) := le_add_of_nonneg_left zero_le_one
        have hsq_le : √((m : ℝ) * p * (1 - p)) ≤ (m : ℝ) * p * (1 - p) := by
          rw [Real.sqrt_le_left (zero_le_one.trans hvar_small.le)]
          nlinarith
        calc (1 - p) ^ m
            ≤ (1 + (m : ℝ) * (p / (1 - p)))⁻¹ := hinv_le
          _ ≤ ((m : ℝ) * p * (1 - p))⁻¹ := inv_anti₀ (by linarith) hden_le
          _ ≤ (√((m : ℝ) * p * (1 - p)))⁻¹ := inv_anti₀ hden_pos hsq_le
          _ = 1 / √((m : ℝ) * p * (1 - p)) := (one_div _).symm
      calc cdf (gaussianReal 0 1) z₀
          ≤ (1 - p) ^ m + 27 / √((m : ℝ) * p * (1 - p)) := by
            linarith [(abs_sub_le_iff.mp hbe0).2]
        _ ≤ 1 / √((m : ℝ) * p * (1 - p)) + 27 / √((m : ℝ) * p * (1 - p)) :=
            add_le_add hpow_le le_rfl
        _ = 28 / √((m : ℝ) * p * (1 - p)) := by ring
  | succ k' =>
    let z₁ := ((k' : ℝ) - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p))
    let z₂ := (((k' + 1 : ℕ) : ℝ) - (m : ℝ) * p) / √((m : ℝ) * p * (1 - p))
    have htail_compl :
        binomialTailProb m (k' + 1) p =
          1 - (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ (k' : ℝ)} := by
      rw [← binomialTailProb_eq_binomial_real m (k' + 1) pI]
      have hcompl_set : {j : ℕ | k' + 1 ≤ j} = ({j : ℕ | (j : ℝ) ≤ (k' : ℝ)})ᶜ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.cast_le, not_le]
        omega
      rw [hcompl_set, measureReal_def, prob_compl_eq_one_sub MeasurableSet.of_discrete,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        ← measureReal_def]
    have hbe1 := hbe_pt z₁
    rw [hstd_iff (k' : ℝ), hsum_law (k' : ℝ)] at hbe1
    have hlip := abs_cdf_gaussianReal_sub_le z₁ z₂
    have hz_diff : |z₂ - z₁| = 1 / √((m : ℝ) * p * (1 - p)) := by
      have hdiff_eq : z₂ - z₁ = 1 / √((m : ℝ) * p * (1 - p)) := by
        dsimp only [z₁, z₂]
        push_cast
        ring
      rw [hdiff_eq, abs_of_pos (one_div_pos.mpr hden_pos)]
    rw [htail_compl, normalTailApprox_def]
    have halg : (1 - (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ (k' : ℝ)}) -
        (1 - cdf (gaussianReal 0 1) z₂) =
        (cdf (gaussianReal 0 1) z₁ -
          (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ (k' : ℝ)}) +
        (cdf (gaussianReal 0 1) z₂ - cdf (gaussianReal 0 1) z₁) := by
      ring
    rw [halg]
    calc |(cdf (gaussianReal 0 1) z₁ -
            (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ (k' : ℝ)}) +
          (cdf (gaussianReal 0 1) z₂ - cdf (gaussianReal 0 1) z₁)|
        ≤ |cdf (gaussianReal 0 1) z₁ -
            (ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ (k' : ℝ)}| +
          |cdf (gaussianReal 0 1) z₂ - cdf (gaussianReal 0 1) z₁| := abs_add_le _ _
      _ = |(ProbabilityTheory.binomial m pI).real {j : ℕ | (j : ℝ) ≤ (k' : ℝ)} -
            cdf (gaussianReal 0 1) z₁| +
          |cdf (gaussianReal 0 1) z₂ - cdf (gaussianReal 0 1) z₁| := by
          rw [abs_sub_comm]
      _ ≤ 27 / √((m : ℝ) * p * (1 - p)) + 1 / √((m : ℝ) * p * (1 - p)) :=
          add_le_add hbe1 (hlip.trans_eq hz_diff)
      _ = 28 / √((m : ℝ) * p * (1 - p)) := by ring

/-- **Finite-sample normal waiting-time sandwich (`arXiv:2409.09364`, lines 128–137)**:
with $m = n - n_r \geq 1$, $k \leq m$, and $0 < p_{\min} \leq p_i \leq p_{\max} < 1$ for all
non-rejectors, whenever $p_{\min}^{\mathrm{norm}} > 28 / \sqrt{m p_{\min}(1 - p_{\min})}$, the
average number of rounds $\mathbb{E}[T] + 1$ satisfies
$$
\frac{1}{p_{\max}^{\mathrm{norm}} + \frac{28}{\sqrt{m p_{\max}(1 - p_{\max})}}}
\leq \mathbb{E}[T] + 1
\leq \frac{1}{p_{\min}^{\mathrm{norm}} - \frac{28}{\sqrt{m p_{\min}(1 - p_{\min})}}}.
$$ -/
theorem average_rounds_sandwich_normalApprox {n k : ℕ} {isRejector : Fin n → Bool}
    {p : Fin n → ℝ} {pMin pMax : ℝ}
    (hm : 1 ≤ n - rejectorCount isRejector) (hk : k ≤ n - rejectorCount isRejector)
    (hpMin : 0 < pMin) (hp_le : pMin ≤ pMax) (hpMax : pMax < 1)
    (hp : ∀ i : Fin n, isRejector i = false → pMin ≤ p i ∧ p i ≤ pMax)
    (hmargin : 28 / √(((n - rejectorCount isRejector : ℕ) : ℝ) * pMin * (1 - pMin)) <
      normalTailApprox (n - rejectorCount isRejector) k pMin) :
    1 / (normalTailApprox (n - rejectorCount isRejector) k pMax +
        28 / √(((n - rejectorCount isRejector : ℕ) : ℝ) * pMax * (1 - pMax))) ≤
      (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 ∧
    (∫ ω, (syncDecisionTimeNat n k ω : ℝ) ∂(syncLaw isRejector p)) + 1 ≤
      1 / (normalTailApprox (n - rejectorCount isRejector) k pMin -
        28 / √(((n - rejectorCount isRejector : ℕ) : ℝ) * pMin * (1 - pMin))) := by
  let m := n - rejectorCount isRejector
  have hpMin1 : pMin < 1 := lt_of_le_of_lt hp_le hpMax
  have hpMax0 : 0 < pMax := lt_of_lt_of_le hpMin hp_le
  have hbin := average_rounds_sandwich_binomial hk hpMin hp_le hpMax.le hp
  have herr_min := abs_binomialTailProb_sub_normalTailApprox_le hm k hpMin hpMin1
  have herr_max := abs_binomialTailProb_sub_normalTailApprox_le hm k hpMax0 hpMax
  have hlow_pos :
      0 < normalTailApprox m k pMin - 28 / √((m : ℝ) * pMin * (1 - pMin)) :=
    sub_pos.mpr hmargin
  have hlow_le :
      normalTailApprox m k pMin - 28 / √((m : ℝ) * pMin * (1 - pMin)) ≤
        binomialTailProb m k pMin := by
    linarith [(abs_sub_le_iff.mp herr_min).2]
  have hhigh_le :
      binomialTailProb m k pMax ≤
        normalTailApprox m k pMax + 28 / √((m : ℝ) * pMax * (1 - pMax)) := by
    linarith [(abs_sub_le_iff.mp herr_max).1]
  have hbin_max_pos : 0 < binomialTailProb m k pMax :=
    binomialTailProb_pos hk hpMax0 hpMax.le
  exact ⟨(one_div_le_one_div_of_le hbin_max_pos hhigh_le).trans hbin.1,
    hbin.2.trans (one_div_le_one_div_of_le hlow_pos hlow_le)⟩

/-- **Asymptotic normal waiting-time sandwich (`arXiv:2409.09364`, unlabelled Lemma,
lines 135–137)**: along any family of synchronous $(n_N, k_N)$ games with
$n_N - n_{r,N} \to \infty$, $k_N \leq n_N - n_{r,N}$, and non-rejector success probabilities in
$[p_{\min}, p_{\max}] \subset (0, 1)$, if the normal tail approximations
$p_{\min,N}^{\mathrm{norm}} \to L_{\min} > 0$ and $p_{\max,N}^{\mathrm{norm}} \to L_{\max} > 0$,
then the lower and upper waiting-time bounds converge to $1 / L_{\max}$ and $1 / L_{\min}$,
trapping $\mathbb{E}[T_N] + 1$ asymptotically between $1 / p_{\max}$ and $1 / p_{\min}$. -/
theorem tendsto_average_rounds_sandwich_normalApprox
    {n k : ℕ → ℕ} {isRejector : ∀ N : ℕ, Fin (n N) → Bool}
    {p : ∀ N : ℕ, Fin (n N) → ℝ} {pMin pMax LMin LMax : ℝ}
    (hpMin : 0 < pMin) (hp_le : pMin ≤ pMax) (hpMax : pMax < 1)
    (hm_tend : Tendsto (fun N : ℕ ↦ n N - rejectorCount (isRejector N)) atTop atTop)
    (hk : ∀ N : ℕ, k N ≤ n N - rejectorCount (isRejector N))
    (hp : ∀ N : ℕ, ∀ i : Fin (n N), isRejector N i = false → pMin ≤ p N i ∧ p N i ≤ pMax)
    (hLMin_pos : 0 < LMin) (hLMax_pos : 0 < LMax)
    (hlimMin : Tendsto (fun N : ℕ ↦
      normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMin) atTop (nhds LMin))
    (hlimMax : Tendsto (fun N : ℕ ↦
      normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMax) atTop (nhds LMax)) :
    (∀ᶠ N : ℕ in atTop,
      1 / (normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMax +
          28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMax * (1 - pMax))) ≤
        (∫ ω, (syncDecisionTimeNat (n N) (k N) ω : ℝ) ∂(syncLaw (isRejector N) (p N))) + 1 ∧
      (∫ ω, (syncDecisionTimeNat (n N) (k N) ω : ℝ) ∂(syncLaw (isRejector N) (p N))) + 1 ≤
        1 / (normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMin -
          28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMin * (1 - pMin)))) ∧
    Tendsto (fun N : ℕ ↦
      1 / (normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMax +
        28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMax * (1 - pMax))))
      atTop (nhds (1 / LMax)) ∧
    Tendsto (fun N : ℕ ↦
      1 / (normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMin -
        28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMin * (1 - pMin))))
      atTop (nhds (1 / LMin)) := by
  have hpMin1 : pMin < 1 := lt_of_le_of_lt hp_le hpMax
  have hpMax0 : 0 < pMax := lt_of_lt_of_le hpMin hp_le
  have herr_tend (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
      Tendsto (fun N : ℕ ↦
        28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * q * (1 - q)))
        atTop (nhds 0) := by
    have hq_prod : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
    have hcast_tend : Tendsto (fun N : ℕ ↦
        ((n N - rejectorCount (isRejector N) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm_tend
    have hmul_tend : Tendsto (fun N : ℕ ↦
        ((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * q * (1 - q)) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ ↦
          ((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * (q * (1 - q))) atTop atTop :=
        Tendsto.atTop_mul_const hq_prod hcast_tend
      simpa only [mul_assoc] using h1
    have hsqrt_tend : Tendsto (fun N : ℕ ↦
        √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * q * (1 - q))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hmul_tend
    exact tendsto_const_nhds.div_atTop hsqrt_tend
  have herrMin := herr_tend pMin hpMin hpMin1
  have herrMax := herr_tend pMax hpMax0 hpMax
  have hdenMin_tend : Tendsto (fun N : ℕ ↦
      normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMin -
        28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMin * (1 - pMin)))
      atTop (nhds LMin) := by
    simpa only [sub_zero] using hlimMin.sub herrMin
  have hdenMax_tend : Tendsto (fun N : ℕ ↦
      normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMax +
        28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMax * (1 - pMax)))
      atTop (nhds LMax) := by
    simpa only [add_zero] using hlimMax.add herrMax
  have hev_m : ∀ᶠ N : ℕ in atTop, 1 ≤ n N - rejectorCount (isRejector N) :=
    hm_tend.eventually (Filter.eventually_ge_atTop 1)
  have hev_margin : ∀ᶠ N : ℕ in atTop,
      28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMin * (1 - pMin)) <
        normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMin := by
    have hpos_ev : ∀ᶠ N : ℕ in atTop,
        0 < normalTailApprox (n N - rejectorCount (isRejector N)) (k N) pMin -
          28 / √(((n N - rejectorCount (isRejector N) : ℕ) : ℝ) * pMin * (1 - pMin)) :=
      hdenMin_tend.eventually (lt_mem_nhds hLMin_pos)
    exact hpos_ev.mono fun _ h ↦ sub_pos.mp h
  refine ⟨(hev_m.and hev_margin).mono fun N ⟨hmN, hmargN⟩ ↦
      average_rounds_sandwich_normalApprox hmN (hk N) hpMin hp_le hpMax (hp N) hmargN,
    tendsto_const_nhds.div hdenMax_tend hLMax_pos.ne',
    tendsto_const_nhds.div hdenMin_tend hLMin_pos.ne'⟩

end

end Papers.arxiv_2409_09364
