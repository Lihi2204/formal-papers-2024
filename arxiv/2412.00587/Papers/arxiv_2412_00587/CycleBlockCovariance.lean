module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation
public import Papers.arxiv_2412_00587.EmbeddedRenewal
public import Papers.arxiv_2412_00587.IteratedReturnTimes

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.MarkovChain
import TauCeti.Probability.Process.StoppedValue

/-!
# Cycle-Block Sums, Second-Moment Bounds, and Cross-Cycle Covariance Decay

Develops cycle-block path sums `cycleBlockSum`, `L^2` cycle integrability under `(EC)`, additive
iterated-return identities, measurability of cycle blocks with respect to the stopped σ-algebra
`ℱ_{T_{k+1}}`, and exponential covariance decay across separated renewal cycles under `(ER)` for
Section 4 of Lukasz Stettner, *Stability of long run functionals with respect to stationary Markov
controls* (`arXiv:2412.00587`).

## Main declarations

* `Papers.arxiv_2412_00587.cycleBlockSum`: one-cycle path sum `∑_{i < τ_R} g(X_i)`.
* `Papers.arxiv_2412_00587.integrable_sq_returnTimeAfterExit_of_EC`,
  `Papers.arxiv_2412_00587.integrable_cycleBlockSum_shift_and_sq`: `L^1` and `L^2` bounds for
  shifted cycle-block sums.
* `Papers.arxiv_2412_00587.sum_range_cycleBlockSum_eq`: decomposition of path sums up to `T_K`
  into `K` cycle blocks.
* `Papers.arxiv_2412_00587.abs_integral_cycleBlockSum_sub_mean_mul_le`: geometric mixing
  covariance bound `|E_x[Y_i Y_{i+1+d}]| ≤ 4 M^2 M_2^2 Δ_R^d` for centered cycle blocks.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 4 (lines 375–410, 475–487).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Cycle-Block Sums, Moments, and Cross-Cycle Covariance Decay -/

section CycleBlockCovariance

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

/-- One-cycle path sum `∑_{i < τ_R} g(X_i)` on path space `ℕ → E`. -/
def cycleBlockSum (R R₁ : Set E) (g : E → ℝ) (ω : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)

omit [MeasurableSpace E] in
theorem cycleBlockSum_def (R R₁ : Set E) (g : E → ℝ) (ω : ℕ → E) :
    cycleBlockSum R R₁ g ω =
      ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i) := by
  rfl

theorem measurable_cycleBlockSum {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (cycleBlockSum R R₁ g) :=
  measurable_cycleSum_real' hR hR₁ hg

omit [MeasurableSpace E] in
theorem abs_cycleBlockSum_le (R R₁ : Set E) {g : E → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (ω : ℕ → E) :
    |cycleBlockSum R R₁ g ω| ≤ M * ((returnTimeAfterExit R R₁ ω).toNat : ℝ) := by
  rw [cycleBlockSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hM (ω i)).trans_eq (by simp [Finset.sum_const, mul_comm]))

theorem integrable_sq_returnTimeAfterExit_of_EC (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) :
    Integrable (fun ω : ℕ → E ↦ ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2)
      (controlledChainLaw P u hu x) ∧
      ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2 ∂(controlledChainLaw P u hu x) ≤ M₂ := by
  have hM2 : 0 ≤ M₂ := (embeddedCycleBound_iff.mp hEC).1.le
  have hL_meas : Measurable (fun ω : ℕ → E ↦ ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((measurable_of_countable ENat.toNat).comp
        (measurable_returnTimeAfterExit hR hR₁))).pow_const 2
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2)
      ∂(controlledChainLaw P u hu x) ≤ ENNReal.ofReal M₂ := by
    have hmono : ∀ ω : ℕ → E,
        ENNReal.ofReal (((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2) ≤
          (returnTimeAfterExit R R₁ ω : ℝ≥0∞) ^ 2 := by
      intro ω
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have h1 : ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) ≤
          (returnTimeAfterExit R R₁ ω : ℝ≥0∞) := by
        cases returnTimeAfterExit R R₁ ω with
        | top => simp
        | coe k => simp
      gcongr
    exact (lintegral_mono hmono).trans ((embeddedCycleBound_iff.mp hEC).2 u hu x hx)
  have hint : Integrable (fun ω : ℕ → E ↦ ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2)
      (controlledChainLaw P u hu x) := by
    refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (fun ω : ℕ → E ↦ ENNReal.ofReal ‖((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2‖) =
        fun ω ↦ ENNReal.ofReal (((returnTimeAfterExit R R₁ ω).toNat : ℝ) ^ 2) := by
      ext ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hL_meas.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq (ENNReal.toReal_ofReal hM2)

omit [MeasurableSpace E] in
private lemma stoppedValue_shift_of_eq {τ : (ℕ → E) → ℕ∞} {ω : ℕ → E} {m : ℕ}
    (h : τ ω = (m : ℕ∞)) :
    stoppedValue (fun n ↦ (shift E)^[n]) τ ω = (shift E)^[m] ω := by
  cases hτ : τ ω with
  | top => simp [hτ] at h
  | coe n =>
    have hn : n = m := by simpa [hτ] using h
    subst hn
    simp [stoppedValue, hτ]

omit [MeasurableSpace E] in
private lemma iterReturnTime_add (R R₁ : Set E) (i d : ℕ) {ω : ℕ → E} {a : ℕ}
    (ha : iterReturnTime R R₁ i ω = (a : ℕ∞)) :
    iterReturnTime R R₁ (i + d) ω =
      (a : ℕ∞) + iterReturnTime R R₁ d ((shift E)^[a] ω) := by
  induction d with
  | zero => simp [ha]
  | succ d ih =>
    rw [← Nat.add_assoc, iterReturnTime_succ, addShiftStoppingTime_def, ih]
    cases hTd : iterReturnTime R R₁ d ((shift E)^[a] ω) with
    | top =>
      rw [add_top, ite_eq_left rfl, iterReturnTime_succ (k := d), addShiftStoppingTime_def,
        ite_eq_left hTd, add_top]
    | coe b =>
      have hne : (a : ℕ∞) + (b : ℕ∞) ≠ ⊤ := by
        rw [← Nat.cast_add]
        exact ENat.natCast_ne_top _
      have hsh : (shift E)^[a + b] ω = (shift E)^[b] ((shift E)^[a] ω) := by
        ext t
        simp only [shift_iterate_apply]
        congr 1
        omega
      rw [ite_eq_right hne]
      conv_lhs =>
        arg 2
        rw [← Nat.cast_add, ENat.toNat_natCast, hsh]
      rw [iterReturnTime_succ (k := d), addShiftStoppingTime_def,
        ite_eq_right (by simp [hTd]), hTd, ENat.toNat_natCast, add_assoc]

omit [MeasurableSpace E] in
private lemma stoppedValue_shift_iterReturnTime_add (R R₁ : Set E) (i d : ℕ) {ω : ℕ → E}
    (hfin_i : iterReturnTime R R₁ i ω ≠ ⊤) (hfin_add : iterReturnTime R R₁ (i + d) ω ≠ ⊤) :
    stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ (i + d)) ω =
      stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ d)
        (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ i) ω) := by
  lift iterReturnTime R R₁ i ω to ℕ using hfin_i with a ha
  have hadd := iterReturnTime_add R R₁ i d ha.symm
  rw [hadd] at hfin_add
  have hfin_d : iterReturnTime R R₁ d ((shift E)^[a] ω) ≠ ⊤ := fun htop ↦ by
    simp [htop] at hfin_add
  lift iterReturnTime R R₁ d ((shift E)^[a] ω) to ℕ using hfin_d with b hb
  have hadd' : iterReturnTime R R₁ (i + d) ω = ((a + b : ℕ) : ℕ∞) := by
    rw [hadd, ← Nat.cast_add]
  have hsh : (shift E)^[a + b] ω = (shift E)^[b] ((shift E)^[a] ω) := by
    ext t
    simp only [shift_iterate_apply]
    congr 1
    omega
  rw [stoppedValue_shift_of_eq hadd', stoppedValue_shift_of_eq ha.symm,
    stoppedValue_shift_of_eq hb.symm, hsh]

omit [MeasurableSpace E] in
theorem sum_range_cycleBlockSum_eq (R R₁ : Set E) (g : E → ℝ) (K : ℕ) {ω : ℕ → E}
    (hfin : iterReturnTime R R₁ K ω ≠ ⊤) :
    ∑ j ∈ Finset.range K,
        cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ j) ω) =
      ∑ t ∈ Finset.range (iterReturnTime R R₁ K ω).toNat, g (ω t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hfin_K : iterReturnTime R R₁ K ω ≠ ⊤ := fun htop ↦ by
      rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_left htop] at hfin
      exact hfin rfl
    rw [Finset.sum_range_succ, ih hfin_K]
    rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right hfin_K] at hfin
    have hτ : returnTimeAfterExit R R₁ ((shift E)^[(iterReturnTime R R₁ K ω).toNat] ω) ≠ ⊤ :=
      fun htop ↦ by simp [htop] at hfin
    lift iterReturnTime R R₁ K ω to ℕ using hfin_K with a ha
    lift returnTimeAfterExit R R₁ ((shift E)^[(a : ℕ∞).toNat] ω) to ℕ using hτ with b hb
    have hsucc : iterReturnTime R R₁ (K + 1) ω = ((a + b : ℕ) : ℕ∞) := by
      rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right (by simp [← ha]),
        ← ha, ← hb, Nat.cast_add]
    have hθ : stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ K) ω = (shift E)^[a] ω :=
      stoppedValue_shift_of_eq ha.symm
    have hτ_nat : (returnTimeAfterExit R R₁ ((shift E)^[a] ω)).toNat = b := by
      rw [← (show (a : ℕ∞).toNat = a by simp), ← hb, ENat.toNat_natCast]
    rw [hsucc, ENat.toNat_natCast, ENat.toNat_natCast, hθ, cycleBlockSum_def, hτ_nat,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [shift_iterate_apply, Nat.add_comm]

private lemma iSup_piLE_eq :
    (⨆ t : ℕ, Filtration.piLE (X := fun _ : ℕ ↦ E) t) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le (Filtration.piLE (X := fun _ : ℕ ↦ E)).le) ?_
  exact iSup_le fun i ↦ le_trans (Filtration.adapted_piLE i).comap_le (le_iSup _ i)

private lemma stronglyMeasurable_cycleBlockSum_shift_iterReturnTime
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {g : E → ℝ} (hg : Measurable g) (k : ℕ) :
    StronglyMeasurable[(isStoppingTime_iterReturnTime hR hR₁ (k + 1)).measurableSpace]
      (fun ω : ℕ → E ↦
        cycleBlockSum R R₁ g
          (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω)) := by
  refine Measurable.stronglyMeasurable ?_
  intro s hs
  have hTk := isStoppingTime_iterReturnTime hR hR₁ k
  have hTk1 := isStoppingTime_iterReturnTime hR hR₁ (k + 1)
  have hθ_m : Measurable (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k)) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hTk.measurable'
  let F : (ℕ → E) → ℝ := fun ω ↦
    cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω)
  have hF_m : Measurable F := (measurable_cycleBlockSum hR hR₁ hg).comp hθ_m
  rw [hTk1.measurableSet]
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [iSup_piLE_eq]
    exact hF_m hs
  · have hset : F ⁻¹' s ∩ {ω : ℕ → E | iterReturnTime R R₁ (k + 1) ω ≤ (n : ℕ∞)} =
        ⋃ a ∈ Finset.range (n + 1), ⋃ b ∈ Finset.range (n + 1 - a),
          ({ω : ℕ → E | iterReturnTime R R₁ k ω = (a : ℕ∞)} ∩
            (((shift E)^[a]) ⁻¹' {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' = (b : ℕ∞)})) ∩
            {ω : ℕ → E | (∑ t ∈ Finset.range b, g (ω (a + t))) ∈ s} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion, Finset.mem_range, F]
      constructor
      · rintro ⟨hFs, hle⟩
        have hTk_fin : iterReturnTime R R₁ k ω ≠ ⊤ := fun htop ↦ by
          rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_left htop] at hle
          simp at hle
        rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right hTk_fin] at hle
        lift iterReturnTime R R₁ k ω to ℕ using hTk_fin with a ha
        have ha_le : a ≤ n := Nat.cast_le.mp (le_trans le_self_add hle)
        rw [ENat.toNat_natCast] at hle
        have hτ_fin : returnTimeAfterExit R R₁ ((shift E)^[a] ω) ≠ ⊤ := fun htop ↦ by
          simp [htop] at hle
        lift returnTimeAfterExit R R₁ ((shift E)^[a] ω) to ℕ using hτ_fin with b hb
        have hab : a + b ≤ n := by
          have h1 : ((a + b : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by simpa [Nat.cast_add] using hle
          exact Nat.cast_le.mp h1
        have hθ : stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω =
            (shift E)^[a] ω :=
          stoppedValue_shift_of_eq ha.symm
        have hτ_nat : (returnTimeAfterExit R R₁ ((shift E)^[a] ω)).toNat = b := by
          rw [← hb, ENat.toNat_natCast]
        have hsum_eq : cycleBlockSum R R₁ g ((shift E)^[a] ω) =
            ∑ t ∈ Finset.range b, g (ω (a + t)) := by
          rw [cycleBlockSum_def, hτ_nat]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [shift_iterate_apply, Nat.add_comm]
        rw [hθ, hsum_eq] at hFs
        exact ⟨a, Nat.lt_succ_of_le ha_le, b, by omega, ⟨rfl, hb.symm⟩, hFs⟩
      · rintro ⟨a, ha_lt, b, hb_lt, ⟨ha, hb⟩, hsum⟩
        have hTk_fin : iterReturnTime R R₁ k ω ≠ ⊤ := by simp [ha]
        have hθ : stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω =
            (shift E)^[a] ω :=
          stoppedValue_shift_of_eq ha
        have hτ_nat : (returnTimeAfterExit R R₁ ((shift E)^[a] ω)).toNat = b := by
          rw [hb, ENat.toNat_natCast]
        have hsum_eq : cycleBlockSum R R₁ g ((shift E)^[a] ω) =
            ∑ t ∈ Finset.range b, g (ω (a + t)) := by
          rw [cycleBlockSum_def, hτ_nat]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [shift_iterate_apply, Nat.add_comm]
        have hle : iterReturnTime R R₁ (k + 1) ω ≤ (n : ℕ∞) := by
          rw [iterReturnTime_succ, addShiftStoppingTime_def, ite_eq_right hTk_fin, ha,
            ENat.toNat_natCast, hb, ← Nat.cast_add]
          exact Nat.cast_le.mpr (by omega)
        refine ⟨?_, hle⟩
        rwa [hθ, hsum_eq]
    change MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
      (F ⁻¹' s ∩ {ω : ℕ → E | iterReturnTime R R₁ (k + 1) ω ≤ (n : ℕ∞)})
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun a ha ↦ Finset.measurableSet_biUnion _ fun b hb ↦ ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hab_le : a + b ≤ n := by
      have := Finset.mem_range.mp hb
      omega
    have h1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
        {ω : ℕ → E | iterReturnTime R R₁ k ω = (a : ℕ∞)} :=
      (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono ha_le _ (hTk.measurableSet_eq_of_countable a)
    have h2 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) (a + b)]
        (((shift E)^[a]) ⁻¹' {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' = (b : ℕ∞)}) :=
      measurableSet_preimage_shift_iterate_piLE a b
        ((isStoppingTime_returnTimeAfterExit hR hR₁).measurableSet_eq_of_countable b)
    have h2' : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
        (((shift E)^[a]) ⁻¹' {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' = (b : ℕ∞)}) :=
      (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono hab_le _ h2
    have hsum_m : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
        (fun ω : ℕ → E ↦ ∑ t ∈ Finset.range b, g (ω (a + t))) := by
      refine Finset.measurable_sum (Finset.range b) fun t ht ↦ ?_
      have htb : t < b := Finset.mem_range.mp ht
      have hcoord : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ E) n]
          (fun ω : ℕ → E ↦ ω (a + t)) :=
        (Filtration.adapted_piLE (a + t)).mono
          ((Filtration.piLE (X := fun _ : ℕ ↦ E)).mono (by omega)) le_rfl
      exact hg.comp hcoord
    exact (h1.inter h2').inter (hsum_m hs)

theorem integrable_cycleBlockSum_shift_and_sq (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u : E → U) (hu : Measurable u) {x : E} (hx : x ∈ R) (k : ℕ)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    let F : (ℕ → E) → ℝ := fun ω ↦
      cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω)
    Integrable F (controlledChainLaw P u hu x) ∧
      Integrable (fun ω ↦ F ω ^ 2) (controlledChainLaw P u hu x) ∧
      ∫ ω, |F ω| ∂(controlledChainLaw P u hu x) ≤ M * M₂ ∧
      ∫ ω, F ω ^ 2 ∂(controlledChainLaw P u hu x) ≤ M ^ 2 * M₂ := by
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have hM2 : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  let θ := stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k)
  let X := stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ k)
  let F : (ℕ → E) → ℝ := fun ω ↦ cycleBlockSum R R₁ g (θ ω)
  have hTk := isStoppingTime_iterReturnTime hR hR₁ k
  have hX_meas : Measurable X :=
    (Filtration.adapted_piLE.measurable_stoppedValue hTk).mono hTk.measurableSpace_le le_rfl
  have hθ_meas : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hTk.measurable'
  have hcb_m : Measurable (cycleBlockSum R R₁ g) := measurable_cycleBlockSum hR hR₁ hg
  have hF_m : Measurable F := hcb_m.comp hθ_meas
  have hTk_ae := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu hx k
  have hTk_ae' : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) (controlledKernel P u hu),
      iterReturnTime R R₁ k ω ≠ ⊤ := by
    rw [← controlledChainLaw_def]
    exact hTk_ae.mono fun _ h ↦ h.1
  have hlaw : ((controlledChainLaw P u hu x).map θ) =
      markovChainLaw ((controlledChainLaw P u hu x).map X) (controlledKernel P u hu) := by
    have h1 := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
      (Measure.dirac x) (controlledKernel P u hu) hTk hTk_ae' (A := Set.univ) MeasurableSet.univ
    simpa [controlledChainLaw_def, θ, X] using h1
  have hbind_law : markovChainLaw ((controlledChainLaw P u hu x).map X) (controlledKernel P u hu) =
      ((controlledChainLaw P u hu x).map X).bind (controlledKernel P u hu).markovChainKernel := by
    rw [Measure.markovChainLaw_eq_comp]
  have hlin_bound : ∀ {Φ : (ℕ → E) → ℝ} (hΦ_m : Measurable Φ) {C : ℝ} (hC0 : 0 ≤ C),
      (∀ y ∈ R, ∫⁻ ω', ENNReal.ofReal (Φ ω') ∂(controlledChainLaw P u hu y) ≤
        ENNReal.ofReal C) →
      ∫⁻ ω, ENNReal.ofReal (Φ (θ ω)) ∂(controlledChainLaw P u hu x) ≤ ENNReal.ofReal C := by
    intro Φ hΦ_m C hC0 hR_bd
    have h1 : ∫⁻ ω, ENNReal.ofReal (Φ (θ ω)) ∂(controlledChainLaw P u hu x) =
        ∫⁻ ω', ENNReal.ofReal (Φ ω') ∂((controlledChainLaw P u hu x).map θ) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp hΦ_m) hθ_meas).symm
    have h2 : ∫⁻ ω', ENNReal.ofReal (Φ ω')
          ∂(((controlledChainLaw P u hu x).map X).bind
            (controlledKernel P u hu).markovChainKernel) =
        ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (Φ ω') ∂(controlledChainLaw P u hu (X ω))
          ∂(controlledChainLaw P u hu x) := by
      have hlin_k : Measurable (fun y : E ↦
          ∫⁻ ω', ENNReal.ofReal (Φ ω') ∂(controlledKernel P u hu).markovChainKernel y) :=
        Measurable.lintegral_kernel (ENNReal.measurable_ofReal.comp hΦ_m)
      have hofR : Measurable (fun ω' : ℕ → E ↦ ENNReal.ofReal (Φ ω')) :=
        ENNReal.measurable_ofReal.comp hΦ_m
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) hofR.aemeasurable,
        lintegral_map hlin_k hX_meas]
      refine lintegral_congr fun ω ↦ ?_
      rw [Kernel.markovChainKernel_apply, controlledChainLaw_def]
    rw [h1, hlaw, hbind_law, h2]
    have hae : ∀ᵐ ω ∂(controlledChainLaw P u hu x),
        ∫⁻ ω', ENNReal.ofReal (Φ ω') ∂(controlledChainLaw P u hu (X ω)) ≤ ENNReal.ofReal C :=
      hTk_ae.mono fun ω ⟨_, hmem⟩ ↦ hR_bd (X ω) hmem
    exact (lintegral_mono_ae hae).trans (by simp)
  have hlin1 : ∫⁻ ω, ENNReal.ofReal |F ω| ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal (M * M₂) := by
    refine hlin_bound (continuous_abs.measurable.comp hcb_m) (mul_nonneg hM0 hM2.le)
      fun y hy ↦ ?_
    calc
      ∫⁻ ω', ENNReal.ofReal |cycleBlockSum R R₁ g ω'| ∂(controlledChainLaw P u hu y)
        ≤ ∫⁻ ω', ENNReal.ofReal M * ((returnTimeAfterExit R R₁ ω').toNat : ℝ≥0∞)
            ∂(controlledChainLaw P u hu y) := by
          refine lintegral_mono fun ω' ↦ ?_
          refine (ENNReal.ofReal_le_ofReal (abs_cycleBlockSum_le R R₁ hM ω')).trans_eq ?_
          rw [ENNReal.ofReal_mul hM0, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal M *
            ∫⁻ ω', ((returnTimeAfterExit R R₁ ω').toNat : ℝ≥0∞) ∂(controlledChainLaw P u hu y) :=
          lintegral_const_mul _ ((measurable_of_countable _).comp
            ((measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁)))
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal M₂ := by
          gcongr
          exact lintegral_toNat_returnTimeAfterExit_le P hEC u hu hy
      _ = ENNReal.ofReal (M * M₂) := (ENNReal.ofReal_mul hM0).symm
  have hlin2 : ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂(controlledChainLaw P u hu x) ≤
      ENNReal.ofReal (M ^ 2 * M₂) := by
    refine hlin_bound (hcb_m.pow_const 2) (mul_nonneg (sq_nonneg M) hM2.le) fun y hy ↦ ?_
    have ⟨hsq_int, hsq_le⟩ := integrable_sq_returnTimeAfterExit_of_EC P hR hR₁ hEC u hu hy
    have hL2 : ∫⁻ ω', ENNReal.ofReal (((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2)
        ∂(controlledChainLaw P u hu y) ≤ ENNReal.ofReal M₂ := by
      have heq : (∫⁻ ω', ENNReal.ofReal (((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2)
            ∂(controlledChainLaw P u hu y)).toReal =
          ∫ ω', ((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2 ∂(controlledChainLaw P u hu y) := by
        have hm2 : Measurable (fun ω' : ℕ → E ↦ ((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2) :=
          ((measurable_of_countable _).comp
            ((measurable_of_countable ENat.toNat).comp
              (measurable_returnTimeAfterExit hR hR₁))).pow_const 2
        exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hm2.aestronglyMeasurable).symm
      have hntop : ∫⁻ ω', ENNReal.ofReal (((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2)
          ∂(controlledChainLaw P u hu y) ≠ ⊤ := by
        have hlt := hsq_int.hasFiniteIntegral
        rw [hasFiniteIntegral_iff_norm] at hlt
        have heq_n : (fun ω' : ℕ → E ↦
              ENNReal.ofReal ‖((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2‖) =
            fun ω' ↦ ENNReal.ofReal (((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2) := by
          ext ω'; rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [heq_n] at hlt
        exact hlt.ne
      rw [← ENNReal.ofReal_toReal hntop, heq]
      exact ENNReal.ofReal_le_ofReal hsq_le
    calc
      ∫⁻ ω', ENNReal.ofReal (cycleBlockSum R R₁ g ω' ^ 2) ∂(controlledChainLaw P u hu y)
        ≤ ∫⁻ ω', ENNReal.ofReal (M ^ 2) *
              ENNReal.ofReal (((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2)
            ∂(controlledChainLaw P u hu y) := by
          refine lintegral_mono fun ω' ↦ ?_
          have hsq : cycleBlockSum R R₁ g ω' ^ 2 ≤
              M ^ 2 * ((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2 := by
            have h1 := abs_cycleBlockSum_le R R₁ hM ω'
            have h2 : |cycleBlockSum R R₁ g ω'| ^ 2 ≤
                (M * ((returnTimeAfterExit R R₁ ω').toNat : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs, mul_pow] using h2
          exact (ENNReal.ofReal_le_ofReal hsq).trans_eq (ENNReal.ofReal_mul (sq_nonneg M))
      _ = ENNReal.ofReal (M ^ 2) *
            ∫⁻ ω', ENNReal.ofReal (((returnTimeAfterExit R R₁ ω').toNat : ℝ) ^ 2)
              ∂(controlledChainLaw P u hu y) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (((measurable_of_countable _).comp
              ((measurable_of_countable ENat.toNat).comp
                (measurable_returnTimeAfterExit hR hR₁))).pow_const 2))
      _ ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal M₂ := by gcongr
      _ = ENNReal.ofReal (M ^ 2 * M₂) := (ENNReal.ofReal_mul (sq_nonneg M)).symm
  have hF_int : Integrable F (controlledChainLaw P u hu x) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    exact lt_of_le_of_lt hlin1 ENNReal.ofReal_lt_top
  have hF2_int : Integrable (fun ω ↦ F ω ^ 2) (controlledChainLaw P u hu x) := by
    refine ⟨(hF_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq_n : (fun ω : ℕ → E ↦ ENNReal.ofReal ‖F ω ^ 2‖) =
        fun ω ↦ ENNReal.ofReal (F ω ^ 2) := by
      ext ω; rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq_n]
    exact lt_of_le_of_lt hlin2 ENNReal.ofReal_lt_top
  refine ⟨hF_int, hF2_int, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp hF_m).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin1).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hM0 hM2.le))
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hF_m.pow_const 2).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin2).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg M) hM2.le))

theorem abs_integral_cycleBlockSum_sub_mean_mul_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u : E → U) (hu : Measurable u) (x : R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (i d : ℕ) :
    let μ := embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER
    let H_mean := ∫ z : R, (∫ ω, cycleBlockSum R R₁ g ω ∂(controlledChainLaw P u hu z.1)) ∂μ
    let Y : ℕ → (ℕ → E) → ℝ := fun k ω ↦
      cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ k) ω) -
        H_mean
    |∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1)| ≤
      4 * M ^ 2 * M₂ ^ 2 * Δ_R ^ d := by
  intro μ H_mean Y
  have hM0 : 0 ≤ M := (abs_nonneg (g x.1)).trans (hM x.1)
  have hM2 : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  have hΔ0 : 0 ≤ Δ_R := (embeddedUniformErgodic_iff.mp hER).1
  let H_R : E → ℝ := R.indicator fun y ↦
    ∫ ω, cycleBlockSum R R₁ g ω ∂(controlledChainLaw P u hu y)
  have hH_R_m : Measurable H_R :=
    (measurable_integral_controlledChainLaw P u hu
      (measurable_cycleBlockSum hR hR₁ hg)).indicator hR
  have hH_R_bd : ∀ y : E, |H_R y| ≤ M * M₂ := fun y ↦ by
    by_cases hy : y ∈ R
    · dsimp only [H_R]
      rw [Set.indicator_of_mem hy]
      calc
        |∫ ω, cycleBlockSum R R₁ g ω ∂(controlledChainLaw P u hu y)|
          ≤ ∫ ω, |cycleBlockSum R R₁ g ω| ∂(controlledChainLaw P u hu y) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, M * ((returnTimeAfterExit R R₁ ω).toNat : ℝ)
              ∂(controlledChainLaw P u hu y) := by
            refine integral_mono ?_ ?_ (abs_cycleBlockSum_le R R₁ hM)
            · exact (integrable_cycleSum_of_EC' P hR hR₁ hEC u hu hy hg hM).abs
            · exact ((integrable_cycleSum_of_EC' P hR hR₁ hEC u hu hy (g := fun _ ↦ (1 : ℝ))
                measurable_const (M := 1) (fun _ ↦ by norm_num)).const_mul M).congr
                (Eventually.of_forall fun ω ↦ by simp [Finset.sum_const, mul_comm])
        _ = M * ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu y) :=
            integral_const_mul M _
        _ ≤ M * M₂ := mul_le_mul_of_nonneg_left
            (integral_toNat_returnTimeAfterExit_bounds P hR hR₁ hsub hEC u hu hy).2 hM0
    · simp [H_R, hy, mul_nonneg hM0 hM2.le]
  have hH_mean_eq : H_mean = ∫ z : R, H_R z.1 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [H_R, z.2]
  have hH_mean_bd : |H_mean| ≤ M * M₂ := by
    calc
      |H_mean| ≤ ∫ z : R, |H_R z.1| ∂μ := by rw [hH_mean_eq]; exact abs_integral_le_integral_abs
      _ ≤ ∫ _ : R, M * M₂ ∂μ := integral_mono
          (Integrable.of_bound (hH_R_m.comp measurable_subtype_coe).aestronglyMeasurable (M * M₂)
            (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hH_R_bd z.1)).abs
          (integrable_const _) (fun z ↦ hH_R_bd z.1)
      _ = M * M₂ := by simp
  obtain ⟨hFi_int, hFi2_int, hFi_abs, _⟩ :=
    integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu x.2 i hg hM
  obtain ⟨hFj_int, hFj2_int, _, _⟩ :=
    integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu x.2 (i + 1 + d) hg hM
  have hYi_int : Integrable (Y i) (controlledChainLaw P u hu x.1) :=
    hFi_int.sub (integrable_const _)
  have hYj_int : Integrable (Y (i + 1 + d)) (controlledChainLaw P u hu x.1) :=
    hFj_int.sub (integrable_const _)
  have hYi2_int : Integrable (fun ω ↦ Y i ω ^ 2) (controlledChainLaw P u hu x.1) := by
    have hsm := (measurable_cycleBlockSum hR hR₁ hg).comp
      (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_iterReturnTime hR hR₁ i).measurable')
    refine ((hFi2_int.add (integrable_const (H_mean ^ 2))).const_mul 2).mono'
      ((hsm.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Y, Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (cycleBlockSum R R₁ g
      (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ i) ω) + H_mean)]
  have hYj2_int : Integrable (fun ω ↦ Y (i + 1 + d) ω ^ 2) (controlledChainLaw P u hu x.1) := by
    have hsm := (measurable_cycleBlockSum hR hR₁ hg).comp
      (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_iterReturnTime hR hR₁ (i + 1 + d)).measurable')
    refine ((hFj2_int.add (integrable_const (H_mean ^ 2))).const_mul 2).mono'
      ((hsm.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Y, Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (cycleBlockSum R R₁ g
      (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ (i + 1 + d)) ω) + H_mean)]
  have hprod_int : Integrable (Y i * Y (i + 1 + d)) (controlledChainLaw P u hu x.1) := by
    have hm_prod : Measurable (Y i * Y (i + 1 + d)) := by
      have hm1 : Measurable (Y i) :=
        ((measurable_cycleBlockSum hR hR₁ hg).comp
          (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
            (isStoppingTime_iterReturnTime hR hR₁ i).measurable')).sub measurable_const
      have hm2 : Measurable (Y (i + 1 + d)) :=
        ((measurable_cycleBlockSum hR hR₁ hg).comp
          (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
            (isStoppingTime_iterReturnTime hR hR₁ (i + 1 + d)).measurable')).sub
          measurable_const
      exact hm1.mul hm2
    refine ((hYi2_int.add hYj2_int).div_const 2).mono' hm_prod.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Y i ω| - |Y (i + 1 + d) ω|), sq_abs (Y i ω),
      sq_abs (Y (i + 1 + d) ω)]
  have hYi_abs_le : ∫ ω, |Y i ω| ∂(controlledChainLaw P u hu x.1) ≤ 2 * M * M₂ := by
    have htri : ∀ ω, |Y i ω| ≤
        |cycleBlockSum R R₁ g
          (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ i) ω)| + |H_mean| :=
      fun ω ↦ abs_sub _ _
    calc
      ∫ ω, |Y i ω| ∂(controlledChainLaw P u hu x.1)
        ≤ ∫ ω, (|cycleBlockSum R R₁ g
              (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ i) ω)| + |H_mean|)
            ∂(controlledChainLaw P u hu x.1) :=
          integral_mono hYi_int.abs (hFi_int.abs.add (integrable_const _)) htri
      _ = (∫ ω, |cycleBlockSum R R₁ g
              (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ i) ω)|
            ∂(controlledChainLaw P u hu x.1)) + |H_mean| := by
          rw [integral_add hFi_int.abs (integrable_const _), integral_const, probReal_univ,
            one_smul]
      _ ≤ M * M₂ + M * M₂ := add_le_add hFi_abs hH_mean_bd
      _ = 2 * M * M₂ := by ring
  have hTi1 := isStoppingTime_iterReturnTime hR hR₁ (i + 1)
  have hYi_sm : StronglyMeasurable[hTi1.measurableSpace] (Y i) :=
    (stronglyMeasurable_cycleBlockSum_shift_iterReturnTime hR hR₁ hg i).sub
      stronglyMeasurable_const
  let F_d : (ℕ → E) → ℝ := fun ω' ↦
    cycleBlockSum R R₁ g (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ d) ω') -
      H_mean
  have hFd_m : Measurable F_d :=
    ((measurable_cycleBlockSum hR hR₁ hg).comp
      (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (isStoppingTime_iterReturnTime hR hR₁ d).measurable')).sub measurable_const
  let θ_i1 := stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ (i + 1))
  let X_i1 := stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ (i + 1))
  have hTi1_ae := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu x.2 (i + 1)
  have hTj_ae := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu x.2 (i + 1 + d)
  have hFd_ae : Y (i + 1 + d) =ᵐ[controlledChainLaw P u hu x.1] fun ω ↦ F_d (θ_i1 ω) := by
    filter_upwards [hTi1_ae, hTj_ae] with ω ⟨h1, _⟩ ⟨h2, _⟩
    dsimp [Y, F_d, θ_i1]
    rw [stoppedValue_shift_iterReturnTime_add R R₁ (i + 1) d h1 h2]
  have hTi1_ae' : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x.1) (controlledKernel P u hu),
      iterReturnTime R R₁ (i + 1) ω ≠ ⊤ := by
    rw [← controlledChainLaw_def]
    exact hTi1_ae.mono fun _ h ↦ h.1
  have hθ_meas : Measurable θ_i1 :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hTi1.measurable'
  have hlaw : ((controlledChainLaw P u hu x.1).map θ_i1) =
      markovChainLaw ((controlledChainLaw P u hu x.1).map X_i1) (controlledKernel P u hu) := by
    have h1 := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
      (Measure.dirac x.1) (controlledKernel P u hu) hTi1 hTi1_ae' (A := Set.univ)
      MeasurableSet.univ
    simpa [controlledChainLaw_def, θ_i1, X_i1] using h1
  have hFd_int_law : Integrable F_d
      (markovChainLaw ((controlledChainLaw P u hu x.1).map X_i1) (controlledKernel P u hu)) := by
    rw [← hlaw]
    exact (integrable_map_measure hFd_m.aestronglyMeasurable hθ_meas.aemeasurable).mpr
      (hYj_int.congr hFd_ae)
  have hce_pull : (controlledChainLaw P u hu x.1)[Y i * Y (i + 1 + d) | hTi1.measurableSpace]
      =ᵐ[controlledChainLaw P u hu x.1]
      Y i * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] :=
    condExp_mul_of_stronglyMeasurable_left hYi_sm hprod_int hYj_int
  have hce_sm : (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace]
      =ᵐ[controlledChainLaw P u hu x.1]
      fun ω ↦ ∫ ω', F_d ω' ∂(controlledChainLaw P u hu (X_i1 ω)) := by
    refine (condExp_congr_ae hFd_ae).trans ?_
    have hFd_int_law' : Integrable F_d
        (markovChainLaw
          ((markovChainLaw (Measure.dirac x.1) (controlledKernel P u hu)).map X_i1)
          (controlledKernel P u hu)) := by
      simpa only [controlledChainLaw_def] using hFd_int_law
    have hsm := Measure.condExp_stoppedValue_shift_iterate_markovChainLaw_of_ae_ne_top
      (Measure.dirac x.1) (controlledKernel P u hu) hTi1 hTi1_ae' hFd_int_law'
    simpa only [controlledChainLaw_def, θ_i1, X_i1] using hsm
  have hce_bound_z : ∀ z : R,
      |∫ ω', F_d ω' ∂(controlledChainLaw P u hu z.1)| ≤ 2 * (M * M₂) * Δ_R ^ d := by
    intro z
    have ⟨hFd_z, _, _, _⟩ :=
      integrable_cycleBlockSum_shift_and_sq P hR hR₁ hsub hEC u hu z.2 d hg hM
    have hsub_eq : ∫ ω', F_d ω' ∂(controlledChainLaw P u hu z.1) =
        (∫ ω', cycleBlockSum R R₁ g
            (stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ d) ω')
          ∂(controlledChainLaw P u hu z.1)) - H_mean := by
      simp_rw [F_d]
      rw [integral_sub hFd_z (integrable_const _), integral_const, probReal_univ, one_smul]
    let θ_d := stoppedValue (fun n ↦ (shift E)^[n]) (iterReturnTime R R₁ d)
    let X_d := stoppedValue (fun n (ω' : ℕ → E) ↦ ω' n) (iterReturnTime R R₁ d)
    have hTd := isStoppingTime_iterReturnTime hR hR₁ d
    have hTd_ae := ae_iterReturnTime_ne_top P hR hR₁ hsub hEC u hu z.2 d
    have hTd_ae' : ∀ᵐ ω' ∂markovChainLaw (Measure.dirac z.1) (controlledKernel P u hu),
        iterReturnTime R R₁ d ω' ≠ ⊤ := by
      rw [← controlledChainLaw_def]
      exact hTd_ae.mono fun _ h ↦ h.1
    have hXd_m : Measurable X_d :=
      (Filtration.adapted_piLE.measurable_stoppedValue hTd).mono hTd.measurableSpace_le le_rfl
    have hθd_m : Measurable θ_d :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hTd.measurable'
    have hlaw_d : ((controlledChainLaw P u hu z.1).map θ_d) =
        markovChainLaw ((controlledChainLaw P u hu z.1).map X_d) (controlledKernel P u hu) := by
      have h1 := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
        (Measure.dirac z.1) (controlledKernel P u hu) hTd hTd_ae' (A := Set.univ)
        MeasurableSet.univ
      simpa [controlledChainLaw_def, θ_d, X_d] using h1
    have hcb_m := measurable_cycleBlockSum hR hR₁ hg
    have hcb_int_bind : Integrable (cycleBlockSum R R₁ g)
        (((controlledChainLaw P u hu z.1).map X_d).bind
          (controlledKernel P u hu).markovChainKernel) := by
      have hbd : ((controlledChainLaw P u hu z.1).map X_d).bind
          (controlledKernel P u hu).markovChainKernel =
          (controlledChainLaw P u hu z.1).map θ_d := by
        rw [hlaw_d, Measure.markovChainLaw_eq_comp]
      rw [hbd]
      exact (integrable_map_measure hcb_m.aestronglyMeasurable hθd_m.aemeasurable).mpr hFd_z
    have hid_d : ∫ ω', cycleBlockSum R R₁ g (θ_d ω') ∂(controlledChainLaw P u hu z.1) =
        ∫ y : R, H_R y.1 ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ d : Kernel R R) z) := by
      calc
        ∫ ω', cycleBlockSum R R₁ g (θ_d ω') ∂(controlledChainLaw P u hu z.1)
          = ∫ ω'', cycleBlockSum R R₁ g ω'' ∂((controlledChainLaw P u hu z.1).map θ_d) :=
            (integral_map hθd_m.aemeasurable hcb_m.aestronglyMeasurable).symm
        _ = ∫ ω'', cycleBlockSum R R₁ g ω''
              ∂(((controlledChainLaw P u hu z.1).map X_d).bind
                (controlledKernel P u hu).markovChainKernel) := by
            rw [hlaw_d, Measure.markovChainLaw_eq_comp]
        _ = ∫ y, (∫ ω'', cycleBlockSum R R₁ g ω'' ∂(controlledChainLaw P u hu y))
              ∂((controlledChainLaw P u hu z.1).map X_d) := by
            rw [Measure.integral_bind (Kernel.aemeasurable _) hcb_int_bind]
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            simp only [Kernel.markovChainKernel_apply, controlledChainLaw_def]
        _ = ∫ ω', (∫ ω'', cycleBlockSum R R₁ g ω'' ∂(controlledChainLaw P u hu (X_d ω')))
              ∂(controlledChainLaw P u hu z.1) :=
            integral_map hXd_m.aemeasurable
              (measurable_integral_controlledChainLaw P u hu hcb_m).aestronglyMeasurable
        _ = ∫ ω', H_R (X_d ω') ∂(controlledChainLaw P u hu z.1) := by
            refine integral_congr_ae (hTd_ae.mono fun ω' ⟨_, hmem⟩ ↦ ?_)
            dsimp only [H_R]
            rw [Set.indicator_of_mem hmem]
        _ = ∫ y : R, H_R y.1 ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ d : Kernel R R) z) :=
            integral_stoppedValue_iterReturnTime P hR hR₁ hsub hEC u hu z d hH_R_m hH_R_bd
    let _ : IsMarkovKernel (embeddedReturnKernel P R R₁ hR hR₁ u hu) :=
      isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
    let ν₁ := (embeddedReturnKernel P R R₁ hR hR₁ u hu ^ d : Kernel R R) z
    have htv_d : tvDist ν₁ μ / 2 ≤ Δ_R ^ d := by
      rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
      exact ciSup_le fun B ↦ abs_pow_sub_embeddedInvariantMeasure_le P R R₁ hR hR₁ hsub u hu hEC
        hER z d B.2
    rw [hsub_eq, hid_d, hH_mean_eq]
    have hbd := abs_integral_sub_integral_le ν₁ μ (hH_R_m.comp measurable_subtype_coe)
      (fun y ↦ hH_R_bd y.1)
    exact hbd.trans (mul_le_mul_of_nonneg_left htv_d (by positivity))
  have hce_bound_ae : ∀ᵐ ω ∂(controlledChainLaw P u hu x.1),
      |(controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω| ≤
        2 * (M * M₂) * Δ_R ^ d := by
    filter_upwards [hTi1_ae, hce_sm] with ω ⟨_, hmem⟩ hω
    rw [hω]
    exact hce_bound_z ⟨X_i1 ω, hmem⟩
  have hint_eq : ∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1) =
      ∫ ω, Y i ω * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω
        ∂(controlledChainLaw P u hu x.1) := by
    calc
      ∫ ω, Y i ω * Y (i + 1 + d) ω ∂(controlledChainLaw P u hu x.1)
        = ∫ ω, (controlledChainLaw P u hu x.1)[Y i * Y (i + 1 + d) | hTi1.measurableSpace] ω
            ∂(controlledChainLaw P u hu x.1) := (integral_condExp hTi1.measurableSpace_le).symm
      _ = ∫ ω, Y i ω * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω
            ∂(controlledChainLaw P u hu x.1) := integral_congr_ae hce_pull
  have hprod_ce_int : Integrable (fun ω ↦
        Y i ω * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω)
      (controlledChainLaw P u hu x.1) := by
    have hsm_ce : StronglyMeasurable[hTi1.measurableSpace]
        ((controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace]) :=
      stronglyMeasurable_condExp
    have hsm_prod : StronglyMeasurable (fun ω ↦
        Y i ω * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω) := by
      change StronglyMeasurable
        (Y i * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace])
      exact (hYi_sm.mul hsm_ce).mono hTi1.measurableSpace_le
    refine (hYi_int.abs.const_mul (2 * (M * M₂) * Δ_R ^ d)).mono'
      hsm_prod.aestronglyMeasurable ?_
    filter_upwards [hce_bound_ae] with ω hω
    rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * (M * M₂) * Δ_R ^ d)]
    exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  rw [hint_eq]
  calc
    |∫ ω, Y i ω * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω
        ∂(controlledChainLaw P u hu x.1)|
      ≤ ∫ ω, |Y i ω * (controlledChainLaw P u hu x.1)[Y (i + 1 + d) | hTi1.measurableSpace] ω|
          ∂(controlledChainLaw P u hu x.1) := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |Y i ω| * (2 * (M * M₂) * Δ_R ^ d) ∂(controlledChainLaw P u hu x.1) := by
        refine integral_mono_ae hprod_ce_int.abs
          (hYi_int.abs.mul_const (2 * (M * M₂) * Δ_R ^ d)) ?_
        filter_upwards [hce_bound_ae] with ω hω
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    _ = (∫ ω, |Y i ω| ∂(controlledChainLaw P u hu x.1)) * (2 * (M * M₂) * Δ_R ^ d) :=
        integral_mul_const _ _
    _ ≤ (2 * M * M₂) * (2 * (M * M₂) * Δ_R ^ d) := by
        gcongr
    _ = 4 * M ^ 2 * M₂ ^ 2 * Δ_R ^ d := by ring

omit [MeasurableSpace E] in
theorem sum_range_pow_le_inv {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ < 1) (m : ℕ) :
    ∑ d ∈ Finset.range m, Δ ^ d ≤ 1 / (1 - Δ) := by
  have h1m : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hid : (∑ d ∈ Finset.range m, Δ ^ d) * (1 - Δ) + Δ ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul]
      linarith [show Δ ^ m * (1 - Δ) + Δ ^ (m + 1) = Δ ^ m by ring]
  rw [le_div_iff₀ h1m]
  linarith [pow_nonneg hΔ0 m]

omit [MeasurableSpace E] in
theorem sum_range_reflect_pow (r : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range i, r ^ (i - 1 - j) = ∑ d ∈ Finset.range i, r ^ d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.sub_zero]
    have hcongr : ∑ j ∈ Finset.range i, r ^ (i - (j + 1)) = ∑ j ∈ Finset.range i, r ^ (i - 1 - j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        congr 1
        omega
    rw [hcongr, ih, add_comm]

end CycleBlockCovariance

end Papers.arxiv_2412_00587
