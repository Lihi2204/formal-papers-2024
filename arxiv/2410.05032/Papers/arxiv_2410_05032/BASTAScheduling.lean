module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "On BASTA for
   Discrete-Time Queues", arXiv:2410.05032v1, https://arxiv.org/abs/2410.05032v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_05032.CovarianceASTA

/-!
# BASTA Across Discrete-Time Queueing Scheduling Rules

Formalization of the probabilistic Lack of Anticipation (`LAA`), Lack of Dependence (`LDA`),
and Lack of Bias (`LBA`) hierarchy, together with Corollaries 3.3 and 3.4 (`cor:basta1` and
`cor:basta2`), proving that Bernoulli arrivals always see potential-arrival time averages
regardless of the scheduling rule and identifying the corresponding observer epochs (`π`, `π^O`)
for `EAS`, `LA-AF`, `LAS-IA`, and `LAS-DA` models.

## Main declarations

- `Papers.«arxiv-2410.05032».HasLAA`, `HasLDA`, `HasLBA`: probabilistic lack-of-anticipation
  (`eq:LAA2`), lack-of-dependence, and lack-of-bias assumptions on `(Ω, ℙ)`.
- `Papers.«arxiv-2410.05032».laa_implies_lda`, `lda_implies_lba`, `lba_cond_prob_eq`:
  implication chain `LAA → LDA → LBA` and equality of conditional pre-arrival probabilities
  `ℙ(Z(τ^A -) ∈ B | N(τ^A) = 1) = ℙ(Z(τ^A -) ∈ B)`.
- `Papers.«arxiv-2410.05032».cor_basta1`: Corollary 3.3 (`cor:basta1`), showing `π^A(n) = π^{PA}(n)`
  for any scheduling rule under Bernoulli arrivals with `LAA`/`LBA`.
- `Papers.«arxiv-2410.05032».cor_basta2_eas`, `cor_basta2_laAF`, `cor_basta2_las`:
  Corollary 3.4 (`cor:basta2`), proving `π^A(n) = π(n)` for `EAS`, `π^A(n) = π(n) = π^O(n)`
  for `LA-AF`, and `π^A(n) = π^O(n)` for `LAS-IA` and `LAS-DA`.
- `Papers.«arxiv-2410.05032».exists_jointly_consistent_basta_trace`: concrete intended-domain
  inhabitation across all five scheduling rules.

## Source correspondence

- `main.tex` (`arXiv:2410.05032`), Section 3.1,
  equation `eq:LAA2`, Corollary 3.3 (`cor:basta1`), and Corollary 3.4 (`cor:basta2`).
-/

public section

namespace Papers.arxiv_2410_05032

open Filter Finset MeasureTheory ProbabilityTheory Topology

section ProbabilisticLAA

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] (ℙ : Measure Ω)

/-- **Lack of Anticipation Assumption (`LAA`, equation `eq:LAA2`)**: at every potential
arrival epoch `τ ≥ 1`, the arrival count `N(τ^A)` is independent of the pre-potential-arrival
state history `(Z(1^A -), ..., Z(τ^A -))`. -/
def HasLAA (N : ℕ → Ω → ℕ) (zPre : ℕ → Ω → S) : Prop :=
  ∀ τ : ℕ, 1 ≤ τ →
    IndepFun (N τ) (fun ω ↦ fun m : Fin τ ↦ zPre (m.1 + 1) ω) ℙ

/-- **Lack of Dependence Assumption (`LDA`)**: at every potential arrival epoch `τ ≥ 1`,
`N(τ^A)` is independent of the current pre-potential-arrival state `Z(τ^A -)`. -/
def HasLDA (N : ℕ → Ω → ℕ) (zPre : ℕ → Ω → S) : Prop :=
  ∀ τ : ℕ, 1 ≤ τ → IndepFun (N τ) (zPre τ) ℙ

/-- **Lack of Bias Assumption (`LBA`)**: at every potential arrival epoch `τ ≥ 1` and every
measurable state set `B`, the arrival event `{N(τ^A) = 1}` and `{Z(τ^A -) ∈ B}` are
uncorrelated: `ℙ({N(τ^A) = 1} ∩ {Z(τ^A -) ∈ B}) = ℙ({N(τ^A) = 1}) * ℙ({Z(τ^A -) ∈ B})`. -/
def HasLBA (N : ℕ → Ω → ℕ) (zPre : ℕ → Ω → S) : Prop :=
  ∀ (τ : ℕ) (B : Set S), 1 ≤ τ → MeasurableSet B →
    ℙ ({ω | N τ ω = 1} ∩ {ω | zPre τ ω ∈ B}) = ℙ {ω | N τ ω = 1} * ℙ {ω | zPre τ ω ∈ B}

/-- `LAA` implies `LDA` by projecting the pre-arrival history onto its final coordinate `τ`. -/
theorem laa_implies_lda {N : ℕ → Ω → ℕ} {zPre : ℕ → Ω → S}
    (hlaa : HasLAA ℙ N zPre) : HasLDA ℙ N zPre := by
  intro τ hτ
  let idx : Fin τ := ⟨τ - 1, Nat.sub_lt hτ Nat.zero_lt_one⟩
  have hcoord : Measurable (fun h : Fin τ → S ↦ h idx) := measurable_pi_apply idx
  have hcomp := (hlaa τ hτ).comp measurable_id hcoord
  have heq : ((fun h : Fin τ → S ↦ h idx) ∘ fun ω (m : Fin τ) ↦ zPre (m.1 + 1) ω) = zPre τ := by
    ext ω
    simp [idx, Nat.sub_add_cancel hτ]
  simpa [heq] using hcomp

/-- `LDA` implies `LBA` (`IndepFun` yields product measure on rectangles). -/
theorem lda_implies_lba {N : ℕ → Ω → ℕ} {zPre : ℕ → Ω → S}
    (hlda : HasLDA ℙ N zPre) : HasLBA ℙ N zPre := by
  intro τ B hτ hB
  have h1 : MeasurableSet ({1} : Set ℕ) := measurableSet_singleton 1
  have hrect := (hlda τ hτ).measure_inter_preimage_eq_mul {1} B h1 hB
  simpa [Set.preimage, Set.mem_singleton_iff] using hrect

/-- Under `LBA` and Bernoulli arrival probability `ℙ(N(τ^A) = 1) = α > 0`, the conditional
distribution seen by an arrival at `τ^A` equals the unconditional pre-potential-arrival
distribution: `ℙ(Z(τ^A -) ∈ B | N(τ^A) = 1) = ℙ(Z(τ^A -) ∈ B)`. -/
theorem lba_cond_prob_eq {N : ℕ → Ω → ℕ} {zPre : ℕ → Ω → S}
    {α : ℝ} (hα_pos : 0 < α) (hlba : HasLBA ℙ N zPre)
    {τ : ℕ} (hτ : 1 ≤ τ) (harr : ℙ {ω | N τ ω = 1} = ENNReal.ofReal α)
    {B : Set S} (hB : MeasurableSet B) :
    (ℙ ({ω | N τ ω = 1} ∩ {ω | zPre τ ω ∈ B})).toReal / (ℙ {ω | N τ ω = 1}).toReal =
      (ℙ {ω | zPre τ ω ∈ B}).toReal := by
  rw [hlba τ B hτ hB, ENNReal.toReal_mul, harr, ENNReal.toReal_ofReal (le_of_lt hα_pos)]
  field_simp [ne_of_gt hα_pos]

end ProbabilisticLAA

section SamplePathBASTA

variable {S : Type*} (tr : QueueTrace S)

/-- **Corollary 3.3 (`cor:basta1`)**: BASTA at potential arrival epochs. Under Bernoulli
arrivals with parameter `0 < α < 1` (`HasArrivalRate tr α`) and sample-path `LBA`
(`HasStateArrivalRate tr B α`), for **any** scheduling rule `r` and any state set `B` with
`π^{PA}(B) > 0`,
`π^A(B) = π^{PA}(B)`. -/
theorem cor_basta1 (r : SchedulingRule) (B : Set S) {α pArr pPreArr : ℝ}
    (hα_pos : 0 < α) (_hα_lt : α < 1)
    (hlam : HasArrivalRate tr α)
    (hlba : HasStateArrivalRate tr B α)
    (hpArr : HasArrDist tr B pArr)
    (hpPre : HasPreArrDist tr B pPreArr) (hpPre_pos : 0 < pPreArr) :
    pArr = pPreArr := by
  let _ := r
  exact (cor_astadisc_iff tr B hlam hα_pos hlba hpArr hpPre hpPre_pos).mpr rfl

/-- Shift-invariance of slot-edge Cesàro averages: the average over `Z(u - 1)` for
`u ∈ {1, ..., τ}` converges to `pEdge` if and only if `HasEdgeDist tr B pEdge`. -/
theorem hasEdgeDist_shift_iff (B : Set S) (pEdge : ℝ) :
    Tendsto
        (fun τ : ℕ ↦
          (∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState (u - 1))) / (τ : ℝ))
        atTop (𝓝 pEdge) ↔
      HasEdgeDist tr B pEdge := by
  rw [hasEdgeDist_iff]
  have hshift : ∀ τ : ℕ, 1 ≤ τ →
      (∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState (u - 1))) -
        edgeTimeCount tr B τ =
      Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState 0) -
        Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState τ) := by
    intro τ hτ
    rw [edgeTimeCount_def]
    induction τ, hτ using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsplit1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hsplit1, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      simp only [Nat.add_sub_cancel]
      linarith
  have hdiff_zero : Tendsto
      (fun τ : ℕ ↦
        |((∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState (u - 1))) -
          edgeTimeCount tr B τ)| / (τ : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      (a := (2 : ℝ)))
    · filter_upwards [eventually_ge_atTop 1] with τ hτ
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
      exact div_nonneg (abs_nonneg _) (le_of_lt hτpos)
    · filter_upwards [eventually_ge_atTop 1] with τ hτ
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
      have h0_nn : 0 ≤ Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState 0) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have h0_le : Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState 0) ≤ 1 :=
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      have hτ_nn : 0 ≤ Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState τ) :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hτ_le : Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState τ) ≤ 1 :=
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
      rw [hshift τ hτ]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hτpos)
      rw [abs_le]
      constructor <;> linarith
  have hdiff_signed : Tendsto
      (fun τ : ℕ ↦
        ((∑ u ∈ Icc 1 τ, Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.edgeState (u - 1))) -
          edgeTimeCount tr B τ) / (τ : ℝ))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine Tendsto.congr' ?_ hdiff_zero
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
    dsimp only [Function.comp_apply]
    rw [abs_div, abs_of_pos hτpos]
  constructor
  · intro h
    have hsub := h.sub hdiff_signed
    rw [sub_zero] at hsub
    refine Tendsto.congr' ?_ hsub
    filter_upwards [eventually_ge_atTop 1] with τ _
    ring
  · intro h
    have hadd := h.add hdiff_signed
    rw [add_zero] at hadd
    refine Tendsto.congr' ?_ hadd
    filter_upwards [eventually_ge_atTop 1] with τ _
    ring

/-- **Corollary 3.4(i) (`cor:basta2`)**: For `EAS` models, `π^{PA}(B) = π(B)`, and under
Bernoulli arrivals with `LAA`/`LBA`, `π^A(B) = π(B)`. -/
theorem cor_basta2_eas (B : Set S) {α pArr pEdge : ℝ}
    (hc : IsSchedulingConsistent .eas tr)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hlam : HasArrivalRate tr α)
    (hlba : HasStateArrivalRate tr B α)
    (hpArr : HasArrDist tr B pArr)
    (hpEdge : HasEdgeDist tr B pEdge) (hpEdge_pos : 0 < pEdge) :
    pArr = pEdge := by
  have hpPre : HasPreArrDist tr B pEdge := by
    rw [hasPreArrDist_iff]
    refine Tendsto.congr (fun τ ↦ ?_) (hasEdgeDist_iff.mp hpEdge)
    rw [preArrTimeCount_eq_edgeTimeCount_of_eas hc B τ]
  exact cor_basta1 tr .eas B hα_pos hα_lt hlam hlba hpArr hpPre hpEdge_pos

/-- **Corollary 3.4(ii) (`cor:basta2`)**: For `LA-AF` models, `π^{PA}(B) = π(B) = π^O(B)`, and
under Bernoulli arrivals with `LAA`/`LBA`, `π^A(B) = π(B) = π^O(B)`. -/
theorem cor_basta2_laAF (B : Set S) {α pArr pEdge pCenter : ℝ}
    (hc : IsSchedulingConsistent .laAF tr)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hlam : HasArrivalRate tr α)
    (hlba : HasStateArrivalRate tr B α)
    (hpArr : HasArrDist tr B pArr)
    (hpEdge : HasEdgeDist tr B pEdge) (hpEdge_pos : 0 < pEdge)
    (hpCenter : HasCenterDist tr B pCenter) :
    pArr = pEdge ∧ pEdge = pCenter := by
  have hpPre_center : HasPreArrDist tr B pCenter := by
    rw [hasPreArrDist_iff]
    refine Tendsto.congr (fun τ ↦ ?_) (hasCenterDist_iff.mp hpCenter)
    rw [preArrTimeCount_eq_centerTimeCount_of_las (Or.inr (Or.inr rfl)) hc B τ]
  have hpPre_edge : HasPreArrDist tr B pEdge := by
    rw [hasPreArrDist_iff]
    have hshift := (hasEdgeDist_shift_iff tr B pEdge).mpr hpEdge
    refine Tendsto.congr (fun τ ↦ ?_) hshift
    rw [preArrTimeCount_def]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    rw [hc.1 u hu1, hc.2 u hu1]
  have hedge_eq_center : pEdge = pCenter := hpPre_edge.unique hpPre_center
  have harr_eq_edge : pArr = pEdge :=
    cor_basta1 tr .laAF B hα_pos hα_lt hlam hlba hpArr hpPre_edge hpEdge_pos
  exact ⟨harr_eq_edge, hedge_eq_center⟩

/-- **Corollary 3.4(iii) (`cor:basta2`)**: For `LAS-IA` and `LAS-DA` models,
`π^{PA}(B) = π^O(B)`, and under Bernoulli arrivals with `LAA`/`LBA`, `π^A(B) = π^O(B)`. -/
theorem cor_basta2_las {r : SchedulingRule} (hr : r = .lasIA ∨ r = .lasDA) (B : Set S)
    {α pArr pCenter : ℝ}
    (hc : IsSchedulingConsistent r tr)
    (hα_pos : 0 < α) (hα_lt : α < 1)
    (hlam : HasArrivalRate tr α)
    (hlba : HasStateArrivalRate tr B α)
    (hpArr : HasArrDist tr B pArr)
    (hpCenter : HasCenterDist tr B pCenter) (hpCenter_pos : 0 < pCenter) :
    pArr = pCenter := by
  have hpPre : HasPreArrDist tr B pCenter := by
    rw [hasPreArrDist_iff]
    refine Tendsto.congr (fun τ ↦ ?_) (hasCenterDist_iff.mp hpCenter)
    have hr' : r = .lasIA ∨ r = .lasDA ∨ r = .laAF := by
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    rw [preArrTimeCount_eq_centerTimeCount_of_las hr' hc B τ]
  exact cor_basta1 tr r B hα_pos hα_lt hlam hlba hpArr hpPre hpCenter_pos

end SamplePathBASTA

section NonVacuity

private def canonicalWitnessTrace : QueueTrace ℕ where
  edgeState _ := 0
  centerState _ := 0
  preArrState _ := 0
  arrEpoch n := 2 * n - 1
  arrEventState _ := 0
  arrCount τ := (τ + 1) / 2
  arrEpoch_pos {n} hn := by omega
  le_arrCount_iff {n τ} hn := by omega

private lemma tendsto_half_ceil_div :
    Tendsto (fun τ : ℕ ↦ (((τ + 1) / 2 : ℕ) : ℝ) / (τ : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hsq : Tendsto (fun τ : ℕ ↦ (((τ + 1) / 2 : ℕ) : ℝ) / (τ : ℝ) - 1 / 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      (a := (1 : ℝ)))
    · filter_upwards [eventually_ge_atTop 1] with τ hτ
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
      have hcast2 : (τ : ℝ) ≤ (((τ + 1) / 2 : ℕ) : ℝ) * 2 := by
        have : τ ≤ (τ + 1) / 2 * 2 := by omega
        exact_mod_cast this
      rw [sub_nonneg, le_div_iff₀ hτpos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with τ hτ
      have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)
      have hcast : (((τ + 1) / 2 : ℕ) : ℝ) * 2 ≤ (τ : ℝ) + 1 := by
        exact_mod_cast Nat.div_mul_le_self (τ + 1) 2
      have hmul : (1 / (τ : ℝ) + 1 / 2) * (τ : ℝ) = 1 + (τ : ℝ) / 2 := by
        field_simp [ne_of_gt hτpos]
      rw [sub_le_iff_le_add, div_le_iff₀ hτpos, hmul]
      linarith
  simpa using hsq.add_const (1 / 2 : ℝ)

/-- Intended-domain joint consistency check: for every scheduling rule `r`, there exists a
discrete-time queueing trace satisfying `IsSchedulingConsistent r` with Bernoulli arrival rate
`α = 1 / 2 ∈ (0, 1)`, state-`{0}` arrival rate `1 / 2`, and `π^A({0}) = π^{PA}({0}) = π({0}) =
π^O({0}) = 1`. -/
theorem exists_jointly_consistent_basta_trace (r : SchedulingRule) :
    ∃ tr : QueueTrace ℕ,
      IsSchedulingConsistent r tr ∧
      HasArrivalRate tr (1 / 2) ∧
      HasStateArrivalRate tr {0} (1 / 2) ∧
      HasArrDist tr {0} 1 ∧
      HasPreArrDist tr {0} 1 ∧
      HasEdgeDist tr {0} 1 ∧
      HasCenterDist tr {0} 1 := by
  refine ⟨canonicalWitnessTrace, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases r <;> simp [canonicalWitnessTrace]
  · rw [hasArrivalRate_iff]
    exact tendsto_half_ceil_div
  · rw [hasStateArrivalRate_iff]
    refine Tendsto.congr' ?_ tendsto_half_ceil_div
    filter_upwards [eventually_ge_atTop 1] with τ _
    have hpre_eq : preArrTimeCount canonicalWitnessTrace {0} τ = (τ : ℝ) := by
      rw [preArrTimeCount_def]
      simp [canonicalWitnessTrace]
    have hhits_eq : arrTimeHits canonicalWitnessTrace {0} τ = (((τ + 1) / 2 : ℕ) : ℝ) := by
      rw [arrTimeHits_apply, arrEventHits_def]
      simp [canonicalWitnessTrace]
    rw [hhits_eq, hpre_eq]
  · rw [hasArrDist_iff]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) ≠ (n : ℝ) :=
      ne_of_lt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
    rw [arrEventHits_def]
    simp [canonicalWitnessTrace, div_self hnpos.symm]
  · rw [hasPreArrDist_iff]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    have hτpos : (0 : ℝ) ≠ (τ : ℝ) :=
      ne_of_lt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ))
    rw [preArrTimeCount_def]
    simp [canonicalWitnessTrace, div_self hτpos.symm]
  · rw [hasEdgeDist_iff]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    have hτpos : (0 : ℝ) ≠ (τ : ℝ) :=
      ne_of_lt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ))
    rw [edgeTimeCount_def]
    simp [canonicalWitnessTrace, div_self hτpos.symm]
  · rw [hasCenterDist_iff]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with τ hτ
    have hτpos : (0 : ℝ) ≠ (τ : ℝ) :=
      ne_of_lt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ))
    rw [centerTimeCount_def]
    simp [canonicalWitnessTrace, div_self hτpos.symm]

end NonVacuity

end Papers.arxiv_2410_05032
