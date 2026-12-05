module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Law

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Continuous-Time Edge Poisson Clocks

This module formalizes the continuous-time Poisson clock infrastructure for the averaging process
on a simple graph `G = (V, E)` at rate `r ≥ 0`. Each undirected edge `e ∈ E` carries an
independent homogeneous Poisson point process on `(0, ∞)` with intensity `r dt`.

## Main declarations

* `Papers.arxiv_2408_06859.edgeIntensity` — the homogeneous intensity measure
  `(ENNReal.ofReal r) • volume.restrict (Set.Ioi 0)` on `ℝ`.
* `Papers.arxiv_2408_06859.IsEdgePoissonClocks` — predicate asserting that `N : G.edgeSet → Ω →
  Measure ℝ` consists of mutually independent Poisson random measures with intensity
  `edgeIntensity r`.
* `Papers.arxiv_2408_06859.edgeHasRing` — Boolean indicator of at least one clock ring on an
  edge during a time set `I`, together with its Bernoulli parameter `1 - exp (-r (b - a))`, mutual
  independence across edges, and independence of process restrictions across disjoint intervals.
* `Papers.arxiv_2408_06859.IsSimpleDisjointOn` — finite-window simplicity and non-simultaneity
  of edge point configurations, proved to hold almost surely on bounded intervals, alongside
  almost-sure unbounded future arrivals for countable graphs at positive rate `r > 0`.
* `Papers.arxiv_2408_06859.chronologicalEdges` — chronological extraction of `(e.val, μ e t)`
  updates on a finite edge set over `(a, b]`, its concatenation across adjacent intervals, and its
  reversal under time reflection `s ↦ t - s` on `(0, t)`.
* `Papers.arxiv_2408_06859.IsEdgePoissonClocks.identDistrib_reverseEdgeMeasures` — equality in
  joint distribution of the time-reflected edge point processes on `(0, t)` with the forward
  processes restricted to `(0, t)`.

## Source correspondence

* `main.tex` (arXiv:2408.06859v1): Definition `basicdef` (lines
  131–149), Corollary `cordual` (lines 253–261), and time-reversibility proposition (lines
  326–334).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

/-! ### Edge Poisson clock intensity and joint law -/

/-- The homogeneous intensity measure of rate `r` on `(0, ∞)`. -/
def edgeIntensity (r : ℝ) : Measure ℝ :=
  (ENNReal.ofReal r) • volume.restrict (Set.Ioi 0)

/-- Unfolding lemma for `edgeIntensity`. -/
theorem edgeIntensity_def (r : ℝ) :
    edgeIntensity r = (ENNReal.ofReal r) • volume.restrict (Set.Ioi 0) :=
  rfl

/-- On `(a, b]` with `0 ≤ a` and `0 ≤ r`, `edgeIntensity r` has mass `r * (b - a)`. -/
theorem edgeIntensity_Ioc {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    edgeIntensity r (Set.Ioc a b) = ENNReal.ofReal (r * (b - a)) := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_le_of_lt ha hx.1
  rw [edgeIntensity_def, smul_apply, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioc, smul_eq_mul,
    ENNReal.ofReal_mul hr]

/-- On `(a, b)` with `0 ≤ a` and `0 ≤ r`, `edgeIntensity r` has mass `r * (b - a)`. -/
theorem edgeIntensity_Ioo {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    edgeIntensity r (Set.Ioo a b) = ENNReal.ofReal (r * (b - a)) := by
  have hsub : Set.Ioo a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_le_of_lt ha hx.1
  rw [edgeIntensity_def, smul_apply, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioo, smul_eq_mul,
    ENNReal.ofReal_mul hr]

/-- On `(a, ∞)` with `0 ≤ a` and `0 < r`, `edgeIntensity r` has infinite mass. -/
theorem edgeIntensity_Ioi_eq_top {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    edgeIntensity r (Set.Ioi a) = ∞ := by
  have hsub : Set.Ioi a ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_le_of_lt ha hx
  rw [edgeIntensity_def, smul_apply, Measure.restrict_apply measurableSet_Ioi,
    Set.inter_eq_left.mpr hsub, Real.volume_Ioi, smul_eq_mul,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']

private theorem isFiniteMeasureOnCompacts_edgeIntensity (r : ℝ) :
    IsFiniteMeasureOnCompacts (edgeIntensity r) := by
  rw [edgeIntensity_def]
  refine ⟨fun K hK ↦ ?_⟩
  rw [smul_apply, Measure.restrict_apply hK.measurableSet, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono Set.inter_subset_left).trans_lt hK.measure_lt_top)

private theorem sigmaFinite_edgeIntensity (r : ℝ) : SigmaFinite (edgeIntensity r) := by
  have := isFiniteMeasureOnCompacts_edgeIntensity r
  infer_instance

/-- A family `N` of random counting measures on `ℝ` indexed by the edges of `G` forms
independent homogeneous Poisson clocks of rate `r` when each `N e` is a Poisson random measure
with intensity `edgeIntensity r` and the family `N` is mutually independent. -/
def IsEdgePoissonClocks {V Ω : Type*} [MeasurableSpace Ω] (G : SimpleGraph V) (r : ℝ)
    (P : Measure Ω) (N : G.edgeSet → Ω → Measure ℝ) : Prop :=
  (∀ e : G.edgeSet, TauCeti.Probability.IsPoissonRandomMeasure P (N e) (edgeIntensity r)) ∧
    ProbabilityTheory.iIndepFun N P

/-- Unfolding characterization of `IsEdgePoissonClocks`. -/
theorem isEdgePoissonClocks_iff {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V} {r : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} :
    IsEdgePoissonClocks G r P N ↔
      (∀ e : G.edgeSet, TauCeti.Probability.IsPoissonRandomMeasure P (N e) (edgeIntensity r)) ∧
        ProbabilityTheory.iIndepFun N P :=
  Iff.rfl

/-- Extract the marginal Poisson random measure property for a single edge `e`. -/
theorem IsEdgePoissonClocks.isPoissonRandomMeasure {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (e : G.edgeSet) :
    TauCeti.Probability.IsPoissonRandomMeasure P (N e) (edgeIntensity r) :=
  hN.1 e

/-- Extract mutual independence across all edges `e : G.edgeSet`. -/
theorem IsEdgePoissonClocks.iIndepFun {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) :
    ProbabilityTheory.iIndepFun N P :=
  hN.2

/-- The ambient sample measure `P` of an edge Poisson clock system is a probability measure. -/
theorem IsEdgePoissonClocks.isProbabilityMeasure {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) :
    IsProbabilityMeasure P :=
  hN.2.isProbabilityMeasure

/-! ### Slice Bernoulli indicators and disjoint-interval independence -/

/-- Indicator recording whether edge `e` has at least one clock ring in the time set `I`. -/
noncomputable def edgeHasRing {V Ω : Type*} {G : SimpleGraph V}
    (N : G.edgeSet → Ω → Measure ℝ) (I : Set ℝ) (ω : Ω) (e : G.edgeSet) : Bool := by
  classical
  exact decide (0 < N e ω I)

@[simp]
theorem edgeHasRing_eq_true {V Ω : Type*} {G : SimpleGraph V}
    {N : G.edgeSet → Ω → Measure ℝ} {I : Set ℝ} {ω : Ω} {e : G.edgeSet} :
    edgeHasRing N I ω e = true ↔ 0 < N e ω I := by
  simp [edgeHasRing]

@[simp]
theorem edgeHasRing_eq_false {V Ω : Type*} {G : SimpleGraph V}
    {N : G.edgeSet → Ω → Measure ℝ} {I : Set ℝ} {ω : Ω} {e : G.edgeSet} :
    edgeHasRing N I ω e = false ↔ N e ω I = 0 := by
  simp [edgeHasRing]

/-- On any time interval `(a, b]` with `0 ≤ a ≤ b` and rate `r ≥ 0`, each edge rings at least
once with probability `1 - exp (-r * (b - a))`. -/
theorem IsEdgePoissonClocks.measure_ring_Ioc {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r a b : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (e : G.edgeSet) :
    P {ω | 0 < N e ω (Set.Ioc a b)} = ENNReal.ofReal (1 - Real.exp (-r * (b - a))) := by
  have h_int : edgeIntensity r (Set.Ioc a b) = ENNReal.ofReal (r * (b - a)) :=
    edgeIntensity_Ioc hr ha
  have h_fin : edgeIntensity r (Set.Ioc a b) < ∞ := by
    rw [h_int]
    exact ENNReal.ofReal_lt_top
  have hlaw := (hN.isPoissonRandomMeasure e).hasLaw measurableSet_Ioc h_fin
  let lam : ℝ≥0 := ⟨r * (b - a), mul_nonneg hr (sub_nonneg.mpr hab)⟩
  have hlam : (edgeIntensity r (Set.Ioc a b)).toNNReal = lam := by
    rw [h_int]
    ext
    exact Real.coe_toNNReal _ (mul_nonneg hr (sub_nonneg.mpr hab))
  rw [hlam] at hlaw
  have h_pre : {ω | 0 < N e ω (Set.Ioc a b)} =
      (fun ω ↦ N e ω (Set.Ioc a b)) ⁻¹' Set.Ioi 0 := rfl
  have hm : Measurable (fun ω ↦ N e ω (Set.Ioc a b)) :=
    (Measure.measurable_coe measurableSet_Ioc).comp (hN.isPoissonRandomMeasure e).measurable
  rw [h_pre, ← Measure.map_apply hm measurableSet_Ioi, hlaw.map_eq,
    Measure.map_apply Measurable.of_discrete measurableSet_Ioi]
  have h_nat : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ioi 0 = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [pos_iff_ne_zero]
  rw [h_nat, prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
  congr 3
  change -(r * (b - a)) = -r * (b - a)
  ring

/-- For any measurable time set `I`, the edge ring indicators `edgeHasRing N I · e` are
mutually independent across `e : G.edgeSet`. -/
theorem IsEdgePoissonClocks.iIndepFun_edgeHasRing {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {I : Set ℝ} (hI : MeasurableSet I) :
    ProbabilityTheory.iIndepFun (fun e ω ↦ edgeHasRing N I ω e) P := by
  classical
  let φ : Measure ℝ → Bool := fun m ↦ decide (0 < m I)
  have hφ : Measurable φ := by
    refine measurable_to_countable fun m ↦ ?_
    cases hb : φ m
    · have : φ ⁻¹' {false} = {m : Measure ℝ | m I = 0} := by
        ext k
        simp [φ]
      rw [this]
      exact (Measure.measurable_coe hI) (measurableSet_singleton 0)
    · have : φ ⁻¹' {true} = {m : Measure ℝ | 0 < m I} := by
        ext k
        simp [φ]
      rw [this]
      exact (Measure.measurable_coe hI) measurableSet_Ioi
  exact hN.iIndepFun.comp (fun _ ↦ φ) (fun _ ↦ hφ)

private theorem measurable_restrict_set {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun m : Measure ℝ ↦ m.restrict s) :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

/-- Restrictions of the edge Poisson clocks to two disjoint measurable time sets `I₁` and `I₂`
are independent as `G.edgeSet`-indexed random measure families. -/
theorem IsEdgePoissonClocks.indepFun_restrict {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) {I₁ I₂ : Set ℝ}
    (hI₁ : MeasurableSet I₁) (hI₂ : MeasurableSet I₂) (hdisj : Disjoint I₁ I₂) :
    ProbabilityTheory.IndepFun
      (fun ω e ↦ (N e ω).restrict I₁) (fun ω e ↦ (N e ω).restrict I₂) P := by
  have := hN.isProbabilityMeasure
  let A : Bool → Set ℝ := fun b ↦ cond b I₁ I₂
  have hA : ∀ b, MeasurableSet (A b) := fun b ↦ by cases b <;> assumption
  have hd : Pairwise (Disjoint on A) := pairwise_disjoint_on_bool.mpr hdisj
  let X : G.edgeSet → Bool → Ω → Measure ℝ := fun e b ω ↦ (N e ω).restrict (A b)
  have hmX : ∀ e b, Measurable (X e b) := fun e b ↦
    ((hN.isPoissonRandomMeasure e).restrict (hA b)).measurable
  have h1 : ProbabilityTheory.iIndepFun (fun e ω ↦ (X e · ω)) P :=
    hN.iIndepFun.comp (fun _ m b ↦ m.restrict (A b))
      (fun _ ↦ measurable_pi_iff.mpr fun b ↦ measurable_restrict_set (hA b))
  have h2 : ∀ e, ProbabilityTheory.iIndepFun (X e) P := fun e ↦
    (hN.isPoissonRandomMeasure e).iIndepFun_restrict hA hd
  have hall : ProbabilityTheory.iIndepFun
      (fun (p : G.edgeSet × Bool) ω ↦ X p.1 p.2 ω) P :=
    ProbabilityTheory.iIndepFun_uncurry' hmX h1 h2
  have hswap : ProbabilityTheory.iIndepFun
      (fun (p : Bool × G.edgeSet) ω ↦ X p.2 p.1 ω) P :=
    hall.of_precomp (g := Equiv.prodComm G.edgeSet Bool)
      (Equiv.prodComm G.edgeSet Bool).surjective
  have hmap := congrArg (fun Q ↦ Q.map (MeasurableEquiv.curry Bool G.edgeSet (Measure ℝ)))
    (hswap.map_fun_eq_infinitePi_map fun p ↦ hmX p.2 p.1)
  rw [Measure.map_map (MeasurableEquiv.curry Bool G.edgeSet (Measure ℝ)).measurable
    (measurable_pi_iff.mpr fun p ↦ hmX p.2 p.1),
    Measure.infinitePi_map_curry (μ := fun b e ↦ P.map (X e b))] at hmap
  have hrow : ∀ b, Measure.infinitePi (fun e ↦ P.map (X e b)) =
      P.map (fun ω e ↦ X e b ω) := fun b ↦
    ((h1.comp (fun _ f ↦ f b) (fun _ ↦ measurable_pi_apply b)).map_fun_eq_infinitePi_map
      fun e ↦ hmX e b).symm
  simp_rw [hrow] at hmap
  dsimp [X] at hmap
  have hcurry : ProbabilityTheory.iIndepFun (fun b ω e ↦ X e b ω) P :=
    (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun b ↦ measurable_pi_iff.mpr fun e ↦ hmX e b)).mpr hmap
  exact hcurry.indepFun (i := true) (j := false) (by decide)

/-! ### Simplicity, non-simultaneity, and unbounded arrivals -/

private noncomputable def dyadicSubIoc (a b : ℝ) (k : ℕ) (j : Fin (2 ^ k)) : Set ℝ :=
  Set.Ioc (a + (j : ℝ) * ((b - a) / 2 ^ k)) (a + ((j : ℝ) + 1) * ((b - a) / 2 ^ k))

private theorem exists_mem_dyadicSubIoc {a b t : ℝ} (ht : t ∈ Set.Ioc a b) (k : ℕ) :
    ∃ j : Fin (2 ^ k), t ∈ dyadicSubIoc a b k j := by
  have hab : a < b := lt_of_lt_of_le ht.1 ht.2
  have hstep : 0 < (b - a) / 2 ^ k := by positivity
  let x : ℝ := (t - a) / ((b - a) / 2 ^ k)
  have hx_pos : 0 < x := div_pos (sub_pos.mpr ht.1) hstep
  have hx_le : x ≤ (2 ^ k : ℕ) := by
    dsimp [x]
    rw [div_le_iff₀ hstep]
    have : ((2 ^ k : ℕ) : ℝ) * ((b - a) / 2 ^ k) = b - a := by
      push_cast
      field_simp
    linarith [ht.2]
  let c : ℕ := ⌈x⌉₊
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hc_le : c ≤ 2 ^ k := Nat.ceil_le.mpr hx_le
  refine ⟨⟨c - 1, by omega⟩, ?_⟩
  have h1 : ((c - 1 : ℕ) : ℝ) < x := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hx_pos.le]
  have h2 : x ≤ ((c - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hc_pos, Nat.cast_one, sub_add_cancel]
    exact Nat.le_ceil x
  dsimp [dyadicSubIoc]
  constructor
  · have := (lt_div_iff₀ hstep).mp h1
    linarith
  · have := (div_le_iff₀ hstep).mp h2
    linarith

private theorem dyadicSubIoc_subset_Ioc {a b : ℝ} (hab : a ≤ b) (k : ℕ) (j : Fin (2 ^ k)) :
    dyadicSubIoc a b k j ⊆ Set.Ioc a b := by
  intro x hx
  have hstep : 0 ≤ (b - a) / 2 ^ k := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hj1 : ((j : ℝ) + 1) ≤ (2 ^ k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  constructor
  · have : 0 ≤ (j : ℝ) * ((b - a) / 2 ^ k) := mul_nonneg hj0 hstep
    linarith [hx.1]
  · have : ((j : ℝ) + 1) * ((b - a) / 2 ^ k) ≤ (2 ^ k : ℝ) * ((b - a) / 2 ^ k) :=
      mul_le_mul_of_nonneg_right hj1 hstep
    have hmul : (2 ^ k : ℝ) * ((b - a) / 2 ^ k) = b - a := by field_simp
    linarith [hx.2]

private theorem edgeIntensity_dyadicSubIoc {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (k : ℕ) (j : Fin (2 ^ k)) :
    edgeIntensity r (dyadicSubIoc a b k j) = ENNReal.ofReal (r * (b - a) / 2 ^ k) := by
  have hstep : 0 ≤ (b - a) / 2 ^ k := by positivity
  have ha' : 0 ≤ a + (j : ℝ) * ((b - a) / 2 ^ k) :=
    add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hstep)
  rw [dyadicSubIoc, edgeIntensity_Ioc hr ha']
  congr 1
  ring

private theorem poissonMeasure_ge_two_le (lam : ℝ≥0) :
    poissonMeasure lam {n : ℕ | 2 ≤ n} ≤ ENNReal.ofReal ((lam : ℝ) ^ 2) := by
  have hsum_desc := TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam 2
  have h_ind : ∀ n : ℕ, Set.indicator {n : ℕ | 2 ≤ n} (1 : ℕ → ℝ) n ≤
      (n.descFactorial 2 : ℝ) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      simp only [Set.mem_ofPred_eq, hn, Set.indicator_of_mem, Pi.one_apply]
      have h2 : 2 ≤ (2 + m).descFactorial 2 := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
        have h_eq1 : 2 + m - 1 = m + 1 := by omega
        have h_eq2 : (2 + m - 0) * 1 = m + 2 := by omega
        rw [h_eq1, h_eq2]
        nlinarith
      exact_mod_cast le_trans (by decide : 1 ≤ 2) h2
    · simp only [Set.mem_ofPred_eq, hn, not_false_eq_true, Set.indicator_of_notMem]
      exact Nat.cast_nonneg _
  have h_term : ∀ n : ℕ,
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) *
          Set.indicator {n : ℕ | 2 ≤ n} (1 : ℕ → ℝ) n ≤
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) *
          (n.descFactorial 2 : ℝ) := fun n ↦
    mul_le_mul_of_nonneg_left (h_ind n) (by positivity)
  have h_summable : Summable (fun n : ℕ ↦
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) *
        Set.indicator {n : ℕ | 2 ≤ n} (1 : ℕ → ℝ) n) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n))
      h_term hsum_desc.summable
  have h_meas : poissonMeasure lam {n : ℕ | 2 ≤ n} =
      ENNReal.ofReal (∑' n : ℕ, Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) *
        Set.indicator {n : ℕ | 2 ≤ n} (1 : ℕ → ℝ) n) := by
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := {n : ℕ | 2 ≤ n}))]
    have h_ind_eq :
        (fun a : ℕ ↦ Set.indicator {n : ℕ | 2 ≤ n} (1 : ℕ → ℝ≥0∞) a) =
          fun a : ℕ ↦ ENNReal.ofReal (Set.indicator {n : ℕ | 2 ≤ n} (1 : ℕ → ℝ) a) := by
      ext a
      by_cases ha : 2 ≤ a <;> simp [ha]
    rw [h_ind_eq]
    exact TauCeti.Probability.lintegral_ofReal_poissonMeasure
      (Set.indicator_nonneg fun _ _ ↦ zero_le_one) lam h_summable.hasSum
  rw [h_meas]
  exact ENNReal.ofReal_le_ofReal ((h_summable.tsum_le_tsum h_term hsum_desc.summable).trans_eq
    hsum_desc.tsum_eq)

private theorem tendsto_ofReal_sq_div_two_pow (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (c ^ 2 / 2 ^ k)) Filter.atTop (nhds 0) := by
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  have h_half : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [div_eq_mul_inv, one_div, inv_pow] using h_half.const_mul (c ^ 2)

/-- On any bounded interval `(a, b]` (`0 ≤ a ≤ b`) and rate `r ≥ 0`, each edge clock almost
surely has finitely many arrivals and no double points (`N e ω {t} ≤ 1`). -/
theorem IsEdgePoissonClocks.ae_finite_and_simple_Ioc {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r a b : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (e : G.edgeSet) :
    ∀ᵐ ω ∂P, N e ω (Set.Ioc a b) < ∞ ∧ ∀ t ∈ Set.Ioc a b, N e ω {t} ≤ 1 := by
  have := hN.isProbabilityMeasure
  have := sigmaFinite_edgeIntensity r
  have hM := hN.isPoissonRandomMeasure e
  have h_fin_int : edgeIntensity r (Set.Ioc a b) < ∞ := by
    rw [edgeIntensity_Ioc hr ha]
    exact ENNReal.ofReal_lt_top
  let Bad : Set Ω := {ω | ∃ t ∈ Set.Ioc a b, (2 : ℝ≥0∞) ≤ N e ω {t}}
  have hBad_null : P Bad = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_ofReal_sq_div_two_pow (r * (b - a))) fun k ↦ ?_) bot_le
    have hsub : Bad ⊆ ⋃ j : Fin (2 ^ k), {ω | (2 : ℝ≥0∞) ≤ N e ω (dyadicSubIoc a b k j)} := by
      rintro ω ⟨t, ht, h2⟩
      obtain ⟨j, htj⟩ := exists_mem_dyadicSubIoc ht k
      exact Set.mem_iUnion.mpr ⟨j, h2.trans (measure_mono (Set.singleton_subset_iff.mpr htj))⟩
    calc P Bad ≤ P (⋃ j : Fin (2 ^ k), {ω | (2 : ℝ≥0∞) ≤ N e ω (dyadicSubIoc a b k j)}) :=
          measure_mono hsub
      _ ≤ ∑ j : Fin (2 ^ k), P {ω | (2 : ℝ≥0∞) ≤ N e ω (dyadicSubIoc a b k j)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin (2 ^ k), ENNReal.ofReal ((r * (b - a) / 2 ^ k) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h_int_j := edgeIntensity_dyadicSubIoc hr ha hab k j
          have hlaw := hM.hasLaw (A := dyadicSubIoc a b k j) measurableSet_Ioc
            (by rw [h_int_j]; exact ENNReal.ofReal_lt_top)
          let lam : ℝ≥0 := ⟨r * (b - a) / 2 ^ k, by positivity⟩
          have hlam : (edgeIntensity r (dyadicSubIoc a b k j)).toNNReal = lam := by
            rw [h_int_j]
            ext
            exact Real.coe_toNNReal _ (by positivity)
          rw [hlam] at hlaw
          have hpre : {ω | (2 : ℝ≥0∞) ≤ N e ω (dyadicSubIoc a b k j)} =
              (fun ω ↦ N e ω (dyadicSubIoc a b k j)) ⁻¹' Set.Ici 2 := rfl
          have hm_j : Measurable (fun ω ↦ N e ω (dyadicSubIoc a b k j)) :=
            (Measure.measurable_coe measurableSet_Ioc).comp hM.measurable
          rw [hpre, ← Measure.map_apply hm_j measurableSet_Ici, hlaw.map_eq,
            Measure.map_apply Measurable.of_discrete measurableSet_Ici]
          have hnat : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Set.Ici 2 = {n : ℕ | 2 ≤ n} := by
            ext n
            simp
          rw [hnat]
          exact poissonMeasure_ge_two_le lam
      _ = ENNReal.ofReal ((r * (b - a)) ^ 2 / 2 ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          have hpow : ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have hae_no2 : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc a b, N e ω {t} < 2 := by
    rw [ae_iff]
    convert hBad_null using 2
    ext ω
    simp only [Bad, Set.mem_ofPred_eq, not_forall, not_lt]
    constructor <;> rintro ⟨t, ht, h2⟩ <;> exact ⟨t, ht, h2⟩
  filter_upwards [hM.ae_lt_top measurableSet_Ioc h_fin_int, hM.ae_isIntegerValued, hae_no2] with
    ω hlt hint hno2
  refine ⟨hlt, fun t ht ↦ ?_⟩
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast (measurableSet_singleton t)
    ((measure_mono (Set.singleton_subset_iff.mpr ht)).trans_lt hlt)
  have hlt2 := hno2 t ht
  rw [hk] at hlt2 ⊢
  have hk2 : k < 2 := by exact_mod_cast hlt2
  exact_mod_cast Nat.le_of_lt_succ hk2

/-- For two distinct edges `e₁ ≠ e₂` and `0 ≤ a ≤ b`, `r ≥ 0`, almost surely no arrival time
in `(a, b]` is shared by `e₁` and `e₂`. -/
theorem IsEdgePoissonClocks.ae_no_simultaneous_Ioc {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r a b : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc a b, N e₁ ω {t} = 0 ∨ N e₂ ω {t} = 0 := by
  have := hN.isProbabilityMeasure
  let Bad : Set Ω := {ω | ∃ t ∈ Set.Ioc a b, 0 < N e₁ ω {t} ∧ 0 < N e₂ ω {t}}
  have hBad_null : P Bad = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_ofReal_sq_div_two_pow (r * (b - a))) fun k ↦ ?_) bot_le
    have hsub : Bad ⊆ ⋃ j : Fin (2 ^ k),
        ({ω | 0 < N e₁ ω (dyadicSubIoc a b k j)} ∩ {ω | 0 < N e₂ ω (dyadicSubIoc a b k j)}) := by
      rintro ω ⟨t, ht, h1, h2⟩
      obtain ⟨j, htj⟩ := exists_mem_dyadicSubIoc ht k
      exact Set.mem_iUnion.mpr ⟨j,
        lt_of_lt_of_le h1 (measure_mono (Set.singleton_subset_iff.mpr htj)),
        lt_of_lt_of_le h2 (measure_mono (Set.singleton_subset_iff.mpr htj))⟩
    calc P Bad ≤ P (⋃ j : Fin (2 ^ k),
          ({ω | 0 < N e₁ ω (dyadicSubIoc a b k j)} ∩ {ω | 0 < N e₂ ω (dyadicSubIoc a b k j)})) :=
          measure_mono hsub
      _ ≤ ∑ j : Fin (2 ^ k),
          P ({ω | 0 < N e₁ ω (dyadicSubIoc a b k j)} ∩ {ω | 0 < N e₂ ω (dyadicSubIoc a b k j)}) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin (2 ^ k), ENNReal.ofReal ((r * (b - a) / 2 ^ k) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hstep : 0 ≤ (b - a) / 2 ^ k := by positivity
          have ha' : 0 ≤ a + (j : ℝ) * ((b - a) / 2 ^ k) :=
            add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hstep)
          have hab' : a + (j : ℝ) * ((b - a) / 2 ^ k) ≤
              a + ((j : ℝ) + 1) * ((b - a) / 2 ^ k) := by nlinarith
          let S_j : Set (Measure ℝ) := {m | 0 < m (dyadicSubIoc a b k j)}
          have hS_j : MeasurableSet S_j :=
            (Measure.measurable_coe measurableSet_Ioc) measurableSet_Ioi
          have hind := (hN.iIndepFun.indepFun hne).measure_inter_preimage_eq_mul S_j S_j hS_j hS_j
          change P ({ω | 0 < N e₁ ω (dyadicSubIoc a b k j)} ∩
              {ω | 0 < N e₂ ω (dyadicSubIoc a b k j)}) =
            P {ω | 0 < N e₁ ω (dyadicSubIoc a b k j)} *
              P {ω | 0 < N e₂ ω (dyadicSubIoc a b k j)} at hind
          rw [hind]
          dsimp [dyadicSubIoc]
          rw [hN.measure_ring_Ioc hr ha' hab' e₁, hN.measure_ring_Ioc hr ha' hab' e₂]
          have h_ring_eq :
              -r * ((a + ((j : ℝ) + 1) * ((b - a) / 2 ^ k)) -
                (a + (j : ℝ) * ((b - a) / 2 ^ k))) = -(r * (b - a) / 2 ^ k) := by ring
          rw [h_ring_eq]
          have h_le : 1 - Real.exp (-(r * (b - a) / 2 ^ k)) ≤ r * (b - a) / 2 ^ k := by
            have := Real.add_one_le_exp (-(r * (b - a) / 2 ^ k))
            linarith
          calc ENNReal.ofReal (1 - Real.exp (-(r * (b - a) / 2 ^ k))) *
                ENNReal.ofReal (1 - Real.exp (-(r * (b - a) / 2 ^ k)))
              ≤ ENNReal.ofReal (r * (b - a) / 2 ^ k) * ENNReal.ofReal (r * (b - a) / 2 ^ k) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal h_le) (ENNReal.ofReal_le_ofReal h_le)
            _ = ENNReal.ofReal ((r * (b - a) / 2 ^ k) ^ 2) := by
                rw [← ENNReal.ofReal_mul (by positivity), sq]
      _ = ENNReal.ofReal ((r * (b - a)) ^ 2 / 2 ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          have hpow : ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
          rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  rw [ae_iff]
  convert hBad_null using 2
  ext ω
  simp only [Bad, Set.mem_ofPred_eq, not_forall, not_or, pos_iff_ne_zero]
  constructor <;> rintro ⟨t, ht, h1, h2⟩ <;> exact ⟨t, ht, h1, h2⟩

/-- On a finite edge set `F` and time set `I`, `M : G.edgeSet → Measure ℝ` is simple and
non-simultaneous when each `M e` (`e ∈ F`) is integer-valued, finite on `I`, puts mass at most
`1` on every point of `I`, and no two distinct edges in `F` share a point of `I`. -/
def IsSimpleDisjointOn {V : Type*} {G : SimpleGraph V} (F : Finset G.edgeSet)
    (M : G.edgeSet → Measure ℝ) (I : Set ℝ) : Prop :=
  (∀ e ∈ F, (M e).IsIntegerValued) ∧
    (∀ e ∈ F, M e I < ∞) ∧
    (∀ e ∈ F, ∀ t ∈ I, M e {t} ≤ 1) ∧
    (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ t ∈ I, M e₁ {t} = 0 ∨ M e₂ {t} = 0)

/-- Unfolding characterization of `IsSimpleDisjointOn`. -/
theorem isSimpleDisjointOn_iff {V : Type*} {G : SimpleGraph V} {F : Finset G.edgeSet}
    {M : G.edgeSet → Measure ℝ} {I : Set ℝ} :
    IsSimpleDisjointOn F M I ↔
      (∀ e ∈ F, (M e).IsIntegerValued) ∧
        (∀ e ∈ F, M e I < ∞) ∧
        (∀ e ∈ F, ∀ t ∈ I, M e {t} ≤ 1) ∧
        (∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ t ∈ I, M e₁ {t} = 0 ∨ M e₂ {t} = 0) :=
  Iff.rfl

/-- `IsSimpleDisjointOn` restricts to subsets `I' ⊆ I`. -/
theorem IsSimpleDisjointOn.mono {V : Type*} {G : SimpleGraph V} {F : Finset G.edgeSet}
    {M : G.edgeSet → Measure ℝ} {I I' : Set ℝ}
    (h : IsSimpleDisjointOn F M I) (hsub : I' ⊆ I) :
    IsSimpleDisjointOn F M I' :=
  ⟨h.1, fun e he ↦ (measure_mono hsub).trans_lt (h.2.1 e he),
    fun e he t ht ↦ h.2.2.1 e he t (hsub ht),
    fun e₁ he₁ e₂ he₂ hne t ht ↦ h.2.2.2 e₁ he₁ e₂ he₂ hne t (hsub ht)⟩

/-- Total number of arrivals across `F` on `I` is finite under `IsSimpleDisjointOn`. -/
theorem IsSimpleDisjointOn.sum_lt_top {V : Type*} {G : SimpleGraph V} {F : Finset G.edgeSet}
    {M : G.edgeSet → Measure ℝ} {I : Set ℝ} (h : IsSimpleDisjointOn F M I) :
    ∑ e ∈ F, M e I < ∞ :=
  ENNReal.sum_lt_top.mpr fun e he ↦ h.2.1 e he

private theorem finite_setOf_one_le_singleton {μ : Measure ℝ} [IsFiniteMeasure μ] :
    {t : ℝ | 1 ≤ μ {t}}.Finite := by
  have htsum : (∑' t : ℝ, μ {t}) ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have hdisj : Pairwise (Disjoint on fun t : ℝ ↦ ({t} : Set ℝ)) := fun a b hab ↦
      Set.disjoint_singleton.mpr hab
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ hdisj hab)
      (fun _ _ ↦ measurableSet_singleton _)]
    exact measure_mono (Set.subset_univ _)
  exact ENNReal.finite_const_le_of_tsum_ne_top htsum one_ne_zero

private theorem measure_sum_finite_set {s : Set ℝ} (hs : s.Finite) (f : ℝ → Measure ℝ) :
    Measure.sum (fun x : s ↦ f x.1) = ∑ x ∈ hs.toFinset, f x := by
  classical
  let : Fintype s := hs.fintype
  ext A hA
  have hsum : ∀ t : Finset ℝ, (∑ x ∈ t, f x) A = ∑ x ∈ t, f x A := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [Measure.sum_apply _ hA, hsum, tsum_fintype, ← Finset.sum_coe_sort hs.toFinset (fun x ↦ f x A)]
  refine Equiv.sum_comp (Equiv.subtypeEquivRight fun x ↦ hs.mem_toFinset.symm)
    (fun x : hs.toFinset ↦ f x.1 A)

/-- Under `IsSimpleDisjointOn`, each `(M e).restrict I` (`e ∈ F`) decomposes as a finite sum
of unit Dirac masses at distinct arrival times in `I`. -/
theorem IsSimpleDisjointOn.exists_finset_eq_sum_dirac {V : Type*} {G : SimpleGraph V}
    {F : Finset G.edgeSet} {M : G.edgeSet → Measure ℝ} {I : Set ℝ}
    (h : IsSimpleDisjointOn F M I) {e : G.edgeSet} (he : e ∈ F) :
    ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ I ∧ (M e).restrict I = ∑ t ∈ T, Measure.dirac t := by
  classical
  have hfin : IsFiniteMeasure ((M e).restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.2.1 e he⟩
  have hint : ((M e).restrict I).IsIntegerValued := (h.1 e he).restrict
  have hpos_sub : ((M e).restrict I).positiveSingletons ⊆ I := by
    intro t ht
    by_contra hnt
    have h0 : ((M e).restrict I) {t} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t),
        Set.singleton_inter_of_notMem hnt, measure_empty]
    exact (Measure.mem_positiveSingletons_iff _ t).mp ht h0
  have hfin_pos : ((M e).restrict I).positiveSingletons.Finite :=
    finite_setOf_one_le_singleton.subset fun t ht ↦
      hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ t).mp ht)
  refine ⟨hfin_pos.toFinset, fun t ht ↦ hpos_sub (hfin_pos.mem_toFinset.mp ht), ?_⟩
  have hatom := hint.eq_sum_smul_dirac
  rw [measure_sum_finite_set hfin_pos (fun t ↦ ((M e).restrict I) {t} • Measure.dirac t)]
    at hatom
  conv_lhs => rw [hatom]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_pos : 0 < ((M e).restrict I) {t} :=
    pos_iff_ne_zero.mpr ((Measure.mem_positiveSingletons_iff _ t).mp (hfin_pos.mem_toFinset.mp ht))
  have ht_le : ((M e).restrict I) {t} ≤ 1 :=
    (Measure.restrict_le_self _).trans (h.2.2.1 e he t (hpos_sub (hfin_pos.mem_toFinset.mp ht)))
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast (measurableSet_singleton t) (measure_lt_top _ _)
  rw [hk] at ht_pos ht_le
  have hk1 : k = 1 := by
    have h1 : 1 ≤ k := by exact_mod_cast ht_pos
    have h2 : k ≤ 1 := by exact_mod_cast ht_le
    omega
  simp [hk, hk1]

private theorem eventually_ball_finset {Ω α : Type*} {l : Filter Ω} (s : Finset α)
    {p : α → Ω → Prop} (hp : ∀ x ∈ s, ∀ᶠ ω in l, p x ω) :
    ∀ᶠ ω in l, ∀ x ∈ s, p x ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
  | insert a s ha ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun x hx ↦ hp x (Finset.mem_insert_of_mem hx)] with ω hpa hps x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hpa
    · exact hps x hxs

/-- For any finite set of edges `F` and bounded interval `(a, b]` (`0 ≤ a ≤ b`), almost every
realization of `IsEdgePoissonClocks` is simple and non-simultaneous on `(a, b]`. -/
theorem IsEdgePoissonClocks.ae_isSimpleDisjointOn_Ioc {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r a b : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (F : Finset G.edgeSet) :
    ∀ᵐ ω ∂P, IsSimpleDisjointOn F (fun e ↦ N e ω) (Set.Ioc a b) := by
  have := sigmaFinite_edgeIntensity r
  have h1 : ∀ᵐ ω ∂P, ∀ e ∈ F, (N e ω).IsIntegerValued :=
    eventually_ball_finset F fun e _ ↦ (hN.isPoissonRandomMeasure e).ae_isIntegerValued
  have h2 : ∀ᵐ ω ∂P, ∀ e ∈ F, N e ω (Set.Ioc a b) < ∞ ∧ ∀ t ∈ Set.Ioc a b, N e ω {t} ≤ 1 :=
    eventually_ball_finset F fun e _ ↦ hN.ae_finite_and_simple_Ioc hr ha hab e
  have h3 : ∀ᵐ ω ∂P, ∀ e₁ ∈ F, ∀ e₂ ∈ F, e₁ ≠ e₂ → ∀ t ∈ Set.Ioc a b,
      N e₁ ω {t} = 0 ∨ N e₂ ω {t} = 0 := by
    refine eventually_ball_finset F fun e₁ _ ↦ eventually_ball_finset F fun e₂ _ ↦ ?_
    by_cases hne : e₁ = e₂
    · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (h hne)
    · filter_upwards [hN.ae_no_simultaneous_Ioc hr ha hab hne] with ω hω _
      exact hω
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  exact ⟨hω1, fun e he ↦ (hω2 e he).1, fun e he ↦ (hω2 e he).2, hω3⟩

/-- On a countable graph with positive clock rate `r > 0`, almost surely every edge rings after
every nonnegative rational time `q ≥ 0`. -/
theorem IsEdgePoissonClocks.ae_forall_edge_unbounded_arrivals {V Ω : Type*} [MeasurableSpace Ω]
    [Countable V] {G : SimpleGraph V} {r : ℝ} {P : Measure Ω}
    {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ (e : G.edgeSet) (q : ℚ), 0 ≤ q → 0 < N e ω (Set.Ioi (q : ℝ)) := by
  rw [ae_all_iff]
  intro e
  rw [ae_all_iff]
  intro q
  by_cases hq : 0 ≤ q
  · have htop : edgeIntensity r (Set.Ioi (q : ℝ)) = ∞ :=
      edgeIntensity_Ioi_eq_top hr (Rat.cast_nonneg.mpr hq)
    filter_upwards [(hN.isPoissonRandomMeasure e).ae_eq_top measurableSet_Ioi htop] with ω hω _
    simp [hω]
  · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hq h)

/-! ### Time reflection, chronological update extraction, and distributional invariance -/

/-- Time reflection of a measure on `(0, t)` under `s ↦ t - s`. -/
noncomputable def reverseMeasure (t : ℝ) (m : Measure ℝ) : Measure ℝ :=
  (m.restrict (Set.Ioo 0 t)).map (fun s ↦ t - s)

/-- Unfolding lemma for `reverseMeasure`. -/
theorem reverseMeasure_def (t : ℝ) (m : Measure ℝ) :
    reverseMeasure t m = (m.restrict (Set.Ioo 0 t)).map (fun s ↦ t - s) :=
  rfl

/-- Edgewise time reflection of edge clock measures on `(0, t)`. -/
noncomputable def reverseEdgeMeasures {V : Type*} {G : SimpleGraph V} (t : ℝ)
    (M : G.edgeSet → Measure ℝ) (e : G.edgeSet) : Measure ℝ :=
  reverseMeasure t (M e)

@[simp]
theorem reverseEdgeMeasures_apply {V : Type*} {G : SimpleGraph V} (t : ℝ)
    (M : G.edgeSet → Measure ℝ) (e : G.edgeSet) :
    reverseEdgeMeasures t M e = reverseMeasure t (M e) :=
  rfl

private noncomputable def atomSetOn (m : Measure ℝ) (I : Set ℝ) : Finset ℝ := by
  classical
  exact if h : {s : ℝ | s ∈ I ∧ 1 ≤ m {s}}.Finite then h.toFinset else ∅

private theorem mem_atomSetOn_iff {m : Measure ℝ} {I : Set ℝ} (hfin : m I < ∞) (s : ℝ) :
    s ∈ atomSetOn m I ↔ s ∈ I ∧ 1 ≤ m {s} := by
  classical
  have hS : {s : ℝ | s ∈ I ∧ 1 ≤ m {s}}.Finite := by
    have : IsFiniteMeasure (m.restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine (finite_setOf_one_le_singleton (μ := m.restrict I)).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Measure.restrict_apply (measurableSet_singleton x), Set.singleton_inter_of_mem hx.1]
    exact hx.2
  simp [atomSetOn, hS]

private theorem atomSetOn_Ioc_union {m : Measure ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hfin : m (Set.Ioc a c) < ∞) :
    atomSetOn m (Set.Ioc a c) = atomSetOn m (Set.Ioc a b) ∪ atomSetOn m (Set.Ioc b c) := by
  have hfin1 : m (Set.Ioc a b) < ∞ := (measure_mono (Set.Ioc_subset_Ioc_right hbc)).trans_lt hfin
  have hfin2 : m (Set.Ioc b c) < ∞ := (measure_mono (Set.Ioc_subset_Ioc_left hab)).trans_lt hfin
  ext s
  rw [Finset.mem_union, mem_atomSetOn_iff hfin, mem_atomSetOn_iff hfin1, mem_atomSetOn_iff hfin2,
    ← Set.Ioc_union_Ioc_eq_Ioc hab hbc, Set.mem_union]
  tauto

private theorem atomSetOn_reverseMeasure {m : Measure ℝ} {t : ℝ} (ht : 0 < t)
    (hfin : m (Set.Ioc 0 t) < ∞) (htop : m {t} = 0) :
    atomSetOn (reverseMeasure t m) (Set.Ioc 0 t) =
      (atomSetOn m (Set.Ioc 0 t)).image (fun s ↦ t - s) := by
  have hm_sub : Measurable (fun s : ℝ ↦ t - s) := measurable_const.sub measurable_id
  have hfin_rev : reverseMeasure t m (Set.Ioc 0 t) < ∞ := by
    rw [reverseMeasure_def, Measure.map_apply hm_sub measurableSet_Ioc]
    calc (m.restrict (Set.Ioo 0 t)) ((fun s ↦ t - s) ⁻¹' Set.Ioc 0 t)
        ≤ (m.restrict (Set.Ioo 0 t)) Set.univ := measure_mono (Set.subset_univ _)
      _ = m (Set.Ioo 0 t) := Measure.restrict_apply_univ _
      _ ≤ m (Set.Ioc 0 t) := measure_mono Set.Ioo_subset_Ioc_self
      _ < ∞ := hfin
  ext u
  rw [mem_atomSetOn_iff hfin_rev, Finset.mem_image]
  constructor
  · rintro ⟨hu_ioc, hu_mass⟩
    rw [reverseMeasure_def, Measure.map_apply hm_sub (measurableSet_singleton u),
      Measure.restrict_apply (hm_sub (measurableSet_singleton u))] at hu_mass
    have hpre : (fun s ↦ t - s) ⁻¹' {u} = {t - u} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre] at hu_mass
    have htu_mem : t - u ∈ Set.Ioo 0 t := by
      by_contra hnt
      rw [Set.singleton_inter_of_notMem hnt, measure_empty] at hu_mass
      exact not_le_of_gt zero_lt_one hu_mass
    rw [Set.singleton_inter_of_mem htu_mem] at hu_mass
    refine ⟨t - u, (mem_atomSetOn_iff hfin _).mpr ⟨Set.Ioo_subset_Ioc_self htu_mem, hu_mass⟩,
      sub_sub_cancel t u⟩
  · rintro ⟨s, hs, rfl⟩
    rw [mem_atomSetOn_iff hfin] at hs
    have hs_ne : s ≠ t := by
      rintro rfl
      rw [htop] at hs
      exact not_le_of_gt zero_lt_one hs.2
    have hs_ioo : s ∈ Set.Ioo 0 t := ⟨hs.1.1, lt_of_le_of_ne hs.1.2 hs_ne⟩
    refine ⟨⟨sub_pos.mpr hs_ioo.2, sub_le_self t hs_ioo.1.le⟩, ?_⟩
    rw [reverseMeasure_def, Measure.map_apply hm_sub (measurableSet_singleton (t - s)),
      Measure.restrict_apply (hm_sub (measurableSet_singleton (t - s)))]
    have hpre : (fun x ↦ t - x) ⁻¹' {t - s} = {s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hpre, Set.singleton_inter_of_mem hs_ioo]
    exact hs.2

private def eventLe {V : Type*} {G : SimpleGraph V} (p q : ℝ × G.edgeSet) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 = q.2 ∨ WellOrderingRel p.2 q.2))

private instance {V : Type*} {G : SimpleGraph V} : IsTrans (ℝ × G.edgeSet) eventLe where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1 ▸ h3)
    · refine Or.inr ⟨h1.trans h3, ?_⟩
      rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
      · exact Or.inl (h2.trans h4)
      · exact Or.inr (h2 ▸ h4)
      · exact Or.inr (h4 ▸ h2)
      · exact Or.inr (_root_.trans h2 h4)

private instance {V : Type*} {G : SimpleGraph V} : Std.Antisymm (eventLe (G := G)) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩
    · rcases hba with h3 | ⟨h3, _⟩
      · exact False.elim (lt_asymm h1 h3)
      · exact False.elim (h1.ne h3.symm)
    · rcases hba with h3 | ⟨_, h4⟩
      · exact False.elim (h3.ne h1.symm)
      · rcases h2 with h2 | h2
        · exact Prod.ext h1 h2
        · rcases h4 with h4 | h4
          · exact Prod.ext h1 h4.symm
          · exact False.elim (asymm h2 h4)

private instance {V : Type*} {G : SimpleGraph V} : Std.Total (eventLe (G := G)) where
  total a b := by
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases trichotomous_of WellOrderingRel a.2 b.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inr h2⟩)
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inr h2⟩)
    · exact Or.inr (Or.inl h1)

private noncomputable def eventFinset {V : Type*} {G : SimpleGraph V} (F : Finset G.edgeSet)
    (M : G.edgeSet → Measure ℝ) (a b : ℝ) : Finset (ℝ × G.edgeSet) := by
  classical
  exact F.biUnion fun e ↦ (atomSetOn (M e) (Set.Ioc a b)).image fun s ↦ (s, e)

private noncomputable def sortedEvents {V : Type*} {G : SimpleGraph V} (F : Finset G.edgeSet)
    (M : G.edgeSet → Measure ℝ) (a b : ℝ) : List (ℝ × G.edgeSet) := by
  classical
  exact (eventFinset F M a b).sort eventLe

/-- Extract the `(e.val, μ e t)` update pairs on a finite edge set `F` during `(a, b]`, ordered
chronologically by arrival time `t`. -/
noncomputable def chronologicalEdges {V : Type*} {G : SimpleGraph V} (F : Finset G.edgeSet)
    (M : G.edgeSet → Measure ℝ) (a b : ℝ) (μ : G.edgeSet → ℝ → ℝ) : List (Sym2 V × ℝ) := by
  classical
  have : IsTrans (ℝ × G.edgeSet)
      (fun p q ↦ p.1 < q.1 ∨ p.1 = q.1 ∧ (p.2 = q.2 ∨ WellOrderingRel p.2 q.2)) :=
    ⟨fun a b c hab hbc ↦ by
      rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inl (h3 ▸ h1)
      · exact Or.inl (h1 ▸ h3)
      · refine Or.inr ⟨h1.trans h3, ?_⟩
        rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
        · exact Or.inl (h2.trans h4)
        · exact Or.inr (h2 ▸ h4)
        · exact Or.inr (h4 ▸ h2)
        · exact Or.inr (_root_.trans h2 h4)⟩
  have : Std.Antisymm
      (fun p q : ℝ × G.edgeSet ↦
        p.1 < q.1 ∨ p.1 = q.1 ∧ (p.2 = q.2 ∨ WellOrderingRel p.2 q.2)) :=
    ⟨fun a b hab hba ↦ by
      rcases hab with h1 | ⟨h1, h2⟩
      · rcases hba with h3 | ⟨h3, _⟩
        · exact False.elim (lt_asymm h1 h3)
        · exact False.elim (h1.ne h3.symm)
      · rcases hba with h3 | ⟨_, h4⟩
        · exact False.elim (h3.ne h1.symm)
        · rcases h2 with h2 | h2
          · exact Prod.ext h1 h2
          · rcases h4 with h4 | h4
            · exact Prod.ext h1 h4.symm
            · exact False.elim (asymm h2 h4)⟩
  have : Std.Total
      (fun p q : ℝ × G.edgeSet ↦
        p.1 < q.1 ∨ p.1 = q.1 ∧ (p.2 = q.2 ∨ WellOrderingRel p.2 q.2)) :=
    ⟨fun a b ↦ by
      rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases trichotomous_of WellOrderingRel a.2 b.2 with h2 | h2 | h2
        · exact Or.inl (Or.inr ⟨h1, Or.inr h2⟩)
        · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr h2⟩)
      · exact Or.inr (Or.inl h1)⟩
  let ev : Finset (ℝ × G.edgeSet) :=
    F.biUnion fun e ↦
      (if h : {s : ℝ | s ∈ Set.Ioc a b ∧ 1 ≤ M e {s}}.Finite then h.toFinset else ∅).image
        fun s ↦ (s, e)
  exact (ev.sort fun p q : ℝ × G.edgeSet ↦
    p.1 < q.1 ∨ (p.1 = q.1 ∧ (p.2 = q.2 ∨ WellOrderingRel p.2 q.2))).map
    fun p ↦ (p.2.val, μ p.2 p.1)

private theorem chronologicalEdges_eq_map {V : Type*} {G : SimpleGraph V} (F : Finset G.edgeSet)
    (M : G.edgeSet → Measure ℝ) (a b : ℝ) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F M a b μ =
      (sortedEvents F M a b).map fun p ↦ (p.2.val, μ p.2 p.1) := by
  classical
  dsimp only [chronologicalEdges, sortedEvents, eventFinset, atomSetOn]
  congr!

/-- Chronological extraction over the empty edge set is empty. -/
@[simp]
theorem chronologicalEdges_empty {V : Type*} {G : SimpleGraph V}
    (M : G.edgeSet → Measure ℝ) (a b : ℝ) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges (∅ : Finset G.edgeSet) M a b μ = [] := by
  simp [chronologicalEdges_eq_map, sortedEvents, eventFinset]

private theorem list_eq_of_perm_of_pairwise {α : Type*} {r : α → α → Prop}
    [Std.Antisymm r] {l₁ l₂ : List α} (h1 : l₁.Pairwise r) (h2 : l₂.Pairwise r)
    (hperm : List.Perm l₁ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact absurd (List.perm_nil.mp hperm) (List.cons_ne_nil a l₁)
    | cons b l₂ =>
      rw [List.pairwise_cons] at h1 h2
      have hab_eq : a = b := by
        have ha_mem : a ∈ b :: l₂ := hperm.mem_iff.mp List.mem_cons_self
        have hb_mem : b ∈ a :: l₁ := hperm.mem_iff.mpr List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha_l₂
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb_l₁
          · rfl
          · exact antisymm (h1.1 b hb_l₁) (h2.1 a ha_l₂)
      subst hab_eq
      congr 1
      exact ih h1.2 h2.2 ((List.perm_cons a).mp hperm)

/-- Chronological updates over `(a, c]` concatenate those over `(a, b]` and `(b, c]` for
`a ≤ b ≤ c`. -/
theorem chronologicalEdges_append {V : Type*} {G : SimpleGraph V} {F : Finset G.edgeSet}
    {M : G.edgeSet → Measure ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hfin : ∀ e ∈ F, M e (Set.Ioc a c) < ∞) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F M a c μ =
      chronologicalEdges F M a b μ ++ chronologicalEdges F M b c μ := by
  classical
  have hfin1 : ∀ e ∈ F, M e (Set.Ioc a b) < ∞ := fun e he ↦
    (measure_mono (Set.Ioc_subset_Ioc_right hbc)).trans_lt (hfin e he)
  have hfin2 : ∀ e ∈ F, M e (Set.Ioc b c) < ∞ := fun e he ↦
    (measure_mono (Set.Ioc_subset_Ioc_left hab)).trans_lt (hfin e he)
  have h_sort_eq : sortedEvents F M a c = sortedEvents F M a b ++ sortedEvents F M b c := by
    dsimp [sortedEvents]
    refine list_eq_of_perm_of_pairwise (Finset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_append]
      refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun p hp q hq ↦ ?_⟩
      rw [Finset.mem_sort] at hp hq
      simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hp hq
      obtain ⟨e₁, he₁, s₁, hs₁, rfl⟩ := hp
      obtain ⟨e₂, he₂, s₂, hs₂, rfl⟩ := hq
      rw [mem_atomSetOn_iff (hfin1 e₁ he₁)] at hs₁
      rw [mem_atomSetOn_iff (hfin2 e₂ he₂)] at hs₂
      exact Or.inl (lt_of_le_of_lt hs₁.1.2 hs₂.1.1)
    · have hnodup :
          ((eventFinset F M a b).sort eventLe ++ (eventFinset F M b c).sort eventLe).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun p hp q hq hpq ↦ ?_⟩
        subst hpq
        rw [Finset.mem_sort] at hp hq
        simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hp hq
        obtain ⟨e₁, he₁, s₁, hs₁, heq1⟩ := hp
        obtain ⟨e₂, he₂, s₂, hs₂, heq2⟩ := hq
        rw [mem_atomSetOn_iff (hfin1 e₁ he₁)] at hs₁
        rw [mem_atomSetOn_iff (hfin2 e₂ he₂)] at hs₂
        have hs_eq : s₁ = s₂ := (congrArg Prod.fst heq1).trans (congrArg Prod.fst heq2).symm
        linarith [hs₁.1.2, hs₂.1.1]
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun p ↦ ?_
      simp only [List.mem_append, Finset.mem_sort, eventFinset,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨e, he, s, hs, rfl⟩
        rw [atomSetOn_Ioc_union hab hbc (hfin e he), Finset.mem_union] at hs
        rcases hs with hs | hs
        · exact Or.inl ⟨e, he, s, hs, rfl⟩
        · exact Or.inr ⟨e, he, s, hs, rfl⟩
      · rintro (⟨e, he, s, hs, rfl⟩ | ⟨e, he, s, hs, rfl⟩) <;>
          refine ⟨e, he, s, ?_, rfl⟩ <;>
          rw [atomSetOn_Ioc_union hab hbc (hfin e he), Finset.mem_union]
        · exact Or.inl hs
        · exact Or.inr hs
  simp only [chronologicalEdges_eq_map, h_sort_eq, List.map_append]

/-- Under time reflection `s ↦ t - s` on `(0, t)`, chronological updates on a simple,
non-simultaneous configuration with no atom at `t` reverse in order. -/
theorem chronologicalEdges_reverseEdgeMeasures {V : Type*} {G : SimpleGraph V}
    {F : Finset G.edgeSet} {M : G.edgeSet → Measure ℝ} {t : ℝ} (ht : 0 < t)
    (hclean : IsSimpleDisjointOn F M (Set.Ioc 0 t)) (htop : ∀ e ∈ F, M e {t} = 0)
    (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F (reverseEdgeMeasures t M) 0 t (fun e s ↦ μ e (t - s)) =
      (chronologicalEdges F M 0 t μ).reverse := by
  classical
  let refl : ℝ × G.edgeSet → ℝ × G.edgeSet := fun p ↦ (t - p.1, p.2)
  have hrefl_inj : Function.Injective refl := fun p q h ↦
    Prod.ext (sub_right_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h_sort_rev :
      sortedEvents F (reverseEdgeMeasures t M) 0 t = ((sortedEvents F M 0 t).map refl).reverse := by
    dsimp [sortedEvents]
    refine list_eq_of_perm_of_pairwise (Finset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_reverse, List.pairwise_map]
      refine (Finset.pairwise_sort _ _).imp_of_mem fun {p q} hp hq hpq ↦ ?_
      rw [Finset.mem_sort] at hp hq
      simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hp hq
      obtain ⟨e₁, he₁, s₁, hs₁, rfl⟩ := hp
      obtain ⟨e₂, he₂, s₂, hs₂, rfl⟩ := hq
      rw [mem_atomSetOn_iff (hclean.2.1 e₁ he₁)] at hs₁
      rw [mem_atomSetOn_iff (hclean.2.1 e₂ he₂)] at hs₂
      rcases hpq with hlt | ⟨heq_t, heq_e⟩
      · exact Or.inl (sub_lt_sub_left hlt t)
      · dsimp at heq_t
        subst heq_t
        have he12 : e₁ = e₂ := by
          by_contra hne
          rcases hclean.2.2.2 e₁ he₁ e₂ he₂ hne s₁ hs₁.1 with h0 | h0
          · rw [h0] at hs₁
            exact not_le_of_gt zero_lt_one hs₁.2
          · rw [h0] at hs₂
            exact not_le_of_gt zero_lt_one hs₂.2
        subst he12
        exact Or.inr ⟨rfl, Or.inl rfl⟩
    · have hnodup : (((eventFinset F M 0 t).sort eventLe).map refl).reverse.Nodup :=
        List.nodup_reverse.mpr ((Finset.sort_nodup _ _).map hrefl_inj)
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun p ↦ ?_
      simp only [List.mem_reverse, List.mem_map, Finset.mem_sort, eventFinset,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨e, he, u, hu, rfl⟩
        rw [reverseEdgeMeasures_apply, atomSetOn_reverseMeasure ht (hclean.2.1 e he) (htop e he),
          Finset.mem_image] at hu
        obtain ⟨s, hs, rfl⟩ := hu
        exact ⟨(s, e), ⟨e, he, s, hs, rfl⟩, rfl⟩
      · rintro ⟨⟨s, e⟩, ⟨e', he', s', hs', hse⟩, rfl⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hse
        refine ⟨e', he', t - s', ?_, rfl⟩
        rw [reverseEdgeMeasures_apply,
          atomSetOn_reverseMeasure ht (hclean.2.1 e' he') (htop e' he')]
        exact Finset.mem_image.mpr ⟨s', hs', rfl⟩
  simp only [chronologicalEdges_eq_map, h_sort_rev, ← List.map_reverse, List.map_map]
  congr 1
  funext p
  dsimp [refl]
  simp

/-- Chronological updates over an empty interval `(a, a]` are empty. -/
@[simp]
theorem chronologicalEdges_self {V : Type*} {G : SimpleGraph V} (F : Finset G.edgeSet)
    (M : G.edgeSet → Measure ℝ) (a : ℝ) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F M a a μ = [] := by
  classical
  have hev : eventFinset F M a a = ∅ := by
    ext p
    simp [eventFinset, atomSetOn]
  simp [chronologicalEdges_eq_map, sortedEvents, hev]

/-- Chronological updates over `(a, b]` depend only on singleton masses of edges in `F` inside
`(a, b]`. -/
theorem chronologicalEdges_congr {V : Type*} {G : SimpleGraph V} {F : Finset G.edgeSet}
    {M₁ M₂ : G.edgeSet → Measure ℝ} {a b : ℝ}
    (hM : ∀ e ∈ F, ∀ s ∈ Set.Ioc a b, M₁ e {s} = M₂ e {s}) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F M₁ a b μ = chronologicalEdges F M₂ a b μ := by
  classical
  have hev : eventFinset F M₁ a b = eventFinset F M₂ a b := by
    ext p
    simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image]
    constructor <;> rintro ⟨e, he, s, hs, rfl⟩ <;> refine ⟨e, he, s, ?_, rfl⟩
    · have hset : {x | x ∈ Set.Ioc a b ∧ 1 ≤ M₁ e {x}} =
          {x | x ∈ Set.Ioc a b ∧ 1 ≤ M₂ e {x}} := by
        ext x; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨hx, h1⟩
        · exact ⟨hx, hM e he x hx ▸ h1⟩
        · exact ⟨hx, (hM e he x hx).symm ▸ h1⟩
      simpa only [atomSetOn, hset] using hs
    · have hset : {x | x ∈ Set.Ioc a b ∧ 1 ≤ M₂ e {x}} =
          {x | x ∈ Set.Ioc a b ∧ 1 ≤ M₁ e {x}} := by
        ext x; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨hx, h1⟩
        · exact ⟨hx, (hM e he x hx).symm ▸ h1⟩
        · exact ⟨hx, hM e he x hx ▸ h1⟩
      simpa only [atomSetOn, hset] using hs
  simp [chronologicalEdges_eq_map, sortedEvents, hev]

private theorem chronologicalEdges_filter_of_subset {V : Type*} {G : SimpleGraph V}
    {F' F : Finset G.edgeSet} (hsub : F' ⊆ F) (inF' : G.edgeSet → Bool)
    (hinF' : ∀ e, inF' e = true ↔ e ∈ F') (M : G.edgeSet → Measure ℝ) (a b : ℝ)
    (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F' M a b μ =
      ((sortedEvents F M a b).filter fun p ↦ inF' p.2).map fun p ↦ (p.2.val, μ p.2 p.1) := by
  classical
  have h_sort : sortedEvents F' M a b = (sortedEvents F M a b).filter fun p ↦ inF' p.2 := by
    dsimp [sortedEvents]
    refine list_eq_of_perm_of_pairwise (Finset.pairwise_sort _ _)
      ((Finset.pairwise_sort _ _).filter _) ?_
    have hnodup : (((eventFinset F M a b).sort eventLe).filter fun p ↦ inF' p.2).Nodup :=
      (Finset.sort_nodup _ _).filter _
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun p ↦ ?_
    simp only [Finset.mem_sort, List.mem_filter, eventFinset, Finset.mem_biUnion,
      Finset.mem_image, hinF']
    constructor
    · rintro ⟨e, he, s, hs, rfl⟩
      exact ⟨⟨e, hsub he, s, hs, rfl⟩, he⟩
    · rintro ⟨⟨e, _, s, hs, rfl⟩, he⟩
      exact ⟨e, he, s, hs, rfl⟩
  simp only [chronologicalEdges_eq_map, h_sort]

/-- Witness list representation relating `chronologicalEdges` on `F` and on a subset `F' ⊆ F`. -/
theorem chronologicalEdges_eq_of_filter_map {V : Type*} {G : SimpleGraph V}
    {F' F : Finset G.edgeSet} (hsub : F' ⊆ F) (inF' : G.edgeSet → Bool)
    (hinF' : ∀ e, inF' e = true ↔ e ∈ F') (M : G.edgeSet → Measure ℝ) (a b : ℝ)
    (μ : G.edgeSet → ℝ → ℝ) :
    ∃ L : List (ℝ × G.edgeSet),
      (∀ p ∈ L, p.2 ∈ F ∧ 0 < M p.2 (Set.Ioc a b)) ∧
      chronologicalEdges F M a b μ = L.map (fun p ↦ (p.2.val, μ p.2 p.1)) ∧
      chronologicalEdges F' M a b μ =
        (L.filter fun p ↦ inF' p.2).map (fun p ↦ (p.2.val, μ p.2 p.1)) := by
  refine ⟨sortedEvents F M a b, fun p hp ↦ ?_, chronologicalEdges_eq_map F M a b μ,
    chronologicalEdges_filter_of_subset hsub inF' hinF' M a b μ⟩
  rw [sortedEvents, Finset.mem_sort] at hp
  simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hp
  obtain ⟨e, he, s, hs, rfl⟩ := hp
  dsimp only [atomSetOn] at hs
  split_ifs at hs with hfin
  · rw [Set.Finite.mem_toFinset] at hs
    exact ⟨he, lt_of_lt_of_le (zero_lt_one.trans_le hs.2)
      (measure_mono (Set.singleton_subset_iff.mpr hs.1))⟩
  · exact False.elim (Finset.notMem_empty _ hs)

/-- Every element of `chronologicalEdges F M a b μ` arises from an edge `e ∈ F` with
`0 < M e (Set.Ioc a b)`. -/
theorem mem_chronologicalEdges_imp {V : Type*} {G : SimpleGraph V} {F : Finset G.edgeSet}
    {M : G.edgeSet → Measure ℝ} {a b : ℝ} {μ : G.edgeSet → ℝ → ℝ} {p : Sym2 V × ℝ}
    (hp : p ∈ chronologicalEdges F M a b μ) :
    ∃ e ∈ F, ∃ s ∈ Set.Ioc a b, p = (e.val, μ e s) ∧ 0 < M e (Set.Ioc a b) := by
  classical
  rw [chronologicalEdges_eq_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [sortedEvents, Finset.mem_sort] at hq
  simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hq
  obtain ⟨e, he, s, hs, rfl⟩ := hq
  dsimp only [atomSetOn] at hs
  split_ifs at hs with hfin
  · rw [Set.Finite.mem_toFinset] at hs
    exact ⟨e, he, s, hs.1, rfl, lt_of_lt_of_le (zero_lt_one.trans_le hs.2)
      (measure_mono (Set.singleton_subset_iff.mpr hs.1))⟩
  · exact False.elim (Finset.notMem_empty _ hs)

private theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (f : ι → Measure ℝ)
    (A : Set ℝ) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- On a simple, non-simultaneous configuration on `(0, t]`, `chronologicalEdges F M 0 t μ` is
mapped from a strictly time-increasing event list `L` whose prefix counts match cumulative
arrivals `∑ e ∈ F, M e (Set.Ioc 0 z)`. -/
theorem exists_strict_sorted_events_of_isSimpleDisjointOn {V : Type*} {G : SimpleGraph V}
    {F : Finset G.edgeSet} {M : G.edgeSet → Measure ℝ} {t : ℝ}
    (hclean : IsSimpleDisjointOn F M (Set.Ioc 0 t)) (μ : G.edgeSet → ℝ → ℝ) :
    ∃ L : List (ℝ × G.edgeSet),
      chronologicalEdges F M 0 t μ = L.map (fun p ↦ (p.2.val, μ p.2 p.1)) ∧
      L.Pairwise (fun p q ↦ p.1 < q.1) ∧
      (L.length : ℝ≥0∞) = ∑ e ∈ F, M e (Set.Ioc 0 t) ∧
      (∀ p : ℝ × G.edgeSet, p ∈ L ↔ p.2 ∈ F ∧ p.1 ∈ Set.Ioc 0 t ∧ 1 ≤ M p.2 {p.1}) ∧
      (∀ p ∈ L, p.2 ∈ F ∧ p.1 ∈ Set.Ioc 0 t ∧ M p.2 {p.1} = 1) ∧
      (∀ z ∈ Set.Ioc 0 t,
        ∑ e ∈ F, M e (Set.Ioc 0 z) = ((L.filter fun p ↦ decide (p.1 ≤ z)).length : ℝ≥0∞)) := by
  classical
  let L := sortedEvents F M 0 t
  refine ⟨L, chronologicalEdges_eq_map F M 0 t μ, ?_, ?_, ?_, ?_, ?_⟩
  · have hpair : L.Pairwise (fun p q ↦ p ≠ q ∧ eventLe p q) :=
      (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup _ _)).and (Finset.pairwise_sort _ _)
    refine hpair.imp_of_mem fun {p q} hp hq ⟨hne_pq, hpq⟩ ↦ ?_
    rcases hpq with hlt | ⟨heq_t, heq_e⟩
    · exact hlt
    · exfalso
      dsimp [L, sortedEvents] at hp hq
      rw [Finset.mem_sort] at hp hq
      simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hp hq
      obtain ⟨e₁, he₁, s₁, hs₁, rfl⟩ := hp
      obtain ⟨e₂, he₂, s₂, hs₂, rfl⟩ := hq
      dsimp at heq_t heq_e
      subst heq_t
      rw [mem_atomSetOn_iff (hclean.2.1 e₁ he₁)] at hs₁
      rw [mem_atomSetOn_iff (hclean.2.1 e₂ he₂)] at hs₂
      have he12 : e₁ = e₂ := by
        by_contra hne
        rcases hclean.2.2.2 e₁ he₁ e₂ he₂ hne s₁ hs₁.1 with h0 | h0
        · rw [h0] at hs₁; exact not_lt_of_ge hs₁.2 zero_lt_one
        · rw [h0] at hs₂; exact not_lt_of_ge hs₂.2 zero_lt_one
      subst he12
      rcases heq_e with _ | hwo
      · exact hne_pq rfl
      · exact irrefl _ hwo
  · choose T hT_sub hT_eq using fun e (he : e ∈ F) ↦ hclean.exists_finset_eq_sum_dirac he
    have hev_eq : eventFinset F M 0 t =
        F.attach.biUnion fun e ↦ (T e.1 e.2).image fun s ↦ (s, e.1) := by
      ext p
      simp only [eventFinset, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
      constructor
      · rintro ⟨e, he, s, hs, rfl⟩
        rw [mem_atomSetOn_iff (hclean.2.1 e he)] at hs
        refine ⟨⟨e, he⟩, s, ?_, rfl⟩
        by_contra hns
        have h0 : (M e).restrict (Set.Ioc 0 t) {s} = 0 := by
          rw [hT_eq e he, finset_sum_measure_apply]
          exact Finset.sum_eq_zero fun x hx ↦ by
            have hxs : x ≠ s := fun h ↦ hns (h ▸ hx)
            simp [hxs]
        rw [Measure.restrict_apply (measurableSet_singleton s),
          Set.singleton_inter_of_mem hs.1] at h0
        rw [h0] at hs
        exact not_lt_of_ge hs.2 zero_lt_one
      · rintro ⟨⟨e, he⟩, s, hs, rfl⟩
        refine ⟨e, he, s, ?_, rfl⟩
        rw [mem_atomSetOn_iff (hclean.2.1 e he)]
        refine ⟨hT_sub e he hs, ?_⟩
        rw [← Set.singleton_inter_of_mem (hT_sub e he hs),
          ← Measure.restrict_apply (measurableSet_singleton s), hT_eq e he,
          finset_sum_measure_apply]
        exact (Finset.single_le_sum (fun _ _ ↦ bot_le) hs).trans_eq' (by simp)
    have hdisj : Set.PairwiseDisjoint (F.attach : Set {e // e ∈ F})
        (fun e ↦ (T e.1 e.2).image fun s ↦ (s, e.1)) := by
      rintro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨s, e⟩ h1 h2
      rw [Finset.mem_image] at h1 h2
      obtain ⟨s₁, _, h1eq⟩ := h1
      obtain ⟨s₂, _, h2eq⟩ := h2
      exact hne (Subtype.ext ((Prod.mk.inj h1eq).2.trans (Prod.mk.inj h2eq).2.symm))
    have hcard_ev : (eventFinset F M 0 t).card = ∑ e : {e // e ∈ F}, (T e.1 e.2).card := by
      rw [hev_eq, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.card_image_of_injective _
        fun a b h ↦ (Prod.mk.inj h).1
    have hsum_mass :
        ∑ e ∈ F, M e (Set.Ioc 0 t) = ∑ e : {e // e ∈ F}, ((T e.1 e.2).card : ℝ≥0∞) := by
      rw [← Finset.sum_coe_sort F (fun e ↦ M e (Set.Ioc 0 t))]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Set.inter_self (Set.Ioc 0 t), ← Measure.restrict_apply measurableSet_Ioc,
        hT_eq e.1 e.2, finset_sum_measure_apply]
      simp only [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply, Pi.one_apply]
      rw [← Finset.sum_filter,
        Finset.filter_true_of_mem fun s hs ↦ hT_sub e.1 e.2 hs]
      simp
    dsimp [L, sortedEvents]
    rw [Finset.length_sort, hcard_ev, hsum_mass, Nat.cast_sum]
  · intro p
    dsimp [L, sortedEvents]
    rw [Finset.mem_sort]
    simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨e, he, s, hs, rfl⟩
      rw [mem_atomSetOn_iff (hclean.2.1 e he)] at hs
      exact ⟨he, hs.1, hs.2⟩
    · rintro ⟨he, hs_ioc, hs_mass⟩
      refine ⟨p.2, he, p.1, ?_, Prod.mk.eta⟩
      rw [mem_atomSetOn_iff (hclean.2.1 p.2 he)]
      exact ⟨hs_ioc, hs_mass⟩
  · intro p hp
    dsimp [L, sortedEvents] at hp
    rw [Finset.mem_sort] at hp
    simp only [eventFinset, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨e, he, s, hs, rfl⟩ := hp
    rw [mem_atomSetOn_iff (hclean.2.1 e he)] at hs
    refine ⟨he, hs.1, le_antisymm (hclean.2.2.1 e he s hs.1) ?_⟩
    exact_mod_cast hs.2
  · intro z hz
    choose T hT_sub hT_eq using fun e (he : e ∈ F) ↦ hclean.exists_finset_eq_sum_dirac he
    have hev_eq : eventFinset F M 0 t =
        F.attach.biUnion fun e ↦ (T e.1 e.2).image fun s ↦ (s, e.1) := by
      ext p
      simp only [eventFinset, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image]
      constructor
      · rintro ⟨e, he, s, hs, rfl⟩
        rw [mem_atomSetOn_iff (hclean.2.1 e he)] at hs
        refine ⟨⟨e, he⟩, s, ?_, rfl⟩
        by_contra hns
        have h0 : (M e).restrict (Set.Ioc 0 t) {s} = 0 := by
          rw [hT_eq e he, finset_sum_measure_apply]
          exact Finset.sum_eq_zero fun x hx ↦ by
            have hxs : x ≠ s := fun h ↦ hns (h ▸ hx)
            simp [hxs]
        rw [Measure.restrict_apply (measurableSet_singleton s),
          Set.singleton_inter_of_mem hs.1] at h0
        rw [h0] at hs
        exact not_lt_of_ge hs.2 zero_lt_one
      · rintro ⟨⟨e, he⟩, s, hs, rfl⟩
        refine ⟨e, he, s, ?_, rfl⟩
        rw [mem_atomSetOn_iff (hclean.2.1 e he)]
        refine ⟨hT_sub e he hs, ?_⟩
        rw [← Set.singleton_inter_of_mem (hT_sub e he hs),
          ← Measure.restrict_apply (measurableSet_singleton s), hT_eq e he,
          finset_sum_measure_apply]
        exact (Finset.single_le_sum (fun _ _ ↦ bot_le) hs).trans_eq' (by simp)
    have hdisj : Set.PairwiseDisjoint (F.attach : Set {e // e ∈ F})
        (fun e ↦ ((T e.1 e.2).image fun s ↦ (s, e.1)).filter fun p ↦ p.1 ≤ z) := by
      rintro ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨s, e⟩ h1 h2
      rw [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨s₁, _, h1eq⟩, _⟩ := h1
      obtain ⟨⟨s₂, _, h2eq⟩, _⟩ := h2
      exact hne (Subtype.ext ((Prod.mk.inj h1eq).2.trans (Prod.mk.inj h2eq).2.symm))
    have hlen_filt :
        (L.filter fun p ↦ decide (p.1 ≤ z)).length =
          ∑ e : {e // e ∈ F}, ((T e.1 e.2).filter fun s ↦ s ≤ z).card := by
      have hnodup : (L.filter fun p ↦ decide (p.1 ≤ z)).Nodup := by
        dsimp [L, sortedEvents]
        exact (Finset.sort_nodup _ _).filter _
      have htofin : (L.filter fun p ↦ decide (p.1 ≤ z)).toFinset =
          (eventFinset F M 0 t).filter fun p ↦ p.1 ≤ z := by
        ext p
        dsimp [L, sortedEvents]
        simp
      rw [← List.toFinset_card_of_nodup hnodup, htofin, hev_eq, Finset.filter_biUnion,
        Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have himg : (((T e.1 e.2).image fun s ↦ (s, e.1)).filter fun p ↦ p.1 ≤ z) =
          ((T e.1 e.2).filter fun s ↦ s ≤ z).image fun s ↦ (s, e.1) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨s, hs, rfl⟩, hsz⟩; exact ⟨s, ⟨hs, hsz⟩, rfl⟩
        · rintro ⟨s, ⟨hs, hsz⟩, rfl⟩; exact ⟨⟨s, hs, rfl⟩, hsz⟩
      rw [himg]
      exact Finset.card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1
    rw [hlen_filt, Nat.cast_sum, ← Finset.sum_coe_sort F (fun e ↦ M e (Set.Ioc 0 z))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub_z : Set.Ioc 0 z ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hz.2
    rw [← Set.inter_eq_left.mpr hsub_z, ← Measure.restrict_apply measurableSet_Ioc,
      hT_eq e.1 e.2, finset_sum_measure_apply]
    simp only [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply, Pi.one_apply,
      Set.mem_Ioc]
    rw [← Finset.sum_filter]
    have hfilt_eq : (T e.1 e.2).filter (fun s ↦ 0 < s ∧ s ≤ z) =
        (T e.1 e.2).filter (fun s ↦ s ≤ z) := by
      ext s
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, _, hsz⟩; exact ⟨hs, hsz⟩
      · rintro ⟨hs, hsz⟩; exact ⟨hs, (hT_sub e.1 e.2 hs).1, hsz⟩
    rw [hfilt_eq]
    simp

/-- Time-shifting clock measures by `-t₁` on `(0, ∞)` aligns chronological updates on `(0, t₂]`
with those on `(t₁, t₁ + t₂]`. -/
theorem chronologicalEdges_shift_Ioc {V : Type*} {G : SimpleGraph V}
    (F : Finset G.edgeSet) (M : G.edgeSet → Measure ℝ) {t₁ t₂ : ℝ}
    (hfin : ∀ e ∈ F, M e (Set.Ioc t₁ (t₁ + t₂)) < ∞) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F (fun e ↦ ((M e).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0)) 0 t₂
        (fun e s ↦ μ e (s + t₁)) =
      chronologicalEdges F M t₁ (t₁ + t₂) μ := by
  classical
  have hm_sub : Measurable (fun s : ℝ ↦ s - t₁) := measurable_id.sub measurable_const
  let M' : G.edgeSet → Measure ℝ := fun e ↦ ((M e).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0)
  let sh : ℝ × G.edgeSet → ℝ × G.edgeSet := fun p ↦ (p.1 + t₁, p.2)
  have hsh_inj : Function.Injective sh := fun p q h ↦
    Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hfin1 : ∀ e ∈ F, M' e (Set.Ioc 0 t₂) < ∞ := by
    intro e he
    have heq : M' e (Set.Ioc 0 t₂) = M e (Set.Ioc t₁ (t₁ + t₂)) := by
      dsimp only [M']
      rw [Measure.restrict_apply measurableSet_Ioc,
        Measure.map_apply hm_sub (measurableSet_Ioc.inter measurableSet_Ioi)]
      congr 1
      ext s
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    rw [heq]
    exact hfin e he
  have hev_map : eventFinset F M t₁ (t₁ + t₂) = (eventFinset F M' 0 t₂).map ⟨sh, hsh_inj⟩ := by
    ext p
    simp only [eventFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨e, he, s, hs, rfl⟩
      rw [mem_atomSetOn_iff (hfin e he)] at hs
      refine ⟨(s - t₁, e), ⟨e, he, s - t₁, ?_, rfl⟩, Prod.ext (sub_add_cancel s t₁) rfl⟩
      rw [mem_atomSetOn_iff (hfin1 e he)]
      have hmem0 : s - t₁ ∈ Set.Ioc 0 t₂ := ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
      refine ⟨hmem0, ?_⟩
      dsimp only [M']
      rw [Measure.restrict_apply (measurableSet_singleton (s - t₁)),
        Measure.map_apply hm_sub ((measurableSet_singleton (s - t₁)).inter measurableSet_Ioi)]
      have hpre : (fun x ↦ x - t₁) ⁻¹' ({s - t₁} ∩ Set.Ioi 0) = {s} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
        constructor
        · rintro ⟨hx, _⟩; linarith
        · rintro rfl; exact ⟨by ring, hmem0.1⟩
      rw [hpre]
      exact hs.2
    · rintro ⟨⟨u, e⟩, ⟨e', he', u', hu', h_eq⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
      rw [mem_atomSetOn_iff (hfin1 e' he')] at hu'
      rcases hu' with ⟨hu'_mem, hu'_mass⟩
      dsimp only [M'] at hu'_mass
      rw [Measure.restrict_apply (measurableSet_singleton u'),
        Measure.map_apply hm_sub ((measurableSet_singleton u').inter measurableSet_Ioi)] at hu'_mass
      have hpre : (fun x ↦ x - t₁) ⁻¹' ({u'} ∩ Set.Ioi 0) = {u' + t₁} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi]
        constructor
        · rintro ⟨hx, _⟩; linarith
        · rintro rfl; exact ⟨by ring, by linarith [hu'_mem.1]⟩
      rw [hpre] at hu'_mass
      refine ⟨e', he', u' + t₁, ?_, rfl⟩
      rw [mem_atomSetOn_iff (hfin e' he')]
      exact ⟨⟨by linarith [hu'_mem.1], by linarith [hu'_mem.2]⟩, hu'_mass⟩
  have hsort_eq : sortedEvents F M t₁ (t₁ + t₂) = (sortedEvents F M' 0 t₂).map sh := by
    dsimp [sortedEvents]
    refine list_eq_of_perm_of_pairwise (Finset.pairwise_sort _ _)
      (List.pairwise_map.mpr ((Finset.pairwise_sort _ _).imp fun {x y} hxy ↦ ?_)) ?_
    · dsimp only [sh]
      rcases hxy with hlt | ⟨heq_t, heq_e⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨congrArg (· + t₁) heq_t, heq_e⟩
    · have hnodup : (((eventFinset F M' 0 t₂).sort eventLe).map sh).Nodup :=
        (Finset.sort_nodup _ _).map hsh_inj
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup).mpr fun p ↦ ?_
      simp only [Finset.mem_sort, List.mem_map, hev_map, Finset.mem_map,
        Function.Embedding.coeFn_mk]
  rw [chronologicalEdges_eq_map, chronologicalEdges_eq_map, hsort_eq, List.map_map]
  rfl

/-- Restricting `edgeIntensity r` to `(0, t)` is invariant under time reflection
`s ↦ t - s`. -/
theorem map_sub_left_edgeIntensity_restrict_Ioo (r t : ℝ) :
    ((edgeIntensity r).restrict (Set.Ioo 0 t)).map (fun s ↦ t - s) =
      (edgeIntensity r).restrict (Set.Ioo 0 t) := by
  have hm_sub : Measurable (fun s : ℝ ↦ t - s) := measurable_const.sub measurable_id
  have hsub : Set.Ioo 0 t ⊆ Set.Ioi 0 := fun s hs ↦ hs.1
  have h_eq : (edgeIntensity r).restrict (Set.Ioo 0 t) =
      (ENNReal.ofReal r) • volume.restrict (Set.Ioo 0 t) := by
    rw [edgeIntensity_def, Measure.restrict_smul, Measure.restrict_restrict_of_subset hsub]
  have h_vol : (volume.restrict (Set.Ioo 0 t)).map (fun s ↦ t - s) =
      volume.restrict (Set.Ioo 0 t) := by
    have : AEMeasurable (fun s : ℝ ↦ t - s) (volume.restrict (Set.Ioo 0 t)) := hm_sub.aemeasurable
    have : IsFiniteMeasure ((volume.restrict (Set.Ioo 0 t)).map (fun s ↦ t - s)) := inferInstance
    refine Real.measure_ext_Ioo_rat fun p q ↦ ?_
    rw [Measure.map_apply hm_sub measurableSet_Ioo,
      Measure.restrict_apply (hm_sub measurableSet_Ioo),
      Measure.restrict_apply measurableSet_Ioo]
    have hpre : (fun s ↦ t - s) ⁻¹' Set.Ioo (p : ℝ) (q : ℝ) = Set.Ioo (t - q) (t - p) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hpre, Set.Ioo_inter_Ioo, Set.Ioo_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    congr 1
    have hmax : max (t - (q : ℝ)) 0 = t - min (q : ℝ) t := by
      rcases le_total (q : ℝ) t with hqt | htq
      · simp [min_eq_left hqt, sub_nonneg.mpr hqt]
      · simp [min_eq_right htq, sub_nonpos.mpr htq]
    have hmin : min (t - (p : ℝ)) t = t - max (p : ℝ) 0 := by
      rcases le_total (p : ℝ) 0 with hp0 | h0p
      · simp [hp0]
      · simp [h0p]
    rw [hmax, hmin]
    ring
  rw [h_eq]
  ext s hs
  rw [Measure.map_apply hm_sub hs, smul_apply, smul_apply, ← Measure.map_apply hm_sub hs, h_vol]

/-- Time-reversal distributional invariance: the time-reflected edge clock processes
`(fun e ω ↦ reverseMeasure t (N e ω))` on `(0, t)` have the exact same joint distribution
under `P` as `(fun e ω ↦ (N e ω).restrict (Set.Ioo 0 t))`. -/
theorem IsEdgePoissonClocks.identDistrib_reverseEdgeMeasures {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (t : ℝ) :
    ProbabilityTheory.IdentDistrib
      (fun ω ↦ reverseEdgeMeasures t (fun e ↦ N e ω))
      (fun ω e ↦ (N e ω).restrict (Set.Ioo 0 t)) P P := by
  have := hN.isProbabilityMeasure
  have hm_sub : Measurable (fun s : ℝ ↦ t - s) := measurable_const.sub measurable_id
  have hm_rev : ∀ e : G.edgeSet, Measurable (fun ω ↦ reverseMeasure t (N e ω)) := fun e ↦
    (((hN.isPoissonRandomMeasure e).restrict (s := Set.Ioo 0 t) measurableSet_Ioo).map
      hm_sub).measurable
  have hm_fwd : ∀ e : G.edgeSet, Measurable (fun ω ↦ (N e ω).restrict (Set.Ioo 0 t)) := fun e ↦
    ((hN.isPoissonRandomMeasure e).restrict (s := Set.Ioo 0 t) measurableSet_Ioo).measurable
  have h_id_edge : ∀ e : G.edgeSet,
      ProbabilityTheory.IdentDistrib
        (fun ω ↦ reverseMeasure t (N e ω))
        (fun ω ↦ (N e ω).restrict (Set.Ioo 0 t)) P P := by
    intro e
    have h1 := ((hN.isPoissonRandomMeasure e).restrict (s := Set.Ioo 0 t) measurableSet_Ioo).map
      hm_sub
    rw [map_sub_left_edgeIntensity_restrict_Ioo r t] at h1
    exact h1.identDistrib
      ((hN.isPoissonRandomMeasure e).restrict (s := Set.Ioo 0 t) measurableSet_Ioo)
  have h_ind_rev : ProbabilityTheory.iIndepFun (fun e ω ↦ reverseMeasure t (N e ω)) P :=
    hN.iIndepFun.comp (fun _ m ↦ reverseMeasure t m)
      (fun _ ↦ (Measure.measurable_map _ hm_sub).comp
        (measurable_restrict_set measurableSet_Ioo))
  have h_ind_fwd : ProbabilityTheory.iIndepFun (fun e ω ↦ (N e ω).restrict (Set.Ioo 0 t)) P :=
    hN.iIndepFun.comp (fun _ m ↦ m.restrict (Set.Ioo 0 t))
      (fun _ ↦ measurable_restrict_set measurableSet_Ioo)
  refine ⟨(measurable_pi_iff.mpr hm_rev).aemeasurable,
    (measurable_pi_iff.mpr hm_fwd).aemeasurable, ?_⟩
  change Measure.map (fun ω e ↦ reverseMeasure t (N e ω)) P =
    Measure.map (fun ω e ↦ (N e ω).restrict (Set.Ioo 0 t)) P
  rw [h_ind_rev.map_fun_eq_infinitePi_map hm_rev, h_ind_fwd.map_fun_eq_infinitePi_map hm_fwd]
  congrm Measure.infinitePi fun e ↦ ?_
  exact (h_id_edge e).map_eq

end Papers.arxiv_2408_06859
