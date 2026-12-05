module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Definitions for Family Planning Rules in the Talmud (`arXiv:2408.09387v1`)

This module formalizes the probabilistic model of family planning rules from Section 1 and
Section 2 of Simon Blatt, Uta Freiberg, and Vladimir Shikhman,
*Mathematics of Family Planning in Talmud* (`arXiv:2408.09387v1`):
* Independent and identically distributed child genders (`true` = boy with probability `p ∈ (0, 1)`,
  `false` = girl with probability `1 - p`) on any probability space `(Ω, m0, μ)` (`IsBirthProcess`),
  together with the canonical product space `(ℕ → Bool, canonicalBirthMeasure p)`.
* Running counts of boys `boysCount ξ m ω` (`B_m`) and girls `girlsCount ξ m ω` (`G_m`) among the
  first `m` children, and the natural filtration `birthFiltration ξ`.
* The `(n, k, p)`-family planning stopping time `familyStoppingTime ξ n k ω` (`T_{n,k}`), stopping
  as soon as at least `n` boys and `k` girls are born.
* Average family size `expectedFamilySize` (`F(n, k, p)`), average number of boys `expectedBoys`
  (`B(n, k, p)`), average number of girls `expectedGirls` (`G(n, k, p)`), gender ratio
  `genderRatio` (`r(n, k, p) = B(n, k, p) / G(n, k, p)`), and the Beit Hillel `(1, 1, p)` and
  Beit Shammai `(2, 0, p)` specializations.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2408_09387

section BirthModel

/-- Standing assumptions (A1)–(A2) for an i.i.d. sequence of child genders `ξ : ℕ → Ω → Bool`
(`true` = boy, `false` = girl) with boy birth probability `p ∈ (0, 1)` on `(Ω, m0, μ)`. -/
def IsBirthProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    (p : ℝ) (ξ : ℕ → Ω → Bool) (μ : Measure Ω) : Prop :=
  0 < p ∧ p < 1 ∧
  (∀ i : ℕ, Measurable (ξ i)) ∧
  iIndepFun ξ μ ∧
  (∀ (i : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
    μ.map (ξ i) = bernoulliMeasure true false ⟨p, hp0, hp1⟩)

lemma IsBirthProcess.pos {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) : 0 < p :=
  h.1

lemma IsBirthProcess.lt_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) : p < 1 :=
  h.2.1

lemma IsBirthProcess.measurable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) (i : ℕ) :
    Measurable (ξ i) :=
  h.2.2.1 i

lemma IsBirthProcess.iIndepFun {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) :
    iIndepFun ξ μ :=
  h.2.2.2.1

lemma IsBirthProcess.map_eq {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) (i : ℕ) :
    μ.map (ξ i) = bernoulliMeasure true false ⟨p, h.pos.le, h.lt_one.le⟩ :=
  h.2.2.2.2 i h.pos.le h.lt_one.le

lemma IsBirthProcess.isProbabilityMeasure {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) :
    IsProbabilityMeasure μ :=
  h.iIndepFun.isProbabilityMeasure

/-- The canonical infinite product measure on `ℕ → Bool` with i.i.d. `Bernoulli(p)` coordinates. -/
noncomputable def canonicalBirthMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩)

theorem canonicalBirthMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    canonicalBirthMeasure p hp0 hp1 =
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, hp0, hp1⟩) := by
  unfold canonicalBirthMeasure
  rfl

/-- The canonical coordinate birth sequence `ω ↦ ω i` on `ℕ → Bool`. -/
def canonicalBirthSeq (i : ℕ) (ω : ℕ → Bool) : Bool := ω i

@[simp]
theorem canonicalBirthSeq_apply (i : ℕ) (ω : ℕ → Bool) : canonicalBirthSeq i ω = ω i := by
  unfold canonicalBirthSeq
  rfl

instance instIsProbabilityMeasureCanonicalBirthMeasure
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (canonicalBirthMeasure p hp0 hp1) := by
  unfold canonicalBirthMeasure
  infer_instance

/-- The canonical product space `(ℕ → Bool, canonicalBirthMeasure p)` satisfies `IsBirthProcess`
for every `p ∈ (0, 1)`, witnessing non-vacuity of the standing assumptions. -/
theorem isBirthProcess_canonical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsBirthProcess p canonicalBirthSeq (canonicalBirthMeasure p hp0.le hp1.le) := by
  refine ⟨hp0, hp1, fun i ↦ measurable_pi_apply i, ?_, fun i _ _ ↦ ?_⟩
  · have h := iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩)
      (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
    exact h
  · unfold canonicalBirthMeasure canonicalBirthSeq
    exact Measure.infinitePi_map_eval _ i

/-- Any `IsBirthProcess p ξ μ` pushes forward to `canonicalBirthMeasure p` under `ω ↦ (ξ i ω)ᵢ`. -/
theorem IsBirthProcess.map_seq_eq_canonical {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ) :
    μ.map (fun ω i ↦ ξ i ω) = canonicalBirthMeasure p h.pos.le h.lt_one.le := by
  rw [h.iIndepFun.map_fun_eq_infinitePi_map h.measurable]
  unfold canonicalBirthMeasure
  exact congr_arg Measure.infinitePi (funext fun i ↦ h.map_eq i)

/-- Reindexing a birth process along an injective map `g : ℕ → ℕ` preserves `IsBirthProcess`. -/
theorem IsBirthProcess.precomp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω} (h : IsBirthProcess p ξ μ)
    {g : ℕ → ℕ} (hg : Function.Injective g) :
    IsBirthProcess p (fun j ↦ ξ (g j)) μ :=
  ⟨h.pos, h.lt_one, fun j ↦ h.measurable (g j), h.iIndepFun.precomp hg, fun j _ _ ↦ h.map_eq (g j)⟩

/-- The natural filtration generated by the first `m` births `ξ 0, ..., ξ (m - 1)`. -/
def birthFiltration {Ω : Type*} {m0 : MeasurableSpace Ω} (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) : Filtration ℕ m0 where
  seq m := ⨆ (i : ℕ) (_ : i < m), MeasurableSpace.comap (ξ i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ lt_of_lt_of_le hi hmn
  le' _ := iSup₂_le fun i _ ↦ (hξ i).comap_le

lemma birthFiltration_zero {Ω : Type*} {m0 : MeasurableSpace Ω} (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) :
    birthFiltration ξ hξ 0 = ⊥ := by
  simp [birthFiltration]

lemma measurable_birthFiltration_of_lt {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ξ : ℕ → Ω → Bool) (hξ : ∀ i, Measurable (ξ i)) {i m : ℕ} (him : i < m) :
    Measurable[birthFiltration ξ hξ m] (ξ i) := by
  refine (comap_measurable (ξ i)).mono ?_ le_rfl
  exact le_iSup₂_of_le i him le_rfl

lemma birthFiltration_le {Ω : Type*} {_m0 : MeasurableSpace Ω}
    (ξ : ℕ → Ω → Bool) (hξ : ∀ i, Measurable (ξ i)) (m : ℕ) (m' : MeasurableSpace Ω)
    (h : ∀ i < m, MeasurableSpace.comap (ξ i) inferInstance ≤ m') :
    birthFiltration ξ hξ m ≤ m' :=
  iSup₂_le h

end BirthModel

section CountsAndStoppingTime

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Number of boys `B_m(ω)` born among the first `m` children (`i < m`). -/
def boysCount (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range m).filter (fun i ↦ ξ i ω = true)).card

theorem boysCount_def (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    boysCount ξ m ω = ((Finset.range m).filter (fun i ↦ ξ i ω = true)).card := by
  unfold boysCount
  rfl

/-- Number of girls `G_m(ω)` born among the first `m` children (`i < m`). -/
def girlsCount (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range m).filter (fun i ↦ ξ i ω = false)).card

theorem girlsCount_def (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    girlsCount ξ m ω = ((Finset.range m).filter (fun i ↦ ξ i ω = false)).card := by
  unfold girlsCount
  rfl

@[simp]
lemma boysCount_zero (ξ : ℕ → Ω → Bool) (ω : Ω) : boysCount ξ 0 ω = 0 := by
  simp [boysCount]

@[simp]
lemma girlsCount_zero (ξ : ℕ → Ω → Bool) (ω : Ω) : girlsCount ξ 0 ω = 0 := by
  simp [girlsCount]

lemma boysCount_succ (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    boysCount ξ (m + 1) ω = boysCount ξ m ω + if ξ m ω = true then 1 else 0 := by
  unfold boysCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma girlsCount_succ (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    girlsCount ξ (m + 1) ω = girlsCount ξ m ω + if ξ m ω = false then 1 else 0 := by
  unfold girlsCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- Total number of children after `m` births equals `boysCount + girlsCount`. -/
theorem boysCount_add_girlsCount (ξ : ℕ → Ω → Bool) (m : ℕ) (ω : Ω) :
    boysCount ξ m ω + girlsCount ξ m ω = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [boysCount_succ, girlsCount_succ]
    cases ξ m ω <;> simp <;> omega

lemma boysCount_mono (ξ : ℕ → Ω → Bool) (ω : Ω) : Monotone (fun m ↦ boysCount ξ m ω) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [boysCount_succ]
  omega

lemma girlsCount_mono (ξ : ℕ → Ω → Bool) (ω : Ω) : Monotone (fun m ↦ girlsCount ξ m ω) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [girlsCount_succ]
  omega

lemma measurable_birthFiltration_boysCount (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (m : ℕ) :
    Measurable[birthFiltration ξ hξ m] (boysCount ξ m) := by
  induction m with
  | zero =>
    have : boysCount ξ 0 = fun _ ↦ 0 := by ext ω; simp
    rw [this]
    exact measurable_const
  | succ m ih =>
    have heq : boysCount ξ (m + 1) =
        fun ω ↦ boysCount ξ m ω + if ξ m ω = true then 1 else 0 := by
      ext ω; exact boysCount_succ ξ m ω
    rw [heq]
    refine (ih.mono ((birthFiltration ξ hξ).mono (Nat.le_succ m)) le_rfl).add ?_
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_birthFiltration_of_lt ξ hξ (Nat.lt_succ_self m))
        measurable_const)
      measurable_const measurable_const

lemma measurable_birthFiltration_girlsCount (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (m : ℕ) :
    Measurable[birthFiltration ξ hξ m] (girlsCount ξ m) := by
  have heq : girlsCount ξ m = fun ω ↦ m - boysCount ξ m ω := by
    ext ω
    have h := boysCount_add_girlsCount ξ m ω
    omega
  rw [heq]
  exact measurable_const.sub (measurable_birthFiltration_boysCount ξ hξ m)

lemma measurable_boysCount (ξ : ℕ → Ω → Bool) (hξ : ∀ i, Measurable (ξ i)) (m : ℕ) :
    Measurable (boysCount ξ m) :=
  (measurable_birthFiltration_boysCount ξ hξ m).mono ((birthFiltration ξ hξ).le m) le_rfl

lemma measurable_girlsCount (ξ : ℕ → Ω → Bool) (hξ : ∀ i, Measurable (ξ i)) (m : ℕ) :
    Measurable (girlsCount ξ m) :=
  (measurable_birthFiltration_girlsCount ξ hξ m).mono ((birthFiltration ξ hξ).le m) le_rfl

/-- The stopping time `T_{n,k}` for the family planning `(n, k, p)`-rule: the first time
`m ∈ ℕ` at which at least `n` boys and `k` girls have been born (or `⊤` if never reached). -/
noncomputable def familyStoppingTime (ξ : ℕ → Ω → Bool) (n k : ℕ) (ω : Ω) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ m₀ : ℕ, m = (m₀ : ℕ∞) ∧ n ≤ boysCount ξ m₀ ω ∧ k ≤ girlsCount ξ m₀ ω}

theorem familyStoppingTime_def (ξ : ℕ → Ω → Bool) (n k : ℕ) (ω : Ω) :
    familyStoppingTime ξ n k ω =
      sInf {m : ℕ∞ | ∃ m₀ : ℕ, m = (m₀ : ℕ∞) ∧ n ≤ boysCount ξ m₀ ω ∧ k ≤ girlsCount ξ m₀ ω} := by
  unfold familyStoppingTime
  rfl

/-- The `(n, k, p)`-rule stops at or before `m` if and only if at least `n` boys and `k` girls
have been born among the first `m` children. -/
theorem familyStoppingTime_le_coe_iff (ξ : ℕ → Ω → Bool) (n k m : ℕ) (ω : Ω) :
    familyStoppingTime ξ n k ω ≤ (m : ℕ∞) ↔
      n ≤ boysCount ξ m ω ∧ k ≤ girlsCount ξ m ω := by
  constructor
  · intro hle
    by_contra! hnot
    have hlb : ∀ x ∈ {x : ℕ∞ | ∃ m₀ : ℕ, x = (m₀ : ℕ∞) ∧
        n ≤ boysCount ξ m₀ ω ∧ k ≤ girlsCount ξ m₀ ω}, ((m + 1 : ℕ) : ℕ∞) ≤ x := by
      rintro _ ⟨m₀, rfl, hb, hg⟩
      rw [ENat.natCast_le_natCast]
      by_contra! hm₀
      have hm₀m : m₀ ≤ m := Nat.lt_succ_iff.mp hm₀
      exact absurd (hg.trans (girlsCount_mono ξ ω hm₀m))
        (Nat.not_le_of_gt (hnot (hb.trans (boysCount_mono ξ ω hm₀m))))
    have hle' : ((m + 1 : ℕ) : ℕ∞) ≤ familyStoppingTime ξ n k ω := le_sInf hlb
    have hcontra : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hle'.trans hle
    rw [ENat.natCast_le_natCast] at hcontra
    omega
  · rintro ⟨hb, hg⟩
    exact sInf_le ⟨m, rfl, hb, hg⟩

/-- `familyStoppingTime ξ n k` is a stopping time with respect to `birthFiltration ξ`. -/
theorem isStoppingTime_familyStoppingTime (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k : ℕ) :
    IsStoppingTime (birthFiltration ξ hξ) (familyStoppingTime ξ n k) := by
  intro m
  have hset : {ω | familyStoppingTime ξ n k ω ≤ (m : ℕ∞)} =
      {ω | n ≤ boysCount ξ m ω} ∩ {ω | k ≤ girlsCount ξ m ω} := by
    ext ω
    exact familyStoppingTime_le_coe_iff ξ n k m ω
  change MeasurableSet[birthFiltration ξ hξ m] {ω | familyStoppingTime ξ n k ω ≤ (m : ℕ∞)}
  rw [hset]
  exact (measurableSet_le measurable_const (measurable_birthFiltration_boysCount ξ hξ m)).inter
    (measurableSet_le measurable_const (measurable_birthFiltration_girlsCount ξ hξ m))

@[simp]
theorem familyStoppingTime_zero_zero (ξ : ℕ → Ω → Bool) (ω : Ω) :
    familyStoppingTime ξ 0 0 ω = 0 := by
  refine le_antisymm ?_ bot_le
  change familyStoppingTime ξ 0 0 ω ≤ ((0 : ℕ) : ℕ∞)
  rw [familyStoppingTime_le_coe_iff]
  simp

/-- Whenever `familyStoppingTime ξ n k ω = (m : ℕ∞)` is finite, at least `n` boys and `k` girls
have been born by time `m`. -/
theorem boysCount_and_girlsCount_of_familyStoppingTime_eq_coe
    {ξ : ℕ → Ω → Bool} {n k m : ℕ} {ω : Ω}
    (h : familyStoppingTime ξ n k ω = (m : ℕ∞)) :
    n ≤ boysCount ξ m ω ∧ k ≤ girlsCount ξ m ω :=
  (familyStoppingTime_le_coe_iff ξ n k m ω).mp h.le

/-- Exact characterization of the event `{familyStoppingTime ξ n k = ℓ + 1}`:
either the `(ℓ + 1)`-st child is a boy completing `n` boys (with `ℓ + 1 - n ≥ k` girls), or the
`(ℓ + 1)`-st child is a girl completing `k` girls (with `ℓ + 1 - k ≥ n` boys). -/
theorem familyStoppingTime_eq_succ_iff
    {ξ : ℕ → Ω → Bool} {n k ℓ : ℕ} (ω : Ω) :
    familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞) ↔
      (1 ≤ n ∧ ξ ℓ ω = true ∧ boysCount ξ ℓ ω = n - 1 ∧ k ≤ girlsCount ξ ℓ ω) ∨
      (1 ≤ k ∧ ξ ℓ ω = false ∧ girlsCount ξ ℓ ω = k - 1 ∧ n ≤ boysCount ξ ℓ ω) := by
  rw [eq_iff_le_not_lt]
  have hlt : familyStoppingTime ξ n k ω < ((ℓ + 1 : ℕ) : ℕ∞) ↔
      familyStoppingTime ξ n k ω ≤ (ℓ : ℕ∞) := by
    cases familyStoppingTime ξ n k ω with
    | top => simp
    | coe m =>
      rw [ENat.natCast_lt_natCast, ENat.natCast_le_natCast]
      omega
  rw [hlt, familyStoppingTime_le_coe_iff, familyStoppingTime_le_coe_iff]
  constructor
  · rintro ⟨⟨hb1, hg1⟩, hnot⟩
    rw [boysCount_succ] at hb1
    rw [girlsCount_succ] at hg1
    cases hξℓ : ξ ℓ ω
    · simp only [hξℓ, Bool.false_eq_true, ↓reduceIte, add_zero] at hb1
      simp only [hξℓ, ↓reduceIte] at hg1
      have hglt : girlsCount ξ ℓ ω < k := by
        by_contra! hge
        exact hnot ⟨hb1, hge⟩
      right
      refine ⟨by omega, rfl, by omega, hb1⟩
    · simp only [hξℓ, ↓reduceIte] at hb1
      simp only [hξℓ, Bool.true_eq_false, ↓reduceIte, add_zero] at hg1
      have hblt : boysCount ξ ℓ ω < n := by
        by_contra! hge
        exact hnot ⟨hge, hg1⟩
      left
      refine ⟨by omega, rfl, by omega, hg1⟩
  · rintro (⟨hn, hξℓ, hb, hg⟩ | ⟨hk, hξℓ, hg, hb⟩)
    · rw [boysCount_succ, girlsCount_succ, hξℓ]
      simp only [↓reduceIte, Bool.true_eq_false, add_zero]
      refine ⟨⟨by omega, hg⟩, ?_⟩
      rintro ⟨hb', _⟩
      omega
    · rw [boysCount_succ, girlsCount_succ, hξℓ]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
      refine ⟨⟨hb, by omega⟩, ?_⟩
      rintro ⟨_, hg'⟩
      omega

end CountsAndStoppingTime

section ExpectationsAndSpecialRules

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Average family size `F(n, k, p) = 𝔼[T_{n,k}]` under the `(n, k, p)`-rule. -/
noncomputable def expectedFamilySize (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) : ℝ :=
  ∫ ω, ((familyStoppingTime ξ n k ω).toNat : ℝ) ∂μ

theorem expectedFamilySize_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) :
    expectedFamilySize μ ξ n k = ∫ ω, ((familyStoppingTime ξ n k ω).toNat : ℝ) ∂μ := by
  unfold expectedFamilySize
  rfl

/-- Average number of boys `B(n, k, p) = 𝔼[B_{T_{n,k}}]` under the `(n, k, p)`-rule. -/
noncomputable def expectedBoys (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) : ℝ :=
  ∫ ω, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ

theorem expectedBoys_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) :
    expectedBoys μ ξ n k = ∫ ω, (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ := by
  unfold expectedBoys
  rfl

/-- Average number of girls `G(n, k, p) = 𝔼[G_{T_{n,k}}]` under the `(n, k, p)`-rule. -/
noncomputable def expectedGirls (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) : ℝ :=
  ∫ ω, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ

theorem expectedGirls_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) :
    expectedGirls μ ξ n k = ∫ ω, (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ) ∂μ := by
  unfold expectedGirls
  rfl

/-- Gender ratio `r(n, k, p) = B(n, k, p) / G(n, k, p)` under the `(n, k, p)`-rule. -/
noncomputable def genderRatio (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) : ℝ :=
  expectedBoys μ ξ n k / expectedGirls μ ξ n k

theorem genderRatio_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) (n k : ℕ) :
    genderRatio μ ξ n k = expectedBoys μ ξ n k / expectedGirls μ ξ n k := by
  unfold genderRatio
  rfl

/-- Beit Hillel `(1, 1, p)` average family size `F_H(p) = F(1, 1, p)`. -/
noncomputable def hillelFamilySize (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedFamilySize μ ξ 1 1

theorem hillelFamilySize_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    hillelFamilySize μ ξ = expectedFamilySize μ ξ 1 1 := by
  unfold hillelFamilySize
  rfl

/-- Beit Shammai `(2, 0, p)` average family size `F_S(p) = F(2, 0, p)`. -/
noncomputable def shammaiFamilySize (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedFamilySize μ ξ 2 0

theorem shammaiFamilySize_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    shammaiFamilySize μ ξ = expectedFamilySize μ ξ 2 0 := by
  unfold shammaiFamilySize
  rfl

/-- Beit Hillel `(1, 1, p)` average number of girls `G_H(p) = G(1, 1, p)`. -/
noncomputable def hillelGirls (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedGirls μ ξ 1 1

theorem hillelGirls_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    hillelGirls μ ξ = expectedGirls μ ξ 1 1 := by
  unfold hillelGirls
  rfl

/-- Beit Shammai `(2, 0, p)` average number of girls `G_S(p) = G(2, 0, p)`. -/
noncomputable def shammaiGirls (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedGirls μ ξ 2 0

theorem shammaiGirls_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    shammaiGirls μ ξ = expectedGirls μ ξ 2 0 := by
  unfold shammaiGirls
  rfl

/-- Beit Hillel `(1, 1, p)` average number of boys `B_H(p) = B(1, 1, p)`. -/
noncomputable def hillelBoys (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedBoys μ ξ 1 1

theorem hillelBoys_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    hillelBoys μ ξ = expectedBoys μ ξ 1 1 := by
  unfold hillelBoys
  rfl

/-- Beit Shammai `(2, 0, p)` average number of boys `B_S(p) = B(2, 0, p)`. -/
noncomputable def shammaiBoys (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  expectedBoys μ ξ 2 0

theorem shammaiBoys_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    shammaiBoys μ ξ = expectedBoys μ ξ 2 0 := by
  unfold shammaiBoys
  rfl

/-- Beit Hillel `(1, 1, p)` gender ratio `r_H(p) = B_H(p) / G_H(p)`. -/
noncomputable def hillelGenderRatio (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  hillelBoys μ ξ / hillelGirls μ ξ

theorem hillelGenderRatio_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    hillelGenderRatio μ ξ = hillelBoys μ ξ / hillelGirls μ ξ := by
  unfold hillelGenderRatio
  rfl

/-- Beit Shammai `(2, 0, p)` gender ratio `r_S(p) = B_S(p) / G_S(p)`. -/
noncomputable def shammaiGenderRatio (μ : Measure Ω) (ξ : ℕ → Ω → Bool) : ℝ :=
  shammaiBoys μ ξ / shammaiGirls μ ξ

theorem shammaiGenderRatio_def (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    shammaiGenderRatio μ ξ = shammaiBoys μ ξ / shammaiGirls μ ξ := by
  unfold shammaiGenderRatio
  rfl

theorem genderRatio_one_one_eq_hillel (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    genderRatio μ ξ 1 1 = hillelGenderRatio μ ξ := by
  unfold genderRatio hillelGenderRatio hillelBoys hillelGirls
  rfl

theorem genderRatio_two_zero_eq_shammai (μ : Measure Ω) (ξ : ℕ → Ω → Bool) :
    genderRatio μ ξ 2 0 = shammaiGenderRatio μ ξ := by
  unfold genderRatio shammaiGenderRatio shammaiBoys shammaiGirls
  rfl

/-- Average family size equals average boys plus average girls whenever `B_{T_{n,k}}` and
`G_{T_{n,k}}` are integrable. -/
theorem expectedFamilySize_eq_expectedBoys_add_expectedGirls
    {μ : Measure Ω} {ξ : ℕ → Ω → Bool} {n k : ℕ}
    (hb : Integrable (fun ω ↦ (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ)) μ)
    (hg : Integrable (fun ω ↦ (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ)) μ) :
    expectedFamilySize μ ξ n k = expectedBoys μ ξ n k + expectedGirls μ ξ n k := by
  unfold expectedFamilySize expectedBoys expectedGirls
  rw [← integral_add hb hg]
  congr 1 with ω
  exact_mod_cast (boysCount_add_girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω).symm

/-- Measurability of the `(n, k)`-rule stopping time as a `ℝ≥0∞`-valued random variable. -/
lemma measurable_familyStoppingTime_toENNReal (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k : ℕ) :
    Measurable (fun ω ↦ (familyStoppingTime ξ n k ω : ℝ≥0∞)) :=
  measurable_toENNReal_stoppingTime (isStoppingTime_familyStoppingTime ξ hξ n k)

/-- Measurability of `(familyStoppingTime ξ n k ω).toNat`. -/
lemma measurable_familyStoppingTime_toNat (ξ : ℕ → Ω → Bool)
    (hξ : ∀ i, Measurable (ξ i)) (n k : ℕ) :
    Measurable (fun ω ↦ (familyStoppingTime ξ n k ω).toNat) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : (fun ω ↦ (familyStoppingTime ξ n k ω).toNat) ⁻¹' {m} =
      if m = 0 then
        {ω | familyStoppingTime ξ n k ω = 0} ∪ {ω | familyStoppingTime ξ n k ω = ⊤}
      else {ω | familyStoppingTime ξ n k ω = (m : ℕ∞)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    cases hτ : familyStoppingTime ξ n k ω with
    | top =>
      by_cases hm : m = 0 <;> simp [hτ, hm, eq_comm]
    | coe r =>
      by_cases hm : m = 0
      · subst hm; simp [hτ, eq_comm]
      · simp [hτ, hm, eq_comm]
  rw [hpre]
  split_ifs
  · exact ((birthFiltration ξ hξ).le 0 _
        ((isStoppingTime_familyStoppingTime ξ hξ n k).measurableSet_eq_of_countable 0)).union
      (by
        have htop : {ω | familyStoppingTime ξ n k ω = ⊤} =
            (⋃ r : ℕ, {ω | familyStoppingTime ξ n k ω ≤ (r : ℕ∞)})ᶜ := by
          ext ω; simp [ENat.eq_top_iff_forall_gt]
        rw [htop]
        exact (MeasurableSet.iUnion fun r ↦
          (birthFiltration ξ hξ).le r _ (isStoppingTime_familyStoppingTime ξ hξ n k r)).compl)
  · exact (birthFiltration ξ hξ).le m _
      ((isStoppingTime_familyStoppingTime ξ hξ n k).measurableSet_eq_of_countable m)

end ExpectationsAndSpecialRules

end Papers.arxiv_2408_09387
