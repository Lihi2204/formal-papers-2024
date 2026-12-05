module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2402_18323.PathActions

/-!
# Environments, Sensory Signals, and History Information States

This module formalizes pointwise Borel-measurable sensory signals $\mathcal{Y}$, sensorimotor
structures $(h, p)$ on pointed Polish state spaces $(X, x_0)$, initialized and full environments
$E = (X, x_0, h, p)$, induced trajectories $\bar x_{\bar u} = \bar p(\bar u)$, induced sensory
histories $\bar y^E_{\bar u} = \bar h(\bar p(\bar u))$, and history information spaces
$\mathcal{I} = \mathcal{U} \times \mathcal{Y}$ and $\mathcal{I}^E \subseteq \mathcal{I}$ under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2402.18323».SensorySignal`: pointwise Borel-measurable finite-duration sensory
  signals $\bar y : [0, T) \to Y$, with `empty`, `const`, `take`, `drop`, and `ofCompContinuous`.
- `Papers.«arxiv-2402.18323».SensorimotorStructure`: a Borel sensor map $h : X \to Y$ together
  with an initialized path action $p : (\mathcal{U}, \varnothing) \to (X, x_0)$.
- `Papers.«arxiv-2402.18323».Environment`, `Papers.«arxiv-2402.18323».FullEnvironment`:
  environments $E = (X, x_0, h, p)$ over a Polish configuration space $X$ with initialized or full
  path action $p$, and conversion `FullEnvironment.toEnvironment`.
- `Papers.«arxiv-2402.18323».Environment.trajectory`,
  `Papers.«arxiv-2402.18323».Environment.inducedSensoryMap`,
  `Papers.«arxiv-2402.18323».Environment.sensory`: induced trajectories $\bar x_{\bar u}$, induced
  sensory map $\bar h : \mathcal{X} \to \mathcal{Y}$, and sensory signals
  $\bar y^E_{\bar u} = \bar h(\bar p(\bar u))$.
- `Papers.«arxiv-2402.18323».HistoryInfoState`,
  `Papers.«arxiv-2402.18323».Environment.historySet`: history information space
  $\mathcal{I} = \mathcal{U} \times \mathcal{Y}$ and realizable histories $\mathcal{I}^E$.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`):
  - Definition `\label{def:Environment}` (lines 1106–1115): `SensorimotorStructure`, `Environment`,
    `FullEnvironment`.
  - Section `\label{ssec:Life-paths}`, Equations `\label{eq:defofx_baru}`, `\label{eq:DefOfysubu}`,
    `\label{eq:defofbarh}`, and `\label{eq:ybar_in_terms_of_barhbarp}` (lines 1130–1163):
    `SensorySignal`, `SensorySignal.ofCompContinuous`, `Environment.trajectory`,
    `Environment.inducedSensoryMap`, `Environment.sensory`,
    `Environment.sensory_eq_induced_trajectory`.
  - Section `\label{ssec:ContHIS}` & Definition `\label{def:IIsupE}` (lines 1172–1186):
    `HistoryInfoState`, `Environment.historySet`.

-/

public section

open Filter Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2402_18323

/-! ### Pointwise Borel-measurable sensory signals $\mathcal{Y}$ -/

/-- A pointwise Borel-measurable finite-duration sensory signal $\bar y : [0, T) \to Y$ of
duration $T \in \mathbb{R}_{\ge 0}$, representing an element of $\mathcal{Y}$. Unlike control
signals in $\mathcal{U}_M$, elements of $\mathcal{Y}$ are pointwise functions rather than
Lebesgue-almost-everywhere equivalence classes. -/
@[ext]
structure SensorySignal (Y : Type*) [MeasurableSpace Y] where
  /-- Duration $|\bar y| \in \mathbb{R}_{\ge 0}$ of the sensory signal. -/
  duration : ℝ≥0
  /-- Underlying function on $[0, |\bar y|)$. -/
  toFun : Set.Ico (0 : ℝ) duration → Y
  /-- Pointwise measurability of $\bar y$ on $[0, |\bar y|)$. -/
  measurable_toFun : Measurable toFun

namespace SensorySignal

variable {Y : Type*} [MeasurableSpace Y]

/-- Forget measurability to view a `SensorySignal Y` as a `RawSignal Y`. -/
def toRawSignal (y : SensorySignal Y) : RawSignal Y where
  duration := y.duration
  toFun := y.toFun

@[simp]
theorem duration_toRawSignal (y : SensorySignal Y) : y.toRawSignal.duration = y.duration := by
  rfl

theorem toRawSignal_injective :
    Function.Injective (toRawSignal : SensorySignal Y → RawSignal Y) := by
  rintro ⟨T₁, f₁, hf₁⟩ ⟨T₂, f₂, hf₂⟩ h
  cases h
  rfl

/-- Construct a `SensorySignal Y` from a `RawSignal Y` together with a measurability proof. -/
def ofRawSignal (u : RawSignal Y) (hu : Measurable u.toFun) : SensorySignal Y where
  duration := u.duration
  toFun := u.toFun
  measurable_toFun := hu

@[simp]
theorem toRawSignal_ofRawSignal (u : RawSignal Y) (hu : Measurable u.toFun) :
    (ofRawSignal u hu).toRawSignal = u := by
  rfl

@[simp]
theorem duration_ofRawSignal (u : RawSignal Y) (hu : Measurable u.toFun) :
    (ofRawSignal u hu).duration = u.duration := by
  rfl

/-- Evaluate a sensory signal $\bar y$ at time $t \in [0, |\bar y|)$. -/
def atTime (y : SensorySignal Y) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < y.duration) : Y :=
  y.toFun ⟨t, Set.mem_Ico.2 ⟨ht0, ht⟩⟩

theorem atTime_eq_toFun (y : SensorySignal Y) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < y.duration) :
    y.atTime t ht0 ht = y.toFun ⟨t, Set.mem_Ico.2 ⟨ht0, ht⟩⟩ := by
  rfl

theorem toRawSignal_atTime (y : SensorySignal Y) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < y.duration) :
    y.toRawSignal.atTime t ht0
        (ht.trans_eq (congrArg NNReal.toReal (duration_toRawSignal y).symm)) =
      y.atTime t ht0 ht := by
  rw [RawSignal.atTime_eq_toFun, atTime_eq_toFun]
  rfl

theorem atTime_congr {y₁ y₂ : SensorySignal Y} (h : y₁ = y₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < y₁.duration) (ht2 : t < y₂.duration) :
    y₁.atTime t ht0 ht1 = y₂.atTime t ht0 ht2 := by
  subst h
  rfl

theorem atTime_time_congr (y : SensorySignal Y) {t₁ t₂ : ℝ} (ht : t₁ = t₂)
    (ht10 : 0 ≤ t₁) (ht1 : t₁ < y.duration) (ht20 : 0 ≤ t₂) (ht2 : t₂ < y.duration) :
    y.atTime t₁ ht10 ht1 = y.atTime t₂ ht20 ht2 := by
  subst ht
  rfl

/-- Two sensory signals are equal iff their durations agree and they agree pointwise on
$[0, |\bar y_1|)$. -/
theorem ext_iff_forall {y₁ y₂ : SensorySignal Y} :
    y₁ = y₂ ↔ ∃ hd : y₁.duration = y₂.duration,
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < y₁.duration),
        y₁.atTime t ht0 ht1 =
          y₂.atTime t ht0 (ht1.trans_eq (congrArg NNReal.toReal hd)) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ _ ↦ rfl⟩
  · rintro ⟨hd, h⟩
    rcases y₁ with ⟨T₁, f₁, hf₁⟩
    rcases y₂ with ⟨T₂, f₂, hf₂⟩
    dsimp only at hd
    subst hd
    congr 1
    ext ⟨t, ht⟩
    exact h t (Set.mem_Ico.1 ht).1 (Set.mem_Ico.1 ht).2

/-- The empty sensory signal $\varnothing$ of duration $0$. -/
def empty : SensorySignal Y where
  duration := 0
  toFun t := False.elim (not_lt.2 (Set.mem_Ico.1 t.2).1 (Set.mem_Ico.1 t.2).2)
  measurable_toFun s _ := by
    convert MeasurableSet.empty
    ext ⟨t, ht⟩
    exact absurd ht.2 (not_lt.2 (by simpa using ht.1))

@[simp]
theorem duration_empty : (empty : SensorySignal Y).duration = 0 := by
  rfl

/-- Any sensory signal of duration $0$ equals `empty`. -/
theorem eq_empty_of_duration_eq_zero {y : SensorySignal Y} (h : y.duration = 0) : y = empty := by
  refine ext_iff_forall.2 ⟨h, fun t ht0 ht1 ↦ ?_⟩
  exfalso
  have ht1' : t < 0 := ht1.trans_eq (by simp [h])
  exact not_lt.2 ht0 ht1'

@[simp]
theorem duration_eq_zero_iff {y : SensorySignal Y} : y.duration = 0 ↔ y = empty :=
  ⟨eq_empty_of_duration_eq_zero, fun h ↦ h ▸ duration_empty⟩

/-- Constant sensory signal on $[0, T)$ taking value `y₀`. -/
def const (y₀ : Y) (T : ℝ≥0) : SensorySignal Y where
  duration := T
  toFun _ := y₀
  measurable_toFun := measurable_const

@[simp]
theorem duration_const (y₀ : Y) (T : ℝ≥0) : (const y₀ T).duration = T := by
  rfl

@[simp]
theorem const_atTime (y₀ : Y) (T : ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (const y₀ T).duration) :
    (const y₀ T).atTime t ht0 ht = y₀ := by
  rfl

@[simp]
theorem const_zero (y₀ : Y) : const y₀ 0 = empty :=
  eq_empty_of_duration_eq_zero (duration_const y₀ 0)

/-- Initial restriction $\bar y_{< t} = \bar y \!\restriction\! [0, t)$ of duration
$\min(t, |\bar y|)$. -/
def take (y : SensorySignal Y) (t : ℝ≥0) : SensorySignal Y where
  duration := min t y.duration
  toFun s := y.toFun ⟨s.1, Set.mem_Ico.2 ⟨(Set.mem_Ico.1 s.2).1,
    lt_of_lt_of_le (Set.mem_Ico.1 s.2).2 (NNReal.coe_le_coe.2 (min_le_right _ _))⟩⟩
  measurable_toFun :=
    y.measurable_toFun.comp (Continuous.measurable (Continuous.subtype_mk continuous_subtype_val _))

@[simp]
theorem duration_take (y : SensorySignal Y) (t : ℝ≥0) :
    (y.take t).duration = min t y.duration := by
  rfl

theorem take_atTime (y : SensorySignal Y) (t : ℝ≥0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < (y.take t).duration) (hsy : s < y.duration) :
    (y.take t).atTime s hs0 hs = y.atTime s hs0 hsy := by
  rfl

@[simp]
theorem take_zero (y : SensorySignal Y) : y.take 0 = empty :=
  eq_empty_of_duration_eq_zero (by simp)

@[simp]
theorem empty_take (t : ℝ≥0) : (empty : SensorySignal Y).take t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

theorem take_of_ge {y : SensorySignal Y} {t : ℝ≥0} (ht : y.duration ≤ t) : y.take t = y := by
  have hd : (y.take t).duration = y.duration := by simp [min_eq_right ht]
  refine ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  exact take_atTime y t hs0 hs1 (hs1.trans_eq (congrArg NNReal.toReal hd))

@[simp]
theorem take_duration (y : SensorySignal Y) : y.take y.duration = y :=
  take_of_ge le_rfl

@[simp]
theorem take_take (y : SensorySignal Y) (s t : ℝ≥0) :
    (y.take s).take t = y.take (min t s) := by
  have hd : ((y.take s).take t).duration = (y.take (min t s)).duration := by simp [min_assoc]
  refine ext_iff_forall.2 ⟨hd, fun r hr0 hr1 ↦ ?_⟩
  have hrs : r < (y.take s).duration := by
    have hr_min : r < ((min t (min s y.duration) : ℝ≥0) : ℝ) := by simpa using hr1
    exact lt_of_lt_of_le hr_min (NNReal.coe_le_coe.2 (min_le_right _ _))
  have hry : r < y.duration := by
    have hrs' : r < ((min s y.duration : ℝ≥0) : ℝ) := by simpa using hrs
    exact lt_of_lt_of_le hrs' (NNReal.coe_le_coe.2 (min_le_right _ _))
  rw [take_atTime (y.take s) t hr0 hr1 hrs, take_atTime y s hr0 hrs hry,
    take_atTime y (min t s) hr0 (hr1.trans_eq (congrArg NNReal.toReal hd)) hry]

/-- Final segment $\bar y_{\ge t}$ of duration $|\bar y| - t$ (truncated in $\mathbb{R}_{\ge 0}$),
mapping $s \in [0, |\bar y| - t)$ to $\bar y(t + s)$. -/
def drop (y : SensorySignal Y) (t : ℝ≥0) : SensorySignal Y where
  duration := y.duration - t
  toFun s := y.toFun ⟨(t : ℝ) + s.1, Set.mem_Ico.2 ⟨add_nonneg (NNReal.coe_nonneg t)
      (Set.mem_Ico.1 s.2).1, by
    have hs_lt : s.1 < ((y.duration - t : ℝ≥0) : ℝ) := (Set.mem_Ico.1 s.2).2
    have hpos : t < y.duration := by
      by_contra hnot
      have hzero : y.duration - t = 0 := tsub_eq_zero_of_le (not_lt.1 hnot)
      have hs0 : 0 ≤ s.1 := (Set.mem_Ico.1 s.2).1
      have : s.1 < 0 := by simpa [hzero] using hs_lt
      linarith
    have hsub : ((y.duration - t : ℝ≥0) : ℝ) = (y.duration : ℝ) - t := NNReal.coe_sub hpos.le
    linarith⟩⟩
  measurable_toFun := y.measurable_toFun.comp (Continuous.measurable
    (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _))

@[simp]
theorem duration_drop (y : SensorySignal Y) (t : ℝ≥0) :
    (y.drop t).duration = y.duration - t := by
  rfl

theorem drop_atTime (y : SensorySignal Y) (t : ℝ≥0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < (y.drop t).duration) (hadd : (t : ℝ) + s < y.duration) :
    (y.drop t).atTime s hs0 hs =
      y.atTime ((t : ℝ) + s) (add_nonneg (NNReal.coe_nonneg t) hs0) hadd := by
  rfl

@[simp]
theorem drop_zero (y : SensorySignal Y) : y.drop 0 = y := by
  have hd : (y.drop 0).duration = y.duration := by simp
  refine ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  have hsy : s < y.duration := hs1.trans_eq (congrArg NNReal.toReal hd)
  have hadd : ((0 : ℝ≥0) : ℝ) + s < y.duration := by simpa using hsy
  rw [drop_atTime y 0 hs0 hs1 hadd]
  exact atTime_time_congr y (by simp) _ _ _ _

@[simp]
theorem empty_drop (t : ℝ≥0) : (empty : SensorySignal Y).drop t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

theorem drop_of_ge {y : SensorySignal Y} {t : ℝ≥0} (ht : y.duration ≤ t) : y.drop t = empty :=
  eq_empty_of_duration_eq_zero (by simp [tsub_eq_zero_of_le ht])

@[simp]
theorem drop_duration (y : SensorySignal Y) : y.drop y.duration = empty :=
  drop_of_ge le_rfl

/-- Compose a Borel-measurable map `h : X → Y` with a continuous trajectory `γ : Trajectory X`
restricted to `[0, γ.duration)`, producing a `SensorySignal Y`. -/
def ofCompContinuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (h : X → Y) (hh : Measurable h) (γ : Trajectory X) : SensorySignal Y where
  duration := γ.duration
  toFun t := h (γ.toFun ⟨t.1, (Set.mem_Ico.1 t.2).1, (Set.mem_Ico.1 t.2).2.le⟩)
  measurable_toFun := hh.comp (Continuous.measurable
    (γ.continuous_toFun.comp (Continuous.subtype_mk continuous_subtype_val _)))

@[simp]
theorem duration_ofCompContinuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : X → Y) (hh : Measurable h) (γ : Trajectory X) :
    (ofCompContinuous h hh γ).duration = γ.duration := by
  rfl

@[simp]
theorem ofCompContinuous_atTime {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : X → Y) (hh : Measurable h) (γ : Trajectory X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (ofCompContinuous h hh γ).duration) :
    (ofCompContinuous h hh γ).atTime t ht0 ht = h (γ.eval (Real.toNNReal t)) := by
  have ht' : t < γ.duration :=
    ht.trans_eq (congrArg NNReal.toReal (duration_ofCompContinuous h hh γ))
  have hle : Real.toNNReal t ≤ γ.duration := Real.toNNReal_le_iff_le_coe.2 ht'.le
  rw [atTime_eq_toFun]
  dsimp only [ofCompContinuous]
  rw [γ.eval_of_le hle]
  congr 2
  ext
  exact (Real.coe_toNNReal t ht0).symm

theorem ofCompContinuous_atTime_toFun {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (h : X → Y) (hh : Measurable h) (γ : Trajectory X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (ofCompContinuous h hh γ).duration) :
    (ofCompContinuous h hh γ).atTime t ht0 ht =
      h (γ.toFun ⟨t, ht0, (ht.trans_eq (congrArg NNReal.toReal
        (duration_ofCompContinuous h hh γ))).le⟩) := by
  rfl

end SensorySignal

/-! ### Sensorimotor structures and environments -/

/-- A sensorimotor structure $(h, p)$ on a pointed configuration space $(X, x_0)$, consisting of
a Borel sensor mapping $h : X \to Y$ and an initialized path action
$p : (\mathcal{U}, \varnothing) \to (X, x_0)$. -/
@[ext]
structure SensorimotorStructure (𝒰 X Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y] (x₀ : X) where
  /-- Borel sensor mapping $h : X \to Y$. -/
  h : X → Y
  /-- Measurability of $h$ with respect to the measurable space on $X$. -/
  measurable_h : Measurable h
  /-- Initialized path action $p : (\mathcal{U}, \varnothing) \to (X, x_0)$. -/
  p : InitPathAction 𝒰 X x₀

section EnvironmentStructures

universe uX

/-- An environment $E = (X, x_0, h, p)$ with Polish state space $X$, initial state $x_0 \in X$,
Borel sensor mapping $h : X \to Y$, and initialized path action $p : \mathcal{U} \to (X, x_0)$. -/
structure Environment (𝒰 : Type*) (Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] where
  /-- State space $X$ of the environment. -/
  X : Type uX
  /-- Topological space structure on $X$. -/
  [instTop : TopologicalSpace X]
  /-- Polish space hypothesis on $X$. -/
  [instPolish : PolishSpace X]
  /-- Measurable space structure on $X$. -/
  [instMeas : MeasurableSpace X]
  /-- Borel compatibility of the measurable structure on $X$. -/
  [instBorel : BorelSpace X]
  /-- Initial position $x_0 \in X$. -/
  x₀ : X
  /-- Borel sensor mapping $h : X \to Y$. -/
  h : X → Y
  /-- Measurability of the sensor mapping $h$. -/
  measurable_h : Measurable h
  /-- Initialized path action $p : (\mathcal{U}, \varnothing) \to (X, x_0)$. -/
  p : InitPathAction 𝒰 X x₀

/-- A full environment $E = (X, x_0, h, p)$ equipped with an uninitialized path action
$p : \mathcal{U} \times X \to X$ together with an initial state $x_0 \in X$. -/
structure FullEnvironment (𝒰 : Type*) (Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] where
  /-- State space $X$ of the environment. -/
  X : Type uX
  /-- Topological space structure on $X$. -/
  [instTop : TopologicalSpace X]
  /-- Polish space hypothesis on $X$. -/
  [instPolish : PolishSpace X]
  /-- Measurable space structure on $X$. -/
  [instMeas : MeasurableSpace X]
  /-- Borel compatibility of the measurable structure on $X$. -/
  [instBorel : BorelSpace X]
  /-- Initial position $x_0 \in X$. -/
  x₀ : X
  /-- Borel sensor mapping $h : X \to Y$. -/
  h : X → Y
  /-- Measurability of the sensor mapping $h$. -/
  measurable_h : Measurable h
  /-- Full path action $p : \mathcal{U} \times X \to X$. -/
  p : PathAction 𝒰 X

end EnvironmentStructures

namespace Environment

section

variable {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Topological space instance on the state space `E.X` of an `Environment`. -/
instance instTopologicalSpace (E : Environment 𝒰 Y) : TopologicalSpace E.X :=
  E.instTop

/-- Polish space instance on the state space `E.X` of an `Environment`. -/
instance instPolishSpace (E : Environment 𝒰 Y) : PolishSpace E.X :=
  E.instPolish

/-- Measurable space instance on the state space `E.X` of an `Environment`. -/
instance instMeasurableSpace (E : Environment 𝒰 Y) : MeasurableSpace E.X :=
  E.instMeas

/-- Borel space instance on the state space `E.X` of an `Environment`. -/
instance instBorelSpace (E : Environment 𝒰 Y) : BorelSpace E.X :=
  E.instBorel

/-- Construct an `Environment` from a pointed Polish space `(X, x₀)` and a
`SensorimotorStructure` on `(X, x₀)`. -/
@[expose]
def ofStructure {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) (S : SensorimotorStructure 𝒰 X Y x₀) : Environment 𝒰 Y where
  X := X
  x₀ := x₀
  h := S.h
  measurable_h := S.measurable_h
  p := S.p

/-- Extract the underlying `SensorimotorStructure` `(E.h, E.p)` on `(E.X, E.x₀)`. -/
def sensorimotor (E : Environment 𝒰 Y) : SensorimotorStructure 𝒰 E.X Y E.x₀ where
  h := E.h
  measurable_h := E.measurable_h
  p := E.p

@[simp]
theorem sensorimotor_h (E : Environment 𝒰 Y) : E.sensorimotor.h = E.h := by
  rfl

@[simp]
theorem sensorimotor_p (E : Environment 𝒰 Y) : E.sensorimotor.p = E.p := by
  rfl

/-! ### Induced trajectories, sensory maps, and history information spaces -/

/-- Induced state trajectory $\bar x_{\bar u} = \bar p(\bar u) \in \mathcal{X}$ generated by a
control signal $\bar u \in \mathcal{U}$ in environment $E$. -/
def trajectory (E : Environment 𝒰 Y) (u : 𝒰) : Trajectory E.X :=
  E.p.trajectoryMap u

theorem trajectory_def (E : Environment 𝒰 Y) (u : 𝒰) :
    E.trajectory u = E.p.trajectoryMap u := by
  rfl

@[simp]
theorem duration_trajectory (E : Environment 𝒰 Y) (u : 𝒰) :
    (E.trajectory u).duration = ControlSpace.duration u :=
  E.p.duration_trajectoryMap u

@[simp]
theorem trajectory_eval (E : Environment 𝒰 Y) (u : 𝒰) (t : ℝ≥0) :
    (E.trajectory u).eval t = E.p (ControlSpace.take u t) :=
  E.p.trajectoryMap_eval u t

@[simp]
theorem trajectory_source (E : Environment 𝒰 Y) (u : 𝒰) :
    (E.trajectory u).source = E.x₀ :=
  E.p.trajectoryMap_source u

@[simp]
theorem trajectory_target (E : Environment 𝒰 Y) (u : 𝒰) :
    (E.trajectory u).target = E.p u :=
  E.p.trajectoryMap_target u

/-- Induced sensory trajectory map $\bar h : \mathcal{X} \to \mathcal{Y}$, sending a continuous
trajectory $\bar x : [0, T] \to X$ to $t \mapsto h(\bar x(t))$ on $[0, T)$. -/
def inducedSensoryMap (E : Environment 𝒰 Y) : Trajectory E.X → SensorySignal Y :=
  SensorySignal.ofCompContinuous E.h E.measurable_h

theorem inducedSensoryMap_def (E : Environment 𝒰 Y) (γ : Trajectory E.X) :
    E.inducedSensoryMap γ = SensorySignal.ofCompContinuous E.h E.measurable_h γ := by
  rfl

@[simp]
theorem duration_inducedSensoryMap (E : Environment 𝒰 Y) (γ : Trajectory E.X) :
    (E.inducedSensoryMap γ).duration = γ.duration :=
  SensorySignal.duration_ofCompContinuous E.h E.measurable_h γ

@[simp]
theorem inducedSensoryMap_atTime (E : Environment 𝒰 Y) (γ : Trajectory E.X)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (E.inducedSensoryMap γ).duration) :
    (E.inducedSensoryMap γ).atTime t ht0 ht = E.h (γ.eval (Real.toNNReal t)) :=
  SensorySignal.ofCompContinuous_atTime E.h E.measurable_h γ ht0 ht

/-- Sensory history $\bar y^E_{\bar u} = \bar h(\bar p(\bar u)) \in \mathcal{Y}$ produced in
environment $E$ under control signal $\bar u \in \mathcal{U}$. -/
def sensory (E : Environment 𝒰 Y) (u : 𝒰) : SensorySignal Y :=
  E.inducedSensoryMap (E.trajectory u)

theorem sensory_eq_induced_trajectory (E : Environment 𝒰 Y) (u : 𝒰) :
    E.sensory u = E.inducedSensoryMap (E.trajectory u) := by
  rfl

@[simp]
theorem duration_sensory (E : Environment 𝒰 Y) (u : 𝒰) :
    (E.sensory u).duration = ControlSpace.duration u := by
  rw [sensory_eq_induced_trajectory, duration_inducedSensoryMap, duration_trajectory]

@[simp]
theorem sensory_atTime (E : Environment 𝒰 Y) (u : 𝒰) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (E.sensory u).duration) :
    (E.sensory u).atTime t ht0 ht = E.h (E.p (ControlSpace.take u (Real.toNNReal t))) := by
  have ht' : t < (E.inducedSensoryMap (E.trajectory u)).duration :=
    ht.trans_eq (congrArg NNReal.toReal (congrArg SensorySignal.duration
      (sensory_eq_induced_trajectory E u)))
  rw [SensorySignal.atTime_congr (sensory_eq_induced_trajectory E u) ht0 ht ht',
    inducedSensoryMap_atTime]
  exact congrArg E.h (E.trajectory_eval u (Real.toNNReal t))

@[simp]
theorem sensory_empty (E : Environment 𝒰 Y) :
    E.sensory ControlSpace.empty = SensorySignal.empty := by
  apply SensorySignal.eq_empty_of_duration_eq_zero
  simp

theorem sensory_take (E : Environment 𝒰 Y) (u : 𝒰) (t : ℝ≥0) :
    (E.sensory u).take t = E.sensory (ControlSpace.take u t) := by
  have hd : ((E.sensory u).take t).duration = (E.sensory (ControlSpace.take u t)).duration := by
    simp
  refine SensorySignal.ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  have hsmin : s < ((min t (ControlSpace.duration u) : ℝ≥0) : ℝ) := by simpa using hs1
  have hsu : s < (E.sensory u).duration := by
    rw [duration_sensory]
    exact lt_of_lt_of_le hsmin (NNReal.coe_le_coe.2 (min_le_right _ _))
  have hst_nn : Real.toNNReal s ≤ t := by
    have hlt : s < (t : ℝ) := lt_of_lt_of_le hsmin (NNReal.coe_le_coe.2 (min_le_left _ _))
    exact Real.toNNReal_le_iff_le_coe.2 hlt.le
  have hs_rhs : s < (E.sensory (ControlSpace.take u t)).duration :=
    hs1.trans_eq (congrArg NNReal.toReal hd)
  rw [SensorySignal.take_atTime _ t hs0 hs1 hsu, sensory_atTime E u hs0 hsu,
    sensory_atTime E (ControlSpace.take u t) hs0 hs_rhs, ControlSpace.take_take_eq,
    min_eq_left hst_nn]

end

end Environment

namespace FullEnvironment

variable {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Topological space instance on the state space `E.X` of a `FullEnvironment`. -/
instance instTopologicalSpace (E : FullEnvironment 𝒰 Y) : TopologicalSpace E.X :=
  E.instTop

/-- Polish space instance on the state space `E.X` of a `FullEnvironment`. -/
instance instPolishSpace (E : FullEnvironment 𝒰 Y) : PolishSpace E.X :=
  E.instPolish

/-- Measurable space instance on the state space `E.X` of a `FullEnvironment`. -/
instance instMeasurableSpace (E : FullEnvironment 𝒰 Y) : MeasurableSpace E.X :=
  E.instMeas

/-- Borel space instance on the state space `E.X` of a `FullEnvironment`. -/
instance instBorelSpace (E : FullEnvironment 𝒰 Y) : BorelSpace E.X :=
  E.instBorel

/-- Restrict a `FullEnvironment` to an initialized `Environment` via `p.toInitPathAction x₀`. -/
@[expose]
def toEnvironment (E : FullEnvironment 𝒰 Y) : Environment 𝒰 Y where
  X := E.X
  x₀ := E.x₀
  h := E.h
  measurable_h := E.measurable_h
  p := E.p.toInitPathAction E.x₀

@[simp]
theorem toEnvironment_p_apply (E : FullEnvironment 𝒰 Y) (u : 𝒰) :
    E.toEnvironment.p u = E.p u E.x₀ :=
  E.p.toInitPathAction_apply E.x₀ u

end FullEnvironment

/-! ### Continuous-time history information space $\mathcal{I}$ and $\mathcal{I}^E$ -/

/-- A history information state $\eta = (\bar u, \bar y) \in \mathcal{U} \times \mathcal{Y}$,
an element of the continuous-time history information space $\mathcal{I}$. -/
abbrev HistoryInfoState (𝒰 Y : Type*) [MeasurableSpace Y] : Type _ :=
  𝒰 × SensorySignal Y

namespace Environment

variable {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- The set $\mathcal{I}^E = \{(\bar u, \bar y^E_{\bar u}) \mid \bar u \in \mathcal{U}\}$ of
history information states realizable in environment $E$. -/
def historySet (E : Environment 𝒰 Y) : Set (HistoryInfoState 𝒰 Y) :=
  {η | η.2 = E.sensory η.1}

theorem historySet_def (E : Environment 𝒰 Y) :
    E.historySet = {η : HistoryInfoState 𝒰 Y | η.2 = E.sensory η.1} := by
  rfl

@[simp]
theorem mem_historySet_iff (E : Environment 𝒰 Y) (η : HistoryInfoState 𝒰 Y) :
    η ∈ E.historySet ↔ η.2 = E.sensory η.1 := by
  rfl

theorem mem_historySet_pair_iff (E : Environment 𝒰 Y) (u : 𝒰) (y : SensorySignal Y) :
    (u, y) ∈ E.historySet ↔ y = E.sensory u := by
  rfl

end Environment

end Papers.arxiv_2402_18323
