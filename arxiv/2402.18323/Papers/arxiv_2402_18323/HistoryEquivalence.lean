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
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2402_18323.EnvironmentDefs

/-!
# Indistinguishability, Full Branches, and History Equivalence of Environments

Formalizes $\mathcal{I}$-equivalence (`def:I-equiv`), `lemma:TFAE`, `cor:ER`, a Lebesgue-a.e.
counterexample showing $\mathcal{Y}$ must be pointwise Borel (`not_tfae_of_aeSensorySignal`),
branches $B\mathcal{X}, B\mathcal{Y}$ (`def:Branches`), full histories $\mathbfcal{I}$
(`def:fulllife`), filter and historical equivalence (`def:LifePathEq`, `lemma:TFAE2`), filter
examples (`ex:Toppo`, `ex:InducedF`, `ex:Sensorimotor`), and `thm:EquivEquiv` under standard Lean
axioms (`main.tex` L1201–1509, `arXiv:2402.18323v1`).

## Formalization notes

None. (`not_tfae_of_aeSensorySignal` confirms sensory signals in $\mathcal{Y}$ must be pointwise
Borel functions rather than Lebesgue-a.e. classes.)
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2402_18323

universe u₁ u₂ u₃

private lemma exists_unit_duration {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] :
    ∃ u : 𝒰, ControlSpace.duration u = 1 := by
  obtain ⟨u₀, hlen, _⟩ := ControlSpace.exists_extension (ControlSpace.empty : 𝒰)
  exact ⟨ControlSpace.take u₀ 1, by
    rw [ControlSpace.duration_take_eq, min_eq_left (by simpa using hlen)]⟩

section IEquivalence

variable {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Two environments $E, E'$ are $\mathcal{I}$-equivalent ($E \equiv^{\mathcal{I}} E'$) iff
$\bar y^E_{\bar u} = \bar y^{E'}_{\bar u}$ for all $\bar u \in \mathcal{U}$ (`def:I-equiv`). -/
def IEquiv (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) : Prop :=
  ∀ u : 𝒰, E.sensory u = E'.sensory u

theorem iEquiv_def (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    IEquiv E E' ↔ ∀ u : 𝒰, E.sensory u = E'.sensory u := Iff.rfl

/-- Four-way characterization of $\mathcal{I}$-equivalence (`lemma:TFAE`). -/
theorem iEquiv_tfae (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    List.TFAE [IEquiv E E', E.historySet = E'.historySet,
      E.inducedSensoryMap ∘ E.trajectory = E'.inducedSensoryMap ∘ E'.trajectory,
      E.h ∘ E.p = E'.h ∘ E'.p] := by
  tfae_have 1 → 2 := fun h ↦ by ext ⟨u, y⟩; simp [h u]
  tfae_have 2 → 3 := fun h ↦ funext fun u ↦ by
    have hu : (u, E.sensory u) ∈ E'.historySet := h ▸ (by simp)
    simpa [Environment.sensory_eq_induced_trajectory] using
      (E'.mem_historySet_pair_iff u (E.sensory u)).1 hu
  tfae_have 3 → 4 := fun hcomp ↦ funext fun u ↦ by
    obtain ⟨u₁, hlen, htake⟩ := ControlSpace.exists_extension u
    have hdur : (ControlSpace.duration u : ℝ) < ControlSpace.duration u₁ := by
      exact_mod_cast lt_of_lt_of_le (lt_add_one (ControlSpace.duration u)) hlen
    have hsen : E.sensory u₁ = E'.sensory u₁ := by
      simpa [Environment.sensory_eq_induced_trajectory] using congrFun hcomp u₁
    have h_at := SensorySignal.atTime_congr hsen (NNReal.coe_nonneg _)
      (by simpa using hdur) (by simpa using hdur)
    rwa [Environment.sensory_atTime, Environment.sensory_atTime, Real.toNNReal_coe, htake] at h_at
  tfae_have 4 → 1 := fun hhp u ↦ SensorySignal.ext_iff_forall.2 ⟨by simp, fun t ht0 ht1 ↦ by
    rw [Environment.sensory_atTime E u ht0 ht1,
      Environment.sensory_atTime E' u ht0 (by simpa using ht1)]
    exact congrFun hhp (ControlSpace.take u (Real.toNNReal t))⟩
  tfae_finish

theorem iEquiv_iff_historySet_eq (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    IEquiv E E' ↔ E.historySet = E'.historySet := (iEquiv_tfae E E').out 1 2
theorem iEquiv_iff_inducedSensory_comp_eq (E : Environment.{u₁} 𝒰 Y)
    (E' : Environment.{u₂} 𝒰 Y) :
    IEquiv E E' ↔ E.inducedSensoryMap ∘ E.trajectory = E'.inducedSensoryMap ∘ E'.trajectory :=
  (iEquiv_tfae E E').out 1 3
theorem iEquiv_iff_sensor_comp_eq (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    IEquiv E E' ↔ E.h ∘ E.p = E'.h ∘ E'.p := (iEquiv_tfae E E').out 1 4
theorem iEquiv_refl (E : Environment.{u₁} 𝒰 Y) : IEquiv E E := fun _ ↦ rfl
theorem iEquiv_symm {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    (h : IEquiv E E') : IEquiv E' E := fun u ↦ (h u).symm
theorem iEquiv_trans {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {E'' : Environment.{u₃} 𝒰 Y} (h₁ : IEquiv E E') (h₂ : IEquiv E' E'') : IEquiv E E'' :=
  fun u ↦ (h₁ u).trans (h₂ u)

/-- The relation $\equiv^{\mathcal{I}}$ is an equivalence relation (`cor:ER`). -/
theorem equivalence_iEquiv :
    Equivalence (IEquiv (𝒰 := 𝒰) (Y := Y) :
      Environment.{u₁} 𝒰 Y → Environment.{u₁} 𝒰 Y → Prop) :=
  ⟨iEquiv_refl, @iEquiv_symm 𝒰 Y _ _ _, @iEquiv_trans 𝒰 Y _ _ _⟩

end IEquivalence

section AESharpness

private def aeCounterexampleAction :
    InitPathAction (TopoSignalSubspace.univSubspace PUnit).Elem (Set.Icc (0 : ℝ) 2)
      ⟨0, by norm_num, by norm_num⟩ where
  toFun u := ⟨min (ControlSpace.duration u : ℝ) 2,
    le_min (NNReal.coe_nonneg _) (by norm_num), min_le_right _ _⟩
  continuous_toFun := Continuous.subtype_mk
    ((NNReal.continuous_coe.comp ControlSpace.continuous_duration).min continuous_const) _
  map_empty := by ext; simp

/-- Sharpness counterexample: if $\mathcal{Y}$ were quotiented modulo Lebesgue null sets,
`(3) ⇒ (4)` in `lemma:TFAE` fails on $X = [0, 2]$ with $p(\bar u) = \min(|\bar u|, 2)$,
$h = \mathbf{1}_{\{1\}}$, and $h' = 0$. -/
theorem not_tfae_of_aeSensorySignal :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰)
      (E E' : Environment.{0} 𝒰 ℝ),
      (∀ u' : 𝒰,
        ∀ᵐ (t : ℝ) ∂Measure.restrict (volume : Measure ℝ)
            (Set.Ico (0 : ℝ) (ControlSpace.duration u').toReal),
          ∀ (ht0 : 0 ≤ t) (ht : t < (E.sensory u').duration.toReal),
            (E.sensory u').atTime t ht0 ht =
              (E'.sensory u').atTime t ht0 (ht.trans_eq
                (congrArg NNReal.toReal ((E.duration_sensory u').trans
                  (E'.duration_sensory u').symm)))) ∧
      E.h ∘ E.p ≠ E'.h ∘ E'.p := by
  classical
  let 𝒰 := (TopoSignalSubspace.univSubspace PUnit).Elem
  let x₀ : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩
  let h : Set.Icc (0 : ℝ) 2 → ℝ := fun x ↦ if (x : ℝ) = 1 then 1 else 0
  have hh : Measurable h := Measurable.ite
    ((measurableSet_singleton (1 : ℝ)).preimage continuous_subtype_val.measurable)
    measurable_const measurable_const
  let E : Environment.{0} 𝒰 ℝ :=
    { X := Set.Icc (0 : ℝ) 2, instPolish := isClosed_Icc.polishSpace,
      x₀ := x₀, h := h, measurable_h := hh, p := aeCounterexampleAction }
  let E' : Environment.{0} 𝒰 ℝ :=
    { X := Set.Icc (0 : ℝ) 2, instPolish := isClosed_Icc.polishSpace,
      x₀ := x₀, h := fun _ ↦ 0, measurable_h := measurable_const, p := aeCounterexampleAction }
  refine ⟨𝒰, inferInstance, inferInstance, E, E', ?_, ?_⟩
  · intro u'
    have hne : ∀ᵐ (t : ℝ) ∂Measure.restrict (volume : Measure ℝ)
        (Set.Ico (0 : ℝ) (ControlSpace.duration u').toReal), t ≠ 1 :=
      ae_restrict_of_ae (ae_iff.2 (by simp))
    filter_upwards [hne] with t htne ht0 ht
    have htake : ControlSpace.duration (ControlSpace.take u' (Real.toNNReal t)) =
        Real.toNNReal t := by
      rw [ControlSpace.duration_take_eq,
        min_eq_left (Real.toNNReal_le_iff_le_coe.2 (by simpa using ht.le))]
    have hmin_ne : min t 2 ≠ 1 := by
      rcases le_total t 2 with hle | hle <;> [simpa [hle] using htne; simp [hle]]
    have hs1 : (E.sensory u').atTime t ht0 ht = 0 := by
      rw [Environment.sensory_atTime]
      change (if min (ControlSpace.duration (ControlSpace.take u' (Real.toNNReal t)) : ℝ) 2 = 1
        then (1 : ℝ) else 0) = 0
      rw [htake, Real.coe_toNNReal t ht0]
      exact ite_eq_right_iff.2 fun h1 ↦ absurd h1 hmin_ne
    rw [hs1, Environment.sensory_atTime]
  · intro heq; obtain ⟨u₁, hdur1⟩ := exists_unit_duration (𝒰 := 𝒰)
    have hp1 : ((E.p u₁ : Set.Icc (0 : ℝ) 2) : ℝ) = 1 := by
      change min (ControlSpace.duration u₁ : ℝ) 2 = 1; simp [hdur1]
    have h1 : h (E.p u₁) = 0 := congrFun heq u₁
    simp [h, hp1] at h1

end AESharpness

/-! ### Full branches $B\mathcal{X}, B\mathcal{Y}$ and full histories $\mathbfcal{I}$ -/

/-- A branch $\mathbf{x} \in B\mathcal{X}$: a continuous path $\mathbb{R}_{\ge 0} \to X$
(`def:Branches`). -/
@[ext]
structure TrajectoryBranch (X : Type*) [TopologicalSpace X] where
  /-- Underlying continuous infinite-horizon path $\mathbb{R}_{\ge 0} \to X$. -/
  toFun : ℝ≥0 → X
  /-- Continuity of the infinite-horizon trajectory. -/
  continuous_toFun : Continuous toFun

namespace TrajectoryBranch

variable {X : Type*} [TopologicalSpace X]

/-- Coerce a `TrajectoryBranch X` to a function `ℝ≥0 → X`. -/
instance instCoeFun : CoeFun (TrajectoryBranch X) (fun _ ↦ ℝ≥0 → X) where coe := toFun

@[fun_prop] theorem continuous_coe (x : TrajectoryBranch X) : Continuous (x : ℝ≥0 → X) :=
  x.continuous_toFun

/-- Restrict a trajectory branch $\mathbf{x} \in B\mathcal{X}$ to $[0, T]$. -/
def prefixAt (x : TrajectoryBranch X) (T : ℝ≥0) : Trajectory X where
  duration := T
  toFun t := x (Real.toNNReal t.1)
  continuous_toFun :=
    x.continuous_toFun.comp (continuous_real_toNNReal.comp continuous_subtype_val)

@[simp] theorem duration_prefixAt (x : TrajectoryBranch X) (T : ℝ≥0) :
    (x.prefixAt T).duration = T := by rfl

@[simp] theorem prefixAt_eval (x : TrajectoryBranch X) (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    (x.prefixAt T).eval t = x t := by
  rw [(x.prefixAt T).eval_of_le ht]; exact congrArg x Real.toNNReal_coe

/-- Equivalence between `TrajectoryBranch X` and functions $\mathbb{R}_{\ge 0} \to X$ continuous
on every compact interval $[0, T]$. -/
noncomputable def trajectoryBranchEquiv :
    TrajectoryBranch X ≃
      {f : ℝ≥0 → X // ∀ T : ℝ≥0, Continuous (fun t : Set.Icc (0 : ℝ) T ↦ f (Real.toNNReal t.1))}
    where
  toFun x :=
    ⟨x, fun _ ↦ x.continuous_toFun.comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  invFun f :=
    { toFun := f.1
      continuous_toFun := continuous_iff_continuousAt.2 fun t₀ ↦ by
        let T : ℝ≥0 := t₀ + 1
        let ι : Set.Iic T → Set.Icc (0 : ℝ) T := fun t ↦ ⟨(t : ℝ), t.1.2, NNReal.coe_le_coe.2 t.2⟩
        have hcomp : Continuous (fun t : Set.Iic T ↦ f.1 t.1) := by
          have hfun : (fun t : Set.Iic T ↦ f.1 t.1) =
              (fun t : Set.Icc (0 : ℝ) T ↦ f.1 (Real.toNNReal t.1)) ∘ ι := by ext t; simp [ι]
          rw [hfun]; exact (f.2 T).comp
            (Continuous.subtype_mk (NNReal.continuous_coe.comp continuous_subtype_val) _)
        exact ((continuousOn_iff_continuous_domRestrict.2 hcomp).continuousWithinAt
          (le_of_lt (lt_add_one t₀))).continuousAt (Iic_mem_nhds (lt_add_one t₀)) }
  left_inv _ := rfl; right_inv _ := rfl

end TrajectoryBranch

/-- A branch $\mathbf{y} \in B\mathcal{Y}$: a pointwise Borel-measurable path
$\mathbb{R}_{\ge 0} \to Y$ (`def:Branches`). -/
@[ext]
structure SensoryBranch (Y : Type*) [MeasurableSpace Y] where
  /-- Underlying Borel-measurable infinite-horizon sensory signal $\mathbb{R}_{\ge 0} \to Y$. -/
  toFun : ℝ≥0 → Y
  /-- Pointwise measurability on $\mathbb{R}_{\ge 0}$. -/
  measurable_toFun : Measurable toFun

namespace SensoryBranch

variable {Y : Type*} [MeasurableSpace Y]

/-- Coerce a `SensoryBranch Y` to a function `ℝ≥0 → Y`. -/
instance instCoeFun : CoeFun (SensoryBranch Y) (fun _ ↦ ℝ≥0 → Y) where coe := toFun

/-- Restrict a sensory branch $\mathbf{y} \in B\mathcal{Y}$ to $[0, T)$. -/
def prefixAt (y : SensoryBranch Y) (T : ℝ≥0) : SensorySignal Y where
  duration := T
  toFun t := y (Real.toNNReal t.1)
  measurable_toFun := y.measurable_toFun.comp (Continuous.measurable
    (continuous_real_toNNReal.comp continuous_subtype_val))

@[simp] theorem duration_prefixAt (y : SensoryBranch Y) (T : ℝ≥0) :
    (y.prefixAt T).duration = T := by rfl
@[simp] theorem prefixAt_atTime (y : SensoryBranch Y) (T : ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (y.prefixAt T).duration) :
    (y.prefixAt T).atTime t ht0 ht = y (Real.toNNReal t) := by
  rw [SensorySignal.atTime_eq_toFun]; rfl

/-- Window slice $\mathbf{y} \!\restriction\! [t, t + d)$ of duration $d$. -/
def window (y : SensoryBranch Y) (t d : ℝ≥0) : SensorySignal Y := (y.prefixAt (t + d)).drop t

@[simp] theorem duration_window (y : SensoryBranch Y) (t d : ℝ≥0) :
    (y.window t d).duration = d := by simp [window]
theorem window_atTime (y : SensoryBranch Y) (t d : ℝ≥0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < (y.window t d).duration) :
    (y.window t d).atTime s hs0 hs = y (t + Real.toNNReal s) := by
  have hsd : s < (d : ℝ) := by simpa using hs
  have hadd : (t : ℝ) + s < (y.prefixAt (t + d)).duration := by
    rw [duration_prefixAt, NNReal.coe_add]; linarith
  have ht0 : 0 ≤ (t : ℝ) + s := add_nonneg (NNReal.coe_nonneg t) hs0
  refine (SensorySignal.drop_atTime (y.prefixAt (t + d)) t hs0 hs hadd).trans ?_
  rw [prefixAt_atTime _ _ ht0 hadd]
  congr 1; ext; rw [Real.coe_toNNReal _ ht0, NNReal.coe_add, Real.coe_toNNReal s hs0]

/-- Equivalence between `SensoryBranch Y` and functions $\mathbb{R}_{\ge 0} \to Y$ whose
restrictions to $[0, T)$ are Borel-measurable for all $T \ge 0$. -/
noncomputable def sensoryBranchEquiv :
    SensoryBranch Y ≃
      {f : ℝ≥0 → Y // ∀ T : ℝ≥0, Measurable (fun t : Set.Ico (0 : ℝ) T ↦ f (Real.toNNReal t.1))}
    where
  toFun y :=
    ⟨y, fun _ ↦ y.measurable_toFun.comp (Continuous.measurable
      (continuous_real_toNNReal.comp continuous_subtype_val))⟩
  invFun f :=
    { toFun := f.1
      measurable_toFun := by
        classical
        intro s hs
        have h_eq : f.1 ⁻¹' s = ⋃ n : ℕ, (f.1 ⁻¹' s ∩ Set.Iio ((n + 1 : ℕ) : ℝ≥0)) := by
          ext t; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iio]
          exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t
            ⟨n, ht, lt_of_lt_of_le hn (Nat.cast_le.2 (Nat.le_succ n))⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
        rw [h_eq]; refine MeasurableSet.iUnion fun n ↦ ?_
        let T : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)
        let f₁ : ↥(Set.Iio T) → Set.Ico (0 : ℝ) T :=
          fun t ↦ ⟨t.1.1, t.1.2, NNReal.coe_lt_coe.2 t.2⟩
        let ψ : ℝ≥0 → Set.Ico (0 : ℝ) T :=
          fun t ↦ if h : t ∈ Set.Iio T then f₁ ⟨t, h⟩ else ⟨0, le_rfl, by positivity⟩
        have hf₁ : Measurable f₁ := (Continuous.subtype_mk
          (NNReal.continuous_coe.comp continuous_subtype_val) _).measurable
        have hψ : Measurable ψ := Measurable.dite hf₁ measurable_const measurableSet_Iio
        have hψt {t : ℝ≥0} (ht : t ∈ Set.Iio T) : (ψ t : ℝ) = t := by
          dsimp only [ψ]; split_ifs; rfl
        have h_inter : f.1 ⁻¹' s ∩ Set.Iio T =
            (ψ ⁻¹' ((fun t : Set.Ico (0 : ℝ) T ↦ f.1 (Real.toNNReal t.1)) ⁻¹' s)) ∩
              Set.Iio T := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_preimage]
          refine ⟨fun ⟨ht1, ht2⟩ ↦ ⟨?_, ht2⟩, fun ⟨ht1, ht2⟩ ↦ ⟨?_, ht2⟩⟩ <;>
            [simpa [hψt ht2] using ht1; simpa [hψt ht2] using ht1]
        rw [h_inter]; exact ((f.2 T hs).preimage hψ).inter measurableSet_Iio }
  left_inv _ := rfl; right_inv _ := rfl

end SensoryBranch

/-- Full information history $(\mathbf{u}, \mathbf{y}) \in B\mathcal{U} \times B\mathcal{Y}$
in $\mathbfcal{I}$ (`def:fulllife`). -/
abbrev FullInfoHistory (𝒰 Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] : Type _ :=
  ControlBranch 𝒰 × SensoryBranch Y

namespace Environment

variable {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Induced branch trajectory map $\mathbf{p} : B\mathcal{U} \to B\mathcal{X}$ (`eq:Defofbfp`). -/
def branchTrajectory (E : Environment 𝒰 Y) (b : ControlBranch 𝒰) : TrajectoryBranch E.X where
  toFun t := E.p (b.prefixAt t)
  continuous_toFun := continuous_iff_continuousAt.2 fun t₀ ↦ by
    have hcont : Continuous (fun t : ℝ≥0 ↦ E.p (ControlSpace.take (b.prefixAt (t₀ + 1)) t)) :=
      E.p.continuous_comp (ControlSpace.continuous_take_comp continuous_const continuous_id)
    have hev : (fun t : ℝ≥0 ↦ E.p (b.prefixAt t)) =ᶠ[𝓝 t₀]
        (fun t : ℝ≥0 ↦ E.p (ControlSpace.take (b.prefixAt (t₀ + 1)) t)) := by
      filter_upwards [Iic_mem_nhds (lt_add_one t₀)] with t ht
      exact congrArg E.p (b.take_prefixAt_of_le ht).symm
    exact hcont.continuousAt.congr_of_eventuallyEq hev
@[simp] theorem branchTrajectory_apply (E : Environment 𝒰 Y) (b : ControlBranch 𝒰) (t : ℝ≥0) :
    E.branchTrajectory b t = E.p (b.prefixAt t) := by rfl

/-- Induced branch sensory map $\mathbf{h} : B\mathcal{X} \to B\mathcal{Y}$ (`eq:Defofbfh`). -/
def branchInducedSensoryMap (E : Environment 𝒰 Y) (x : TrajectoryBranch E.X) :
    SensoryBranch Y where
  toFun t := E.h (x t)
  measurable_toFun := E.measurable_h.comp x.continuous_toFun.measurable
@[simp] theorem branchInducedSensoryMap_apply (E : Environment 𝒰 Y) (x : TrajectoryBranch E.X)
    (t : ℝ≥0) : E.branchInducedSensoryMap x t = E.h (x t) := by rfl

/-- Full sensory history $\mathbf{y}^E_{\mathbf{u}} = \mathbf{h}(\mathbf{p}(\mathbf{u}))$
(`eq:def_bfx`). -/
def branchSensory (E : Environment 𝒰 Y) (b : ControlBranch 𝒰) : SensoryBranch Y :=
  E.branchInducedSensoryMap (E.branchTrajectory b)
theorem branchSensory_eq_induced (E : Environment 𝒰 Y) (b : ControlBranch 𝒰) :
    E.branchSensory b = E.branchInducedSensoryMap (E.branchTrajectory b) := by rfl
@[simp] theorem branchSensory_apply (E : Environment 𝒰 Y) (b : ControlBranch 𝒰) (t : ℝ≥0) :
    E.branchSensory b t = E.h (E.p (b.prefixAt t)) := by rfl

theorem branchSensory_prefixAt (E : Environment 𝒰 Y) (b : ControlBranch 𝒰) (T : ℝ≥0) :
    (E.branchSensory b).prefixAt T = E.sensory (b.prefixAt T) := by
  have hd : ((E.branchSensory b).prefixAt T).duration = (E.sensory (b.prefixAt T)).duration := by
    simp
  refine SensorySignal.ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  have hsT : Real.toNNReal s ≤ T :=
    Real.toNNReal_le_iff_le_coe.2 (le_of_lt (by simpa using hs1))
  rw [SensoryBranch.prefixAt_atTime _ T hs0 hs1, branchSensory_apply,
    Environment.sensory_atTime E (b.prefixAt T) hs0 (hs1.trans_eq (congrArg NNReal.toReal hd)),
    b.take_prefixAt_of_le hsT]

/-- The set $\mathbfcal{I}^E = \{(\mathbf{u}, \mathbf{y}^E_{\mathbf{u}}) \mid
\mathbf{u} \in B\mathcal{U}\}$ (`def:fulllife`). -/
def fullHistorySet (E : Environment 𝒰 Y) : Set (FullInfoHistory 𝒰 Y) :=
  {η | η.2 = E.branchSensory η.1}
theorem fullHistorySet_def (E : Environment 𝒰 Y) :
    E.fullHistorySet = {η : FullInfoHistory 𝒰 Y | η.2 = E.branchSensory η.1} := by rfl
@[simp] theorem mem_fullHistorySet_iff (E : Environment 𝒰 Y) (η : FullInfoHistory 𝒰 Y) :
    η ∈ E.fullHistorySet ↔ η.2 = E.branchSensory η.1 := by rfl
theorem mem_fullHistorySet_pair_iff (E : Environment 𝒰 Y) (b : ControlBranch 𝒰)
    (y : SensoryBranch Y) : (b, y) ∈ E.fullHistorySet ↔ y = E.branchSensory b := by rfl

end Environment

/-! ### Filter equivalence $\equiv_F$, historical equivalence $\equiv$, and `thm:EquivEquiv` -/

section HistEquivalence

variable {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Filter-based full historical equivalence $E \equiv_F E'$ (`def:LifePathEq`). -/
def FilterEquiv (F : FullInfoHistory 𝒰 Y → FullInfoHistory 𝒰 Y → Prop)
    (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) : Prop :=
  ∀ b : ControlBranch 𝒰, F (b, E.branchSensory b) (b, E'.branchSensory b)

theorem filterEquiv_def (F : FullInfoHistory 𝒰 Y → FullInfoHistory 𝒰 Y → Prop)
    (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    FilterEquiv F E E' ↔ ∀ b, F (b, E.branchSensory b) (b, E'.branchSensory b) := Iff.rfl
theorem filterEquiv_refl {F : FullInfoHistory 𝒰 Y → FullInfoHistory 𝒰 Y → Prop}
    (hF : Std.Refl F) (E : Environment.{u₁} 𝒰 Y) : FilterEquiv F E E :=
  fun b ↦ hF.refl (b, E.branchSensory b)
theorem filterEquiv_symm {F : FullInfoHistory 𝒰 Y → FullInfoHistory 𝒰 Y → Prop}
    (hF : Std.Symm F) {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    (h : FilterEquiv F E E') : FilterEquiv F E' E := fun b ↦ hF.symm _ _ (h b)
theorem filterEquiv_trans {F : FullInfoHistory 𝒰 Y → FullInfoHistory 𝒰 Y → Prop}
    (hF : IsTrans (FullInfoHistory 𝒰 Y) F) {E : Environment.{u₁} 𝒰 Y}
    {E' : Environment.{u₂} 𝒰 Y} {E'' : Environment.{u₃} 𝒰 Y}
    (h₁ : FilterEquiv F E E') (h₂ : FilterEquiv F E' E'') : FilterEquiv F E E'' :=
  fun b ↦ hF.trans _ _ _ (h₁ b) (h₂ b)

/-- Every equivalence relation $F$ on $\mathbfcal{I}$ induces an equivalence relation
$\equiv_F$ on environments. -/
theorem equivalence_filterEquiv {F : FullInfoHistory 𝒰 Y → FullInfoHistory 𝒰 Y → Prop}
    (hF : Equivalence F) :
    Equivalence (FilterEquiv F : Environment.{u₁} 𝒰 Y → Environment.{u₁} 𝒰 Y → Prop) :=
  ⟨fun E b ↦ hF.refl (b, E.branchSensory b), fun h b ↦ hF.symm (h b),
    fun h₁ h₂ b ↦ hF.trans (h₁ b) (h₂ b)⟩

/-- Full historical equivalence $E \equiv E'$, i.e. $\equiv_{\mathrm{id}}$ (`def:LifePathEq`). -/
def HistEquiv (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) : Prop :=
  FilterEquiv Eq E E'
theorem histEquiv_iff (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    HistEquiv E E' ↔ ∀ b : ControlBranch 𝒰, E.branchSensory b = E'.branchSensory b := by
  simp [HistEquiv, FilterEquiv]
theorem histEquiv_refl (E : Environment.{u₁} 𝒰 Y) : HistEquiv E E := fun _ ↦ rfl
theorem histEquiv_symm {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    (h : HistEquiv E E') : HistEquiv E' E := fun b ↦ (h b).symm
theorem histEquiv_trans {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {E'' : Environment.{u₃} 𝒰 Y} (h₁ : HistEquiv E E') (h₂ : HistEquiv E' E'') :
    HistEquiv E E'' := fun b ↦ (h₁ b).trans (h₂ b)

/-- Full historical equivalence $\equiv$ is an equivalence relation on environments. -/
theorem equivalence_histEquiv :
    Equivalence (HistEquiv (𝒰 := 𝒰) (Y := Y) :
      Environment.{u₁} 𝒰 Y → Environment.{u₁} 𝒰 Y → Prop) :=
  equivalence_filterEquiv eq_equivalence

/-- Five-way characterization of full historical equivalence (`lemma:TFAE2`). -/
theorem histEquiv_tfae (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    List.TFAE [HistEquiv E E', E.fullHistorySet = E'.fullHistorySet,
      E.branchInducedSensoryMap ∘ E.branchTrajectory =
        E'.branchInducedSensoryMap ∘ E'.branchTrajectory,
      E.inducedSensoryMap ∘ E.trajectory = E'.inducedSensoryMap ∘ E'.trajectory,
      E.h ∘ E.p = E'.h ∘ E'.p] := by
  tfae_have 1 → 2 := fun h ↦ by rw [histEquiv_iff] at h; ext ⟨b, y⟩; simp [h b]
  tfae_have 2 → 3 := fun h ↦ funext fun b ↦ by
    have hb : (b, E.branchSensory b) ∈ E'.fullHistorySet := h ▸ (by simp)
    simpa [Environment.branchSensory_eq_induced] using
      (E'.mem_fullHistorySet_pair_iff b (E.branchSensory b)).1 hb
  tfae_have 3 → 4 := fun hcomp ↦ funext fun u ↦ by
    obtain ⟨b, hb⟩ := ControlSpace.exists_branch_extending u
    have hbr : E.branchSensory b = E'.branchSensory b := by
      simpa [Environment.branchSensory_eq_induced] using congrFun hcomp b
    have hpre := congrArg (fun y : SensoryBranch Y ↦ y.prefixAt (ControlSpace.duration u)) hbr
    rw [Environment.branchSensory_prefixAt, Environment.branchSensory_prefixAt, hb] at hpre
    simpa [Environment.sensory_eq_induced_trajectory] using hpre
  tfae_have 4 → 5 := ((iEquiv_tfae E E').out 3 4).1
  tfae_have 5 → 1 := fun hhp ↦ (histEquiv_iff E E').2 fun b ↦ by
    ext t; exact congrFun hhp (b.prefixAt t)
  tfae_finish

theorem histEquiv_iff_fullHistorySet_eq (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    HistEquiv E E' ↔ E.fullHistorySet = E'.fullHistorySet := (histEquiv_tfae E E').out 1 2
theorem histEquiv_iff_branchSensory_comp_eq (E : Environment.{u₁} 𝒰 Y)
    (E' : Environment.{u₂} 𝒰 Y) :
    HistEquiv E E' ↔ E.branchInducedSensoryMap ∘ E.branchTrajectory =
      E'.branchInducedSensoryMap ∘ E'.branchTrajectory := (histEquiv_tfae E E').out 1 3
theorem histEquiv_iff_inducedSensory_comp_eq (E : Environment.{u₁} 𝒰 Y)
    (E' : Environment.{u₂} 𝒰 Y) :
    HistEquiv E E' ↔ E.inducedSensoryMap ∘ E.trajectory = E'.inducedSensoryMap ∘ E'.trajectory :=
  (histEquiv_tfae E E').out 1 4
theorem histEquiv_iff_sensor_comp_eq (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    HistEquiv E E' ↔ E.h ∘ E.p = E'.h ∘ E'.p := (histEquiv_tfae E E').out 1 5

/-- Equivalence of $\mathcal{I}$-equivalence and full historical equivalence (`thm:EquivEquiv`):
$E \equiv^{\mathcal{I}} E' \iff E \equiv E'$. -/
theorem equivEquiv (E : Environment.{u₁} 𝒰 Y) (E' : Environment.{u₂} 𝒰 Y) :
    IEquiv E E' ↔ HistEquiv E E' :=
  ((iEquiv_tfae E E').out 1 4).trans ((histEquiv_tfae E E').out 5 1)

end HistEquivalence

/-! ### Filter examples: chronological homeomorphisms, pointwise filters, and windows -/

section ChronologicalFilter

/-- Every homeomorphism $f : \mathbb{R}_{\ge 0} \simeq_t \mathbb{R}_{\ge 0}$ fixes `0`. -/
theorem homeomorph_nnreal_map_zero (f : ℝ≥0 ≃ₜ ℝ≥0) : f 0 = 0 := by
  by_contra hne
  have hpos : 0 < f 0 := pos_iff_ne_zero.2 hne
  have hpre : IsPreconnected ({y : ℝ≥0 | y ≠ f 0}) := by
    have him : f '' Set.Ioi (0 : ℝ≥0) = {y : ℝ≥0 | y ≠ f 0} := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩ hfx; exact lt_irrefl (0 : ℝ≥0) (f.injective hfx ▸ hx)
      · intro hy; refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        rw [Set.mem_Ioi, pos_iff_ne_zero]; exact fun h0 ↦ hy (by simpa using congrArg f h0)
    exact him ▸ isPreconnected_Ioi.image f f.continuous.continuousOn
  have hsub : {y : ℝ≥0 | y ≠ f 0} ⊆ {y | y < f 0} ∪ {y | f 0 < y} := fun y hy ↦ by
    rcases lt_trichotomy y (f 0) with h | h | h; exacts [Or.inl h, absurd h hy, Or.inr h]
  obtain ⟨_, _, hz1, hz2⟩ := hpre {y | y < f 0} {y | f 0 < y} isOpen_Iio isOpen_Ioi hsub
    ⟨0, ne_of_lt hpos, hpos⟩ ⟨f 0 + 1, ne_of_gt (lt_add_one (f 0)), lt_add_one (f 0)⟩
  exact lt_asymm hz1 hz2

/-- Every homeomorphism $f : \mathbb{R}_{\ge 0} \simeq_t \mathbb{R}_{\ge 0}$ is strictly
monotone. -/
theorem homeomorph_nnreal_strictMono (f : ℝ≥0 ≃ₜ ℝ≥0) : StrictMono f := by
  intro a b hab; by_contra hle
  have hmem : f b ∈ Set.Icc (f 0) (f a) :=
    ⟨by rw [homeomorph_nnreal_map_zero f]; exact zero_le, not_lt.1 hle⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc zero_le f.continuous.continuousOn hmem
  exact ne_of_lt (lt_of_le_of_lt hc.2 hab) (f.injective hfc)

/-- Equivalence between order automorphisms and homeomorphisms of $\mathbb{R}_{\ge 0}$. -/
noncomputable def orderIsoEquivHomeomorphNNReal : (ℝ≥0 ≃o ℝ≥0) ≃ (ℝ≥0 ≃ₜ ℝ≥0) where
  toFun e := e.toHomeomorph
  invFun f := { toEquiv := f.toEquiv, map_rel_iff' := (homeomorph_nnreal_strictMono f).le_iff_le }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- A map $\mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is induced by a homeomorphism iff it is
strictly monotone and bijective (`ex:Toppo`). -/
theorem homeomorph_nnreal_iff_strictMono_bijective (f : ℝ≥0 → ℝ≥0) :
    (∃ h : ℝ≥0 ≃ₜ ℝ≥0, ⇑h = f) ↔ StrictMono f ∧ Function.Bijective f := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨homeomorph_nnreal_strictMono h, h.bijective⟩
  · rintro ⟨hmono, hbij⟩
    let e : ℝ≥0 ≃o ℝ≥0 := { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := hmono.le_iff_le }
    exact ⟨e.toHomeomorph, rfl⟩

/-- Chronological reparameterization filter $\simeq$ on `FullInfoHistory S.Elem Y`
(`ex:Toppo`). -/
def chronoSignalFilter {U : Type*} (S : TopoSignalSubspace U) (Y : Type*) [MeasurableSpace Y]
    (η₁ η₂ : FullInfoHistory S.Elem Y) : Prop :=
  ∃ f : ℝ≥0 ≃ₜ ℝ≥0, (∀ t : ℝ≥0, η₁.2 (f t) = η₂.2 t) ∧
    (∀ t : ℝ≥0, (S.branchEquiv η₁.1).1 (f t) = (S.branchEquiv η₂.1).1 t)

theorem chronoSignalFilter_iff {U : Type*} (S : TopoSignalSubspace U) (Y : Type*)
    [MeasurableSpace Y] (η₁ η₂ : FullInfoHistory S.Elem Y) :
    chronoSignalFilter S Y η₁ η₂ ↔ ∃ f : ℝ≥0 ≃ₜ ℝ≥0, (∀ t, η₁.2 (f t) = η₂.2 t) ∧
      (∀ t, (S.branchEquiv η₁.1).1 (f t) = (S.branchEquiv η₂.1).1 t) := Iff.rfl
theorem equivalence_chronoSignalFilter {U : Type*} (S : TopoSignalSubspace U) (Y : Type*)
    [MeasurableSpace Y] : Equivalence (chronoSignalFilter S Y) where
  refl _ := ⟨Homeomorph.refl ℝ≥0, fun _ ↦ rfl, fun _ ↦ rfl⟩
  symm := by rintro _ _ ⟨f, hy, hu⟩; exact ⟨f.symm, fun t ↦ by rw [← hy, f.apply_symm_apply],
    fun t ↦ by rw [← hu, f.apply_symm_apply]⟩
  trans := by rintro _ _ _ ⟨f, hy1, hu1⟩ ⟨g, hy2, hu2⟩; exact ⟨g.trans f,
    fun t ↦ by simp [hy1 (g t), hy2 t], fun t ↦ by simp [hu1 (g t), hu2 t]⟩
theorem histEquiv_imp_filterEquiv_chronoSignal {U Y : Type*} (S : TopoSignalSubspace U)
    [MeasurableSpace Y] {E : Environment.{u₁} S.Elem Y} {E' : Environment.{u₂} S.Elem Y}
    (h : HistEquiv E E') : FilterEquiv (chronoSignalFilter S Y) E E' := by
  rw [histEquiv_iff] at h; intro b
  exact ⟨Homeomorph.refl ℝ≥0, fun t ↦ congrArg (fun y : SensoryBranch Y ↦ y t) (h b), fun _ ↦ rfl⟩

/-- Sensory-chronological reparameterization filter on `FullInfoHistory 𝒰 Y`. -/
def chronoSensoryFilter (𝒰 Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] (η₁ η₂ : FullInfoHistory 𝒰 Y) : Prop :=
  ∃ f : ℝ≥0 ≃ₜ ℝ≥0, ∀ t : ℝ≥0, η₁.2 (f t) = η₂.2 t
theorem chronoSensoryFilter_iff (𝒰 Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] (a b : FullInfoHistory 𝒰 Y) :
    chronoSensoryFilter 𝒰 Y a b ↔ ∃ f : ℝ≥0 ≃ₜ ℝ≥0, ∀ t : ℝ≥0, a.2 (f t) = b.2 t := Iff.rfl
theorem equivalence_chronoSensoryFilter (𝒰 Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] : Equivalence (chronoSensoryFilter 𝒰 Y) where
  refl _ := ⟨Homeomorph.refl ℝ≥0, fun _ ↦ rfl⟩
  symm := by rintro _ _ ⟨f, hf⟩; exact ⟨f.symm, fun t ↦ by rw [← hf (f.symm t), f.apply_symm_apply]⟩
  trans := by rintro _ _ _ ⟨f, hf⟩ ⟨g, hg⟩; exact ⟨g.trans f, fun t ↦ by simp [hf (g t), hg t]⟩
theorem histEquiv_imp_filterEquiv_chronoSensory {𝒰 Y : Type*} [TopologicalSpace 𝒰]
    [ControlSpace 𝒰] [MeasurableSpace Y] {E : Environment.{u₁} 𝒰 Y}
    {E' : Environment.{u₂} 𝒰 Y} (h : HistEquiv E E') :
    FilterEquiv (chronoSensoryFilter 𝒰 Y) E E' := by
  rw [histEquiv_iff] at h; intro b
  exact ⟨Homeomorph.refl ℝ≥0, fun t ↦ congrArg (fun y : SensoryBranch Y ↦ y t) (h b)⟩

end ChronologicalFilter

/-- Unit-duration history information states $\{(\bar u, \bar y) \in \mathcal{I} \mid
|\bar u| = 1 \wedge |\bar y| = 1\}$. -/
abbrev UnitHistoryInfoState (𝒰 Y : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] : Type _ :=
  {p : HistoryInfoState 𝒰 Y // ControlSpace.duration p.1 = 1 ∧ p.2.duration = 1}

section PointwiseAndWindowFilters

variable {𝒰 Y L : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Pointwise relation $\bar F$ on `SensorySignal Y` induced by $F$ on $Y$ (`ex:InducedF`). -/
def inducedSensorySignalRel (F : Y → Y → Prop) (y₀ y₁ : SensorySignal Y) : Prop :=
  ∃ hd : y₀.duration = y₁.duration, ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht : t < y₀.duration),
    F (y₀.atTime t ht0 ht) (y₁.atTime t ht0 (ht.trans_eq (congrArg NNReal.toReal hd)))
theorem inducedSensorySignalRel_iff (F : Y → Y → Prop) (y₀ y₁ : SensorySignal Y) :
    inducedSensorySignalRel F y₀ y₁ ↔ ∃ hd : y₀.duration = y₁.duration,
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht : t < y₀.duration),
        F (y₀.atTime t ht0 ht) (y₁.atTime t ht0 (ht.trans_eq (congrArg NNReal.toReal hd))) :=
  Iff.rfl

/-- Pointwise relation $\bar F$ on `SensoryBranch Y` induced by $F$ on $Y$. -/
def inducedSensoryBranchRel (F : Y → Y → Prop) (y₀ y₁ : SensoryBranch Y) : Prop :=
  ∀ t : ℝ≥0, F (y₀ t) (y₁ t)
theorem inducedSensoryBranchRel_iff (F : Y → Y → Prop) (y₀ y₁ : SensoryBranch Y) :
    inducedSensoryBranchRel F y₀ y₁ ↔ ∀ t : ℝ≥0, F (y₀ t) (y₁ t) := Iff.rfl

/-- Equivalence relation on `FullInfoHistory 𝒰 Y` induced pointwise by $F$ on $Y$. -/
def inducedPointwiseFilter (F : Y → Y → Prop) (η₀ η₁ : FullInfoHistory 𝒰 Y) : Prop :=
  η₀.1 = η₁.1 ∧ inducedSensoryBranchRel F η₀.2 η₁.2
theorem inducedPointwiseFilter_iff (F : Y → Y → Prop) (η₀ η₁ : FullInfoHistory 𝒰 Y) :
    inducedPointwiseFilter F η₀ η₁ ↔ η₀.1 = η₁.1 ∧ inducedSensoryBranchRel F η₀.2 η₁.2 :=
  Iff.rfl

theorem equivalence_inducedSensorySignalRel {F : Y → Y → Prop} (hF : Equivalence F) :
    Equivalence (inducedSensorySignalRel F) where
  refl _ := ⟨rfl, fun _ _ _ ↦ hF.refl _⟩
  symm := by rintro _ _ ⟨hd, h⟩; exact ⟨hd.symm, fun t ht0 ht1 ↦
    hF.symm (h t ht0 (ht1.trans_eq (congrArg NNReal.toReal hd.symm)))⟩
  trans := by rintro _ _ _ ⟨hd01, h01⟩ ⟨hd12, h12⟩; exact ⟨hd01.trans hd12, fun t ht0 ht0' ↦
    hF.trans (h01 t ht0 ht0') (h12 t ht0 (ht0'.trans_eq (congrArg NNReal.toReal hd01)))⟩
theorem equivalence_inducedSensoryBranchRel {F : Y → Y → Prop} (hF : Equivalence F) :
    Equivalence (inducedSensoryBranchRel F) where
  refl _ _ := hF.refl _; symm h t := hF.symm (h t); trans h₁ h₂ t := hF.trans (h₁ t) (h₂ t)
theorem equivalence_inducedPointwiseFilter {F : Y → Y → Prop} (hF : Equivalence F) :
    Equivalence (inducedPointwiseFilter (𝒰 := 𝒰) F) where
  refl _ := ⟨rfl, fun _ ↦ hF.refl _⟩
  symm := fun ⟨hb, hy⟩ ↦ ⟨hb.symm, fun t ↦ hF.symm (hy t)⟩
  trans := fun ⟨hb1, hy1⟩ ⟨hb2, hy2⟩ ↦ ⟨hb1.trans hb2, fun t ↦ hF.trans (hy1 t) (hy2 t)⟩

/-- If $F$ is an equivalence relation on $Y$, then $\equiv_{\bar F}$ is an equivalence relation
on environments (`ex:InducedF`). -/
theorem equivalence_filterEquiv_induced {F : Y → Y → Prop} (hF : Equivalence F) :
    Equivalence (FilterEquiv (inducedPointwiseFilter (𝒰 := 𝒰) F) :
      Environment.{u₁} 𝒰 Y → Environment.{u₁} 𝒰 Y → Prop) :=
  equivalence_filterEquiv (equivalence_inducedPointwiseFilter hF)
theorem histEquiv_imp_filterEquiv_induced {F : Y → Y → Prop} (hF : Std.Refl F)
    {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y} (h : HistEquiv E E') :
    FilterEquiv (inducedPointwiseFilter F) E E' := by
  rw [histEquiv_iff] at h; intro b; exact ⟨rfl, fun t ↦ by rw [h b]; exact hF.refl _⟩

/-- Extract unit-duration window $(\mathbf{u}|_{[t, t+1)}, \mathbf{y}|_{[t, t+1)})$. -/
def windowHistory (η : FullInfoHistory 𝒰 Y) (t : ℝ≥0) : UnitHistoryInfoState 𝒰 Y :=
  ⟨(η.1.window t 1, η.2.window t 1), ⟨η.1.duration_window t 1, η.2.duration_window t 1⟩⟩
@[simp] theorem windowHistory_val (η : FullInfoHistory 𝒰 Y) (t : ℝ≥0) :
    (windowHistory η t).1 = (η.1.window t 1, η.2.window t 1) := by rfl

/-- Fixed unit-step sensorimotor window filter $F_g$ (`ex:Sensorimotor`). -/
def fixedWindowFilter (g : UnitHistoryInfoState 𝒰 Y → L)
    (η₁ η₂ : FullInfoHistory 𝒰 Y) : Prop :=
  ∀ n : ℕ, g (windowHistory η₁ n) = g (windowHistory η₂ n)
theorem fixedWindowFilter_iff (g : UnitHistoryInfoState 𝒰 Y → L) (η₁ η₂ : FullInfoHistory 𝒰 Y) :
    fixedWindowFilter g η₁ η₂ ↔ ∀ n : ℕ, g (windowHistory η₁ n) = g (windowHistory η₂ n) := Iff.rfl

/-- Moving unit-duration sensorimotor window filter $F'_g$ (`ex:Sensorimotor`). -/
def movingWindowFilter (g : UnitHistoryInfoState 𝒰 Y → L)
    (η₁ η₂ : FullInfoHistory 𝒰 Y) : Prop :=
  ∀ t : ℝ≥0, g (windowHistory η₁ t) = g (windowHistory η₂ t)
theorem movingWindowFilter_iff (g : UnitHistoryInfoState 𝒰 Y → L) (a b : FullInfoHistory 𝒰 Y) :
    movingWindowFilter g a b ↔ ∀ t : ℝ≥0, g (windowHistory a t) = g (windowHistory b t) := Iff.rfl
theorem equivalence_fixedWindowFilter (g : UnitHistoryInfoState 𝒰 Y → L) :
    Equivalence (fixedWindowFilter g) where
  refl _ _ := rfl; symm h n := (h n).symm; trans h₁ h₂ n := (h₁ n).trans (h₂ n)
theorem equivalence_movingWindowFilter (g : UnitHistoryInfoState 𝒰 Y → L) :
    Equivalence (movingWindowFilter g) where
  refl _ _ := rfl; symm h t := (h t).symm; trans h₁ h₂ t := (h₁ t).trans (h₂ t)
theorem movingWindowFilter_imp_fixedWindowFilter (g : UnitHistoryInfoState 𝒰 Y → L)
    {η₁ η₂ : FullInfoHistory 𝒰 Y} (h : movingWindowFilter g η₁ η₂) :
    fixedWindowFilter g η₁ η₂ := fun n ↦ h n
theorem histEquiv_imp_filterEquiv_fixedWindow (g : UnitHistoryInfoState 𝒰 Y → L)
    {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y} (h : HistEquiv E E') :
    FilterEquiv (fixedWindowFilter g) E E' := by
  rw [histEquiv_iff] at h; intro b n; simp [windowHistory, h b]
theorem histEquiv_imp_filterEquiv_movingWindow (g : UnitHistoryInfoState 𝒰 Y → L)
    {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y} (h : HistEquiv E E') :
    FilterEquiv (movingWindowFilter g) E E' := by
  rw [histEquiv_iff] at h; intro b t; simp [windowHistory, h b]

end PointwiseAndWindowFilters

section NonVacuity

private def durationInitAction : InitPathAction (TopoSignalSubspace.univSubspace ℝ).Elem ℝ 0 where
  toFun u := ControlSpace.duration u
  continuous_toFun := NNReal.continuous_coe.comp ControlSpace.continuous_duration
  map_empty := by simp

private def diagDurationInitAction :
    InitPathAction (TopoSignalSubspace.univSubspace ℝ).Elem (ℝ × ℝ) (0, 0) where
  toFun u := (ControlSpace.duration u, ControlSpace.duration u)
  continuous_toFun := (NNReal.continuous_coe.comp ControlSpace.continuous_duration).prodMk
    (NNReal.continuous_coe.comp ControlSpace.continuous_duration)
  map_empty := by simp

/-- Non-vacuity: environments with non-isomorphic sensor structures ($\mathbb{R}$ injective vs
$\mathbb{R} \times \mathbb{R}$ projection) can be both $\mathcal{I}$- and historically
equivalent. -/
theorem exists_iEquiv_noninjective_sensor_pair :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰)
      (E E' : Environment.{0} 𝒰 ℝ),
      Function.Injective E.h ∧ ¬ Function.Injective E'.h ∧ IEquiv E E' ∧ HistEquiv E E' := by
  let 𝒰 := (TopoSignalSubspace.univSubspace ℝ).Elem
  let E : Environment.{0} 𝒰 ℝ :=
    { X := ℝ, x₀ := 0, h := id, measurable_h := measurable_id, p := durationInitAction }
  let E' : Environment.{0} 𝒰 ℝ :=
    { X := ℝ × ℝ, x₀ := (0, 0), h := Prod.fst, measurable_h := measurable_fst,
      p := diagDurationInitAction }
  have hi : IEquiv E E' := (iEquiv_iff_sensor_comp_eq E E').2 rfl
  exact ⟨𝒰, inferInstance, inferInstance, E, E', Function.injective_id,
    fun h ↦ by have : ((0, 0) : ℝ × ℝ) = (0, 1) := h rfl; simp at this,
    hi, (equivEquiv E E').1 hi⟩

/-- Non-vacuity: environments equivalent under `inducedPointwiseFilter` need not be historically
or $\mathcal{I}$-equivalent. -/
theorem exists_filterEquiv_not_histEquiv :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰) (F : ℝ → ℝ → Prop)
      (E₁ E₂ : Environment.{0} 𝒰 ℝ),
      Equivalence F ∧ FilterEquiv (inducedPointwiseFilter F) E₁ E₂ ∧
        ¬ HistEquiv E₁ E₂ ∧ ¬ IEquiv E₁ E₂ := by
  let 𝒰 := (TopoSignalSubspace.univSubspace ℝ).Elem
  let E₁ : Environment.{0} 𝒰 ℝ :=
    { X := ℝ, x₀ := 0, h := id, measurable_h := measurable_id, p := durationInitAction }
  let E₂ : Environment.{0} 𝒰 ℝ :=
    { X := ℝ, x₀ := 0, h := Neg.neg, measurable_h := measurable_neg, p := durationInitAction }
  have hnh : ¬ HistEquiv E₁ E₂ := by
    intro hh; obtain ⟨u₁, hdur1⟩ := exists_unit_duration (𝒰 := 𝒰)
    have h1 := congrFun ((histEquiv_iff_sensor_comp_eq E₁ E₂).1 hh) u₁
    change (ControlSpace.duration u₁ : ℝ) = -(ControlSpace.duration u₁ : ℝ) at h1
    rw [congrArg NNReal.toReal hdur1] at h1; norm_num at h1
  exact ⟨𝒰, inferInstance, inferInstance, fun a b ↦ |a| = |b|, E₁, E₂,
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩,
    fun _ ↦ ⟨rfl, fun _ ↦ (abs_neg _).symm⟩, hnh, fun hi ↦ hnh ((equivEquiv E₁ E₂).1 hi)⟩

end NonVacuity

end Papers.arxiv_2402_18323
