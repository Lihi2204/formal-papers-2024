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
public import Papers.arxiv_2402_18323.ControlSpace
public import Papers.arxiv_2402_18323.TrajectorySpace

/-!
# Path Actions, Initialized Path Actions, and Continuity of Trajectory Maps

This module formalizes path actions $p : \mathcal{U} \times X \to X$, their concatenation-law
characterization when $\mathcal{U}$ is closed under $\oplus$, the non-closure of the continuous
signal subspace $\mathcal{U}_C \subset U^*$ under concatenation, initialized path actions
$p : (\mathcal{U}, \varnothing) \to (X, x_0)$, and continuity of the induced trajectory maps
$\bar p : \mathcal{U} \times Z \to \mathcal{X}$, $\bar p : \mathcal{U} \times X \to \mathcal{X}$,
and $\bar p : \mathcal{U} \to \mathcal{X}$ into the stopped-path metric space $\mathcal{X}$.

## Main declarations

- `Papers.«arxiv-2402.18323».PathAction`: continuous action $p : \mathcal{U} \times X \to X$
  satisfying `(PA1)` and `(PA2)`.
- `Papers.«arxiv-2402.18323».SatisfiesConcatLaw`,
  `Papers.«arxiv-2402.18323».segmentLaw_iff_satisfiesConcatLaw`,
  `Papers.«arxiv-2402.18323».PathAction.ofConcatLaw`: equivalence between `(PA2)` and `(PA2')`
  for spaces satisfying `ClosedUnderAppend`.
- `Papers.«arxiv-2402.18323».continuousSignalCarrier`,
  `Papers.«arxiv-2402.18323».not_closedUnderAppend_continuousSignalCarrier`: continuous-signal
  subspace $\mathcal{U}_C \subset U^*$, closure under `take` and `drop`, extensiveness, and
  failure of closure under `RawSignal.append`.
- `Papers.«arxiv-2402.18323».generalTrajectoryMap`,
  `Papers.«arxiv-2402.18323».continuous_generalTrajectoryMap`: induced trajectory map
  $\bar p(\bar u, z)(t) = p(\bar u_{< t}, z)$ and its continuity for every metric space $X$.
- `Papers.«arxiv-2402.18323».PathAction.trajectoryMap`,
  `Papers.«arxiv-2402.18323».PathAction.continuous_trajectoryMap`: induced trajectory map
  $\bar p : \mathcal{U} \times X \to \mathcal{X}$ of a path action and its continuity.
- `Papers.«arxiv-2402.18323».InitPathAction`,
  `Papers.«arxiv-2402.18323».PathAction.toInitPathAction`,
  `Papers.«arxiv-2402.18323».InitPathAction.trajectoryMap`,
  `Papers.«arxiv-2402.18323».InitPathAction.continuous_trajectoryMap`: initialized path actions
  $p : (\mathcal{U}, \varnothing) \to (X, x_0)$, restriction from path actions, induced
  trajectory map $\bar p : \mathcal{U} \to \mathcal{X}$, and its continuity.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`):
  - Definition `\label{def:path-action}` (lines 907–916): `PathAction`.
  - Remark `\label{remark:ClosedUnderOplus}` (lines 918–937): `SatisfiesConcatLaw`,
    `segmentLaw_iff_satisfiesConcatLaw`, `PathAction.ofConcatLaw`, `continuousSignalCarrier`,
    `not_closedUnderAppend_continuousSignalCarrier`.
  - Equation `\label{eq:defofbarpgeneral}` (lines 943–947) & Corollary
    `\label{cor:ContinuousPathAction}` (lines 1027–1034): `PathAction.trajectoryMap`,
    `PathAction.continuous_trajectoryMap`.
  - Equation `\label{eq:defofbarpverygeneral}` & Proposition `\label{prop:ContinuousGen}`
    (lines 989–1025): `generalTrajectoryMap`, `continuous_generalTrajectoryMap`.
  - Definition `\label{def:initialized_path-action}` & Equation `\label{eq:defofbarpgeneral_init}`
    (lines 1047–1059): `InitPathAction`, `InitPathAction.trajectoryMap`.
  - Remark `\label{rem:FromPathTOInitPath}` (lines 1061–1065): `PathAction.toInitPathAction`.
  - Proposition `\label{prop:ContinuousInitPA}` (lines 1067–1074):
    `InitPathAction.continuous_trajectoryMap`.

## Formalization notes

None in the theorem statements; in the proof of `\label{prop:ContinuousGen}` (lines 1009–1024),
setting $T = |\bar u_0|$ and $h(\bar u, z) = |\bar u|$ directly on $\mathcal{U} \times Z$ fails
when $|\bar u| > |\bar u_0|$. Following `TrajectorySpace.dist_eq_sSup_Icc`, we restrict to the
open neighborhood $\{(\bar u, z) \mid |\bar u| < |\bar u_0| + 1\}$ with $T = |\bar u_0| + 1$ and
$h(\bar u, z) = \max\{|\bar u|, |\bar u_0|\}$.
-/

public section

open Filter Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2402_18323

/-! ### Path actions `(PA1)` and `(PA2)` -/

section PathActionDefs

/-- A continuous path action $p : \mathcal{U} \times X \to X$ of a control space $\mathcal{U}$ on
a topological space $X$, satisfying the empty-signal identity law and the segmentation
compatibility law. -/
structure PathAction (𝒰 X : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [TopologicalSpace X] where
  /-- Underlying curried action map $\mathcal{U} \to X \to X$. -/
  toFun : 𝒰 → X → X
  /-- Joint continuity of the uncurried action $\mathcal{U} \times X \to X$. -/
  continuous_uncurry : Continuous (Function.uncurry toFun)
  /-- Empty signal identity law: $p(\varnothing, x) = x$. -/
  act_empty : ∀ x : X, toFun ControlSpace.empty x = x
  /-- Segmentation compatibility law: $p(\bar u, x) = p(\bar u_{\ge t}, p(\bar u_{< t}, x))$. -/
  act_segment : ∀ (u : 𝒰) (x : X) (t : ℝ≥0),
    toFun u x = toFun (ControlSpace.drop u t) (toFun (ControlSpace.take u t) x)

namespace PathAction

/-- The trivial path action leaving every state $x \in X$ fixed under every control signal. -/
def trivial (𝒰 X : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰] [TopologicalSpace X] :
    PathAction 𝒰 X where
  toFun _ x := x
  continuous_uncurry := continuous_snd
  act_empty _ := rfl
  act_segment _ _ _ := rfl

section

variable {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [TopologicalSpace X]

instance instCoeFun : CoeFun (PathAction 𝒰 X) (fun _ ↦ 𝒰 → X → X) where
  coe := toFun

@[ext]
theorem ext {p₁ p₂ : PathAction 𝒰 X} (h : ∀ u x, p₁ u x = p₂ u x) : p₁ = p₂ := by
  rcases p₁ with ⟨f₁, hc₁, he₁, hs₁⟩
  rcases p₂ with ⟨f₂, hc₂, he₂, hs₂⟩
  have hfun : f₁ = f₂ := funext fun u ↦ funext (h u)
  subst hfun
  rfl

@[simp]
theorem apply_empty (p : PathAction 𝒰 X) (x : X) : p ControlSpace.empty x = x :=
  p.act_empty x

theorem apply_segment (p : PathAction 𝒰 X) (u : 𝒰) (x : X) (t : ℝ≥0) :
    p u x = p (ControlSpace.drop u t) (p (ControlSpace.take u t) x) :=
  p.act_segment u x t

@[simp]
theorem apply_drop_take (p : PathAction 𝒰 X) (u : 𝒰) (x : X) (t : ℝ≥0) :
    p (ControlSpace.drop u t) (p (ControlSpace.take u t) x) = p u x :=
  (p.act_segment u x t).symm

@[fun_prop]
theorem continuous_uncurry_coe (p : PathAction 𝒰 X) :
    Continuous (Function.uncurry (p : 𝒰 → X → X)) :=
  p.continuous_uncurry

@[fun_prop]
theorem continuous_comp {Z : Type*} [TopologicalSpace Z] (p : PathAction 𝒰 X)
    {f : Z → 𝒰} {g : Z → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ p (f z) (g z) :=
  p.continuous_uncurry.comp (hf.prodMk hg)

@[fun_prop]
theorem continuous_apply (p : PathAction 𝒰 X) (u : 𝒰) :
    Continuous fun x ↦ p u x :=
  p.continuous_comp continuous_const continuous_id

@[fun_prop]
theorem continuous_apply_signal (p : PathAction 𝒰 X) (x : X) :
    Continuous fun u ↦ p u x :=
  p.continuous_comp continuous_id continuous_const

instance instInhabited : Inhabited (PathAction 𝒰 X) :=
  ⟨trivial 𝒰 X⟩

@[simp]
theorem trivial_apply (u : 𝒰) (x : X) : (trivial 𝒰 X) u x = x := by
  rfl

end

end PathAction

end PathActionDefs

/-! ### Concatenation law `(PA2')` and the continuous-signal counterexample -/

section ConcatenationLaw

/-- The concatenation compatibility law for an action $p : \mathcal{U} \to X \to X$ on a control
space closed under concatenation: $p(\bar u_0 \oplus \bar u_1, x) = p(\bar u_1, p(\bar u_0, x))$. -/
def SatisfiesConcatLaw {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [ClosedUnderAppend 𝒰] (p : 𝒰 → X → X) : Prop :=
  ∀ (u₀ u₁ : 𝒰) (x : X), p (ClosedUnderAppend.append u₀ u₁) x = p u₁ (p u₀ x)

theorem satisfiesConcatLaw_def {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [ClosedUnderAppend 𝒰] (p : 𝒰 → X → X) :
    SatisfiesConcatLaw p ↔
      ∀ (u₀ u₁ : 𝒰) (x : X), p (ClosedUnderAppend.append u₀ u₁) x = p u₁ (p u₀ x) :=
  Iff.rfl

/-- Under `ClosedUnderAppend`, the segmentation law `(PA2)` is equivalent to the concatenation
law `(PA2')`. -/
theorem segmentLaw_iff_satisfiesConcatLaw {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [ClosedUnderAppend 𝒰] (p : 𝒰 → X → X) :
    (∀ (u : 𝒰) (x : X) (t : ℝ≥0),
      p u x = p (ControlSpace.drop u t) (p (ControlSpace.take u t) x)) ↔
      SatisfiesConcatLaw p := by
  constructor
  · intro hseg u₀ u₁ x
    have h := hseg (ClosedUnderAppend.append u₀ u₁) x (ControlSpace.duration u₀)
    simpa only [ClosedUnderAppend.take_append_left_eq,
      ClosedUnderAppend.drop_append_left_eq] using h
  · intro hconcat u x t
    have h := hconcat (ControlSpace.take u t) (ControlSpace.drop u t) x
    simpa only [ClosedUnderAppend.take_append_drop_eq] using h

/-- Equivalence between `(PA1) ∧ (PA2)` and `(PA1) ∧ (PA2')` when $\mathcal{U}$ is closed under
concatenation. -/
theorem pathActionLaws_iff_concatLaws {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [ClosedUnderAppend 𝒰] (p : 𝒰 → X → X) :
    ((∀ x : X, p ControlSpace.empty x = x) ∧
      ∀ (u : 𝒰) (x : X) (t : ℝ≥0),
        p u x = p (ControlSpace.drop u t) (p (ControlSpace.take u t) x)) ↔
      ((∀ x : X, p ControlSpace.empty x = x) ∧ SatisfiesConcatLaw p) :=
  and_congr_right fun _ ↦ segmentLaw_iff_satisfiesConcatLaw p

namespace PathAction

variable {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [ClosedUnderAppend 𝒰]
  [TopologicalSpace X]

/-- Construct a `PathAction` from joint continuity, `(PA1)`, and the concatenation law
`(PA2')` when `ClosedUnderAppend 𝒰` holds. -/
def ofConcatLaw (toFun : 𝒰 → X → X) (hcont : Continuous (Function.uncurry toFun))
    (hempty : ∀ x : X, toFun ControlSpace.empty x = x)
    (hconcat : SatisfiesConcatLaw toFun) : PathAction 𝒰 X where
  toFun := toFun
  continuous_uncurry := hcont
  act_empty := hempty
  act_segment := (segmentLaw_iff_satisfiesConcatLaw toFun).2 hconcat

@[simp]
theorem ofConcatLaw_apply (toFun : 𝒰 → X → X) (hcont : Continuous (Function.uncurry toFun))
    (hempty : ∀ x : X, toFun ControlSpace.empty x = x)
    (hconcat : SatisfiesConcatLaw toFun) (u : 𝒰) (x : X) :
    (ofConcatLaw toFun hcont hempty hconcat) u x = toFun u x := by
  rfl

/-- Every `PathAction` on a `ClosedUnderAppend` control space satisfies `(PA2')`. -/
theorem satisfiesConcatLaw (p : PathAction 𝒰 X) : SatisfiesConcatLaw p :=
  (segmentLaw_iff_satisfiesConcatLaw p).1 p.act_segment

@[simp]
theorem apply_append (p : PathAction 𝒰 X) (u₀ u₁ : 𝒰) (x : X) :
    p (ClosedUnderAppend.append u₀ u₁) x = p u₁ (p u₀ x) :=
  p.satisfiesConcatLaw u₀ u₁ x

end PathAction

/-- The subspace $\mathcal{U}_C \subset U^*$ of finite-duration real signals $\bar u : [0, |\bar u|)
\to \mathbb{R}$ that extend continuously to $[0, |\bar u|]$. -/
def continuousSignalCarrier : Set (RawSignal ℝ) :=
  {u : RawSignal ℝ | ∃ f : Set.Icc (0 : ℝ) u.duration → ℝ, Continuous f ∧
    ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht : t < u.duration),
      f ⟨t, Set.mem_Icc.2 ⟨ht0, ht.le⟩⟩ = u.atTime t ht0 ht}

theorem empty_mem_continuousSignalCarrier : RawSignal.empty ∈ continuousSignalCarrier := by
  refine ⟨fun _ ↦ 0, continuous_const, fun t ht0 ht ↦ ?_⟩
  exfalso
  have ht_neg : t < 0 := ht.trans_eq (by simp)
  exact not_lt.2 ht0 ht_neg

theorem take_mem_continuousSignalCarrier {u : RawSignal ℝ}
    (hu : u ∈ continuousSignalCarrier) (t : ℝ≥0) :
    u.take t ∈ continuousSignalCarrier := by
  rcases hu with ⟨f, hf_cont, hf_eq⟩
  have hle : ((u.take t).duration : ℝ) ≤ u.duration := by
    rw [RawSignal.duration_take]
    exact NNReal.coe_le_coe.2 (min_le_right t u.duration)
  let ι : Set.Icc (0 : ℝ) (u.take t).duration → Set.Icc (0 : ℝ) u.duration :=
    fun s ↦ ⟨s.1, Set.mem_Icc.2 ⟨(Set.mem_Icc.1 s.2).1, (Set.mem_Icc.1 s.2).2.trans hle⟩⟩
  refine ⟨f ∘ ι, hf_cont.comp (Continuous.subtype_mk continuous_subtype_val _), ?_⟩
  intro s hs0 hs
  have hsu : s < u.duration := lt_of_lt_of_le hs hle
  dsimp only [Function.comp_apply, ι]
  rw [hf_eq s hs0 hsu, RawSignal.take_atTime u t hs0 hs hsu]

theorem drop_mem_continuousSignalCarrier {u : RawSignal ℝ}
    (hu : u ∈ continuousSignalCarrier) (t : ℝ≥0) :
    u.drop t ∈ continuousSignalCarrier := by
  rcases hu with ⟨f, hf_cont, hf_eq⟩
  let φ : Set.Icc (0 : ℝ) (u.drop t).duration → Set.Icc (0 : ℝ) u.duration :=
    fun s ↦ ⟨min ((t : ℝ) + s.1) u.duration, Set.mem_Icc.2
      ⟨le_min (add_nonneg (NNReal.coe_nonneg t) (Set.mem_Icc.1 s.2).1)
        (NNReal.coe_nonneg u.duration), min_le_right _ _⟩⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).min continuous_const) _
  refine ⟨f ∘ φ, hf_cont.comp hφ, fun s hs0 hs ↦ ?_⟩
  have ht_lt : t < u.duration := by
    by_contra hnot
    have hzero : (u.drop t).duration = 0 := by
      rw [RawSignal.duration_drop, tsub_eq_zero_of_le (not_lt.1 hnot)]
    rw [hzero, NNReal.coe_zero] at hs
    linarith
  have hs_sub : s < (u.duration : ℝ) - t := by
    rwa [RawSignal.duration_drop, NNReal.coe_sub ht_lt.le] at hs
  have hadd : (t : ℝ) + s < u.duration := by linarith
  have hmin : min ((t : ℝ) + s) (u.duration : ℝ) = (t : ℝ) + s := min_eq_left hadd.le
  have hidx : φ ⟨s, Set.mem_Icc.2 ⟨hs0, hs.le⟩⟩ =
      ⟨(t : ℝ) + s, Set.mem_Icc.2 ⟨add_nonneg (NNReal.coe_nonneg t) hs0, hadd.le⟩⟩ :=
    Subtype.ext hmin
  dsimp only [Function.comp_apply]
  rw [hidx, hf_eq ((t : ℝ) + s) (add_nonneg (NNReal.coe_nonneg t) hs0) hadd,
    RawSignal.drop_atTime u t hs0 hs hadd]

theorem extensive_continuousSignalCarrier (u : RawSignal ℝ)
    (hu : u ∈ continuousSignalCarrier) :
    ∃ u₁ ∈ continuousSignalCarrier,
      RawSignal.IsStrictPrefix u u₁ ∧ u.duration + 1 ≤ u₁.duration := by
  rcases hu with ⟨f, hf_cont, hf_eq⟩
  let u₁ : RawSignal ℝ :=
    { duration := u.duration + 1
      toFun := fun s ↦ f ⟨min s.1 u.duration, Set.mem_Icc.2
        ⟨le_min (Set.mem_Ico.1 s.2).1 (NNReal.coe_nonneg u.duration), min_le_right _ _⟩⟩ }
  let g : Set.Icc (0 : ℝ) u₁.duration → ℝ :=
    fun s ↦ f ⟨min s.1 u.duration, Set.mem_Icc.2
      ⟨le_min (Set.mem_Icc.1 s.2).1 (NNReal.coe_nonneg u.duration), min_le_right _ _⟩⟩
  have hg_cont : Continuous g :=
    hf_cont.comp (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)
  have hu₁_mem : u₁ ∈ continuousSignalCarrier := by
    refine ⟨g, hg_cont, fun s hs0 hs ↦ ?_⟩
    rw [RawSignal.atTime_eq_toFun]
  have hdur : u.duration < u₁.duration := lt_add_one u.duration
  have htake : u₁.take u.duration = u := by
    have hd : (u₁.take u.duration).duration = u.duration := by
      simp [u₁]
    refine RawSignal.ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
    have hsu : s < u.duration := hs1.trans_eq (congrArg NNReal.toReal hd)
    have hsu₁ : s < u₁.duration := lt_of_lt_of_le hsu hdur.le
    rw [RawSignal.take_atTime u₁ u.duration hs0 hs1 hsu₁, RawSignal.atTime_eq_toFun]
    have hidx : (⟨min s (u.duration : ℝ), Set.mem_Icc.2
        ⟨le_min hs0 (NNReal.coe_nonneg u.duration), min_le_right _ _⟩⟩ :
        Set.Icc (0 : ℝ) u.duration) =
        ⟨s, Set.mem_Icc.2 ⟨hs0, hsu.le⟩⟩ :=
      Subtype.ext (min_eq_left hsu.le)
    change f ⟨min s (u.duration : ℝ), _⟩ = u.atTime s hs0 hsu
    rw [hidx, hf_eq s hs0 hsu]
  exact ⟨u₁, hu₁_mem, (RawSignal.isStrictPrefix_def u u₁).2 ⟨hdur, htake⟩, le_rfl⟩

theorem const_mem_continuousSignalCarrier (c : ℝ) (T : ℝ≥0) :
    RawSignal.const c T ∈ continuousSignalCarrier :=
  ⟨fun _ ↦ c, continuous_const, fun _ ht0 ht ↦ (RawSignal.const_atTime c T ht0 ht).symm⟩

theorem append_const_zero_one_not_mem_continuousSignalCarrier :
    (RawSignal.const (0 : ℝ) 1).append (RawSignal.const (1 : ℝ) 1) ∉
      continuousSignalCarrier := by
  let u₀ : RawSignal ℝ := RawSignal.const 0 1
  let u₁ : RawSignal ℝ := RawSignal.const 1 1
  let w : RawSignal ℝ := u₀.append u₁
  rintro ⟨f, hf_cont, hf_eq⟩
  have hw_dur : w.duration = 2 := by
    dsimp only [w]
    rw [RawSignal.duration_append]
    simp only [u₀, u₁, RawSignal.duration_const]
    norm_num
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) w.duration :=
    ⟨zero_le_one, by rw [hw_dur]; norm_num⟩
  have h1_lt : (1 : ℝ) < w.duration := by rw [hw_dur]; norm_num
  have h1_ge : (u₀.duration : ℝ) ≤ 1 := by simp [u₀]
  have h1_sub : (1 : ℝ) - u₀.duration < u₁.duration := by simp [u₀, u₁]
  have hf_at_one : f ⟨1, h1_mem⟩ = 1 := by
    rw [hf_eq 1 zero_le_one h1_lt,
      RawSignal.append_atTime_of_ge u₀ u₁ zero_le_one h1_ge h1_lt h1_sub]
    simp [u₁]
  let seq : ℕ → Set.Icc (0 : ℝ) w.duration := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), Set.mem_Icc.2 ⟨by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hn
      linarith, by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle : (1 : ℝ) ≤ w.duration := by rw [hw_dur]; norm_num
      linarith⟩⟩
  have hseq_zero : ∀ n : ℕ, f (seq n) = 0 := by
    intro n
    have h0 : 0 ≤ (seq n).1 := (Set.mem_Icc.1 (seq n).2).1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt_u₀ : (seq n).1 < u₀.duration := by
      have hdu₀ : (u₀.duration : ℝ) = 1 := by simp [u₀]
      rw [hdu₀]
      change 1 - 1 / ((n : ℝ) + 2) < 1
      linarith
    have hlt_w : (seq n).1 < w.duration := by
      have hle : (u₀.duration : ℝ) ≤ w.duration := by
        rw [hw_dur]
        simp [u₀]
      exact lt_of_lt_of_le hlt_u₀ hle
    have hseq_eq : seq n = ⟨(seq n).1, Set.mem_Icc.2 ⟨h0, hlt_w.le⟩⟩ := rfl
    rw [hseq_eq, hf_eq (seq n).1 h0 hlt_w,
      RawSignal.append_atTime_of_lt u₀ u₁ h0 hlt_u₀ hlt_w]
    simp [u₀]
  have htend_val : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  have htend_seq : Tendsto seq atTop (𝓝 ⟨1, h1_mem⟩) :=
    tendsto_subtype_rng.2 htend_val
  have htend_f : Tendsto (fun n : ℕ ↦ f (seq n)) atTop (𝓝 (f ⟨1, h1_mem⟩)) :=
    (hf_cont.continuousAt.tendsto).comp htend_seq
  have htend_zero : Tendsto (fun n : ℕ ↦ f (seq n)) atTop (𝓝 (0 : ℝ)) := by
    simp [hseq_zero]
  have hf_zero : f ⟨1, h1_mem⟩ = 0 := tendsto_nhds_unique htend_f htend_zero
  linarith

/-- The continuous signal subspace $\mathcal{U}_C \subset U^*$ is not closed under concatenation. -/
theorem not_closedUnderAppend_continuousSignalCarrier :
    ∃ u₀ u₁ : RawSignal ℝ, u₀ ∈ continuousSignalCarrier ∧ u₁ ∈ continuousSignalCarrier ∧
      u₀.append u₁ ∉ continuousSignalCarrier :=
  ⟨RawSignal.const 0 1, RawSignal.const 1 1, const_mem_continuousSignalCarrier 0 1,
    const_mem_continuousSignalCarrier 1 1, append_const_zero_one_not_mem_continuousSignalCarrier⟩

end ConcatenationLaw

/-! ### Induced trajectory map $\bar p : \mathcal{U} \times Z \to \mathcal{X}$ and continuity -/

section GeneralTrajectoryContinuity

variable {𝒰 Z X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [TopologicalSpace Z]

/-- Given a continuous map $p : \mathcal{U} \times Z \to X$, the induced trajectory map
$\bar p(\bar u, z)(t) = p(\bar u_{< t}, z)$ for $t \in [0, |\bar u|]$. -/
def generalTrajectoryMap [TopologicalSpace X] (p : 𝒰 → Z → X)
    (hp : Continuous (Function.uncurry p)) (u : 𝒰) (z : Z) : Trajectory X where
  duration := ControlSpace.duration u
  toFun t := p (ControlSpace.take u (Real.toNNReal t.1)) z
  continuous_toFun := by
    have hcont : Continuous fun t : Set.Icc (0 : ℝ) (ControlSpace.duration u) ↦
        (ControlSpace.take u (Real.toNNReal t.1), z) :=
      (ControlSpace.continuous_take_comp continuous_const
        (continuous_real_toNNReal.comp continuous_subtype_val)).prodMk continuous_const
    exact hp.comp hcont

@[simp]
theorem duration_generalTrajectoryMap [TopologicalSpace X] (p : 𝒰 → Z → X)
    (hp : Continuous (Function.uncurry p)) (u : 𝒰) (z : Z) :
    (generalTrajectoryMap p hp u z).duration = ControlSpace.duration u := by
  rfl

private lemma take_min_duration (u : 𝒰) (t : ℝ≥0) :
    ControlSpace.take u (min t (ControlSpace.duration u)) = ControlSpace.take u t := by
  rcases le_total t (ControlSpace.duration u) with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, ControlSpace.take_duration, ControlSpace.take_of_ge ht]

@[simp]
theorem generalTrajectoryMap_eval [TopologicalSpace X] (p : 𝒰 → Z → X)
    (hp : Continuous (Function.uncurry p)) (u : 𝒰) (z : Z) (t : ℝ≥0) :
    (generalTrajectoryMap p hp u z).eval t = p (ControlSpace.take u t) z := by
  rw [Trajectory.eval_def]
  dsimp only [generalTrajectoryMap]
  have hmin : min (t : ℝ) (ControlSpace.duration u : ℝ) =
      ((min t (ControlSpace.duration u) : ℝ≥0) : ℝ) :=
    (NNReal.coe_min t (ControlSpace.duration u)).symm
  rw [hmin, Real.toNNReal_coe, take_min_duration]

@[simp]
theorem generalTrajectoryMap_source [TopologicalSpace X] (p : 𝒰 → Z → X)
    (hp : Continuous (Function.uncurry p)) (u : 𝒰) (z : Z) :
    (generalTrajectoryMap p hp u z).source = p ControlSpace.empty z := by
  rw [Trajectory.source_def, generalTrajectoryMap_eval, ControlSpace.take_zero]

@[simp]
theorem generalTrajectoryMap_target [TopologicalSpace X] (p : 𝒰 → Z → X)
    (hp : Continuous (Function.uncurry p)) (u : 𝒰) (z : Z) :
    (generalTrajectoryMap p hp u z).target = p u z := by
  rw [Trajectory.target_def, duration_generalTrajectoryMap, generalTrajectoryMap_eval,
    ControlSpace.take_duration]

/-- Continuity of the induced trajectory map $\bar p : \mathcal{U} \times Z \to \mathcal{X}$
for every metric space $X$ and every continuous $p : \mathcal{U} \times Z \to X$. -/
@[fun_prop]
theorem continuous_generalTrajectoryMap [MetricSpace X] (p : 𝒰 → Z → X)
    (hp : Continuous (Function.uncurry p)) :
    Continuous (Function.uncurry (generalTrajectoryMap p hp)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, z₀⟩
  let T : ℝ≥0 := ControlSpace.duration u₀ + 1
  let W : Set (𝒰 × Z) := {q | (ControlSpace.duration q.1 : ℝ) < T}
  have hW_open : IsOpen W :=
    isOpen_lt (NNReal.continuous_coe.comp (ControlSpace.continuous_duration.comp continuous_fst))
      continuous_const
  have hmem : (u₀, z₀) ∈ W := by
    change (ControlSpace.duration u₀ : ℝ) < (ControlSpace.duration u₀ + 1 : ℝ≥0)
    push_cast
    linarith
  let h : ↥W → ℝ := fun q ↦ max (ControlSpace.duration q.1.1 : ℝ) (ControlSpace.duration u₀ : ℝ)
  have hh : Continuous h :=
    (NNReal.continuous_coe.comp
      (ControlSpace.continuous_duration.comp (continuous_fst.comp continuous_subtype_val))).max
      continuous_const
  have hh_mem : ∀ q : ↥W, 0 ≤ h q ∧ h q ≤ T := by
    intro q
    refine ⟨le_max_of_le_right (NNReal.coe_nonneg _), max_le (le_of_lt q.2) ?_⟩
    change (ControlSpace.duration u₀ : ℝ) ≤ (ControlSpace.duration u₀ + 1 : ℝ≥0)
    push_cast
    linarith
  let f : ↥W × Set.Icc (0 : ℝ) T → ℝ := fun s ↦
    dist (p (ControlSpace.take s.1.1.1 (Real.toNNReal s.2.1)) s.1.1.2)
      (p (ControlSpace.take u₀ (Real.toNNReal s.2.1)) z₀)
  have hf : Continuous f := by
    have hfst_u : Continuous fun s : ↥W × Set.Icc (0 : ℝ) T ↦ s.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hfst_z : Continuous fun s : ↥W × Set.Icc (0 : ℝ) T ↦ s.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have ht_nn : Continuous fun s : ↥W × Set.Icc (0 : ℝ) T ↦ Real.toNNReal s.2.1 :=
      continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd)
    have hp₁ : Continuous fun s : ↥W × Set.Icc (0 : ℝ) T ↦
        p (ControlSpace.take s.1.1.1 (Real.toNNReal s.2.1)) s.1.1.2 :=
      hp.comp ((ControlSpace.continuous_take_comp hfst_u ht_nn).prodMk hfst_z)
    have hp₀ : Continuous fun s : ↥W × Set.Icc (0 : ℝ) T ↦
        p (ControlSpace.take u₀ (Real.toNNReal s.2.1)) z₀ :=
      hp.comp ((ControlSpace.continuous_take_comp continuous_const ht_nn).prodMk continuous_const)
    exact hp₁.dist hp₀
  let g₁ : ↥W → ℝ :=
    fun q ↦ sSup {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ h q ∧ f (q, t) = y}
  have hg₁ : Continuous g₁ := continuous_sSup_Icc_le_real hf hh hh_mem
  let g : ↥W → ℝ :=
    fun q ↦ g₁ q + |(ControlSpace.duration q.1.1 : ℝ) - (ControlSpace.duration u₀ : ℝ)|
  have hg : Continuous g :=
    hg₁.add ((NNReal.continuous_coe.comp
      (ControlSpace.continuous_duration.comp (continuous_fst.comp continuous_subtype_val))).sub
      continuous_const).abs
  let F : 𝒰 × Z → Trajectory X := Function.uncurry (generalTrajectoryMap p hp)
  let G : 𝒰 × Z → ℝ := fun q ↦ dist (F q) (F (u₀, z₀))
  have hG_eq : ∀ q : ↥W, G q.1 = g q := by
    intro q
    let γ₁ : Trajectory X := generalTrajectoryMap p hp q.1.1 q.1.2
    let γ₂ : Trajectory X := generalTrajectoryMap p hp u₀ z₀
    change dist γ₁ γ₂ = g q
    rw [Trajectory.dist_eq_sSup_Icc]
    have hdur1 : γ₁.duration = ControlSpace.duration q.1.1 := rfl
    have hdur2 : γ₂.duration = ControlSpace.duration u₀ := rfl
    rw [hdur1, hdur2]
    congr 1
    let M : ℝ≥0 := max (ControlSpace.duration q.1.1) (ControlSpace.duration u₀)
    have hM_coe : (M : ℝ) = h q := NNReal.coe_max _ _
    have hMT : (M : ℝ) ≤ T := by rw [hM_coe]; exact (hh_mem q).2
    have hset :
        {d : ℝ | ∃ t : Set.Icc (0 : ℝ) M,
          dist (γ₁.eval ⟨t.1, (Set.mem_Icc.1 t.2).1⟩)
            (γ₂.eval ⟨t.1, (Set.mem_Icc.1 t.2).1⟩) = d} =
        {y : ℝ | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ h q ∧ f (q, t) = y} := by
      ext d
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, rfl⟩
        have ht0 : 0 ≤ t.1 := (Set.mem_Icc.1 t.2).1
        have htM : t.1 ≤ M := (Set.mem_Icc.1 t.2).2
        refine ⟨⟨t.1, Set.mem_Icc.2 ⟨ht0, htM.trans hMT⟩⟩, ?_, ?_⟩
        · exact htM.trans_eq hM_coe
        · have hnn : (⟨t.1, (Set.mem_Icc.1 t.2).1⟩ : ℝ≥0) = Real.toNNReal t.1 := by
            ext; exact (Real.coe_toNNReal t.1 ht0).symm
          rw [hnn]
          dsimp only [f, γ₁, γ₂]
          rw [generalTrajectoryMap_eval, generalTrajectoryMap_eval]
      · rintro ⟨t, ht_le, rfl⟩
        have ht0 : 0 ≤ t.1 := (Set.mem_Icc.1 t.2).1
        have htM : t.1 ≤ M := ht_le.trans_eq hM_coe.symm
        refine ⟨⟨t.1, Set.mem_Icc.2 ⟨ht0, htM⟩⟩, ?_⟩
        have hnn : (⟨t.1, (Set.mem_Icc.1 (Set.mem_Icc.2 ⟨ht0, htM⟩)).1⟩ : ℝ≥0) =
            Real.toNNReal t.1 := by
          ext; exact (Real.coe_toNNReal t.1 ht0).symm
        rw [hnn]
        dsimp only [f, γ₁, γ₂]
        rw [generalTrajectoryMap_eval, generalTrajectoryMap_eval]
    exact congrArg sSup hset
  have hG_restrict : W.domRestrict G = g := funext hG_eq
  have hG_on : ContinuousOn G W :=
    continuousOn_iff_continuous_domRestrict.2 (hG_restrict ▸ hg)
  have hG_at : ContinuousAt G (u₀, z₀) := hG_on.continuousAt (hW_open.mem_nhds hmem)
  have hG_zero : G (u₀, z₀) = 0 := dist_self (F (u₀, z₀))
  have htend : Tendsto G (𝓝 (u₀, z₀)) (𝓝 0) := by
    simpa [hG_zero] using hG_at.tendsto
  rw [Metric.continuousAt_iff']
  intro ε hε
  exact htend.eventually (gt_mem_nhds hε)

@[fun_prop]
theorem continuous_generalTrajectoryMap_comp {Y : Type*} [TopologicalSpace Y] [MetricSpace X]
    (p : 𝒰 → Z → X) (hp : Continuous (Function.uncurry p))
    {f : Y → 𝒰} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y ↦ generalTrajectoryMap p hp (f y) (g y) :=
  (continuous_generalTrajectoryMap p hp).comp (hf.prodMk hg)

end GeneralTrajectoryContinuity

/-! ### Trajectory map $\bar p : \mathcal{U} \times X \to \mathcal{X}$ of a path action -/

section PathActionTrajectory

namespace PathAction

variable {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]

/-- The induced trajectory map $\bar p(\bar u, x)(t) = p(\bar u_{< t}, x)$ of a path action
$p : \mathcal{U} \times X \to X$. -/
def trajectoryMap [TopologicalSpace X] (p : PathAction 𝒰 X) (u : 𝒰) (x : X) : Trajectory X :=
  generalTrajectoryMap p p.continuous_uncurry u x

@[simp]
theorem duration_trajectoryMap [TopologicalSpace X] (p : PathAction 𝒰 X) (u : 𝒰) (x : X) :
    (p.trajectoryMap u x).duration = ControlSpace.duration u := by
  rfl

@[simp]
theorem trajectoryMap_eval [TopologicalSpace X] (p : PathAction 𝒰 X) (u : 𝒰) (x : X)
    (t : ℝ≥0) :
    (p.trajectoryMap u x).eval t = p (ControlSpace.take u t) x :=
  generalTrajectoryMap_eval p p.continuous_uncurry u x t

@[simp]
theorem trajectoryMap_source [TopologicalSpace X] (p : PathAction 𝒰 X) (u : 𝒰) (x : X) :
    (p.trajectoryMap u x).source = x := by
  rw [trajectoryMap, generalTrajectoryMap_source, apply_empty]

@[simp]
theorem trajectoryMap_target [TopologicalSpace X] (p : PathAction 𝒰 X) (u : 𝒰) (x : X) :
    (p.trajectoryMap u x).target = p u x :=
  generalTrajectoryMap_target p p.continuous_uncurry u x

@[simp]
theorem trajectoryMap_trivial [TopologicalSpace X] (u : 𝒰) (x : X) :
    (trivial 𝒰 X).trajectoryMap u x = Trajectory.constOfLength x (ControlSpace.duration u) := by
  ext t
  · simp
  · simp

/-- Continuity of the induced trajectory map $\bar p : \mathcal{U} \times X \to \mathcal{X}$
of a path action on a metric space $X$. -/
@[fun_prop]
theorem continuous_trajectoryMap [MetricSpace X] (p : PathAction 𝒰 X) :
    Continuous (Function.uncurry p.trajectoryMap) :=
  continuous_generalTrajectoryMap p p.continuous_uncurry

@[fun_prop]
theorem continuous_trajectoryMap_comp {Z : Type*} [TopologicalSpace Z] [MetricSpace X]
    (p : PathAction 𝒰 X) {f : Z → 𝒰} {g : Z → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ p.trajectoryMap (f z) (g z) :=
  p.continuous_trajectoryMap.comp (hf.prodMk hg)

end PathAction

end PathActionTrajectory

/-! ### Initialized path actions $p : (\mathcal{U}, \varnothing) \to (X, x_0)$ -/

section InitPathActionSection

/-- An initialized path action $p : (\mathcal{U}, \varnothing) \to (X, x_0)$ into a pointed
topological space $(X, x_0)$: a continuous map $p : \mathcal{U} \to X$ satisfying
$p(\varnothing) = x_0$. -/
structure InitPathAction (𝒰 X : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [TopologicalSpace X] (x₀ : X) where
  /-- Underlying continuous map $\mathcal{U} \to X$. -/
  toFun : 𝒰 → X
  /-- Continuity of $p : \mathcal{U} \to X$. -/
  continuous_toFun : Continuous toFun
  /-- Basepoint preservation: $p(\varnothing) = x_0$. -/
  map_empty : toFun ControlSpace.empty = x₀

namespace InitPathAction

/-- The constant initialized path action sending every control signal to the basepoint `x₀`. -/
def const (𝒰 : Type*) {X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [TopologicalSpace X]
    (x₀ : X) : InitPathAction 𝒰 X x₀ where
  toFun _ := x₀
  continuous_toFun := continuous_const
  map_empty := rfl

section

variable {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]

instance instCoeFun [TopologicalSpace X] {x₀ : X} :
    CoeFun (InitPathAction 𝒰 X x₀) (fun _ ↦ 𝒰 → X) where
  coe := toFun

@[ext]
theorem ext [TopologicalSpace X] {x₀ : X} {p₁ p₂ : InitPathAction 𝒰 X x₀}
    (h : ∀ u, p₁ u = p₂ u) : p₁ = p₂ := by
  rcases p₁ with ⟨f₁, hc₁, he₁⟩
  rcases p₂ with ⟨f₂, hc₂, he₂⟩
  have hfun : f₁ = f₂ := funext h
  subst hfun
  rfl

@[simp]
theorem apply_empty [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀) :
    p ControlSpace.empty = x₀ :=
  p.map_empty

@[fun_prop]
theorem continuous_apply [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀) :
    Continuous (p : 𝒰 → X) :=
  p.continuous_toFun

@[fun_prop]
theorem continuous_comp {Z : Type*} [TopologicalSpace Z] [TopologicalSpace X] {x₀ : X}
    (p : InitPathAction 𝒰 X x₀) {f : Z → 𝒰} (hf : Continuous f) :
    Continuous fun z ↦ p (f z) :=
  p.continuous_toFun.comp hf

instance instInhabited [TopologicalSpace X] {x₀ : X} : Inhabited (InitPathAction 𝒰 X x₀) :=
  ⟨const 𝒰 x₀⟩

@[simp]
theorem const_apply [TopologicalSpace X] {x₀ : X} (u : 𝒰) : (const 𝒰 x₀) u = x₀ := by
  rfl

private lemma continuous_uncurry_init [TopologicalSpace X] {x₀ : X}
    (p : InitPathAction 𝒰 X x₀) :
    Continuous (Function.uncurry fun u (_ : Unit) ↦ p u) :=
  p.continuous_toFun.comp continuous_fst

/-- The induced trajectory map $\bar p : \mathcal{U} \to \mathcal{X}$ of an initialized path
action $p : (\mathcal{U}, \varnothing) \to (X, x_0)$, defined by
$\bar p(\bar u)(t) = p(\bar u_{< t})$. -/
def trajectoryMap [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀) (u : 𝒰) :
    Trajectory X :=
  generalTrajectoryMap (fun u (_ : Unit) ↦ p u) (continuous_uncurry_init p) u ()

@[simp]
theorem duration_trajectoryMap [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀)
    (u : 𝒰) :
    (p.trajectoryMap u).duration = ControlSpace.duration u := by
  rfl

@[simp]
theorem trajectoryMap_eval [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀)
    (u : 𝒰) (t : ℝ≥0) :
    (p.trajectoryMap u).eval t = p (ControlSpace.take u t) :=
  generalTrajectoryMap_eval (fun u (_ : Unit) ↦ p u) (continuous_uncurry_init p) u () t

@[simp]
theorem trajectoryMap_source [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀)
    (u : 𝒰) :
    (p.trajectoryMap u).source = x₀ := by
  rw [trajectoryMap, generalTrajectoryMap_source, apply_empty]

@[simp]
theorem trajectoryMap_target [TopologicalSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀)
    (u : 𝒰) :
    (p.trajectoryMap u).target = p u :=
  generalTrajectoryMap_target (fun u (_ : Unit) ↦ p u) (continuous_uncurry_init p) u ()

@[simp]
theorem trajectoryMap_const [TopologicalSpace X] (x₀ : X) (u : 𝒰) :
    (const 𝒰 x₀).trajectoryMap u = Trajectory.constOfLength x₀ (ControlSpace.duration u) := by
  ext t
  · simp
  · simp

/-- Continuity of the induced trajectory map $\bar p : \mathcal{U} \to \mathcal{X}$ of an
initialized path action into a metric space $X$. -/
@[fun_prop]
theorem continuous_trajectoryMap [MetricSpace X] {x₀ : X} (p : InitPathAction 𝒰 X x₀) :
    Continuous p.trajectoryMap :=
  (continuous_generalTrajectoryMap (fun u (_ : Unit) ↦ p u)
    (continuous_uncurry_init p)).comp (continuous_id.prodMk continuous_const)

@[fun_prop]
theorem continuous_trajectoryMap_comp {Z : Type*} [TopologicalSpace Z] [MetricSpace X] {x₀ : X}
    (p : InitPathAction 𝒰 X x₀) {f : Z → 𝒰} (hf : Continuous f) :
    Continuous fun z ↦ p.trajectoryMap (f z) :=
  p.continuous_trajectoryMap.comp hf

end

end InitPathAction

namespace PathAction

variable {𝒰 X : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [TopologicalSpace X]

/-- Restrict a path action $p : \mathcal{U} \times X \to X$ to an initial state $x_0 \in X$,
yielding an initialized path action $p_{x_0}(\bar u) = p(\bar u, x_0)$. -/
def toInitPathAction (p : PathAction 𝒰 X) (x₀ : X) : InitPathAction 𝒰 X x₀ where
  toFun u := p u x₀
  continuous_toFun := p.continuous_apply_signal x₀
  map_empty := p.apply_empty x₀

@[simp]
theorem toInitPathAction_apply (p : PathAction 𝒰 X) (x₀ : X) (u : 𝒰) :
    p.toInitPathAction x₀ u = p u x₀ := by
  rfl

@[simp]
theorem toInitPathAction_trajectoryMap (p : PathAction 𝒰 X) (x₀ : X) (u : 𝒰) :
    (p.toInitPathAction x₀).trajectoryMap u = p.trajectoryMap u x₀ := by
  ext t
  · simp
  · simp

end PathAction

end InitPathActionSection

end Papers.arxiv_2402_18323
