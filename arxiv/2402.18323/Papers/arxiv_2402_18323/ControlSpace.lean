module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Spaces of Control Signals, Branches, and Contractibility

This module formalizes pointwise finite-duration control signals $U^*$, general topological spaces
of control signals $\mathcal{U}$ closed under segmentation and extensive, infinite-horizon branches
$B\mathcal{U}$, and the strong deformation retraction of $\mathcal{U}$ onto $\{\varnothing\}$ under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2402.18323».RawSignal`: finite-duration functions $\bar u : [0, T) \to U$, with
  `empty`, `const`, `take` ($\bar u_{< t}$), `drop` ($\bar u_{\ge t}$), `append` ($\oplus$),
  `IsPrefix` ($\trianglelefteq$), and `IsStrictPrefix` ($\lhd$).
- `Papers.«arxiv-2402.18323».RawSignal.take_append_drop`,
  `Papers.«arxiv-2402.18323».RawSignal.eq_take_and_eq_drop_of_append`,
  `Papers.«arxiv-2402.18323».RawSignal.isStrictPrefix_tree`: segmentation uniqueness and tree-order
  property of $\lhd$.
- `Papers.«arxiv-2402.18323».ControlSpace`, `Papers.«arxiv-2402.18323».ClosedUnderAppend`:
  topological and algebraic interfaces for spaces of control signals $\mathcal{U}$.
- `Papers.«arxiv-2402.18323».TopoSignalSubspace`: subsets $\mathcal{U} \subseteq U^*$ closed under
  segmentation, extensive, and equipped with a topology making $\tau_1$ and $\tau_2$ continuous.
- `Papers.«arxiv-2402.18323».ControlBranch`,
  `Papers.«arxiv-2402.18323».ControlSpace.exists_branch_extending`,
  `Papers.«arxiv-2402.18323».TopoSignalSubspace.branchEquiv`: infinite-horizon branches
  $B\mathcal{U}$, coherent inductive extension of finite signals to branches, and equivalence with
  $\{{\bf u} : \mathbb{R}_{\ge 0} \to U \mid \forall t,\; {\bf u}\!\restriction\![0, t) \in
  \mathcal{U}\}$.
- `Papers.«arxiv-2402.18323».ControlSpace.strongDeformationRetraction`,
  `Papers.«arxiv-2402.18323».ControlSpace.contractibleSpace`,
  `Papers.«arxiv-2402.18323».ControlSpace.simplyConnectedSpace`: strong deformation retraction
  $F(\bar u, t) = \bar u_{< -\ln(t)}$ of $\mathcal{U}$ onto $\{\varnothing\}$ and resulting
  contractibility and simple connectedness.

## Source correspondence

- `main.tex` (`arXiv:2402.18323v1`):
  - Definition `\label{def:PathSpaceBasics}` (lines 571–593) & Remark `\label{rem:Basics}`
    (lines 615–630): `RawSignal`, `RawSignal.take`, `RawSignal.drop`, `RawSignal.append`,
    `RawSignal.IsStrictPrefix`, `RawSignal.take_append_drop`,
    `RawSignal.eq_take_and_eq_drop_of_append`, `RawSignal.isStrictPrefix_tree`.
  - Definition `\label{def:TopoU}` (lines 860–872): `ControlSpace`, `ClosedUnderAppend`,
    `TopoSignalSubspace`.
  - Definition `\label{def:Branches}` (lines 1324–1333): `ControlBranch`,
    `ControlSpace.exists_branch_extending`, `TopoSignalSubspace.branchEquiv`.
  - Lemma `\label{lemma:StrongDeformationRetract}` (lines 1604–1618):
    `ControlSpace.strongDeformationRetraction`,
    `ControlSpace.continuous_strongDeformationRetraction`,
    `ControlSpace.contractibleSpace`, `ControlSpace.simplyConnectedSpace`.

-/

public section

open Filter Set Topology
open scoped NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

/-! ### Pointwise finite-duration control signals `U^*` -/

/-- A pointwise finite-duration signal $\bar u : [0, T) \to U$ of duration
$T \in \mathbb{R}_{\ge 0}$, representing an element of $U^*$. -/
@[ext]
structure RawSignal (U : Type*) where
  /-- Duration $|\bar u| \in \mathbb{R}_{\ge 0}$ of the signal. -/
  duration : ℝ≥0
  /-- Underlying function on $[0, |\bar u|)$. -/
  toFun : Set.Ico (0 : ℝ) duration → U

namespace RawSignal

variable {U : Type*}

/-- Evaluate a raw signal $\bar u$ at time $t \in [0, |\bar u|)$. -/
def atTime (u : RawSignal U) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < u.duration) : U :=
  u.toFun ⟨t, Set.mem_Ico.2 ⟨ht0, ht⟩⟩

theorem atTime_eq_toFun (u : RawSignal U) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < u.duration) :
    u.atTime t ht0 ht = u.toFun ⟨t, Set.mem_Ico.2 ⟨ht0, ht⟩⟩ := by
  rfl

theorem atTime_congr {u v : RawSignal U} (h : u = v) {t : ℝ} (ht0 : 0 ≤ t)
    (htu : t < u.duration) (htv : t < v.duration) :
    u.atTime t ht0 htu = v.atTime t ht0 htv := by
  subst h
  rfl

theorem atTime_time_congr (u : RawSignal U) {t₁ t₂ : ℝ} (ht : t₁ = t₂)
    (ht10 : 0 ≤ t₁) (ht1 : t₁ < u.duration) (ht20 : 0 ≤ t₂) (ht2 : t₂ < u.duration) :
    u.atTime t₁ ht10 ht1 = u.atTime t₂ ht20 ht2 := by
  subst ht
  rfl

/-- Two raw signals are equal iff their durations agree and they agree at every $t < |\bar u|$. -/
theorem ext_iff_forall {u₁ u₂ : RawSignal U} :
    u₁ = u₂ ↔ ∃ hd : u₁.duration = u₂.duration,
      ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < u₁.duration),
        u₁.atTime t ht0 ht1 =
          u₂.atTime t ht0 (ht1.trans_eq (congrArg NNReal.toReal hd)) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ _ ↦ rfl⟩
  · rintro ⟨hd, h⟩
    rcases u₁ with ⟨T₁, f₁⟩
    rcases u₂ with ⟨T₂, f₂⟩
    dsimp only at hd
    subst hd
    congr 1
    ext ⟨t, ht⟩
    exact h t (Set.mem_Ico.1 ht).1 (Set.mem_Ico.1 ht).2

/-- The empty control signal $\varnothing$ of duration $0$. -/
def empty : RawSignal U where
  duration := 0
  toFun t := False.elim (not_lt.2 (Set.mem_Ico.1 t.2).1 (Set.mem_Ico.1 t.2).2)

@[simp]
theorem duration_empty : (empty : RawSignal U).duration = 0 := by
  rfl

/-- Any raw signal of duration $0$ equals `empty`. -/
theorem eq_empty_of_duration_eq_zero {u : RawSignal U} (h : u.duration = 0) : u = empty := by
  refine ext_iff_forall.2 ⟨h, fun t ht0 ht1 ↦ ?_⟩
  exfalso
  have ht1' : t < 0 := ht1.trans_eq (by simp [h])
  exact not_lt.2 ht0 ht1'

@[simp]
theorem duration_eq_zero_iff {u : RawSignal U} : u.duration = 0 ↔ u = empty :=
  ⟨eq_empty_of_duration_eq_zero, fun h ↦ h ▸ duration_empty⟩

/-- Constant signal on $[0, T)$ taking value `u₀`. -/
def const (u₀ : U) (T : ℝ≥0) : RawSignal U where
  duration := T
  toFun _ := u₀

@[simp]
theorem duration_const (u₀ : U) (T : ℝ≥0) : (const u₀ T).duration = T := by
  rfl

@[simp]
theorem const_atTime (u₀ : U) (T : ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < (const u₀ T).duration) :
    (const u₀ T).atTime t ht0 ht = u₀ := by
  rfl

@[simp]
theorem const_zero (u₀ : U) : const u₀ 0 = empty :=
  eq_empty_of_duration_eq_zero (duration_const u₀ 0)

/-- Initial restriction $\bar u_{< t} = \bar u \!\restriction\! [0, t)$ of duration
$\min(t, |\bar u|)$. -/
def take (u : RawSignal U) (t : ℝ≥0) : RawSignal U where
  duration := min t u.duration
  toFun s := u.toFun ⟨s.1, Set.mem_Ico.2 ⟨(Set.mem_Ico.1 s.2).1,
    lt_of_lt_of_le (Set.mem_Ico.1 s.2).2 (NNReal.coe_le_coe.2 (min_le_right _ _))⟩⟩

@[simp]
theorem duration_take (u : RawSignal U) (t : ℝ≥0) :
    (u.take t).duration = min t u.duration := by
  rfl

theorem take_atTime (u : RawSignal U) (t : ℝ≥0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < (u.take t).duration) (hsu : s < u.duration) :
    (u.take t).atTime s hs0 hs = u.atTime s hs0 hsu := by
  rfl

@[simp]
theorem take_zero (u : RawSignal U) : u.take 0 = empty :=
  eq_empty_of_duration_eq_zero (by simp)

@[simp]
theorem empty_take (t : ℝ≥0) : (empty : RawSignal U).take t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

theorem take_of_ge {u : RawSignal U} {t : ℝ≥0} (ht : u.duration ≤ t) : u.take t = u := by
  have hd : (u.take t).duration = u.duration := by simp [min_eq_right ht]
  refine ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  exact take_atTime u t hs0 hs1 (hs1.trans_eq (congrArg NNReal.toReal hd))

@[simp]
theorem take_duration (u : RawSignal U) : u.take u.duration = u :=
  take_of_ge le_rfl

@[simp]
theorem take_take (u : RawSignal U) (s t : ℝ≥0) :
    (u.take s).take t = u.take (min t s) := by
  have hd : ((u.take s).take t).duration = (u.take (min t s)).duration := by simp [min_assoc]
  refine ext_iff_forall.2 ⟨hd, fun r hr0 hr1 ↦ ?_⟩
  have hrs : r < (u.take s).duration := by
    have hr_min : r < ((min t (min s u.duration) : ℝ≥0) : ℝ) := by simpa using hr1
    have hle : min t (min s u.duration) ≤ min s u.duration := min_le_right _ _
    exact lt_of_lt_of_le hr_min (NNReal.coe_le_coe.2 hle)
  have hru : r < u.duration := by
    have hrs' : r < ((min s u.duration : ℝ≥0) : ℝ) := by simpa using hrs
    exact lt_of_lt_of_le hrs' (NNReal.coe_le_coe.2 (min_le_right _ _))
  rw [take_atTime (u.take s) t hr0 hr1 hrs, take_atTime u s hr0 hrs hru,
    take_atTime u (min t s) hr0 (hr1.trans_eq (congrArg NNReal.toReal hd)) hru]

/-- Final segment $\bar u_{\ge t}$ of duration $|\bar u| - t$ (truncated in $\mathbb{R}_{\ge 0}$),
mapping $s \in [0, |\bar u| - t)$ to $\bar u(t + s)$. -/
def drop (u : RawSignal U) (t : ℝ≥0) : RawSignal U where
  duration := u.duration - t
  toFun s := u.toFun ⟨(t : ℝ) + s.1, Set.mem_Ico.2 ⟨add_nonneg (NNReal.coe_nonneg t)
      (Set.mem_Ico.1 s.2).1, by
    have hs_lt : s.1 < ((u.duration - t : ℝ≥0) : ℝ) := (Set.mem_Ico.1 s.2).2
    have hpos : t < u.duration := by
      by_contra hnot
      have hzero : u.duration - t = 0 := tsub_eq_zero_of_le (not_lt.1 hnot)
      have hs0 : 0 ≤ s.1 := (Set.mem_Ico.1 s.2).1
      have : s.1 < 0 := by simpa [hzero] using hs_lt
      linarith
    have hsub : ((u.duration - t : ℝ≥0) : ℝ) = (u.duration : ℝ) - t := NNReal.coe_sub hpos.le
    linarith⟩⟩

@[simp]
theorem duration_drop (u : RawSignal U) (t : ℝ≥0) :
    (u.drop t).duration = u.duration - t := by
  rfl

theorem drop_atTime (u : RawSignal U) (t : ℝ≥0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < (u.drop t).duration) (hadd : (t : ℝ) + s < u.duration) :
    (u.drop t).atTime s hs0 hs =
      u.atTime ((t : ℝ) + s) (add_nonneg (NNReal.coe_nonneg t) hs0) hadd := by
  rfl

@[simp]
theorem drop_zero (u : RawSignal U) : u.drop 0 = u := by
  have hd : (u.drop 0).duration = u.duration := by simp
  refine ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  have hsu : s < u.duration := hs1.trans_eq (congrArg NNReal.toReal hd)
  have hadd : ((0 : ℝ≥0) : ℝ) + s < u.duration := by simpa using hsu
  rw [drop_atTime u 0 hs0 hs1 hadd]
  exact atTime_time_congr u (by simp) _ _ _ _

@[simp]
theorem empty_drop (t : ℝ≥0) : (empty : RawSignal U).drop t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

theorem drop_of_ge {u : RawSignal U} {t : ℝ≥0} (ht : u.duration ≤ t) : u.drop t = empty :=
  eq_empty_of_duration_eq_zero (by simp [tsub_eq_zero_of_le ht])

@[simp]
theorem drop_duration (u : RawSignal U) : u.drop u.duration = empty :=
  drop_of_ge le_rfl

/-- Concatenation $\bar u_1 \oplus \bar u_2$ of two pointwise finite-duration signals. -/
noncomputable def append (u₁ u₂ : RawSignal U) : RawSignal U where
  duration := u₁.duration + u₂.duration
  toFun t :=
    if h : t.1 < u₁.duration then
      u₁.toFun ⟨t.1, Set.mem_Ico.2 ⟨(Set.mem_Ico.1 t.2).1, h⟩⟩
    else
      u₂.toFun ⟨t.1 - u₁.duration, Set.mem_Ico.2 ⟨sub_nonneg.2 (not_lt.1 h), by
        have ht : t.1 < (u₁.duration : ℝ) + u₂.duration := by
          simpa [NNReal.coe_add] using (Set.mem_Ico.1 t.2).2
        linarith⟩⟩

@[simp]
theorem duration_append (u₁ u₂ : RawSignal U) :
    (u₁.append u₂).duration = u₁.duration + u₂.duration := by
  rfl

theorem append_atTime_of_lt (u₁ u₂ : RawSignal U) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < u₁.duration)
    (ht_app : t < (u₁.append u₂).duration) :
    (u₁.append u₂).atTime t ht0 ht_app = u₁.atTime t ht0 ht := by
  dsimp only [atTime, append]
  split_ifs
  rfl

theorem append_atTime_of_ge (u₁ u₂ : RawSignal U) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (u₁.duration : ℝ) ≤ t) (ht_app : t < (u₁.append u₂).duration)
    (ht_sub : t - u₁.duration < u₂.duration) :
    (u₁.append u₂).atTime t ht0 ht_app = u₂.atTime (t - u₁.duration) (sub_nonneg.2 ht) ht_sub := by
  dsimp only [atTime, append]
  split_ifs with h
  · exact False.elim (not_lt.2 ht h)
  · rfl

@[simp]
theorem empty_append (u : RawSignal U) : empty.append u = u := by
  have hd : (empty.append u).duration = u.duration := by simp
  refine ext_iff_forall.2 ⟨hd, fun t ht0 ht1 ↦ ?_⟩
  have htu : t < u.duration := ht1.trans_eq (congrArg NNReal.toReal hd)
  have hge : ((empty : RawSignal U).duration : ℝ) ≤ t := by simpa using ht0
  have hsub : t - (empty : RawSignal U).duration < u.duration := by simpa using htu
  rw [append_atTime_of_ge empty u ht0 hge ht1 hsub]
  exact atTime_time_congr u (by simp) _ _ _ _

@[simp]
theorem append_empty (u : RawSignal U) : u.append empty = u := by
  have hd : (u.append empty).duration = u.duration := by simp
  refine ext_iff_forall.2 ⟨hd, fun t ht0 ht1 ↦ ?_⟩
  have htu : t < u.duration := ht1.trans_eq (congrArg NNReal.toReal hd)
  exact append_atTime_of_lt u empty ht0 htu ht1

@[simp]
theorem take_append_left (u₁ u₂ : RawSignal U) :
    (u₁.append u₂).take u₁.duration = u₁ := by
  have hd : ((u₁.append u₂).take u₁.duration).duration = u₁.duration := by simp
  refine ext_iff_forall.2 ⟨hd, fun t ht0 ht1 ↦ ?_⟩
  have ht1' : t < u₁.duration := ht1.trans_eq (congrArg NNReal.toReal hd)
  have ht_app : t < (u₁.append u₂).duration := by
    rw [duration_append, NNReal.coe_add]
    have h2 : (0 : ℝ) ≤ u₂.duration := NNReal.coe_nonneg u₂.duration
    linarith
  rw [take_atTime (u₁.append u₂) u₁.duration ht0 ht1 ht_app,
    append_atTime_of_lt u₁ u₂ ht0 ht1' ht_app]

@[simp]
theorem drop_append_left (u₁ u₂ : RawSignal U) :
    (u₁.append u₂).drop u₁.duration = u₂ := by
  have hd : ((u₁.append u₂).drop u₁.duration).duration = u₂.duration := by simp
  refine ext_iff_forall.2 ⟨hd, fun s hs0 hs1 ↦ ?_⟩
  have hs1' : s < u₂.duration := hs1.trans_eq (congrArg NNReal.toReal hd)
  have hadd : (u₁.duration : ℝ) + s < (u₁.append u₂).duration := by
    rw [duration_append, NNReal.coe_add]
    linarith
  have hge : (u₁.duration : ℝ) ≤ (u₁.duration : ℝ) + s := le_add_of_nonneg_right hs0
  have hsub : (u₁.duration : ℝ) + s - u₁.duration < u₂.duration := by linarith
  rw [drop_atTime (u₁.append u₂) u₁.duration hs0 hs1 hadd,
    append_atTime_of_ge u₁ u₂ (add_nonneg (NNReal.coe_nonneg u₁.duration) hs0) hge hadd hsub]
  exact atTime_time_congr u₂ (by ring) _ _ _ _

/-- Every signal decomposes as $\bar u = \bar u_{< t} \oplus \bar u_{\ge t}$ for all
$t \in \mathbb{R}_{\ge 0}$. -/
@[simp]
theorem take_append_drop (u : RawSignal U) (t : ℝ≥0) :
    (u.take t).append (u.drop t) = u := by
  have hdur : ((u.take t).append (u.drop t)).duration = u.duration := by
    simp only [duration_append, duration_take, duration_drop]
    rcases le_total t u.duration with ht | ht
    · rw [min_eq_left ht, add_tsub_cancel_of_le ht]
    · rw [min_eq_right ht, tsub_eq_zero_of_le ht, add_zero]
  refine ext_iff_forall.2 ⟨hdur, fun s hs0 hs1 ↦ ?_⟩
  have hsu : s < u.duration := hs1.trans_eq (congrArg NNReal.toReal hdur)
  by_cases hlt : s < (u.take t).duration
  · rw [append_atTime_of_lt (u.take t) (u.drop t) hs0 hlt hs1,
      take_atTime u t hs0 hlt hsu]
  · have hge : ((u.take t).duration : ℝ) ≤ s := not_lt.1 hlt
    have ht_lt_dur : t < u.duration := by
      by_contra hnot
      have hmin : (u.take t).duration = u.duration := by
        simp [min_eq_right (not_lt.1 hnot)]
      have hge' : (u.duration : ℝ) ≤ s := by rwa [hmin] at hge
      linarith
    have htake_eq : (u.take t).duration = t := by simp [min_eq_left ht_lt_dur.le]
    have hge_t : (t : ℝ) ≤ s := by rwa [htake_eq] at hge
    have hsub_lt : s - (u.take t).duration < (u.drop t).duration := by
      rw [htake_eq, duration_drop, NNReal.coe_sub ht_lt_dur.le]
      linarith
    have hadd_lt : (t : ℝ) + (s - (u.take t).duration) < u.duration := by
      rw [htake_eq]
      linarith
    rw [append_atTime_of_ge (u.take t) (u.drop t) hs0 hge hs1 hsub_lt,
      drop_atTime u t (sub_nonneg.2 hge) hsub_lt hadd_lt]
    exact atTime_time_congr u (by rw [htake_eq]; ring) _ _ _ _

/-- Uniqueness of the segmentation $\bar u = \bar u_{< t} \oplus \bar u_{\ge t}$ for
$t \le |\bar u|$. -/
theorem eq_take_and_eq_drop_of_append {u v₁ v₂ : RawSignal U} {t : ℝ≥0}
    (hv₁ : v₁.duration = t) (h : v₁.append v₂ = u) :
    t ≤ u.duration ∧ v₁ = u.take t ∧ v₂ = u.drop t := by
  subst hv₁
  subst h
  refine ⟨le_self_add, ?_, ?_⟩
  · exact (take_append_left v₁ v₂).symm
  · exact (drop_append_left v₁ v₂).symm

/-- Weak prefix relation $\bar u_1 \trianglelefteq \bar u_2$. -/
def IsPrefix (u₁ u₂ : RawSignal U) : Prop :=
  u₁.duration ≤ u₂.duration ∧ u₂.take u₁.duration = u₁

/-- Strict prefix relation $\bar u_1 \lhd \bar u_2$: $|\bar u_1| < |\bar u_2|$ and
$\bar u_2 \!\restriction\! |\bar u_1| = \bar u_1$. -/
def IsStrictPrefix (u₁ u₂ : RawSignal U) : Prop :=
  u₁.duration < u₂.duration ∧ u₂.take u₁.duration = u₁

theorem isPrefix_def (u₁ u₂ : RawSignal U) :
    IsPrefix u₁ u₂ ↔ u₁.duration ≤ u₂.duration ∧ u₂.take u₁.duration = u₁ :=
  Iff.rfl

theorem isStrictPrefix_def (u₁ u₂ : RawSignal U) :
    IsStrictPrefix u₁ u₂ ↔ u₁.duration < u₂.duration ∧ u₂.take u₁.duration = u₁ :=
  Iff.rfl

theorem isPrefix_append_left (u₁ u₂ : RawSignal U) : IsPrefix u₁ (u₁.append u₂) :=
  ⟨le_self_add, take_append_left u₁ u₂⟩

theorem isStrictPrefix_append_left {u₁ u₂ : RawSignal U} (h : 0 < u₂.duration) :
    IsStrictPrefix u₁ (u₁.append u₂) :=
  ⟨lt_add_of_pos_right u₁.duration h, take_append_left u₁ u₂⟩

theorem isStrictPrefix_irrefl (u : RawSignal U) : ¬ IsStrictPrefix u u :=
  fun h ↦ lt_irrefl _ h.1

theorem isStrictPrefix_trans {u₁ u₂ u₃ : RawSignal U}
    (h12 : IsStrictPrefix u₁ u₂) (h23 : IsStrictPrefix u₂ u₃) : IsStrictPrefix u₁ u₃ := by
  refine ⟨h12.1.trans h23.1, ?_⟩
  have htake := congrArg (fun v ↦ v.take u₁.duration) h23.2
  rw [take_take, min_eq_left h12.1.le, h12.2] at htake
  exact htake

/-- Tree-order property of $\lhd$: any two strict prefixes of a common signal `w` are comparable
under $\lhd$ or equal, so $\lhd$-incompatible signals have no common $\lhd$-extension. -/
theorem isStrictPrefix_tree {u₁ u₂ w : RawSignal U}
    (h₁ : IsStrictPrefix u₁ w) (h₂ : IsStrictPrefix u₂ w) :
    IsStrictPrefix u₁ u₂ ∨ u₁ = u₂ ∨ IsStrictPrefix u₂ u₁ := by
  rcases lt_trichotomy u₁.duration u₂.duration with hlt | heq | hgt
  · refine Or.inl ⟨hlt, ?_⟩
    have h := congrArg (fun v ↦ v.take u₁.duration) h₂.2
    rw [take_take, min_eq_left hlt.le, h₁.2] at h
    exact h.symm
  · refine Or.inr (Or.inl ?_)
    rw [← h₁.2, ← h₂.2, heq]
  · refine Or.inr (Or.inr ⟨hgt, ?_⟩)
    have h := congrArg (fun v ↦ v.take u₂.duration) h₁.2
    rw [take_take, min_eq_left hgt.le, h₂.2] at h
    exact h.symm

end RawSignal

/-! ### Topological control spaces and branches -/

/-- A topological space of control signals $\mathcal{U}$ equipped with empty signal $\varnothing$,
duration $|\cdot|$, segmentation $(\bar u_{< t}, \bar u_{\ge t})$, extensiveness, and continuity of
$\tau_1 : \bar u \mapsto |\bar u|$ and $\tau_2 : (\bar u, t) \mapsto \bar u_{< t}$. -/
class ControlSpace (𝒰 : Type*) [TopologicalSpace 𝒰] where
  /-- The empty control signal $\varnothing$ of duration $0$. -/
  empty : 𝒰
  /-- Duration $|\bar u| \in \mathbb{R}_{\ge 0}$ (`τ₁`). -/
  duration : 𝒰 → ℝ≥0
  /-- Initial segment $\bar u_{< t}$ (`τ₂`). -/
  take : 𝒰 → ℝ≥0 → 𝒰
  /-- Final segment $\bar u_{\ge t}$. -/
  drop : 𝒰 → ℝ≥0 → 𝒰
  /-- The empty signal has duration `0`. -/
  duration_empty : duration empty = 0
  /-- The empty signal is the unique signal of duration `0`. -/
  eq_empty_of_duration_eq_zero : ∀ {u : 𝒰}, duration u = 0 → u = empty
  /-- Duration of initial restriction $\bar u_{< t}$. -/
  duration_take : ∀ (u : 𝒰) (t : ℝ≥0), duration (take u t) = min t (duration u)
  /-- Duration of final segment $\bar u_{\ge t}$. -/
  duration_drop : ∀ (u : 𝒰) (t : ℝ≥0), duration (drop u t) = duration u - t
  /-- Final segment at time `0` leaves $\bar u$ unchanged. -/
  drop_zero : ∀ u : 𝒰, drop u 0 = u
  /-- Restricting past $|\bar u|$ leaves $\bar u$ unchanged. -/
  take_of_ge : ∀ {u : 𝒰} {t : ℝ≥0}, duration u ≤ t → take u t = u
  /-- Iterated initial restriction takes the minimum cutoff time. -/
  take_take : ∀ (u : 𝒰) (s t : ℝ≥0), take (take u s) t = take u (min t s)
  /-- Extensiveness: every signal admits a strict extension of duration $\ge |\bar u| + 1$. -/
  exists_extension : ∀ u : 𝒰, ∃ u₁ : 𝒰, duration u + 1 ≤ duration u₁ ∧ take u₁ (duration u) = u
  /-- Continuity of $\tau_1 : \bar u \mapsto |\bar u|$. -/
  continuous_duration : Continuous duration
  /-- Continuity of $\tau_2 : (\bar u, t) \mapsto \bar u_{< t}$. -/
  continuous_take : Continuous (Function.uncurry take)

/-- Extension of `ControlSpace 𝒰` for control signal spaces closed under concatenation $\oplus$. -/
class ClosedUnderAppend (𝒰 : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰] where
  /-- Concatenation $\bar u_0 \oplus \bar u_1$ of control signals. -/
  append : 𝒰 → 𝒰 → 𝒰
  /-- Duration of $\bar u_0 \oplus \bar u_1$ is $|\bar u_0| + |\bar u_1|$. -/
  duration_append : ∀ u₀ u₁ : 𝒰,
    ControlSpace.duration (append u₀ u₁) = ControlSpace.duration u₀ + ControlSpace.duration u₁
  /-- Initial segment of $\bar u_0 \oplus \bar u_1$ at $|\bar u_0|$ recovers $\bar u_0$. -/
  take_append_left : ∀ u₀ u₁ : 𝒰,
    ControlSpace.take (append u₀ u₁) (ControlSpace.duration u₀) = u₀
  /-- Final segment of $\bar u_0 \oplus \bar u_1$ at $|\bar u_0|$ recovers $\bar u_1$. -/
  drop_append_left : ∀ u₀ u₁ : 𝒰,
    ControlSpace.drop (append u₀ u₁) (ControlSpace.duration u₀) = u₁
  /-- Recombining $\bar u_{< t} \oplus \bar u_{\ge t}$ recovers $\bar u$. -/
  take_append_drop : ∀ (u : 𝒰) (t : ℝ≥0),
    append (ControlSpace.take u t) (ControlSpace.drop u t) = u

namespace ControlSpace

section General

variable {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]

instance instInhabited : Inhabited 𝒰 := ⟨empty⟩

@[simp]
theorem duration_empty_eq : duration (empty : 𝒰) = 0 :=
  duration_empty

@[simp]
theorem duration_eq_zero_iff {u : 𝒰} : duration u = 0 ↔ u = empty :=
  ⟨eq_empty_of_duration_eq_zero, fun h ↦ h ▸ duration_empty⟩

@[simp]
theorem duration_take_eq (u : 𝒰) (t : ℝ≥0) : duration (take u t) = min t (duration u) :=
  duration_take u t

@[simp]
theorem duration_drop_eq (u : 𝒰) (t : ℝ≥0) : duration (drop u t) = duration u - t :=
  duration_drop u t

@[simp]
theorem drop_zero_eq (u : 𝒰) : drop u 0 = u :=
  drop_zero u

@[simp]
theorem take_zero (u : 𝒰) : take u 0 = empty :=
  eq_empty_of_duration_eq_zero (by simp)

@[simp]
theorem empty_take (t : ℝ≥0) : take (empty : 𝒰) t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

@[simp]
theorem take_duration (u : 𝒰) : take u (duration u) = u :=
  take_of_ge le_rfl

@[simp]
theorem take_take_eq (u : 𝒰) (s t : ℝ≥0) : take (take u s) t = take u (min t s) :=
  take_take u s t

theorem drop_of_ge {u : 𝒰} {t : ℝ≥0} (ht : duration u ≤ t) : drop u t = empty :=
  eq_empty_of_duration_eq_zero (by simp [tsub_eq_zero_of_le ht])

@[simp]
theorem drop_duration (u : 𝒰) : drop u (duration u) = empty :=
  drop_of_ge le_rfl

@[simp]
theorem empty_drop (t : ℝ≥0) : drop (empty : 𝒰) t = empty :=
  eq_empty_of_duration_eq_zero (by simp)

/-- Strict prefix relation $\bar u_1 \lhd \bar u_2$ in an abstract `ControlSpace`. -/
def IsStrictPrefix (u₁ u₂ : 𝒰) : Prop :=
  duration u₁ < duration u₂ ∧ take u₂ (duration u₁) = u₁

theorem isStrictPrefix_def (u₁ u₂ : 𝒰) :
    IsStrictPrefix u₁ u₂ ↔ duration u₁ < duration u₂ ∧ take u₂ (duration u₁) = u₁ :=
  Iff.rfl

/-- Every signal in $\mathcal{U}$ admits a strict $\lhd$-extension of duration at least
$|\bar u| + 1$. -/
theorem exists_strictPrefix (u : 𝒰) :
    ∃ u₁ : 𝒰, IsStrictPrefix u u₁ ∧ duration u + 1 ≤ duration u₁ := by
  obtain ⟨u₁, hlen, htake⟩ := exists_extension u
  have hlt : duration u < duration u₁ := lt_of_lt_of_le (lt_add_one (duration u)) hlen
  exact ⟨u₁, ⟨hlt, htake⟩, hlen⟩

@[fun_prop]
theorem continuous_take_comp {Z : Type*} [TopologicalSpace Z]
    {f : Z → 𝒰} {g : Z → ℝ≥0} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ take (f z) (g z) :=
  continuous_take.comp (hf.prodMk hg)

end General

end ControlSpace

namespace ClosedUnderAppend

variable {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [ClosedUnderAppend 𝒰]

@[simp]
theorem duration_append_eq (u₀ u₁ : 𝒰) :
    ControlSpace.duration (append u₀ u₁) =
      ControlSpace.duration u₀ + ControlSpace.duration u₁ :=
  duration_append u₀ u₁

@[simp]
theorem take_append_left_eq (u₀ u₁ : 𝒰) :
    ControlSpace.take (append u₀ u₁) (ControlSpace.duration u₀) = u₀ :=
  take_append_left u₀ u₁

@[simp]
theorem drop_append_left_eq (u₀ u₁ : 𝒰) :
    ControlSpace.drop (append u₀ u₁) (ControlSpace.duration u₀) = u₁ :=
  drop_append_left u₀ u₁

@[simp]
theorem take_append_drop_eq (u : 𝒰) (t : ℝ≥0) :
    append (ControlSpace.take u t) (ControlSpace.drop u t) = u :=
  take_append_drop u t

@[simp]
theorem empty_append (u : 𝒰) : append ControlSpace.empty u = u := by
  have h := take_append_drop u 0
  simpa using h

@[simp]
theorem append_empty (u : 𝒰) : append u ControlSpace.empty = u := by
  have h := take_append_drop u (ControlSpace.duration u)
  simpa using h

end ClosedUnderAppend

/-! ### Branches through a control space ($B\mathcal{U}$) -/

/-- An infinite-horizon branch ${\bf u} \in B\mathcal{U}$ through a control space $\mathcal{U}$,
represented canonically as a coherent family of prefixes ${\bf u}_{< t} \in \mathcal{U}$ for
$t \in \mathbb{R}_{\ge 0}$ satisfying $|{\bf u}_{< t}| = t$ and
$({\bf u}_{< s})_{< t} = {\bf u}_{< t}$ for $t \le s$. -/
@[ext]
structure ControlBranch (𝒰 : Type*) [TopologicalSpace 𝒰] [ControlSpace 𝒰] where
  /-- Prefix ${\bf u}_{< t} \in \mathcal{U}$ of duration $t$. -/
  prefixAt : ℝ≥0 → 𝒰
  /-- Prefix at $t$ has duration $t$. -/
  duration_prefixAt : ∀ t : ℝ≥0, ControlSpace.duration (prefixAt t) = t
  /-- Coherence under initial restriction: $({\bf u}_{< s})_{< t} = {\bf u}_{< t}$ for $t \le s$. -/
  take_prefixAt_of_le : ∀ {t s : ℝ≥0}, t ≤ s → ControlSpace.take (prefixAt s) t = prefixAt t

namespace ControlBranch

variable {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]

@[simp]
theorem duration_prefixAt_eq (b : ControlBranch 𝒰) (t : ℝ≥0) :
    ControlSpace.duration (b.prefixAt t) = t :=
  b.duration_prefixAt t

@[simp]
theorem prefixAt_zero (b : ControlBranch 𝒰) : b.prefixAt 0 = ControlSpace.empty :=
  ControlSpace.eq_empty_of_duration_eq_zero (b.duration_prefixAt 0)

@[simp]
theorem take_prefixAt (b : ControlBranch 𝒰) (s t : ℝ≥0) :
    ControlSpace.take (b.prefixAt s) t = b.prefixAt (min t s) := by
  rcases le_total t s with h | h
  · rw [min_eq_left h]
    exact b.take_prefixAt_of_le h
  · rw [min_eq_right h]
    exact ControlSpace.take_of_ge ((b.duration_prefixAt s).trans_le h)

/-- Window slice ${\bf u} \!\restriction\! [t, t + d)$ of duration $d$ extracted from a branch
${\bf u} \in B\mathcal{U}$ via `drop (b.prefixAt (t + d)) t`. -/
def window (b : ControlBranch 𝒰) (t d : ℝ≥0) : 𝒰 :=
  ControlSpace.drop (b.prefixAt (t + d)) t

@[simp]
theorem duration_window (b : ControlBranch 𝒰) (t d : ℝ≥0) :
    ControlSpace.duration (b.window t d) = d := by
  simp [window]

end ControlBranch

namespace ControlSpace

section BranchExtension

variable {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]

private noncomputable def extensionChain (u : 𝒰) : ℕ → 𝒰
  | 0 => u
  | n + 1 => (exists_extension (extensionChain u n)).choose

private lemma extensionChain_step (u : 𝒰) (n : ℕ) :
    duration (extensionChain u n) + 1 ≤ duration (extensionChain u (n + 1)) ∧
      take (extensionChain u (n + 1)) (duration (extensionChain u n)) = extensionChain u n :=
  (exists_extension (extensionChain u n)).choose_spec

private lemma duration_extensionChain_ge (u : 𝒰) (n : ℕ) :
    duration u + n ≤ duration (extensionChain u n) := by
  induction n with
  | zero => simp [extensionChain]
  | succ n ih =>
    have hstep := (extensionChain_step u n).1
    calc
      duration u + ↑(n + 1) = (duration u + n) + 1 := by push_cast; ring
      _ ≤ duration (extensionChain u n) + 1 := add_le_add ih le_rfl
      _ ≤ duration (extensionChain u (n + 1)) := hstep

private lemma take_extensionChain_of_le (u : 𝒰) {m n : ℕ} (hmn : m ≤ n) :
    take (extensionChain u n) (duration (extensionChain u m)) = extensionChain u m := by
  induction hmn with
  | refl => exact take_duration _
  | @step k hmk ih =>
    have hstep := (extensionChain_step u k).2
    have hdur : duration (extensionChain u m) ≤ duration (extensionChain u k) := by
      rw [← ih, duration_take]
      exact min_le_right (duration (extensionChain u m)) (duration (extensionChain u k))
    calc
      take (extensionChain u (k + 1)) (duration (extensionChain u m))
          = take (take (extensionChain u (k + 1)) (duration (extensionChain u k)))
              (duration (extensionChain u m)) := by
            rw [take_take, min_eq_left hdur]
      _ = take (extensionChain u k) (duration (extensionChain u m)) := by rw [hstep]
      _ = extensionChain u m := ih

private lemma take_extensionChain_coherent (u : 𝒰) {t : ℝ≥0} {m n : ℕ}
    (hm : t ≤ duration (extensionChain u m)) (hn : t ≤ duration (extensionChain u n)) :
    take (extensionChain u m) t = take (extensionChain u n) t := by
  rcases le_total m n with hmn | hnm
  · calc
      take (extensionChain u m) t
          = take (take (extensionChain u n) (duration (extensionChain u m))) t := by
            rw [take_extensionChain_of_le u hmn]
      _ = take (extensionChain u n) t := by
            rw [take_take, min_eq_left hm]
  · calc
      take (extensionChain u m) t
          = take (extensionChain u m) (min t (duration (extensionChain u n))) := by
            rw [min_eq_left hn]
      _ = take (take (extensionChain u m) (duration (extensionChain u n))) t := by
            rw [take_take]
      _ = take (extensionChain u n) t := by
            rw [take_extensionChain_of_le u hnm]

/-- Coherent inductive construction of an infinite-horizon branch ${\bf u} \in B\mathcal{U}$
extending a given finite signal $\bar u \in \mathcal{U}$, so ${\bf u}_{< |\bar u|} = \bar u$. -/
noncomputable def branchExtending (u : 𝒰) : ControlBranch 𝒰 where
  prefixAt t := take (extensionChain u ⌈t⌉₊) t
  duration_prefixAt t := by
    have ht : t ≤ duration (extensionChain u ⌈t⌉₊) :=
      (Nat.le_ceil t).trans (le_add_self.trans (duration_extensionChain_ge u ⌈t⌉₊))
    rw [duration_take, min_eq_left ht]
  take_prefixAt_of_le {t s} hts := by
    have hs : s ≤ duration (extensionChain u ⌈s⌉₊) :=
      (Nat.le_ceil s).trans (le_add_self.trans (duration_extensionChain_ge u ⌈s⌉₊))
    have ht : t ≤ duration (extensionChain u ⌈t⌉₊) :=
      (Nat.le_ceil t).trans (le_add_self.trans (duration_extensionChain_ge u ⌈t⌉₊))
    rw [take_take, min_eq_left hts]
    exact take_extensionChain_coherent u (hts.trans hs) ht

@[simp]
theorem branchExtending_prefixAt_duration (u : 𝒰) :
    (branchExtending u).prefixAt (duration u) = u := by
  change take (extensionChain u ⌈duration u⌉₊) (duration u) = u
  have h0 : duration u ≤ duration (extensionChain u 0) := le_rfl
  have hc : duration u ≤ duration (extensionChain u ⌈duration u⌉₊) :=
    (Nat.le_ceil (duration u)).trans
      (le_add_self.trans (duration_extensionChain_ge u ⌈duration u⌉₊))
  rw [take_extensionChain_coherent u hc h0]
  exact take_duration u

/-- Every finite control signal $\bar u \in \mathcal{U}$ extends to a branch
${\bf u} \in B\mathcal{U}$ satisfying ${\bf u}_{< |\bar u|} = \bar u$. -/
theorem exists_branch_extending (u : 𝒰) :
    ∃ b : ControlBranch 𝒰, b.prefixAt (duration u) = u :=
  ⟨branchExtending u, branchExtending_prefixAt_duration u⟩

end BranchExtension

/-! ### Strong deformation retraction and contractibility of $\mathcal{U}$ -/

section Contractibility

variable {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]

/-- Cutoff function $\theta(t) = -\ln(t)$ on $(0, 1]$ mapped into $\mathbb{R}_{\ge 0}$. -/
private noncomputable def negLogCutoff (t : ℝ) : ℝ≥0 :=
  Real.toNNReal (-Real.log t)

/-- The strong deformation retraction $F : I \times \mathcal{U} \to \mathcal{U}$ of $\mathcal{U}$
onto $\{\varnothing\}$ from Lemma `\label{lemma:StrongDeformationRetract}`, defined by
$F(0, \bar u) = \bar u$ and $F(t, \bar u) = \bar u_{< -\ln(t)}$ for $t \in (0, 1]$. -/
noncomputable def strongDeformationRetraction (p : I × 𝒰) : 𝒰 :=
  if (p.1 : ℝ) = 0 then p.2 else take p.2 (negLogCutoff p.1)

theorem strongDeformationRetraction_zero (u : 𝒰) :
    strongDeformationRetraction (0, u) = u := by
  simp [strongDeformationRetraction]

theorem strongDeformationRetraction_one (u : 𝒰) :
    strongDeformationRetraction (1, u) = empty := by
  simp [strongDeformationRetraction, negLogCutoff]

theorem strongDeformationRetraction_empty (t : I) :
    strongDeformationRetraction (t, (empty : 𝒰)) = empty := by
  by_cases ht : (t : ℝ) = 0
  · simp [strongDeformationRetraction, ht]
  · simp [strongDeformationRetraction, ht]

/-- Continuity of $F(t, \bar u) = \bar u_{< -\ln(t)}$ on $I \times \mathcal{U}$. -/
theorem continuous_strongDeformationRetraction :
    Continuous (strongDeformationRetraction (𝒰 := 𝒰)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, u₀⟩
  by_cases ht₀ : (t₀ : ℝ) = 0
  · let R : ℝ := (duration u₀ : ℝ) + 1
    let W₁ : Set (I × 𝒰) := {p | (p.1 : ℝ) < Real.exp (-R)}
    let W₂ : Set (I × 𝒰) := {p | (duration p.2 : ℝ) < R}
    have hW₁ : IsOpen W₁ :=
      isOpen_lt (continuous_subtype_val.comp (continuous_fst (X := I) (Y := 𝒰))) continuous_const
    have hW₂ : IsOpen W₂ :=
      isOpen_lt
        (NNReal.continuous_coe.comp (continuous_duration.comp (continuous_snd (X := I) (Y := 𝒰))))
        continuous_const
    have hW_open : IsOpen (W₁ ∩ W₂) := hW₁.inter hW₂
    have hmem : (t₀, u₀) ∈ W₁ ∩ W₂ := by
      refine ⟨?_, ?_⟩
      · change (t₀ : ℝ) < Real.exp (-R)
        rw [ht₀]
        exact Real.exp_pos (-R)
      · change (duration u₀ : ℝ) < (duration u₀ : ℝ) + 1
        linarith
    have heq : Set.EqOn (strongDeformationRetraction (𝒰 := 𝒰)) Prod.snd (W₁ ∩ W₂) := by
      rintro ⟨t, u⟩ ⟨ht_exp, hu_dur⟩
      dsimp only [strongDeformationRetraction]
      split_ifs with ht
      · rfl
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne (Set.mem_Icc.1 t.2).1 (Ne.symm ht)
        have hlog : Real.log (t : ℝ) < -R :=
          (Real.log_lt_iff_lt_exp ht_pos).2 ht_exp
        have hR_lt : R < -Real.log (t : ℝ) := by linarith
        have hdur_le : duration u ≤ negLogCutoff t := by
          rw [← NNReal.coe_le_coe]
          have hnn : 0 ≤ -Real.log (t : ℝ) := by
            have hR_pos : 0 < R :=
              add_pos_of_nonneg_of_pos (NNReal.coe_nonneg (duration u₀)) zero_lt_one
            linarith
          simp only [negLogCutoff, Real.coe_toNNReal _ hnn]
          exact le_of_lt (lt_trans hu_dur hR_lt)
        exact take_of_ge hdur_le
    exact continuous_snd.continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hmem) heq)
  · let Upos : Set (I × 𝒰) := {p | (p.1 : ℝ) ≠ 0}
    have hU_open : IsOpen Upos :=
      isOpen_ne_fun
        (continuous_subtype_val.comp (continuous_fst (X := I) (Y := 𝒰))) continuous_const
    have hmem : (t₀, u₀) ∈ Upos := ht₀
    have hcont_on : ContinuousOn (fun p : I × 𝒰 ↦ take p.2 (negLogCutoff p.1)) Upos := by
      refine continuous_take.comp_continuousOn (continuousOn_snd.prodMk ?_)
      refine continuous_real_toNNReal.comp_continuousOn ?_
      exact ContinuousOn.neg
        (Real.continuousOn_log.comp (continuous_subtype_val.comp continuous_fst).continuousOn
          fun p hp ↦ hp)
    have heq : Set.EqOn (strongDeformationRetraction (𝒰 := 𝒰))
        (fun p : I × 𝒰 ↦ take p.2 (negLogCutoff p.1)) Upos := by
      rintro ⟨t, u⟩ ht
      dsimp only [strongDeformationRetraction]
      split_ifs with h
      · exact False.elim (ht h)
      · rfl
    exact (hcont_on.congr heq).continuousAt (hU_open.mem_nhds hmem)

/-- Every control space $\mathcal{U}$ is contractible
(Lemma `\label{lemma:StrongDeformationRetract}`). -/
theorem contractibleSpace : ContractibleSpace 𝒰 := by
  refine (contractible_iff_id_nullhomotopic 𝒰).2 ⟨empty, ⟨{
    toFun := strongDeformationRetraction
    continuous_toFun := continuous_strongDeformationRetraction
    map_zero_left := strongDeformationRetraction_zero
    map_one_left := strongDeformationRetraction_one }⟩⟩

instance instContractibleSpace : ContractibleSpace 𝒰 :=
  contractibleSpace

/-- Every control space $\mathcal{U}$ is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace 𝒰 :=
  inferInstance

/-- Every control space $\mathcal{U}$ is path-connected. -/
theorem pathConnectedSpace : PathConnectedSpace 𝒰 :=
  inferInstance

end Contractibility

end ControlSpace

/-! ### Concrete topological subspaces `𝒰 ⊆ U*` (`def:TopoU`) -/

/-- A subset $\mathcal{U} \subseteq U^*$ closed under segmentation, extensive, and equipped with a
topology making $\tau_1 : \bar u \mapsto |\bar u|$ and $\tau_2 : (\bar u, t) \mapsto \bar u_{< t}$
continuous (Definition `\label{def:TopoU}`). -/
structure TopoSignalSubspace (U : Type*) where
  /-- The underlying subset $\mathcal{U} \subseteq U^*$. -/
  carrier : Set (RawSignal U)
  /-- Nonemptiness of $\mathcal{U}$ (equivalently $\varnothing \in \mathcal{U}$ by closure under
  segmentation). -/
  empty_mem : RawSignal.empty ∈ carrier
  /-- Closure under initial restriction $\bar u_{< t}$. -/
  take_mem : ∀ {u : RawSignal U}, u ∈ carrier → ∀ t : ℝ≥0, u.take t ∈ carrier
  /-- Closure under final restriction $\bar u_{\ge t}$. -/
  drop_mem : ∀ {u : RawSignal U}, u ∈ carrier → ∀ t : ℝ≥0, u.drop t ∈ carrier
  /-- Extensiveness: every $\bar u \in \mathcal{U}$ extends strictly by duration at least `1`. -/
  extensive : ∀ u ∈ carrier, ∃ u₁ ∈ carrier,
    RawSignal.IsStrictPrefix u u₁ ∧ u.duration + 1 ≤ u₁.duration
  /-- Topology on the carrier subtype $\mathcal{U}$. -/
  topology : TopologicalSpace carrier
  /-- Continuity of $\tau_1 : \bar u \mapsto |\bar u|$ with respect to `topology`. -/
  continuous_duration : @Continuous carrier ℝ≥0 topology inferInstance (fun u ↦ u.1.duration)
  /-- Continuity of $\tau_2 : (\bar u, t) \mapsto \bar u_{< t}$ with respect to `topology`. -/
  continuous_take : @Continuous (carrier × ℝ≥0) carrier
    (@instTopologicalSpaceProd carrier ℝ≥0 topology inferInstance) topology
    (fun p ↦ ⟨p.1.1.take p.2, take_mem p.1.2 p.2⟩)

namespace TopoSignalSubspace

variable {U : Type*}

/-- Element type of a `TopoSignalSubspace U`. -/
abbrev Elem (S : TopoSignalSubspace U) : Type _ := S.carrier

instance instTopologicalSpaceElem (S : TopoSignalSubspace U) : TopologicalSpace S.Elem :=
  S.topology

instance instControlSpaceElem (S : TopoSignalSubspace U) : ControlSpace S.Elem where
  empty := ⟨RawSignal.empty, S.empty_mem⟩
  duration u := u.1.duration
  take u t := ⟨u.1.take t, S.take_mem u.2 t⟩
  drop u t := ⟨u.1.drop t, S.drop_mem u.2 t⟩
  duration_empty := RawSignal.duration_empty
  eq_empty_of_duration_eq_zero h := Subtype.ext (RawSignal.eq_empty_of_duration_eq_zero h)
  duration_take u t := RawSignal.duration_take u.1 t
  duration_drop u t := RawSignal.duration_drop u.1 t
  drop_zero u := Subtype.ext (RawSignal.drop_zero u.1)
  take_of_ge ht := Subtype.ext (RawSignal.take_of_ge ht)
  take_take u s t := Subtype.ext (RawSignal.take_take u.1 s t)
  exists_extension u := by
    obtain ⟨u₁, hu₁, hpre, hlen⟩ := S.extensive u.1 u.2
    exact ⟨⟨u₁, hu₁⟩, hlen, Subtype.ext hpre.2⟩
  continuous_duration := S.continuous_duration
  continuous_take := S.continuous_take

/-- Restrict an infinite-horizon function $f : \mathbb{R}_{\ge 0} \to U$ to $[0, t)$ as a
`RawSignal U`. -/
noncomputable def prefixSignalOfFn (f : ℝ≥0 → U) (t : ℝ≥0) : RawSignal U where
  duration := t
  toFun s := f (Real.toNNReal s.1)

@[simp]
theorem duration_prefixSignalOfFn (f : ℝ≥0 → U) (t : ℝ≥0) :
    (prefixSignalOfFn f t).duration = t := by
  rfl

theorem prefixSignalOfFn_atTime (f : ℝ≥0 → U) (t : ℝ≥0) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < (prefixSignalOfFn f t).duration) :
    (prefixSignalOfFn f t).atTime s hs0 hs = f (Real.toNNReal s) := by
  rfl

private lemma coe_lt_prefixAt_succ {S : TopoSignalSubspace U}
    (b : ControlBranch S.Elem) (t : ℝ≥0) :
    (t : ℝ) < (b.prefixAt (t + 1)).1.duration := by
  have hd : (b.prefixAt (t + 1)).1.duration = t + 1 := b.duration_prefixAt (t + 1)
  rw [hd]
  exact_mod_cast lt_add_one t

private def branchFn {S : TopoSignalSubspace U} (b : ControlBranch S.Elem) (t : ℝ≥0) : U :=
  (b.prefixAt (t + 1)).1.atTime t (NNReal.coe_nonneg t) (coe_lt_prefixAt_succ b t)

private lemma prefixSignalOfFn_branchFn {S : TopoSignalSubspace U}
    (b : ControlBranch S.Elem) (T : ℝ≥0) :
    prefixSignalOfFn (branchFn b) T = (b.prefixAt T).1 := by
  have hd : (prefixSignalOfFn (branchFn b) T).duration = (b.prefixAt T).1.duration :=
    (duration_prefixSignalOfFn _ T).trans (b.duration_prefixAt T).symm
  refine RawSignal.ext_iff_forall.2 ⟨hd, fun s hs0 hsT ↦ ?_⟩
  rw [prefixSignalOfFn_atTime]
  dsimp only [branchFn]
  let s_nn : ℝ≥0 := Real.toNNReal s
  have hs_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs0
  let M : ℝ≥0 := max T (s_nn + 1)
  have hTM : T ≤ M := le_max_left _ _
  have hsM : s_nn + 1 ≤ M := le_max_right _ _
  have h1 : (b.prefixAt T).1 = (b.prefixAt M).1.take T :=
    congrArg Subtype.val (b.take_prefixAt_of_le hTM).symm
  have h2 : (b.prefixAt (s_nn + 1)).1 = (b.prefixAt M).1.take (s_nn + 1) :=
    congrArg Subtype.val (b.take_prefixAt_of_le hsM).symm
  have hs_lt_M : s < (b.prefixAt M).1.duration := by
    have hdM : (b.prefixAt M).1.duration = M := b.duration_prefixAt M
    have hlt : s_nn < M := (lt_add_one s_nn).trans_le hsM
    have hlt_real : (s_nn : ℝ) < (M : ℝ) := by exact_mod_cast hlt
    rw [hdM, ← hs_coe]
    exact hlt_real
  have hs_lt_succ : s < (b.prefixAt (s_nn + 1)).1.duration := by
    rw [← hs_coe]
    exact coe_lt_prefixAt_succ b s_nn
  have hs_lt_take2 : s < ((b.prefixAt M).1.take (s_nn + 1)).duration :=
    hs_lt_succ.trans_eq (congrArg (fun v ↦ (v.duration : ℝ)) h2)
  have hs_lt_T : s < (b.prefixAt T).1.duration :=
    hsT.trans_eq (congrArg NNReal.toReal hd)
  have hs_lt_take1 : s < ((b.prefixAt M).1.take T).duration :=
    hs_lt_T.trans_eq (congrArg (fun v ↦ (v.duration : ℝ)) h1)
  calc
    (b.prefixAt (s_nn + 1)).1.atTime (s_nn : ℝ) (NNReal.coe_nonneg s_nn)
          (coe_lt_prefixAt_succ b s_nn)
        = (b.prefixAt (s_nn + 1)).1.atTime s hs0 hs_lt_succ :=
          RawSignal.atTime_time_congr _ hs_coe _ _ _ _
    _ = ((b.prefixAt M).1.take (s_nn + 1)).atTime s hs0 hs_lt_take2 :=
          RawSignal.atTime_congr h2 hs0 _ _
    _ = (b.prefixAt M).1.atTime s hs0 hs_lt_M :=
          RawSignal.take_atTime _ _ hs0 hs_lt_take2 hs_lt_M
    _ = ((b.prefixAt M).1.take T).atTime s hs0 hs_lt_take1 :=
          (RawSignal.take_atTime _ _ hs0 hs_lt_take1 hs_lt_M).symm
    _ = (b.prefixAt T).1.atTime s hs0 hs_lt_T :=
          RawSignal.atTime_congr h1.symm hs0 _ _

/-- Bijection between `ControlBranch S.Elem` and functions ${\bf u} : \mathbb{R}_{\ge 0} \to U$
whose restrictions ${\bf u}\!\restriction\![0, t)$ belong to $\mathcal{U}$ for all
$t \in \mathbb{R}_{\ge 0}$ (Definition `\label{def:Branches}`). -/
noncomputable def branchEquiv (S : TopoSignalSubspace U) :
    ControlBranch S.Elem ≃ {f : ℝ≥0 → U // ∀ t : ℝ≥0, prefixSignalOfFn f t ∈ S.carrier} where
  toFun b := ⟨branchFn b, fun T ↦ (prefixSignalOfFn_branchFn b T).symm ▸ (b.prefixAt T).2⟩
  invFun f :=
    { prefixAt := fun t ↦ ⟨prefixSignalOfFn f.1 t, f.2 t⟩
      duration_prefixAt := fun t ↦ duration_prefixSignalOfFn f.1 t
      take_prefixAt_of_le := fun {t s} hts ↦ by
        apply Subtype.ext
        change (prefixSignalOfFn f.1 s).take t = prefixSignalOfFn f.1 t
        have hd : ((prefixSignalOfFn f.1 s).take t).duration =
            (prefixSignalOfFn f.1 t).duration := by
          simp [min_eq_left hts]
        refine RawSignal.ext_iff_forall.2 ⟨hd, fun r hr0 hr1 ↦ ?_⟩
        have hrs : r < (prefixSignalOfFn f.1 s).duration := by
          have hrt : r < t := by simpa [min_eq_left hts] using hr1
          exact lt_of_lt_of_le hrt (NNReal.coe_le_coe.2 hts)
        rw [RawSignal.take_atTime _ _ hr0 hr1 hrs, prefixSignalOfFn_atTime,
          prefixSignalOfFn_atTime] }
  left_inv b := by
    ext t : 2
    exact Subtype.ext (prefixSignalOfFn_branchFn b t)
  right_inv f := by
    ext t
    dsimp only [branchFn]
    rw [prefixSignalOfFn_atTime, Real.toNNReal_coe]

section UnivSubspace

private local instance instTopologicalSpaceUnivElem (U : Type*) :
    TopologicalSpace ↥(Set.univ : Set (RawSignal U)) :=
  TopologicalSpace.induced (fun u : ↥(Set.univ : Set (RawSignal U)) ↦ u.1.duration) inferInstance

private lemma continuous_univSubspace_take (U : Type*) :
    Continuous (fun p : ↥(Set.univ : Set (RawSignal U)) × ℝ≥0 ↦
      (⟨p.1.1.take p.2, trivial⟩ : ↥(Set.univ : Set (RawSignal U)))) := by
  rw [continuous_induced_rng]
  change Continuous (fun p : ↥(Set.univ : Set (RawSignal U)) × ℝ≥0 ↦ min p.2 p.1.1.duration)
  exact continuous_snd.min
    ((continuous_induced_dom (f := fun u : ↥(Set.univ : Set (RawSignal U)) ↦ u.1.duration)).comp
      continuous_fst)

/-- Canonical full signal space $U^*$ on any nonempty set $U$ equipped with the duration-induced
topology, providing an immediate concrete `TopoSignalSubspace U`. -/
def univSubspace (U : Type*) [Nonempty U] : TopoSignalSubspace U where
  carrier := Set.univ
  empty_mem := trivial
  take_mem _ _ := trivial
  drop_mem _ _ := trivial
  extensive u _ := by
    let u₀ : U := Classical.arbitrary U
    refine ⟨u.append (RawSignal.const u₀ 1), trivial, ?_, ?_⟩
    · exact RawSignal.isStrictPrefix_append_left (by norm_num)
    · simp
  topology := inferInstance
  continuous_duration :=
    continuous_induced_dom (f := fun u : ↥(Set.univ : Set (RawSignal U)) ↦ u.1.duration)
  continuous_take := continuous_univSubspace_take U

end UnivSubspace

end TopoSignalSubspace

end Papers.arxiv_2402_18323
