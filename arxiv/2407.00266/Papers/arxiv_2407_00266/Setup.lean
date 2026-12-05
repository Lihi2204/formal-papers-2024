module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Cialenco, Gabriela Kováčová,
   "Vector-valued robust stochastic control", arXiv:2407.00266 (v1),
   https://arxiv.org/abs/2407.00266, DOI: https://doi.org/10.1137/24m1673930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.ConvexCondExp
public import PaperLib.Optimization.Conic.IdealSupremum
public import PaperLib.Optimization.Conic.PolyhedralSupremum
public import PaperLib.Optimization.Conic.VectorPreorder
public import Mathlib.Probability.Process.Filtration

/-!
# Controlled MDP Setup, Conditional Preorders, and Vector Suprema for `arXiv:2407.00266`

Section 2 foundation for Igor Cialenco and Gabriela Kováčová, *Vector-valued robust stochastic
control* (`arXiv:2407.00266v1`, `GK_IC-2024-06-28_arxiv_v1.tex`).

1. **Controlled stochastic dynamics**: one-step transitions `nextState`,
   multi-step trajectories `rollout`, history-free forward admissibility `IsAdmissibleFrom`,
   control concatenation `consControl`, splitting/concatenation invariance, and adapted
   measurability of controlled trajectories.
2. **Conditional $L^1$ embeddings and bounded-density conditional expectation**: `toLpMeas`,
bounded Radon--Nikodym ratio equivalence
   `BoundedDensityRatio`, the dynamic conditional expectation map `condExpQ`
   (`condExpQ_mono_properCone`, `condExpQ_mono_pointedCone`, `condExpQ_mono_real`) along a
   filtration `𝔽 : Filtration ℕ m_amb`, including tower, self-conditioning, and norm-bound laws.
3. **Section 2.2--2.3 supremum calculus and VOP correspondences**: choice invariance and
   translation laws, non-existence and hyperplane non-uniqueness
   examples, solid-cone upper bounds, polyhedral
   dual-independent existence, 2D classification, monotonicity, and tower choice invariance.

## Main declarations

- `Papers.arxiv_2407_00266.nextState`, `Papers.arxiv_2407_00266.rollout`,
  `Papers.arxiv_2407_00266.consControl`, `Papers.arxiv_2407_00266.IsAdmissibleFrom`,
  `Papers.arxiv_2407_00266.rollout_add_one`,
  `Papers.arxiv_2407_00266.isAdmissibleFrom_consControl`,
  `Papers.arxiv_2407_00266.measurable_rollout`.
- `Papers.arxiv_2407_00266.toLpMeas`, `Papers.arxiv_2407_00266.BoundedDensityRatio`,
  `Papers.arxiv_2407_00266.condExpQ`, `Papers.arxiv_2407_00266.condExpQ_mono_pointedCone`,
  `Papers.arxiv_2407_00266.condExpQ_mono_properCone`.
- `Papers.arxiv_2407_00266.invariantSup_a`, `Papers.arxiv_2407_00266.invariantSup_b_add`,
  `Papers.arxiv_2407_00266.invariantSup_b_sub`, `Papers.arxiv_2407_00266.invariantSup_c`,
  `Papers.arxiv_2407_00266.invariantSup_d_const`,
  `Papers.arxiv_2407_00266.invariantSup_d_lpMeas`,
  `Papers.arxiv_2407_00266.ex_supremum_no_vsup_lp`,
  `Papers.arxiv_2407_00266.ex_supremum_halfspace_nonunique_lp`,
  `Papers.arxiv_2407_00266.ex_supremum_halfspace_hyperplane`,
  `Papers.arxiv_2407_00266.cone1_inter_nonempty`,
  `Papers.arxiv_2407_00266.cone2_sufficient_vsup`,
  `Papers.arxiv_2407_00266.fin2_solid_cone_classification`,
  `Papers.arxiv_2407_00266.vsup_mono`,
  `Papers.arxiv_2407_00266.supt_succ_invariant_add`,
  `Papers.arxiv_2407_00266.supt_succ_invariant_sub`.

## Source correspondence

- `\label{sec:MDP-setup}`, `\label{eq:dyn}`: `nextState`, `rollout`, `consControl`,
  `IsAdmissibleFrom`, `rollout_add_one`, `isAdmissibleFrom_consControl`, `measurable_rollout`.
- `\label{lemma:order_exp}`: `condExpQ_mono_properCone`, `condExpQ_mono_pointedCone`,
  `condExpQ_mono_real`.
- `\label{def:supremum0}`: `MeasureTheory.lpIsVectorSup`, `MeasureTheory.lpVsupSet`,
  `MeasureTheory.lpVsup`.
- `\label{lemma:invariantSup}`: `invariantSup_a`, `invariantSup_b_add`, `invariantSup_b_sub`,
  `invariantSup_c`, `invariantSup_d_const`, `invariantSup_d_lpMeas`.
- `\label{ex:supremum}`: `ex_supremum_no_vsup_lp`, `ex_supremum_halfspace_nonunique_lp`,
  `ex_supremum_halfspace_hyperplane`.
- `\label{lemma:cone1}`: `cone1_inter_nonempty`.
- `\label{lemma:cone2Sufficeint}`: `cone2_sufficient_vsup`, `cone2_sufficient_iInter`.
- `\label{rem:2d-sup}`: `fin2_solid_cone_classification`, `fin2_exists_vsup`.
- `\label{lemma:monotone}`: `vsup_mono`.
- `\label{lemma:supt+1}`: `supt_succ_invariant_add`, `supt_succ_invariant_sub`.

## Formalization Notes

`lemma:order_exp` (`condExpQ_mono_pointedCone`) requires bounded Radon--Nikodym ratios
`BoundedDensityRatio` and Borel measurability `MeasurableSet (C : Set E)` on the ordering cone
`C` (see Errata 1a--1b); `lemma:cone2Sufficeint` (`cone2_sufficient_vsup`) yields `V` in
`lpMeas E ℝ m 1 P` rather than `lpMeasCone m P C` (see Erratum 2).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2407_00266

/-! ### Section 1: Controlled MDP Dynamics, Concatenation, Splitting, and Measurability -/

section Dynamics

variable {Ω State Act Noise : Type*}

/-- One-step controlled state transition `S_{t+1} = F(t, S_t, φ_t, Z_{t+1})`. -/
def nextState (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (u : Ω → Act) (ω : Ω) : State :=
  F t (S ω) (u ω) (Z (t + 1) ω)

/-- Definitional equality for `nextState`. -/
lemma nextState_def (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (u : Ω → Act) :
    nextState F Z t S u = fun ω ↦ F t (S ω) (u ω) (Z (t + 1) ω) := rfl

/-- Pointwise evaluation of `nextState`. -/
@[simp, grind =]
lemma nextState_apply (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (u : Ω → Act) (ω : Ω) :
    nextState F Z t S u ω = F t (S ω) (u ω) (Z (t + 1) ω) := rfl

/-- Controlled state `S_{t + n}^φ` obtained after `n` steps from initial time `t` and state `S`. -/
def rollout (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (φ : ℕ → Ω → Act) : ℕ → Ω → State
  | 0 => S
  | n + 1 => nextState F Z (t + n) (rollout F Z t S φ n) (φ (t + n))

/-- Base step `n = 0` of `rollout`. -/
@[simp, grind =]
lemma rollout_zero (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (φ : ℕ → Ω → Act) :
    rollout F Z t S φ 0 = S := rfl

/-- Inductive step `n + 1` of `rollout`. -/
@[simp, grind =]
lemma rollout_succ (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (φ : ℕ → Ω → Act) (n : ℕ) :
    rollout F Z t S φ (n + 1) =
      nextState F Z (t + n) (rollout F Z t S φ n) (φ (t + n)) := rfl

/-- Shifting a rollout forward by one step: `(n + 1)` steps from `(t, S)` under `φ` equals `n`
steps from `(t + 1, nextState F Z t S (φ t))` under `φ`. -/
theorem rollout_add_one (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (φ : ℕ → Ω → Act) (n : ℕ) :
    rollout F Z t S φ (n + 1) =
      rollout F Z (t + 1) (nextState F Z t S (φ t)) φ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rollout_succ, ih, rollout_succ, Nat.add_right_comm, Nat.add_assoc]

/-- A rollout starting at time `t` depends on `φ s` only for `t ≤ s`. -/
theorem rollout_congr_ge (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) {φ₁ φ₂ : ℕ → Ω → Act}
    (hφ : ∀ s, t ≤ s → φ₁ s = φ₂ s) (n : ℕ) :
    rollout F Z t S φ₁ n = rollout F Z t S φ₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rollout_succ, rollout_succ, ih, hφ (t + n) (Nat.le_add_right t n)]

/-- Concatenate a one-step control `u` at time `t` with a continuation control `ψ`. -/
def consControl (t : ℕ) (u : Ω → Act) (ψ : ℕ → Ω → Act) (s : ℕ) : Ω → Act :=
  if s = t then u else ψ s

/-- Definitional equality for `consControl`. -/
lemma consControl_def (t : ℕ) (u : Ω → Act) (ψ : ℕ → Ω → Act) :
    consControl t u ψ = fun s ↦ if s = t then u else ψ s := rfl

/-- Evaluation of `consControl` at time `t`. -/
@[simp]
lemma consControl_self (t : ℕ) (u : Ω → Act) (ψ : ℕ → Ω → Act) :
    consControl t u ψ t = u := by
  simp [consControl]

/-- Evaluation of `consControl` away from time `t`. -/
@[simp]
lemma consControl_of_ne {t s : ℕ} (hs : s ≠ t) (u : Ω → Act) (ψ : ℕ → Ω → Act) :
    consControl t u ψ s = ψ s := by
  simp [consControl, hs]

/-- Terminal equivalence under `consControl`: `n + 1` steps from `(t, S)` under
`consControl t u ψ` equal `n` steps from `(t + 1, nextState F Z t S u)` under `ψ`. -/
theorem rollout_consControl_succ (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (t : ℕ) (S : Ω → State) (u : Ω → Act) (ψ : ℕ → Ω → Act) (n : ℕ) :
    rollout F Z t S (consControl t u ψ) (n + 1) =
      rollout F Z (t + 1) (nextState F Z t S u) ψ n := by
  rw [rollout_add_one, consControl_self]
  exact rollout_congr_ge F Z (t + 1) (nextState F Z t S u)
    (fun s hs ↦ consControl_of_ne (by omega) u ψ) n

/-- Multi-step admissibility `φ ∈ 𝔓^t(S)` generated by one-step admissible sets `admStep`:
at every step `t + n < T`, the chosen control `φ (t + n)` lies in `admStep (t + n) (S_{t+n}^φ)`. -/
def IsAdmissibleFrom (admStep : ℕ → (Ω → State) → Set (Ω → Act))
    (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (T t : ℕ) (S : Ω → State) (φ : ℕ → Ω → Act) : Prop :=
  ∀ n, t + n < T → φ (t + n) ∈ admStep (t + n) (rollout F Z t S φ n)

/-- Characterization of `IsAdmissibleFrom`. -/
@[simp, grind =]
lemma isAdmissibleFrom_iff (admStep : ℕ → (Ω → State) → Set (Ω → Act))
    (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (T t : ℕ) (S : Ω → State) (φ : ℕ → Ω → Act) :
    IsAdmissibleFrom admStep F Z T t S φ ↔
      ∀ n, t + n < T → φ (t + n) ∈ admStep (t + n) (rollout F Z t S φ n) :=
  Iff.rfl

/-- At or past horizon `T ≤ t`, every control is vacuously admissible from `t`. -/
theorem isAdmissibleFrom_of_ge (admStep : ℕ → (Ω → State) → Set (Ω → Act))
    (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    {T t : ℕ} (ht : T ≤ t) (S : Ω → State) (φ : ℕ → Ω → Act) :
    IsAdmissibleFrom admStep F Z T t S φ := fun n hn ↦ by omega

/-- Head projection of an admissible policy from `t < T`: `φ t ∈ admStep t S`. -/
theorem head_mem_admStep_of_isAdmissibleFrom
    {admStep : ℕ → (Ω → State) → Set (Ω → Act)}
    {F : ℕ → State → Act → Noise → State} {Z : ℕ → Ω → Noise}
    {T t : ℕ} (ht : t < T) {S : Ω → State} {φ : ℕ → Ω → Act}
    (hφ : IsAdmissibleFrom admStep F Z T t S φ) :
    φ t ∈ admStep t S := by
  simpa using hφ 0 (by omega)

/-- Tail projection of an admissible policy from `t`: `φ` remains admissible from `t + 1`
starting at `nextState F Z t S (φ t)`. -/
theorem tail_isAdmissibleFrom
    {admStep : ℕ → (Ω → State) → Set (Ω → Act)}
    {F : ℕ → State → Act → Noise → State} {Z : ℕ → Ω → Noise}
    {T t : ℕ} {S : Ω → State} {φ : ℕ → Ω → Act}
    (hφ : IsAdmissibleFrom admStep F Z T t S φ) :
    IsAdmissibleFrom admStep F Z T (t + 1) (nextState F Z t S (φ t)) φ := by
  intro n hn
  have h1 := hφ (n + 1) (by omega)
  rw [rollout_add_one] at h1
  simpa [Nat.add_right_comm, Nat.add_assoc] using h1

/-- Concatenation preserves admissibility: if `u ∈ admStep t S` and `ψ` is admissible from
`t + 1` starting at `nextState F Z t S u`, then `consControl t u ψ` is admissible from `t`. -/
theorem isAdmissibleFrom_consControl
    {admStep : ℕ → (Ω → State) → Set (Ω → Act)}
    {F : ℕ → State → Act → Noise → State} {Z : ℕ → Ω → Noise}
    {T t : ℕ} {S : Ω → State} {u : Ω → Act} {ψ : ℕ → Ω → Act}
    (hu : u ∈ admStep t S)
    (hψ : IsAdmissibleFrom admStep F Z T (t + 1) (nextState F Z t S u) ψ) :
    IsAdmissibleFrom admStep F Z T t S (consControl t u ψ) := by
  intro n hn
  cases n with
  | zero => simpa using hu
  | succ n =>
    rw [rollout_consControl_succ, show t + (n + 1) = (t + 1) + n by omega,
      consControl_of_ne (by omega)]
    exact hψ n (by omega)

/-- Congruence of `IsAdmissibleFrom` under controls agreeing on `[t, ∞)`. -/
theorem isAdmissibleFrom_congr_ge
    (admStep : ℕ → (Ω → State) → Set (Ω → Act))
    (F : ℕ → State → Act → Noise → State) (Z : ℕ → Ω → Noise)
    (T t : ℕ) (S : Ω → State) {φ₁ φ₂ : ℕ → Ω → Act}
    (hφ : ∀ s, t ≤ s → φ₁ s = φ₂ s) :
    IsAdmissibleFrom admStep F Z T t S φ₁ ↔
      IsAdmissibleFrom admStep F Z T t S φ₂ := by
  constructor <;> intro h n hn
  · rw [← hφ (t + n) (Nat.le_add_right t n),
      ← rollout_congr_ge F Z t S hφ n]
    exact h n hn
  · rw [hφ (t + n) (Nat.le_add_right t n),
      rollout_congr_ge F Z t S hφ n]
    exact h n hn

end Dynamics

section MeasurableDynamics

variable {Ω State Act Noise : Type*}
  {m_amb : MeasurableSpace Ω} [MeasurableSpace State]
  [MeasurableSpace Act] [MeasurableSpace Noise]

/-- One-step transition preserves filtration adaptedness (`𝔽 (t + 1)`-measurability). -/
theorem measurable_nextState
    {𝔽 : Filtration ℕ m_amb}
    {F : ℕ → State → Act → Noise → State} {Z : ℕ → Ω → Noise}
    {t : ℕ} {S : Ω → State} {u : Ω → Act}
    (hF : Measurable (fun p : State × Act × Noise ↦ F t p.1 p.2.1 p.2.2))
    (hZ : Measurable[𝔽 (t + 1)] (Z (t + 1)))
    (hS : Measurable[𝔽 t] S) (hu : Measurable[𝔽 t] u) :
    Measurable[𝔽 (t + 1)] (nextState F Z t S u) := by
  have hS' : Measurable[𝔽 (t + 1)] S := hS.mono (𝔽.mono (Nat.le_succ t)) le_rfl
  have hu' : Measurable[𝔽 (t + 1)] u := hu.mono (𝔽.mono (Nat.le_succ t)) le_rfl
  exact hF.comp (hS'.prodMk (hu'.prodMk hZ))

/-- Controlled rollout `rollout F Z t S φ n` is `𝔽 (t + n)`-measurable whenever `F`, `Z`, `admStep`,
and `S` are adapted and `φ` is admissible from `t`. -/
theorem measurable_rollout
    {𝔽 : Filtration ℕ m_amb}
    {admStep : ℕ → (Ω → State) → Set (Ω → Act)}
    {F : ℕ → State → Act → Noise → State} {Z : ℕ → Ω → Noise}
    (hF : ∀ s, Measurable (fun p : State × Act × Noise ↦ F s p.1 p.2.1 p.2.2))
    (hZ : ∀ s, Measurable[𝔽 s] (Z s))
    (hadm : ∀ s S' u, u ∈ admStep s S' → Measurable[𝔽 s] u)
    {T t : ℕ} {S : Ω → State} {φ : ℕ → Ω → Act}
    (hS : Measurable[𝔽 t] S)
    (hφ : IsAdmissibleFrom admStep F Z T t S φ) :
    ∀ n, t + n ≤ T → Measurable[𝔽 (t + n)] (rollout F Z t S φ n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa using hS
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have h_act : Measurable[𝔽 (t + n)] (φ (t + n)) :=
      hadm (t + n) (rollout F Z t S φ n) (φ (t + n)) (hφ n (by omega))
    simpa [rollout_succ, Nat.add_assoc] using
      measurable_nextState (hF (t + n)) (hZ (t + n + 1)) hprev h_act

end MeasurableDynamics

/-! ### Section 2: `lpMeas` Embeddings and Bounded-Density Conditional Expectation -/

section LpAndCondExp

section ToLpMeas
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Package an `m`-strongly measurable `P`-integrable random vector as an element of
`lpMeas E ℝ m 1 P`. -/
def toLpMeas (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω} (P : Measure[m_amb] Ω)
    {f : Ω → E} (hf_sm : StronglyMeasurable[m] f) (hf_int : Integrable f P) :
    lpMeas E ℝ m 1 P :=
  ⟨hf_int.toL1 f, mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨f, hf_sm, hf_int.coeFn_toL1⟩⟩

/-- Definitional coercion of `toLpMeas` to `Lp E 1 P`. -/
lemma coe_toLpMeas (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω} (P : Measure[m_amb] Ω)
    {f : Ω → E} (hf_sm : StronglyMeasurable[m] f) (hf_int : Integrable f P) :
    (toLpMeas m P hf_sm hf_int : Lp E 1 P) = hf_int.toL1 f := rfl

/-- Almost-everywhere evaluation of `toLpMeas` recovers `f`. -/
theorem coeFn_toLpMeas_ae (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) {f : Ω → E} (hf_sm : StronglyMeasurable[m] f)
    (hf_int : Integrable f P) :
    ((toLpMeas m P hf_sm hf_int : lpMeas E ℝ m 1 P) : Lp E 1 P) =ᵐ[P] f :=
  hf_int.coeFn_toL1

/-- Constant functions packaged via `toLpMeas` equal `lpMeasConst`. -/
theorem toLpMeas_const (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) [IsFiniteMeasure P] (c : E) :
    toLpMeas m P (stronglyMeasurable_const : StronglyMeasurable[m] (fun _ : Ω ↦ c))
        (integrable_const c) = lpMeasConst m P c := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_toLpMeas_ae m P stronglyMeasurable_const (integrable_const c),
    lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) c] with ω h1 h2
  rw [h1, h2]
  rfl

end ToLpMeas

section CondExpQ

variable {Ω E Θ : Type*} {m_amb : MeasurableSpace Ω}

/-- Two-sided bounded-density equivalence of the model family `Q` relative to `P`:
every `Q θ` satisfies `c₁ • P ≤ Q θ ≤ c₂ • P` for some `0 < c₁`. -/
def BoundedDensityRatio (P : Measure[m_amb] Ω) (Q : Θ → Measure[m_amb] Ω) : Prop :=
  ∀ θ, ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ c₁ • P ≤ Q θ ∧ Q θ ≤ c₂ • P

/-- Membership characterization for `BoundedDensityRatio`. -/
@[simp, grind =]
lemma boundedDensityRatio_iff {P : Measure[m_amb] Ω} {Q : Θ → Measure[m_amb] Ω} :
    BoundedDensityRatio P Q ↔
      ∀ θ, ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ c₁ • P ≤ Q θ ∧ Q θ ≤ c₂ • P :=
  Iff.rfl

/-- Conditional expectation `𝔼_t^θ[X]` under model `Q θ` as an element of `lpMeas E ℝ (𝔽 t) 1 P`,
defined using bounded-density equivalence `hQ`. -/
def condExpQ [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (X : Lp E 1 P) : lpMeas E ℝ (𝔽 t) 1 P :=
  condExpLpEquivCLM (𝔽.le t)
    (hQ θ).choose_spec.choose_spec.1
    (hQ θ).choose_spec.choose_spec.2.1
    (hQ θ).choose_spec.choose_spec.2.2 X

/-- Identification of `condExpQ` with `condExpLpEquivCLM` for any witness `(c₁, c₂)`. -/
theorem condExpQ_eq_condExpLpEquivCLM [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q θ) (h₂ : Q θ ≤ c₂ • P)
    (X : Lp E 1 P) :
    condExpQ 𝔽 hQ θ t X = condExpLpEquivCLM (𝔽.le t) hc₁ h₁ h₂ X := by
  unfold condExpQ
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards
    [condExpLpEquivCLM_ae_eq (𝔽.le t) (hQ θ).choose_spec.choose_spec.1
        (hQ θ).choose_spec.choose_spec.2.1 (hQ θ).choose_spec.choose_spec.2.2 X,
      condExpLpEquivCLM_ae_eq (𝔽.le t) hc₁ h₁ h₂ X] with ω h1 h2
  rw [h1, h2]

/-- `P`-almost-everywhere representation of `condExpQ` by `Q θ[(X : Ω → E) | 𝔽 t]`. -/
theorem condExpQ_ae_eq [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (X : Lp E 1 P) :
    (((condExpQ 𝔽 hQ θ t X : lpMeas E ℝ (𝔽 t) 1 P) : Lp E 1 P) : Ω → E) =ᵐ[P]
      (Q θ)[(X : Ω → E) | 𝔽 t] :=
  condExpLpEquivCLM_ae_eq (𝔽.le t) (hQ θ).choose_spec.choose_spec.1
    (hQ θ).choose_spec.choose_spec.2.1 (hQ θ).choose_spec.choose_spec.2.2 X

/-- Additivity of `condExpQ`. -/
@[simp]
theorem condExpQ_add [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (X Y : Lp E 1 P) :
    condExpQ 𝔽 hQ θ t (X + Y) = condExpQ 𝔽 hQ θ t X + condExpQ 𝔽 hQ θ t Y :=
  (condExpLpEquivCLM (𝔽.le t) _ _ _).map_add X Y

/-- Homogeneity of `condExpQ`. -/
@[simp]
theorem condExpQ_smul [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (r : ℝ) (X : Lp E 1 P) :
    condExpQ 𝔽 hQ θ t (r • X) = r • condExpQ 𝔽 hQ θ t X :=
  (condExpLpEquivCLM (𝔽.le t) _ _ _).map_smul r X

/-- Constant preservation under `condExpQ`. -/
@[simp]
theorem condExpQ_lpMeasConst [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (c : E) :
    condExpQ 𝔽 hQ θ t (Lp.const 1 P c) = lpMeasConst (𝔽 t) P c :=
  condExpLpEquivCLM_lpMeasConst (𝔽.le t) _ _ _ c

/-- Tower property of `condExpQ` along `s ≤ t`. -/
theorem condExpQ_tower [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) {s t : ℕ} (hst : s ≤ t) (X : Lp E 1 P) :
    condExpQ 𝔽 hQ θ s ((condExpQ 𝔽 hQ θ t X : lpMeas E ℝ (𝔽 t) 1 P) : Lp E 1 P) =
      condExpQ 𝔽 hQ θ s X :=
  condExpLpEquivCLM_tower (𝔽.mono hst) (𝔽.le t) _ _ _ X

/-- Conditioning an `𝔽 t`-measurable `L¹` element at time `t` fixes it. -/
theorem condExpQ_self [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (X : lpMeas E ℝ (𝔽 t) 1 P) :
    condExpQ 𝔽 hQ θ t (X : Lp E 1 P) = X := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  have hQ_fin : IsFiniteMeasure (Q θ) := isFiniteMeasure_of_le (c₂ • P) h₂
  have hQP : Q θ ≪ P := Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) h₂
  have hPQ : P ≪ Q θ := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  obtain ⟨f, hf_sm, hf_ae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp X.2
  have hf_int_Q : Integrable f (Q θ) := by
    have hX_Q : Integrable ((X : Lp E 1 P) : Ω → E) (Q θ) :=
      ((L1.integrable_coeFn (X : Lp E 1 P)).smul_measure ENNReal.coe_ne_top).mono_measure h₂
    exact hX_Q.congr (hQP.ae_eq hf_ae)
  have h_ce_f : (Q θ)[f | 𝔽 t] =ᵐ[Q θ] f :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝔽.le t) hf_sm hf_int_Q)
  have h_ce_X : (Q θ)[((X : Lp E 1 P) : Ω → E) | 𝔽 t] =ᵐ[Q θ] ((X : Lp E 1 P) : Ω → E) :=
    (condExp_congr_ae (hQP.ae_eq hf_ae)).trans (h_ce_f.trans (hQP.ae_eq hf_ae.symm))
  refine Subtype.ext (Lp.ext ?_)
  exact (condExpQ_ae_eq hQ θ t (X : Lp E 1 P)).trans (hPQ.ae_eq h_ce_X)

/-- Conditioning `X + Z` at time `t` when `Z` is already `𝔽 t`-measurable adds `Z`. -/
theorem condExpQ_add_lpMeas [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) (X : Lp E 1 P) (Z : lpMeas E ℝ (𝔽 t) 1 P) :
    condExpQ 𝔽 hQ θ t (X + (Z : Lp E 1 P)) = condExpQ 𝔽 hQ θ t X + Z := by
  rw [condExpQ_add, condExpQ_self]

/-- Operator norm difference bound for `condExpQ` given a witness `(c₁, c₂)` for `Q θ`. -/
theorem norm_condExpQ_sub_le [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (θ : Θ) (t : ℕ) {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q θ) (h₂ : Q θ ≤ c₂ • P)
    (X Y : Lp E 1 P) :
    ‖((condExpQ 𝔽 hQ θ t X : lpMeas E ℝ (𝔽 t) 1 P) : Lp E 1 P) -
        ((condExpQ 𝔽 hQ θ t Y : lpMeas E ℝ (𝔽 t) 1 P) : Lp E 1 P)‖ ≤
      ((c₂ : ℝ) / (c₁ : ℝ)) * ‖X - Y‖ := by
  rw [condExpQ_eq_condExpLpEquivCLM hQ θ t hc₁ h₁ h₂ X,
    condExpQ_eq_condExpLpEquivCLM hQ θ t hc₁ h₁ h₂ Y, ← Submodule.coe_sub,
    ← (condExpLpEquivCLM (𝔽.le t) hc₁ h₁ h₂).map_sub]
  exact norm_condExpLpEquivCLM_apply_le (𝔽.le t) hc₁ h₁ h₂ (X - Y)

/-- **Repaired Lemma (`\label{lemma:order_exp}`, closed cones)**:
Conditional expectation under `Q θ` preserves the preorder `lpConeLe` for any closed convex pointed
cone `K : ProperCone ℝ E` in a real Banach space `E`. -/
theorem condExpQ_mono_properCone [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (K : ProperCone ℝ E) {s t : ℕ}
    {X Y : lpMeas E ℝ (𝔽 t) 1 P} (hXY : lpConeLe (𝔽 t) P K.toPointedCone X Y) (θ : Θ) :
    lpConeLe (𝔽 s) P K.toPointedCone
      (condExpQ 𝔽 hQ θ s (X : Lp E 1 P)) (condExpQ 𝔽 hQ θ s (Y : Lp E 1 P)) := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  rw [condExpQ_eq_condExpLpEquivCLM hQ θ s hc₁ h₁ h₂,
    condExpQ_eq_condExpLpEquivCLM hQ θ s hc₁ h₁ h₂]
  exact lpConeLe_condExpLpEquivCLM_of_properCone (𝔽.le s) hc₁ h₁ h₂ K
    ((lpConeLe_lpMeasIncl_iff (𝔽.le t) X Y).mpr hXY)

/-- **Repaired Lemma (`\label{lemma:order_exp}`, finite-dimensional Borel cones)**:
Under bounded Radon--Nikodym equivalence `BoundedDensityRatio P Q` and Borel measurability of `C`,
conditional expectation under `Q θ` maps `lpConeLe` at filtration step `t` to `lpConeLe` at
filtration step `s`. -/
theorem condExpQ_mono_pointedCone
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {s t : ℕ} {X Y : lpMeas E ℝ (𝔽 t) 1 P}
    (hXY : lpConeLe (𝔽 t) P C X Y) (θ : Θ) :
    lpConeLe (𝔽 s) P C
      (condExpQ 𝔽 hQ θ s (X : Lp E 1 P)) (condExpQ 𝔽 hQ θ s (Y : Lp E 1 P)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  rw [condExpQ_eq_condExpLpEquivCLM hQ θ s hc₁ h₁ h₂,
    condExpQ_eq_condExpLpEquivCLM hQ θ s hc₁ h₁ h₂]
  exact lpConeLe_condExpLpEquivCLM_of_pointedCone (𝔽.le s) hc₁ h₁ h₂ C hCm
    ((lpConeLe_lpMeasIncl_iff (𝔽.le t) X Y).mpr hXY)

/-- **Repaired Lemma (`\label{lemma:order_exp}`, scalar specialization)**:
For `E = ℝ`, measurability of any pointed convex cone `C : PointedCone ℝ ℝ` is automatic. -/
theorem condExpQ_mono_real
    {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (C : PointedCone ℝ ℝ) {s t : ℕ} {X Y : lpMeas ℝ ℝ (𝔽 t) 1 P}
    (hXY : lpConeLe (𝔽 t) P C X Y) (θ : Θ) :
    lpConeLe (𝔽 s) P C
      (condExpQ 𝔽 hQ θ s (X : Lp ℝ 1 P)) (condExpQ 𝔽 hQ θ s (Y : Lp ℝ 1 P)) := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  rw [condExpQ_eq_condExpLpEquivCLM hQ θ s hc₁ h₁ h₂,
    condExpQ_eq_condExpLpEquivCLM hQ θ s hc₁ h₁ h₂]
  exact lpConeLe_condExpLpEquivCLM_real (𝔽.le s) hc₁ h₁ h₂ C
    ((lpConeLe_lpMeasIncl_iff (𝔽.le t) X Y).mpr hXY)

end CondExpQ

end LpAndCondExp

/-! ### Section 3: Supremum Calculus, Examples, Existence Criteria, and VOP Bridges -/

section SupCalculus

section NormedSup
variable {Ω E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma (`\label{lemma:invariantSup}`(a))**: Any two ideal-point suprema of `X` are mutually
order-equivalent under `lpConeLe`. -/
theorem invariantSup_a (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) (C : PointedCone ℝ E)
    {X : Θ → lpMeas E ℝ m 1 P} {V W : lpMeas E ℝ m 1 P}
    (hV : V ∈ lpVsupSet m P C X) (hW : W ∈ lpVsupSet m P C X) :
    lpConeLe m P C V W ∧ lpConeLe m P C W V :=
  ⟨(mem_lpVsupSet_iff.mp hV).2 W (mem_lpVsupSet_iff.mp hW).1,
   (mem_lpVsupSet_iff.mp hW).2 V (mem_lpVsupSet_iff.mp hV).1⟩

/-- **Lemma (`\label{lemma:invariantSup}`(b), upper cone translate)**: `{V} + ℒ_t(C)` equals
`lpVsupSet m P C X + ℒ_t(C)` independently of the chosen `V ∈ lpVsupSet m P C X`. -/
theorem invariantSup_b_add (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) (C : PointedCone ℝ E)
    {X : Θ → lpMeas E ℝ m 1 P} {V W : lpMeas E ℝ m 1 P}
    (hV : V ∈ lpVsupSet m P C X) (hW : W ∈ lpVsupSet m P C X) :
    {V} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
        {W} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) ∧
      {V} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
        lpVsupSet m P C X + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) :=
  ⟨(lpVsupSet_add_coe_eq hV).trans (lpVsupSet_add_coe_eq hW).symm, lpVsupSet_add_coe_eq hV⟩

/-- **Lemma (`\label{lemma:invariantSup}`(b), lower cone translate)**: `{V} - ℒ_t(C)` equals
`lpVsupSet m P C X - ℒ_t(C)` independently of the chosen `V ∈ lpVsupSet m P C X`. -/
theorem invariantSup_b_sub (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) (C : PointedCone ℝ E)
    {X : Θ → lpMeas E ℝ m 1 P} {V W : lpMeas E ℝ m 1 P}
    (hV : V ∈ lpVsupSet m P C X) (hW : W ∈ lpVsupSet m P C X) :
    {V} - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
        {W} - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) ∧
      {V} - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) =
        lpVsupSet m P C X - (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)) :=
  ⟨(lpVsupSet_sub_coe_eq hV).trans (lpVsupSet_sub_coe_eq hW).symm, lpVsupSet_sub_coe_eq hV⟩

/-- **Lemma (`\label{lemma:invariantSup}`(c))**: If `C` is salient, `lpVsupSet m P C X` contains at
most one `P`-a.e. equivalence class. -/
theorem invariantSup_c (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) {C : PointedCone ℝ E}
    (hC : (C : ConvexCone ℝ E).Salient) {X : Θ → lpMeas E ℝ m 1 P} {V W : lpMeas E ℝ m 1 P}
    (hV : V ∈ lpVsupSet m P C X) (hW : W ∈ lpVsupSet m P C X) :
    V = W := by
  have h1 := lpVsupSet_eq_singleton_of_salient hC hW
  rw [h1, Set.mem_singleton_iff] at hV
  exact hV

/-- **Lemma (`\label{lemma:invariantSup}`(d), random shift)**: Shifting a family by any
`B ∈ lpMeas E ℝ m 1 P` translates `lpVsupSet m P C` by `{B}`. -/
theorem invariantSup_d_lpMeas (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) (C : PointedCone ℝ E)
    (X : Θ → lpMeas E ℝ m 1 P) (B : lpMeas E ℝ m 1 P) :
    lpVsupSet m P C (fun θ ↦ X θ + B) = lpVsupSet m P C X + {B} :=
  lpVsupSet_add_const m P C X B

/-- **Lemma (`\label{lemma:invariantSup}`(d), constant shift)**: Shifting a family by a constant
vector `b : E` translates `lpVsupSet m P C` by `{lpMeasConst m P b}`. -/
theorem invariantSup_d_const (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) [IsFiniteMeasure P]
    (C : PointedCone ℝ E) (X : Θ → lpMeas E ℝ m 1 P) (b : E) :
    lpVsupSet m P C (fun θ ↦ X θ + lpMeasConst m P b) =
      lpVsupSet m P C X + {lpMeasConst m P b} :=
  lpVsupSet_add_lpMeasConst m P C X b

/-- **Lemma**: For any solid pointed cone `C`, the intersection of
upper cone translates of any finite collection in `lpMeas E ℝ m 1 P` is nonempty. -/
theorem cone1_inter_nonempty (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) {C : PointedCone ℝ E} (hC : (interior (C : Set E)).Nonempty)
    [Finite Θ] (X : Θ → lpMeas E ℝ m 1 P) :
    (⋂ θ, ({X θ} + (lpMeasCone m P C : Set (lpMeas E ℝ m 1 P)))).Nonempty :=
  iInter_lpMeasCone_add_nonempty P hC X

/-- **Lemma**: Monotonicity of ideal-point suprema under `lpConeLe`. -/
theorem vsup_mono (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) (C : PointedCone ℝ E)
    {X Y : Θ → lpMeas E ℝ m 1 P} {V W : lpMeas E ℝ m 1 P}
    (hXY : ∀ θ, lpConeLe m P C (X θ) (Y θ))
    (hV : V ∈ lpVsupSet m P C X) (hW : W ∈ lpVsupSet m P C Y) :
    lpConeLe m P C V W :=
  lpIsVectorSup_mono hXY (mem_lpVsupSet_iff.mp hV) (mem_lpVsupSet_iff.mp hW)

/-- **Lemma (`\label{lemma:supt+1}`, upper translate)**:
For two suprema `V, W ∈ lpVsupSet m₁ P C X`, the upper cone translates of
`lpVsupSet m₀ P C (fun θ ↦ condExpQ ... θ t₀ V)` and `... W` coincide. -/
theorem supt_succ_invariant_add
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m_amb : MeasurableSpace Ω} {𝔽 : Filtration ℕ m_amb}
    {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {t₀ t₁ : ℕ} {X : Θ → lpMeas E ℝ (𝔽 t₁) 1 P} {V W : lpMeas E ℝ (𝔽 t₁) 1 P}
    (hV : V ∈ lpVsupSet (𝔽 t₁) P C X) (hW : W ∈ lpVsupSet (𝔽 t₁) P C X)
    (hneV : (lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P))).Nonempty)
    (hneW : (lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P))).Nonempty) :
    lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P)) +
        (lpMeasCone (𝔽 t₀) P C : Set (lpMeas E ℝ (𝔽 t₀) 1 P)) =
      lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P)) +
        (lpMeasCone (𝔽 t₀) P C : Set (lpMeas E ℝ (𝔽 t₀) 1 P)) := by
  have hle : ∀ θ, lpConeLe (𝔽 t₀) P C
      (condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P)) (condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P)) :=
    fun θ ↦ condExpQ_mono_pointedCone hQ C hCm (invariantSup_a (𝔽 t₁) P C hV hW).1 θ
  have hge : ∀ θ, lpConeLe (𝔽 t₀) P C
      (condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P)) (condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P)) :=
    fun θ ↦ condExpQ_mono_pointedCone hQ C hCm (invariantSup_a (𝔽 t₁) P C hV hW).2 θ
  obtain ⟨U₁, hU₁⟩ := hneV
  obtain ⟨U₂, hU₂⟩ := hneW
  have h12 : lpConeLe (𝔽 t₀) P C U₁ U₂ := vsup_mono (𝔽 t₀) P C hle hU₁ hU₂
  have h21 : lpConeLe (𝔽 t₀) P C U₂ U₁ := vsup_mono (𝔽 t₀) P C hge hU₂ hU₁
  rw [← lpVsupSet_add_coe_eq hU₁, ← lpVsupSet_add_coe_eq hU₂]
  ext Z
  simp only [PointedCone.mem_singleton_add_coe_iff]
  exact ⟨fun h ↦ MeasureTheory.lpConeLe_trans h21 h,
    fun h ↦ MeasureTheory.lpConeLe_trans h12 h⟩

/-- **Lemma (`\label{lemma:supt+1}`, lower translate)**:
For two suprema `V, W ∈ lpVsupSet m₁ P C X`, the lower cone translates of
`lpVsupSet m₀ P C (fun θ ↦ condExpQ ... θ t₀ V)` and `... W` coincide. -/
theorem supt_succ_invariant_sub
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m_amb : MeasurableSpace Ω} {𝔽 : Filtration ℕ m_amb}
    {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {t₀ t₁ : ℕ} {X : Θ → lpMeas E ℝ (𝔽 t₁) 1 P} {V W : lpMeas E ℝ (𝔽 t₁) 1 P}
    (hV : V ∈ lpVsupSet (𝔽 t₁) P C X) (hW : W ∈ lpVsupSet (𝔽 t₁) P C X)
    (hneV : (lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P))).Nonempty)
    (hneW : (lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P))).Nonempty) :
    lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P)) -
        (lpMeasCone (𝔽 t₀) P C : Set (lpMeas E ℝ (𝔽 t₀) 1 P)) =
      lpVsupSet (𝔽 t₀) P C (fun θ ↦ condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P)) -
        (lpMeasCone (𝔽 t₀) P C : Set (lpMeas E ℝ (𝔽 t₀) 1 P)) := by
  have hle : ∀ θ, lpConeLe (𝔽 t₀) P C
      (condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P)) (condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P)) :=
    fun θ ↦ condExpQ_mono_pointedCone hQ C hCm (invariantSup_a (𝔽 t₁) P C hV hW).1 θ
  have hge : ∀ θ, lpConeLe (𝔽 t₀) P C
      (condExpQ 𝔽 hQ θ t₀ (W : Lp E 1 P)) (condExpQ 𝔽 hQ θ t₀ (V : Lp E 1 P)) :=
    fun θ ↦ condExpQ_mono_pointedCone hQ C hCm (invariantSup_a (𝔽 t₁) P C hV hW).2 θ
  obtain ⟨U₁, hU₁⟩ := hneV
  obtain ⟨U₂, hU₂⟩ := hneW
  have h12 : lpConeLe (𝔽 t₀) P C U₁ U₂ := vsup_mono (𝔽 t₀) P C hle hU₁ hU₂
  have h21 : lpConeLe (𝔽 t₀) P C U₂ U₁ := vsup_mono (𝔽 t₀) P C hge hU₂ hU₁
  rw [← lpVsupSet_sub_coe_eq hU₁, ← lpVsupSet_sub_coe_eq hU₂]
  ext Z
  simp only [PointedCone.mem_sub_coe_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun h ↦ MeasureTheory.lpConeLe_trans h h12,
    fun h ↦ MeasureTheory.lpConeLe_trans h h21⟩

end NormedSup

section ConcreteWitnesses
variable {Ω Θ : Type*}

/-- **Example (`\label{ex:supremum}`(i), lifted to `lpMeas`)**:
For the 8-ray salient regular polyhedral cone `ProperCone.eightRayCone` in `ℝ³`, the constant
random-vector pair `(!₂[0, 0, 0], !₂[1/4, -1/4, 0])` has no ideal-point supremum in `lpMeas`
for any nonzero finite measure `P`. -/
theorem ex_supremum_no_vsup_lp (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) [IsFiniteMeasure P] [NeZero P] :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[0, 0, 0], !₂[1 / 4, -1 / 4, 0]]
    let X : Fin 2 → lpMeas (EuclideanSpace ℝ (Fin 3)) ℝ m 1 P := fun θ ↦ lpMeasConst m P (x θ)
    lpVsupSet m P ProperCone.eightRayCone.toPointedCone X = ∅ := by
  intro x X
  ext V
  simp only [Set.mem_empty_iff_false, iff_false, mem_lpVsupSet_iff, lpIsVectorSup_iff]
  rintro ⟨hV_ub, hV_least⟩
  let f : Ω → EuclideanSpace ℝ (Fin 3) := (V : Lp (EuclideanSpace ℝ (Fin 3)) 1 P)
  have hf_int : Integrable f P := L1.integrable_coeFn (V : Lp (EuclideanSpace ℝ (Fin 3)) 1 P)
  let vbar : EuclideanSpace ℝ (Fin 3) := ⨍ ω, f ω ∂P
  have hconv : Convex ℝ (ProperCone.eightRayCone.toPointedCone :
      Set (EuclideanSpace ℝ (Fin 3))) :=
    ProperCone.eightRayCone.toPointedCone.convex
  have hvbar_mem : vbar ∈ ProperCone.eightRayCone.toPointedCone.vsupSet x := by
    rw [PointedCone.mem_vsupSet_iff, PointedCone.isVectorSup_iff]
    refine ⟨fun θ ↦ ?_, fun a ha ↦ ?_⟩
    · have hθ_ae : ∀ᵐ ω ∂P, f ω - x θ ∈ (ProperCone.eightRayCone.toPointedCone :
          Set (EuclideanSpace ℝ (Fin 3))) := by
        have hcone := lpConeLe_iff_ae.mp (hV_ub θ)
        have hXθ := lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (x θ)
        filter_upwards [hcone, hXθ] with ω h1 h2
        rw [PointedCone.coneLe_iff] at h1
        simpa [X, f, h2] using h1
      have havg := hconv.average_mem_of_finiteDimensional (hf_int.sub (integrable_const (x θ)))
        hθ_ae
      rw [average_sub hf_int (integrable_const (x θ)), average_const] at havg
      exact PointedCone.coneLe_iff.mpr havg
    · let A : lpMeas (EuclideanSpace ℝ (Fin 3)) ℝ m 1 P := lpMeasConst m P a
      have hA_ub : ∀ θ : Fin 2, lpConeLe m P ProperCone.eightRayCone.toPointedCone (X θ) A :=
        fun θ ↦ (lpConeLe_lpMeasConst_iff m P).mpr (ha θ)
      have ha_ae : ∀ᵐ ω ∂P, a - f ω ∈ (ProperCone.eightRayCone.toPointedCone :
          Set (EuclideanSpace ℝ (Fin 3))) := by
        have hVA := lpConeLe_iff_ae.mp (hV_least A hA_ub)
        filter_upwards [hVA, lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) a] with ω h1 h2
        rw [PointedCone.coneLe_iff] at h1
        simpa [A, f, h2] using h1
      have havg := hconv.average_mem_of_finiteDimensional ((integrable_const a).sub hf_int) ha_ae
      rw [average_sub (integrable_const a) hf_int, average_const] at havg
      exact PointedCone.coneLe_iff.mpr havg
  have hemp := PointedCone.eightRayCone_no_vsup_witness
  change vbar ∈ ProperCone.eightRayCone.toPointedCone.vsupSet x at hvbar_mem
  rw [show x = ![!₂[0, 0, 0], !₂[1 / 4, -1 / 4, 0]] from rfl, hemp] at hvbar_mem
  exact hvbar_mem

/-- **Example (`\label{ex:supremum}`(ii), planar halfspace non-uniqueness in `lpMeas`)**:
In `ℝ²` ordered by `ProperCone.planarHalfspace`, constant random vectors `lpMeasConst m P !₂[2, 0]`
and `lpMeasConst m P !₂[2, 7]` are distinct ideal-point suprema of `![!₂[1, 5], !₂[2, -3]]`. -/
theorem ex_supremum_halfspace_nonunique_lp (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) [IsFiniteMeasure P] [NeZero P] :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 5], !₂[2, -3]]
    let X : Fin 2 → lpMeas (EuclideanSpace ℝ (Fin 2)) ℝ m 1 P := fun θ ↦ lpMeasConst m P (x θ)
    lpMeasConst m P (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        lpVsupSet m P ProperCone.planarHalfspace.toPointedCone X ∧
      lpMeasConst m P (!₂[2, 7] : EuclideanSpace ℝ (Fin 2)) ∈
        lpVsupSet m P ProperCone.planarHalfspace.toPointedCone X ∧
      lpMeasConst (p := 1) m P (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ≠
        lpMeasConst (p := 1) m P (!₂[2, 7] : EuclideanSpace ℝ (Fin 2)) := by
  intro x X
  have hw := PointedCone.planarHalfspace_nonunique_vsup_witness
  dsimp only at hw
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_lpVsupSet_iff, lpIsVectorSup_iff]
    refine ⟨fun θ ↦ (lpConeLe_lpMeasConst_iff m P).mpr ((PointedCone.mem_vsupSet_iff.mp hw.1).1 θ),
      fun A hA ↦ ?_⟩
    have h1 := lpConeLe_iff_ae.mp (hA 1)
    rw [lpConeLe_iff_ae]
    filter_upwards [h1, lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (x 1),
      lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (!₂[2, 0] :
        EuclideanSpace ℝ (Fin 2))] with ω ha h23 h20
    change _ ∈ ProperCone.planarHalfspace at ha ⊢
    rw [ProperCone.mem_planarHalfspace_iff, WithLp.ofLp_sub, Pi.sub_apply] at ha ⊢
    rw [show (X 1 : lpMeas _ ℝ m 1 P) = lpMeasConst m P (x 1) from rfl, h23] at ha
    simpa [x, h20] using ha
  · rw [mem_lpVsupSet_iff, lpIsVectorSup_iff]
    refine ⟨fun θ ↦ (lpConeLe_lpMeasConst_iff m P).mpr
      ((PointedCone.mem_vsupSet_iff.mp hw.2.1).1 θ), fun A hA ↦ ?_⟩
    have h1 := lpConeLe_iff_ae.mp (hA 1)
    rw [lpConeLe_iff_ae]
    filter_upwards [h1, lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (x 1),
      lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (!₂[2, 7] :
        EuclideanSpace ℝ (Fin 2))] with ω ha h23 h27
    change _ ∈ ProperCone.planarHalfspace at ha ⊢
    rw [ProperCone.mem_planarHalfspace_iff, WithLp.ofLp_sub, Pi.sub_apply] at ha ⊢
    rw [show (X 1 : lpMeas _ ℝ m 1 P) = lpMeasConst m P (x 1) from rfl, h23] at ha
    simpa [x, h27] using ha
  · intro heq
    have hae : (fun _ : Ω ↦ (!₂[2, 0] : EuclideanSpace ℝ (Fin 2))) =ᵐ[P] fun _ ↦ !₂[2, 7] := by
      filter_upwards [lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (!₂[2, 0] :
          EuclideanSpace ℝ (Fin 2)),
        lpMeasConst_ae_eq (m := m) (μ := P) (p := 1) (!₂[2, 7] :
          EuclideanSpace ℝ (Fin 2))] with ω h1 h2
      change Function.const Ω (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ω =
        Function.const Ω (!₂[2, 7] : EuclideanSpace ℝ (Fin 2)) ω
      rw [← h1, ← h2, heq]
    obtain ⟨ω, hω⟩ := hae.exists
    exact hw.2.2 hω

end ConcreteWitnesses

section InnerProductSup
variable {Ω E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Example (`\label{ex:supremum}`(ii), halfspace hyperplane)**:
For any halfspace cone `C = {z : E | 0 ≤ ⟪w, z⟫_ℝ}` generated by `w ≠ 0`, every vector `z : E`
satisfying `⟪w, z⟫_ℝ = ⨆ θ : Θ, ⟪w, x θ⟫_ℝ` is an ideal-point supremum of `x : Θ → E`. -/
theorem ex_supremum_halfspace_hyperplane
    [Finite Θ] [Nonempty Θ] (w : E) (x : Θ → E) (z : E)
    (hz : ⟪w, z⟫_ℝ = ⨆ θ : Θ, ⟪w, x θ⟫_ℝ) :
    (ProperCone.halfspaceCone (![w] : Fin 1 → E)).toPointedCone.IsVectorSup x z := by
  have hmax : ∀ θ : Θ, ⟪w, x θ⟫_ℝ ≤ ⟪w, z⟫_ℝ := fun θ ↦ by
    rw [hz]; exact le_ciSup (Finite.bddAbove_range (fun θ : Θ ↦ ⟪w, x θ⟫_ℝ)) θ
  refine ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
  · rw [PointedCone.coneLe_iff, ProperCone.mem_toPointedCone, ProperCone.mem_halfspaceCone_iff]
    intro i; fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, inner_sub_right, sub_nonneg]
    exact hmax θ
  · rw [PointedCone.coneLe_iff, ProperCone.mem_toPointedCone, ProperCone.mem_halfspaceCone_iff]
    intro i; fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, inner_sub_right, sub_nonneg, hz]
    refine ciSup_le fun θ ↦ ?_
    have hθ := hA θ
    rw [PointedCone.coneLe_iff, ProperCone.mem_toPointedCone,
      ProperCone.mem_halfspaceCone_iff] at hθ
    have hθ0 := hθ 0
    rw [Matrix.cons_val_zero, inner_sub_right, sub_nonneg] at hθ0
    exact hθ0

variable [FiniteDimensional ℝ E]

/-- **Repaired Lemma**:
If `K : ProperCone ℝ E` in a finite-dimensional real inner product space has inner dual cone
generated by a linearly independent finite family `b`, then every finite family in
`lpMeas E ℝ m 1 P` admits a common ideal-point supremum `V ∈ lpMeas E ℝ m 1 P` satisfying
`⋂ θ, ({X θ} + ℒ_t(K)) = {V} + ℒ_t(K)`. -/
theorem cone2_sufficient_iInter
    (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω} (P : Measure[m_amb] Ω)
    {κ : Type*} [Finite κ] [Finite Θ] [Nonempty Θ]
    {K : ProperCone ℝ E} {b : κ → E} (hb : LinearIndependent ℝ b)
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    (X : Θ → lpMeas E ℝ m 1 P) :
    ∃ V : lpMeas E ℝ m 1 P,
      (⋂ θ, ({X θ} + (lpMeasCone m P K.toPointedCone : Set (lpMeas E ℝ m 1 P)))) =
        {V} + (lpMeasCone m P K.toPointedCone : Set (lpMeas E ℝ m 1 P)) :=
  iInter_lpMeasCone_add_eq_of_innerDual_eq_hull P hb hdual X

/-- **Repaired Lemma (`\label{lemma:cone2Sufficeint}`, existence of `vsup`)**:
Same hypotheses as `cone2_sufficient_iInter`, yielding `V ∈ lpVsupSet m P K.toPointedCone X`. -/
theorem cone2_sufficient_vsup
    (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω} (P : Measure[m_amb] Ω)
    {κ : Type*} [Finite κ] [Finite Θ] [Nonempty Θ]
    {K : ProperCone ℝ E} {b : κ → E} (hb : LinearIndependent ℝ b)
    (hdual : (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ (Set.range b))
    (X : Θ → lpMeas E ℝ m 1 P) :
    (lpVsupSet m P K.toPointedCone X).Nonempty :=
  exists_lpIsVectorSup_of_innerDual_eq_hull P hb hdual X

/-- **Remark (`\label{rem:2d-sup}`, structural classification)**:
Every solid closed convex cone in a 2-dimensional real inner product space is either the whole
space, a closed halfspace, or an intersection of two linearly independent halfspaces. -/
theorem fin2_solid_cone_classification
    (hdim : Module.finrank ℝ E = 2) {K : ProperCone ℝ E} (hK : K.IsSolid) :
    (K = ⊤) ∨
      (∃ b₀ : E, b₀ ≠ 0 ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀} ∧
        (K : Set E) = {z : E | 0 ≤ ⟪b₀, z⟫_ℝ}) ∨
      (∃ b₀ b₁ : E, LinearIndependent ℝ ![b₀, b₁] ∧
        (ProperCone.innerDual (K : Set E) : Set E) = PointedCone.hull ℝ {b₀, b₁} ∧
        (K : Set E) = {z : E | 0 ≤ ⟪b₀, z⟫_ℝ ∧ 0 ≤ ⟪b₁, z⟫_ℝ}) :=
  ProperCone.fin2_isSolid_classification hdim hK

/-- **Remark (`\label{rem:2d-sup}`, unconditional 2D existence)**:
In dimension `2`, every solid closed convex cone admits ideal-point suprema in `lpMeas E ℝ m 1 P`
for every nonempty finite collection. -/
theorem fin2_exists_vsup
    (hdim : Module.finrank ℝ E = 2) (m : MeasurableSpace Ω) {m_amb : MeasurableSpace Ω}
    (P : Measure[m_amb] Ω) {K : ProperCone ℝ E} (hK : K.IsSolid)
    [Finite Θ] [Nonempty Θ] (X : Θ → lpMeas E ℝ m 1 P) :
    (lpVsupSet m P K.toPointedCone X).Nonempty :=
  MeasureTheory.fin2_exists_lpVsup hdim P hK X

end InnerProductSup

end SupCalculus

end Papers.arxiv_2407_00266
