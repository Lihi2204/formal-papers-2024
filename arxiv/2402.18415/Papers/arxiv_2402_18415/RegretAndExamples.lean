module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "ECCBO: An
   Inherently Safe Bayesian Optimization with Embedded Constraint Control for Real-Time
   Optimization", arXiv:2402.18415 (v1), https://arxiv.org/abs/2402.18415v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2402_18415.Framework

/-!
# ECCBO: Steady-State Regret, Overconstrained Selectors, and Williams-Otto Example

This module formalizes the remaining mathematical constructions and illustrative reactor
benchmark of Dinesh Krishnamoorthy, *ECCBO: An Inherently Safe Bayesian Optimization with
Embedded Constraint Control for Real-Time Optimization* (`arXiv:2402.18415v1`):

- Steady-state regret $r_t = F(\mathbf{x}_t, \mathbf{d}) - F^*$ and cumulative regret
  $R_T = \sum_{t=0}^T r_t$ (`Remark 2`, `ECCBO.tex:224-229`).
- Overconstrained ECCBO ($m < n$) with $\max/\min$ selector blocks searching directly over
  setpoints $\mathbf{z} = [z_1, \dots, z_n]^{\mathsf{T}} \in \mathcal{Z}$ (`Remark 3`,
  `Fig:ECCBO`b, `ECCBO.tex:233-235`).
- The Williams-Otto reactor example (`Section 4`, `\eqref{Eq:Cost}`, `ECCBO.tex:255-291`),
  including Arrhenius reaction rate constants, profit/cost objective, positive-null purity
  and reactant constraints, setpoint interval correspondence, and a concrete non-degenerate
  instantiation of the zero-violation safety theorem.

## Main declarations

- `Papers.arxiv_2402_18415.eccboReducedOptimalValue`,
  `Papers.arxiv_2402_18415.steadyStateRegret`,
  `Papers.arxiv_2402_18415.cumulativeRegret`: optimal reduced objective $F^*$ and
  steady-state / cumulative regret (`ECCBO.tex:224`).
- `Papers.arxiv_2402_18415.SelectorConstraintControl`,
  `Papers.arxiv_2402_18415.overconstrained_eccbo_zero_cumulative_violation`: zero cumulative
  violation in the overconstrained case $m < n$ using $\max/\min$ selector blocks
  (`Remark 3`, `Fig:ECCBO`b).
- `Papers.arxiv_2402_18415.williamsOttoRate1`, `Papers.arxiv_2402_18415.williamsOttoRate2`,
  `Papers.arxiv_2402_18415.williamsOttoRate3`, `Papers.arxiv_2402_18415.williamsOttoCost`,
  `Papers.arxiv_2402_18415.williamsOttoConstraints`,
  `Papers.arxiv_2402_18415.williamsOttoZBar`: Williams-Otto reactor formulation
  (`\eqref{Eq:Cost}`, `ECCBO.tex:258-275`).
- `Papers.arxiv_2402_18415.williamsOtto_concrete_zero_cumulative_violation`: concrete
  non-degenerate instantiation of `eccbo_zero_cumulative_violation` on the Williams-Otto
  reactor problem.

## Source correspondence

- `ECCBO.tex:224-229` (`Remark 2`): `eccboReducedOptimalValue`, `steadyStateRegret`,
  `cumulativeRegret`, `steadyStateRegret_nonneg`, `cumulativeRegret_nonneg`,
  `cumulativeRegret_eq_zero_iff`.
- `ECCBO.tex:148-152`, `233-235` (`Fig:ECCBO`b, `Remark 3`): `SelectorConstraintControl`,
  `overconstrained_eccbo_zero_cumulative_violation`, `card_activeConstraints_le`.
- `ECCBO.tex:255-291` (`Section 4`, `\eqref{Eq:Cost}`): `williamsOttoRate1`,
  `williamsOttoRate2`, `williamsOttoRate3`, `williamsOttoCost`, `williamsOttoConstraints`,
  `williamsOttoZBar`, `williamsOtto_setpoint_box_iff`,
  `williamsOtto_concrete_zero_cumulative_violation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_18415

/-! ### Steady-State Regret and Cumulative Regret (`Remark 2`, `ECCBO.tex:224-229`) -/

/-- Optimal objective value
$F^*(\mathbf{d}) = \inf_{\mathbf{x} \in \mathcal{X}} F(\mathbf{x}, \mathbf{d})$
of the reduced Bayesian optimization problem `\eqref{Eq:RTO:BO}` at context $\mathbf{d}$. -/
noncomputable def eccboReducedOptimalValue {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (d : D) : ℝ :=
  sInf ((fun x ↦ F x d) '' X)

lemma eccboReducedOptimalValue_def {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (d : D) :
    eccboReducedOptimalValue X F d = sInf ((fun x ↦ F x d) '' X) :=
  rfl

/-- Instantaneous steady-state regret $r_t = F(\mathbf{x}_t, \mathbf{d}) - F^*(\mathbf{d})$
at query $\mathbf{x}_t$ and context $\mathbf{d}$ (`ECCBO.tex:224`). -/
noncomputable def steadyStateRegret {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (x : Fin m → ℝ) (d : D) : ℝ :=
  F x d - eccboReducedOptimalValue X F d

lemma steadyStateRegret_def {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (x : Fin m → ℝ) (d : D) :
    steadyStateRegret X F x d = F x d - eccboReducedOptimalValue X F d :=
  rfl

/-- For any feasible query $\mathbf{x} \in \mathcal{X}$ when $F(\cdot, \mathbf{d})$ is bounded
below on $\mathcal{X}$, the steady-state regret satisfies $r_t \ge 0$. -/
lemma steadyStateRegret_nonneg {m : ℕ} {D : Type*} {X : Set (Fin m → ℝ)}
    {F : (Fin m → ℝ) → D → ℝ} {x : Fin m → ℝ} {d : D}
    (hx : x ∈ X) (hbdd : BddBelow ((fun x' ↦ F x' d) '' X)) :
    0 ≤ steadyStateRegret X F x d := by
  rw [steadyStateRegret_def, sub_nonneg, eccboReducedOptimalValue_def]
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- Steady-state regret vanishes at $\mathbf{x} \in \mathcal{X}$ if and only if
$F(\mathbf{x}, \mathbf{d}) = F^*(\mathbf{d})$. -/
lemma steadyStateRegret_eq_zero_iff {m : ℕ} {D : Type*} {X : Set (Fin m → ℝ)}
    {F : (Fin m → ℝ) → D → ℝ} {x : Fin m → ℝ} {d : D} :
    steadyStateRegret X F x d = 0 ↔ F x d = eccboReducedOptimalValue X F d := by
  rw [steadyStateRegret_def, sub_eq_zero]

/-- Cumulative steady-state regret $R_T = \sum_{t=0}^T r_t$ over $T + 1$ RTO iterations
`t = 0, ..., T` (`ECCBO.tex:224`). -/
noncomputable def cumulativeRegret {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (x : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 0 T, steadyStateRegret X F (x t) (d t)

lemma cumulativeRegret_def {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (x : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) :
    cumulativeRegret X F x d T = ∑ t ∈ Finset.Icc 0 T, steadyStateRegret X F (x t) (d t) :=
  rfl

@[simp]
lemma cumulativeRegret_zero {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (x : ℕ → Fin m → ℝ) (d : ℕ → D) :
    cumulativeRegret X F x d 0 = steadyStateRegret X F (x 0) (d 0) := by
  simp [cumulativeRegret]

lemma cumulativeRegret_succ {m : ℕ} {D : Type*} (X : Set (Fin m → ℝ))
    (F : (Fin m → ℝ) → D → ℝ) (x : ℕ → Fin m → ℝ) (d : ℕ → D) (T : ℕ) :
    cumulativeRegret X F x d (T + 1) =
      cumulativeRegret X F x d T + steadyStateRegret X F (x (T + 1)) (d (T + 1)) := by
  simp only [cumulativeRegret]
  have hIcc : Finset.Icc 0 (T + 1) = insert (T + 1) (Finset.Icc 0 T) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hNotMem : T + 1 ∉ Finset.Icc 0 T := by simp
  rw [hIcc, Finset.sum_insert hNotMem, add_comm]

lemma cumulativeRegret_nonneg {m : ℕ} {D : Type*} {X : Set (Fin m → ℝ)}
    {F : (Fin m → ℝ) → D → ℝ} {x : ℕ → Fin m → ℝ} {d : ℕ → D} {T : ℕ}
    (hx : ∀ t ∈ Finset.Icc 0 T, x t ∈ X)
    (hbdd : ∀ t ∈ Finset.Icc 0 T, BddBelow ((fun x' ↦ F x' (d t)) '' X)) :
    0 ≤ cumulativeRegret X F x d T := by
  apply Finset.sum_nonneg
  intro t ht
  exact steadyStateRegret_nonneg (hx t ht) (hbdd t ht)

theorem cumulativeRegret_eq_zero_iff {m : ℕ} {D : Type*} {X : Set (Fin m → ℝ)}
    {F : (Fin m → ℝ) → D → ℝ} {x : ℕ → Fin m → ℝ} {d : ℕ → D} {T : ℕ}
    (hx : ∀ t ∈ Finset.Icc 0 T, x t ∈ X)
    (hbdd : ∀ t ∈ Finset.Icc 0 T, BddBelow ((fun x' ↦ F x' (d t)) '' X)) :
    cumulativeRegret X F x d T = 0 ↔
      ∀ t ∈ Finset.Icc 0 T, F (x t) (d t) = eccboReducedOptimalValue X F (d t) := by
  rw [cumulativeRegret_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun t ht ↦ steadyStateRegret_nonneg (hx t ht) (hbdd t ht))]
  simp only [steadyStateRegret_eq_zero_iff]

/-! ### Overconstrained Case $m < n$ with $\max/\min$ Selector Blocks (`Remark 3`,
`Fig:ECCBO`b, `ECCBO.tex:233-235`) -/

/-- Closed-loop selector-based constraint control (`Remark 3`, `Fig:ECCBO`b,
`ECCBO.tex:233-235`): when $m < n$, unconstrained Bayesian optimization searches directly over
the $n$-dimensional setpoint box $\mathcal{Z} = \prod_{i=1}^n [0, \bar{z}_i]$, and $\max/\min$
selector blocks route the $n$ constraint controllers to the $m$ manipulated variables so that
every constraint satisfies $g_i(\mathbf{u}(\mathbf{z}, \mathbf{d}), \mathbf{d}) \ge z_i$ at
steady state (with equality on the active selector branch). -/
def SelectorConstraintControl {m n : ℕ} {D : Type*}
    (g : Fin n → (Fin m → ℝ) → D → ℝ) (zBar : Fin n → ℝ)
    (selectorController : (Fin n → ℝ) → D → (Fin m → ℝ)) : Prop :=
  ∀ (z : Fin n → ℝ) (d : D), z ∈ setpointBox zBar →
    ∀ i : Fin n, z i ≤ g i (selectorController z d) d

/-- **Overconstrained Safety (`Remark 3`, `ECCBO.tex:233-235`)**: in the overconstrained case
$m < n$, when unconstrained Bayesian optimization searches over
$\mathbf{z}_t \in \mathcal{Z} = \prod_{i=1}^n [0, \bar{z}_i]$ and the $\max/\min$ selector
blocks satisfy `SelectorConstraintControl`, the cumulative constraint violation is
$\mathcal{V}_T = 0$ for every horizon $T \in \mathbb{N}$. -/
theorem overconstrained_eccbo_zero_cumulative_violation {m n : ℕ} {D : Type*}
    {g : Fin n → (Fin m → ℝ) → D → ℝ} {zBar : Fin n → ℝ}
    {selectorController : (Fin n → ℝ) → D → (Fin m → ℝ)}
    (hsel : SelectorConstraintControl g zBar selectorController)
    (z : ℕ → Fin n → ℝ) (d : ℕ → D) (T : ℕ)
    (hz : ∀ t ∈ Finset.Icc 1 T, z t ∈ setpointBox zBar) :
    cumulativeViolation g (fun t ↦ selectorController (z t) (d t)) d T = 0 := by
  rw [cumulativeViolation_eq_zero_iff]
  intro i t ht
  have hzBox := hz t ht
  exact le_trans ((mem_setpointBox_iff.mp hzBox) i).1 (hsel (z t) (d t) hzBox i)

/-- If at most $m$ constraints are active (`ECCBO.tex:233`: "we can have utmost $m$ constraints
optimally active"), the active constraint set has cardinality at most $m$. -/
lemma card_activeConstraints_le {m n : ℕ} {D : Type*}
    {g : Fin n → (Fin m → ℝ) → D → ℝ} {u : Fin m → ℝ} {d : D}
    {S : Finset (Fin n)} (hS : S.card ≤ m)
    (hsub : activeConstraints g u d ⊆ (S : Set (Fin n))) :
    (activeConstraints g u d).ncard ≤ m :=
  le_trans (Set.ncard_le_ncard hsub) (by simpa using hS)

/-! ### Illustrative Example: Williams-Otto Reactor (`Section 4`, `\eqref{Eq:Cost}`,
`ECCBO.tex:255-291`) -/

/-- Arrhenius rate constant $k_1(T_r) = 1.6599 \times 10^6 \exp(-6666.7 / T_r)$ for
reaction $A + B \to C$ (`ECCBO.tex:258`). -/
noncomputable def williamsOttoRate1 (Tr : ℝ) : ℝ :=
  1659900 * Real.exp (-6666.7 / Tr)

/-- Arrhenius rate constant $k_2(T_r) = 7.2177 \times 10^8 \exp(-8333.3 / T_r)$ for
reaction $B + C \to P + E$ (`ECCBO.tex:259`). -/
noncomputable def williamsOttoRate2 (Tr : ℝ) : ℝ :=
  721770000 * Real.exp (-8333.3 / Tr)

/-- Arrhenius rate constant $k_3(T_r) = 2.6745 \times 10^{12} \exp(-11111 / T_r)$ for
reaction $C + P \to G$ (`ECCBO.tex:260`). -/
noncomputable def williamsOttoRate3 (Tr : ℝ) : ℝ :=
  2674500000000 * Real.exp (-11111 / Tr)

/-- Steady-state economic cost (negative profit) for the Williams-Otto reactor
(`\eqref{Eq:Cost}`, `ECCBO.tex:263-265`):
$J(F_B, T_r, F_A) = -(1043.38\, x_P (F_A + F_B) + 20.92\, x_E (F_A + F_B)
- 79.23\, F_A - 118.34\, F_B)$. -/
def williamsOttoCost (xP xE : (Fin 2 → ℝ) → ℝ → ℝ)
    (u : Fin 2 → ℝ) (FA : ℝ) : ℝ :=
  -(1043.38 * xP u FA * (FA + u 0) + 20.92 * xE u FA * (FA + u 0) -
    79.23 * FA - 118.34 * u 0)

/-- Positive-null constraint functions $g_0(u, d) = 0.08 - x_G(u, d) \ge 0$ and
$g_1(u, d) = 0.12 - x_A(u, d) \ge 0$ for the Williams-Otto reactor (`\eqref{Eq:Cost}`,
`ECCBO.tex:266-267`). -/
def williamsOttoConstraints {D : Type*} (xG xA : (Fin 2 → ℝ) → D → ℝ) :
    Fin 2 → (Fin 2 → ℝ) → D → ℝ
  | ⟨0, _⟩ => fun u d ↦ 0.08 - xG u d
  | ⟨1, _⟩ => fun u d ↦ 0.12 - xA u d

/-- Upper bounds $\bar{z} = [0.01, 0.05]^{\mathsf{T}}$ in positive-null slack coordinates
corresponding to $z_G \in [0.07, 0.08]$ and $z_A \in [0.07, 0.12]$ (`ECCBO.tex:275`). -/
def williamsOttoZBar : Fin 2 → ℝ
  | ⟨0, _⟩ => 0.01
  | ⟨1, _⟩ => 0.05

@[simp]
lemma williamsOttoZBar_zero : williamsOttoZBar 0 = 0.01 :=
  rfl

@[simp]
lemma williamsOttoZBar_one : williamsOttoZBar 1 = 0.05 :=
  rfl

/-- Equivalence between the positive-null slack box $\mathcal{Z} = [0, 0.01] \times [0, 0.05]$
and the physical concentration setpoint intervals $z_G = 0.08 - z_0 \in [0.07, 0.08]$ and
$z_A = 0.12 - z_1 \in [0.07, 0.12]$ (`ECCBO.tex:275`). -/
theorem williamsOtto_setpoint_box_iff (z : Fin 2 → ℝ) :
    z ∈ setpointBox williamsOttoZBar ↔
      (0.08 - z 0 ∈ Set.Icc (0.07 : ℝ) 0.08) ∧
      (0.12 - z 1 ∈ Set.Icc (0.07 : ℝ) 0.12) := by
  rw [mem_setpointBox_iff]
  simp only [Set.mem_Icc]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [williamsOttoZBar_zero] at h0
    simp only [williamsOttoZBar_one] at h1
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ i
    fin_cases i
    · simp only [Fin.zero_eta, williamsOttoZBar_zero]
      constructor <;> linarith
    · simp only [Fin.mk_one, williamsOttoZBar_one]
      constructor <;> linarith

/-- Concrete non-degenerate realization of the Williams-Otto 2-input / 2-constraint closed-loop
system (`m = 2, n = 2`) with positive feedrate disturbance $F_A(t) > 0$ switching between
$1.0\,\mathrm{kg/s}$ and $1.9\,\mathrm{kg/s}$ (`ECCBO.tex:285-286`), demonstrating joint
non-vacuity of `PerfectConstraintControl` and `eccbo_zero_cumulative_violation`. -/
theorem williamsOtto_concrete_zero_cumulative_violation (T : ℕ) :
    let xG : (Fin 2 → ℝ) → {FA : ℝ // 0 < FA} → ℝ :=
      fun u FA ↦ 0.08 - (u 1 - 300) / (1000 * FA.1)
    let xA : (Fin 2 → ℝ) → {FA : ℝ // 0 < FA} → ℝ :=
      fun u FA ↦ 0.12 - u 0 / (20 * FA.1)
    let g := williamsOttoConstraints xG xA
    let controller : (Fin 2 → ℝ) → {FA : ℝ // 0 < FA} → (Fin 2 → ℝ) :=
      fun x FA ↦ fun i : Fin 2 ↦ if i = 0 then 20 * FA.1 * x 1 else 300 + 1000 * FA.1 * x 0
    let d : ℕ → {FA : ℝ // 0 < FA} :=
      fun t ↦ if t % 2 = 0 then ⟨1.0, by norm_num⟩ else ⟨1.9, by norm_num⟩
    let x : ℕ → Fin 2 → ℝ :=
      fun t i ↦ if i = 0 then 0.005 else if t % 2 = 0 then 0.03 else 0
    PerfectConstraintControl (le_refl 2) g williamsOttoZBar controller ∧
      cumulativeViolation g (fun t ↦ controller (x t) (d t)) d T = 0 := by
  intro xG xA g controller d x
  have hctrl : PerfectConstraintControl (le_refl 2) g williamsOttoZBar controller := by
    intro x' FA _ i
    have hFA : FA.1 ≠ 0 := ne_of_gt FA.2
    fin_cases i
    · dsimp [g, williamsOttoConstraints, xG, controller, setpointVector_apply]
      field_simp [hFA]
      ring
    · dsimp [g, williamsOttoConstraints, xA, controller, setpointVector_apply]
      field_simp [hFA]
      ring
  refine ⟨hctrl, eccbo_zero_cumulative_violation (U_box := fun _ ↦ Set.univ)
    (le_refl 2) hctrl x d T (fun t _ ↦ ?_)⟩
  rw [mem_eccboDecisionBox_iff]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ by omega⟩
  fin_cases k
  · simp only [x, williamsOttoZBar_zero, Fin.zero_eta, ↓reduceIte]
    norm_num
  · simp only [x, williamsOttoZBar_one, Fin.mk_one, one_ne_zero, ↓reduceIte]
    split_ifs <;> norm_num

end Papers.arxiv_2402_18415
