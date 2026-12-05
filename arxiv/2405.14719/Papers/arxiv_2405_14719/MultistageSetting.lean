module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
   "Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
   arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_14719/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multistage Contextual Optimization Setting, Convexity, and Recourse

Formalization of Section 2 (`Setting`, Equation (1)) of Egon Peršak and Miguel F. Anjos,
*"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture"*,
`arXiv:2405.14719`:

1. **Coordinate state projections**: continuous linear state readout operators
   `stateCoordProj : (Fin d → ℝ) →L[ℝ] (Fin ns → ℝ)` and
   `stateEuclideanProj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin ns)` extracting
   state coordinates `s_t ⊆ x_t` with operator-norm bound `≤ 1` (and `= 1` when `0 < ns`).
2. **Sequential $H$-stage trajectory feasibility and convexity**: previous-stage state accessor
   `trajPrevState`, sequential trajectory predicate `IsFeasibleMultistageTraj`, feasible set
   `multistageFeasibleSet`, recursive stage-splitting characterizations, and convexity
   `convex_multistageFeasibleSet` under linear state readout and stagewise graph convexity.
3. **Relatively complete recourse**: `HasRelativelyCompleteRecourseOn` on an invariant state
   domain `S₀`, unrestricted `HasCompleteRecourse`, and inductive $H$-stage trajectory existence
   (`exists_feasibleMultistageTraj_of_recourse`, `nonempty_multistageFeasibleSet_of_recourse`).
4. **Risk-neutral multistage objective**: additive stage objective `horizonObjective`, risk-neutral
   expected objective `expectedMultistageObj`, stagewise Bochner linearity
   `expectedMultistageObj_eq_sum_integral`, and optimal value `multistageOptimalValue`.
5. **Battery-storage recourse witness**: relatively complete recourse on `[0, 1]` and joint
   convexity/non-emptiness for the Section 4.1 battery arbitrage feasible set.

## Main declarations

- `Papers.arxiv_2405_14719.stateCoordProj`,
  `Papers.arxiv_2405_14719.stateEuclideanProj`,
  `Papers.arxiv_2405_14719.norm_stateEuclideanProj_le`,
  `Papers.arxiv_2405_14719.opNorm_stateEuclideanProj_le_one`,
  `Papers.arxiv_2405_14719.opNorm_stateEuclideanProj_eq_one`.
- `Papers.arxiv_2405_14719.trajPrevState`,
  `Papers.arxiv_2405_14719.IsFeasibleMultistageTraj`,
  `Papers.arxiv_2405_14719.multistageFeasibleSet`,
  `Papers.arxiv_2405_14719.convex_multistageFeasibleSet`.
- `Papers.arxiv_2405_14719.HasRelativelyCompleteRecourseOn`,
  `Papers.arxiv_2405_14719.HasCompleteRecourse`,
  `Papers.arxiv_2405_14719.exists_feasibleMultistageTraj_of_recourse`,
  `Papers.arxiv_2405_14719.nonempty_multistageFeasibleSet_of_recourse`.
- `Papers.arxiv_2405_14719.horizonObjective`,
  `Papers.arxiv_2405_14719.expectedMultistageObj`,
  `Papers.arxiv_2405_14719.expectedMultistageObj_eq_sum_integral`,
  `Papers.arxiv_2405_14719.multistageOptimalValue`.
- `Papers.arxiv_2405_14719.batteryBenchmarkStageSet`,
  `Papers.arxiv_2405_14719.hasRelativelyCompleteRecourseOn_batteryBenchmarkStageSet`,
  `Papers.arxiv_2405_14719.not_hasCompleteRecourse_batteryBenchmarkStageSet`,
  `Papers.arxiv_2405_14719.convex_and_nonempty_multistageFeasibleSet_batteryBenchmark`.

## Source correspondence

In `main.tex`:
- Section 2 (`Setting`, ): `stateCoordProj`,
  `stateEuclideanProj`, `trajPrevState`, `IsFeasibleMultistageTraj`, `multistageFeasibleSet`,
  `convex_multistageFeasibleSet`, `HasRelativelyCompleteRecourseOn`, `HasCompleteRecourse`,
  `nonempty_multistageFeasibleSet_of_recourse`, `horizonObjective`, `expectedMultistageObj`,
  `expectedMultistageObj_eq_sum_integral`, `multistageOptimalValue`.
- Section 4.1 (`Battery Storage`, recourse check): `batteryBenchmarkStageSet`,
  `hasRelativelyCompleteRecourseOn_batteryBenchmarkStageSet`,
  `not_hasCompleteRecourse_batteryBenchmarkStageSet`,
  `convex_and_nonempty_multistageFeasibleSet_batteryBenchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14719

open MeasureTheory

/-! ### 1. Coordinate state subset projections -/

section StateProjection

/-- Continuous linear coordinate projection `(Fin d → ℝ) →L[ℝ] (Fin ns → ℝ)` extracting the state
coordinates `i ↦ x (σ i)` indexed by an injection `σ : Fin ns ↪ Fin d`. -/
def stateCoordProj {ns d : ℕ} (σ : Fin ns ↪ Fin d) : (Fin d → ℝ) →L[ℝ] (Fin ns → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ i)

theorem stateCoordProj_def {ns d : ℕ} (σ : Fin ns ↪ Fin d) :
    ⇑(stateCoordProj σ) = fun x i ↦ x (σ i) := rfl

@[simp, grind =]
lemma stateCoordProj_apply {ns d : ℕ} (σ : Fin ns ↪ Fin d) (x : Fin d → ℝ) (i : Fin ns) :
    stateCoordProj σ x i = x (σ i) := rfl

/-- The supremum norm of `stateCoordProj σ x` is at most `‖x‖`. -/
theorem norm_stateCoordProj_le {ns d : ℕ} (σ : Fin ns ↪ Fin d) (x : Fin d → ℝ) :
    ‖stateCoordProj σ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ norm_le_pi_norm x (σ i)

/-- The operator norm of `stateCoordProj σ` is at most `1`. -/
theorem opNorm_stateCoordProj_le_one {ns d : ℕ} (σ : Fin ns ↪ Fin d) :
    ‖stateCoordProj σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_stateCoordProj_le σ x

/-- Continuous linear coordinate projection
`EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin ns)` extracting the state coordinates
`i ↦ x (σ i)` indexed by an injection `σ : Fin ns ↪ Fin d`. -/
noncomputable def stateEuclideanProj {ns d : ℕ} (σ : Fin ns ↪ Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin ns) :=
  (EuclideanSpace.equiv (Fin ns) ℝ).symm.toContinuousLinearMap.comp
    ((stateCoordProj σ).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)

theorem stateEuclideanProj_def {ns d : ℕ} (σ : Fin ns ↪ Fin d) :
    stateEuclideanProj σ =
      (EuclideanSpace.equiv (Fin ns) ℝ).symm.toContinuousLinearMap.comp
        ((stateCoordProj σ).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) := rfl

@[simp, grind =]
lemma stateEuclideanProj_apply {ns d : ℕ} (σ : Fin ns ↪ Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin ns) :
    stateEuclideanProj σ x i = x (σ i) := rfl

/-- Extracting a subset of coordinates along an injection `σ : Fin ns ↪ Fin d` is `ℓ²`-contractive:
`‖stateEuclideanProj σ x‖ ≤ ‖x‖`. -/
theorem norm_stateEuclideanProj_le {ns d : ℕ} (σ : Fin ns ↪ Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖stateEuclideanProj σ x‖ ≤ ‖x‖ := by
  have hsq : ‖stateEuclideanProj σ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [stateEuclideanProj_apply]
    rw [← Finset.sum_map Finset.univ σ fun j ↦ ‖x j‖ ^ 2]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ‖x j‖
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa only [sq] using hsq)

/-- Operator-norm bound `‖stateEuclideanProj σ‖ ≤ 1` for coordinate state projection on
`EuclideanSpace ℝ (Fin d)`. -/
theorem opNorm_stateEuclideanProj_le_one {ns d : ℕ} (σ : Fin ns ↪ Fin d) :
    ‖stateEuclideanProj σ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact norm_stateEuclideanProj_le σ x

/-- Whenever at least one state coordinate is selected (`0 < ns`), `stateEuclideanProj σ` has
operator norm equal to `1`. -/
theorem opNorm_stateEuclideanProj_eq_one {ns d : ℕ} (σ : Fin ns ↪ Fin d) (hns : 0 < ns) :
    ‖stateEuclideanProj σ‖ = 1 := by
  apply le_antisymm (opNorm_stateEuclideanProj_le_one σ)
  let i₀ : Fin ns := ⟨0, hns⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (σ i₀) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hproj_ge : (1 : ℝ) ≤ ‖stateEuclideanProj σ e‖ := by
    have hcoord : ‖stateEuclideanProj σ e i₀‖ = 1 := by simp [e]
    calc (1 : ℝ) = ‖stateEuclideanProj σ e i₀‖ := hcoord.symm
      _ ≤ ‖stateEuclideanProj σ e‖ := PiLp.norm_apply_le (stateEuclideanProj σ e) i₀
  have hle := (stateEuclideanProj σ).le_opNorm e
  rw [he_norm, mul_one] at hle
  exact hproj_ge.trans hle

end StateProjection

/-! ### 2. Sequential multistage feasibility, convexity, and recourse -/

section MultistageFeasibility
variable {X S : Type*}

/-- Previous-stage state entering stage `i : Fin H` along trajectory `x : Fin H → X` with initial
state `sInit : S` and state readout `proj : X → S`: `sInit` at `i = 0`, and `proj (x (i - 1))`
for `i > 0`. -/
def trajPrevState {H : ℕ} (proj : X → S) (sInit : S) (x : Fin H → X) (i : Fin H) : S :=
  if h : i.val = 0 then sInit
  else proj (x ⟨i.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans i.isLt⟩)

theorem trajPrevState_def {H : ℕ} (proj : X → S) (sInit : S) (x : Fin H → X) (i : Fin H) :
    trajPrevState proj sInit x i =
      if h : i.val = 0 then sInit
      else proj (x ⟨i.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos).trans i.isLt⟩) :=
  rfl

@[simp, grind =]
lemma trajPrevState_zero {H : ℕ} [NeZero H] (proj : X → S) (sInit : S) (x : Fin H → X) :
    trajPrevState proj sInit x 0 = sInit := by simp [trajPrevState]

@[simp, grind =]
lemma trajPrevState_succ {H : ℕ} (proj : X → S) (sInit : S) (x : Fin (H + 1) → X) (i : Fin H) :
    trajPrevState proj sInit x i.succ = proj (x i.castSucc) := by
  simp only [trajPrevState, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; rfl

/-- Compatibility of `trajPrevState` with `Fin.cons`: shifting from `Fin.cons x₀ xTail` at index
`i.succ` equals `trajPrevState` along `xTail` initialized at `proj x₀`. -/
theorem trajPrevState_cons_succ {H : ℕ} (proj : X → S) (sInit : S) (x₀ : X)
    (xTail : Fin H → X) (i : Fin H) :
    trajPrevState proj sInit (Fin.cons x₀ xTail) i.succ =
      trajPrevState proj (proj x₀) xTail i := by
  rw [trajPrevState_succ]
  cases H with
  | zero => exact i.elim0
  | succ H =>
    cases i using Fin.cases with
    | zero => simp
    | succ j => rw [Fin.castSucc_succ, Fin.cons_succ, trajPrevState_succ]

/-- Sequential $H$-stage trajectory feasibility starting at stage `t` from initial state `sInit`:
at every offset `i : Fin H`, decision `x i` belongs to
`𝒳 (t + i.val) (trajPrevState proj sInit x i)`. -/
def IsFeasibleMultistageTraj {H : ℕ} (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t : ℕ) (x : Fin H → X) : Prop :=
  ∀ i : Fin H, x i ∈ 𝒳 (t + i.val) (trajPrevState proj sInit x i)

theorem isFeasibleMultistageTraj_def {H : ℕ} (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t : ℕ) (x : Fin H → X) :
    IsFeasibleMultistageTraj proj 𝒳 sInit t x =
      (∀ i : Fin H, x i ∈ 𝒳 (t + i.val) (trajPrevState proj sInit x i)) := rfl

theorem isFeasibleMultistageTraj_iff {H : ℕ} (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t : ℕ) (x : Fin H → X) :
    IsFeasibleMultistageTraj proj 𝒳 sInit t x ↔
      ∀ i : Fin H, x i ∈ 𝒳 (t + i.val) (trajPrevState proj sInit x i) := Iff.rfl

@[simp]
lemma isFeasibleMultistageTraj_zero (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t : ℕ) (x : Fin 0 → X) :
    IsFeasibleMultistageTraj proj 𝒳 sInit t x := fun i ↦ i.elim0

/-- Recursive stage-splitting characterization of `IsFeasibleMultistageTraj` on `Fin (H + 1)`:
`x` is feasible from `(t, sInit)` iff `x 0 ∈ 𝒳 t sInit` and the tail `i ↦ x i.succ` is feasible
from `(t + 1, proj (x 0))`. -/
theorem isFeasibleMultistageTraj_succ_iff {H : ℕ} (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t : ℕ) (x : Fin (H + 1) → X) :
    IsFeasibleMultistageTraj proj 𝒳 sInit t x ↔
      x 0 ∈ 𝒳 t sInit ∧
        IsFeasibleMultistageTraj proj 𝒳 (proj (x 0)) (t + 1) (fun i : Fin H ↦ x i.succ) := by
  have hcons : x = Fin.cons (x 0) (fun i : Fin H ↦ x i.succ) := (Fin.cons_self_tail x).symm
  refine ⟨fun hx ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨hx0, htail⟩ k ↦ ?_⟩
  · simpa using hx 0
  · have hxi := hx i.succ
    rw [hcons, trajPrevState_cons_succ] at hxi
    simpa [Nat.add_right_comm, Nat.add_assoc] using hxi
  · cases k using Fin.cases with
    | zero => simpa using hx0
    | succ i =>
      have hti := htail i
      rw [hcons, trajPrevState_cons_succ]
      simpa [Nat.add_right_comm, Nat.add_assoc] using hti

/-- Feasibility characterization for `Fin.cons x₀ xTail` over horizon `H + 1`. -/
theorem isFeasibleMultistageTraj_cons_iff {H : ℕ} (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t : ℕ) (x₀ : X) (xTail : Fin H → X) :
    IsFeasibleMultistageTraj proj 𝒳 sInit t (Fin.cons x₀ xTail) ↔
      x₀ ∈ 𝒳 t sInit ∧ IsFeasibleMultistageTraj proj 𝒳 (proj x₀) (t + 1) xTail := by
  simpa using isFeasibleMultistageTraj_succ_iff proj 𝒳 sInit t (Fin.cons x₀ xTail)

/-- Set of feasible $H$-stage decision trajectories starting at stage `t` from initial state
`sInit`. -/
def multistageFeasibleSet (proj : X → S) (𝒳 : ℕ → S → Set X) (sInit : S) (t H : ℕ) :
    Set (Fin H → X) :=
  {x | IsFeasibleMultistageTraj proj 𝒳 sInit t x}

theorem multistageFeasibleSet_def (proj : X → S) (𝒳 : ℕ → S → Set X) (sInit : S) (t H : ℕ) :
    multistageFeasibleSet proj 𝒳 sInit t H = {x | IsFeasibleMultistageTraj proj 𝒳 sInit t x} := rfl

@[simp, grind =]
lemma mem_multistageFeasibleSet_iff {H : ℕ} {proj : X → S} {𝒳 : ℕ → S → Set X}
    {sInit : S} {t : ℕ} {x : Fin H → X} :
    x ∈ multistageFeasibleSet proj 𝒳 sInit t H ↔ IsFeasibleMultistageTraj proj 𝒳 sInit t x :=
  Iff.rfl

end MultistageFeasibility

section MultistageConvexity
variable {X S F : Type*} [AddCommMonoid X] [AddCommMonoid S] [Module ℝ X] [Module ℝ S]
  [FunLike F X S] [LinearMapClass F ℝ X S]

/-- Along any affine combination `a • x + b • y` with `a + b = 1` and linear state readout `proj`,
`trajPrevState` distributes affinely across `x` and `y`. -/
theorem trajPrevState_affine_comb {H : ℕ} (proj : F) (sInit : S) (x y : Fin H → X)
    {a b : ℝ} (hab : a + b = 1) (i : Fin H) :
    trajPrevState proj sInit (a • x + b • y) i =
      a • trajPrevState proj sInit x i + b • trajPrevState proj sInit y i := by
  rw [trajPrevState_def, trajPrevState_def, trajPrevState_def]
  split_ifs with hi
  · rw [← add_smul, hab, one_smul]
  · simp [map_add, map_smul]

/-- **Convexity of the multistage feasible trajectory set**: if the state readout `proj` is
`ℝ`-linear and each stage constraint graph `{(s, x) : S × X | x ∈ 𝒳 k s}` is convex over `ℝ`,
then `multistageFeasibleSet proj 𝒳 sInit t H` is convex over `ℝ` for every initial state `sInit`,
start stage `t`, and horizon `H`. -/
theorem convex_multistageFeasibleSet (proj : F) {𝒳 : ℕ → S → Set X}
    (h𝒳 : ∀ k, Convex ℝ {p : S × X | p.2 ∈ 𝒳 k p.1}) (sInit : S) (t H : ℕ) :
    Convex ℝ (multistageFeasibleSet proj 𝒳 sInit t H) := by
  intro x hx y hy a b ha hb hab i
  rw [trajPrevState_affine_comb proj sInit x y hab i]
  have hx' : (trajPrevState proj sInit x i, x i) ∈ {p : S × X | p.2 ∈ 𝒳 (t + i.val) p.1} := hx i
  have hy' : (trajPrevState proj sInit y i, y i) ∈ {p : S × X | p.2 ∈ 𝒳 (t + i.val) p.1} := hy i
  simpa using h𝒳 (t + i.val) hx' hy' ha hb hab

end MultistageConvexity

section Recourse
variable {X S : Type*}

/-- **Relatively complete recourse on an invariant state domain `S₀`**: from every stage `k` and
every state `s ∈ S₀`, there exists a feasible stage decision `x ∈ 𝒳 k s` whose resulting state
`proj x` remains in `S₀`. -/
def HasRelativelyCompleteRecourseOn (S₀ : Set S) (proj : X → S) (𝒳 : ℕ → S → Set X) : Prop :=
  ∀ k, ∀ s ∈ S₀, ∃ x ∈ 𝒳 k s, proj x ∈ S₀

theorem hasRelativelyCompleteRecourseOn_def (S₀ : Set S) (proj : X → S) (𝒳 : ℕ → S → Set X) :
    HasRelativelyCompleteRecourseOn S₀ proj 𝒳 =
      (∀ k, ∀ s ∈ S₀, ∃ x ∈ 𝒳 k s, proj x ∈ S₀) := rfl

theorem hasRelativelyCompleteRecourseOn_iff (S₀ : Set S) (proj : X → S) (𝒳 : ℕ → S → Set X) :
    HasRelativelyCompleteRecourseOn S₀ proj 𝒳 ↔
      ∀ k, ∀ s ∈ S₀, ∃ x ∈ 𝒳 k s, proj x ∈ S₀ := Iff.rfl

/-- **Unrestricted complete recourse**: at every stage `k` and every state `s : S`, the stage
constraint set `𝒳 k s` is non-empty. -/
def HasCompleteRecourse (𝒳 : ℕ → S → Set X) : Prop := ∀ k s, (𝒳 k s).Nonempty

theorem hasCompleteRecourse_def (𝒳 : ℕ → S → Set X) :
    HasCompleteRecourse 𝒳 = ∀ k s, (𝒳 k s).Nonempty := rfl

theorem hasCompleteRecourse_iff (𝒳 : ℕ → S → Set X) :
    HasCompleteRecourse 𝒳 ↔ ∀ k s, (𝒳 k s).Nonempty := Iff.rfl

@[simp, grind =]
theorem hasRelativelyCompleteRecourseOn_univ_iff (proj : X → S) (𝒳 : ℕ → S → Set X) :
    HasRelativelyCompleteRecourseOn Set.univ proj 𝒳 ↔ HasCompleteRecourse 𝒳 :=
  ⟨fun h k s ↦ let ⟨x, hx, _⟩ := h k s trivial; ⟨x, hx⟩,
    fun h k s _ ↦ let ⟨x, hx⟩ := h k s; ⟨x, hx, trivial⟩⟩

/-- **Coherent inductive $H$-stage trajectory construction under relatively complete recourse**:
if `HasRelativelyCompleteRecourseOn S₀ proj 𝒳` holds and `sInit ∈ S₀`, then for every start stage
`t` and horizon `H`, there exists a feasible trajectory `x ∈ multistageFeasibleSet proj 𝒳 sInit t H`
whose intermediate and terminal states satisfy `proj (x i) ∈ S₀` for all `i : Fin H`. -/
theorem exists_feasibleMultistageTraj_of_recourse {S₀ : Set S} {proj : X → S}
    {𝒳 : ℕ → S → Set X} (hrec : HasRelativelyCompleteRecourseOn S₀ proj 𝒳)
    {sInit : S} (hs₀ : sInit ∈ S₀) (t H : ℕ) :
    ∃ x ∈ multistageFeasibleSet proj 𝒳 sInit t H, ∀ i : Fin H, proj (x i) ∈ S₀ := by
  induction H generalizing sInit t with
  | zero =>
    exact ⟨fun i ↦ i.elim0, isFeasibleMultistageTraj_zero proj 𝒳 sInit t _, fun i ↦ i.elim0⟩
  | succ H ih =>
    obtain ⟨x₀, hx₀, hproj₀⟩ := hrec t sInit hs₀
    obtain ⟨xTail, hxTail, hprojTail⟩ := ih hproj₀ (t + 1)
    refine ⟨Fin.cons x₀ xTail, ?_, ?_⟩
    · rw [mem_multistageFeasibleSet_iff, isFeasibleMultistageTraj_cons_iff]
      exact ⟨hx₀, hxTail⟩
    · intro k
      cases k using Fin.cases with
      | zero => simpa using hproj₀
      | succ i => simpa using hprojTail i

/-- **Non-emptiness of `multistageFeasibleSet` under relatively complete recourse on `S₀`**. -/
theorem nonempty_multistageFeasibleSet_of_recourse {S₀ : Set S} {proj : X → S}
    {𝒳 : ℕ → S → Set X} (hrec : HasRelativelyCompleteRecourseOn S₀ proj 𝒳)
    {sInit : S} (hs₀ : sInit ∈ S₀) (t H : ℕ) :
    (multistageFeasibleSet proj 𝒳 sInit t H).Nonempty :=
  let ⟨x, hx, _⟩ := exists_feasibleMultistageTraj_of_recourse hrec hs₀ t H
  ⟨x, hx⟩

/-- **Non-emptiness of `multistageFeasibleSet` under unrestricted complete recourse**. -/
theorem nonempty_multistageFeasibleSet_of_completeRecourse {𝒳 : ℕ → S → Set X}
    (hrec : HasCompleteRecourse 𝒳) (proj : X → S) (sInit : S) (t H : ℕ) :
    (multistageFeasibleSet proj 𝒳 sInit t H).Nonempty :=
  nonempty_multistageFeasibleSet_of_recourse
    ((hasRelativelyCompleteRecourseOn_univ_iff proj 𝒳).mpr hrec) (Set.mem_univ sInit) t H

end Recourse

/-! ### 3. Risk-neutral multistage expected objective and optimal value -/

section MultistageObjective
variable {Ω X S Θ : Type*} [MeasurableSpace Ω]

/-- Additive $H$-stage objective `∑ i : Fin H, f (x i) (θ i)` for stage cost `f : X → Θ → ℝ`,
decision trajectory `x : Fin H → X`, and parameter realization `θ : Fin H → Θ`. -/
def horizonObjective {H : ℕ} (f : X → Θ → ℝ) (x : Fin H → X) (θ : Fin H → Θ) : ℝ :=
  ∑ i : Fin H, f (x i) (θ i)

theorem horizonObjective_def {H : ℕ} (f : X → Θ → ℝ) (x : Fin H → X) (θ : Fin H → Θ) :
    horizonObjective f x θ = ∑ i : Fin H, f (x i) (θ i) := rfl

@[simp, grind =]
lemma horizonObjective_zero (f : X → Θ → ℝ) (x : Fin 0 → X) (θ : Fin 0 → Θ) :
    horizonObjective f x θ = 0 := by simp [horizonObjective]

@[simp, grind =]
lemma horizonObjective_succ {H : ℕ} (f : X → Θ → ℝ) (x : Fin (H + 1) → X) (θ : Fin (H + 1) → Θ) :
    horizonObjective f x θ =
      f (x 0) (θ 0) + horizonObjective f (fun i ↦ x i.succ) (fun i ↦ θ i.succ) :=
  Fin.sum_univ_succ fun i ↦ f (x i) (θ i)

/-- Risk-neutral expected $H$-stage objective `∫ ω, horizonObjective f x (θSeq ω) ∂μ` with respect
to measure `μ : Measure Ω` and uncertain parameter process `θSeq : Ω → Fin H → Θ`. -/
noncomputable def expectedMultistageObj {H : ℕ} (μ : Measure Ω) (f : X → Θ → ℝ)
    (θSeq : Ω → Fin H → Θ) (x : Fin H → X) : ℝ :=
  ∫ ω, horizonObjective f x (θSeq ω) ∂μ

theorem expectedMultistageObj_def {H : ℕ} (μ : Measure Ω) (f : X → Θ → ℝ)
    (θSeq : Ω → Fin H → Θ) (x : Fin H → X) :
    expectedMultistageObj μ f θSeq x = ∫ ω, horizonObjective f x (θSeq ω) ∂μ := rfl

/-- **Stagewise linearity of the expected multistage objective**: when each stage cost
`ω ↦ f (x i) (θSeq ω i)` is `μ`-integrable, the expected horizon objective equals the sum of the
stagewise expected costs. -/
theorem expectedMultistageObj_eq_sum_integral {H : ℕ} (μ : Measure Ω) (f : X → Θ → ℝ)
    (θSeq : Ω → Fin H → Θ) (x : Fin H → X)
    (hint : ∀ i : Fin H, Integrable (fun ω ↦ f (x i) (θSeq ω i)) μ) :
    expectedMultistageObj μ f θSeq x = ∑ i : Fin H, ∫ ω, f (x i) (θSeq ω i) ∂μ := by
  rw [expectedMultistageObj_def]; simp_rw [horizonObjective_def]
  exact integral_finsetSum Finset.univ fun i _ ↦ hint i

/-- Optimal risk-neutral $H$-stage value `sInf (expectedMultistageObj μ f θSeq '' S_feas)` over the
feasible trajectory set `multistageFeasibleSet proj 𝒳 sInit t H`. -/
noncomputable def multistageOptimalValue (μ : Measure Ω) (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t H : ℕ) (f : X → Θ → ℝ) (θSeq : Ω → Fin H → Θ) : ℝ :=
  sInf (expectedMultistageObj μ f θSeq '' multistageFeasibleSet proj 𝒳 sInit t H)

theorem multistageOptimalValue_def (μ : Measure Ω) (proj : X → S) (𝒳 : ℕ → S → Set X)
    (sInit : S) (t H : ℕ) (f : X → Θ → ℝ) (θSeq : Ω → Fin H → Θ) :
    multistageOptimalValue μ proj 𝒳 sInit t H f θSeq =
      sInf (expectedMultistageObj μ f θSeq '' multistageFeasibleSet proj 𝒳 sInit t H) := rfl

/-- Every feasible trajectory `x ∈ multistageFeasibleSet proj 𝒳 sInit t H` upper-bounds
`multistageOptimalValue` whenever the feasible expected objectives are bounded below. -/
theorem multistageOptimalValue_le {H : ℕ} {μ : Measure Ω} {proj : X → S} {𝒳 : ℕ → S → Set X}
    {sInit : S} {t : ℕ} {f : X → Θ → ℝ} {θSeq : Ω → Fin H → Θ} {x : Fin H → X}
    (hbdd : BddBelow (expectedMultistageObj μ f θSeq '' multistageFeasibleSet proj 𝒳 sInit t H))
    (hx : x ∈ multistageFeasibleSet proj 𝒳 sInit t H) :
    multistageOptimalValue μ proj 𝒳 sInit t H f θSeq ≤ expectedMultistageObj μ f θSeq x :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Greatest-lower-bound property of `multistageOptimalValue` when the feasible trajectory set is
non-empty. -/
theorem le_multistageOptimalValue {H : ℕ} {μ : Measure Ω} {proj : X → S} {𝒳 : ℕ → S → Set X}
    {sInit : S} {t : ℕ} {f : X → Θ → ℝ} {θSeq : Ω → Fin H → Θ} {c : ℝ}
    (hne : (multistageFeasibleSet proj 𝒳 sInit t H).Nonempty)
    (hbound : ∀ x ∈ multistageFeasibleSet proj 𝒳 sInit t H,
      c ≤ expectedMultistageObj μ f θSeq x) :
    c ≤ multistageOptimalValue μ proj 𝒳 sInit t H f θSeq := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hbound x hx

end MultistageObjective

/-! ### 4. Battery-storage recourse and trajectory convexity witness -/

section BatteryRecourseWitness

/-- Concrete single-stage battery-storage feasible decision set on `Fin 3 → ℝ` with coordinates
`(s, x_in, x_out)`, capacity `B = 1`, charging efficiency `γ = 9 / 10`, charging limit
`c_in = 1 / 2`, and discharging limit `c_out = 1 / 5`. -/
def batteryBenchmarkStageSet (_ : ℕ) (sPrev : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x 0 = sPrev + (9 / 10 : ℝ) * x 1 - x 2 ∧
    x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ x 2 ∈ Set.Icc (0 : ℝ) (1 / 5)}

theorem batteryBenchmarkStageSet_def (k : ℕ) (sPrev : ℝ) :
    batteryBenchmarkStageSet k sPrev =
      {x | x 0 = sPrev + (9 / 10 : ℝ) * x 1 - x 2 ∧
        x 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        x 1 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
        x 2 ∈ Set.Icc (0 : ℝ) (1 / 5)} := rfl

/-- **Relatively complete recourse on `[0, 1]`** for `batteryBenchmarkStageSet`: from any stored
energy `s ∈ [0, 1]`, the idle decision `(s, 0, 0)` satisfies all stage constraints and keeps the
resulting state `x 0 = s` inside `[0, 1]`. -/
theorem hasRelativelyCompleteRecourseOn_batteryBenchmarkStageSet :
    HasRelativelyCompleteRecourseOn (Set.Icc (0 : ℝ) 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))
      batteryBenchmarkStageSet := by
  intro k s hs
  refine ⟨![s, 0, 0], ?_, hs⟩
  simp only [batteryBenchmarkStageSet, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, sub_zero, true_and]
  exact ⟨hs, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩

/-- **Sharpness against unrestricted `HasCompleteRecourse`**: `batteryBenchmarkStageSet` does *not*
have unrestricted complete recourse on all of `ℝ`, because from `sPrev = 2` the maximum discharge
`1 / 5` leaves `x 0 ≥ 9 / 5 > 1`. -/
theorem not_hasCompleteRecourse_batteryBenchmarkStageSet :
    ¬ HasCompleteRecourse batteryBenchmarkStageSet := by
  intro hrec
  obtain ⟨x, hx⟩ := hrec 0 2
  rcases hx with ⟨hdyn, ⟨_, hx0_hi⟩, ⟨hx1_lo, _⟩, ⟨_, hx2_hi⟩⟩
  linarith

/-- **Joint convexity and non-emptiness** of the $H$-stage battery-storage feasible trajectory set
starting from half capacity `sInit = 1 / 2` over any horizon `H : ℕ`. -/
theorem convex_and_nonempty_multistageFeasibleSet_batteryBenchmark (t H : ℕ) :
    Convex ℝ
        (multistageFeasibleSet
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))
          batteryBenchmarkStageSet (1 / 2 : ℝ) t H) ∧
      (multistageFeasibleSet
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))
        batteryBenchmarkStageSet (1 / 2 : ℝ) t H).Nonempty := by
  refine ⟨convex_multistageFeasibleSet
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3))
    (fun k ↦ ?_) (1 / 2 : ℝ) t H,
    nonempty_multistageFeasibleSet_of_recourse
      hasRelativelyCompleteRecourseOn_batteryBenchmarkStageSet (by norm_num) t H⟩
  rintro ⟨s₁, x₁⟩ ⟨hdyn₁, hx10, hx11, hx12⟩ ⟨s₂, x₂⟩ ⟨hdyn₂, hx20, hx21, hx22⟩ a b ha hb hab
  change x₁ 0 = s₁ + (9 / 10 : ℝ) * x₁ 1 - x₁ 2 at hdyn₁
  change x₂ 0 = s₂ + (9 / 10 : ℝ) * x₂ 1 - x₂ 2 at hdyn₂
  refine ⟨?_,
    convex_Icc (0 : ℝ) 1 hx10 hx20 ha hb hab,
    convex_Icc (0 : ℝ) (1 / 2) hx11 hx21 ha hb hab,
    convex_Icc (0 : ℝ) (1 / 5) hx12 hx22 ha hb hab⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdyn₁, hdyn₂]
  ring

end BatteryRecourseWitness

end Papers.arxiv_2405_14719
