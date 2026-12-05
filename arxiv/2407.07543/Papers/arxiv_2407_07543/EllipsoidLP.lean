module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarel Cohen, Lior Kamma, Aikaterini
   Niklanovits, "A New Approach for Approximating Directed Rooted Networks", arXiv:2407.07543,
   https://arxiv.org/abs/2407.07543. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Hitting Set LP Relaxation and Ellipsoid Solver

This module formalizes the implicit hitting-set LP relaxation \eqref{appEq:HSLP}
(`main.tex:606-618`) and its ellipsoid-method solver built on `Cslib.Algorithms.Ellipsoid.run` and
`center_mem_of_ball_subset` from `CslibFrontier.Algorithms.Ellipsoid.Basic`.

## Main definitions

* `Papers.arxiv_2407_07543.HittingSetInstance`: finite weighted hitting-set instance
  $(E, w, \mathcal{S})$ with integral feasibility (`IsFeasible`), weight (`setWeight`), optimal
  value (`optHittingSet`), and LP relaxation (`IsLPFeasible`, `lpWeight`).
* `Papers.arxiv_2407_07543.HittingSetInstance.IsCoverSepOracle`: contract for a covering
  separation oracle on non-negative vectors.
* `Papers.arxiv_2407_07543.HittingSetInstance.lpPolytope`, `lpSepPolytope`, `ellipsoidProbe`,
  `ellipsoidSolveLP`: exact-arithmetic doubling-search ellipsoid LP solver.

## Main results

* `Papers.arxiv_2407_07543.HittingSetInstance.lpSepPolytope_isStrongSeparationOracle`: converts
  a covering separation oracle into a `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle`.
* `Papers.arxiv_2407_07543.HittingSetInstance.ellipsoidSolveLP_spec`: produces a clamped
  LP-feasible vector $x \in [0, 1]^E$ with $w(x) \le 4 \cdot \mathrm{opt}(H)$.
-/

public section

namespace Papers.arxiv_2407_07543

open Cslib.Algorithms.Ellipsoid

section HittingSetDefs

/-- An implicit hitting set instance $(E, w, \mathcal{S})$ (`main.tex:607`) with finite ground set
`E`, non-negative weights `weight`, and a family `sets` of nonempty subsets of `E`. -/
@[ext]
structure HittingSetInstance (E : Type*) [Fintype E] [DecidableEq E] where
  /-- The family $\mathcal{S} \subseteq 2^E$ of subsets to hit. -/
  sets : Finset (Finset E)
  /-- Non-negative weight function $w : E \to \mathbb{R}$. -/
  weight : E → ℝ
  /-- Every element of $E$ has non-negative weight. -/
  weight_nonneg : ∀ e, 0 ≤ weight e
  /-- Every set $U \in \mathcal{S}$ is nonempty (ensuring feasibility). -/
  sets_nonempty : ∀ U ∈ sets, U.Nonempty

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A subset $F \subseteq E$ is a feasible hitting set if $F \cap U \neq \emptyset$ for all
$U \in \mathcal{S}$. -/
def HittingSetInstance.IsFeasible (H : HittingSetInstance E) (F : Finset E) : Prop :=
  ∀ U ∈ H.sets, (F ∩ U).Nonempty

/-- Decidability of `H.IsFeasible F`. -/
instance instDecidableHittingSetFeasible (H : HittingSetInstance E) (F : Finset E) :
    Decidable (H.IsFeasible F) :=
  inferInstanceAs (Decidable (∀ U ∈ H.sets, (F ∩ U).Nonempty))

/-- Weight $w(F) = \sum_{e \in F} w_e$ of a hitting set $F \subseteq E$. -/
def HittingSetInstance.setWeight (H : HittingSetInstance E) (F : Finset E) : ℝ :=
  ∑ e ∈ F, H.weight e

/-- Fractional LP objective $w(x) = \sum_{e \in E} w_e x_e$. -/
def HittingSetInstance.lpWeight (H : HittingSetInstance E) (x : E → ℝ) : ℝ :=
  ∑ e, H.weight e * x e

/-- Feasibility of $x \in \mathbb{R}^E$ for the hitting-set LP \eqref{appEq:HSLP}
(`main.tex:609-618`). -/
structure HittingSetInstance.IsLPFeasible (H : HittingSetInstance E) (x : E → ℝ) : Prop where
  /-- Non-negativity $x_e \ge 0$ for all $e \in E$. -/
  nonneg : ∀ e, 0 ≤ x e
  /-- Covering constraints $\sum_{e \in U} x_e \ge 1$ for all $U \in \mathcal{S}$. -/
  cover : ∀ U ∈ H.sets, 1 ≤ ∑ e ∈ U, x e

/-- Optimal integral hitting-set weight $\mathrm{opt}(H)$. -/
noncomputable def HittingSetInstance.optHittingSet (H : HittingSetInstance E) : ℝ := by
  let S := (Finset.univ.filter (fun F : Finset E ↦ H.IsFeasible F)).image H.setWeight
  have hne : S.Nonempty := by
    refine ⟨H.setWeight Finset.univ, Finset.mem_image.mpr ⟨Finset.univ, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun U hU ↦ ?_⟩
    simpa [Finset.univ_inter] using H.sets_nonempty U hU
  exact S.min' hne

/-- Characterization of `H.IsFeasible F`. -/
theorem HittingSetInstance.isFeasible_iff {H : HittingSetInstance E} {F : Finset E} :
    H.IsFeasible F ↔ ∀ U ∈ H.sets, (F ∩ U).Nonempty := by
  rfl

/-- Expression of `H.setWeight F` as a finite sum. -/
theorem HittingSetInstance.setWeight_eq_sum (H : HittingSetInstance E) (F : Finset E) :
    H.setWeight F = ∑ e ∈ F, H.weight e := by
  rfl

/-- Expression of `H.lpWeight x` as a finite sum. -/
theorem HittingSetInstance.lpWeight_eq_sum (H : HittingSetInstance E) (x : E → ℝ) :
    H.lpWeight x = ∑ e, H.weight e * x e := by
  rfl

/-- Non-negativity of `H.setWeight F`. -/
theorem HittingSetInstance.setWeight_nonneg (H : HittingSetInstance E) (F : Finset E) :
    0 ≤ H.setWeight F :=
  Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e

/-- Subadditivity of `H.setWeight` on unions. -/
theorem HittingSetInstance.setWeight_union_le (H : HittingSetInstance E) (A B : Finset E) :
    H.setWeight (A ∪ B) ≤ H.setWeight A + H.setWeight B := by
  rw [H.setWeight_eq_sum, H.setWeight_eq_sum, H.setWeight_eq_sum]
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := H.weight)
  have hnn : 0 ≤ ∑ e ∈ A ∩ B, H.weight e := Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e
  linarith

/-- Non-negativity of `H.lpWeight x` when `0 ≤ x`. -/
theorem HittingSetInstance.lpWeight_nonneg (H : HittingSetInstance E) {x : E → ℝ}
    (hx : ∀ e, 0 ≤ x e) : 0 ≤ H.lpWeight x :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (H.weight_nonneg e) (hx e)

/-- The indicator vector of any feasible hitting set is LP-feasible with the same weight. -/
theorem HittingSetInstance.indicator_isLPFeasible (H : HittingSetInstance E) {F : Finset E}
    (hF : H.IsFeasible F) :
    H.IsLPFeasible (fun e ↦ if e ∈ F then 1 else 0) ∧
      H.lpWeight (fun e ↦ if e ∈ F then 1 else 0) = H.setWeight F := by
  refine ⟨⟨fun e ↦ by split_ifs <;> linarith, fun U hU ↦ ?_⟩, ?_⟩
  · obtain ⟨e₀, he₀⟩ := hF U hU
    rw [Finset.mem_inter] at he₀
    have h1 : (if e₀ ∈ F then (1 : ℝ) else 0) ≤ ∑ e ∈ U, (if e ∈ F then (1 : ℝ) else 0) :=
      Finset.single_le_sum (f := fun e ↦ if e ∈ F then (1 : ℝ) else 0)
        (fun e _ ↦ by split_ifs <;> linarith) he₀.2
    simpa [he₀.1] using h1
  · rw [H.lpWeight_eq_sum, H.setWeight_eq_sum]
    have h : ∀ e : E, H.weight e * (if e ∈ F then 1 else 0) = if e ∈ F then H.weight e else 0 := by
      intro e
      split_ifs <;> ring
    simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

/-- Attainment of `H.optHittingSet`. -/
theorem HittingSetInstance.exists_optHittingSet (H : HittingSetInstance E) :
    ∃ F : Finset E, H.IsFeasible F ∧ H.setWeight F = H.optHittingSet := by
  unfold HittingSetInstance.optHittingSet
  set S := (Finset.univ.filter (fun F : Finset E ↦ H.IsFeasible F)).image H.setWeight
  have hne : S.Nonempty := by
    refine ⟨H.setWeight Finset.univ, Finset.mem_image.mpr ⟨Finset.univ, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun U hU ↦ ?_⟩
    simpa [Finset.univ_inter] using H.sets_nonempty U hU
  have hmem := Finset.min'_mem S hne
  rcases Finset.mem_image.mp hmem with ⟨F, hF, heq⟩
  exact ⟨F, (Finset.mem_filter.mp hF).2, heq⟩

/-- Every feasible hitting set has weight at least `H.optHittingSet`. -/
theorem HittingSetInstance.optHittingSet_le (H : HittingSetInstance E) {F : Finset E}
    (hF : H.IsFeasible F) : H.optHittingSet ≤ H.setWeight F := by
  unfold HittingSetInstance.optHittingSet
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩, rfl⟩)

/-- Clamping any LP-feasible solution `y` to `[0, 1]^E` preserves LP feasibility without
increasing `lpWeight`. -/
theorem HittingSetInstance.clamp_isLPFeasible (H : HittingSetInstance E) {y : E → ℝ}
    (hy : H.IsLPFeasible y) :
    H.IsLPFeasible (fun e ↦ min (y e) 1) ∧
      (∀ e, 0 ≤ min (y e) 1 ∧ min (y e) 1 ≤ 1) ∧
      H.lpWeight (fun e ↦ min (y e) 1) ≤ H.lpWeight y := by
  refine ⟨⟨fun e ↦ le_min (hy.nonneg e) zero_le_one, fun U hU ↦ ?_⟩,
    fun e ↦ ⟨le_min (hy.nonneg e) zero_le_one, min_le_right _ _⟩, ?_⟩
  · by_cases hbig : ∃ e ∈ U, 1 ≤ y e
    · obtain ⟨e₀, he₀U, he₀1⟩ := hbig
      have h1 : min (y e₀) 1 ≤ ∑ e ∈ U, min (y e) 1 :=
        Finset.single_le_sum (f := fun e ↦ min (y e) 1)
          (fun e _ ↦ le_min (hy.nonneg e) zero_le_one) he₀U
      rw [min_eq_right he₀1] at h1
      exact h1
    · push Not at hbig
      have heq : ∑ e ∈ U, min (y e) 1 = ∑ e ∈ U, y e :=
        Finset.sum_congr rfl fun e he ↦ min_eq_left (hbig e he).le
      rw [heq]
      exact hy.cover U hU
  · rw [H.lpWeight_eq_sum, H.lpWeight_eq_sum]
    exact Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (min_le_left _ _) (H.weight_nonneg e)

end HittingSetDefs

section EllipsoidLPSolver

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Contract for a covering-constraint separation oracle for \eqref{appEq:HSLP}: given any
non-negative vector `z : E → ℝ`, it either certifies `H.IsLPFeasible z` (`none`) or returns a
violated set `U ∈ H.sets` with `∑ e ∈ U, z e < 1` (`some U`). -/
structure HittingSetInstance.IsCoverSepOracle (H : HittingSetInstance E)
    (sep : (E → ℝ) → Option (Finset E)) : Prop where
  /-- Returning `none` on `z ≥ 0` certifies LP feasibility. -/
  mem_of_eq_none : ∀ z, (∀ e, 0 ≤ z e) → sep z = none → H.IsLPFeasible z
  /-- Returning `some U` on `z ≥ 0` produces a violated constraint `U ∈ H.sets`. -/
  violated_of_eq_some : ∀ z U, (∀ e, 0 ≤ z e) → sep z = some U →
    U ∈ H.sets ∧ ∑ e ∈ U, z e < 1

/-- The feasible polytope for target bound `B`:
`0 ≤ x_e ≤ 2`, `∑_{e ∈ U} x_e ≥ 1` for all `U ∈ H.sets`, and `w · x ≤ 2 B`. -/
def HittingSetInstance.lpPolytope (H : HittingSetInstance E) (B : ℝ) : Set (E → ℝ) :=
  { x | (∀ e, 0 ≤ x e ∧ x e ≤ 2) ∧ H.IsLPFeasible x ∧ H.lpWeight x ≤ 2 * B }

/-- Strong separation oracle for `H.lpPolytope B` derived from a covering separation oracle
`sep`. -/
noncomputable def HittingSetInstance.lpSepPolytope (H : HittingSetInstance E)
    (sep : (E → ℝ) → Option (Finset E)) (B : ℝ) (z : E → ℝ) : Option (E → ℝ) := by
  classical
  exact if hneg : ∃ e, z e < 0 then
    some (fun e' ↦ if e' = hneg.choose then -1 else 0)
  else if hhi : ∃ e, 2 < z e then
    some (fun e' ↦ if e' = hhi.choose then 1 else 0)
  else if 2 * B < H.lpWeight z then
    some H.weight
  else
    match sep z with
    | none => none
    | some U => some (fun e ↦ if e ∈ U then -1 else 0)

/-- `lpSepPolytope` is a `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle` for
`H.lpPolytope B` whenever `0 ≤ B`. -/
theorem HittingSetInstance.lpSepPolytope_isStrongSeparationOracle (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep) {B : ℝ} (hB : 0 ≤ B) :
    IsStrongSeparationOracle (H.lpPolytope B) (H.lpSepPolytope sep B) := by
  classical
  constructor
  · intro z hz
    unfold HittingSetInstance.lpSepPolytope at hz
    by_cases hneg : ∃ e, z e < 0
    · simp only [hneg, ↓reduceDIte, reduceCtorEq] at hz
    · simp only [hneg, ↓reduceDIte] at hz
      push Not at hneg
      by_cases hhi : ∃ e, 2 < z e
      · simp only [hhi, ↓reduceDIte, reduceCtorEq] at hz
      · simp only [hhi, ↓reduceDIte] at hz
        push Not at hhi
        by_cases hwt : 2 * B < H.lpWeight z
        · simp only [hwt, ↓reduceIte, reduceCtorEq] at hz
        · simp only [hwt, ↓reduceIte] at hz
          push Not at hwt
          cases hcall : sep z with
          | none =>
            exact ⟨fun e ↦ ⟨hneg e, hhi e⟩, hsep.mem_of_eq_none z hneg hcall, hwt⟩
          | some U =>
            simp only [hcall, reduceCtorEq] at hz
  · intro z a ha
    unfold HittingSetInstance.lpSepPolytope at ha
    by_cases hneg : ∃ e, z e < 0
    · simp only [hneg, ↓reduceDIte, Option.some.injEq] at ha
      subst ha
      intro h0
      have := congrFun h0 hneg.choose
      simp at this
    · simp only [hneg, ↓reduceDIte] at ha
      push Not at hneg
      by_cases hhi : ∃ e, 2 < z e
      · simp only [hhi, ↓reduceDIte, Option.some.injEq] at ha
        subst ha
        intro h0
        have := congrFun h0 hhi.choose
        simp at this
      · simp only [hhi, ↓reduceDIte] at ha
        push Not at hhi
        by_cases hwt : 2 * B < H.lpWeight z
        · simp only [hwt, ↓reduceIte, Option.some.injEq] at ha
          subst ha
          intro h0
          have hwz : H.lpWeight z = 0 := by
            rw [H.lpWeight_eq_sum]
            simp [h0]
          linarith
        · simp only [hwt, ↓reduceIte] at ha
          cases hcall : sep z with
          | none => simp only [hcall, reduceCtorEq] at ha
          | some U =>
            simp only [hcall, Option.some.injEq] at ha
            subst ha
            have hU := (hsep.violated_of_eq_some z U hneg hcall).1
            obtain ⟨e₀, he₀⟩ := H.sets_nonempty U hU
            intro h0
            have := congrFun h0 e₀
            simp [he₀] at this
  · intro z a ha x hx
    unfold HittingSetInstance.lpSepPolytope at ha
    by_cases hneg : ∃ e, z e < 0
    · simp only [hneg, ↓reduceDIte, Option.some.injEq] at ha
      subst ha
      have hdot : ∀ y : E → ℝ, (fun e' ↦ if e' = hneg.choose then (-1 : ℝ) else 0) ⬝ᵥ y =
          -y hneg.choose := by
        intro y
        simp [dotProduct]
      rw [hdot x, hdot z]
      have hx0 := (hx.1 hneg.choose).1
      have hz0 := hneg.choose_spec
      linarith
    · simp only [hneg, ↓reduceDIte] at ha
      push Not at hneg
      by_cases hhi : ∃ e, 2 < z e
      · simp only [hhi, ↓reduceDIte, Option.some.injEq] at ha
        subst ha
        have hdot : ∀ y : E → ℝ, (fun e' ↦ if e' = hhi.choose then (1 : ℝ) else 0) ⬝ᵥ y =
            y hhi.choose := by
          intro y
          simp [dotProduct]
        rw [hdot x, hdot z]
        have hx2 := (hx.1 hhi.choose).2
        have hz2 := hhi.choose_spec
        linarith
      · simp only [hhi, ↓reduceDIte] at ha
        push Not at hhi
        by_cases hwt : 2 * B < H.lpWeight z
        · simp only [hwt, ↓reduceIte, Option.some.injEq] at ha
          subst ha
          have hdot : ∀ y : E → ℝ, H.weight ⬝ᵥ y = H.lpWeight y := fun y ↦ by
            rw [H.lpWeight_eq_sum, dotProduct]
          rw [hdot x, hdot z]
          linarith [hx.2.2]
        · simp only [hwt, ↓reduceIte] at ha
          cases hcall : sep z with
          | none => simp only [hcall, reduceCtorEq] at ha
          | some U =>
            simp only [hcall, Option.some.injEq] at ha
            subst ha
            have hviol := hsep.violated_of_eq_some z U hneg hcall
            have hdot : ∀ y : E → ℝ, (fun e ↦ if e ∈ U then (-1 : ℝ) else 0) ⬝ᵥ y =
                -(∑ e ∈ U, y e) := by
              intro y
              simp only [dotProduct, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_mem,
                Finset.univ_inter, Finset.sum_neg_distrib]
            rw [hdot x, hdot z]
            have hxU := hx.2.1.cover U hviol.1
            linarith [hviol.2]

/-- Explicit polynomial iteration budget for the ellipsoid feasibility check at objective bound
`B > 0`: $N(B) = \lfloor 2 n (n + 1) \ln(8 n^2 (1 + (\sum w_e + 1) / B)) \rfloor + 1$. -/
noncomputable def HittingSetInstance.ellipsoidSteps (H : HittingSetInstance E) (B : ℝ) : ℕ :=
  let n : ℝ := (Fintype.card E : ℝ)
  let W : ℝ := (∑ e, H.weight e) + 1
  Nat.floor (2 * n * (n + 1) * Real.log (8 * n ^ 2 * (1 + W / B))) + 1

/-- Single ellipsoid feasibility probe at target bound `B > 0` using
`Cslib.Algorithms.Ellipsoid.run`. -/
noncomputable def HittingSetInstance.ellipsoidProbe (H : HittingSetInstance E)
    (sep : (E → ℝ) → Option (Finset E)) (B : ℝ) : E → ℝ :=
  let R : ℝ := 2 * Real.sqrt (Fintype.card E : ℝ)
  (run (H.lpSepPolytope sep B) ((R ^ 2) • (1 : Matrix E E ℝ)) 0 (H.ellipsoidSteps B)).center

/-- **Ellipsoid feasibility guarantee**: if `0 < B`, `[Nonempty E]`, and there exists an
LP-feasible vector `x* ∈ [0, 1]^E` with `H.lpWeight x* ≤ B`, then `H.ellipsoidProbe sep B` lies
in `H.lpPolytope B`. -/
theorem HittingSetInstance.ellipsoidProbe_mem [Nonempty E] (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep)
    {B : ℝ} (hB : 0 < B) {x_star : E → ℝ} (hx01 : ∀ e, 0 ≤ x_star e ∧ x_star e ≤ 1)
    (hxfeas : H.IsLPFeasible x_star) (hxB : H.lpWeight x_star ≤ B) :
    H.ellipsoidProbe sep B ∈ H.lpPolytope B := by
  set n : ℝ := (Fintype.card E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  set W : ℝ := (∑ e, H.weight e) + 1
  have hW_pos : 0 < W := by
    have : 0 ≤ ∑ e, H.weight e := Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e
    linarith
  set δ : ℝ := min (1 / 2) (B / (2 * W))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hB (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_B : δ ≤ B / (2 * W) := min_le_right _ _
  set r : ℝ := δ / (2 * n)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  set R : ℝ := 2 * Real.sqrt n
  have hR_pos : 0 < R := by positivity
  set z : E → ℝ := fun e ↦ x_star e + δ
  have hinner : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ H.lpPolytope B := by
    intro x hxball
    have hcoord : ∀ e : E, |x e - z e| ≤ r := by
      intro e
      have hsq : (x e - z e) ^ 2 ≤ r ^ 2 := by
        have hsum : (x e - z e) ^ 2 ≤ (x - z) ⬝ᵥ (x - z) := by
          unfold dotProduct
          have h1 : (x e - z e) * (x e - z e) ≤ ∑ e', (x e' - z e') * (x e' - z e') :=
            Finset.single_le_sum (f := fun e' ↦ (x e' - z e') * (x e' - z e'))
              (fun e' _ ↦ mul_self_nonneg _) (Finset.mem_univ e)
          simpa [sq] using h1
        exact hsum.trans hxball
      have habs : |x e - z e| ≤ |r| := sq_le_sq.mp hsq
      rwa [abs_of_pos hr_pos] at habs
    have hr_le : r ≤ δ / 2 := by
      unfold r
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hxbounds : ∀ e, 0 ≤ x e ∧ x e ≤ 2 := by
      intro e
      have hc := abs_le.mp (hcoord e)
      have h01 := hx01 e
      refine ⟨by dsimp [z] at hc; linarith, by dsimp [z] at hc; linarith⟩
    refine ⟨hxbounds, ⟨fun e ↦ (hxbounds e).1, fun U hU ↦ ?_⟩, ?_⟩
    · have hUcard : (1 : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr (H.sets_nonempty U hU)
      have hsum : ∑ e ∈ U, (x_star e + (δ - r)) ≤ ∑ e ∈ U, x e := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hc := abs_le.mp (hcoord e)
        dsimp [z] at hc
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
      have hcov := hxfeas.cover U hU
      have hpos_dr : 0 ≤ δ - r := by linarith
      nlinarith
    · rw [H.lpWeight_eq_sum]
      have hsum : ∑ e, H.weight e * x e ≤ ∑ e, H.weight e * (x_star e + (δ + r)) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have hc := abs_le.mp (hcoord e)
        have hle : x e ≤ x_star e + (δ + r) := by dsimp [z] at hc; linarith
        exact mul_le_mul_of_nonneg_left hle (H.weight_nonneg e)
      have hexp : ∑ e, H.weight e * (x_star e + (δ + r)) =
          H.lpWeight x_star + (δ + r) * ∑ e, H.weight e := by
        rw [H.lpWeight_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      have hδW : δ * W ≤ B / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hδ_B hW_pos.le
        have heq : B / (2 * W) * W = B / 2 := by
          field_simp [hW_pos.ne']
        linarith
      have hWge : ∑ e, H.weight e ≤ W := by linarith
      have hδr : δ + r ≤ 2 * δ := by linarith
      have hterm : (δ + r) * ∑ e, H.weight e ≤ B := by
        calc (δ + r) * ∑ e, H.weight e
            ≤ (2 * δ) * W := mul_le_mul hδr hWge (Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e)
              (by linarith)
          _ = 2 * (δ * W) := by ring
          _ ≤ 2 * (B / 2) := by linarith
          _ = B := by ring
      linarith
  have houter : H.lpPolytope B ⊆ {x | (x - 0) ⬝ᵥ (x - 0) ≤ R ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, sub_zero, dotProduct]
    have hRsq : R ^ 2 = 4 * n := by
      unfold R
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      ring
    rw [hRsq]
    calc ∑ e : E, x e * x e
        ≤ ∑ _e : E, (4 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have h0 := (hx.1 e).1
          have h2 := (hx.1 e).2
          nlinarith
      _ = 4 * n := by simp [n, mul_comm]
  have hratio : R / r ≤ 8 * n ^ 2 * (1 + W / B) := by
    have hinv_δ : 1 / δ ≤ 2 * (1 + W / B) := by
      unfold δ
      rcases min_cases (1 / 2 : ℝ) (B / (2 * W)) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]
        have : 0 ≤ W / B := by positivity
        linarith
      · rw [heq, one_div_div]
        have : 2 * W / B = 2 * (W / B) := by ring
        linarith
    have hsqrt_le : Real.sqrt n ≤ n := by
      have : Real.sqrt n ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hn_pos.le] at this
    have hRr : R / r = 4 * n * Real.sqrt n * (1 / δ) := by
      unfold R r
      field_simp [hn_pos.ne', hδ_pos.ne']
      ring
    rw [hRr]
    calc 4 * n * Real.sqrt n * (1 / δ)
        ≤ 4 * n * n * (2 * (1 + W / B)) := by
          refine mul_le_mul ?_ hinv_δ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 8 * n ^ 2 * (1 + W / B) := by ring
  have hN : 2 * n * (n + 1) * Real.log (R / r) < (H.ellipsoidSteps B : ℝ) := by
    have hlog : Real.log (R / r) ≤ Real.log (8 * n ^ 2 * (1 + W / B)) :=
      Real.log_le_log (div_pos hR_pos hr_pos) hratio
    have hmul : 2 * n * (n + 1) * Real.log (R / r) ≤
        2 * n * (n + 1) * Real.log (8 * n ^ 2 * (1 + W / B)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hlt : 2 * n * (n + 1) * Real.log (8 * n ^ 2 * (1 + W / B)) <
        (H.ellipsoidSteps B : ℝ) := by
      unfold HittingSetInstance.ellipsoidSteps
      push_cast
      exact Nat.lt_floor_add_one _
    exact lt_of_le_of_lt hmul hlt
  exact center_mem_of_ball_subset (H.lpSepPolytope_isStrongSeparationOracle hsep hB.le)
    hr_pos hR_pos hinner houter hN

/-- Doubling-search ellipsoid LP solver (`ellipsoidSolveLP`):
1. First checks whether the zero-weight indicator `z₀` is already feasible (returning it with
   weight `0` if so).
2. Otherwise, `w_min = min {w_e : w_e > 0} > 0` is a lower bound on the LP optimum, and doubling
   `B j = 2^j * w_min` finds the smallest `j` where `ellipsoidProbe sep (B j)` succeeds, returning
   its coordinatewise clamp to `[0, 1]^E`. -/
noncomputable def HittingSetInstance.ellipsoidSolveLP (H : HittingSetInstance E)
    (sep : (E → ℝ) → Option (Finset E)) : E → ℝ := by
  classical
  let z₀ : E → ℝ := fun e ↦ if H.weight e = 0 then 1 else 0
  exact if sep z₀ = none then z₀
  else
    let P := Finset.univ.filter (fun e : E ↦ 0 < H.weight e)
    if hP : P.Nonempty then
      let w_min : ℝ := (P.image H.weight).min' (hP.image _)
      let W_sum : ℝ := ∑ e, H.weight e
      let K : ℕ := Nat.clog 2 (Nat.ceil (W_sum / w_min))
      let B : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * w_min
      if hex : ∃ j ≤ K, H.lpSepPolytope sep (B j) (H.ellipsoidProbe sep (B j)) = none then
        let j₀ := Nat.find hex
        fun e ↦ min (H.ellipsoidProbe sep (B j₀) e) 1
      else fun _ ↦ 1
    else z₀

/-- Upper bound on the total number of separation-oracle calls made by `ellipsoidSolveLP`. -/
noncomputable def HittingSetInstance.ellipsoidSolveCalls (H : HittingSetInstance E) : ℕ := by
  classical
  let P := Finset.univ.filter (fun e : E ↦ 0 < H.weight e)
  exact if hP : P.Nonempty then
    let w_min : ℝ := (P.image H.weight).min' (hP.image _)
    let W_sum : ℝ := ∑ e, H.weight e
    let K : ℕ := Nat.clog 2 (Nat.ceil (W_sum / w_min))
    1 + (K + 1) * (H.ellipsoidSteps w_min + 1)
  else 1

/-- **Correctness and $4$-optimality of `ellipsoidSolveLP`**: given any covering separation oracle
`sep`, `ellipsoidSolveLP` returns a clamped LP-feasible solution `x ∈ [0, 1]^E` whose LP weight is
at most `4 * H.lpWeight y` for every LP-feasible `y` (and hence `≤ 4 * H.optHittingSet`). -/
theorem HittingSetInstance.ellipsoidSolveLP_spec (H : HittingSetInstance E)
    {sep : (E → ℝ) → Option (Finset E)} (hsep : H.IsCoverSepOracle sep) :
    let x := H.ellipsoidSolveLP sep
    H.IsLPFeasible x ∧ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ y, H.IsLPFeasible y → H.lpWeight x ≤ 4 * H.lpWeight y) ∧
      H.lpWeight x ≤ 4 * H.optHittingSet := by
  classical
  set z₀ : E → ℝ := fun e ↦ if H.weight e = 0 then 1 else 0
  have hz₀_nn : ∀ e, 0 ≤ z₀ e := fun e ↦ by dsimp [z₀]; split_ifs <;> linarith
  have hz₀_01 : ∀ e, 0 ≤ z₀ e ∧ z₀ e ≤ 1 := fun e ↦ by
    dsimp [z₀]
    split_ifs <;> constructor <;> linarith
  have hz₀_wt : H.lpWeight z₀ = 0 := by
    rw [H.lpWeight_eq_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    dsimp [z₀]
    split_ifs with h0
    · simp [h0]
    · simp
  have hmain :
      let x := H.ellipsoidSolveLP sep
      H.IsLPFeasible x ∧ (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
        (∀ y, H.IsLPFeasible y → H.lpWeight x ≤ 4 * H.lpWeight y) := by
    by_cases hz₀ : sep z₀ = none
    · have hx_eq : H.ellipsoidSolveLP sep = z₀ := by
        unfold HittingSetInstance.ellipsoidSolveLP
        simp only [z₀, hz₀, ↓reduceIte]
      rw [hx_eq]
      refine ⟨hsep.mem_of_eq_none z₀ hz₀_nn hz₀, hz₀_01, fun y hy ↦ ?_⟩
      rw [hz₀_wt]
      linarith [H.lpWeight_nonneg hy.nonneg]
    · cases hcall : sep z₀ with
      | none => exact absurd hcall hz₀
      | some U₀ =>
        have hviol := hsep.violated_of_eq_some z₀ U₀ hz₀_nn hcall
        have hU₀_pos : ∀ e ∈ U₀, 0 < H.weight e := by
          intro e he
          have hne0 : H.weight e ≠ 0 := by
            intro h0
            have h1 : z₀ e ≤ ∑ e' ∈ U₀, z₀ e' :=
              Finset.single_le_sum (f := z₀) (fun e' _ ↦ hz₀_nn e') he
            have hz1 : z₀ e = 1 := by simp [z₀, h0]
            linarith [hviol.2]
          exact lt_of_le_of_ne (H.weight_nonneg e) hne0.symm
        obtain ⟨e₀, he₀⟩ := H.sets_nonempty U₀ hviol.1
        have : Nonempty E := ⟨e₀⟩
        set P := Finset.univ.filter (fun e : E ↦ 0 < H.weight e)
        have hP : P.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₀_pos e₀ he₀⟩⟩
        set w_min : ℝ := (P.image H.weight).min' (hP.image _)
        have hw_min_pos : 0 < w_min := by
          have hmem := Finset.min'_mem (P.image H.weight) (hP.image _)
          rcases Finset.mem_image.mp hmem with ⟨e, heP, heq⟩
          change 0 < (P.image H.weight).min' (hP.image _)
          rw [← heq]
          exact (Finset.mem_filter.mp heP).2
        have hw_min_le : ∀ e ∈ U₀, w_min ≤ H.weight e := fun e he ↦
          Finset.min'_le _ _ (Finset.mem_image.mpr
            ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU₀_pos e he⟩, rfl⟩)
        have hopt_ge : ∀ y, H.IsLPFeasible y → w_min ≤ H.lpWeight y := by
          intro y hy
          calc w_min
              = w_min * 1 := (mul_one _).symm
            _ ≤ w_min * ∑ e ∈ U₀, y e :=
                mul_le_mul_of_nonneg_left (hy.cover U₀ hviol.1) hw_min_pos.le
            _ = ∑ e ∈ U₀, w_min * y e := Finset.mul_sum _ _ _
            _ ≤ ∑ e ∈ U₀, H.weight e * y e :=
                Finset.sum_le_sum fun e he ↦
                  mul_le_mul_of_nonneg_right (hw_min_le e he) (hy.nonneg e)
            _ ≤ ∑ e, H.weight e * y e :=
                Finset.sum_le_univ_sum_of_nonneg fun e ↦
                  mul_nonneg (H.weight_nonneg e) (hy.nonneg e)
            _ = H.lpWeight y := (H.lpWeight_eq_sum y).symm
        set W_sum : ℝ := ∑ e, H.weight e
        set K : ℕ := Nat.clog 2 (Nat.ceil (W_sum / w_min))
        set B : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * w_min
        have hB_pos : ∀ j, 0 < B j := fun j ↦ by positivity
        have hBK : W_sum ≤ B K := by
          have h1 : W_sum / w_min ≤ (Nat.ceil (W_sum / w_min) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (W_sum / w_min) : ℝ) ≤ (2 : ℝ) ^ K := by
            exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.ceil (W_sum / w_min))
          have h3 : W_sum / w_min ≤ (2 : ℝ) ^ K := h1.trans h2
          exact (div_le_iff₀ hw_min_pos).mp h3
        have hones_feas : H.IsLPFeasible (fun _ ↦ 1) :=
          ⟨fun _ ↦ zero_le_one, fun U hU ↦ by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.one_le_card.mpr (H.sets_nonempty U hU)⟩
        have hones_wt : H.lpWeight (fun _ ↦ 1) = W_sum := by
          rw [H.lpWeight_eq_sum]
          simp [W_sum]
        have hex : ∃ j ≤ K, H.lpSepPolytope sep (B j) (H.ellipsoidProbe sep (B j)) = none := by
          refine ⟨K, le_rfl, ?_⟩
          have hmem := H.ellipsoidProbe_mem hsep (hB_pos K) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
            hones_feas (hones_wt.le.trans hBK)
          exact (H.lpSepPolytope_isStrongSeparationOracle hsep (hB_pos K).le).eq_none_iff.mpr hmem
        set j₀ := Nat.find hex
        have hj₀_spec : j₀ ≤ K ∧
            H.lpSepPolytope sep (B j₀) (H.ellipsoidProbe sep (B j₀)) = none := Nat.find_spec hex
        have hx_eq : H.ellipsoidSolveLP sep = fun e ↦ min (H.ellipsoidProbe sep (B j₀) e) 1 := by
          unfold HittingSetInstance.ellipsoidSolveLP
          simp only [z₀, hz₀, ↓reduceIte, P, hP, ↓reduceDIte, w_min, W_sum, K, B, hex, j₀]
        rw [hx_eq]
        have hprobe_mem : H.ellipsoidProbe sep (B j₀) ∈ H.lpPolytope (B j₀) :=
          (H.lpSepPolytope_isStrongSeparationOracle hsep (hB_pos j₀).le).mem_of_eq_none hj₀_spec.2
        obtain ⟨hclamp_feas, hclamp_01, hclamp_le⟩ := H.clamp_isLPFeasible hprobe_mem.2.1
        refine ⟨hclamp_feas, hclamp_01, fun y hy ↦ ?_⟩
        have hle_2B : H.lpWeight (fun e ↦ min (H.ellipsoidProbe sep (B j₀) e) 1) ≤ 2 * B j₀ :=
          hclamp_le.trans hprobe_mem.2.2
        cases hj₀ : j₀ with
        | zero =>
          have hB0 : B 0 = w_min := by simp [B]
          have hwy := hopt_ge y hy
          rw [hj₀] at hle_2B
          linarith [hle_2B, hB0, hwy, hw_min_pos]
        | succ j' =>
          have hlt_j : j' < j₀ := by omega
          have hfail : ¬ (j' ≤ K ∧
              H.lpSepPolytope sep (B j') (H.ellipsoidProbe sep (B j')) = none) :=
            Nat.find_min hex hlt_j
          have hne_none : H.lpSepPolytope sep (B j') (H.ellipsoidProbe sep (B j')) ≠ none :=
            fun h ↦ hfail ⟨by omega, h⟩
          have hnot_mem : H.ellipsoidProbe sep (B j') ∉ H.lpPolytope (B j') := by
            intro hm
            exact hne_none
              ((H.lpSepPolytope_isStrongSeparationOracle hsep (hB_pos j').le).eq_none_iff.mpr hm)
          obtain ⟨hyc_feas, hyc_01, hyc_le⟩ := H.clamp_isLPFeasible hy
          have hB_lt : B j' < H.lpWeight (fun e ↦ min (y e) 1) := by
            by_contra hle_y
            push Not at hle_y
            exact hnot_mem (H.ellipsoidProbe_mem hsep (hB_pos j') hyc_01 hyc_feas hle_y)
          have hBj_eq : B (j' + 1) = 2 * B j' := by
            simp only [B, pow_succ]
            ring
          rw [hj₀] at hle_2B
          linarith [hle_2B, hBj_eq, hB_lt, hyc_le]
  obtain ⟨h1, h2, h3⟩ := hmain
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨F_opt, hFopt, hFopt_eq⟩ := H.exists_optHittingSet
  obtain ⟨hind_feas, hind_wt⟩ := H.indicator_isLPFeasible hFopt
  calc H.lpWeight (H.ellipsoidSolveLP sep)
      ≤ 4 * H.lpWeight (fun e ↦ if e ∈ F_opt then 1 else 0) := h3 _ hind_feas
    _ = 4 * H.optHittingSet := by rw [hind_wt, hFopt_eq]

end EllipsoidLPSolver

end Papers.arxiv_2407_07543
