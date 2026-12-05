module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muideen Adegoke, Lateef O. Jolaoso,
   Mardiyyah Oduwole, "A robust regularized extreme learning machine for regression problems
   based on self-adaptive accelerated extra-gradient algorithm", arXiv:2401.15425 (v1),
   https://arxiv.org/abs/2401.15425. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15425.ELM
public import Papers.arxiv_2401_15425.Algorithm

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Formal Counterexamples for Source Discrepancies in `arXiv:2401.15425v1`

Constructs compiling genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 1)` under all
standing assumptions of Adegoke, Jolaoso, and Oduwole (`arXiv:2401.15425v1`) for the five
compiled-source discrepancies in `New_article.tex`:

1. **Eq. (195) (`\label{vip}`, Section 2.2, line 195) variational inequality sign reversal**:
   `erratum_eq195_vi_sign_counterexample` exhibits a boundary point `xBad = WithLp.toLp 2 ![1]` of
   `elmConstraintSet 1` satisfying
   `∀ x ∈ elmConstraintSet 1, inner ℝ (elmGrad 1 0 xBad) (x - xBad) ≤ 0` while
   `elmSmoothLoss 1 0 0 = 0 < 1 = elmSmoothLoss 1 0 xBad`, so `xBad` is neither a constrained
   minimizer nor a solution of `GameTheory.IsVariationalInequalitySol`.
2. **Lemma 3.2 (Section 3.1, lines 321–331) step-size monotonicity and boundedness**:
   `erratum_lemma32_step_increase`, `erratum_lemma32_diverges_without_summable`, and
   `erratum_lemma32_not_antitone_and_unbounded` show that `{λₙ}` can strictly increase
   (`λ₀ = 1 / 4 < 5 / 4 = λ₁`) and, without summability of `{ζₙ}`, grows as `λₙ = n + 1 > λ₀ + ζ₀`
   with no finite limit.
3. **Lemma 3.4 (Section 3.2, lines 362–435) omitted parameter bounds and `ℓ₁` vs `ℓ₂` summability**:
   `erratum_lemma34_lyapunov_increase` shows that without the threshold restriction of line 414,
   `lyapunovH ... 0 = 3 / 2 < 15 / 8 = lyapunovH ... 1`, while
   `erratum_lemma34_sq_summable_not_summable` exhibits `u n = 1 / ((n : ℝ) + 1)` with
   `Summable (fun n ↦ u n ^ 2)` and `¬ Summable u`.
4. **Theorem 3.5 (`\label{thmres}`, Section 3.2, lines 439–455) omitted parameter bounds**:
   `erratum_thm35_diverges_without_param_bounds` constructs an instance with `‖bₙ - cₙ‖ = 0 → 0`
   and `αₙ = 1 - 1 / (n + 2) ∈ (0, 1)` whose iterates satisfy
   `sₙ₊₁ - sₙ = WithLp.toLp 2 ![1 / (n + 2)]`, forming an unbounded partial harmonic series that
   fails to converge weakly or strongly.
5. **Theorem 3.6 (Section 3.3, lines 461–525) endpoint `ρ = 0` failure**:
   `erratum_thm36_endpoint_rho_zero` shows that at the allowed endpoint `ρ = 0` (`αₙ = βₙ = 0`)
   with `1`-strongly pseudomonotone `F = id` and unique solution `sStar = 0`, starting from
   `s₀ = WithLp.toLp 2 ![1]` freezes `sₙ = WithLp.toLp 2 ![1]` for all `n`, precluding strong or
   R-linear convergence to `0`.

## Main declarations

- `Papers.«arxiv-2401.15425».erratum_eq195_vi_sign_counterexample`
- `Papers.«arxiv-2401.15425».erratum_lemma32_step_increase`
- `Papers.«arxiv-2401.15425».erratum_lemma32_diverges_without_summable`
- `Papers.«arxiv-2401.15425».erratum_lemma32_not_antitone_and_unbounded`
- `Papers.«arxiv-2401.15425».erratum_lemma34_lyapunov_increase`
- `Papers.«arxiv-2401.15425».erratum_lemma34_sq_summable_not_summable`
- `Papers.«arxiv-2401.15425».erratum_thm35_diverges_without_param_bounds`
- `Papers.«arxiv-2401.15425».erratum_thm36_endpoint_rho_zero`

## Source correspondence

Anchored to `New_article.tex` (`arXiv:2401.15425v1`):

- Section 2.2, Eq. (195) (`\label{vip}`, lines 189–196):
  `erratum_eq195_vi_sign_counterexample`.
- Section 3.1, Step 2 and Lemma 3.2 (lines 290–295, 321–331):
  `erratum_lemma32_step_increase`, `erratum_lemma32_diverges_without_summable`,
  `erratum_lemma32_not_antitone_and_unbounded`.
- Section 3.2, Lemma 3.4 (lines 362–435):
  `erratum_lemma34_lyapunov_increase`, `erratum_lemma34_sq_summable_not_summable`.
- Section 3.2, Theorem 3.5 (`\label{thmres}`, lines 439–455):
  `erratum_thm35_diverges_without_param_bounds`.
- Section 3.3, Theorem 3.6 (lines 461–525):
  `erratum_thm36_endpoint_rho_zero`.
-/

public section

namespace Papers.arxiv_2401_15425

open scoped Topology

/-! ### Private 1-dimensional Euclidean helpers -/

private noncomputable abbrev unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  have hsq : ‖unitVec1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  nlinarith [norm_nonneg unitVec1]

private lemma inner_unitVec1_self : inner ℝ unitVec1 unitVec1 = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitVec1, one_pow]

private lemma unitVec1_ne_zero : unitVec1 ≠ 0 := by
  intro h
  have h0 : unitVec1 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrFun (congrArg WithLp.ofLp h) 0
  simp at h0

private lemma smul_unitVec1_eq_toLp (c : ℝ) : c • unitVec1 = WithLp.toLp 2 ![c] := by
  ext i
  fin_cases i
  simp [unitVec1]

private lemma assumption1_id_one :
    Assumption1 (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 1 := by
  refine ⟨fun x _ y _ ↦ ?_, zero_lt_one, fun x y ↦ ?_⟩
  · simp
  · simp

private lemma assumption1_zero_one :
    Assumption1 (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) 1 := by
  refine ⟨fun x _ y _ ↦ ?_, zero_lt_one, fun x y ↦ ?_⟩
  · simp
  · simp [norm_nonneg]

private lemma viSol_univ_zero {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hF0 : F 0 = 0) :
    GameTheory.IsVariationalInequalitySol (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F 0 :=
  ⟨Set.mem_univ 0, fun x _ ↦ by simp [hF0]⟩

/-! ### Erratum 1: Eq. (195) variational inequality sign reversal -/

/-- **Erratum 1 counterexample (Eq. (195), `\label{vip}`, Section 2.2, line 195)**:
on `EuclideanSpace ℝ (Fin 1)` with unit `ℓ₁`-ball `K = elmConstraintSet 1` (`[-1, 1]`),
`H = 1`, and `y = 0`, the boundary point `xBad = WithLp.toLp 2 ![1]` belongs to
`elmConstraintSet 1` and satisfies the reversed variational inequality
`∀ x ∈ elmConstraintSet 1, inner ℝ (elmGrad H y xBad) (x - xBad) ≤ 0` of Eq. (195), yet
`elmSmoothLoss H y 0 = 0 < 1 = elmSmoothLoss H y xBad`, so `xBad` is neither a constrained
minimizer of `elmSmoothLoss H y` nor a solution of
`GameTheory.IsVariationalInequalitySol (elmConstraintSet 1) (elmGrad H y)`. -/
theorem erratum_eq195_vi_sign_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := 0
    let xBad : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    xBad ∈ elmConstraintSet 1 ∧
      (∀ x ∈ elmConstraintSet 1, inner ℝ (elmGrad H y xBad) (x - xBad) ≤ 0) ∧
      elmSmoothLoss H y 0 < elmSmoothLoss H y xBad ∧
      ¬ IsMinOn (elmSmoothLoss H y) (elmConstraintSet 1) xBad ∧
      ¬ GameTheory.IsVariationalInequalitySol (elmConstraintSet 1) (elmGrad H y) xBad := by
  dsimp only
  have hxBad : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈ elmConstraintSet 1 := by
    rw [mem_elmConstraintSet_iff]
    simp
  have hrev : ∀ x ∈ elmConstraintSet 1,
      inner ℝ (elmGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (WithLp.toLp 2 ![1]))
        (x - WithLp.toLp 2 ![1]) ≤ 0 := by
    intro x hx
    rw [mem_elmConstraintSet_iff, Fin.sum_univ_one] at hx
    have hx0 : x 0 ≤ 1 := (abs_le.mp hx).2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      elmGrad_apply, Matrix.transpose_one, Matrix.one_mulVec, sub_zero, WithLp.ofLp_sub,
      Pi.sub_apply, Matrix.cons_val_zero, mul_one]
    linarith
  have hloss0 : elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := by
    simp [elmSmoothLoss_def]
  have hloss1 :
      elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (WithLp.toLp 2 ![1]) = 1 := by
    rw [elmSmoothLoss_eq_elmSquaredLoss, elmSquaredLoss_eq_sum]
    simp
  have hlt :
      elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 <
        elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (WithLp.toLp 2 ![1]) := by
    linarith
  have hnotmin :
      ¬ IsMinOn (elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0)
        (elmConstraintSet 1) (WithLp.toLp 2 ![1]) := by
    intro hmin
    have hle :
        elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (WithLp.toLp 2 ![1]) ≤
          elmSmoothLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
      hmin (zero_mem_elmConstraintSet 1)
    linarith
  have hnotvi :
      ¬ GameTheory.IsVariationalInequalitySol (elmConstraintSet 1)
        (elmGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) (WithLp.toLp 2 ![1]) := by
    intro hvi
    exact hnotmin ((isMinOn_elmSmoothLoss_iff_isVariationalInequalitySol _ _ hxBad).mpr hvi)
  exact ⟨hxBad, hrev, hlt, hnotmin, hnotvi⟩

/-! ### Erratum 2: Lemma 3.2 step-size monotonicity and boundedness -/

/-- **Erratum 2a counterexample (Lemma 3.2, Section 3.1, lines 321–331, step-size increase)**:
on `EuclideanSpace ℝ (Fin 1)` with `K = Set.univ` and `F = id` (`Assumption1 id 1` and
`Assumption2 Set.univ id`), choosing `μ = 1 / 2`, `lam₀ = 1 / 4`, `ζ = fun _ ↦ 1`, `s₀ = 0`,
and `sNegOne = 0` yields `gameLam ... 0 = 1 / 4` and `gameLam ... 1 = 5 / 4 > gameLam ... 0`,
refuting the claim that `{λₙ}` is nonincreasing. -/
theorem erratum_lemma32_step_increase :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
      { s₀ := 0, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
        ρ := 1 / 2, μ := 1 / 2, lam₀ := 1 / 4, ζ := fun _ ↦ 1 }
    Assumption1 F 1 ∧
      Assumption2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F ∧
      gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 0 = 1 / 4 ∧
      gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 1 = 5 / 4 ∧
      gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 0 <
        gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 1 := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
    { s₀ := 0, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
      ρ := 1 / 2, μ := 1 / 2, lam₀ := 1 / 4, ζ := fun _ ↦ 1 }
  have hlam0 : gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 0 = 1 / 4 := rfl
  have hb0 : gameB Set.univ_nonempty isComplete_univ convex_univ F cfg 0 = 0 := by
    simp [cfg]
  have hc0 : gameC Set.univ_nonempty isComplete_univ convex_univ F cfg 0 = 0 := by
    rw [gameC_apply, hb0]
    simp [F]
  have hlam1 : gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 1 = 5 / 4 := by
    rw [gameLam_succ, hb0, hc0, hlam0]
    simp [cfg, F]
    norm_num
  exact ⟨assumption1_id_one, ⟨0, viSol_univ_zero rfl⟩, hlam0, hlam1, by linarith⟩

/-- **Erratum 2b counterexample (Lemma 3.2, Section 3.1, lines 321–331, divergence without
summable `{ζₙ}`)**: on `EuclideanSpace ℝ (Fin 1)` with `K = Set.univ` and `F = 0`
(`Assumption1 0 1` and `Assumption2 Set.univ 0`), choosing `μ = 1 / 2`, `lam₀ = 1`,
`ζ = fun _ ↦ 1`, `s₀ = 0`, and `sNegOne = 0` yields `gameLam ... n = (n : ℝ) + 1`, so
`gameLam ... 2 = 3 > cfg.lam₀ + cfg.ζ 0` and `{λₙ}` has no finite real limit. -/
theorem erratum_lemma32_diverges_without_summable :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
      { s₀ := 0, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
        ρ := 1 / 2, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 1 }
    Assumption1 F 1 ∧
      Assumption2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F ∧
      (∀ n : ℕ, gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg n = (n : ℝ) + 1) ∧
      cfg.lam₀ + cfg.ζ 0 < gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 2 ∧
      ¬ ∃ l : ℝ,
        Filter.Tendsto (gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg)
          Filter.atTop (𝓝 l) := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
    { s₀ := 0, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
      ρ := 1 / 2, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 1 }
  have hlam : ∀ n : ℕ,
      gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg n = (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero => simp [cfg]
    | succ k ih =>
      rw [gameLam_succ, ih]
      simp [cfg, F]
  have h2 : cfg.lam₀ + cfg.ζ 0 <
      gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 2 := by
    rw [hlam 2]
    dsimp [cfg]
    norm_num
  have hnot_lim : ¬ ∃ l : ℝ,
      Filter.Tendsto (gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg)
        Filter.atTop (𝓝 l) := by
    rintro ⟨l, hl⟩
    have hl' : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop (𝓝 l) :=
      hl.congr hlam
    have htop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact not_tendsto_nhds_of_tendsto_atTop htop l hl'
  exact ⟨assumption1_zero_one, ⟨0, viSol_univ_zero rfl⟩, hlam, h2, hnot_lim⟩

/-- **Erratum 2 combined counterexample (Lemma 3.2, Section 3.1, lines 321–331)**:
combines `erratum_lemma32_step_increase` and `erratum_lemma32_diverges_without_summable`,
showing both that `{λₙ}` need not be antitone (`λ₀ = 1 / 4 < 5 / 4 = λ₁`) and that without
summability of `{ζₙ}`, `{λₙ}` exceeds `λ₀ + ζ₀` and diverges to `+∞`. -/
theorem erratum_lemma32_not_antitone_and_unbounded :
    (let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
     let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
       { s₀ := 0, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
         ρ := 1 / 2, μ := 1 / 2, lam₀ := 1 / 4, ζ := fun _ ↦ 1 }
     Assumption1 F 1 ∧
       Assumption2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F ∧
       gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 0 = 1 / 4 ∧
       gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 1 = 5 / 4 ∧
       gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 0 <
         gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 1) ∧
    (let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
     let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
       { s₀ := 0, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
         ρ := 1 / 2, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 1 }
     Assumption1 F 1 ∧
       Assumption2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F ∧
       (∀ n : ℕ, gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg n = (n : ℝ) + 1) ∧
       cfg.lam₀ + cfg.ζ 0 < gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg 2 ∧
       ¬ ∃ l : ℝ,
         Filter.Tendsto (gameLam Set.univ_nonempty isComplete_univ convex_univ F cfg)
           Filter.atTop (𝓝 l)) :=
  ⟨erratum_lemma32_step_increase, erratum_lemma32_diverges_without_summable⟩

/-! ### Erratum 3: Lemma 3.4 omitted parameter bounds and `ℓ₁` vs `ℓ₂` summability -/

/-- **Erratum 3a counterexample (Lemma 3.4(i), Section 3.2, lines 362–425, omitted parameter
bounds)**: without the threshold condition of line 414, choosing `ρ = 1 / 2 ∈ [0, 1]`,
`α = fun _ ↦ 1 / 2 ∈ (0, 1)`, `β = fun _ ↦ 1 / 2 ∈ (0, 1)`, `μ = 1 / 2`, `lam₀ = 1`, and
`ζ = fun _ ↦ 0` on `EuclideanSpace ℝ (Fin 1)` with `K = Set.univ`, `F = 0`,
`s₀ = WithLp.toLp 2 ![1]`, `sNegOne = 0`, and `sStar = 0` yields `lyapunovH ... 0 = 3 / 2` and
`lyapunovH ... 1 = 15 / 8 > lyapunovH ... 0`, refuting monotone decrease of `{Hₙ}` under
Algorithm 1's bare parameter ranges. -/
theorem erratum_lemma34_lyapunov_increase :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
      { s₀ := WithLp.toLp 2 ![1], sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
        ρ := 1 / 2, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 0 }
    let sStar : EuclideanSpace ℝ (Fin 1) := 0
    Assumption1 F 1 ∧
      GameTheory.IsVariationalInequalitySol
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F sStar ∧
      lyapunovH Set.univ_nonempty isComplete_univ convex_univ F cfg sStar 0 = 3 / 2 ∧
      lyapunovH Set.univ_nonempty isComplete_univ convex_univ F cfg sStar 1 = 15 / 8 ∧
      lyapunovH Set.univ_nonempty isComplete_univ convex_univ F cfg sStar 0 <
        lyapunovH Set.univ_nonempty isComplete_univ convex_univ F cfg sStar 1 := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
    { s₀ := unitVec1, sNegOne := 0, α := fun _ ↦ 1 / 2, β := fun _ ↦ 1 / 2,
      ρ := 1 / 2, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 0 }
  have ha0 : gameA Set.univ_nonempty isComplete_univ convex_univ F cfg 0 =
      (3 / 2 : ℝ) • unitVec1 := by
    rw [gameA_apply]
    simp only [gameS_zero, gameSPrev_zero, cfg, sub_zero]
    module
  have hb0 : gameB Set.univ_nonempty isComplete_univ convex_univ F cfg 0 =
      (3 / 2 : ℝ) • unitVec1 := by
    rw [gameB_apply]
    simp only [gameS_zero, gameSPrev_zero, cfg, sub_zero]
    module
  have hc0 : gameC Set.univ_nonempty isComplete_univ convex_univ F cfg 0 =
      (3 / 2 : ℝ) • unitVec1 := by
    rw [gameC_apply, hb0]
    simp [F]
  have hs1 : gameS Set.univ_nonempty isComplete_univ convex_univ F cfg 1 =
      (3 / 2 : ℝ) • unitVec1 := by
    rw [gameS_succ, ha0, gameE_apply, hc0]
    simp only [F, Pi.zero_apply, sub_self, smul_zero, sub_zero, cfg]
    module
  have hH0 : lyapunovH Set.univ_nonempty isComplete_univ convex_univ F cfg 0 0 = 3 / 2 := by
    rw [lyapunovH_apply]
    simp only [gameS_zero, gameSPrev_zero, cfg, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_unitVec1, one_pow]
    norm_num
  have hH1 : lyapunovH Set.univ_nonempty isComplete_univ convex_univ F cfg 0 1 = 15 / 8 := by
    rw [lyapunovH_apply, hs1, gameSPrev_succ, gameS_zero]
    have hdiff : (3 / 2 : ℝ) • unitVec1 - unitVec1 = (1 / 2 : ℝ) • unitVec1 := by module
    rw [sub_zero, sub_zero, hdiff, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num), norm_unitVec1]
    dsimp [cfg]
    norm_num
  exact ⟨assumption1_zero_one, viSol_univ_zero rfl, hH0, hH1, by linarith⟩

/-- **Erratum 3b counterexample (Lemma 3.4(ii), Section 3.2, lines 366 & 430–433, `ℓ₁` vs `ℓ₂`
summability)**: the nonnegative harmonic sequence `u n = 1 / ((n : ℝ) + 1)` is square-summable
(`Summable (fun n ↦ u n ^ 2)`) yet not summable (`¬ Summable u`), demonstrating that the
quadratic Lyapunov bound in Eq. (432) yields `ℓ₂` square-summability rather than `ℓ₁`
summability `∑ ‖sₙ - sₙ₋₁‖ < ∞`. -/
theorem erratum_lemma34_sq_summable_not_summable :
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    (∀ n : ℕ, 0 ≤ u n) ∧
      Summable (fun n : ℕ ↦ u n ^ 2) ∧
      ¬ Summable u := by
  dsimp only
  refine ⟨fun n ↦ by positivity, ?_, ?_⟩
  · have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr h2
    refine hshift.congr fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  · intro hsum
    have hshift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine hsum.congr fun n ↦ ?_
      push_cast
      rw [one_div]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hshift)

/-! ### Erratum 4: Theorem 3.5 omitted inertial/relaxation parameter bounds -/

/-- **Erratum 4 counterexample (Theorem 3.5, `\label{thmres}`, Section 3.2, lines 439–455)**:
without the inertial/relaxation parameter bounds of Lemma 3.4, on `EuclideanSpace ℝ (Fin 1)`
with `K = Set.univ`, `F = 0` (`Assumption1 0 1` and `Assumption2 Set.univ 0`), `ρ = 0`,
`α n = 1 - 1 / ((n : ℝ) + 2) ∈ (0, 1)`, `β n = 1 / 2 ∈ (0, 1)`, `μ = 1 / 2`, `lam₀ = 1`,
`ζ = fun _ ↦ 0`, `s₀ = WithLp.toLp 2 ![1]`, and `sNegOne = 0`:
- `gameB ... n = gameC ... n` for all `n` (so `‖bₙ - cₙ‖ → 0`), yet
- `sₙ₊₁ - sₙ = WithLp.toLp 2 ![1 / ((n : ℝ) + 2)]` for all `n`, so `{‖sₙ‖}` is unbounded
  and `{sₙ}` fails to converge weakly or strongly to any limit `sTilde`. -/
theorem erratum_thm35_diverges_without_param_bounds :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
    let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
      { s₀ := WithLp.toLp 2 ![1], sNegOne := 0,
        α := fun n ↦ 1 - 1 / ((n : ℝ) + 2), β := fun _ ↦ 1 / 2,
        ρ := 0, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 0 }
    Assumption1 F 1 ∧
      Assumption2 (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F ∧
      (∀ n : ℕ,
        gameB Set.univ_nonempty isComplete_univ convex_univ F cfg n =
          gameC Set.univ_nonempty isComplete_univ convex_univ F cfg n) ∧
      Filter.Tendsto
        (fun n ↦ ‖gameB Set.univ_nonempty isComplete_univ convex_univ F cfg n -
          gameC Set.univ_nonempty isComplete_univ convex_univ F cfg n‖)
        Filter.atTop (𝓝 0) ∧
      (∀ n : ℕ,
        gameS Set.univ_nonempty isComplete_univ convex_univ F cfg (n + 1) -
          gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n =
          WithLp.toLp 2 ![1 / ((n : ℝ) + 2)]) ∧
      ¬ BddAbove
        (Set.range fun n ↦ ‖gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n‖) ∧
      (¬ ∃ sTilde : EuclideanSpace ℝ (Fin 1),
        Filter.Tendsto (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg)
          Filter.atTop (𝓝 sTilde)) ∧
      (¬ ∃ sTilde : EuclideanSpace ℝ (Fin 1),
        ∀ y : EuclideanSpace ℝ (Fin 1),
          Filter.Tendsto
            (fun n ↦ inner ℝ (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n) y)
            Filter.atTop (𝓝 (inner ℝ sTilde y))) := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
    { s₀ := unitVec1, sNegOne := 0,
      α := fun n ↦ 1 - 1 / ((n : ℝ) + 2), β := fun _ ↦ 1 / 2,
      ρ := 0, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 0 }
  have hbc : ∀ n : ℕ,
      gameB Set.univ_nonempty isComplete_univ convex_univ F cfg n =
        gameC Set.univ_nonempty isComplete_univ convex_univ F cfg n := by
    intro n
    rw [gameC_apply]
    simp [F]
  have hbc_lim : Filter.Tendsto
      (fun n ↦ ‖gameB Set.univ_nonempty isComplete_univ convex_univ F cfg n -
        gameC Set.univ_nonempty isComplete_univ convex_univ F cfg n‖)
      Filter.atTop (𝓝 0) := by
    have hzero :
        (fun n ↦ ‖gameB Set.univ_nonempty isComplete_univ convex_univ F cfg n -
          gameC Set.univ_nonempty isComplete_univ convex_univ F cfg n‖) = fun _ ↦ 0 := by
      ext n
      rw [hbc n, sub_self, norm_zero]
    rw [hzero]
    exact tendsto_const_nhds
  have hstep_smul : ∀ n : ℕ,
      gameS Set.univ_nonempty isComplete_univ convex_univ F cfg (n + 1) -
        gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n =
        (1 / ((n : ℝ) + 2)) • unitVec1 := by
    intro n
    induction n with
    | zero =>
      rw [gameS_succ, gameA_apply]
      simp only [gameS_zero, gameSPrev_zero, cfg, sub_zero, zero_smul, add_zero, one_smul,
        Nat.cast_zero, zero_add, add_sub_cancel_left]
      norm_num
    | succ k ih =>
      rw [gameS_succ, gameA_apply, gameSPrev_succ]
      simp only [cfg, sub_zero, zero_smul, add_zero, one_smul, add_sub_cancel_left]
      rw [ih, smul_smul]
      congr 1
      have hk1 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hk2 : ((k + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have hstep : ∀ n : ℕ,
      gameS Set.univ_nonempty isComplete_univ convex_univ F cfg (n + 1) -
        gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n =
        WithLp.toLp 2 ![1 / ((n : ℝ) + 2)] := fun n ↦
    (hstep_smul n).trans (smul_unitVec1_eq_toLp _)
  have hs_sum : ∀ n : ℕ,
      gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n =
        (∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1)) • unitVec1 := by
    intro n
    induction n with
    | zero =>
      simp [cfg]
    | succ k ih =>
      have hsplit :
          gameS Set.univ_nonempty isComplete_univ convex_univ F cfg (k + 1) =
            gameS Set.univ_nonempty isComplete_univ convex_univ F cfg k +
              (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg (k + 1) -
                gameS Set.univ_nonempty isComplete_univ convex_univ F cfg k) := by abel
      rw [hsplit, hstep_smul k, ih, ← add_smul]
      refine congrArg (· • unitVec1) ?_
      rw [Finset.sum_range_succ (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) (k + 1)]
      congr 1
      push_cast
      ring
  have hnorm_s : ∀ n : ℕ,
      ‖gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n‖ =
        ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) := by
    intro n
    have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    rw [hs_sum n, norm_smul, Real.norm_of_nonneg hnn, norm_unitVec1, mul_one]
  have hunbdd : ¬ BddAbove
      (Set.range fun n ↦ ‖gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n‖) := by
    rintro ⟨M, hM⟩
    have hrange_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ≤ M := by
      intro n
      have hsub : ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ≤
          ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
          fun k _ _ ↦ by positivity
      have hmem : ‖gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n‖ ≤ M :=
        hM ⟨n, rfl⟩
      linarith [hnorm_s n]
    have hsum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) :=
      summable_of_sum_range_le (fun k ↦ by positivity) hrange_le
    exact erratum_lemma34_sq_summable_not_summable.2.2 hsum
  have hnot_strong : ¬ ∃ sTilde : EuclideanSpace ℝ (Fin 1),
      Filter.Tendsto (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg)
        Filter.atTop (𝓝 sTilde) := by
    rintro ⟨sTilde, hlim⟩
    exact hunbdd hlim.norm.bddAbove_range
  have hnot_weak : ¬ ∃ sTilde : EuclideanSpace ℝ (Fin 1),
      ∀ y : EuclideanSpace ℝ (Fin 1),
        Filter.Tendsto
          (fun n ↦ inner ℝ (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n) y)
          Filter.atTop (𝓝 (inner ℝ sTilde y)) := by
    rintro ⟨sTilde, hweak⟩
    have hlim_norm : Filter.Tendsto
        (fun n ↦ ‖gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n‖)
        Filter.atTop (𝓝 (inner ℝ sTilde unitVec1)) := by
      refine (hweak unitVec1).congr fun n ↦ ?_
      rw [hnorm_s n, hs_sum n, real_inner_smul_left, inner_unitVec1_self, mul_one]
    exact hunbdd hlim_norm.bddAbove_range
  exact ⟨assumption1_zero_one, ⟨0, viSol_univ_zero rfl⟩,
    hbc, hbc_lim, hstep, hunbdd, hnot_strong, hnot_weak⟩

/-! ### Erratum 5: Theorem 3.6 endpoint `ρ = 0` failure -/

/-- **Erratum 5 counterexample (Theorem 3.6, Section 3.3, lines 461–525, endpoint `ρ = 0`)**:
at the allowed endpoint `ρ = 0` (`0 ≤ ρ ≤ 1 / 2`) with `α = fun _ ↦ 0` and `β = fun _ ↦ 0`,
on `EuclideanSpace ℝ (Fin 1)` with `K = Set.univ`, `1`-strongly pseudomonotone and
`1`-Lipschitz operator `F = id`, unique variational inequality solution `sStar = 0`,
`s₀ = WithLp.toLp 2 ![1]`, and `sNegOne = 0`, the iterates remain fixed at
`gameS ... n = WithLp.toLp 2 ![1]` for all `n : ℕ`, failing to converge strongly or R-linearly
to `sStar = 0`. -/
theorem erratum_thm36_endpoint_rho_zero :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
      { s₀ := WithLp.toLp 2 ![1], sNegOne := 0, α := fun _ ↦ 0, β := fun _ ↦ 0,
        ρ := 0, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 0 }
    let sStar : EuclideanSpace ℝ (Fin 1) := 0
    Assumption1 F 1 ∧
      IsStronglyPseudomonotoneOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 1 F ∧
      GameTheory.IsVariationalInequalitySol
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F sStar ∧
      (∀ s : EuclideanSpace ℝ (Fin 1),
        GameTheory.IsVariationalInequalitySol
          (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F s → s = sStar) ∧
      (∀ n : ℕ,
        gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n = WithLp.toLp 2 ![1]) ∧
      ¬ Filter.Tendsto (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg)
        Filter.atTop (𝓝 sStar) ∧
      ¬ ConvergesRLinearlyToPaper
        (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg) sStar := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let cfg : GameInput (EuclideanSpace ℝ (Fin 1)) :=
    { s₀ := unitVec1, sNegOne := 0, α := fun _ ↦ 0, β := fun _ ↦ 0,
      ρ := 0, μ := 1 / 2, lam₀ := 1, ζ := fun _ ↦ 0 }
  have hsp : IsStronglyPseudomonotoneOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) 1 F := by
    refine ⟨zero_lt_one, fun x _ y _ hxy ↦ ?_⟩
    have hid : 1 * ‖x - y‖ ^ 2 = inner ℝ y (y - x) - inner ℝ x (y - x) := by
      rw [one_mul, norm_sub_rev, ← real_inner_self_eq_norm_sq, inner_sub_left]
    dsimp [F] at hxy ⊢
    linarith
  have hsol : GameTheory.IsVariationalInequalitySol
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F 0 :=
    viSol_univ_zero rfl
  have huniq : ∀ s : EuclideanSpace ℝ (Fin 1),
      GameTheory.IsVariationalInequalitySol
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) F s → s = 0 := fun s hs ↦
    eq_of_isVariationalInequalitySol_of_isStronglyPseudomonotoneOn hsp hs hsol
  have hconst : ∀ n : ℕ,
      gameS Set.univ_nonempty isComplete_univ convex_univ F cfg n = unitVec1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [gameS_succ, gameA_apply, ih]
      simp [cfg]
  have hnot_tendsto :
      ¬ Filter.Tendsto (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg)
        Filter.atTop (𝓝 0) := by
    intro hlim
    have hlim1 :
        Filter.Tendsto (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg)
          Filter.atTop (𝓝 unitVec1) :=
      tendsto_const_nhds.congr fun n ↦ (hconst n).symm
    exact unitVec1_ne_zero (tendsto_nhds_unique hlim1 hlim)
  have hnot_rlin :
      ¬ ConvergesRLinearlyToPaper
        (gameS Set.univ_nonempty isComplete_univ convex_univ F cfg) 0 := fun hr ↦
    hnot_tendsto hr.tendsto
  exact ⟨assumption1_id_one, hsp, hsol, huniq, hconst, hnot_tendsto, hnot_rlin⟩

end Papers.arxiv_2401_15425
