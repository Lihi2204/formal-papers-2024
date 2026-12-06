/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliya Alsaleh, David J. Smith, Sara
   Jabbari, "Mathematical modelling of the vitamin C clock reaction: a study of two kinetic
   regimes", arXiv:2408.04108, https://arxiv.org/abs/2408.04108. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vitamin C Clock Reaction: Dimensional and Dimensionless Model Formulation

Formalizes Section 2 (`Model formulation`) of Alsaleh, Smith, and Jabbari,
*"Mathematical modelling of the vitamin C clock reaction: a study of two kinetic regimes"*
(`arXiv:2408.04108`, `Author_tex.tex`), covering:
- The five-species mass-action ODE system for iodide $D$, hydrogen peroxide $P$, hypoiodous acid
  $Q$, vitamin C $C$, and molecular iodine $I$ (`eq:M-HP-nondim`).
- Conservation of total atomic iodine $D(t) + Q(t) + 2 I(t) = n_0 := 2 \iota_0 + d_0$ and exact
  equivalence with the reduced four-variable dimensional ODE system (`eq:update5fullmodel`).
- Nondimensionalization scalings (`eq:scalings`) and dimensionless parameter groupings
  $(\sigma, \rho, \epsilon, \beta, \gamma, \phi)$ (`eq:dimpara`), together with exact equivalence
  between solutions of the dimensional four-variable system and the dimensionless ODE system
  (`eq:5fullmodelnond`, `eq:nondim_init`).

## Main declarations

- `DimensionalParams`, `DimensionlessParams`: parameter structures for the dimensional and
  dimensionless vitamin C clock reaction models.
- `totalIodine`, `nondimOfDimensional`: total initial atomic iodine $n_0 = 2\iota_0 + d_0$ and
  nondimensional parameter map.
- `FullTrajectory`, `ReducedTrajectory`: five-species and four-species concentration trajectories.
- `IsDimensionalFullSol`, `IsDimensionalReducedSol`, `IsDimensionlessSol`: exact ODE and initial
  condition predicates for the full dimensional, reduced dimensional, and dimensionless models.
- `atomic_iodine_conservation`: invariance of $D(t) + Q(t) + 2 I(t) = n_0$ along full solutions.
- `dimensional_full_iff_reduced`: equivalence between the five-variable and reduced four-variable
  dimensional systems.
- `dimensional_iff_dimensionless`: equivalence between the reduced dimensional system and the
  dimensionless system under the paper's scalings.

## Source correspondence

- `Author_tex.tex`, Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04108

/-- Dimensional rate constants and initial concentrations for the five-species vitamin C clock
reaction model (`eq:M-HP-nondim`). -/
@[ext]
structure DimensionalParams where
  /-- Rate constant $k_1 > 0$ for the fast reaction $I + C \to 2D$. -/
  k₁ : ℝ
  /-- Rate constant $k_2 > 0$ for the slow forward reaction $D + P \to Q$. -/
  k₂ : ℝ
  /-- Rate constant $k_3 > 0$ for the second forward step $D + Q \to I$. -/
  k₃ : ℝ
  /-- Rate constant $k_4 > 0$ for the reverse reaction $Q + P \to D$. -/
  k₄ : ℝ
  /-- Initial concentration $d_0 \ge 0$ of iodide $D(0)$. -/
  d₀ : ℝ
  /-- Initial concentration $p_0 > 0$ of hydrogen peroxide $P(0)$. -/
  p₀ : ℝ
  /-- Initial concentration $c_0 > 0$ of vitamin C $C(0)$. -/
  c₀ : ℝ
  /-- Initial concentration $\iota_0 > 0$ of molecular iodine $I(0)$. -/
  ι₀ : ℝ
  /-- Positivity of $k_1$. -/
  hk₁ : 0 < k₁
  /-- Positivity of $k_2$. -/
  hk₂ : 0 < k₂
  /-- Positivity of $k_3$. -/
  hk₃ : 0 < k₃
  /-- Positivity of $k_4$. -/
  hk₄ : 0 < k₄
  /-- Nonnegativity of initial iodide $d_0$. -/
  hd₀ : 0 ≤ d₀
  /-- Positivity of initial hydrogen peroxide $p_0$. -/
  hp₀ : 0 < p₀
  /-- Positivity of initial vitamin C $c_0$. -/
  hc₀ : 0 < c₀
  /-- Positivity of initial molecular iodine $\iota_0$. -/
  hι₀ : 0 < ι₀

/-- Total initial atomic iodine $n_0 := 2 \iota_0 + d_0$ (with initial hypoiodous acid
$q_0 = 0$). -/
@[expose] def totalIodine (p : DimensionalParams) : ℝ :=
  2 * p.ι₀ + p.d₀

lemma totalIodine_def (p : DimensionalParams) :
    totalIodine p = 2 * p.ι₀ + p.d₀ := rfl

lemma totalIodine_pos (p : DimensionalParams) : 0 < totalIodine p := by
  rw [totalIodine_def]
  linarith [p.hι₀, p.hd₀]

/-- Dimensionless parameter groupings $(\sigma, \rho, \epsilon, \beta, \gamma, \phi)$ for the
vitamin C clock reaction (`eq:dimpara`). -/
@[ext]
structure DimensionlessParams where
  /-- Ratio $\sigma = n_0 / c_0$ of total atomic iodine to initial vitamin C. -/
  σ : ℝ
  /-- Ratio $\rho = p_0 / c_0$ of initial hydrogen peroxide to initial vitamin C. -/
  ρ : ℝ
  /-- Small rate-disparity parameter $\epsilon = \sqrt{k_2 / k_1}$. -/
  ε : ℝ
  /-- Ratio $\beta = k_4 / k_2$ of reverse to first forward slow reaction rate. -/
  β : ℝ
  /-- Rescaled second slow forward rate $\gamma = k_3 / (\epsilon k_1)$. -/
  γ : ℝ
  /-- Initial molecular iodine fraction $\phi = \iota_0 / n_0$. -/
  φ : ℝ
  /-- Positivity of $\sigma$. -/
  hσ : 0 < σ
  /-- Positivity of $\rho$. -/
  hρ : 0 < ρ
  /-- Positivity of $\epsilon$. -/
  hε : 0 < ε
  /-- Positivity of $\beta$. -/
  hβ : 0 < β
  /-- Positivity of $\gamma$. -/
  hγ : 0 < γ
  /-- Positivity of $\phi$. -/
  hφ : 0 < φ

/-- Map dimensional reaction rates and initial concentrations to dimensionless parameters
according to `eq:dimpara`: $\sigma = n_0/c_0$, $\rho = p_0/c_0$, $\epsilon = \sqrt{k_2/k_1}$,
$\beta = k_4/k_2$, $\gamma = k_3/(\epsilon k_1)$, and $\phi = \iota_0/n_0$. -/
@[expose] noncomputable def nondimOfDimensional (p : DimensionalParams) : DimensionlessParams where
  σ := totalIodine p / p.c₀
  ρ := p.p₀ / p.c₀
  ε := Real.sqrt (p.k₂ / p.k₁)
  β := p.k₄ / p.k₂
  γ := p.k₃ / (Real.sqrt (p.k₂ / p.k₁) * p.k₁)
  φ := p.ι₀ / totalIodine p
  hσ := div_pos (totalIodine_pos p) p.hc₀
  hρ := div_pos p.hp₀ p.hc₀
  hε := Real.sqrt_pos.mpr (div_pos p.hk₂ p.hk₁)
  hβ := div_pos p.hk₄ p.hk₂
  hγ := div_pos p.hk₃ (mul_pos (Real.sqrt_pos.mpr (div_pos p.hk₂ p.hk₁)) p.hk₁)
  hφ := div_pos p.hι₀ (totalIodine_pos p)

@[simp]
lemma nondimOfDimensional_σ (p : DimensionalParams) :
    (nondimOfDimensional p).σ = totalIodine p / p.c₀ := rfl

@[simp]
lemma nondimOfDimensional_ρ (p : DimensionalParams) :
    (nondimOfDimensional p).ρ = p.p₀ / p.c₀ := rfl

@[simp]
lemma nondimOfDimensional_ε (p : DimensionalParams) :
    (nondimOfDimensional p).ε = Real.sqrt (p.k₂ / p.k₁) := rfl

@[simp]
lemma nondimOfDimensional_β (p : DimensionalParams) :
    (nondimOfDimensional p).β = p.k₄ / p.k₂ := rfl

@[simp]
lemma nondimOfDimensional_γ (p : DimensionalParams) :
    (nondimOfDimensional p).γ = p.k₃ / (Real.sqrt (p.k₂ / p.k₁) * p.k₁) := rfl

@[simp]
lemma nondimOfDimensional_φ (p : DimensionalParams) :
    (nondimOfDimensional p).φ = p.ι₀ / totalIodine p := rfl

lemma nondimOfDimensional_ε_sq (p : DimensionalParams) :
    (nondimOfDimensional p).ε ^ 2 = p.k₂ / p.k₁ := by
  rw [nondimOfDimensional_ε, Real.sq_sqrt (div_nonneg p.hk₂.le p.hk₁.le)]

lemma nondimOfDimensional_ε_sq_mul_β (p : DimensionalParams) :
    (nondimOfDimensional p).ε ^ 2 * (nondimOfDimensional p).β = p.k₄ / p.k₁ := by
  rw [nondimOfDimensional_ε_sq, nondimOfDimensional_β]
  have hk₂ : p.k₂ ≠ 0 := p.hk₂.ne'
  field_simp

lemma nondimOfDimensional_ε_mul_γ (p : DimensionalParams) :
    (nondimOfDimensional p).ε * (nondimOfDimensional p).γ = p.k₃ / p.k₁ := by
  rw [nondimOfDimensional_ε, nondimOfDimensional_γ]
  have hε : Real.sqrt (p.k₂ / p.k₁) ≠ 0 := (Real.sqrt_pos.mpr (div_pos p.hk₂ p.hk₁)).ne'
  field_simp

lemma nondimOfDimensional_σ_mul_φ_lt_one_iff (p : DimensionalParams) :
    (nondimOfDimensional p).σ * (nondimOfDimensional p).φ < 1 ↔ p.ι₀ < p.c₀ := by
  rw [nondimOfDimensional_σ, nondimOfDimensional_φ]
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have hc₀ : 0 < p.c₀ := p.hc₀
  have hprod : totalIodine p / p.c₀ * (p.ι₀ / totalIodine p) = p.ι₀ / p.c₀ := by
    field_simp
  rw [hprod, div_lt_one hc₀]

/-- Five-species concentration trajectory $(D(t), P(t), Q(t), C(t), I(t))$. -/
@[ext]
structure FullTrajectory where
  /-- Iodide concentration $D(t)$. -/
  D : ℝ → ℝ
  /-- Hydrogen peroxide concentration $P(t)$. -/
  P : ℝ → ℝ
  /-- Hypoiodous acid concentration $Q(t)$. -/
  Q : ℝ → ℝ
  /-- Vitamin C concentration $C(t)$. -/
  C : ℝ → ℝ
  /-- Molecular iodine concentration $I(t)$. -/
  I : ℝ → ℝ

/-- Four-species concentration trajectory $(P(t), Q(t), C(t), I(t))$ after eliminating iodide
via atomic iodine conservation. -/
@[ext]
structure ReducedTrajectory where
  /-- Hydrogen peroxide concentration $P(t)$. -/
  P : ℝ → ℝ
  /-- Hypoiodous acid concentration $Q(t)$. -/
  Q : ℝ → ℝ
  /-- Vitamin C concentration $C(t)$. -/
  C : ℝ → ℝ
  /-- Molecular iodine concentration $I(t)$. -/
  I : ℝ → ℝ

/-- Predicate stating that `traj` is a forward-time solution of the five-species dimensional
mass-action ODE system (`eq:M-HP-nondim`) on $[0, \infty)$ with initial conditions $D(0) = d_0$,
$P(0) = p_0$, $Q(0) = 0$, $C(0) = c_0$, and $I(0) = \iota_0$. -/
def IsDimensionalFullSol (p : DimensionalParams) (traj : FullTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt traj.D
      (-p.k₂ * traj.D t * traj.P t - p.k₃ * traj.D t * traj.Q t +
        p.k₄ * traj.Q t * traj.P t + 2 * p.k₁ * traj.I t * traj.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.P
      (-p.k₂ * traj.D t * traj.P t - p.k₄ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.Q
      (p.k₂ * traj.D t * traj.P t - p.k₃ * traj.D t * traj.Q t -
        p.k₄ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.C (-p.k₁ * traj.I t * traj.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.I (p.k₃ * traj.D t * traj.Q t - p.k₁ * traj.I t * traj.C t) t) ∧
  traj.D 0 = p.d₀ ∧ traj.P 0 = p.p₀ ∧ traj.Q 0 = 0 ∧ traj.C 0 = p.c₀ ∧ traj.I 0 = p.ι₀

/-- Predicate stating that `traj` is a forward-time solution of the reduced four-variable
dimensional ODE system (`eq:update5fullmodel`) on $[0, \infty)$ with $n_0 = 2 \iota_0 + d_0$ and
initial conditions $P(0) = p_0$, $Q(0) = 0$, $C(0) = c_0$, and $I(0) = \iota_0$. -/
def IsDimensionalReducedSol (p : DimensionalParams) (traj : ReducedTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt traj.P
      (-p.k₂ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.P t -
        p.k₄ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.Q
      (p.k₂ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.P t -
        p.k₃ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.Q t -
        p.k₄ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.C (-p.k₁ * traj.I t * traj.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.I
      (p.k₃ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.Q t -
        p.k₁ * traj.I t * traj.C t) t) ∧
  traj.P 0 = p.p₀ ∧ traj.Q 0 = 0 ∧ traj.C 0 = p.c₀ ∧ traj.I 0 = p.ι₀

/-- Predicate stating that `traj` is a forward-time solution of the dimensionless ODE system
(`eq:5fullmodelnond`) on $[0, \infty)$ with initial conditions $P^*(0) = 1$, $Q^*(0) = 0$,
$C^*(0) = 1$, and $I^*(0) = \phi$ (`eq:nondim_init`). -/
def IsDimensionlessSol (q : DimensionlessParams) (traj : ReducedTrajectory) : Prop :=
  (∀ t, 0 ≤ t → HasDerivAt traj.P
      (-q.ε ^ 2 * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
        q.ε ^ 2 * q.β * q.σ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.Q
      (q.ε ^ 2 * q.ρ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
        q.ε * q.γ * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
        q.ε ^ 2 * q.β * q.ρ * traj.Q t * traj.P t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.C (-q.σ * traj.I t * traj.C t) t) ∧
  (∀ t, 0 ≤ t → HasDerivAt traj.I
      (q.ε * q.γ * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
        traj.I t * traj.C t) t) ∧
  traj.P 0 = 1 ∧ traj.Q 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ

lemma isDimensionlessSol_iff (q : DimensionlessParams) (traj : ReducedTrajectory) :
    IsDimensionlessSol q traj ↔
      (∀ t, 0 ≤ t → HasDerivAt traj.P
          (-q.ε ^ 2 * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
            q.ε ^ 2 * q.β * q.σ * traj.Q t * traj.P t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt traj.Q
          (q.ε ^ 2 * q.ρ * (1 - traj.Q t - 2 * traj.I t) * traj.P t -
            q.ε * q.γ * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
            q.ε ^ 2 * q.β * q.ρ * traj.Q t * traj.P t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt traj.C (-q.σ * traj.I t * traj.C t) t) ∧
      (∀ t, 0 ≤ t → HasDerivAt traj.I
          (q.ε * q.γ * q.σ * (1 - traj.Q t - 2 * traj.I t) * traj.Q t -
            traj.I t * traj.C t) t) ∧
      traj.P 0 = 1 ∧ traj.Q 0 = 0 ∧ traj.C 0 = 1 ∧ traj.I 0 = q.φ :=
  Iff.rfl

private lemma eq_at_base_of_hasDerivAt_zero_on_Ici {f : ℝ → ℝ} {a t : ℝ}
    (hf : ∀ s, a ≤ s → HasDerivAt f 0 s) (ht : a ≤ t) :
    f t = f a := by
  have hnorm : ‖f t - f a‖ ≤ (0 : ℝ) * ‖t - a‖ :=
    (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) (fun _ _ ↦ by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht)
  rw [zero_mul] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Conservation of total atomic iodine: along any forward-time solution of the five-species
dimensional system (`eq:M-HP-nondim`), $D(t) + Q(t) + 2 I(t) = n_0 := 2 \iota_0 + d_0$ for all
$t \ge 0$. -/
theorem atomic_iodine_conservation {p : DimensionalParams} {traj : FullTrajectory}
    (hsol : IsDimensionalFullSol p traj) {t : ℝ} (ht : 0 ≤ t) :
    traj.D t + traj.Q t + 2 * traj.I t = totalIodine p := by
  obtain ⟨hD, _, hQ, _, hI, hD0, _, hQ0, _, hI0⟩ := hsol
  let inv : ℝ → ℝ := fun s ↦ traj.D s + traj.Q s + 2 * traj.I s
  have hderiv : ∀ s, 0 ≤ s → HasDerivAt inv 0 s := by
    intro s hs
    have hsum : HasDerivAt inv
        ((-p.k₂ * traj.D s * traj.P s - p.k₃ * traj.D s * traj.Q s +
          p.k₄ * traj.Q s * traj.P s + 2 * p.k₁ * traj.I s * traj.C s) +
        (p.k₂ * traj.D s * traj.P s - p.k₃ * traj.D s * traj.Q s -
          p.k₄ * traj.Q s * traj.P s) +
        2 * (p.k₃ * traj.D s * traj.Q s - p.k₁ * traj.I s * traj.C s)) s :=
      ((hD s hs).add (hQ s hs)).add ((hI s hs).const_mul 2)
    have hzero :
        (-p.k₂ * traj.D s * traj.P s - p.k₃ * traj.D s * traj.Q s +
          p.k₄ * traj.Q s * traj.P s + 2 * p.k₁ * traj.I s * traj.C s) +
        (p.k₂ * traj.D s * traj.P s - p.k₃ * traj.D s * traj.Q s -
          p.k₄ * traj.Q s * traj.P s) +
        2 * (p.k₃ * traj.D s * traj.Q s - p.k₁ * traj.I s * traj.C s) = 0 := by
      ring
    rwa [hzero] at hsum
  have hconst : inv t = inv 0 := eq_at_base_of_hasDerivAt_zero_on_Ici hderiv ht
  dsimp [inv] at hconst
  rw [hconst, hD0, hQ0, hI0, totalIodine_def]
  ring

/-- Equivalence between the five-variable dimensional system (`eq:M-HP-nondim`) and the reduced
four-variable dimensional system (`eq:update5fullmodel`) via $D(t) = n_0 - Q(t) - 2 I(t)$. -/
theorem dimensional_full_iff_reduced (p : DimensionalParams) (traj : ReducedTrajectory) :
    IsDimensionalFullSol p
      { D := fun t ↦ totalIodine p - traj.Q t - 2 * traj.I t
        P := traj.P
        Q := traj.Q
        C := traj.C
        I := traj.I } ↔ IsDimensionalReducedSol p traj := by
  constructor
  · rintro ⟨_, hP, hQ, hC, hI, _, hP0, hQ0, hC0, hI0⟩
    exact ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, hP, hQ, hC, hI, ?_, hP0, hQ0, hC0, hI0⟩
    · intro t ht
      have hD : HasDerivAt (fun s ↦ totalIodine p - traj.Q s - 2 * traj.I s)
          (0 - (p.k₂ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.P t -
            p.k₃ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.Q t -
            p.k₄ * traj.Q t * traj.P t) -
            2 * (p.k₃ * (totalIodine p - traj.Q t - 2 * traj.I t) * traj.Q t -
              p.k₁ * traj.I t * traj.C t)) t :=
        ((hasDerivAt_const t (totalIodine p)).sub (hQ t ht)).sub ((hI t ht).const_mul 2)
      convert hD using 1
      ring
    · dsimp
      rw [hQ0, hI0, totalIodine_def]
      ring

/-- Nondimensionalization rescaling (`eq:scalings`) mapping a dimensionless four-species
trajectory $(P^*, Q^*, C^*, I^*)$ to dimensional variables $(P, Q, C, I)$ via
$P(t) = p_0 P^*(k_1 c_0 t)$, $Q(t) = n_0 Q^*(k_1 c_0 t)$, $C(t) = c_0 C^*(k_1 c_0 t)$,
and $I(t) = n_0 I^*(k_1 c_0 t)$. -/
@[expose] def dimensionalOfDimensionless (p : DimensionalParams) (star : ReducedTrajectory) :
    ReducedTrajectory where
  P := fun t ↦ p.p₀ * star.P (p.k₁ * p.c₀ * t)
  Q := fun t ↦ totalIodine p * star.Q (p.k₁ * p.c₀ * t)
  C := fun t ↦ p.c₀ * star.C (p.k₁ * p.c₀ * t)
  I := fun t ↦ totalIodine p * star.I (p.k₁ * p.c₀ * t)

/-- Exact equivalence between the reduced dimensional ODE system (`eq:update5fullmodel`) and the
dimensionless ODE system (`eq:5fullmodelnond`, `eq:nondim_init`) under the paper's nondimensional
scalings (`eq:scalings`, `eq:dimpara`). -/
theorem dimensional_iff_dimensionless (p : DimensionalParams) (star : ReducedTrajectory) :
    IsDimensionalReducedSol p (dimensionalOfDimensionless p star) ↔
      IsDimensionlessSol (nondimOfDimensional p) star := by
  set q := nondimOfDimensional p
  set ω := p.k₁ * p.c₀
  have hk₁ : p.k₁ ≠ 0 := p.hk₁.ne'
  have hω_pos : 0 < ω := mul_pos p.hk₁ p.hc₀
  have hω : ω ≠ 0 := hω_pos.ne'
  have hp₀ : p.p₀ ≠ 0 := p.hp₀.ne'
  have hc₀ : p.c₀ ≠ 0 := p.hc₀.ne'
  have hn₀ : totalIodine p ≠ 0 := (totalIodine_pos p).ne'
  have htime : ∀ t, HasDerivAt (fun s ↦ ω * s) ω t := by
    intro t
    simpa [ω] using (hasDerivAt_id t).const_mul ω
  have hε2 : q.ε ^ 2 = p.k₂ / p.k₁ := nondimOfDimensional_ε_sq p
  have hε2β : q.ε ^ 2 * q.β = p.k₄ / p.k₁ := nondimOfDimensional_ε_sq_mul_β p
  have hεγ : q.ε * q.γ = p.k₃ / p.k₁ := nondimOfDimensional_ε_mul_γ p
  have hσ : q.σ = totalIodine p / p.c₀ := rfl
  have hρ : q.ρ = p.p₀ / p.c₀ := rfl
  constructor
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have h1 := hP (τ / ω) (div_nonneg hτ hω_pos.le)
      dsimp [dimensionalOfDimensionless] at h1
      rw [mul_div_cancel₀ τ hω] at h1
      have h2 := (h1.const_mul (p.p₀⁻¹)).comp τ ((hasDerivAt_id τ).div_const ω)
      convert h2 using 1
      · ext s
        dsimp [ω]
        rw [mul_div_cancel₀ s hω, inv_mul_cancel_left₀ hp₀]
      · rw [hε2β, hε2, hσ]
        dsimp [ω]
        field_simp
    · intro τ hτ
      have h1 := hQ (τ / ω) (div_nonneg hτ hω_pos.le)
      dsimp [dimensionalOfDimensionless] at h1
      rw [mul_div_cancel₀ τ hω] at h1
      have h2 := (h1.const_mul ((totalIodine p)⁻¹)).comp τ ((hasDerivAt_id τ).div_const ω)
      convert h2 using 1
      · ext s
        dsimp [ω]
        rw [mul_div_cancel₀ s hω, inv_mul_cancel_left₀ hn₀]
      · rw [hε2β, hε2, hεγ, hσ, hρ]
        dsimp [ω]
        field_simp
    · intro τ hτ
      have h1 := hC (τ / ω) (div_nonneg hτ hω_pos.le)
      dsimp [dimensionalOfDimensionless] at h1
      rw [mul_div_cancel₀ τ hω] at h1
      have h2 := (h1.const_mul (p.c₀⁻¹)).comp τ ((hasDerivAt_id τ).div_const ω)
      convert h2 using 1
      · ext s
        dsimp [ω]
        rw [mul_div_cancel₀ s hω, inv_mul_cancel_left₀ hc₀]
      · rw [hσ]
        dsimp [ω]
        field_simp
    · intro τ hτ
      have h1 := hI (τ / ω) (div_nonneg hτ hω_pos.le)
      dsimp [dimensionalOfDimensionless] at h1
      rw [mul_div_cancel₀ τ hω] at h1
      have h2 := (h1.const_mul ((totalIodine p)⁻¹)).comp τ ((hasDerivAt_id τ).div_const ω)
      convert h2 using 1
      · ext s
        dsimp [ω]
        rw [mul_div_cancel₀ s hω, inv_mul_cancel_left₀ hn₀]
      · rw [hεγ, hσ]
        dsimp [ω]
        field_simp
    · dsimp [dimensionalOfDimensionless] at hP0
      rw [mul_zero] at hP0
      exact mul_left_cancel₀ hp₀ (hP0.trans (mul_one p.p₀).symm)
    · dsimp [dimensionalOfDimensionless] at hQ0
      rw [mul_zero] at hQ0
      exact mul_left_cancel₀ hn₀ (hQ0.trans (mul_zero _).symm)
    · dsimp [dimensionalOfDimensionless] at hC0
      rw [mul_zero] at hC0
      exact mul_left_cancel₀ hc₀ (hC0.trans (mul_one p.c₀).symm)
    · dsimp [dimensionalOfDimensionless, q] at hI0 ⊢
      rw [mul_zero] at hI0
      rw [eq_div_iff hn₀, mul_comm]
      exact hI0
  · rintro ⟨hP, hQ, hC, hI, hP0, hQ0, hC0, hI0⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hcomp := ((hP (ω * t) (mul_nonneg hω_pos.le ht)).comp t (htime t)).const_mul p.p₀
      convert hcomp using 1
      · rfl
      · rw [hε2β, hε2, hσ]
        simp only [dimensionalOfDimensionless, ω]
        field_simp
    · intro t ht
      have hcomp :=
        ((hQ (ω * t) (mul_nonneg hω_pos.le ht)).comp t (htime t)).const_mul (totalIodine p)
      convert hcomp using 1
      · rfl
      · rw [hε2β, hε2, hεγ, hσ, hρ]
        simp only [dimensionalOfDimensionless, ω]
        field_simp
    · intro t ht
      have hcomp := ((hC (ω * t) (mul_nonneg hω_pos.le ht)).comp t (htime t)).const_mul p.c₀
      convert hcomp using 1
      · rfl
      · rw [hσ]
        simp only [dimensionalOfDimensionless, ω]
        field_simp
    · intro t ht
      have hcomp :=
        ((hI (ω * t) (mul_nonneg hω_pos.le ht)).comp t (htime t)).const_mul (totalIodine p)
      convert hcomp using 1
      · rfl
      · rw [hεγ, hσ]
        simp only [dimensionalOfDimensionless, ω]
        field_simp
    · dsimp [dimensionalOfDimensionless]
      rw [mul_zero, hP0, mul_one]
    · dsimp [dimensionalOfDimensionless]
      rw [mul_zero, hQ0, mul_zero]
    · dsimp [dimensionalOfDimensionless]
      rw [mul_zero, hC0, mul_one]
    · dsimp [dimensionalOfDimensionless, q] at hI0 ⊢
      rw [mul_zero, hI0]
      field_simp

end Papers.arxiv_2408_04108
