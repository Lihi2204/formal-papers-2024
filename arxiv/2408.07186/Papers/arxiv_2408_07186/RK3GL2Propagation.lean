module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Analysis of error
   propagation in the RK3GL2 method", arXiv:2408.07186, https://arxiv.org/abs/2408.07186.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07186.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Block MVT Linearization and Global Error Propagation in RK3GL2

Formalization of Section 3.1 of J. S. C. Prentice,
*Analysis of error propagation in the RK3GL2 method* (`arXiv:2408.07186`), proving the
block-level Mean Value Theorem linearization of the RK3 and 2-point Gauss–Legendre steps,
intra-block and inter-block global error recurrences, explicit formulas for `Δ_1, …, Δ_{12}`,
the unrolled `N`-block recurrence, the closed-form Green's-function representation
`Δ_{3N} = ∑_{i=1}^{3N} G_{N,i} ε_i`, explicit `N = 4` Green's coefficients `G_1, …, G_{12}`,
and counterexample witnesses for two typographical discrepancies in Section 3.1.

## Main declarations
- `IsRK3GL2Linearization`, `exists_isRK3GL2Linearization`: block-level MVT linearization
  predicate and existence theorem for differentiable `f` and `F`.
- `rk3gl2GlobalError_three_mul_add_one`, `rk3gl2GlobalError_three_mul_add_two`,
  `rk3gl2GlobalError_three_mul_succ`: intra-block and inter-block global error recurrences
  under standard Lean axioms.
- `rk3gl2GlobalError_one`, `rk3gl2GlobalError_two`, `rk3gl2GlobalError_three`,
  `rk3gl2GlobalError_four`, `rk3gl2GlobalError_five`, `rk3gl2GlobalError_six`,
  `rk3gl2GlobalError_nine`, `rk3gl2GlobalError_twelve`: explicit block expansions for
  `N = 1, 2, 3, 4`.
- `rk3gl2GlobalError_three_mul_eq_sum`, `rk3gl2GlobalError_three_mul_eq_sum_green`: general
  `N`-block unrolled recurrence and closed-form Green's-function expansion.
- `rk3gl2GreenCoeff_four_one` .. `rk3gl2GreenCoeff_four_twelve`: explicit `N = 4` Green's
  coefficients `G_{4,1}, …, G_{4,12}`.
- `greenCoeff_g3_discrepancy_witness`, `gamma_formula_discrepancy_witness`: concrete
  counterexamples documenting two typographical omissions in Section 3.1.

## Source correspondence
- `RK4GL2_error_prop.tex` (`arXiv:2408.07186`):
  - Section 3.1: `rk3gl2GlobalError_one`,
    `rk3gl2GlobalError_two`, `rk3gl2GlobalError_three`.
  - Section 3.1: `rk3gl2GlobalError_four`, `rk3gl2GlobalError_five`,
    `rk3gl2GlobalError_six`, `rk3gl2GlobalError_nine`, `rk3gl2GlobalError_twelve`.
  - Section 3.1: `rk3gl2GlobalError_three_mul_eq_sum`,
    `gamma_formula_discrepancy_witness`.
  - Section 3.1: `rk3gl2GlobalError_three_mul_eq_sum_green`,
    `rk3gl2GreenCoeff_four_one` .. `rk3gl2GreenCoeff_four_twelve`,
    `greenCoeff_g3_discrepancy_witness`.

## Formalization Notes
- In Section 3.1, the paper writes
  $\gamma_{3N-2} = (1 + \alpha_{3N-2}) C_{3N-2} f_y(x_{3N-2}, \zeta_{3N-2})$ instead of
  $C_{3N-2} f_y(x_{3N-2}, \zeta_{3N-2}) + \alpha_{3N-2} C_{3N-1} f_y(x_{3N-1}, \zeta_{3N-1})$;
  `gamma_formula_discrepancy_witness` exhibits a discrepancy for $f(x, y) = x y$.
- In Section 3.1, the displayed expansion of $G_3$ omits the cross-term
  $B_{12} B_6 h^2$ (and likewise $G_1$ and $G_2$ omit $B_{12} B_6 \gamma_1 h^3$ and
  $B_{12} B_6 \gamma_2 h^3$); for $B_{12} = 1, B_9 = 0, B_6 = 1, h = 1$, exact $G_{4,3} = 4$
  whereas the paper's formula gives $3$ (`greenCoeff_g3_discrepancy_witness`).
-/

public section

namespace Papers.arxiv_2408_07186

/-! ### Block Mean-Value Theorem Linearization -/

/-- Block-level Mean Value Theorem linearization predicate on `N` RK3GL2 blocks: for each block
`q < N`, letting `w := rk3gl2Trajectory f F a h y₀`,
1. `F(x_{3q}, h_{3q}, w_{3q}) - F(x_{3q}, h_{3q}, y_{3q}) =
   F_y(x_{3q}, h_{3q}, ξ_{3q}) (w_{3q} - y_{3q})`
   with `ξ_{3q}` in the closed interval between `y_{3q}` and `w_{3q}`,
2. `F(x_{3q+1}, h_{3q+1}, w_{3q+1}) - F(x_{3q+1}, h_{3q+1}, y_{3q+1}) =
   F_y(x_{3q+1}, h_{3q+1}, ξ_{3q+1}) (w_{3q+1} - y_{3q+1})` with `ξ_{3q+1}` between `y_{3q+1}` and
   `w_{3q+1}`,
3. `f(x_{3q+1}, w_{3q+1}) - f(x_{3q+1}, y_{3q+1}) = f_y(x_{3q+1}, ζ_{3q+1}) (w_{3q+1} - y_{3q+1})`
   with `ζ_{3q+1}` between `y_{3q+1}` and `w_{3q+1}`,
4. `f(x_{3q+2}, w_{3q+2}) - f(x_{3q+2}, y_{3q+2}) = f_y(x_{3q+2}, ζ_{3q+2}) (w_{3q+2} - y_{3q+2})`
   with `ζ_{3q+2}` between `y_{3q+2}` and `w_{3q+2}`. -/
@[expose] def IsRK3GL2Linearization (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ q < N,
    let w := rk3gl2Trajectory f F a h y₀
    (F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (w (3 * q)) -
        F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (y (3 * q)) =
      Fy (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (ξ (3 * q)) *
        (w (3 * q) - y (3 * q)) ∧
      ξ (3 * q) ∈ Set.uIcc (y (3 * q)) (w (3 * q))) ∧
    (F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (w (3 * q + 1)) -
        F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (y (3 * q + 1)) =
      Fy (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (ξ (3 * q + 1)) *
        (w (3 * q + 1) - y (3 * q + 1)) ∧
      ξ (3 * q + 1) ∈ Set.uIcc (y (3 * q + 1)) (w (3 * q + 1))) ∧
    (f (rk3gl2Grid a h (3 * q + 1)) (w (3 * q + 1)) -
        f (rk3gl2Grid a h (3 * q + 1)) (y (3 * q + 1)) =
      fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
        (w (3 * q + 1) - y (3 * q + 1)) ∧
      ζ (3 * q + 1) ∈ Set.uIcc (y (3 * q + 1)) (w (3 * q + 1))) ∧
    (f (rk3gl2Grid a h (3 * q + 2)) (w (3 * q + 2)) -
        f (rk3gl2Grid a h (3 * q + 2)) (y (3 * q + 2)) =
      fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
        (w (3 * q + 2) - y (3 * q + 2)) ∧
      ζ (3 * q + 2) ∈ Set.uIcc (y (3 * q + 2)) (w (3 * q + 2)))

/-- Unfolding lemma for `IsRK3GL2Linearization`. -/
lemma isRK3GL2Linearization_def (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N =
      ∀ q < N,
        let w := rk3gl2Trajectory f F a h y₀
        (F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (w (3 * q)) -
            F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (y (3 * q)) =
          Fy (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (ξ (3 * q)) *
            (w (3 * q) - y (3 * q)) ∧
          ξ (3 * q) ∈ Set.uIcc (y (3 * q)) (w (3 * q))) ∧
        (F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (w (3 * q + 1)) -
            F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (y (3 * q + 1)) =
          Fy (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (ξ (3 * q + 1)) *
            (w (3 * q + 1) - y (3 * q + 1)) ∧
          ξ (3 * q + 1) ∈ Set.uIcc (y (3 * q + 1)) (w (3 * q + 1))) ∧
        (f (rk3gl2Grid a h (3 * q + 1)) (w (3 * q + 1)) -
            f (rk3gl2Grid a h (3 * q + 1)) (y (3 * q + 1)) =
          fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
            (w (3 * q + 1) - y (3 * q + 1)) ∧
          ζ (3 * q + 1) ∈ Set.uIcc (y (3 * q + 1)) (w (3 * q + 1))) ∧
        (f (rk3gl2Grid a h (3 * q + 2)) (w (3 * q + 2)) -
            f (rk3gl2Grid a h (3 * q + 2)) (y (3 * q + 2)) =
          fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
            (w (3 * q + 2) - y (3 * q + 2)) ∧
          ζ (3 * q + 2) ∈ Set.uIcc (y (3 * q + 2)) (w (3 * q + 2))) := rfl

/-- Characterization lemma for `IsRK3GL2Linearization`. -/
@[simp, grind =] lemma isRK3GL2Linearization_iff (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) (y ξ ζ : ℕ → ℝ) (N : ℕ) :
    IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N ↔
      ∀ q < N,
        let w := rk3gl2Trajectory f F a h y₀
        (F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (w (3 * q)) -
            F (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (y (3 * q)) =
          Fy (rk3gl2Grid a h (3 * q)) (rk3gl2Step a h (3 * q)) (ξ (3 * q)) *
            (w (3 * q) - y (3 * q)) ∧
          ξ (3 * q) ∈ Set.uIcc (y (3 * q)) (w (3 * q))) ∧
        (F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (w (3 * q + 1)) -
            F (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (y (3 * q + 1)) =
          Fy (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Step a h (3 * q + 1)) (ξ (3 * q + 1)) *
            (w (3 * q + 1) - y (3 * q + 1)) ∧
          ξ (3 * q + 1) ∈ Set.uIcc (y (3 * q + 1)) (w (3 * q + 1))) ∧
        (f (rk3gl2Grid a h (3 * q + 1)) (w (3 * q + 1)) -
            f (rk3gl2Grid a h (3 * q + 1)) (y (3 * q + 1)) =
          fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
            (w (3 * q + 1) - y (3 * q + 1)) ∧
          ζ (3 * q + 1) ∈ Set.uIcc (y (3 * q + 1)) (w (3 * q + 1))) ∧
        (f (rk3gl2Grid a h (3 * q + 2)) (w (3 * q + 2)) -
            f (rk3gl2Grid a h (3 * q + 2)) (y (3 * q + 2)) =
          fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
            (w (3 * q + 2) - y (3 * q + 2)) ∧
          ζ (3 * q + 2) ∈ Set.uIcc (y (3 * q + 2)) (w (3 * q + 2))) := Iff.rfl

/-- Restriction of `IsRK3GL2Linearization` to fewer blocks `M ≤ N`. -/
theorem IsRK3GL2Linearization.mono {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) :
    IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ M := by
  rw [isRK3GL2Linearization_iff] at hlin ⊢
  exact fun q hq ↦ hlin q (lt_of_lt_of_le hq hMN)

private lemma exists_mvt_point_between {g g' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (u v : ℝ) :
    ∃ c ∈ Set.uIcc u v, g v - g u = g' c * (v - u) := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' huv
      (fun z _ ↦ (hg z).continuousAt.continuousWithinAt) (fun z _ ↦ hg z)
    refine ⟨c, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc), ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hslope.symm
  · exact ⟨u, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hvu
      (fun z _ ↦ (hg z).continuousAt.continuousWithinAt) (fun z _ ↦ hg z)
    have hc' : c ∈ Set.uIcc u v := by
      rw [Set.uIcc_comm]
      exact Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hc)
    have hdiff : g u - g v = g' c * (u - v) :=
      (div_eq_iff (sub_ne_zero.mpr hvu.ne')).mp hslope.symm
    exact ⟨c, hc', by linarith⟩

/-- Existence of MVT intermediate sequences `ξ, ζ : ℕ → ℝ` witnessing `IsRK3GL2Linearization`
whenever `f(t, ·)` and `F(t, s, ·)` are everywhere differentiable. -/
theorem exists_isRK3GL2Linearization (f fy : ℝ → ℝ → ℝ) (F Fy : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ t z, HasDerivAt (f t) (fy t z) z)
    (hF : ∀ t s z, HasDerivAt (F t s) (Fy t s z) z)
    (a h y₀ : ℝ) (y : ℕ → ℝ) (N : ℕ) :
    ∃ ξ ζ, IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N := by
  classical
  let w := rk3gl2Trajectory f F a h y₀
  have hξ_ex : ∀ k : ℕ, ∃ c ∈ Set.uIcc (y k) (w k),
      F (rk3gl2Grid a h k) (rk3gl2Step a h k) (w k) -
        F (rk3gl2Grid a h k) (rk3gl2Step a h k) (y k) =
      Fy (rk3gl2Grid a h k) (rk3gl2Step a h k) c * (w k - y k) :=
    fun k ↦ exists_mvt_point_between (hF (rk3gl2Grid a h k) (rk3gl2Step a h k)) (y k) (w k)
  have hζ_ex : ∀ k : ℕ, ∃ c ∈ Set.uIcc (y k) (w k),
      f (rk3gl2Grid a h k) (w k) - f (rk3gl2Grid a h k) (y k) =
        fy (rk3gl2Grid a h k) c * (w k - y k) :=
    fun k ↦ exists_mvt_point_between (hf (rk3gl2Grid a h k)) (y k) (w k)
  refine ⟨fun k ↦ Classical.choose (hξ_ex k), fun k ↦ Classical.choose (hζ_ex k), ?_⟩
  rw [isRK3GL2Linearization_iff]
  intro q _
  obtain ⟨hξ0_mem, hξ0_eq⟩ := Classical.choose_spec (hξ_ex (3 * q))
  obtain ⟨hξ1_mem, hξ1_eq⟩ := Classical.choose_spec (hξ_ex (3 * q + 1))
  obtain ⟨hζ1_mem, hζ1_eq⟩ := Classical.choose_spec (hζ_ex (3 * q + 1))
  obtain ⟨hζ2_mem, hζ2_eq⟩ := Classical.choose_spec (hζ_ex (3 * q + 2))
  exact ⟨⟨hξ0_eq, hξ0_mem⟩, ⟨hξ1_eq, hξ1_mem⟩, ⟨hζ1_eq, hζ1_mem⟩, ⟨hζ2_eq, hζ2_mem⟩⟩

/-! ### Intra-Block and Inter-Block Global Error Recurrences -/

/-- First intra-block global error recurrence `Δ_{3q+1} = ε_{3q+1} + α_{3q} Δ_{3q}`. -/
theorem rk3gl2GlobalError_three_mul_add_one {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) {q : ℕ} (hq : q < N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 1) =
      rk3gl2LocalError f F a h y (3 * q + 1) +
        rk3gl2Alpha Fy a h ξ (3 * q) *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) := by
  rw [isRK3GL2Linearization_iff] at hlin
  obtain ⟨⟨hF0, _⟩, _, _, _⟩ := hlin q hq
  have hstep := oneStepGlobalError_succ_eq_sub_add_mul
    (rk3gl2Trajectory_three_mul_add_one f F a h y₀ q) (y := y)
  rw [← rk3gl2Step_def, ← rk3gl2LocalError_three_mul_add_one f] at hstep
  rw [hstep, hF0, rk3gl2Alpha_apply, oneStepGlobalError_apply]
  ring

/-- Second intra-block global error recurrence
`Δ_{3q+2} = ε_{3q+2} + α_{3q+1} ε_{3q+1} + α_{3q+1} α_{3q} Δ_{3q}`. -/
theorem rk3gl2GlobalError_three_mul_add_two {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) {q : ℕ} (hq : q < N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q + 2) =
      rk3gl2LocalError f F a h y (3 * q + 2) +
        rk3gl2Alpha Fy a h ξ (3 * q + 1) * rk3gl2LocalError f F a h y (3 * q + 1) +
        rk3gl2Alpha Fy a h ξ (3 * q + 1) * rk3gl2Alpha Fy a h ξ (3 * q) *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) := by
  have hlin' := hlin
  rw [isRK3GL2Linearization_iff] at hlin'
  obtain ⟨_, ⟨hF1, _⟩, _, _⟩ := hlin' q hq
  have hidx : 3 * q + 2 = (3 * q + 1) + 1 := by omega
  have hstep := oneStepGlobalError_succ_eq_sub_add_mul
    (rk3gl2Trajectory_three_mul_add_two f F a h y₀ q) (y := y)
  rw [← hidx, ← rk3gl2Step_def, ← rk3gl2LocalError_three_mul_add_two f] at hstep
  rw [hstep, hF1, rk3gl2Alpha_apply, oneStepGlobalError_apply,
    ← oneStepGlobalError_apply (rk3gl2Trajectory f F a h y₀) y (3 * q + 1),
    rk3gl2GlobalError_three_mul_add_one hlin hq]
  ring

/-- Inter-block global error recurrence at Gauss–Legendre nodes:
`Δ_{3(q+1)} = Δ_{3q} + ε_{3(q+1)} + A_{3q+1,3q+2} h + B_{3(q+1)} Δ_{3q} h`. -/
theorem rk3gl2GlobalError_three_mul_succ {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) {q : ℕ} (hq : q < N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (q + 1)) =
      oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) +
        rk3gl2LocalError f F a h y (3 * (q + 1)) +
        rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h +
        rk3gl2B fy Fy a h ξ ζ (q + 1) *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * q) * h := by
  have hlin' := hlin
  rw [isRK3GL2Linearization_iff] at hlin'
  obtain ⟨_, _, ⟨hf1, _⟩, ⟨hf2, _⟩⟩ := hlin' q hq
  have h1 := rk3gl2GlobalError_three_mul_add_one hlin hq
  have h2 := rk3gl2GlobalError_three_mul_add_two hlin hq
  simp only [oneStepGlobalError_apply] at h1 h2 ⊢
  rw [rk3gl2Trajectory_three_mul_add_three, rk3gl2LocalError_three_mul_add_three,
    rk3gl2A_apply, rk3gl2Gamma_three_mul_add_one, rk3gl2Gamma_three_mul_add_two, rk3gl2B_succ]
  have hf1' :
      f (rk3gl2Grid a h (3 * q + 1)) (rk3gl2Trajectory f F a h y₀ (3 * q + 1)) =
        f (rk3gl2Grid a h (3 * q + 1)) (y (3 * q + 1)) +
          fy (rk3gl2Grid a h (3 * q + 1)) (ζ (3 * q + 1)) *
            (rk3gl2Trajectory f F a h y₀ (3 * q + 1) - y (3 * q + 1)) := by linarith
  have hf2' :
      f (rk3gl2Grid a h (3 * q + 2)) (rk3gl2Trajectory f F a h y₀ (3 * q + 2)) =
        f (rk3gl2Grid a h (3 * q + 2)) (y (3 * q + 2)) +
          fy (rk3gl2Grid a h (3 * q + 2)) (ζ (3 * q + 2)) *
            (rk3gl2Trajectory f F a h y₀ (3 * q + 2) - y (3 * q + 2)) := by linarith
  rw [hf1', hf2', h1, h2]
  ring

/-! ### Explicit Global Error Formulas for `N = 1, 2, 3, 4` (`Δ_1, …, Δ_{12}`) -/

/-- Exact initial condition `y 0 = y₀` implies vanishing initial global error `Δ_0 = 0`. -/
theorem rk3gl2GlobalError_zero (f : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (a h y₀ : ℝ) {y : ℕ → ℝ} (hy0 : y 0 = y₀) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 0 = 0 := by
  rw [oneStepGlobalError_apply, rk3gl2Trajectory_zero, hy0, sub_self]

/-- Explicit global error `Δ_1 = ε_1`. -/
theorem rk3gl2GlobalError_one {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ} (hy0 : y 0 = y₀)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 1 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 1 =
      rk3gl2LocalError f F a h y 1 := by
  have h1 := rk3gl2GlobalError_three_mul_add_one hlin (q := 0) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  rw [h1, rk3gl2GlobalError_zero f F a h y₀ hy0, mul_zero, add_zero]

/-- Explicit global error `Δ_2 = ε_2 + α_1 ε_1`. -/
theorem rk3gl2GlobalError_two {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ} (hy0 : y 0 = y₀)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 1 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 2 =
      rk3gl2LocalError f F a h y 2 +
        rk3gl2Alpha Fy a h ξ 1 * rk3gl2LocalError f F a h y 1 := by
  have h2 := rk3gl2GlobalError_three_mul_add_two hlin (q := 0) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h2
  rw [h2, rk3gl2GlobalError_zero f F a h y₀ hy0, mul_zero, add_zero]

/-- Explicit global error `Δ_3 = ε_3 + A_{1,2} h`. -/
theorem rk3gl2GlobalError_three {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ} (hy0 : y 0 = y₀)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 1 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 3 =
      rk3gl2LocalError f F a h y 3 +
        rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 0 * h := by
  have h3 := rk3gl2GlobalError_three_mul_succ hlin (q := 0) (by omega)
  simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero] at h3
  rw [h3, rk3gl2GlobalError_zero f F a h y₀ hy0]
  ring

/-- Explicit global error `Δ_4 = ε_4 + α_3 Δ_3`. -/
theorem rk3gl2GlobalError_four {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 2 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 4 =
      rk3gl2LocalError f F a h y 4 +
        rk3gl2Alpha Fy a h ξ 3 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 3 := by
  simpa using rk3gl2GlobalError_three_mul_add_one hlin (q := 1) (by omega)

/-- Explicit global error `Δ_5 = ε_5 + α_4 ε_4 + α_4 α_3 Δ_3`. -/
theorem rk3gl2GlobalError_five {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ}
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 2 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 5 =
      rk3gl2LocalError f F a h y 5 +
        rk3gl2Alpha Fy a h ξ 4 * rk3gl2LocalError f F a h y 4 +
        rk3gl2Alpha Fy a h ξ 4 * rk3gl2Alpha Fy a h ξ 3 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 3 := by
  simpa using rk3gl2GlobalError_three_mul_add_two hlin (q := 1) (by omega)

/-- Explicit global error
`Δ_6 = (ε_6 + ε_3) + (A_{4,5} h + A_{1,2} h) + B_6 Δ_3 h`. -/
theorem rk3gl2GlobalError_six {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ} (hy0 : y 0 = y₀)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 2 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 6 =
      (rk3gl2LocalError f F a h y 6 + rk3gl2LocalError f F a h y 3) +
        (rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 1 * h +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 0 * h) +
        rk3gl2B fy Fy a h ξ ζ 2 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 3 * h := by
  have h6 := rk3gl2GlobalError_three_mul_succ hlin (q := 1) (by omega)
  simp only [Nat.reduceAdd, Nat.mul_one] at h6
  rw [h6, rk3gl2GlobalError_three hy0 hlin (by omega)]
  ring

/-- Explicit global error
`Δ_9 = (ε_9 + ε_6 + ε_3) + (A_{7,8} h + A_{4,5} h + A_{1,2} h) + B_9 Δ_6 h + B_6 Δ_3 h`. -/
theorem rk3gl2GlobalError_nine {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ} (hy0 : y 0 = y₀)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 3 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 9 =
      (rk3gl2LocalError f F a h y 9 + rk3gl2LocalError f F a h y 6 +
          rk3gl2LocalError f F a h y 3) +
        (rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 2 * h +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 1 * h +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 0 * h) +
        rk3gl2B fy Fy a h ξ ζ 3 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 6 * h +
        rk3gl2B fy Fy a h ξ ζ 2 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 3 * h := by
  have h9 := rk3gl2GlobalError_three_mul_succ hlin (q := 2) (by omega)
  simp only [Nat.reduceAdd] at h9
  rw [h9, rk3gl2GlobalError_six hy0 hlin (by omega)]
  ring

/-- Explicit global error
`Δ_{12} = (ε_{12} + ε_9 + ε_6 + ε_3) + (A_{10,11} h + A_{7,8} h + A_{4,5} h + A_{1,2} h)
          + B_{12} Δ_9 h + B_9 Δ_6 h + B_6 Δ_3 h`. -/
theorem rk3gl2GlobalError_twelve {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} {N : ℕ} (hy0 : y 0 = y₀)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) (hN : 4 ≤ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 12 =
      (rk3gl2LocalError f F a h y 12 + rk3gl2LocalError f F a h y 9 +
          rk3gl2LocalError f F a h y 6 + rk3gl2LocalError f F a h y 3) +
        (rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 3 * h +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 2 * h +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 1 * h +
          rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ 0 * h) +
        rk3gl2B fy Fy a h ξ ζ 4 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 9 * h +
        rk3gl2B fy Fy a h ξ ζ 3 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 6 * h +
        rk3gl2B fy Fy a h ξ ζ 2 *
          oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y 3 * h := by
  have h12 := rk3gl2GlobalError_three_mul_succ hlin (q := 3) (by omega)
  simp only [Nat.reduceAdd] at h12
  rw [h12, rk3gl2GlobalError_nine hy0 hlin (by omega)]
  ring

/-! ### General Unrolled Sum and Closed-Form Green's-Function Expansion -/

/-- General unrolled global error formula at Gauss–Legendre nodes `x_{3N}`:
`Δ_{3N} = ∑_{m=1}^N ε_{3m} + ∑_{q=0}^{N-1} A_{3q+1,3q+2} h + ∑_{m=1}^N B_{3m} Δ_{3(m-1)} h`. -/
theorem rk3gl2GlobalError_three_mul_eq_sum {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} (hy0 : y 0 = y₀) (N : ℕ)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * N) =
      (∑ m ∈ Finset.Icc 1 N, rk3gl2LocalError f F a h y (3 * m)) +
        (∑ q ∈ Finset.range N, rk3gl2A fy Fy a h (rk3gl2LocalError f F a h y) ξ ζ q * h) +
        (∑ m ∈ Finset.Icc 1 N,
          rk3gl2B fy Fy a h ξ ζ m *
            oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * (m - 1)) * h) := by
  induction N with
  | zero =>
    rw [Nat.mul_zero, rk3gl2GlobalError_zero f F a h y₀ hy0]
    simp
  | succ q ih =>
    have hq_lin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ q :=
      hlin.mono (Nat.le_succ q)
    rw [rk3gl2GlobalError_three_mul_succ hlin (Nat.lt_succ_self q)]
    nth_rw 1 [ih hq_lin]
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 q), Finset.sum_range_succ,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 q), Nat.add_sub_cancel]
    linarith

private lemma rk3gl2GreenCoeff_succ_of_le (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) (q i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 3 * q) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ (q + 1) i =
      (1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h) *
        rk3gl2GreenCoeff fy Fy a h ξ ζ q i := by
  have hm : (i - 1) / 3 + 1 + 1 ≤ q + 1 := by omega
  rw [rk3gl2GreenCoeff_def, rk3gl2GreenCoeff_def]
  dsimp only
  rw [Finset.prod_Icc_succ_top hm]
  split_ifs <;> ring

private lemma sum_Icc_three_mul_succ (g : ℕ → ℝ) (q : ℕ) :
    (∑ i ∈ Finset.Icc 1 (3 * (q + 1)), g i) =
      (∑ i ∈ Finset.Icc 1 (3 * q), g i) +
        g (3 * q + 1) + g (3 * q + 2) + g (3 * (q + 1)) := by
  have h1 : 3 * (q + 1) = (3 * q + 2) + 1 := by omega
  have h2 : 3 * q + 2 = (3 * q + 1) + 1 := by omega
  have h3 : 3 * q + 1 = (3 * q) + 1 := by omega
  rw [h1, Finset.sum_Icc_succ_top (by omega),
    h2, Finset.sum_Icc_succ_top (by omega),
    h3, Finset.sum_Icc_succ_top (by omega), ← h1]

/-- Closed-form Green's-function expansion of the global error at Gauss–Legendre nodes:
`Δ_{3N} = ∑_{i=1}^{3N} G_{N, i} ε_i`. -/
theorem rk3gl2GlobalError_three_mul_eq_sum_green {f fy : ℝ → ℝ → ℝ} {F Fy : ℝ → ℝ → ℝ → ℝ}
    {a h y₀ : ℝ} {y ξ ζ : ℕ → ℝ} (hy0 : y 0 = y₀) (N : ℕ)
    (hlin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ N) :
    oneStepGlobalError (rk3gl2Trajectory f F a h y₀) y (3 * N) =
      ∑ i ∈ Finset.Icc 1 (3 * N),
        rk3gl2GreenCoeff fy Fy a h ξ ζ N i * rk3gl2LocalError f F a h y i := by
  induction N with
  | zero =>
    rw [Nat.mul_zero, rk3gl2GlobalError_zero f F a h y₀ hy0]
    simp
  | succ q ih =>
    have hq_lin : IsRK3GL2Linearization f fy F Fy a h y₀ y ξ ζ q :=
      hlin.mono (Nat.le_succ q)
    rw [rk3gl2GlobalError_three_mul_succ hlin (Nat.lt_succ_self q), ih hq_lin,
      sum_Icc_three_mul_succ]
    have hhead :
        (∑ i ∈ Finset.Icc 1 (3 * q),
            rk3gl2GreenCoeff fy Fy a h ξ ζ (q + 1) i * rk3gl2LocalError f F a h y i) =
          (1 + rk3gl2B fy Fy a h ξ ζ (q + 1) * h) *
            ∑ i ∈ Finset.Icc 1 (3 * q),
              rk3gl2GreenCoeff fy Fy a h ξ ζ q i * rk3gl2LocalError f F a h y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [rk3gl2GreenCoeff_succ_of_le fy Fy a h ξ ζ q i hi.1 hi.2]
      ring
    have hemp : Finset.Icc (q + 2) (q + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hhead, rk3gl2GreenCoeff_three_mul_add_one, rk3gl2GreenCoeff_three_mul_add_two,
      rk3gl2GreenCoeff_three_mul_succ, hemp, Finset.prod_empty, rk3gl2A_apply]
    ring

/-! ### Explicit `N = 4` Green's Coefficients (`G_{4,1}, …, G_{4,12}`) -/

private lemma prod_Icc_two_four (g : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 2 4, g k) = g 2 * g 3 * g 4 := by
  rw [Finset.prod_Icc_succ_top (by decide), Finset.prod_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.prod_singleton]

private lemma prod_Icc_three_four (g : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 3 4, g k) = g 3 * g 4 := by
  rw [Finset.prod_Icc_succ_top (by decide), Finset.Icc_self, Finset.prod_singleton]

private lemma prod_Icc_four_four (g : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 4 4, g k) = g 4 := by
  rw [Finset.Icc_self, Finset.prod_singleton]

private lemma prod_Icc_five_four (g : ℕ → ℝ) :
    (∏ k ∈ Finset.Icc 5 4, g k) = 1 := by
  rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty]

/-- Explicit `N = 4` Green's coefficient `G_{4,1}` (with all 8 monomials including
`B_{12} B_6 γ_1 h^3`). -/
theorem rk3gl2GreenCoeff_four_one (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let γ₁ := rk3gl2Gamma fy Fy a h ξ ζ 1
    let B₆ := rk3gl2B fy Fy a h ξ ζ 2
    let B₉ := rk3gl2B fy Fy a h ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 1 =
      γ₁ * h + B₁₂ * γ₁ * h ^ 2 + B₉ * γ₁ * h ^ 2 + B₆ * γ₁ * h ^ 2 +
        B₁₂ * B₉ * γ₁ * h ^ 3 + B₁₂ * B₆ * γ₁ * h ^ 3 + B₉ * B₆ * γ₁ * h ^ 3 +
        B₁₂ * B₉ * B₆ * γ₁ * h ^ 4 := by
  dsimp only
  have h1 := rk3gl2GreenCoeff_three_mul_add_one fy Fy a h ξ ζ 4 0
  simp only [Nat.mul_zero, Nat.zero_add] at h1
  rw [h1, prod_Icc_two_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,2}` (with all 8 monomials including
`B_{12} B_6 γ_2 h^3`). -/
theorem rk3gl2GreenCoeff_four_two (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let γ₂ := rk3gl2Gamma fy Fy a h ξ ζ 2
    let B₆ := rk3gl2B fy Fy a h ξ ζ 2
    let B₉ := rk3gl2B fy Fy a h ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 2 =
      γ₂ * h + B₁₂ * γ₂ * h ^ 2 + B₉ * γ₂ * h ^ 2 + B₆ * γ₂ * h ^ 2 +
        B₁₂ * B₉ * γ₂ * h ^ 3 + B₁₂ * B₆ * γ₂ * h ^ 3 + B₉ * B₆ * γ₂ * h ^ 3 +
        B₁₂ * B₉ * B₆ * γ₂ * h ^ 4 := by
  dsimp only
  have h2 := rk3gl2GreenCoeff_three_mul_add_two fy Fy a h ξ ζ 4 0
  simp only [Nat.mul_zero, Nat.zero_add] at h2
  rw [h2, prod_Icc_two_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,3}` (with all 8 monomials including
`B_{12} B_6 h^2`). -/
theorem rk3gl2GreenCoeff_four_three (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let B₆ := rk3gl2B fy Fy a h ξ ζ 2
    let B₉ := rk3gl2B fy Fy a h ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 3 =
      1 + B₁₂ * h + B₉ * h + B₆ * h +
        B₁₂ * B₉ * h ^ 2 + B₁₂ * B₆ * h ^ 2 + B₉ * B₆ * h ^ 2 +
        B₁₂ * B₉ * B₆ * h ^ 3 := by
  dsimp only
  have h3 := rk3gl2GreenCoeff_three_mul_succ fy Fy a h ξ ζ 4 0
  simp only [Nat.zero_add, Nat.mul_one] at h3
  rw [h3, prod_Icc_two_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,4}`. -/
theorem rk3gl2GreenCoeff_four_four (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let γ₄ := rk3gl2Gamma fy Fy a h ξ ζ 4
    let B₉ := rk3gl2B fy Fy a h ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 4 =
      γ₄ * h + B₁₂ * γ₄ * h ^ 2 + B₉ * γ₄ * h ^ 2 + B₁₂ * B₉ * γ₄ * h ^ 3 := by
  dsimp only
  have h4 := rk3gl2GreenCoeff_three_mul_add_one fy Fy a h ξ ζ 4 1
  simp only [Nat.mul_one, Nat.reduceAdd] at h4
  rw [h4, prod_Icc_three_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,5}`. -/
theorem rk3gl2GreenCoeff_four_five (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let γ₅ := rk3gl2Gamma fy Fy a h ξ ζ 5
    let B₉ := rk3gl2B fy Fy a h ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 5 =
      γ₅ * h + B₁₂ * γ₅ * h ^ 2 + B₉ * γ₅ * h ^ 2 + B₁₂ * B₉ * γ₅ * h ^ 3 := by
  dsimp only
  have h5 := rk3gl2GreenCoeff_three_mul_add_two fy Fy a h ξ ζ 4 1
  simp only [Nat.mul_one, Nat.reduceAdd] at h5
  rw [h5, prod_Icc_three_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,6}`. -/
theorem rk3gl2GreenCoeff_four_six (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let B₉ := rk3gl2B fy Fy a h ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 6 =
      1 + B₁₂ * h + B₉ * h + B₁₂ * B₉ * h ^ 2 := by
  dsimp only
  have h6 := rk3gl2GreenCoeff_three_mul_succ fy Fy a h ξ ζ 4 1
  simp only [Nat.reduceAdd] at h6
  rw [h6, prod_Icc_three_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,7}`. -/
theorem rk3gl2GreenCoeff_four_seven (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let γ₇ := rk3gl2Gamma fy Fy a h ξ ζ 7
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 7 = γ₇ * h + B₁₂ * γ₇ * h ^ 2 := by
  dsimp only
  have h7 := rk3gl2GreenCoeff_three_mul_add_one fy Fy a h ξ ζ 4 2
  simp only [Nat.reduceAdd] at h7
  rw [h7, prod_Icc_four_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,8}`. -/
theorem rk3gl2GreenCoeff_four_eight (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let γ₈ := rk3gl2Gamma fy Fy a h ξ ζ 8
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 8 = γ₈ * h + B₁₂ * γ₈ * h ^ 2 := by
  dsimp only
  have h8 := rk3gl2GreenCoeff_three_mul_add_two fy Fy a h ξ ζ 4 2
  simp only [Nat.reduceAdd] at h8
  rw [h8, prod_Icc_four_four]
  ring

/-- Explicit `N = 4` Green's coefficient `G_{4,9}`. -/
theorem rk3gl2GreenCoeff_four_nine (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    let B₁₂ := rk3gl2B fy Fy a h ξ ζ 4
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 9 = 1 + B₁₂ * h := by
  dsimp only
  have h9 := rk3gl2GreenCoeff_three_mul_succ fy Fy a h ξ ζ 4 2
  simp only [Nat.reduceAdd] at h9
  rw [h9, prod_Icc_four_four]

/-- Explicit `N = 4` Green's coefficient `G_{4,10}`. -/
theorem rk3gl2GreenCoeff_four_ten (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 10 = rk3gl2Gamma fy Fy a h ξ ζ 10 * h := by
  have h10 := rk3gl2GreenCoeff_three_mul_add_one fy Fy a h ξ ζ 4 3
  simp only [Nat.reduceAdd] at h10
  rw [h10, prod_Icc_five_four, mul_one]

/-- Explicit `N = 4` Green's coefficient `G_{4,11}`. -/
theorem rk3gl2GreenCoeff_four_eleven (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 11 = rk3gl2Gamma fy Fy a h ξ ζ 11 * h := by
  have h11 := rk3gl2GreenCoeff_three_mul_add_two fy Fy a h ξ ζ 4 3
  simp only [Nat.reduceAdd] at h11
  rw [h11, prod_Icc_five_four, mul_one]

/-- Explicit `N = 4` Green's coefficient `G_{4,12} = 1`. -/
theorem rk3gl2GreenCoeff_four_twelve (fy : ℝ → ℝ → ℝ) (Fy : ℝ → ℝ → ℝ → ℝ)
    (a h : ℝ) (ξ ζ : ℕ → ℝ) :
    rk3gl2GreenCoeff fy Fy a h ξ ζ 4 12 = 1 := by
  have h12 := rk3gl2GreenCoeff_three_mul_succ fy Fy a h ξ ζ 4 3
  simp only [Nat.reduceAdd] at h12
  rw [h12, prod_Icc_five_four]

/-! ### Source Discrepancy Witnesses -/

/-- Counterexample witness showing that when `B_{12} = 1, B_9 = 0, B_6 = 1, h = 1`, the exact
Green coefficient is `G_{4,3} = 4`, whereas the paper's expansion of `G_3` (which omits
`B_{12} B_6 h^2`) evaluates to `3`. -/
theorem greenCoeff_g3_discrepancy_witness :
    let fy : ℝ → ℝ → ℝ := fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3
    let Fy : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let ξ : ℕ → ℝ := fun _ ↦ 0
    let ζ : ℕ → ℝ := fun _ ↦ 0
    let B₆ := rk3gl2B fy Fy 0 1 ξ ζ 2
    let B₉ := rk3gl2B fy Fy 0 1 ξ ζ 3
    let B₁₂ := rk3gl2B fy Fy 0 1 ξ ζ 4
    B₆ = 1 ∧ B₉ = 0 ∧ B₁₂ = 1 ∧
      rk3gl2GreenCoeff fy Fy 0 1 ξ ζ 4 3 = 4 ∧
      (1 + B₁₂ * 1 + B₉ * 1 + B₆ * 1 + B₁₂ * B₉ * 1 ^ 2 +
        B₉ * B₆ * 1 ^ 2 + B₁₂ * B₉ * B₆ * 1 ^ 3) = 3 ∧
      rk3gl2GreenCoeff fy Fy 0 1 ξ ζ 4 3 ≠
        1 + B₁₂ * 1 + B₉ * 1 + B₆ * 1 + B₁₂ * B₉ * 1 ^ 2 +
          B₉ * B₆ * 1 ^ 2 + B₁₂ * B₉ * B₆ * 1 ^ 3 := by
  dsimp only
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx4 : rk3gl2Grid 0 1 4 = 3 + (3 - Real.sqrt 3) / 2 := by
    have h := rk3gl2Grid_three_mul_add_one 0 1 1
    simp only [Nat.mul_one, Nat.reduceAdd, Nat.cast_one] at h
    rw [h]; norm_num
  have hx5 : rk3gl2Grid 0 1 5 = 3 + (3 + Real.sqrt 3) / 2 := by
    have h := rk3gl2Grid_three_mul_add_two 0 1 1
    simp only [Nat.mul_one, Nat.reduceAdd, Nat.cast_one] at h
    rw [h]; norm_num
  have hx7 : rk3gl2Grid 0 1 7 = 6 + (3 - Real.sqrt 3) / 2 := by
    have h := rk3gl2Grid_three_mul_add_one 0 1 2
    simp only [Nat.cast_ofNat] at h
    rw [h]; norm_num
  have hx8 : rk3gl2Grid 0 1 8 = 6 + (3 + Real.sqrt 3) / 2 := by
    have h := rk3gl2Grid_three_mul_add_two 0 1 2
    simp only [Nat.cast_ofNat] at h
    rw [h]; norm_num
  have hx10 : rk3gl2Grid 0 1 10 = 9 + (3 - Real.sqrt 3) / 2 := by
    have h := rk3gl2Grid_three_mul_add_one 0 1 3
    simp only [Nat.cast_ofNat] at h
    rw [h]; norm_num
  have hx11 : rk3gl2Grid 0 1 11 = 9 + (3 + Real.sqrt 3) / 2 := by
    have h := rk3gl2Grid_three_mul_add_two 0 1 3
    simp only [Nat.cast_ofNat] at h
    rw [h]; norm_num
  have hB6 : rk3gl2B (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
      (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0) 2 = 1 := by
    have hb := rk3gl2B_succ (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
      (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0) 1
    simp only [Nat.mul_one, Nat.reduceAdd, rk3gl2Alpha_apply, mul_zero, add_zero,
      gl2Weight_def] at hb
    rw [hb, hx4, hx5, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith)]
    norm_num
  have hB9 : rk3gl2B (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
      (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0) 3 = 0 := by
    have hb := rk3gl2B_succ (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
      (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0) 2
    simp only [Nat.reduceAdd, rk3gl2Alpha_apply, mul_zero, add_zero, gl2Weight_def] at hb
    have hp7 : 6 ≤ 6 + (3 - Real.sqrt 3) / 2 ∧ 6 + (3 - Real.sqrt 3) / 2 ≤ 9 :=
      ⟨by linarith, by linarith⟩
    have hp8 : 6 ≤ 6 + (3 + Real.sqrt 3) / 2 ∧ 6 + (3 + Real.sqrt 3) / 2 ≤ 9 :=
      ⟨by linarith, by linarith⟩
    rw [hb, hx7, hx8, ite_eq_left_iff.mpr (fun hn ↦ absurd hp7 hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hp8 hn)]
    norm_num
  have hB12 : rk3gl2B (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
      (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0) 4 = 1 := by
    have hb := rk3gl2B_succ (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
      (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0) 3
    simp only [Nat.reduceAdd, rk3gl2Alpha_apply, mul_zero, add_zero, gl2Weight_def] at hb
    rw [hb, hx10, hx11, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith)]
    norm_num
  have hG3 := rk3gl2GreenCoeff_four_three
    (fun x _ ↦ if 6 ≤ x ∧ x ≤ 9 then 0 else 1 / 3)
    (fun _ _ _ ↦ 0) 0 1 (fun _ ↦ 0) (fun _ ↦ 0)
  dsimp only at hG3
  rw [hB6, hB9, hB12] at hG3 ⊢
  refine ⟨rfl, rfl, rfl, ?_, by norm_num, ?_⟩ <;> linarith

/-- Counterexample witness for `f(x, y) = x * y` (`f_y(x, y) = x`) showing that `γ_1` differs
from the paper's formula `(1 + α_1) C f_y(x_1, ζ_1)` in Section 3.1 (Eq. (5)). -/
theorem gamma_formula_discrepancy_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let fy : ℝ → ℝ → ℝ := fun x _ ↦ x
    let Fy : ℝ → ℝ → ℝ → ℝ := fun x s y ↦ rk3IncrementDerivY f fy s x y
    let ξ : ℕ → ℝ := fun _ ↦ 0
    let ζ : ℕ → ℝ := fun _ ↦ 0
    rk3gl2Gamma fy Fy 0 1 ξ ζ 1 ≠
      (1 + rk3gl2Alpha Fy 0 1 ξ 1) * gl2Weight * fy (rk3gl2Grid 0 1 1) (ζ 1) := by
  dsimp only
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx1 : rk3gl2Grid 0 1 1 = (3 - Real.sqrt 3) / 2 := by
    simpa using rk3gl2Grid_three_mul_add_one 0 1 0
  have hx2 : rk3gl2Grid 0 1 2 = (3 + Real.sqrt 3) / 2 := by
    simpa using rk3gl2Grid_three_mul_add_two 0 1 0
  have hh1 : rk3gl2Step 0 1 1 = Real.sqrt 3 := by
    simpa using rk3gl2Step_three_mul_add_one 0 1 0
  have hγ1 := rk3gl2Gamma_three_mul_add_one (fun x _ ↦ x)
    (fun x s y ↦ rk3IncrementDerivY (fun x y ↦ x * y) (fun x _ ↦ x) s x y)
    0 1 (fun _ ↦ 0) (fun _ ↦ 0) 0
  simp only [Nat.mul_zero, Nat.zero_add] at hγ1
  rw [hγ1, gl2Weight_def, hx1, hx2]
  have hα_pos : 0 < rk3gl2Alpha
      (fun x s y ↦ rk3IncrementDerivY (fun x y ↦ x * y) (fun x _ ↦ x) s x y)
      0 1 (fun _ ↦ 0) 1 := by
    rw [rk3gl2Alpha_apply, hh1, hx1, rk3IncrementDerivY_apply]
    have h1 : 0 < (3 - Real.sqrt 3) / 2 := by linarith
    have h2 : 0 < (3 - Real.sqrt 3) / 2 + Real.sqrt 3 / 2 := by linarith
    have h3 : 0 < (3 - Real.sqrt 3) / 2 + 3 * Real.sqrt 3 / 4 := by linarith
    have h4 : 0 < 1 + Real.sqrt 3 / 2 * ((3 - Real.sqrt 3) / 2) := by positivity
    have h5 : 0 < 1 + 3 * Real.sqrt 3 / 4 *
        ((3 - Real.sqrt 3) / 2 + Real.sqrt 3 / 2) *
          (1 + Real.sqrt 3 / 2 * ((3 - Real.sqrt 3) / 2)) := by positivity
    positivity
  intro heq
  have hdiff :
      rk3gl2Alpha (fun x s y ↦ rk3IncrementDerivY (fun x y ↦ x * y) (fun x _ ↦ x) s x y)
        0 1 (fun _ ↦ 0) 1 * (3 / 2) * Real.sqrt 3 = 0 := by linarith
  have hpos :
      0 < rk3gl2Alpha (fun x s y ↦ rk3IncrementDerivY (fun x y ↦ x * y) (fun x _ ↦ x) s x y)
        0 1 (fun _ ↦ 0) 1 * (3 / 2) * Real.sqrt 3 := by positivity
  linarith

end Papers.arxiv_2408_07186
