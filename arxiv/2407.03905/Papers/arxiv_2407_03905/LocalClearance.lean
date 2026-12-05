module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03905.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Clearance, Equilibria, and Constant-Clearance Steady States

Formalization of Section 2.2 (Part 1) of Georgia S. Brennan and Alain Goriely, *A network
aggregation model for the dynamics and treatment of neurodegenerative diseases at the brain scale*
(`arXiv:2407.03905v1`), proved under standard Lean axioms.

## Main results

- **Moment closure**: `vivo_moment_closure_general` and `vivo_moment_closure` derive the closed
  two-moment ODE system `\eqref{eq:vivo4M}` from the local size-resolved system `\eqref{eq:vivo4}`
  for size-independent clearance.
- **Equilibria and linear-saturation formula**: `vivoMoment_equilibria_iff` classifies all
  nonnegative fixed points of the quadratic-saturation moment system; `paperAggEq_solves_linearSat`
  shows that `paperAggMassEq` and `paperAggNumEq` (matching the algebraic formulas printed in
  `\eqref{eq:fp_agg2}`) solve the corresponding system with `linearSatFactor`.
- **Linearized stability at zero**: `vivoZeroJacobian`, `vivoMoment_jacobian_eigenvalues`,
  `vivoMoment_jacobian_eigenvectors`, `vivoZeroJacobian_hasFDerivAt`, and
  `vivoMoment_trivial_stability` compute the eigenvalues around `(0, 0)` and prove the
  transcritical exchange of stability at `critClearance`.
- **Infinite-dimensional steady states**: `steadyCond2_imp_cond1` shows `(C2) → (C1)`,
  `vivo_steady_state_iff` characterizes positive summable steady states in terms of `(C2)`, `(C3)`,
  `steadyProfile`, and `steadyMassFactor`, and `constClearance_steadyCond2`,
  `constClearance_steadyCond1`, `constClearance_steadyMassFactor`, and
  `constClearance_steadyCond3_iff` evaluate the constant-clearance case explicitly.
-/

public section

namespace Papers.arxiv_2407_03905

/-! ### Moment Closure for Size-Independent Local Clearance -/

private noncomputable def vivoLocalRhs
    (m0 kN k2 KM kPlus lam : ℝ) (p : ℝ → ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  match k with
  | 0 => -lam * p t 2 + kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
      k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)
  | n + 1 => -lam * p t (n + 3) + 2 * kPlus * m0 * (p t (n + 2) - p t (n + 3))

private theorem vivoLocal_hasDerivAt {m0 kN k2 KM kPlus lam : ℝ} {p : ℝ → ℕ → ℝ}
    (hp : IsVivoLocalSol m0 kN k2 KM kPlus (fun _ ↦ lam) p) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ p s (k + 2)) (vivoLocalRhs m0 kN k2 KM kPlus lam p k t) t := by
  rw [isVivoLocalSol_def] at hp
  rcases hp t with ⟨h2, hi⟩
  cases k with
  | zero => exact h2
  | succ n => exact hi (n + 3) (by omega)

private theorem summable_of_local_hasDerivAt {f f' : ℕ → ℝ → ℝ}
    (hderiv : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hloc : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖f' k s‖ ≤ u k)
    {t₀ : ℝ} (hs0 : Summable fun k : ℕ ↦ f k t₀) (t : ℝ) :
    Summable fun k : ℕ ↦ f k t := by
  let S : Set ℝ := {x | Summable fun k : ℕ ↦ f k x}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hloc x with ⟨r, hr, u, hu, hle⟩
    have hx_mem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_mem) fun y hy ↦ ?_
    exact summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k s _ ↦ hderiv k s) (fun k s hs ↦ hle s hs k) hx_mem hx hy
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hloc x with ⟨r, hr, u, hu, hle⟩
    have hx_mem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_mem) fun y hy hyS ↦ ?_
    exact hx (summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun k s _ ↦ hderiv k s) (fun k s hs ↦ hle s hs k) hy hyS hx_mem)
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  have hne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨t₀, hs0⟩
  have huniv : S = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne
  exact show t ∈ S by rw [huniv]; trivial

/-- Termwise differentiation of the number and mass moments for `IsVivoLocalSol` with
size-independent clearance, retaining the primary-nucleation mass source `2 * kN * m0 ^ 2`. -/
theorem vivo_moment_closure_general {m0 kN k2 KM kPlus lam : ℝ} {p : ℝ → ℕ → ℝ}
    (hp : IsVivoLocalSol m0 kN k2 KM kPlus (fun _ ↦ lam) p)
    {t₀ : ℝ} (hm0 : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2))
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k) :
    ∀ t : ℝ,
      HasDerivAt (fun s ↦ aggNumber (p s))
        (-lam * aggNumber (p t) + kN * m0 ^ 2 +
          k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
      HasDerivAt (fun s ↦ aggMass (p s))
        (-lam * aggMass (p t) + 2 * kN * m0 ^ 2 + 2 * kPlus * m0 * aggNumber (p t) +
          2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t := by
  let dp := vivoLocalRhs m0 kN k2 KM kPlus lam p
  have hloc_m : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖((k + 2 : ℕ) : ℝ) * dp k s‖ ≤ u k := by
    intro t
    rcases hdom t with ⟨r, hr, u, hu, hle⟩
    refine ⟨r, hr, u, hu, fun s hs k ↦ ?_⟩
    dsimp [dp]; rw [← (vivoLocal_hasDerivAt hp k s).deriv]; exact hle s hs k
  intro t
  have hm_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2) :=
    summable_of_local_hasDerivAt (f := fun k s ↦ ((k + 2 : ℕ) : ℝ) * p s (k + 2))
      (fun k s ↦ (vivoLocal_hasDerivAt hp k s).const_mul ((k + 2 : ℕ) : ℝ)) hloc_m hm0 t
  have hp_sum : Summable fun k : ℕ ↦ p t (k + 2) := by
    refine Summable.of_norm_bounded hm_sum.norm fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    calc ‖p t (k + 2)‖
        ≤ ((k + 2 : ℕ) : ℝ) * ‖p t (k + 2)‖ := le_mul_of_one_le_left (norm_nonneg _) hk1
      _ = ‖((k + 2 : ℕ) : ℝ) * p t (k + 2)‖ := by
          rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg (k + 2))]
  rcases hloc_m t with ⟨r, hr, u, hu, hle_m⟩
  have ht_mem : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  have hle_p : ∀ k s, s ∈ Set.Ioo (t - r) (t + r) → ‖dp k s‖ ≤ u k := fun k s hs ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    have hmul : ‖dp k s‖ ≤ ((k + 2 : ℕ) : ℝ) * ‖dp k s‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hk1
    rw [← Real.norm_of_nonneg (Nat.cast_nonneg (k + 2)), ← norm_mul] at hmul
    exact hmul.trans (hle_m s hs k)
  have hP_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ vivoLocal_hasDerivAt hp k y) hle_p ht_mem hp_sum ht_mem
  have hM_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ (vivoLocal_hasDerivAt hp k y).const_mul ((k + 2 : ℕ) : ℝ))
    (fun k s hs ↦ hle_m s hs k) ht_mem hm_sum ht_mem
  have hdp_sum : Summable fun k : ℕ ↦ dp k t :=
    Summable.of_norm_bounded hu fun k ↦ hle_p k t ht_mem
  have hdm_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * dp k t :=
    Summable.of_norm_bounded hu fun k ↦ hle_m t ht_mem k
  have hp_shift : Summable fun n : ℕ ↦ p t (n + 3) := (summable_nat_add_iff 1).2 hp_sum
  have hm_shift : Summable fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * p t (n + 3) :=
    (summable_nat_add_iff 1).2 hm_sum
  have hP_tail : (∑' n : ℕ, dp (n + 1) t) =
      -lam * (∑' n : ℕ, p t (n + 3)) +
        2 * kPlus * m0 * ((∑' n : ℕ, p t (n + 2)) - ∑' n : ℕ, p t (n + 3)) := by
    change (∑' n : ℕ, (-lam * p t (n + 3) + 2 * kPlus * m0 * (p t (n + 2) - p t (n + 3)))) = _
    rw [(hp_shift.mul_left (-lam)).tsum_add ((hp_sum.sub hp_shift).mul_left (2 * kPlus * m0)),
      tsum_mul_left, tsum_mul_left, hp_sum.tsum_sub hp_shift]
  have hP_eq : (∑' k : ℕ, dp k t) =
      -lam * aggNumber (p t) + kN * m0 ^ 2 +
        k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hdp_sum.tsum_eq_zero_add, hP_tail]
    dsimp [dp, vivoLocalRhs]
    rw [aggNumber_def, hp_sum.tsum_eq_zero_add]; ring
  have hM_tail : (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * dp (n + 1) t) =
      -lam * (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * p t (n + 3)) +
        2 * kPlus * m0 * (((∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * p t (n + 2)) -
          ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * p t (n + 3)) + ∑' n : ℕ, p t (n + 2)) := by
    have hterm : (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * dp (n + 1) t) =
        fun n : ℕ ↦ -lam * (((n + 3 : ℕ) : ℝ) * p t (n + 3)) +
          2 * kPlus * m0 * ((((n + 2 : ℕ) : ℝ) * p t (n + 2) -
            ((n + 3 : ℕ) : ℝ) * p t (n + 3)) + p t (n + 2)) := by
      ext n; dsimp [dp, vivoLocalRhs]; push_cast; ring
    have hs1 := hm_shift.mul_left (-lam)
    have hs2 := ((hm_sum.sub hm_shift).add hp_sum).mul_left (2 * kPlus * m0)
    rw [hterm, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
      (hm_sum.sub hm_shift).tsum_add hp_sum, hm_sum.tsum_sub hm_shift]
  have hM_eq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * dp k t) =
      -lam * aggMass (p t) + 2 * kN * m0 ^ 2 + 2 * kPlus * m0 * aggNumber (p t) +
        2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hdm_sum.tsum_eq_zero_add, hM_tail]
    dsimp [dp, vivoLocalRhs]
    rw [aggMass_def, aggNumber_def, hm_sum.tsum_eq_zero_add,
      show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num]; ring
  have hP_fun : (fun s ↦ aggNumber (p s)) = fun s ↦ ∑' k : ℕ, p s (k + 2) :=
    funext fun s ↦ aggNumber_def (p s)
  have hM_fun : (fun s ↦ aggMass (p s)) = fun s ↦ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p s (k + 2) :=
    funext fun s ↦ aggMass_def (p s)
  exact ⟨hP_fun ▸ hP_eq ▸ hP_deriv, hM_fun ▸ hM_eq ▸ hM_deriv⟩

/-- Moment closure from `IsVivoLocalSol` to the repaired `IsVivoMomentSol` (`\eqref{eq:vivo4M}`)
for size-independent clearance. -/
theorem vivo_moment_closure {m0 kN k2 KM kPlus lam : ℝ} {p : ℝ → ℕ → ℝ}
    (hp : IsVivoLocalSol m0 kN k2 KM kPlus (fun _ ↦ lam) p)
    {t₀ : ℝ} (hm0 : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2))
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k) :
    IsVivoMomentSol lam m0 kN k2 KM kPlus
      (fun t ↦ aggNumber (p t)) (fun t ↦ aggMass (p t)) := by
  rw [isVivoMomentSol_def]
  exact vivo_moment_closure_general hp hm0 hdom

/-! ### Equilibria and Critical Clearance Threshold -/

private theorem critClearance_quad_pos_iff {lam k2 kPlus m0 : ℝ}
    (hlam : 0 < lam) (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus) :
    0 < -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3 ↔
      lam < critClearance k2 kPlus m0 := by
  let A := k2 * m0 ^ 2
  let D := k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)
  have hD_ge : A ^ 2 ≤ D := by
    dsimp [A, D]; nlinarith [show 0 ≤ 2 * kPlus * k2 * m0 ^ 3 by positivity]
  have hA_le_sqrt := Real.le_sqrt_of_sq_le hD_ge
  have hfac : -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3 =
      (A + Real.sqrt D - lam) * (lam - A + Real.sqrt D) := by
    have hD_eq : D = A ^ 2 + 2 * kPlus * k2 * m0 ^ 3 := by dsimp [A, D]; ring
    calc -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3
        = Real.sqrt D ^ 2 - (lam - A) ^ 2 := by
          rw [Real.sq_sqrt ((sq_nonneg A).trans hD_ge), hD_eq]; dsimp [A]; ring
      _ = (A + Real.sqrt D - lam) * (lam - A + Real.sqrt D) := by ring
  rw [hfac, mul_pos_iff_of_pos_right (by linarith), critClearance_def]
  exact sub_pos

/-- Classification of nonnegative equilibria of the quadratic-saturation moment system
`\eqref{eq:vivo4M}` (with $k_n = 0$). -/
theorem vivoMoment_equilibria_iff {lam KM k2 m0 kPlus P M : ℝ}
    (hlam : 0 < lam) (hKM : 0 < KM) (hk2 : 0 < k2) (hm0 : 0 < m0)
    (hkPlus : 0 ≤ kPlus) (hM : 0 ≤ M) :
    (-lam * P + k2 * satFactor KM M * m0 ^ 2 * M = 0 ∧
      -lam * M + 2 * kPlus * m0 * P + 2 * k2 * satFactor KM M * m0 ^ 2 * M = 0) ↔
    (P = 0 ∧ M = 0) ∨
      (lam < critClearance k2 kPlus m0 ∧
        M = vivoAggMassEq k2 KM kPlus m0 lam ∧
        P = vivoAggNumEq k2 KM kPlus m0 lam) := by
  have hden : 0 < kPlus * m0 + lam := by positivity
  have hKM_M : 0 < KM + M ^ 2 := by positivity
  constructor
  · rintro ⟨hE1, hE2⟩
    have hP_rel : P = lam * M / (2 * (kPlus * m0 + lam)) := by
      have hlin : 2 * (kPlus * m0 + lam) * P = lam * M := by linarith
      field_simp [hden.ne']; linarith
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · exact Or.inl ⟨by simp [hP_rel], rfl⟩
    · right
      have hsat_eq : k2 * satFactor KM M * m0 ^ 2 = lam ^ 2 / (2 * (kPlus * m0 + lam)) := by
        have h1 : k2 * satFactor KM M * m0 ^ 2 * M = lam * P := by linarith
        rw [hP_rel] at h1
        exact mul_right_cancel₀ hM_pos.ne' (by rw [h1]; ring)
      have hM_sq :
          M ^ 2 = KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) /
            lam ^ 2 := by
        rw [satFactor_def] at hsat_eq
        have hcross : k2 * KM * m0 ^ 2 * (2 * (kPlus * m0 + lam)) = lam ^ 2 * (KM + M ^ 2) := by
          field_simp [hKM_M.ne', hden.ne'] at hsat_eq; linarith
        field_simp [hlam.ne']; linarith
      have hQ_pos : 0 < -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3 :=
        (mul_pos_iff_of_pos_left hKM).1
          ((div_pos_iff_of_pos_right (sq_pos_of_pos hlam)).1 (hM_sq ▸ sq_pos_of_pos hM_pos))
      have hM_eq : M = vivoAggMassEq k2 KM kPlus m0 lam := by
        rw [vivoAggMassEq_def]
        have hsq :
            (M * lam) ^ 2 =
              KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) := by
          rw [mul_pow, hM_sq]; field_simp [hlam.ne']
        have hsqrt := congrArg Real.sqrt hsq
        rw [Real.sqrt_sq (by positivity)] at hsqrt
        exact (eq_div_iff hlam.ne').2 hsqrt
      exact ⟨(critClearance_quad_pos_iff hlam hk2 hm0 hkPlus).1 hQ_pos,
        hM_eq, by rw [vivoAggNumEq_def, ← hM_eq, hP_rel]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hcrit, rfl, rfl⟩)
    · simp
    · have hQ_pos := (critClearance_quad_pos_iff hlam hk2 hm0 hkPlus).2 hcrit
      let Q := -lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3
      have hM_sq : vivoAggMassEq k2 KM kPlus m0 lam ^ 2 = KM * Q / lam ^ 2 := by
        rw [vivoAggMassEq_def, div_pow, Real.sq_sqrt (by positivity)]
      have hsat_den : KM + vivoAggMassEq k2 KM kPlus m0 lam ^ 2 =
          KM * (2 * k2 * m0 ^ 2 * (kPlus * m0 + lam)) / lam ^ 2 := by
        rw [hM_sq]; dsimp [Q]; field_simp [hlam.ne']; ring
      have hE1 : -lam * vivoAggNumEq k2 KM kPlus m0 lam +
          k2 * satFactor KM (vivoAggMassEq k2 KM kPlus m0 lam) * m0 ^ 2 *
            vivoAggMassEq k2 KM kPlus m0 lam = 0 := by
        rw [vivoAggNumEq_def, satFactor_def, hsat_den]
        field_simp [hlam.ne', hden.ne', hk2.ne', hm0.ne', hKM.ne']; ring
      refine ⟨hE1, ?_⟩
      have hsplit :
          -lam * vivoAggMassEq k2 KM kPlus m0 lam +
            2 * kPlus * m0 * vivoAggNumEq k2 KM kPlus m0 lam +
            2 * k2 * satFactor KM (vivoAggMassEq k2 KM kPlus m0 lam) * m0 ^ 2 *
              vivoAggMassEq k2 KM kPlus m0 lam =
            2 * (-lam * vivoAggNumEq k2 KM kPlus m0 lam +
              k2 * satFactor KM (vivoAggMassEq k2 KM kPlus m0 lam) * m0 ^ 2 *
                vivoAggMassEq k2 KM kPlus m0 lam) +
            (-lam * vivoAggMassEq k2 KM kPlus m0 lam +
              2 * (kPlus * m0 + lam) * vivoAggNumEq k2 KM kPlus m0 lam) := by ring
      rw [hsplit, hE1, vivoAggNumEq_def]; field_simp [hden.ne']; ring

/-- Linear-saturation equilibrium aggregate mass $M_2$ printed in `\eqref{eq:fp_agg2}`. -/
noncomputable def paperAggMassEq (k2 KM kPlus m0 lam : ℝ) : ℝ :=
  KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) / lam ^ 2

theorem paperAggMassEq_def (k2 KM kPlus m0 lam : ℝ) :
    paperAggMassEq k2 KM kPlus m0 lam =
      KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) / lam ^ 2 := by rfl

/-- Linear-saturation equilibrium aggregate number $P_2$ printed in `\eqref{eq:fp_agg2}`. -/
noncomputable def paperAggNumEq (k2 KM kPlus m0 lam : ℝ) : ℝ :=
  KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) /
    (2 * lam * (kPlus * m0 + lam))

theorem paperAggNumEq_def (k2 KM kPlus m0 lam : ℝ) :
    paperAggNumEq k2 KM kPlus m0 lam =
      KM * (-lam ^ 2 + 2 * lam * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) /
        (2 * lam * (kPlus * m0 + lam)) := by rfl

/-- For `0 < lam < critClearance`, the algebraic fixed point `(paperAggNumEq, paperAggMassEq)`
printed in `\eqref{eq:fp_agg2}` is strictly positive and solves the equilibrium equations when
`satFactor` is replaced by `linearSatFactor`. -/
theorem paperAggEq_solves_linearSat {lam KM k2 m0 kPlus : ℝ}
    (hlam : 0 < lam) (hcrit : lam < critClearance k2 kPlus m0)
    (hKM : 0 < KM) (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus) :
    0 < paperAggMassEq k2 KM kPlus m0 lam ∧
    0 < paperAggNumEq k2 KM kPlus m0 lam ∧
    (-lam * paperAggNumEq k2 KM kPlus m0 lam +
      k2 * linearSatFactor KM (paperAggMassEq k2 KM kPlus m0 lam) * m0 ^ 2 *
        paperAggMassEq k2 KM kPlus m0 lam = 0) ∧
    (-lam * paperAggMassEq k2 KM kPlus m0 lam +
      2 * kPlus * m0 * paperAggNumEq k2 KM kPlus m0 lam +
      2 * k2 * linearSatFactor KM (paperAggMassEq k2 KM kPlus m0 lam) * m0 ^ 2 *
        paperAggMassEq k2 KM kPlus m0 lam = 0) := by
  have hQ_pos := (critClearance_quad_pos_iff hlam hk2 hm0 hkPlus).2 hcrit
  have hden : 0 < kPlus * m0 + lam := by positivity
  have hKM_den : KM + paperAggMassEq k2 KM kPlus m0 lam =
      KM * (2 * k2 * m0 ^ 2 * (kPlus * m0 + lam)) / lam ^ 2 := by
    rw [paperAggMassEq_def]; field_simp [hlam.ne']; ring
  refine ⟨by rw [paperAggMassEq_def]; positivity, by rw [paperAggNumEq_def]; positivity, ?_, ?_⟩
  · rw [linearSatFactor_def, hKM_den, paperAggNumEq_def, paperAggMassEq_def]
    field_simp [hlam.ne', hden.ne', hk2.ne', hm0.ne', hKM.ne']; ring
  · rw [linearSatFactor_def, hKM_den, paperAggMassEq_def, paperAggNumEq_def]
    field_simp [hlam.ne', hden.ne', hk2.ne', hm0.ne', hKM.ne']; ring

/-! ### Linearized Jacobian at `(0, 0)` and Transcritical Stability -/

/-- Jacobian matrix of the `IsVivoMomentSol` vector field at the trivial equilibrium `(0, 0)`. -/
def vivoZeroJacobian (lam k2 kPlus m0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -lam else k2 * m0 ^ 2)
    else (if j = 0 then 2 * kPlus * m0 else 2 * k2 * m0 ^ 2 - lam)

theorem vivoZeroJacobian_def (lam k2 kPlus m0 : ℝ) :
    vivoZeroJacobian lam k2 kPlus m0 =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -lam else k2 * m0 ^ 2)
        else (if j = 0 then 2 * kPlus * m0 else 2 * k2 * m0 ^ 2 - lam) := by rfl

@[simp]
theorem vivoZeroJacobian_apply (lam k2 kPlus m0 : ℝ) (i j : Fin 2) :
    vivoZeroJacobian lam k2 kPlus m0 i j =
      if i = 0 then (if j = 0 then -lam else k2 * m0 ^ 2)
      else (if j = 0 then 2 * kPlus * m0 else 2 * k2 * m0 ^ 2 - lam) := by
  rw [vivoZeroJacobian_def, Matrix.of_apply]

/-- Trace of the zero-equilibrium Jacobian `vivoZeroJacobian`. -/
theorem vivoZeroJacobian_trace (lam k2 kPlus m0 : ℝ) :
    Matrix.trace (vivoZeroJacobian lam k2 kPlus m0) = 2 * k2 * m0 ^ 2 - 2 * lam := by
  rw [Matrix.trace_fin_two]
  simp only [vivoZeroJacobian_apply, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide]; ring

/-- Determinant of the zero-equilibrium Jacobian `vivoZeroJacobian`. -/
theorem vivoZeroJacobian_det (lam k2 kPlus m0 : ℝ) :
    Matrix.det (vivoZeroJacobian lam k2 kPlus m0) =
      lam ^ 2 - 2 * lam * k2 * m0 ^ 2 - 2 * kPlus * k2 * m0 ^ 3 := by
  rw [Matrix.det_fin_two]
  simp only [vivoZeroJacobian_apply, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide]; ring

/-- The matrix `vivoZeroJacobian lam k2 kPlus m0` is the Fréchet derivative at `(0, 0)` of the
RHS vector field of `IsVivoMomentSol` (with `kN = 0`). -/
theorem vivoZeroJacobian_hasFDerivAt {lam k2 KM kPlus m0 : ℝ} (hKM : 0 < KM) :
    HasFDerivAt
      (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
        if i = 0 then -lam * v 0 + k2 * satFactor KM (v 1) * m0 ^ 2 * v 1
        else -lam * v 1 + 2 * kPlus * m0 * v 0 + 2 * k2 * satFactor KM (v 1) * m0 ^ 2 * v 1)
      ⟨Matrix.mulVecLin (vivoZeroJacobian lam k2 kPlus m0),
        (Matrix.mulVecLin
          (vivoZeroJacobian lam k2 kPlus m0)).continuous_of_finiteDimensional⟩ 0 := by
  have hsat_val : HasDerivAt (fun x : ℝ ↦ satFactor KM x * x) 1 0 := by
    have hden := (hasDerivAt_pow 2 (0 : ℝ)).const_add KM
    have hsat := (hasDerivAt_const (0 : ℝ) KM).fun_div hden (by positivity)
    have hmul := hsat.fun_mul (hasDerivAt_id (0 : ℝ))
    have hfun : (fun x : ℝ ↦ (KM / (KM + x ^ 2)) * id x) = fun x ↦ satFactor KM x * x := by
      ext x; simp [satFactor_def]
    have hd : ((0 * (KM + (0 : ℝ) ^ 2) - KM * (↑2 * 0 ^ (2 - 1))) / (KM + 0 ^ 2) ^ 2) * id 0 +
        (KM / (KM + 0 ^ 2)) * 1 = 1 := by simp [hKM.ne']
    exact hd ▸ hfun ▸ hmul
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) ∘SL p1 = p1 := by
    ext v; simp [p1]
  have hsat1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ satFactor KM (v 1) * v 1) p1 0 := by
    have hs := hsat_val.hasFDerivAt.comp 0 p1.hasFDerivAt
    exact hclm ▸ hs
  have h0_deriv : HasFDerivAt
      (fun v : Fin 2 → ℝ ↦ -lam * v 0 + k2 * satFactor KM (v 1) * m0 ^ 2 * v 1)
      ((-lam) • p0 + (k2 * m0 ^ 2) • p1) 0 := by
    have hf : (fun v : Fin 2 → ℝ ↦ -lam * v 0 + k2 * satFactor KM (v 1) * m0 ^ 2 * v 1) =
        (-lam) • ⇑p0 + (k2 * m0 ^ 2) • fun v ↦ satFactor KM (v 1) * v 1 := by
      ext v; simp [p0]; ring
    exact hf ▸ (p0.hasFDerivAt.const_smul (-lam)).add (hsat1.const_smul (k2 * m0 ^ 2))
  have h1_deriv : HasFDerivAt
      (fun v : Fin 2 → ℝ ↦
        -lam * v 1 + 2 * kPlus * m0 * v 0 + 2 * k2 * satFactor KM (v 1) * m0 ^ 2 * v 1)
      ((2 * kPlus * m0) • p0 + (2 * k2 * m0 ^ 2 - lam) • p1) 0 := by
    have hf : (fun v : Fin 2 → ℝ ↦
        -lam * v 1 + 2 * kPlus * m0 * v 0 + 2 * k2 * satFactor KM (v 1) * m0 ^ 2 * v 1) =
        (-lam) • ⇑p1 + (2 * kPlus * m0) • ⇑p0 +
          (2 * k2 * m0 ^ 2) • fun v ↦ satFactor KM (v 1) * v 1 := by
      ext v; simp [p0, p1]; ring
    have hc : (-lam) • p1 + (2 * kPlus * m0) • p0 + (2 * k2 * m0 ^ 2) • p1 =
        (2 * kPlus * m0) • p0 + (2 * k2 * m0 ^ 2 - lam) • p1 := by
      ext v; simp [p0, p1]; ring
    exact hc ▸ hf ▸ ((p1.hasFDerivAt.const_smul (-lam)).add
      (p0.hasFDerivAt.const_smul (2 * kPlus * m0))).add (hsat1.const_smul (2 * k2 * m0 ^ 2))
  have hpi :
      HasFDerivAt
        (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦
          if i = 0 then -lam * v 0 + k2 * satFactor KM (v 1) * m0 ^ 2 * v 1
          else -lam * v 1 + 2 * kPlus * m0 * v 0 + 2 * k2 * satFactor KM (v 1) * m0 ^ 2 * v 1)
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then (-lam) • p0 + (k2 * m0 ^ 2) • p1
          else (2 * kPlus * m0) • p0 + (2 * k2 * m0 ^ 2 - lam) • p1) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa using h0_deriv
    · simpa using h1_deriv
  have hlin : ContinuousLinearMap.pi (fun i : Fin 2 ↦
      if i = 0 then (-lam) • p0 + (k2 * m0 ^ 2) • p1
      else (2 * kPlus * m0) • p0 + (2 * k2 * m0 ^ 2 - lam) • p1) =
      ⟨Matrix.mulVecLin (vivoZeroJacobian lam k2 kPlus m0),
        (Matrix.mulVecLin (vivoZeroJacobian lam k2 kPlus m0)).continuous_of_finiteDimensional⟩ := by
    ext v i; fin_cases i <;> simp [p0, p1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact hlin ▸ hpi

/-- Characteristic polynomial factorization and eigenvalue characterization for
`vivoZeroJacobian lam k2 kPlus m0`. -/
theorem vivoMoment_jacobian_eigenvalues {lam k2 kPlus m0 : ℝ}
    (hk2 : 0 ≤ k2) (hm0 : 0 ≤ m0) (hkPlus : 0 ≤ kPlus) (x : ℝ) :
    let J := vivoZeroJacobian lam k2 kPlus m0
    let mu1 := critClearance k2 kPlus m0 - lam
    let mu2 := k2 * m0 ^ 2 - lam - Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus))
    Matrix.det (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J) =
      x ^ 2 - Matrix.trace J * x + Matrix.det J ∧
    (Matrix.det (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J) = 0 ↔ x = mu1 ∨ x = mu2) := by
  intro J mu1 mu2
  have hchar : Matrix.det (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - J) =
      x ^ 2 - Matrix.trace J * x + Matrix.det J := by
    rw [Matrix.det_fin_two, vivoZeroJacobian_trace, vivoZeroJacobian_det]
    simp only [J, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, zero_sub,
      vivoZeroJacobian_apply, ↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide]; ring
  have hsq : Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) ^ 2 =
      k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) := Real.sq_sqrt (by positivity)
  have hfac : x ^ 2 - Matrix.trace J * x + Matrix.det J = (x - mu1) * (x - mu2) := by
    rw [vivoZeroJacobian_trace, vivoZeroJacobian_det]
    dsimp [mu1, mu2]; rw [critClearance_def]
    calc x ^ 2 - (2 * k2 * m0 ^ 2 - 2 * lam) * x +
          (lam ^ 2 - 2 * lam * k2 * m0 ^ 2 - 2 * kPlus * k2 * m0 ^ 3)
        = (x - (k2 * m0 ^ 2 - lam)) ^ 2 - k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) := by ring
      _ = (x - (k2 * m0 ^ 2 - lam)) ^ 2 -
            Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) ^ 2 := by rw [hsq]
      _ = (x - (k2 * m0 ^ 2 + Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) - lam)) *
            (x - (k2 * m0 ^ 2 - lam -
              Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)))) := by ring
  refine ⟨hchar, ?_⟩
  rw [hchar, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit nonzero eigenvectors of `vivoZeroJacobian` for `0 < k2`, `0 < m0`, `0 ≤ kPlus`. -/
theorem vivoMoment_jacobian_eigenvectors {lam k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hm0 : 0 < m0) (hkPlus : 0 ≤ kPlus) :
    let J := vivoZeroJacobian lam k2 kPlus m0
    let mu1 := critClearance k2 kPlus m0 - lam
    let mu2 := k2 * m0 ^ 2 - lam - Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus))
    let v1 : Fin 2 → ℝ := fun i ↦ if i = 0 then k2 * m0 ^ 2 else mu1 + lam
    let v2 : Fin 2 → ℝ := fun i ↦ if i = 0 then k2 * m0 ^ 2 else mu2 + lam
    v1 ≠ 0 ∧ J.mulVec v1 = mu1 • v1 ∧ v2 ≠ 0 ∧ J.mulVec v2 = mu2 • v2 := by
  intro J mu1 mu2 v1 v2
  have hsq : Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) ^ 2 =
      k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) := Real.sq_sqrt (by positivity)
  have hk2m0 : k2 * m0 ^ 2 ≠ 0 := by positivity
  have hv1_ne : v1 ≠ 0 := fun h ↦ hk2m0 (by simpa [v1] using congrFun h 0)
  have hv2_ne : v2 ≠ 0 := fun h ↦ hk2m0 (by simpa [v2] using congrFun h 0)
  have hv1_eq : J.mulVec v1 = mu1 • v1 := by
    ext i; fin_cases i
    · simp [J, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [J, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        vivoZeroJacobian_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Pi.smul_apply, smul_eq_mul]
      dsimp [mu1]; rw [critClearance_def]; nlinarith [hsq]
  have hv2_eq : J.mulVec v2 = mu2 • v2 := by
    ext i; fin_cases i
    · simp [J, v2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp only [J, v2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        vivoZeroJacobian_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Pi.smul_apply, smul_eq_mul]
      dsimp [mu2]; nlinarith [hsq]
  exact ⟨hv1_ne, hv1_eq, hv2_ne, hv2_eq⟩

/-- Stability of the trivial state `(0, 0)` exchanges at `critClearance`: the second eigenvalue
`μ₂` is always negative, and `(μ₁ < 0 ∧ μ₂ < 0)` holds iff `critClearance < lam`. -/
theorem vivoMoment_trivial_stability {lam k2 kPlus m0 : ℝ}
    (hlam : 0 < lam) (hkPlus : 0 ≤ kPlus) (hk2 : 0 ≤ k2) (hm0 : 0 ≤ m0) :
    let mu1 := critClearance k2 kPlus m0 - lam
    let mu2 := k2 * m0 ^ 2 - lam - Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus))
    mu2 < 0 ∧
    ((mu1 < 0 ∧ mu2 < 0) ↔ critClearance k2 kPlus m0 < lam) ∧
    (0 < mu1 ↔ lam < critClearance k2 kPlus m0) := by
  intro mu1 mu2
  have hsq_le : (k2 * m0 ^ 2) ^ 2 ≤ k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) := by
    nlinarith [show 0 ≤ 2 * kPlus * k2 * m0 ^ 3 by positivity]
  have hle_sqrt := Real.le_sqrt_of_sq_le hsq_le
  have hmu2_neg : mu2 < 0 := by dsimp [mu2]; linarith
  refine ⟨hmu2_neg, ⟨fun ⟨h1, _⟩ ↦ by dsimp [mu1] at h1; linarith,
    fun hgt ↦ ⟨by dsimp [mu1]; linarith, hmu2_neg⟩⟩, ?_⟩
  dsimp [mu1]; exact sub_pos

/-! ### Size-Dependent Infinite-Dimensional Steady States and Constant Clearance -/

/-- Convergence of the normalized mass series `(C2)` implies decay of the length profile `(C1)`. -/
theorem steadyCond2_imp_cond1 {kPlus m0 : ℝ} {lam : ℕ → ℝ} :
    SteadyCond2 kPlus m0 lam → SteadyCond1 kPlus m0 lam := by
  intro hC2
  rw [steadyCond2_def] at hC2
  rw [steadyCond1_def, ← Filter.tendsto_add_atTop_iff_nat 2]
  have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, one_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
  have hmul := hinv.mul hC2.tendsto_atTop_zero
  rw [zero_mul] at hmul
  refine hmul.congr fun k ↦ ?_
  have hne : (k : ℝ) + 2 ≠ 0 := by positivity
  push_cast; field_simp [hne]

/-- Exact characterization of positive summable steady states of `\eqref{eq:vivo4}` (with
`kN = 0`) via `(C2)`, `(C3)`, `steadyProfile`, and `steadyMassFactor`. -/
theorem vivo_steady_state_iff {lam : ℕ → ℝ} {kPlus m0 k2 KM : ℝ}
    (hlam : ∀ i ≥ 2, 0 < lam i) (hkPlus : 0 < kPlus) (hm0 : 0 < m0)
    (hk2 : 0 < k2) (hKM : 0 < KM) {p : ℕ → ℝ}
    (hp_nonneg : ∀ i ≥ 2, 0 ≤ p i)
    (hp_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p (k + 2))
    (hM_pos : 0 < aggMass p) :
    ((-lam 2 * p 2 - 2 * kPlus * m0 * p 2 +
        k2 * satFactor KM (aggMass p) * m0 ^ 2 * aggMass p = 0) ∧
      (∀ i ≥ 3, -lam i * p i + 2 * kPlus * m0 * (p (i - 1) - p i) = 0)) ↔
    (SteadyCond2 kPlus m0 lam ∧ SteadyCond3 k2 kPlus m0 lam ∧
      (∀ i ≥ 2, p i = steadyProfile kPlus m0 lam i * p 2) ∧
      p 2 = Real.sqrt (KM * (-lam 2 - 2 * kPlus * m0 +
        k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam)) /
        (steadyMassFactor kPlus m0 lam * Real.sqrt (lam 2 + 2 * kPlus * m0))) := by
  have hlam2 : 0 < lam 2 := hlam 2 (le_refl 2)
  have hden2 : 0 < lam 2 + 2 * kPlus * m0 := by positivity
  constructor
  · rintro ⟨hS2, hSi⟩
    have hprof : ∀ i ≥ 2, p i = steadyProfile kPlus m0 lam i * p 2 := by
      intro i hi
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        rcases eq_or_lt_of_le hi with rfl | hi3
        · simp
        · have hpre_ge2 : 2 ≤ i - 1 := by omega
          have heq := hSi i hi3
          have hden_i : 0 < lam i + 2 * kPlus * m0 := add_pos (hlam i (by omega)) (by positivity)
          have hstep_p : p i = stepFactor kPlus m0 lam i * p (i - 1) := by
            rw [stepFactor_def]; field_simp [hden_i.ne']; linarith
          have hsucc_eq : i - 1 + 1 = i := by omega
          rw [hstep_p, ih (i - 1) (by omega) hpre_ge2, ← hsucc_eq,
            steadyProfile_succ kPlus m0 lam hpre_ge2, hsucc_eq]
          ring
    have hp2_pos : 0 < p 2 := by
      rcases eq_or_lt_of_le (hp_nonneg 2 (le_refl 2)) with hp2_zero | hp2_pos
      · exfalso
        have hM0 : aggMass p = 0 := by
          rw [aggMass_def]
          trans (∑' _ : ℕ, (0 : ℝ))
          · exact tsum_congr fun k ↦ by rw [hprof (k + 2) (by omega), ← hp2_zero]; ring
          · exact tsum_zero
        linarith
      · exact hp2_pos
    have hC2 : SteadyCond2 kPlus m0 lam := by
      rw [steadyCond2_def]
      have hterm : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 lam (k + 2)) =
          fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * p (k + 2)) * (p 2)⁻¹ := by
        ext k; rw [hprof (k + 2) (by omega)]; field_simp [hp2_pos.ne']
      rw [hterm]; exact hp_sum.mul_right (p 2)⁻¹
    have hM_eq : aggMass p = steadyMassFactor kPlus m0 lam * p 2 := by
      rw [aggMass_def, steadyMassFactor_def, aggMass_def, ← tsum_mul_right]
      exact tsum_congr fun k ↦ by rw [hprof (k + 2) (by omega)]; ring
    have hDelta_pos : 0 < steadyMassFactor kPlus m0 lam := by nlinarith
    have hS2' : -(lam 2 + 2 * kPlus * m0) + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam *
        (KM / (KM + (steadyMassFactor kPlus m0 lam * p 2) ^ 2)) = 0 := by
      rw [hM_eq, satFactor_def] at hS2
      exact (mul_eq_zero.mp (by linarith)).resolve_left hp2_pos.ne'
    have hden_sat : 0 < KM + (steadyMassFactor kPlus m0 lam * p 2) ^ 2 := by positivity
    have hnum_sq : (steadyMassFactor kPlus m0 lam * p 2) ^ 2 =
        KM * (-lam 2 - 2 * kPlus * m0 + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam) /
          (lam 2 + 2 * kPlus * m0) := by
      have hcross : (lam 2 + 2 * kPlus * m0) * (KM + (steadyMassFactor kPlus m0 lam * p 2) ^ 2) =
          k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam * KM := by
        field_simp [hden_sat.ne'] at hS2'; linarith
      field_simp [hden2.ne']; linarith
    have hC3 : SteadyCond3 k2 kPlus m0 lam := by
      rw [steadyCond3_def]
      exact (mul_pos_iff_of_pos_left hKM).1 ((div_pos_iff_of_pos_right hden2).1
        (hnum_sq ▸ sq_pos_of_pos (mul_pos hDelta_pos hp2_pos)))
    have hp2_eq : p 2 = Real.sqrt (KM * (-lam 2 - 2 * kPlus * m0 +
        k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam)) /
        (steadyMassFactor kPlus m0 lam * Real.sqrt (lam 2 + 2 * kPlus * m0)) := by
      have hprod_sq :
          (steadyMassFactor kPlus m0 lam * p 2 * Real.sqrt (lam 2 + 2 * kPlus * m0)) ^ 2 =
            KM * (-lam 2 - 2 * kPlus * m0 + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam) := by
        rw [mul_pow, Real.sq_sqrt hden2.le, hnum_sq]; field_simp [hden2.ne']
      have hprod_eq := congrArg Real.sqrt hprod_sq
      rw [Real.sqrt_sq (by positivity)] at hprod_eq
      rw [eq_div_iff (mul_ne_zero hDelta_pos.ne' (Real.sqrt_pos.2 hden2).ne'), ← hprod_eq]; ring
    exact ⟨hC2, hC3, hprof, hp2_eq⟩
  · rintro ⟨hC2, hC3, hprof, hp2_eq⟩
    rw [steadyCond2_def] at hC2
    rw [steadyCond3_def] at hC3
    have hDelta_pos : 0 < steadyMassFactor kPlus m0 lam := by
      rw [steadyMassFactor_def, aggMass_def, hC2.tsum_eq_zero_add]
      have htail_nonneg :
          0 ≤ ∑' k : ℕ, ((k + 1 + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 lam (k + 1 + 2) :=
        tsum_nonneg fun k ↦ mul_nonneg (by positivity)
          (steadyProfile_pos hkPlus hm0 (fun i hi ↦ (hlam i hi).le) (k + 1 + 2)).le
      have h0 : ((0 + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 lam (0 + 2) = 2 := by simp
      linarith
    have hM_eq : aggMass p = steadyMassFactor kPlus m0 lam * p 2 := by
      rw [aggMass_def, steadyMassFactor_def, aggMass_def, ← tsum_mul_right]
      exact tsum_congr fun k ↦ by rw [hprof (k + 2) (by omega)]; ring
    have hp2_sq : p 2 ^ 2 =
        KM * (-lam 2 - 2 * kPlus * m0 + k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam) /
          (steadyMassFactor kPlus m0 lam ^ 2 * (lam 2 + 2 * kPlus * m0)) := by
      rw [hp2_eq, div_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg hKM.le hC3.le), Real.sq_sqrt hden2.le]
    have hsat_den : KM + aggMass p ^ 2 =
        KM * (k2 * m0 ^ 2 * steadyMassFactor kPlus m0 lam) / (lam 2 + 2 * kPlus * m0) := by
      rw [hM_eq, mul_pow, hp2_sq]; field_simp [hDelta_pos.ne', hden2.ne']; ring
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [satFactor_def, hsat_den, hM_eq]
      field_simp [hDelta_pos.ne', hden2.ne', hk2.ne', hm0.ne', hKM.ne']; ring
    · have hpre_ge2 : 2 ≤ i - 1 := by omega
      have hsucc : i - 1 + 1 = i := by omega
      have hden_i : 0 < lam i + 2 * kPlus * m0 := add_pos (hlam i (by omega)) (by positivity)
      rw [hprof i (by omega), hprof (i - 1) hpre_ge2, ← hsucc,
        steadyProfile_succ kPlus m0 lam hpre_ge2, hsucc, stepFactor_def]
      field_simp [hden_i.ne']; ring

private theorem constClearance_steadyProfile {lam0 kPlus m0 : ℝ} (k : ℕ) :
    steadyProfile kPlus m0 (fun _ ↦ lam0) (k + 2) =
      ((2 * kPlus * m0) / (lam0 + 2 * kPlus * m0)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega,
      steadyProfile_succ kPlus m0 (fun _ ↦ lam0) (by omega), ih, stepFactor_def, pow_succ']

private theorem constClearance_hasSum {lam0 kPlus m0 : ℝ}
    (hlam : 0 < lam0) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    HasSum
      (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun _ ↦ lam0) (k + 2))
      ((lam0 + 2 * kPlus * m0) * (2 * lam0 + 2 * kPlus * m0) / lam0 ^ 2) := by
  let r := (2 * kPlus * m0) / (lam0 + 2 * kPlus * m0)
  have hden : 0 < lam0 + 2 * kPlus * m0 := by positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one hden]; linarith
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).add
    ((hasSum_geometric_of_lt_one hr0 hr1).mul_left 2)
  have hfun : (fun k : ℕ ↦ (k : ℝ) * r ^ k + 2 * r ^ k) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun _ ↦ lam0) (k + 2) := by
    ext k; rw [constClearance_steadyProfile]; push_cast; ring
  have h1r : 1 - r = lam0 / (lam0 + 2 * kPlus * m0) := by dsimp [r]; field_simp [hden.ne']; ring
  have hval : r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹ =
      (lam0 + 2 * kPlus * m0) * (2 * lam0 + 2 * kPlus * m0) / lam0 ^ 2 := by
    rw [h1r]; dsimp [r]; field_simp [hden.ne', hlam.ne']; ring
  exact hfun ▸ hval ▸ hsum

/-- Condition `(C2)` holds for every positive constant clearance rate. -/
theorem constClearance_steadyCond2 {lam0 kPlus m0 : ℝ}
    (hlam : 0 < lam0) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    SteadyCond2 kPlus m0 (fun _ ↦ lam0) := by
  rw [steadyCond2_def]; exact (constClearance_hasSum hlam hkPlus hm0).summable

/-- Condition `(C1)` holds for every positive constant clearance rate. -/
theorem constClearance_steadyCond1 {lam0 kPlus m0 : ℝ}
    (hlam : 0 < lam0) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    SteadyCond1 kPlus m0 (fun _ ↦ lam0) :=
  steadyCond2_imp_cond1 (constClearance_steadyCond2 hlam hkPlus hm0)

/-- Closed-form evaluation of `steadyMassFactor` for constant clearance. -/
theorem constClearance_steadyMassFactor {lam0 kPlus m0 : ℝ}
    (hlam : 0 < lam0) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) :
    steadyMassFactor kPlus m0 (fun _ ↦ lam0) =
      (lam0 + 2 * kPlus * m0) * (2 * lam0 + 2 * kPlus * m0) / lam0 ^ 2 := by
  rw [steadyMassFactor_def, aggMass_def]; exact (constClearance_hasSum hlam hkPlus hm0).tsum_eq

/-- For constant clearance, `(C3)` holds if and only if `lam0 < critClearance k2 kPlus m0`. -/
theorem constClearance_steadyCond3_iff {lam0 kPlus m0 k2 : ℝ}
    (hlam : 0 < lam0) (hkPlus : 0 < kPlus) (hm0 : 0 < m0) (hk2 : 0 < k2) :
    SteadyCond3 k2 kPlus m0 (fun _ ↦ lam0) ↔ lam0 < critClearance k2 kPlus m0 := by
  rw [steadyCond3_def, constClearance_steadyMassFactor hlam hkPlus hm0]
  have hfac_eq :
      -lam0 - 2 * kPlus * m0 +
          k2 * m0 ^ 2 * ((lam0 + 2 * kPlus * m0) * (2 * lam0 + 2 * kPlus * m0) / lam0 ^ 2) =
        ((lam0 + 2 * kPlus * m0) / lam0 ^ 2) *
          (-lam0 ^ 2 + 2 * lam0 * k2 * m0 ^ 2 + 2 * kPlus * k2 * m0 ^ 3) := by
    field_simp [hlam.ne']; ring
  have hpref : 0 < (lam0 + 2 * kPlus * m0) / lam0 ^ 2 := by positivity
  rw [hfac_eq, mul_pos_iff_of_pos_left hpref]
  exact critClearance_quad_pos_iff hlam hk2 hm0 hkPlus.le

end Papers.arxiv_2407_03905
