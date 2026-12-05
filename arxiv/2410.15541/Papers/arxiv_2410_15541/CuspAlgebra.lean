module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15541.OrderRigidity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Cusp Mechanism: 6th-Order Bar Equations and Watt Linkage Jet Algebra

Formalization of the algebraic jet equations in Section 4 (*Cusp Mechanism*) of Tomohiro Tachi's
*A Proper Definition of Higher Order Rigidity* (`arXiv:2410.15541`, `v1`,
`high-order-flexibility.tex` lines 244--378):

* Sixth-order bar-length equations `(eq:d1)`--`(eq:d6)` for paths with $s = \Theta(t^2)$
  (`IsS2SixthOrderBarJet`, `thirdOrder_s2_deriv_eqs`, `thirdOrder_s2_iff`).
* Explicit 6th-order flex parameterizations of Watt's mechanism endpoints `p₁, p₂`, coupler
  constraints, midpoints `q, q̄`, and horizontal connecting bar bifurcation equation
  `9 L a³ + (b̄ - b)² = 0` (`watts_left_point_flexes`, `watts_right_point_flexes`,
  `watts_coupler_constraints`, `watts_midpoint_flexes`, `cusp_horizontal_bar_iff`,
  `cusp_horizontal_bar_unit_iff`).
* Counterexample to the missing factor of `3` at `high-order-flexibility.tex` line 377
  (`erratum_cusp_bifurcation_factor_counterexample`).

## Main declarations

* `Papers.arxiv_2410_15541.IsS2SixthOrderBarJet`
* `Papers.arxiv_2410_15541.thirdOrder_s2_deriv_eqs`,
  `Papers.arxiv_2410_15541.thirdOrder_s2_iff`
* `Papers.arxiv_2410_15541.watts_left_point_flexes`,
  `Papers.arxiv_2410_15541.watts_right_point_flexes`,
  `Papers.arxiv_2410_15541.watts_coupler_constraints`,
  `Papers.arxiv_2410_15541.watts_midpoint_flexes`,
  `Papers.arxiv_2410_15541.cusp_horizontal_bar_iff`,
  `Papers.arxiv_2410_15541.cusp_horizontal_bar_unit_iff`
* `Papers.arxiv_2410_15541.erratum_cusp_bifurcation_factor_counterexample`

## Source correspondence

* Section 4 (`high-order-flexibility.tex` lines 244--378):
  - Equations `\label{eq:d1}`--`\label{eq:d6}`: `thirdOrder_s2_deriv_eqs`, `thirdOrder_s2_iff`.
  - Equations (12)--(16) (`p₁`, `p₂`, coupler bar, midpoints `q`, `q̄`, horizontal bar):
    `watts_left_point_flexes`, `watts_right_point_flexes`, `watts_coupler_constraints`,
    `watts_midpoint_flexes`, `cusp_horizontal_bar_iff`, `cusp_horizontal_bar_unit_iff`.

## Formalization Notes

See `README.md#formalization-notes` for line 377 (`\pm 3 \sqrt{-a^3}` vs `\pm \sqrt{-a^3}`,
witnessed by `erratum_cusp_bifurcation_factor_counterexample`) and line 376 (`b̄ ≠ b → a < 0`).
-/

public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter

namespace Papers.arxiv_2410_15541

section ThirdOrderS2Equations

/-- Algebraic `(eq:d1)`--`(eq:d6)` bar-length conditions up to order `6` for a bar difference
jet `ξ : ℕ → EuclideanSpace ℝ (Fin d)` whose first derivative vanishes (`ξ 1 = 0`). -/
@[expose] def IsS2SixthOrderBarJet {d : ℕ} (ξ : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ξ 1 = 0 ∧ ⟪ξ 0, ξ 2⟫_ℝ = 0 ∧ ⟪ξ 0, ξ 3⟫_ℝ = 0 ∧
  ⟪ξ 0, ξ 4⟫_ℝ + 3 * ⟪ξ 2, ξ 2⟫_ℝ = 0 ∧ ⟪ξ 0, ξ 5⟫_ℝ + 10 * ⟪ξ 2, ξ 3⟫_ℝ = 0 ∧
  ⟪ξ 0, ξ 6⟫_ℝ + 15 * ⟪ξ 2, ξ 4⟫_ℝ + 10 * ⟪ξ 3, ξ 3⟫_ℝ = 0

/-- Definitional unfolding of `IsS2SixthOrderBarJet`. -/
theorem isS2SixthOrderBarJet_def {d : ℕ} (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsS2SixthOrderBarJet ξ = (ξ 1 = 0 ∧ ⟪ξ 0, ξ 2⟫_ℝ = 0 ∧ ⟪ξ 0, ξ 3⟫_ℝ = 0 ∧
      ⟪ξ 0, ξ 4⟫_ℝ + 3 * ⟪ξ 2, ξ 2⟫_ℝ = 0 ∧ ⟪ξ 0, ξ 5⟫_ℝ + 10 * ⟪ξ 2, ξ 3⟫_ℝ = 0 ∧
      ⟪ξ 0, ξ 6⟫_ℝ + 15 * ⟪ξ 2, ξ 4⟫_ℝ + 10 * ⟪ξ 3, ξ 3⟫_ℝ = 0) := rfl

/-- Unfolding characterization of `IsS2SixthOrderBarJet`. -/
@[simp, grind =]
theorem isS2SixthOrderBarJet_iff {d : ℕ} {ξ : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsS2SixthOrderBarJet ξ ↔ ξ 1 = 0 ∧ ⟪ξ 0, ξ 2⟫_ℝ = 0 ∧ ⟪ξ 0, ξ 3⟫_ℝ = 0 ∧
      ⟪ξ 0, ξ 4⟫_ℝ + 3 * ⟪ξ 2, ξ 2⟫_ℝ = 0 ∧ ⟪ξ 0, ξ 5⟫_ℝ + 10 * ⟪ξ 2, ξ 3⟫_ℝ = 0 ∧
      ⟪ξ 0, ξ 6⟫_ℝ + 15 * ⟪ξ 2, ξ 4⟫_ℝ + 10 * ⟪ξ 3, ξ 3⟫_ℝ = 0 := Iff.rfl

private lemma edgeSq_deriv_step {V : Type*} [Fintype V] {d : ℕ}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀) (h1 : iteratedDeriv 1 X 0 = 0) (u v : V) {k : ℕ}
    (hk : 1 ≤ k) : iteratedDeriv k (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ∑ a ∈ Finset.range (k + 1), (k.choose a : ℝ) *
        ⟪(if a = 0 then x₀ u - x₀ v else if a = 1 then 0 else
            iteratedDeriv a X 0 u - iteratedDeriv a X 0 v),
          (if k - a = 0 then x₀ u - x₀ v else if k - a = 1 then 0 else
            iteratedDeriv (k - a) X 0 u - iteratedDeriv (k - a) X 0 v)⟫_ℝ := by
  rw [iteratedDeriv_edgeSqElongation_zero hX u v hk]
  have hrep (m : ℕ) : iteratedDeriv m X 0 u - iteratedDeriv m X 0 v = if m = 0 then x₀ u - x₀ v
      else if m = 1 then 0 else iteratedDeriv m X 0 u - iteratedDeriv m X 0 v := by
    rcases m with _ | _ | m <;> simp [h0, h1]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg _ (congrArg₂ (⟪·, ·⟫_ℝ) (hrep a) (hrep (k - a)))

/-- Equations `(eq:d1)`--`(eq:d6)` (`high-order-flexibility.tex`, lines 246--272): closed-form
derivatives `D_e^{(1)}(0)` through `D_e^{(6)}(0)` whenever `X` is smooth with `X 0 = x₀` and
vanishing first derivative `iteratedDeriv 1 X 0 = 0`. -/
theorem thirdOrder_s2_deriv_eqs {V : Type*} [Fintype V] {d : ℕ}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀) (h1 : iteratedDeriv 1 X 0 = 0) (u v : V) :
    iteratedDeriv 1 (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 = 0 ∧
    (1 / 2 : ℝ) * iteratedDeriv 2 (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ⟪x₀ u - x₀ v, iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v⟫_ℝ ∧
    (1 / 2 : ℝ) * iteratedDeriv 3 (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ⟪x₀ u - x₀ v, iteratedDeriv 3 X 0 u - iteratedDeriv 3 X 0 v⟫_ℝ ∧
    (1 / 2 : ℝ) * iteratedDeriv 4 (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ⟪x₀ u - x₀ v, iteratedDeriv 4 X 0 u - iteratedDeriv 4 X 0 v⟫_ℝ +
        3 * ⟪iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v,
          iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v⟫_ℝ ∧
    (1 / 2 : ℝ) * iteratedDeriv 5 (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ⟪x₀ u - x₀ v, iteratedDeriv 5 X 0 u - iteratedDeriv 5 X 0 v⟫_ℝ +
        10 * ⟪iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v,
          iteratedDeriv 3 X 0 u - iteratedDeriv 3 X 0 v⟫_ℝ ∧
    (1 / 2 : ℝ) * iteratedDeriv 6 (fun t ↦ edgeSqElongation x₀ u v (X t)) 0 =
      ⟪x₀ u - x₀ v, iteratedDeriv 6 X 0 u - iteratedDeriv 6 X 0 v⟫_ℝ +
        15 * ⟪iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v,
          iteratedDeriv 4 X 0 u - iteratedDeriv 4 X 0 v⟫_ℝ +
        10 * ⟪iteratedDeriv 3 X 0 u - iteratedDeriv 3 X 0 v,
          iteratedDeriv 3 X 0 u - iteratedDeriv 3 X 0 v⟫_ℝ := by
  have hd (k : ℕ) (hk : 1 ≤ k) := edgeSq_deriv_step hX h0 h1 u v hk
  have hd1 := hd 1 (by omega); have hd2 := hd 2 (by omega); have hd3 := hd 3 (by omega)
  have hd4 := hd 4 (by omega); have hd5 := hd 5 (by omega); have hd6 := hd 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd1 hd2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd3 hd4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hd5 hd6
  norm_num [Nat.choose] at hd1 hd2 hd3 hd4 hd5 hd6
  simp only [← real_inner_self_eq_norm_sq] at hd4 hd6
  refine ⟨by simpa using hd1, by rw [hd2, real_inner_comm (x₀ u - x₀ v)]; ring,
    by rw [hd3, real_inner_comm (x₀ u - x₀ v)]; ring,
    by rw [hd4, real_inner_comm (x₀ u - x₀ v)]; ring,
    by rw [hd5, real_inner_comm (x₀ u - x₀ v),
      real_inner_comm (iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v)]; ring,
    by rw [hd6, real_inner_comm (x₀ u - x₀ v),
      real_inner_comm (iteratedDeriv 2 X 0 u - iteratedDeriv 2 X 0 v)]; ring⟩

private lemma poly_range_isLittleO_eq_zero {n : ℕ} {c : ℕ → ℝ}
    (ho : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), c k * t ^ k) =o[𝓝[>] 0] fun t ↦ t ^ n) :
    ∀ k ≤ n, c k = 0 := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hpow : (fun t : ℝ ↦ t ^ n) =O[𝓝[>] 0] fun t ↦ t ^ k := IsBigO.of_bound 1 (by
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        t ht1 ht0
      rw [Real.norm_of_nonneg (pow_nonneg ht0.le n), Real.norm_of_nonneg (pow_nonneg ht0.le k),
        one_mul]; exact pow_le_pow_of_le_one ht0.le ht1 hk)
    have hok : (fun t : ℝ ↦ ∑ j ∈ Finset.Ico k (n + 1), c j * t ^ j) =o[𝓝[>] 0] fun t ↦ t ^ k := by
      refine (ho.trans_isBigO hpow).congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
      dsimp only; rw [show Finset.range (n + 1) = Finset.range k ∪ Finset.Ico k (n + 1) by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega),
        Finset.sum_eq_zero fun j hj ↦ by
          have hjk := Finset.mem_range.mp hj; rw [ih j hjk (hjk.le.trans hk), zero_mul], zero_add]
    have hdiv : (fun t : ℝ ↦ c k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * t ^ (j - k))
        =o[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      refine ((isBigO_refl (fun t : ℝ ↦ (t ^ k)⁻¹) (𝓝[>] 0)).mul_isLittleO hok).congr' ?_
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            exact inv_mul_cancel₀ (pow_ne_zero k ht.ne'))
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [show Finset.Ico k (n + 1) = insert k (Finset.Ico (k + 1) (n + 1)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp),
        mul_add, ← mul_assoc, mul_comm (t ^ k)⁻¹ (c k), mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k ht.ne'), mul_one, Finset.mul_sum]
      refine congrArg (c k + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [← mul_assoc, mul_comm (t ^ k)⁻¹ (c j), mul_assoc, mul_comm (t ^ k)⁻¹ (t ^ j),
        ← pow_sub₀ t ht.ne' (Nat.le_trans (Nat.le_succ k) (Finset.mem_Ico.mp hj).1)]
    have ht_ck := ((by fun_prop : Continuous fun t : ℝ ↦
      c k + ∑ j ∈ Finset.Ico (k + 1) (n + 1), c j * t ^ (j - k)).continuousAt
      (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Finset.sum_eq_zero (fun j hj ↦ by
      have := (Finset.mem_Ico.mp hj).1; simp [zero_pow (by omega : j - k ≠ 0)]), add_zero] at ht_ck
    exact tendsto_nhds_unique ht_ck ((isLittleO_one_iff ℝ).mp hdiv)

/-- Characterization of third-order flexibility (`s = Θ(t^2)`): along any smooth path `X` with
`X 0 = x₀` and `HasFiniteOrderAt X 2`,
`edgeSqElongation x₀ u v (X t) =o[𝓝[>] 0] (arcLength X t)^3` holds iff `(eq:d1)`--`(eq:d6)`
vanish. -/
theorem thirdOrder_s2_iff {V : Type*} [Fintype V] {d : ℕ}
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) (h0 : X 0 = x₀) (hord : HasFiniteOrderAt X 2) (u v : V) :
    (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] (fun t ↦ (arcLength X t) ^ 3) ↔
      IsS2SixthOrderBarJet (fun k ↦ iteratedDeriv k X 0 u - iteratedDeriv k X 0 v) := by
  have h1 : iteratedDeriv 1 X 0 = 0 := hord.2.1 1 (by simp)
  have hde := thirdOrder_s2_deriv_eqs hX h0 h1 u v
  have harc : (fun t ↦ (arcLength X t) ^ 3) =Θ[𝓝[>] 0] fun t ↦ t ^ 6 := by
    simpa [← pow_mul] using (hord.arcLength_isTheta_pow hX).pow 3
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 0 else
    (Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k (fun s ↦ edgeSqElongation x₀ u v (X s)) 0
  have htay : (fun t ↦ edgeSqElongation x₀ u v (X t) -
      ∑ k ∈ Finset.range 7, c k * t ^ k) =o[𝓝[>] 0] fun t ↦ t ^ 6 := by
    refine ((edgeSqElongation_taylor_isLittleO hX h0 u v 6).mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' (Eventually.of_forall fun t ↦ ?_)
      EventuallyEq.rfl
    dsimp only; rw [show Finset.range 7 = insert 0 (Finset.Icc 1 6) by decide,
      Finset.sum_insert (by simp)]; simp only [c, ↓reduceIte, zero_mul, zero_add]
    refine congrArg (edgeSqElongation x₀ u v (X t) - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [ite_eq_right_iff.mpr (fun _ ↦ by have := (Finset.mem_Icc.mp hk).1; omega),
      iteratedDeriv_edgeSqElongation_zero hX u v (Finset.mem_Icc.mp hk).1]
  have h0uv : iteratedDeriv 0 X 0 u - iteratedDeriv 0 X 0 v = x₀ u - x₀ v := by simp [h0]
  have h1uv : iteratedDeriv 1 X 0 u - iteratedDeriv 1 X 0 v = 0 := by simp [h1]
  constructor
  · intro ho
    have hz := poly_range_isLittleO_eq_zero (((ho.trans_isBigO harc.1).sub htay).congr'
      (Eventually.of_forall fun t ↦ by dsimp only; ring) EventuallyEq.rfl)
    have hdz (k : ℕ) (hk : k ∈ Finset.Icc 1 6) :
        iteratedDeriv k (fun s ↦ edgeSqElongation x₀ u v (X s)) 0 = 0 := by
      have hck := hz k (Finset.mem_Icc.mp hk).2
      simp only [c, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega, ↓reduceIte] at hck
      exact (mul_eq_zero.mp hck).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    rw [isS2SixthOrderBarJet_iff]
    exact ⟨h1uv, by rw [h0uv]; linarith [hde.2.1, hdz 2 (by simp)],
      by rw [h0uv]; linarith [hde.2.2.1, hdz 3 (by simp)],
      by rw [h0uv]; linarith [hde.2.2.2.1, hdz 4 (by simp)],
      by rw [h0uv]; linarith [hde.2.2.2.2.1, hdz 5 (by simp)],
      by rw [h0uv]; linarith [hde.2.2.2.2.2, hdz 6 (by simp)]⟩
  · intro hbar
    rw [isS2SixthOrderBarJet_iff] at hbar; rw [h0uv] at hbar
    rcases hde with ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩; rcases hbar with ⟨_, b2, b3, b4, b5, b6⟩
    have hdz (k : ℕ) (hk : k ∈ Finset.Icc 1 6) :
        iteratedDeriv k (fun s ↦ edgeSqElongation x₀ u v (X s)) 0 = 0 := by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk6⟩; interval_cases k <;> linarith
    have hsum (t : ℝ) : ∑ k ∈ Finset.range 7, c k * t ^ k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      by_cases hk0 : k = 0 <;> [simp [c, hk0];
        (have hk' := Finset.mem_range.mp hk
         simp [c, hk0, hdz k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)])]
    exact (by simpa [hsum] using htay :
      (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ t ^ 6).trans_isBigO harc.2

end ThirdOrderS2Equations

section WattsMechanismAlgebra

private lemma euclid2_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma euclid2_eq_iff (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    x = !₂[a, b] ↔ x 0 = a ∧ x 1 = b :=
  ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1]⟩

private lemma euclid2_mid {x₁ y₁ x₂ y₂ a b : ℝ} (hx : (x₁ + x₂) / 2 = a)
    (hy : (y₁ + y₂) / 2 = b) : (1 / 2 : ℝ) • (!₂[x₁, y₁] + !₂[x₂, y₂]) = !₂[a, b] := by
  ext i; fin_cases i <;> simp [← hx, ← hy]; all_goals ring

private lemma eq_vec2 {x : EuclideanSpace ℝ (Fin 2)} {a₁ a₂ b : ℝ} (h : x = !₂[a₁, b])
    (ha : a₁ = a₂) : x = !₂[a₂, b] := ha ▸ h

private lemma watts_point_flexes_aux {s : ℝ} (hs : s ^ 2 = 1)
    {p : ℕ → EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 = !₂[s, 0]) :
    IsS2SixthOrderBarJet p ↔
      ∃ a b c d e : ℝ, p 1 = !₂[0, 0] ∧ p 2 = !₂[0, a] ∧ p 3 = !₂[0, b] ∧
        p 4 = !₂[-3 * s * a ^ 2, c] ∧ p 5 = !₂[-10 * s * a * b, d] ∧
        p 6 = !₂[-15 * s * a * c - 10 * s * b ^ 2, e] := by
  simp only [isS2SixthOrderBarJet_iff, hp0, euclid2_inner_eq, euclid2_eq_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hp20 : p 2 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs0
    have hp30 : p 3 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hs0
    rw [hp20] at h4; rw [hp20, hp30] at h5 h6
    have mul_s (x r : ℝ) (hx : s * x + r = 0) : x = -s * r := by
      rw [show x = s ^ 2 * x by rw [hs, one_mul], sq, mul_assoc, show s * x = -r by linarith]; ring
    have hp40 : p 4 0 = -s * (3 * (p 2 1 * p 2 1)) := mul_s _ _ (by linarith only [h4])
    have hp50 : p 5 0 = -s * (10 * (p 2 1 * p 3 1)) := mul_s _ _ (by linarith only [h5])
    have hp60 : p 6 0 = -s * (15 * (p 2 1 * p 4 1) + 10 * (p 3 1 * p 3 1)) :=
      mul_s _ _ (by linarith only [h6])
    exact ⟨p 2 1, p 3 1, p 4 1, p 5 1, p 6 1, ⟨by simp [h1], by simp [h1]⟩, ⟨hp20, rfl⟩,
      ⟨hp30, rfl⟩, ⟨by rw [hp40]; ring, rfl⟩, ⟨by rw [hp50]; ring, rfl⟩,
      ⟨by rw [hp60]; ring, rfl⟩⟩
  · rintro ⟨a, b, c, d, e, ⟨h10, h11⟩, ⟨h20, h21⟩, ⟨h30, h31⟩, ⟨h40, h41⟩, ⟨h50, _⟩, ⟨h60, _⟩⟩
    refine ⟨by ext i; fin_cases i <;> simp [h10, h11], by simp [h20], by simp [h30], ?_, ?_, ?_⟩
    · simp only [h40, h20, h21, mul_zero]; linear_combination (-3 * a ^ 2) * hs
    · simp only [h50, h20, h21, h30, h31, mul_zero]; linear_combination (-10 * a * b) * hs
    · simp only [h60, h20, h21, h30, h31, h40, h41, mul_zero]
      linear_combination (-15 * a * c - 10 * b ^ 2) * hs

/-- Sixth-order flex parameterization of point `p₁` rotating around `c₁` with initial radius
direction `p₁^(0) - c₁ = (1, 0)` (correcting the Section 4 order-5 typo from `-10 a₁ b₁^2` to
`-10 a₁ b₁`). -/
theorem watts_left_point_flexes {p₁ : ℕ → EuclideanSpace ℝ (Fin 2)} (hp0 : p₁ 0 = !₂[1, 0]) :
    IsS2SixthOrderBarJet p₁ ↔
      ∃ a₁ b₁ c₁ d₁ e₁ : ℝ,
        p₁ 1 = !₂[0, 0] ∧ p₁ 2 = !₂[0, a₁] ∧ p₁ 3 = !₂[0, b₁] ∧
        p₁ 4 = !₂[-3 * a₁ ^ 2, c₁] ∧ p₁ 5 = !₂[-10 * a₁ * b₁, d₁] ∧
        p₁ 6 = !₂[-15 * a₁ * c₁ - 10 * b₁ ^ 2, e₁] := by
  simpa using watts_point_flexes_aux (s := 1) (by norm_num) hp0

/-- Sixth-order flex parameterization of point `p₂` rotating around `c₂` with initial radius
direction `p₂^(0) - c₂ = (-1, 0)`. -/
theorem watts_right_point_flexes {p₂ : ℕ → EuclideanSpace ℝ (Fin 2)} (hp0 : p₂ 0 = !₂[-1, 0]) :
    IsS2SixthOrderBarJet p₂ ↔
      ∃ a₂ b₂ c₂ d₂ e₂ : ℝ,
        p₂ 1 = !₂[0, 0] ∧ p₂ 2 = !₂[0, a₂] ∧ p₂ 3 = !₂[0, b₂] ∧
        p₂ 4 = !₂[3 * a₂ ^ 2, c₂] ∧ p₂ 5 = !₂[10 * a₂ * b₂, d₂] ∧
        p₂ 6 = !₂[15 * a₂ * c₂ + 10 * b₂ ^ 2, e₂] := by
  simpa [mul_neg, neg_mul, sub_neg_eq_add] using watts_point_flexes_aux (s := -1) (by norm_num) hp0

/-- Coupler bar constraint between `p₁` and `p₂` (`p₂^(0) - p₁^(0) = (1, 1)`):
`a₁ = a₂`, `b₁ = b₂`, `c₁ - c₂ = 6 a₁²`, `d₁ - d₂ = 20 a₁ b₁`,
`e₁ - e₂ = 15 a₁ (c₁ + c₂) + 20 b₁²`. -/
theorem watts_coupler_constraints {p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin 2)}
    {a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ} (hp0 : p₂ 0 - p₁ 0 = !₂[1, 1])
    (hp₁ : p₁ 1 = !₂[0, 0] ∧ p₁ 2 = !₂[0, a₁] ∧ p₁ 3 = !₂[0, b₁] ∧
      p₁ 4 = !₂[-3 * a₁ ^ 2, c₁] ∧ p₁ 5 = !₂[-10 * a₁ * b₁, d₁] ∧
      p₁ 6 = !₂[-15 * a₁ * c₁ - 10 * b₁ ^ 2, e₁])
    (hp₂ : p₂ 1 = !₂[0, 0] ∧ p₂ 2 = !₂[0, a₂] ∧ p₂ 3 = !₂[0, b₂] ∧
      p₂ 4 = !₂[3 * a₂ ^ 2, c₂] ∧ p₂ 5 = !₂[10 * a₂ * b₂, d₂] ∧
      p₂ 6 = !₂[15 * a₂ * c₂ + 10 * b₂ ^ 2, e₂]) :
    IsS2SixthOrderBarJet (fun k ↦ p₂ k - p₁ k) ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ - c₂ = 6 * a₁ ^ 2 ∧
        d₁ - d₂ = 20 * a₁ * b₁ ∧ e₁ - e₂ = 15 * a₁ * (c₁ + c₂) + 20 * b₁ ^ 2 := by
  rcases hp₁ with ⟨h11, h12, h13, h14, h15, h16⟩; rcases hp₂ with ⟨h21, h22, h23, h24, h25, h26⟩
  simp only [isS2SixthOrderBarJet_iff, euclid2_inner_eq, PiLp.sub_apply, hp0, h11, h12, h13, h14,
    h15, h16, h21, h22, h23, h24, h25, h26, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    one_mul, zero_add]
  constructor
  · rintro ⟨-, ha, hb, hc, hd, he⟩
    obtain rfl : a₁ = a₂ := by linarith
    obtain rfl : b₁ = b₂ := by linarith
    exact ⟨rfl, rfl, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, hc, hd, he⟩
    exact ⟨trivial, by ring, by ring, by linarith, by linarith, by linarith⟩

private lemma watts_midpoint_aux (s : ℝ) {p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin 2)}
    (a b c₁ c₂ d₁ d₂ e₁ e₂ : ℝ)
    (hp₁ : p₁ 1 = !₂[0, 0] ∧ p₁ 2 = !₂[0, a] ∧ p₁ 3 = !₂[0, b] ∧
      p₁ 4 = !₂[-3 * s * a ^ 2, c₁] ∧ p₁ 5 = !₂[-10 * s * a * b, d₁] ∧
      p₁ 6 = !₂[-15 * s * a * c₁ - 10 * s * b ^ 2, e₁])
    (hp₂ : p₂ 1 = !₂[0, 0] ∧ p₂ 2 = !₂[0, a] ∧ p₂ 3 = !₂[0, b] ∧
      p₂ 4 = !₂[3 * s * a ^ 2, c₂] ∧ p₂ 5 = !₂[10 * s * a * b, d₂] ∧
      p₂ 6 = !₂[15 * s * a * c₂ + 10 * s * b ^ 2, e₂]) (hc : c₁ - c₂ = 6 * a ^ 2) :
    let q := fun k ↦ (1 / 2 : ℝ) • (p₁ k + p₂ k)
    q 1 = !₂[0, 0] ∧ q 2 = !₂[0, a] ∧ q 3 = !₂[0, b] ∧ q 4 = !₂[0, (c₁ + c₂) / 2] ∧
      q 5 = !₂[0, (d₁ + d₂) / 2] ∧ q 6 = !₂[-45 * s * a ^ 3, (e₁ + e₂) / 2] := by
  rcases hp₁ with ⟨h11, h12, h13, h14, h15, h16⟩; rcases hp₂ with ⟨h21, h22, h23, h24, h25, h26⟩
  dsimp only; simp only [h11, h12, h13, h14, h15, h16, h21, h22, h23, h24, h25, h26]
  exact ⟨euclid2_mid (by ring) (by ring), euclid2_mid (by ring) (by ring),
    euclid2_mid (by ring) (by ring), euclid2_mid (by ring) (by ring),
    euclid2_mid (by ring) (by ring),
    euclid2_mid (by linear_combination (-15 / 2 * s * a) * hc) (by ring)⟩

/-- Midpoint 6th-order flexes for the left Watt's mechanism (`q = (p₁ + p₂)/2`, `x`-order-6
term `-45 a³`) and its mirror-symmetric right Watt's mechanism (`qBar = (pBar₁ + pBar₂)/2`,
`x`-order-6 term `+45 aBar³`). -/
theorem watts_midpoint_flexes
    {p₁ p₂ pBar₁ pBar₂ : ℕ → EuclideanSpace ℝ (Fin 2)}
    {a b c₁ c₂ d₁ d₂ e₁ e₂ aBar bBar cBar₁ cBar₂ dBar₁ dBar₂ eBar₁ eBar₂ : ℝ}
    (hp₁ : p₁ 1 = !₂[0, 0] ∧ p₁ 2 = !₂[0, a] ∧ p₁ 3 = !₂[0, b] ∧
      p₁ 4 = !₂[-3 * a ^ 2, c₁] ∧ p₁ 5 = !₂[-10 * a * b, d₁] ∧
      p₁ 6 = !₂[-15 * a * c₁ - 10 * b ^ 2, e₁])
    (hp₂ : p₂ 1 = !₂[0, 0] ∧ p₂ 2 = !₂[0, a] ∧ p₂ 3 = !₂[0, b] ∧
      p₂ 4 = !₂[3 * a ^ 2, c₂] ∧ p₂ 5 = !₂[10 * a * b, d₂] ∧
      p₂ 6 = !₂[15 * a * c₂ + 10 * b ^ 2, e₂]) (hc : c₁ - c₂ = 6 * a ^ 2)
    (hpBar₁ : pBar₁ 1 = !₂[0, 0] ∧ pBar₁ 2 = !₂[0, aBar] ∧ pBar₁ 3 = !₂[0, bBar] ∧
      pBar₁ 4 = !₂[3 * aBar ^ 2, cBar₁] ∧ pBar₁ 5 = !₂[10 * aBar * bBar, dBar₁] ∧
      pBar₁ 6 = !₂[15 * aBar * cBar₁ + 10 * bBar ^ 2, eBar₁])
    (hpBar₂ : pBar₂ 1 = !₂[0, 0] ∧ pBar₂ 2 = !₂[0, aBar] ∧ pBar₂ 3 = !₂[0, bBar] ∧
      pBar₂ 4 = !₂[-3 * aBar ^ 2, cBar₂] ∧ pBar₂ 5 = !₂[-10 * aBar * bBar, dBar₂] ∧
      pBar₂ 6 = !₂[-15 * aBar * cBar₂ - 10 * bBar ^ 2, eBar₂])
    (hcBar : cBar₁ - cBar₂ = 6 * aBar ^ 2) :
    let q := fun k ↦ (1 / 2 : ℝ) • (p₁ k + p₂ k)
    let qBar := fun k ↦ (1 / 2 : ℝ) • (pBar₁ k + pBar₂ k)
    (q 1 = !₂[0, 0] ∧ q 2 = !₂[0, a] ∧ q 3 = !₂[0, b] ∧ q 4 = !₂[0, (c₁ + c₂) / 2] ∧
      q 5 = !₂[0, (d₁ + d₂) / 2] ∧ q 6 = !₂[-45 * a ^ 3, (e₁ + e₂) / 2]) ∧
    (qBar 1 = !₂[0, 0] ∧ qBar 2 = !₂[0, aBar] ∧ qBar 3 = !₂[0, bBar] ∧
      qBar 4 = !₂[0, (cBar₁ + cBar₂) / 2] ∧ qBar 5 = !₂[0, (dBar₁ + dBar₂) / 2] ∧
      qBar 6 = !₂[45 * aBar ^ 3, (eBar₁ + eBar₂) / 2]) := by
  have hl := watts_midpoint_aux 1 a b c₁ c₂ d₁ d₂ e₁ e₂
    ⟨hp₁.1, hp₁.2.1, hp₁.2.2.1, eq_vec2 hp₁.2.2.2.1 (by ring),
      eq_vec2 hp₁.2.2.2.2.1 (by ring), eq_vec2 hp₁.2.2.2.2.2 (by ring)⟩
    ⟨hp₂.1, hp₂.2.1, hp₂.2.2.1, eq_vec2 hp₂.2.2.2.1 (by ring),
      eq_vec2 hp₂.2.2.2.2.1 (by ring), eq_vec2 hp₂.2.2.2.2.2 (by ring)⟩ hc
  have hr := watts_midpoint_aux (-1) aBar bBar cBar₁ cBar₂ dBar₁ dBar₂ eBar₁ eBar₂
    ⟨hpBar₁.1, hpBar₁.2.1, hpBar₁.2.2.1, eq_vec2 hpBar₁.2.2.2.1 (by ring),
      eq_vec2 hpBar₁.2.2.2.2.1 (by ring), eq_vec2 hpBar₁.2.2.2.2.2 (by ring)⟩
    ⟨hpBar₂.1, hpBar₂.2.1, hpBar₂.2.2.1, eq_vec2 hpBar₂.2.2.2.1 (by ring),
      eq_vec2 hpBar₂.2.2.2.2.1 (by ring), eq_vec2 hpBar₂.2.2.2.2.2 (by ring)⟩ hcBar
  exact ⟨⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, eq_vec2 hl.2.2.2.2.2 (by ring)⟩,
    ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, eq_vec2 hr.2.2.2.2.2 (by ring)⟩⟩

/-- Horizontal connecting bar equation between left and right Watt midpoints `q` and `qBar` with
`q 0 - qBar 0 = !₂[-L, 0]`: `(eq:d4)` forces `a = aBar`, `(eq:d5)` holds automatically, and
`(eq:d6)` is equivalent to `9 * L * a ^ 3 + (bBar - b) ^ 2 = 0`. -/
theorem cusp_horizontal_bar_iff {q qBar : ℕ → EuclideanSpace ℝ (Fin 2)}
    {L a b cmid dmid emid aBar bBar cBarMid dBarMid eBarMid : ℝ}
    (h0 : q 0 - qBar 0 = !₂[-L, 0])
    (hq : q 1 = !₂[0, 0] ∧ q 2 = !₂[0, a] ∧ q 3 = !₂[0, b] ∧
      q 4 = !₂[0, cmid] ∧ q 5 = !₂[0, dmid] ∧ q 6 = !₂[-45 * a ^ 3, emid])
    (hqBar : qBar 1 = !₂[0, 0] ∧ qBar 2 = !₂[0, aBar] ∧ qBar 3 = !₂[0, bBar] ∧
      qBar 4 = !₂[0, cBarMid] ∧ qBar 5 = !₂[0, dBarMid] ∧
      qBar 6 = !₂[45 * aBar ^ 3, eBarMid]) :
    IsS2SixthOrderBarJet (fun k ↦ q k - qBar k) ↔
      a = aBar ∧ 9 * L * a ^ 3 + (bBar - b) ^ 2 = 0 := by
  rcases hq with ⟨h11, h12, h13, h14, h15, h16⟩
  rcases hqBar with ⟨hb11, hb12, hb13, hb14, hb15, hb16⟩
  simp only [isS2SixthOrderBarJet_iff, euclid2_inner_eq, PiLp.sub_apply, h0, h11, h12, h13, h14,
    h15, h16, hb11, hb12, hb13, hb14, hb15, hb16, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨-, -, -, h4, -, h6⟩
    obtain rfl : a = aBar := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, hcubic⟩
    exact ⟨by ext i; fin_cases i <;> simp, by ring, by ring, by ring, by ring, by linarith⟩

/-- Unit-bar specialization (`L = 1`) of the cusp bifurcation equation `9 a³ + (b̄ - b)² = 0`
(`high-order-flexibility.tex` lines 373--377): forces `a ≤ 0`, `b̄ ≠ b → a < 0`, and
`(b̄ - b)² = 9 (-a³)`, i.e., `b̄ - b = ± 3 √(-a³)`. -/
theorem cusp_horizontal_bar_unit_iff {a b bBar : ℝ} :
    (9 * a ^ 3 + (bBar - b) ^ 2 = 0 ↔
      a ≤ 0 ∧ (bBar - b = 3 * Real.sqrt (-a ^ 3) ∨ bBar - b = -3 * Real.sqrt (-a ^ 3))) ∧
    (9 * a ^ 3 + (bBar - b) ^ 2 = 0 → bBar ≠ b → a < 0) := by
  refine ⟨⟨fun h ↦ ?_, fun ⟨ha, hsign⟩ ↦ ?_⟩, fun h hne ↦ ?_⟩
  · have ha : a ≤ 0 := by
      have ha3 : a ^ 3 ≤ 0 := by nlinarith [sq_nonneg (bBar - b)]
      by_contra hgt; push Not at hgt; linarith [pow_pos hgt 3]
    have hsq : (bBar - b) ^ 2 = (3 * Real.sqrt (-a ^ 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg a, ha])]; linarith
    have hpm := sq_eq_sq_iff_eq_or_eq_neg.mp hsq; rw [← neg_mul] at hpm; exact ⟨ha, hpm⟩
  · have hnonneg : 0 ≤ -a ^ 3 := neg_nonneg.mpr (by nlinarith [sq_nonneg a, ha])
    rcases hsign with hsign | hsign <;> [rw [hsign, mul_pow, Real.sq_sqrt hnonneg];
      rw [hsign, show (-3 * Real.sqrt (-a ^ 3)) ^ 2 = 9 * (Real.sqrt (-a ^ 3)) ^ 2 by ring,
        Real.sq_sqrt hnonneg]] <;> ring
  · have hsq : 0 < (bBar - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    by_contra hge; push Not at hge; linarith [pow_nonneg hge 3]

private noncomputable def errP1 : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0] | 2 => !₂[0, -1] | 4 => !₂[-3, 3] | 6 => !₂[45, 0] | _ => 0
private noncomputable def errP2 : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[2, 1] | 2 => !₂[0, -1] | 4 => !₂[3, -3] | 6 => !₂[45, 0] | _ => 0
private noncomputable def errPBar1 : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[2, 0] | 2 => !₂[0, -1] | 3 => !₂[0, 3] | 4 => !₂[3, 3]
  | 5 => !₂[-30, 0] | 6 => !₂[45, 0] | _ => 0
private noncomputable def errPBar2 : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[3, 1] | 2 => !₂[0, -1] | 3 => !₂[0, 3] | 4 => !₂[-3, -3]
  | 5 => !₂[30, 0] | 6 => !₂[-135, 0] | _ => 0

/-- Section 4 compiled-source erratum (`high-order-flexibility.tex` line 377): for `L = 1` and
`a = -1, b = 0, bBar = 3`, the cusp bifurcation equation `9 a³ + (b̄ - b)² = 0` holds (and is
witnessed by genuine `IsS2SixthOrderBarJet` jets for the left and right Watt's linkages), whereas
`b̄ - b = ± √(-a³) = ± 1` gives `9(-1) + 1 = -8 ≠ 0`. -/
theorem erratum_cusp_bifurcation_factor_counterexample :
    9 * (-1 : ℝ) ^ 3 + ((3 : ℝ) - 0) ^ 2 = 0 ∧
    ((3 : ℝ) - 0 ≠ Real.sqrt (-((-1 : ℝ) ^ 3)) ∧
      (3 : ℝ) - 0 ≠ -Real.sqrt (-((-1 : ℝ) ^ 3))) ∧
    9 * (-1 : ℝ) ^ 3 + (Real.sqrt (-((-1 : ℝ) ^ 3)) - 0) ^ 2 ≠ 0 ∧
    ∃ p₁ p₂ q pBar₁ pBar₂ qBar : ℕ → EuclideanSpace ℝ (Fin 2),
      p₁ 0 = !₂[1, 0] ∧ p₂ 0 = !₂[2, 1] ∧ p₂ 0 - p₁ 0 = !₂[1, 1] ∧
      pBar₁ 0 = !₂[2, 0] ∧ pBar₂ 0 = !₂[3, 1] ∧
      q = (fun k ↦ (1 / 2 : ℝ) • (p₁ k + p₂ k)) ∧
      qBar = (fun k ↦ (1 / 2 : ℝ) • (pBar₁ k + pBar₂ k)) ∧
      q 0 - qBar 0 = !₂[-1, 0] ∧
      p₁ 2 1 = -1 ∧ p₁ 3 1 = 0 ∧ pBar₁ 2 1 = -1 ∧ pBar₁ 3 1 = 3 ∧
      IsS2SixthOrderBarJet (fun k ↦ if k = 0 then p₁ 0 - !₂[0, 0] else p₁ k) ∧
      IsS2SixthOrderBarJet (fun k ↦ if k = 0 then p₂ 0 - !₂[3, 1] else p₂ k) ∧
      IsS2SixthOrderBarJet (fun k ↦ p₂ k - p₁ k) ∧
      IsS2SixthOrderBarJet (fun k ↦ q k - qBar k) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  let q : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) • (errP1 k + errP2 k)
  let qBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (1 / 2 : ℝ) • (errPBar1 k + errPBar2 k)
  have hp1_jet : errP1 1 = !₂[0, 0] ∧ errP1 2 = !₂[0, -1] ∧ errP1 3 = !₂[0, 0] ∧
      errP1 4 = !₂[-3 * (-1 : ℝ) ^ 2, 3] ∧ errP1 5 = !₂[-10 * (-1 : ℝ) * 0, 0] ∧
      errP1 6 = !₂[-15 * (-1 : ℝ) * 3 - 10 * (0 : ℝ) ^ 2, 0] := by
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [errP1]; norm_num
  have hp2_jet : errP2 1 = !₂[0, 0] ∧ errP2 2 = !₂[0, -1] ∧ errP2 3 = !₂[0, 0] ∧
      errP2 4 = !₂[3 * (-1 : ℝ) ^ 2, -3] ∧ errP2 5 = !₂[10 * (-1 : ℝ) * 0, 0] ∧
      errP2 6 = !₂[15 * (-1 : ℝ) * (-3) + 10 * (0 : ℝ) ^ 2, 0] := by
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [errP2]; norm_num
  have hq_jet : q 1 = !₂[0, 0] ∧ q 2 = !₂[0, -1] ∧ q 3 = !₂[0, 0] ∧ q 4 = !₂[0, 0] ∧
      q 5 = !₂[0, 0] ∧ q 6 = !₂[-45 * (-1 : ℝ) ^ 3, 0] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [q, errP1, errP2]
    all_goals norm_num
  have hqb_jet : qBar 1 = !₂[0, 0] ∧ qBar 2 = !₂[0, -1] ∧ qBar 3 = !₂[0, 3] ∧
      qBar 4 = !₂[0, 0] ∧ qBar 5 = !₂[0, 0] ∧ qBar 6 = !₂[45 * (-1 : ℝ) ^ 3, 0] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [qBar, errPBar1, errPBar2]; all_goals norm_num
  refine ⟨errP1, errP2, q, errPBar1, errPBar2, qBar, rfl, rfl,
    by ext i; fin_cases i <;> simp [errP1, errP2]; norm_num, rfl, rfl, rfl, rfl,
    by ext i; fin_cases i <;> simp [q, qBar, errP1, errP2, errPBar1, errPBar2]; norm_num,
    rfl, rfl, rfl, rfl,
    (watts_left_point_flexes (by ext i; fin_cases i <;> simp [errP1])).mpr
      ⟨-1, 0, 3, 0, 0, by simpa using hp1_jet⟩,
    (watts_right_point_flexes (by ext i; fin_cases i <;> simp [errP2]; norm_num)).mpr
      ⟨-1, 0, -3, 0, 0, by simpa using hp2_jet⟩,
    (watts_coupler_constraints (by ext i; fin_cases i <;> simp [errP1, errP2]; norm_num)
      hp1_jet hp2_jet).mpr (by norm_num),
    (cusp_horizontal_bar_iff (L := 1)
      (by ext i; fin_cases i <;> simp [q, qBar, errP1, errP2, errPBar1, errPBar2]; norm_num)
      hq_jet hqb_jet).mpr (by norm_num)⟩

end WattsMechanismAlgebra

end Papers.arxiv_2410_15541
