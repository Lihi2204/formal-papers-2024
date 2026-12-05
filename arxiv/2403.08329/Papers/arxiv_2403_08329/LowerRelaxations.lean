module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Adrien Le Franc, Victor
   Magron, "Slow convergence of the moment-SOS hierarchy for an elementary polynomial
   optimization problem", arXiv:2403.08329 (v2), https://arxiv.org/abs/2403.08329, DOI:
   https://doi.org/10.1137/24m1645942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2403_08329.Defs

/-!
# Lower-Order Moment–SOS Relaxations for Arbitrarily Slow Convergence

Complete analysis of the lower-order moment–sum-of-squares (SOS) relaxations ($d \in \{1, 2, 3\}$)
of the parameterized univariate parabolic polynomial optimization problem in `arXiv:2403.08329v2`:

1. **First relaxation ($d = 1$)**:
   - Exactness at $\varepsilon = 0$ (`isExactRelaxation_one_zero`) and at the right endpoint
     $\varepsilon = 1$ (`isExactRelaxation_one_one`).
   - Disproof of the unguarded source claim for $\varepsilon > 0$
     (`not_forall_Ioc_not_isExactRelaxation_one`, `not_forall_pos_not_isExactRelaxation_one`),
     exact primal and dual value formulas `relaxationVal 1 ε = ε - 1` and `momVal 1 ε = ε - 1` for
     $\varepsilon \in [0, 1]$, counterexample to zero duality gap under the literal minus sign in
     Section 2.3 Equation (4) (`sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal`), strict-interior
     non-exactness on $(0, 1)$ (`not_isExactRelaxation_one`), sharp characterization on $[0, 1]$
     (`isExactRelaxation_one_iff_of_mem_Icc`), and exact step threshold `stepThreshold 1 = 1`.
2. **Second relaxation ($d = 2$)**:
   - Exact step threshold `stepThreshold 2 = 1 - Real.sqrt 3 / 2`, combining an explicit reduced
     SOS certificate at $\varepsilon = 1 - \sqrt{3} / 2$ with an algebraic separating-functional
     refutation (`not_mem_reducedExactSet_two_of_lt`) showing
     $\mathcal{M}^\star(S_\varepsilon)_4 = \emptyset$ for all $\varepsilon < 1 - \sqrt{3} / 2$.
3. **Third relaxation ($d = 3$)**:
   - Explicit trigonometric-radical upper bound `thirdOrderUpperBound` on $\varepsilon_3$
     (`stepThreshold_three_le_thirdOrderUpperBound`, `stepThreshold_three_le`), proved via the
     sextic relation $64\eta^6 - 16\eta^4 - 52\eta^2 + 5 = 0$ for
     $\eta = 1 - \mathrm{thirdOrderUpperBound}$ and a rank-one reduced SOS certificate in
     `reducedExactSet 3 thirdOrderUpperBound`.

## Main declarations

- `isExactRelaxation_one_zero`, `isExactRelaxation_one_one`,
  `not_forall_Ioc_not_isExactRelaxation_one`, `not_forall_pos_not_isExactRelaxation_one`,
  `relaxationVal_one_eq`, `momVal_one_eq`, `sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal`,
  `not_isExactRelaxation_one`, `isExactRelaxation_one_iff_of_mem_Icc`, `stepThreshold_one`.
- `not_mem_reducedExactSet_two_of_lt`, `stepThreshold_two`.
- `thirdOrderUpperBound`, `stepThreshold_three_le_thirdOrderUpperBound`, `stepThreshold_three_le`.

## Source correspondence

- `revision_slowuniv3.tex`:
  - Section 2.3, Equation (4) & line 356 ($d = 1$):
    `sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal`.
  - `\label{exact1}` (Section 3.2.1): `isExactRelaxation_one_zero`.
  - Section 3.2.1, second lemma & `\label{eq:varepsilon_d}` ($d = 1$):
    `isExactRelaxation_one_one`, `not_forall_Ioc_not_isExactRelaxation_one`,
    `not_forall_pos_not_isExactRelaxation_one`, `relaxationVal_one_eq`, `momVal_one_eq`,
    `not_isExactRelaxation_one`, `isExactRelaxation_one_iff_of_mem_Icc`, `stepThreshold_one`.
  - `\label{lemma:eps2}` (Section 3.2.2): `not_mem_reducedExactSet_two_of_lt`, `stepThreshold_two`.
  - `\label{lemma:eps3}` (Section 3.2.3): `thirdOrderUpperBound`,
    `stepThreshold_three_le_thirdOrderUpperBound`, `stepThreshold_three_le`.

## Formalization Notes

1. In Section 2.3 (Equation (4), line 337), the primal moment localizing constraint is printed with
   a minus sign as $\ell_y((x - (1 - \varepsilon)x^2)p(x)) \ge 0$, which at $d = 1$ yields primal
   infimum $0 \ne \varepsilon - 1 = \mathrm{sos}_1(\varepsilon)$ for all $\varepsilon \in [0, 1)$
   (`sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal`), falsifying line 356; `momFeasibleSet` uses
   the consistent generator $X + C(1 - \varepsilon)X^2$ (`momVal_one_eq`).
2. In Section 3.2.1 (lines 633–657), the unlabelled second lemma asserts "When $\varepsilon > 0$,
   the first relaxation is never exact", arguing that $v_1(\varepsilon) = \varepsilon - 1 < 0$.
   At $\varepsilon = 1 \in (0, 1]$ this gives $v_1(1) = 0 = v^\star(1)$, so the first relaxation is
   exact at $\varepsilon = 1$ (`isExactRelaxation_one_one`,
   `not_forall_Ioc_not_isExactRelaxation_one`). We prove both the disproof and the sharp repair on
   $\varepsilon \in (0, 1)$ (`not_isExactRelaxation_one`) together with the iff characterization on
   $[0, 1]$ (`isExactRelaxation_one_iff_of_mem_Icc`).
-/

@[expose] public section

namespace Papers.arxiv_2403_08329

open Polynomial Optimization.SumOfSquares

section Helpers

private lemma eq_linear_of_natDegree_le_one {u : ℝ[X]} (hu : u.natDegree ≤ 1) :
    u = C (u.coeff 0) + C (u.coeff 1) * X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma eq_quadratic_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma coeff_quadratic (a b c : ℝ) :
    (C a + C b * X + C c * X ^ 2).coeff 0 = a ∧
      (C a + C b * X + C c * X ^ 2).coeff 1 = b ∧
      (C a + C b * X + C c * X ^ 2).coeff 2 = c := by
  simp [coeff_X]

private lemma coeff_nonneg_and_discriminant_le_of_isUniBoundedSOS_one {p : ℝ[X]}
    (hp : IsUniBoundedSOS 1 p) :
    0 ≤ p.coeff 0 ∧ 0 ≤ p.coeff 2 ∧ p.coeff 1 ^ 2 ≤ 4 * p.coeff 0 * p.coeff 2 := by
  obtain ⟨u, v, hu, hv, rfl⟩ := isUniBoundedSOS_iff_exists_sq_add_sq.mp hp
  set u₀ := u.coeff 0
  set u₁ := u.coeff 1
  set v₀ := v.coeff 0
  set v₁ := v.coeff 1
  have hu_eq : u = C u₀ + C u₁ * X := eq_linear_of_natDegree_le_one hu
  have hv_eq : v = C v₀ + C v₁ * X := eq_linear_of_natDegree_le_one hv
  have hexp : u ^ 2 + v ^ 2 = C (u₀ ^ 2 + v₀ ^ 2) + C (2 * u₀ * u₁ + 2 * v₀ * v₁) * X +
      C (u₁ ^ 2 + v₁ ^ 2) * X ^ 2 := by
    rw [hu_eq, hv_eq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  obtain ⟨hc0, hc1, hc2⟩ :=
    coeff_quadratic (u₀ ^ 2 + v₀ ^ 2) (2 * u₀ * u₁ + 2 * v₀ * v₁) (u₁ ^ 2 + v₁ ^ 2)
  rw [hexp, hc0, hc1, hc2]
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [sq_nonneg (u₀ * v₁ - v₀ * u₁)]

end Helpers

section FirstRelaxation

private lemma rieszFunctional_one_apply (y : Fin 3 → ℝ) (p : ℝ[X]) :
    rieszFunctional 1 y p = p.coeff 0 * y 0 + p.coeff 1 * y 1 + p.coeff 2 * y 2 := by
  rw [rieszFunctional_apply, Fin.sum_univ_three]
  rfl

private lemma mem_sosFeasibleSet_one_sub {ε : ℝ} (hε : ε ≤ 1) :
    ((0 : ℝ[X]), C (1 - ε), (1 : ℝ[X]), ε - 1) ∈ sosFeasibleSet 1 ε := by
  rw [mem_sosFeasibleSet_iff]
  refine ⟨IsIntBoundedSOS.zero 1, IsIntBoundedSOS.const_of_nonneg (by omega) (by linarith),
    IsIntBoundedSOS.one (by omega), ?_⟩
  simp only [map_sub, map_one, zero_add, one_mul]
  ring

private lemma mem_momFeasibleSet_one {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    ![1, ε - 1, 1] ∈ momFeasibleSet 1 ε := by
  set y : Fin 3 → ℝ := ![1, ε - 1, 1]
  rw [mem_momFeasibleSet_iff]
  refine ⟨?_, ?_, ?_, by simp [y]⟩
  · intro p hp
    obtain ⟨hc0, hc2, hdisc⟩ :=
      coeff_nonneg_and_discriminant_le_of_isUniBoundedSOS_one ((isIntBoundedSOS_natCast 1 p).mp hp)
    rw [rieszFunctional_one_apply]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one]
    have hsum_sq : p.coeff 1 ^ 2 ≤ (p.coeff 0 + p.coeff 2) ^ 2 := by
      nlinarith [sq_nonneg (p.coeff 0 - p.coeff 2)]
    have habs : -(p.coeff 0 + p.coeff 2) ≤ p.coeff 1 ∧ p.coeff 1 ≤ p.coeff 0 + p.coeff 2 :=
      ⟨by nlinarith, by nlinarith⟩
    nlinarith [hε.1, hε.2]
  · intro p hp
    obtain ⟨c, _, rfl⟩ := isUniBoundedSOS_zero_iff.mp
      ((isIntBoundedSOS_sub_one_of_pos le_rfl).mp hp)
    have hEq : (1 - X ^ 2) * C c = C c + C 0 * X + C (-c) * X ^ 2 := by
      simp only [map_zero, map_neg]; ring
    obtain ⟨h0, h1, h2⟩ := coeff_quadratic c 0 (-c)
    rw [hEq, rieszFunctional_one_apply, h0, h1, h2]
    simp [y]
  · intro p hp
    obtain ⟨c, _, rfl⟩ := isUniBoundedSOS_zero_iff.mp
      ((isIntBoundedSOS_sub_one_of_pos le_rfl).mp hp)
    have hEq : (X + C (1 - ε) * X ^ 2) * C c = C 0 + C c * X + C ((1 - ε) * c) * X ^ 2 := by
      simp only [map_zero, map_mul]; ring
    obtain ⟨h0, h1, h2⟩ := coeff_quadratic 0 c ((1 - ε) * c)
    rw [hEq, rieszFunctional_one_apply, h0, h1, h2]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linarith

/-- At $\varepsilon = 0$, the first-order moment–SOS relaxation is exact:
$v_1(0) = v^\star(0) = -1$. -/
theorem isExactRelaxation_one_zero : IsExactRelaxation 1 0 := by
  refine isExactRelaxation_of_mem_sosFeasibleSet le_rfl (q := 0) (r := 1) (s := 1) ?_
  rw [univOptVal_zero, mem_sosFeasibleSet_iff]
  refine ⟨IsIntBoundedSOS.zero 1, IsIntBoundedSOS.one (by omega),
    IsIntBoundedSOS.one (by omega), ?_⟩
  simp only [map_neg, map_one, sub_zero, zero_add, one_mul]
  ring

/-- At $\varepsilon = 1$, the first-order moment–SOS relaxation is exact:
$v_1(1) = v^\star(1) = 0$. -/
theorem isExactRelaxation_one_one : IsExactRelaxation 1 1 := by
  refine isExactRelaxation_of_mem_sosFeasibleSet le_rfl (q := 0) (r := 0) (s := 1) ?_
  rw [univOptVal_eq_zero zero_lt_one, mem_sosFeasibleSet_iff]
  refine ⟨IsIntBoundedSOS.zero 1, IsIntBoundedSOS.zero _, IsIntBoundedSOS.one (by omega), ?_⟩
  simp

/-- Disproof of the unguarded claim that the first-order relaxation is never exact on
$\varepsilon \in (0, 1]$. -/
theorem not_forall_Ioc_not_isExactRelaxation_one :
    ¬ ∀ ε ∈ Set.Ioc 0 1, ¬ IsExactRelaxation 1 ε :=
  fun h ↦ h 1 ⟨zero_lt_one, le_rfl⟩ isExactRelaxation_one_one

/-- Disproof of the unguarded claim that the first-order relaxation is never exact for
$\varepsilon > 0$. -/
theorem not_forall_pos_not_isExactRelaxation_one :
    ¬ ∀ ε : ℝ, 0 < ε → ¬ IsExactRelaxation 1 ε :=
  fun h ↦ h 1 zero_lt_one isExactRelaxation_one_one

/-- For every $\varepsilon \in [0, 1]$, the first-order SOS relaxation value is
$v_1(\varepsilon) = \varepsilon - 1$. -/
theorem relaxationVal_one_eq {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) : relaxationVal 1 ε = ε - 1 := by
  rw [relaxationVal_def]
  have hlb : ε - 1 ≤ sosVal 1 ε :=
    sosVal_def 1 ε ▸ le_csSup (bddAbove_sosFeasibleSet le_rfl ε)
      ⟨(0, C (1 - ε), 1, ε - 1), mem_sosFeasibleSet_one_sub hε.2, rfl⟩
  have hub : momVal 1 ε ≤ ε - 1 := by
    rw [momVal_def]
    refine (csInf_le (bddBelow_momFeasibleSet le_rfl ε)
      ⟨![1, ε - 1, 1], mem_momFeasibleSet_one hε, rfl⟩).trans_eq ?_
    dsimp only
    rw [rieszFunctional_one_apply]
    simp [coeff_X]
  exact le_antisymm ((sosVal_le_momVal le_rfl ε).trans hub) hlb

/-- For every $\varepsilon \in [0, 1]$, the first-order primal moment relaxation value is
$\mathrm{mom}_1(\varepsilon) = \varepsilon - 1$. -/
theorem momVal_one_eq {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) : momVal 1 ε = ε - 1 := by
  have hlb : ε - 1 ≤ momVal 1 ε := by
    have hsos : sosVal 1 ε = ε - 1 := relaxationVal_def 1 ε ▸ relaxationVal_one_eq hε
    exact hsos ▸ sosVal_le_momVal le_rfl ε
  have hub : momVal 1 ε ≤ ε - 1 := by
    rw [momVal_def]
    refine (csInf_le (bddBelow_momFeasibleSet le_rfl ε)
      ⟨![1, ε - 1, 1], mem_momFeasibleSet_one hε, rfl⟩).trans_eq ?_
    dsimp only
    rw [rieszFunctional_one_apply]
    simp [coeff_X]
  exact le_antisymm hub hlb

/-- **Counterexample to zero duality gap under the literal minus sign in Equation (4)**: at $d = 1$
and $\varepsilon \in [0, 1)$, replacing $X + C(1 - \varepsilon)X^2$ by the literal printed
localizing polynomial $X - C(1 - \varepsilon)X^2$ makes $y = (1, 0, 0)$ feasible and forces
$\ell_y(X) \ge 0$ for every feasible $y$, so the literal primal infimum is
$0 \ne \varepsilon - 1 = \mathrm{sos}_1(\varepsilon)$. -/
theorem sInf_literal_minus_mom_one_eq_zero_and_ne_sosVal {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) :
    let M_lit : Set (Fin 3 → ℝ) :=
      {y | (∀ p, IsIntBoundedSOS 1 p → 0 ≤ rieszFunctional 1 y p) ∧
        (∀ p, IsIntBoundedSOS ((1 : ℤ) - 1) p → 0 ≤ rieszFunctional 1 y ((1 - X ^ 2) * p)) ∧
        (∀ p, IsIntBoundedSOS ((1 : ℤ) - 1) p →
          0 ≤ rieszFunctional 1 y ((X - C (1 - ε) * X ^ 2) * p)) ∧
        rieszFunctional 1 y 1 = 1}
    ![1, 0, 0] ∈ M_lit ∧
      sInf ((fun y ↦ rieszFunctional 1 y X) '' M_lit) = 0 ∧
      sInf ((fun y ↦ rieszFunctional 1 y X) '' M_lit) ≠ sosVal 1 ε := by
  intro M_lit
  have hmem : (![1, 0, 0] : Fin 3 → ℝ) ∈ M_lit := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hc0, _, _⟩ := coeff_nonneg_and_discriminant_le_of_isUniBoundedSOS_one
        ((isIntBoundedSOS_natCast 1 p).mp hp)
      rw [rieszFunctional_one_apply]
      simpa using hc0
    · intro p hp
      obtain ⟨c, hc, rfl⟩ := isUniBoundedSOS_zero_iff.mp
        ((isIntBoundedSOS_sub_one_of_pos le_rfl).mp hp)
      have hEq : (1 - X ^ 2) * C c = C c + C 0 * X + C (-c) * X ^ 2 := by
        simp only [map_zero, map_neg]; ring
      obtain ⟨h0, h1, h2⟩ := coeff_quadratic c 0 (-c)
      rw [hEq, rieszFunctional_one_apply, h0, h1, h2]
      simpa using hc
    · intro p hp
      obtain ⟨c, _, rfl⟩ := isUniBoundedSOS_zero_iff.mp
        ((isIntBoundedSOS_sub_one_of_pos le_rfl).mp hp)
      have hEq : (X - C (1 - ε) * X ^ 2) * C c = C 0 + C c * X + C (-(1 - ε) * c) * X ^ 2 := by
        simp only [map_zero, map_neg, map_mul]; ring
      obtain ⟨h0, h1, h2⟩ := coeff_quadratic 0 c (-(1 - ε) * c)
      rw [hEq, rieszFunctional_one_apply, h0, h1, h2]
      simp
    · rw [rieszFunctional_one_apply]
      simp
  have hnonneg : ∀ y ∈ M_lit, 0 ≤ rieszFunctional 1 y X := by
    rintro y ⟨hy_sos, _, hy_loc, _⟩
    have hy2 : 0 ≤ y 2 := by
      have hX2_sos : IsIntBoundedSOS 1 (X ^ 2 : ℝ[X]) :=
        (isIntBoundedSOS_natCast 1 _).mpr (IsUniBoundedSOS.sq (by compute_degree))
      have h := hy_sos (X ^ 2) hX2_sos
      have hEq : (X ^ 2 : ℝ[X]) = C 0 + C 0 * X + C 1 * X ^ 2 := by simp
      obtain ⟨h0, h1, h2⟩ := coeff_quadratic 0 0 1
      rw [hEq, rieszFunctional_one_apply, h0, h1, h2] at h
      linarith
    have hy_diff : 0 ≤ y 1 - (1 - ε) * y 2 := by
      have h := hy_loc 1 (IsIntBoundedSOS.one (by omega))
      have hEq : (X - C (1 - ε) * X ^ 2) * (1 : ℝ[X]) =
          C 0 + C 1 * X + C (-(1 - ε)) * X ^ 2 := by
        simp only [map_zero, map_one, map_neg]; ring
      obtain ⟨h0, h1, h2⟩ := coeff_quadratic 0 1 (-(1 - ε))
      rw [hEq, rieszFunctional_one_apply, h0, h1, h2] at h
      linarith
    have hX : rieszFunctional 1 y X = y 1 := by
      rw [rieszFunctional_one_apply]
      simp [coeff_X]
    rw [hX]
    nlinarith [hε.2]
  have hsInf : sInf ((fun y ↦ rieszFunctional 1 y X) '' M_lit) = 0 := by
    have hb : BddBelow ((fun y ↦ rieszFunctional 1 y X) '' M_lit) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hnonneg y hy
    have hub : sInf ((fun y ↦ rieszFunctional 1 y X) '' M_lit) ≤ 0 := by
      refine (csInf_le hb ⟨![1, 0, 0], hmem, rfl⟩).trans_eq ?_
      dsimp only
      rw [rieszFunctional_one_apply]
      simp [coeff_X]
    have hlb : 0 ≤ sInf ((fun y ↦ rieszFunctional 1 y X) '' M_lit) := by
      refine le_csInf ⟨_, ⟨![1, 0, 0], hmem, rfl⟩⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hnonneg y hy
    exact le_antisymm hub hlb
  have hsos : sosVal 1 ε = ε - 1 :=
    relaxationVal_def 1 ε ▸ relaxationVal_one_eq ⟨hε.1, hε.2.le⟩
  exact ⟨hmem, hsInf, by rw [hsInf, hsos]; linarith [hε.2]⟩

/-- For every $\varepsilon \in (0, 1)$, the first-order moment–SOS relaxation is not exact. -/
theorem not_isExactRelaxation_one {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : ¬ IsExactRelaxation 1 ε := by
  rw [isExactRelaxation_iff, relaxationVal_one_eq ⟨hε.1.le, hε.2.le⟩, univOptVal_eq_zero hε.1]
  linarith [hε.2]

/-- On $\varepsilon \in [0, 1]$, the first-order moment–SOS relaxation is exact if and only if
$\varepsilon = 0$ or $\varepsilon = 1$. -/
theorem isExactRelaxation_one_iff_of_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    IsExactRelaxation 1 ε ↔ ε = 0 ∨ ε = 1 := by
  refine ⟨fun hex ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hε.1 with rfl | hpos
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hε.2 with rfl | hlt
      · exact Or.inr rfl
      · exact (not_isExactRelaxation_one ⟨hpos, hlt⟩ hex).elim
  · rintro (rfl | rfl)
    · exact isExactRelaxation_one_zero
    · exact isExactRelaxation_one_one

/-- The exactness step threshold of the first-order relaxation is $\varepsilon_1 = 1$. -/
theorem stepThreshold_one : stepThreshold 1 = 1 := by
  refine le_antisymm (stepThreshold_le_one le_rfl) ?_
  rw [stepThreshold_def]
  refine le_csInf ((stepFeasibleSet_nonempty le_rfl).image _) ?_
  rintro _ ⟨⟨ε, q, r, s⟩, hstep, rfl⟩
  obtain ⟨hε, ⟨⟨qTilde, rTilde, s'⟩, hred⟩⟩ :=
    (exists_mem_stepFeasibleSet_iff_reducedExactSet_nonempty le_rfl).mp ⟨q, r, s, hstep⟩
  obtain ⟨hpos, _⟩ := pos_and_eval_zero_eq_one_of_mem_reducedExactSet hred
  have hex : IsExactRelaxation 1 ε :=
    isExactRelaxation_of_mem_sosFeasibleSet le_rfl (mem_sosFeasibleSet_of_mem_reducedExactSet hred)
  rcases (isExactRelaxation_one_iff_of_mem_Icc hε).mp hex with rfl | rfl
  · exact (lt_irrefl 0 hpos).elim
  · exact le_rfl

end FirstRelaxation

section SecondRelaxation

private lemma reduced_two_expand (η q₀ q₁ q₂ r₀ s₁ s₂ : ℝ) :
    (C q₀ + C q₁ * X + C q₂ * X ^ 2) * X ^ 2 + C r₀ * X ^ 2 * (1 - X ^ 2) +
        (1 + C s₁ * X + C s₂ * X ^ 2) * (X + C η * X ^ 2) =
      X + C (q₀ + r₀ + s₁ + η) * X ^ 2 + C (q₁ + η * s₁ + s₂) * X ^ 3 +
        C (q₂ - r₀ + η * s₂) * X ^ 4 := by
  simp only [map_add, map_sub, map_mul]
  ring

private lemma coeff_quartic_X_add (c₂ c₃ c₄ : ℝ) :
    (X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4).coeff 2 = c₂ ∧
      (X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4).coeff 3 = c₃ ∧
      (X + C c₂ * X ^ 2 + C c₃ * X ^ 3 + C c₄ * X ^ 4).coeff 4 = c₄ := by
  simp [coeff_X]

private lemma reducedExactSet_two_mem_at_threshold :
    ((0 : ℝ[X]), C (3 * Real.sqrt 3 / 2), (1 - C (Real.sqrt 3) * X) ^ 2) ∈
      reducedExactSet 2 (1 - Real.sqrt 3 / 2) := by
  have hsqrt3_lt_two : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 - Real.sqrt 3 / 2 := by linarith
  rw [mem_reducedExactSet_iff, univOptVal_eq_zero hpos, map_zero, sub_zero]
  refine ⟨IsIntBoundedSOS.zero _, IsIntBoundedSOS.const_of_nonneg (by omega) (by positivity),
    (isIntBoundedSOS_sub_one_of_pos (by omega)).mpr
      (IsUniBoundedSOS.sq (by compute_degree)), ?_⟩
  set s3 : ℝ := Real.sqrt 3
  have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ[X]) = C 0 + C 0 * X + C 0 * X ^ 2 := by simp
  have hs_sq : (1 - C s3 * X) ^ 2 = 1 + C (-2 * s3) * X + C (s3 ^ 2) * X ^ 2 := by
    simp only [map_neg, map_mul, map_ofNat, map_pow]
    ring
  rw [h0, hs_sq, show 1 - (1 - s3 / 2) = s3 / 2 by ring, reduced_two_expand]
  have hc2 : 0 + 3 * s3 / 2 + -2 * s3 + s3 / 2 = 0 := by ring
  have hc3 : 0 + s3 / 2 * (-2 * s3) + s3 ^ 2 = 0 := by ring
  have hc4 : 0 - 3 * s3 / 2 + s3 / 2 * s3 ^ 2 = 0 := by linear_combination (s3 / 2) * hs3
  rw [hc2, hc3, hc4]
  simp

private lemma second_order_system_infeasible {η q₀ q₁ q₂ r₀ s₁ s₂ : ℝ}
    (hη_gt : Real.sqrt 3 / 2 < η) (hη_lt : η < 1)
    (hq0 : 0 ≤ q₀) (hq2 : 0 ≤ q₂) (hq_disc : q₁ ^ 2 ≤ 4 * q₀ * q₂)
    (hs_disc : s₁ ^ 2 ≤ 4 * s₂)
    (heq2 : q₀ + r₀ + s₁ + η = 0) (heq3 : q₁ + η * s₁ + s₂ = 0)
    (heq4 : q₂ - r₀ + η * s₂ = 0) : False := by
  have hsqrt3_gt_one : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hη_pos : 0 < η := by linarith
  have h4η2 : 0 < 4 * η ^ 2 - 3 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 < η ^ 2 := sq_lt_sq' (by linarith) hη_gt
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  let v₂ : ℝ := η * (1 + 2 * η) / (2 * (η + 1))
  let v₃ : ℝ := 1 - v₂
  have hden : 0 < 2 * (η + 1) := by linarith
  have hv₃_pos : 0 < v₃ := by
    have hv₃_eq : v₃ = (2 * (1 - η ^ 2) + η) / (2 * (η + 1)) := by
      dsimp only [v₃, v₂]; field_simp; ring
    rw [hv₃_eq]
    exact div_pos (by nlinarith) hden
  have hv₂_sub_v₃ : 0 < v₂ - v₃ := by
    have hdiff : v₂ - v₃ = (2 * η ^ 2 - 1) / (η + 1) := by
      dsimp only [v₃, v₂]; field_simp; ring
    rw [hdiff]
    exact div_pos (by linarith) (by linarith)
  have hq1_le : q₁ ≤ q₀ + q₂ := by
    by_contra hlt
    push Not at hlt
    have hprod_nonneg : 0 ≤ (q₀ + q₂ - q₁) * (q₀ + q₂ + q₁) := by
      have hid : (q₀ + q₂ - q₁) * (q₀ + q₂ + q₁) = (q₀ - q₂) ^ 2 + (4 * q₀ * q₂ - q₁ ^ 2) := by
        ring
      rw [hid]
      linarith [sq_nonneg (q₀ - q₂)]
    have hprod_neg : (q₀ + q₂ - q₁) * (q₀ + q₂ + q₁) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have hq_nonneg : 0 ≤ v₂ * (q₀ + q₂) - v₃ * q₁ := by
    have hid : v₂ * (q₀ + q₂) - v₃ * q₁ =
        (v₂ - v₃) * (q₀ + q₂) + v₃ * (q₀ + q₂ - q₁) := by ring
    rw [hid]
    exact add_nonneg (mul_nonneg hv₂_sub_v₃.le (by linarith))
      (mul_nonneg hv₃_pos.le (by linarith))
  let A : ℝ := η * v₂
  let B : ℝ := v₂ - η * v₃
  let C_val : ℝ := η * v₂ - v₃
  have hC_pos : 0 < C_val := by
    have hC_eq : C_val = (2 * η ^ 2 + η - 2) / 2 := by
      dsimp only [C_val, v₃, v₂]; field_simp; ring
    rw [hC_eq]
    linarith
  have hAC_sub_B2 : 0 < A * C_val - B ^ 2 := by
    have hdet : A * C_val - B ^ 2 = η ^ 2 * (4 * η ^ 2 - 3) / (4 * (η + 1)) := by
      dsimp only [A, B, C_val, v₃, v₂]; field_simp; ring
    rw [hdet]
    exact div_pos (mul_pos (sq_pos_of_pos hη_pos) h4η2) (by linarith)
  have hs_pos : 0 < A + B * s₁ + C_val * s₂ := by
    have hquad : 0 < 4 * C_val * (A + B * s₁ + C_val * s₂) := by
      have hid : 4 * C_val * (A + B * s₁ + C_val * s₂) =
          (C_val * s₁ + 2 * B) ^ 2 + 4 * (A * C_val - B ^ 2) +
            C_val ^ 2 * (4 * s₂ - s₁ ^ 2) := by ring
      rw [hid]
      linarith [sq_nonneg (C_val * s₁ + 2 * B),
        mul_nonneg (sq_nonneg C_val) (show 0 ≤ 4 * s₂ - s₁ ^ 2 by linarith)]
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < 4 * C_val)).mp hquad
  have hcomb : 0 = (v₂ * (q₀ + q₂) - v₃ * q₁) + (A + B * s₁ + C_val * s₂) := by
    dsimp only [A, B, C_val]
    linear_combination -v₂ * heq2 + v₃ * heq3 - v₂ * heq4
  linarith

/-- For every $\varepsilon < 1 - \sqrt{3} / 2$, the second-order reduced exact SOS certificate set
$\mathcal{M}^\star(S_\varepsilon)_4$ is empty. -/
theorem not_mem_reducedExactSet_two_of_lt {ε : ℝ} (hε : ε < 1 - Real.sqrt 3 / 2) :
    reducedExactSet 2 ε = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨qTilde, rTilde, s'⟩ hmem
  obtain ⟨hε_pos, hs0⟩ := pos_and_eval_zero_eq_one_of_mem_reducedExactSet hmem
  rcases mem_reducedExactSet_iff.mp hmem with ⟨hq, hr, hs, hEq⟩
  rw [univOptVal_eq_zero hε_pos, map_zero, sub_zero] at hEq
  have hq_sos : IsUniBoundedSOS 1 qTilde := (isIntBoundedSOS_sub_one_of_pos (by omega)).mp hq
  have hr_sos : IsUniBoundedSOS 0 rTilde := (isIntBoundedSOS_sub_two_of_two_le (by omega)).mp hr
  have hs_sos : IsUniBoundedSOS 1 s' := (isIntBoundedSOS_sub_one_of_pos (by omega)).mp hs
  obtain ⟨hq0, hq2, hq_disc⟩ := coeff_nonneg_and_discriminant_le_of_isUniBoundedSOS_one hq_sos
  obtain ⟨r₀, _, hr_eq⟩ := isUniBoundedSOS_zero_iff.mp hr_sos
  obtain ⟨_, _, hs_disc⟩ := coeff_nonneg_and_discriminant_le_of_isUniBoundedSOS_one hs_sos
  have hs_c0 : s'.coeff 0 = 1 := by rwa [coeff_zero_eq_eval_zero]
  rw [hs_c0, mul_one] at hs_disc
  set q₀ := qTilde.coeff 0
  set q₁ := qTilde.coeff 1
  set q₂ := qTilde.coeff 2
  set s₁ := s'.coeff 1
  set s₂ := s'.coeff 2
  set η : ℝ := 1 - ε
  have hq_eq : qTilde = C q₀ + C q₁ * X + C q₂ * X ^ 2 :=
    eq_quadratic_of_natDegree_le_two hq_sos.natDegree_le
  have hs_eq : s' = 1 + C s₁ * X + C s₂ * X ^ 2 := by
    have hq2' := eq_quadratic_of_natDegree_le_two hs_sos.natDegree_le
    rwa [hs_c0, map_one] at hq2'
  rw [hq_eq, hr_eq, hs_eq, reduced_two_expand] at hEq
  obtain ⟨hc2, hc3, hc4⟩ :=
    coeff_quartic_X_add (q₀ + r₀ + s₁ + η) (q₁ + η * s₁ + s₂) (q₂ - r₀ + η * s₂)
  have heq2 : q₀ + r₀ + s₁ + η = 0 := by
    have h := congr_arg (fun p : ℝ[X] ↦ p.coeff 2) hEq
    rw [hc2] at h; simpa [coeff_X] using h.symm
  have heq3 : q₁ + η * s₁ + s₂ = 0 := by
    have h := congr_arg (fun p : ℝ[X] ↦ p.coeff 3) hEq
    rw [hc3] at h; simpa [coeff_X] using h.symm
  have heq4 : q₂ - r₀ + η * s₂ = 0 := by
    have h := congr_arg (fun p : ℝ[X] ↦ p.coeff 4) hEq
    rw [hc4] at h; simpa [coeff_X] using h.symm
  exact second_order_system_infeasible (by linarith) (by linarith) hq0 hq2 hq_disc hs_disc
    heq2 heq3 heq4

/-- The exactness step threshold of the second-order relaxation is
$\varepsilon_2 = 1 - \sqrt{3} / 2$. -/
theorem stepThreshold_two : stepThreshold 2 = 1 - Real.sqrt 3 / 2 := by
  refine le_antisymm
    (stepThreshold_le_of_reducedExactSet_nonempty ⟨_, reducedExactSet_two_mem_at_threshold⟩) ?_
  rw [stepThreshold_def]
  refine le_csInf ((stepFeasibleSet_nonempty (by omega)).image _) ?_
  rintro _ ⟨⟨ε, q, r, s⟩, hstep, rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨_, hnonempty⟩ :=
    (exists_mem_stepFeasibleSet_iff_reducedExactSet_nonempty (by omega)).mp ⟨q, r, s, hstep⟩
  rw [not_mem_reducedExactSet_two_of_lt hlt] at hnonempty
  exact Set.not_nonempty_empty hnonempty

end SecondRelaxation

section ThirdRelaxation

/-- Explicit trigonometric-radical upper bound
$1 - \frac{1}{6}\sqrt{3 + 12\sqrt{10}\sin\bigl(\frac{1}{3}\arctan(3\sqrt{111})
+ \frac{\pi}{6}\bigr)}$
on the third-order exactness step threshold $\varepsilon_3$. -/
noncomputable def thirdOrderUpperBound : ℝ :=
  1 - Real.sqrt (3 + 12 * Real.sqrt 10 *
    Real.sin (Real.arctan (3 * Real.sqrt 111) / 3 + Real.pi / 6)) / 6

lemma thirdOrderUpperBound_def : thirdOrderUpperBound =
    1 - Real.sqrt (3 + 12 * Real.sqrt 10 *
      Real.sin (Real.arctan (3 * Real.sqrt 111) / 3 + Real.pi / 6)) / 6 := rfl

private lemma sin_three_mul_eq (θ : ℝ) :
    Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
  have h3 : 3 * θ = (θ + θ) + θ := by ring
  rw [h3, Real.sin_add, Real.sin_add, Real.cos_add]
  linear_combination (3 * Real.sin θ) * Real.sin_sq_add_cos_sq θ

private lemma eta_bounds_and_sextic :
    let θ := Real.arctan (3 * Real.sqrt 111) / 3 + Real.pi / 6
    let η := Real.sqrt (3 + 12 * Real.sqrt 10 * Real.sin θ) / 6
    0 < η ∧ η < 1 ∧ 64 * η ^ 6 - 16 * η ^ 4 - 52 * η ^ 2 + 5 = 0 := by
  intro θ η
  have hpi : 0 < Real.pi := Real.pi_pos
  have harctan_pos : 0 < Real.arctan (3 * Real.sqrt 111) :=
    Real.arctan_pos.mpr (by positivity)
  have harctan_lt : Real.arctan (3 * Real.sqrt 111) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hθ_gt : Real.pi / 6 < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < Real.pi / 3 := by dsimp only [θ]; linarith
  have hsin_gt : 1 / 2 < Real.sin θ := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_gt
  have hsin_lt : Real.sin θ < Real.sqrt 3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_lt
  have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set R : ℝ := 3 + 12 * Real.sqrt 10 * Real.sin θ
  have hR_pos : 0 < R := by dsimp only [R]; nlinarith
  have hR_lt : R < 36 := by
    have hprod_nonneg : 0 ≤ 6 * (Real.sqrt 10 * Real.sqrt 3) := by positivity
    have hprod_sq : (6 * (Real.sqrt 10 * Real.sqrt 3)) ^ 2 < 33 ^ 2 := by
      calc (6 * (Real.sqrt 10 * Real.sqrt 3)) ^ 2
          = 36 * Real.sqrt 10 ^ 2 * Real.sqrt 3 ^ 2 := by ring
        _ = 1080 := by rw [hs10_sq, hs3_sq]; norm_num
        _ < 33 ^ 2 := by norm_num
    have hprod_lt : 6 * (Real.sqrt 10 * Real.sqrt 3) < 33 := by nlinarith
    dsimp only [R]
    nlinarith
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hR_pos) (by norm_num)
  have hη_lt : η < 1 := by
    dsimp only [η]
    have hsqrt_lt : Real.sqrt R < 6 := by
      rw [show (6 : ℝ) = Real.sqrt (6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hR_pos.le (by linarith : R < 6 ^ 2)
    linarith
  have hsin3θ : 10 * Real.sqrt 10 * Real.sin (3 * θ) = 1 := by
    have h3θ : 3 * θ = Real.arctan (3 * Real.sqrt 111) + Real.pi / 2 := by dsimp only [θ]; ring
    have h1000 : 1 + (3 * Real.sqrt 111) ^ 2 = (10 * Real.sqrt 10) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hs10_sq]
      norm_num
    rw [h3θ, Real.sin_add_pi_div_two, Real.cos_arctan, h1000, Real.sqrt_sq (by positivity)]
    field_simp
  have hR_eq : 36 * η ^ 2 = R := by
    dsimp only [η]
    rw [div_pow, Real.sq_sqrt hR_pos.le]
    ring
  have hu : 2 * Real.sqrt 10 * Real.sin θ = 6 * η ^ 2 - 1 / 2 := by
    dsimp only [R] at hR_eq
    linarith
  have hsextic : 64 * η ^ 6 - 16 * η ^ 4 - 52 * η ^ 2 + 5 = 0 := by
    set u : ℝ := 2 * Real.sqrt 10 * Real.sin θ
    have hu3 : u ^ 3 = 80 * Real.sqrt 10 * Real.sin θ ^ 3 := by
      dsimp only [u]
      calc (2 * Real.sqrt 10 * Real.sin θ) ^ 3
          = 8 * Real.sqrt 10 ^ 2 * Real.sqrt 10 * Real.sin θ ^ 3 := by ring
        _ = 80 * Real.sqrt 10 * Real.sin θ ^ 3 := by rw [hs10_sq]; ring
    have hcubic : u ^ 3 - 30 * u + 2 = 0 := by
      have htri := sin_three_mul_eq θ
      dsimp only [u] at hu3 ⊢
      linear_combination hu3 + (20 * Real.sqrt 10) * htri - 2 * hsin3θ
    have hu_eq : u = 6 * η ^ 2 - 1 / 2 := hu
    rw [hu_eq] at hcubic
    linear_combination (8 / 27 : ℝ) * hcubic
  exact ⟨hη_pos, hη_lt, hsextic⟩

private lemma reduced_three_expand (η a b c₀ : ℝ) :
    C η * (C c₀ + C b * X) ^ 2 * X ^ 2 * (1 - X ^ 2) +
        (1 + C a * X + C b * X ^ 2) ^ 2 * (X + C η * X ^ 2) =
      X + C (η * c₀ ^ 2 + η + 2 * a) * X ^ 2 +
        C (2 * η * c₀ * b + 2 * η * a + a ^ 2 + 2 * b) * X ^ 3 +
        C (-η * c₀ ^ 2 + η * b ^ 2 + η * (a ^ 2 + 2 * b) + 2 * a * b) * X ^ 4 +
        C (-2 * η * c₀ * b + 2 * η * a * b + b ^ 2) * X ^ 5 := by
  simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma reducedExactSet_three_nonempty_thirdOrderUpperBound :
    (reducedExactSet 3 thirdOrderUpperBound).Nonempty := by
  obtain ⟨hη_pos, hη_lt, hP⟩ := eta_bounds_and_sextic
  set θ : ℝ := Real.arctan (3 * Real.sqrt 111) / 3 + Real.pi / 6
  set η : ℝ := Real.sqrt (3 + 12 * Real.sqrt 10 * Real.sin θ) / 6
  have hε_eq : thirdOrderUpperBound = 1 - η := thirdOrderUpperBound_def
  have hε_pos : 0 < thirdOrderUpperBound := by linarith
  set a : ℝ := -4 * η ^ 3 - 3 * η
  set b : ℝ := 4 * η ^ 4 + 4 * η ^ 2 - 5 / 4
  set c₀ : ℝ := η * (8 * η ^ 4 - 4 * η ^ 2 - 15 / 2)
  set rTilde : ℝ[X] := C η * (C c₀ + C b * X) ^ 2
  set s : ℝ[X] := (1 + C a * X + C b * X ^ 2) ^ 2
  refine ⟨(0, rTilde, s), ?_⟩
  rw [mem_reducedExactSet_iff, univOptVal_eq_zero hε_pos, map_zero, sub_zero, hε_eq,
    show 1 - (1 - η) = η by ring]
  refine ⟨IsIntBoundedSOS.zero _, ?_, ?_, ?_⟩
  · rw [isIntBoundedSOS_sub_two_of_two_le (by omega)]
    have hr_smul : rTilde = η • (C c₀ + C b * X) ^ 2 := (smul_eq_C_mul η).symm
    rw [hr_smul]
    exact (IsUniBoundedSOS.sq (by compute_degree)).smul_of_nonneg hη_pos.le
  · rw [isIntBoundedSOS_sub_one_of_pos (by omega)]
    exact IsUniBoundedSOS.sq (by compute_degree)
  · simp only [zero_mul, zero_add]
    rw [reduced_three_expand]
    have hc2 : η * c₀ ^ 2 + η + 2 * a = 0 := by
      dsimp only [a, c₀]
      linear_combination η * (η ^ 4 - 3 / 4 * η ^ 2 - 1) * hP
    have hc3 : 2 * η * c₀ * b + 2 * η * a + a ^ 2 + 2 * b = 0 := by
      dsimp only [a, b, c₀]
      linear_combination (η ^ 4 + 3 / 4 * η ^ 2 - 1 / 2) * hP
    have hc4 : -η * c₀ ^ 2 + η * b ^ 2 + η * (a ^ 2 + 2 * b) + 2 * a * b = 0 := by
      dsimp only [a, b, c₀]
      linear_combination η * (-η ^ 4 + η ^ 2 + 21 / 16) * hP
    have hc5 : -2 * η * c₀ * b + 2 * η * a * b + b ^ 2 = 0 := by
      dsimp only [a, b, c₀]
      linear_combination (-(4 * η ^ 4 + 4 * η ^ 2 - 5 / 4) / 4) * hP
    rw [hc2, hc3, hc4, hc5]
    simp

/-- The third-order exactness step threshold $\varepsilon_3$ is bounded above by
`thirdOrderUpperBound`. -/
theorem stepThreshold_three_le_thirdOrderUpperBound :
    stepThreshold 3 ≤ thirdOrderUpperBound :=
  stepThreshold_le_of_reducedExactSet_nonempty reducedExactSet_three_nonempty_thirdOrderUpperBound

/-- Explicit trigonometric-radical upper bound on the third-order exactness step threshold:
$\varepsilon_3 \le 1 - \frac{1}{6}\sqrt{3 + 12\sqrt{10}\sin\bigl(\frac{1}{3}\arctan(3\sqrt{111})
+ \frac{\pi}{6}\bigr)}$. -/
theorem stepThreshold_three_le :
    stepThreshold 3 ≤ 1 - Real.sqrt (3 + 12 * Real.sqrt 10 *
      Real.sin (Real.arctan (3 * Real.sqrt 111) / 3 + Real.pi / 6)) / 6 :=
  thirdOrderUpperBound_def ▸ stepThreshold_three_le_thirdOrderUpperBound

end ThirdRelaxation

end Papers.arxiv_2403_08329
