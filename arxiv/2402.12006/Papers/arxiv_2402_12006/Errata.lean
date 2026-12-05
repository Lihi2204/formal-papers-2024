module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.MainTheorems

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Formalization Notes and Counterexample for Definition 2.1(2)

In `LMX24.tex` (Section 2.1, line 596),
Definition 2.1(2) characterizes a weak solution `u ∈ H^s(ℝ³)` of the reduced equation
Eq. (12) by requiring, for every `v ∈ H^s(ℝ³)`,
`∫∫ (u(x)-u(y))(v(x)-v(y))/|x-y|^{3+2s} + ∫ (V(x) u v + K(x) φ_u u v - g(x)|u|^{q-2} u v) = 0`.

This has a sign typo `+ K(x) φ_u u v` instead of `- K(x) φ_u u v`:
- The coupled system Eq. (1) and reduced equation Eq. (12) carry
  `- K(x) φ_u u`, and `φ'(u)[v]` (`LMX24.tex:583-584`) has `- K(x) φ_u u v`.
- With the printed `+ K(x) φ_u u v` sign (`IsWeakSolutionEq1Literal`), testing `v = u` when
  `V ≡ 1` and `g ≤ 0` a.e. gives `‖u‖_{H^s}² + Ψ(u) - ∫ g(x) |u|^q dx = 0`, forcing `u = 0`
  since `Ψ(u) ≥ 0` and `-∫ g(x) |u|^q dx ≥ 0` (`isWeakSolutionEq1Literal_eq_zero_of_nonpos`).
- On the concrete intended-domain instance `(s = 4/5, t = 1/2, q = 3/2, V ≡ 1,
  K(x) = exp (-‖x‖), g(x) = -exp (-‖x‖))`, all standing hypotheses `(H₁)`, `(H₂)`, `(H₄)` of
  Theorem 1.2 hold, `IsWeakSolutionEq1Literal` admits only the trivial solution `u = 0`, whereas
  Theorem 1.2 yields infinitely many nontrivial solutions of `IsWeakSolutionEq1` and
  `IsWeakSolutionSystem` with `‖u_n‖ → +∞` (`exists_counterexample_isWeakSolutionEq1Literal`).

## Main declarations

* `Papers.arxiv_2402_12006.isWeakSolutionEq1Literal_eq_zero_of_nonpos`: general collapse to
  `u = 0` for `IsWeakSolutionEq1Literal` when `V ≡ 1` and `g ≤ 0` a.e.
* `Papers.arxiv_2402_12006.exists_counterexample_isWeakSolutionEq1Literal`: concrete
  intended-domain counterexample under `(H₁)`, `(H₂)`, and `(H₄)`.

## Source correspondence

* `LMX24.tex`:
  * Definition 2.1(2) (line 596): `+ K(x) φ_u u v` sign typo (`IsWeakSolutionEq1Literal`) vs.
    intended `- K(x) φ_u u v` (`IsWeakSolutionEq1`).
-/

public section

noncomputable section

open Filter MeasureTheory TauCeti
open scoped ENNReal Real

namespace Papers.arxiv_2402_12006

private lemma integrable_nonlocal_diag {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    Integrable (fun x : R3 ↦ K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * u.toLp x))
      volume := by
  have hK_inf : ∀ᵐ x ∂volume, |K x| ≤ (eLpNorm K ⊤ volume).toReal := by
    have hlt : eLpNorm K ⊤ volume < ⊤ := hK.2.1.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt ⊢
    · filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume)] with x hx
      simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
    · exact hK.2.1.aestronglyMeasurable
    · exact hK.2.1.aestronglyMeasurable
  have hint_u :=
    (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1 (hK.2.2.mono fun _ h ↦ h.le) u).1
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ K x * u.toLp x ^ 2) volume :=
    hK.2.1.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u.toLp).pow 2)
  have hmem2 : MemLp (fun x : R3 ↦ K x * u.toLp x ^ 2) 2 volume := by
    rw [memLp_two_iff_integrable_sq hmeas]
    refine (hint_u.const_mul (eLpNorm K ⊤ volume).toReal).mono' (hmeas.pow 2) ?_
    filter_upwards [hK_inf, hK.2.2] with x hinf hKp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (K x * u.toLp x ^ 2) ^ 2 = K x * (K x * u.toLp x ^ 4) := by ring
      _ ≤ |K x| * (K x * u.toLp x ^ 4) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hKp.le (by positivity))
      _ ≤ (eLpNorm K ⊤ volume).toReal * (K x * u.toLp x ^ 4) :=
          mul_le_mul_of_nonneg_right hinf (mul_nonneg hKp.le (by positivity))
  refine ((Lp.memLp (phiOf hs₀ hs₁ ht₀ hK u).toLp).integrable_mul hmem2).congr ?_
  filter_upwards with x
  simp only [Pi.mul_apply]
  ring

/-- General triviality of the literal Definition 2.1(2) predicate (`IsWeakSolutionEq1Literal`)
when `V ≡ 1` and `g ≤ 0` a.e.: testing `v = u` forces `u = 0`. -/
theorem isWeakSolutionEq1Literal_eq_zero_of_nonpos {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {K g : R3 → ℝ} (hK : HasCouplingWeight s K)
    (hq : HasSubcritNonlinWeight s q g) (hg_nonpos : ∀ᵐ x ∂volume, g x ≤ 0) {u : Hs s}
    (hsol : IsWeakSolutionEq1Literal hs₀ hs₁ ht₀ (fun _ : R3 ↦ (1 : ℝ)) hK q g u) :
    u = 0 := by
  have h0 := (isWeakSolutionEq1Literal_def hs₀ hs₁ ht₀ (fun _ : R3 ↦ (1 : ℝ)) hK q g u).mp hsol u
  have iV : Integrable (fun x : R3 ↦ (1 : ℝ) * (u.toLp x * u.toLp x)) volume :=
    ((Lp.memLp u.toLp).integrable_mul (Lp.memLp u.toLp)).congr
      (.of_forall fun x ↦ by simp [Pi.mul_apply])
  have iK := integrable_nonlocal_diag hs₀ hs₁ ht₀ hK u
  have ig := integrable_nonlinDeriv hs₀ hs₁ hq u u
  have hsplit :
      (∫ x : R3, ((1 : ℝ) * (u.toLp x * u.toLp x) +
          K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * u.toLp x) -
          g x * (|u.toLp x| ^ (q - 2) * u.toLp x * u.toLp x))) =
        (∫ x : R3, (1 : ℝ) * (u.toLp x * u.toLp x)) +
          nonlocalFunctional hs₀ hs₁ ht₀ hK u - nonlinDeriv q g u u := by
    have hsub := integral_sub (iV.add iK) ig
    have hadd := integral_add iV iK
    simp only [Pi.add_apply] at hsub
    have hK_eq :
        (∫ x : R3, K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * u.toLp x)) =
          nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
      rw [nonlocalFunctional_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    rw [hsub, hadd, hK_eq, nonlinDeriv_def]
  have hnorm : u.fracDirichletForm u + ∫ x : R3, (1 : ℝ) * (u.toLp x * u.toLp x) = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PaperLib.RealFracSobolev.inner_def, L2.inner_def]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [one_mul, RCLike.inner_apply, conj_trivial]
  have hPsi_nn : 0 ≤ nonlocalFunctional hs₀ hs₁ ht₀ hK u :=
    nonlocalFunctional_nonneg hs₀ hs₁ ht₀ hK u
  have hg_np : nonlinDeriv q g u u ≤ 0 := by
    rw [nonlinDeriv_self hq.1 g u]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hq.1])
      (nonlinFunctional_nonpos_of_nonpos_ae (by linarith [hq.1]) hg_nonpos u)
  have hsq_le : ‖u‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg ‖u‖)))

/-- Concrete intended-domain counterexample to the literal Definition 2.1(2) sign typo (`LMX24.tex`
line 596): at `(s = 4/5, t = 1/2, q = 3/2, V ≡ 1, K(x) = exp (-‖x‖), g(x) = -exp (-‖x‖))`, all
hypotheses `(H₁)`, `(H₂)`, `(H₄)` of Theorem 1.2 hold, `IsWeakSolutionEq1Literal` admits only
`u = 0`, whereas the repaired `IsWeakSolutionEq1` (and `IsWeakSolutionSystem`) has infinitely
many nontrivial unbounded solutions. -/
theorem exists_counterexample_isWeakSolutionEq1Literal :
    let V : R3 → ℝ := fun _ ↦ 1
    let K : R3 → ℝ := fun x ↦ Real.exp (-‖x‖)
    let g : R3 → ℝ := fun x ↦ -Real.exp (-‖x‖)
    HasSpectralGapPotential (4 / 5) V ∧
      HasCouplingWeight (4 / 5) K ∧
      HasSubquadraticNegNonlinearity (4 / 5) (3 / 2) g ∧
      (∀ (hs₀ : (3 : ℝ) / 4 < 4 / 5) (hs₁ : (4 : ℝ) / 5 < 1) (ht₀ : (0 : ℝ) < 1 / 2)
        (hK : HasCouplingWeight (4 / 5) K) (u : Hs (4 / 5)),
        IsWeakSolutionEq1Literal hs₀ hs₁ ht₀ V hK (3 / 2) g u → u = 0) ∧
      (∀ (hs₀ : (3 : ℝ) / 4 < 4 / 5) (hs₁ : (4 : ℝ) / 5 < 1) (ht₀ : (0 : ℝ) < 1 / 2)
        (hK : HasCouplingWeight (4 / 5) K),
        ∃ u : ℕ → Hs (4 / 5),
          (∀ n : ℕ, u n ≠ 0) ∧
          Function.Injective u ∧
          (∀ n : ℕ, IsWeakSolutionEq1 hs₀ hs₁ ht₀ V hK (3 / 2) g (u n) ∧
            IsWeakSolutionSystem V K (3 / 2) g (u n) (phiOf hs₀ hs₁ ht₀ hK (u n))) ∧
          Tendsto (fun n : ℕ ↦ ‖u n‖) atTop atTop) := by
  intro V K g
  refine ⟨hasSpectralGapPotential_one (4 / 5),
    hasCouplingWeight_exp_neg_norm (by norm_num) (by norm_num),
    hasSubquadraticNegNonlinearity_neg_exp_neg_norm, ?_, ?_⟩
  · intro hs₀ hs₁ ht₀ hK u hsol
    exact isWeakSolutionEq1Literal_eq_zero_of_nonpos hs₀ hs₁ ht₀ hK
      (hasSubquadraticNegNonlinearity_neg_exp_neg_norm.hasSubcritNonlinWeight hs₀ hs₁)
      (hasSubquadraticNegNonlinearity_neg_exp_neg_norm.2.2.2.mono fun _ h ↦ h.le) hsol
  · intro hs₀ hs₁ ht₀ hK
    obtain ⟨u, hu_ne, hu_inj, hu_sys, hu_tend⟩ := exists_weakSolutions_concrete_subquadraticNeg
    refine ⟨u, hu_ne, hu_inj, fun n ↦ ?_, hu_tend⟩
    have heq1 := (isWeakSolutionSystem_iff_eq1_and_phiOf hs₀ hs₁ ht₀ V hK (3 / 2) g (u n)
      (phiOf hs₀ hs₁ ht₀ hK (u n))).mp (hu_sys n)
    exact ⟨heq1.1, hu_sys n⟩

end Papers.arxiv_2402_12006
