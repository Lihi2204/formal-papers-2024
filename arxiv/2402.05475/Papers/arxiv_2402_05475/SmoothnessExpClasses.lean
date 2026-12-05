module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kushpel, "Optimal linear
   approximation and isometric extensions", arXiv:2402.05475v1, https://arxiv.org/abs/2402.05475.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.05475/README.md.
-/

public import Papers.arxiv_2402_05475.TikhomirovTrigLower
public import Papers.arxiv_2402_05475.SmoothnessPowerClasses

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Preabsolute Linear Widths for Infinite and Super-High Smoothness

Formalization of Theorem 2 Parts 4–5 (`\label{is}`, `\label{shs}`, `main.tex:508-524`, proofs
`main.tex:622-675`) from Alexander Kushpel, *"Optimal linear approximation and isometric
extensions"* (`arXiv:2402.05475v1`), under standard Lean axioms, together with formal disproofs of
three asymptotic discrepancies in Section 3:

1. **Infinite smoothness (`Theorem 2 Part 4`, `\label{is}`, `0 < γ < 1`, `μ > 0`)**:
   - `preabsoluteLinearWidth_multiplierClassHaar_exp_subone`,
     `preabsoluteLinearWidth_multiplierClass_exp_subone`, and `theorem2_part4_exp_subone`:
     for all `1 < p ≤ q < ∞`, `β : ℝ`, and `n, m : ℕ`,
     `exp (-μ * (n / 2 + 1)^γ) ≪ Λ_{n,m}(Λ_β U_p, L_q) ≪`
     `exp (-μ * (n / 2 + 1)^γ) * (n / 2 + 1)^((1 - γ) * (1/p - 1/q))`, together with the
     doubled-index `2 * n` (`main.tex:645`) and odd-index `2 * n - 1` forms.
2. **Super-high smoothness (`Theorem 2 Part 5`, `\label{shs}`, `γ ≥ 1`, `μ > 0`)**:
   - `preabsoluteLinearWidth_multiplierClassHaar_exp_ge_one`,
     `preabsoluteLinearWidth_multiplierClass_exp_ge_one`, and `theorem2_part5_exp_ge_one`:
     for all `1 < p, q < ∞`, `β : ℝ`, and `n, m : ℕ`,
     `Λ_{n,m}(Λ_β U_p, L_q) ≍ exp (-μ * (n / 2 + 1)^γ)`, together with the analytic `γ = 1` rate
     `exp (-μ * n / 2)` (`theorem2_part5_exp_one_half`) and odd-index `2 * n - 1` exact rate
     `exp (-μ * n^γ)` (`theorem2_part5_double_pred`).
3. **Section 3 errata counterexamples and intended-domain non-vacuity (`p = 3/2`, `q = 2`)**:
   - `errata_theorem2_part4_unhalved_upper`: refutes the unhalved `exp (-n^(1/2)) * n^(1/12)` upper
     bound (`main.tex:512`) along `n = 2 * k^2`.
   - `errata_theorem2_part5_unhalved_upper`: refutes the unhalved `exp (-n)` upper bound
     (`main.tex:520`) along `n = 2 * k`.
   - `errata_theorem2_part5_unshifted_even_lower` and `errata_theorem2_part5_gelfand_even_lower`:
     refute `C₁ * exp (-n^2) ≤ Λ_{2*n, 0}` and `C₁ * exp (-n^2) ≤ d^{2*n}` (`main.tex:664`) via
     `(k + 1)^2 - k^2 = 2 * k + 1`.
   - `intendedDomain_theorem2_part4_witness` and `intendedDomain_theorem2_part5_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2402_05475

/-! ### 1. Conjugate-Exponent and Exponential-Decay Helpers -/

section ExpHelpers

private lemma conjExponent_one_lt_exp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    1 < ENNReal.conjExponent p :=
  (ENNReal.HolderConjugate.lt_top_iff_one_lt p (ENNReal.conjExponent p)).mp
    (lt_top_iff_ne_top.mpr hp_top)

private lemma conjExponent_ne_top_exp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) :
    ENNReal.conjExponent p ≠ ∞ :=
  (ENNReal.HolderConjugate.ne_top_iff_ne_one (ENNReal.conjExponent p) p).mpr hp1.ne'

private lemma conjExponent_le_of_le_exp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞) (hqp : q ≤ p) :
    ENNReal.conjExponent p ≤ ENNReal.conjExponent q := by
  let p' := ENNReal.conjExponent p
  let q' := ENNReal.conjExponent q
  have hp'_top : p' ≠ ∞ := conjExponent_ne_top_exp hp1
  have hq'_top : q' ≠ ∞ := conjExponent_ne_top_exp hq1
  have hp'_pos : 0 < p'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (conjExponent_one_lt_exp hp_top)).ne' hp'_top
  have hq'_pos : 0 < q'.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans (conjExponent_one_lt_exp hq_top)).ne' hq'_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hdiff := one_div_conj_sub_one_div_conj q q' p p'
  have h1 : 1 / p.toReal ≤ 1 / q.toReal :=
    one_div_le_one_div_of_le hq_pos (ENNReal.toReal_mono hp_top hqp)
  have h2 : 1 / q'.toReal ≤ 1 / p'.toReal := by linarith
  have hle_real : p'.toReal ≤ q'.toReal := by
    rw [one_div, one_div] at h2
    exact (inv_le_inv₀ hq'_pos hp'_pos).mp h2
  exact (ENNReal.toReal_le_toReal hp'_top hq'_top).mp hle_real

private lemma exp_neg_rpow_pos {γ μ : ℝ} (k : ℕ) :
    0 < Real.exp (-μ * (k : ℝ) ^ γ) :=
  Real.exp_pos _

private lemma exp_neg_rpow_antitoneOn {γ μ : ℝ} (hγ : 0 ≤ γ) (hμ : 0 < μ) :
    AntitoneOn (fun k : ℕ ↦ Real.exp (-μ * (k : ℝ) ^ γ)) (Set.Ici 1) := by
  intro j _ k _ hjk
  refine Real.exp_le_exp.mpr ?_
  have hrp : (j : ℝ) ^ γ ≤ (k : ℝ) ^ γ :=
    Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast hjk) hγ
  nlinarith [hμ, hrp]

private lemma isBounded_multiplierClassHaar_dual_exp {lam : ℕ → ℝ} {β : ℝ} (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    {T : CircleHaarLp p →L[ℝ] CircleHaarLp q}
    (hT : Tendsto (truncMultiplierCLM lam β p q hp1 hp_top) atTop (𝓝 T)) :
    Bornology.IsBounded (multiplierClassHaar lam β q' p') := by
  have hT_adj := multiplierOp_adjoint_tendsto p p' q q' hp1 hp_top hq1 hq_top hT
  have hcomp_neg : IsCompact (multiplierClassHaar lam (-β) q' p') :=
    isCompact_multiplierClassHaar hq'1 hq'_top hT_adj
  rw [← reflectHaarLp_image_multiplierClassHaar lam β q' p']
  exact (reflectHaarLp p').lipschitzWith.isBounded_image hcomp_neg.isBounded

private lemma preabsoluteLinearWidth_multiplierClass_of_haar_nat
    {lam : ℕ → ℝ} {β : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q))
    {L U : ℕ → ℝ}
    (hhaar : ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * L n ≤ preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤ C₂ * U n) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * L n ≤ preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ≤ C₂ * U n := by
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hbounds⟩ := hhaar
  let α : ℝ := (2 * Real.pi) ^ (1 / q.toReal - 1 / p.toReal)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos Real.two_pi_pos _
  refine ⟨α * C₁, mul_pos hα_pos hC₁_pos, α * C₂, mul_pos hα_pos hC₂_pos, fun n m ↦ ?_⟩
  rw [preabsoluteLinearWidth_multiplierClass_eq_haar hbdd n m]
  obtain ⟨hl, hu⟩ := hbounds n m
  exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hα_pos.le,
    by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hα_pos.le⟩

end ExpHelpers

/-! ### 2. Infinite Smoothness (`Theorem 2 Part 4`, `\label{is}`, `0 < γ < 1`) -/

section InfiniteSmoothness

private lemma exp_subone_lower_haar_aux (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hp'_top : p' ≠ ∞) (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    (hq'p' : q' ≤ p') (γ μ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := by
  intro lam
  obtain ⟨T, hT, -⟩ :=
    exists_tendsto_truncMultiplierCLM_exp_subone hp1 hp_top hq1 hq_top hγ0 hγ1 hμ β
  have hbdd_dual : Bornology.IsBounded (multiplierClassHaar lam β q' p') :=
    isBounded_multiplierClassHaar_dual_exp p p' q q' hp1 hp_top hq1 hq_top hq'1 hq'_top hT
  obtain ⟨c, hc_pos, htrig⟩ :=
    exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_trig_of_le hq'1 hp'_top hq'p'
  refine ⟨c, hc_pos, fun n m ↦ ?_⟩
  have hlow := htrig β (fun k _ ↦ exp_neg_rpow_pos k)
    (exp_neg_rpow_antitoneOn hγ0.le hμ) hbdd_dual n
  exact hlow.trans (kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth p p' q q'
    hp1 hp_top hq1 hq_top hT n m)

/-- **Theorem 2, Part 4 (`multiplierClassHaar` form; infinite smoothness, `\label{is}`,
`main.tex:508-515`)**: for `1 < p ≤ q < ∞`, `0 < γ < 1`, `μ > 0`, and `β : ℝ`, letting
`lam k := Real.exp (-μ * (k : ℝ) ^ γ)`, two-sided estimates hold for all `n, m : ℕ`:
`C₁ * exp (-μ * (n / 2 + 1) ^ γ) ≤ Λ_{n,m}(Λ_β U_p, L_q(𝕋, Haar)) ≤`
`C₂ * exp (-μ * (n / 2 + 1) ^ γ) * (n / 2 + 1) ^ ((1 - γ) * (1 / p - 1 / q))`. -/
theorem preabsoluteLinearWidth_multiplierClassHaar_exp_subone
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤
        C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) *
          ((n / 2 + 1 : ℕ) : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal)) := by
  intro lam
  have hq1 : 1 < q := hp1.trans_le hpq
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  have hp'1 : 1 < ENNReal.conjExponent p := conjExponent_one_lt_exp hp_top
  have hp'_top : ENNReal.conjExponent p ≠ ∞ := conjExponent_ne_top_exp hp1
  have hq'1 : 1 < ENNReal.conjExponent q := conjExponent_one_lt_exp hq_top
  have hq'_top : ENNReal.conjExponent q ≠ ∞ := conjExponent_ne_top_exp hq1
  have hq'p' : ENNReal.conjExponent q ≤ ENNReal.conjExponent p :=
    conjExponent_le_of_le_exp hq1 hq_top hp1 hp_top hpq
  obtain ⟨C₁, hC₁_pos, hlow⟩ :=
    @exp_subone_lower_haar_aux p (ENNReal.conjExponent p) q (ENNReal.conjExponent q)
      _ _ ⟨hp'1.le⟩ ⟨hq'1.le⟩ (ENNReal.HolderConjugate.conjExponent Fact.out)
      (ENNReal.HolderConjugate.conjExponent Fact.out)
      hp1 hp_top hq1 hq_top hp'_top hq'1 hq'_top hq'p' γ μ hγ0 hγ1 hμ β
  obtain ⟨T, hT, C₂, hC₂_pos, htail⟩ :=
    exists_tendsto_truncMultiplierCLM_exp_subone hp1 hp_top hq1 hq_top hγ0 hγ1 hμ β
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hdiff_nn : 0 ≤ 1 / p.toReal - 1 / q.toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos (ENNReal.toReal_mono hq_top hpq))
  have hmax : max (1 / p.toReal - 1 / q.toReal) 0 = 1 / p.toReal - 1 / q.toReal :=
    max_eq_left hdiff_nn
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun n m ↦ ⟨hlow n m, ?_⟩⟩
  let N : ℕ := n / 2
  have hNn : 2 * N ≤ n := Nat.mul_div_le n 2
  have htail_N := htail N
  rw [hmax] at htail_N
  have hB_nn :
      0 ≤ C₂ * ((N + 1 : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal))) *
        Real.exp (-μ * (N + 1 : ℝ) ^ γ) := by
    positivity
  have hup := preabsoluteLinearWidth_multiplierClassHaar_le_of_tendsto (m := m) hp1 hp_top hT
    hNn hB_nn htail_N
  refine hup.trans_eq ?_
  have hcast : ((n / 2 + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast [N]; ring
  rw [hcast]
  ring

/-- **Theorem 2, Part 4 (`CircleLp` volume form; infinite smoothness, `\label{is}`,
`main.tex:508-515`)**: for `1 < p ≤ q < ∞`, `0 < γ < 1`, `μ > 0`, and `β : ℝ`, two-sided
estimates on `preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m`. -/
theorem preabsoluteLinearWidth_multiplierClass_exp_subone
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ≤
        C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) *
          ((n / 2 + 1 : ℕ) : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal)) := by
  intro lam
  have hq1 : 1 < q := hp1.trans_le hpq
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hpq (lt_top_iff_ne_top.mpr hq_top)).ne
  obtain ⟨T, hT, -⟩ :=
    exists_tendsto_truncMultiplierCLM_exp_subone hp1 hp_top hq1 hq_top hγ0 hγ1 hμ β
  have hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q) :=
    (isCompact_multiplierClassHaar hp1 hp_top hT).isBounded
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ := preabsoluteLinearWidth_multiplierClass_of_haar_nat
    (L := fun n ↦ Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ))
    (U := fun n ↦ Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) *
      ((n / 2 + 1 : ℕ) : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal))) hbdd
    (by simpa only [mul_assoc] using
      preabsoluteLinearWidth_multiplierClassHaar_exp_subone hp1 hpq hq_top hγ0 hγ1 hμ β)
  exact ⟨C₁, hC₁, C₂, hC₂, fun n m ↦ by simpa only [mul_assoc] using hbounds n m⟩

/-- **Theorem 2, Part 4 (`\label{is}`, unshifted `β = 0` specialization, `main.tex:508-515`)**:
replaces the sign-typo `exp (μ k^γ)` (`main.tex:508`) with `exp (-μ k^γ)` (`main.tex:244`) and the
unhalved frequency `n` with `n / 2 + 1`, proved for all `1 < p ≤ q < ∞` and `n, m : ℕ`
(generalizing `1 < p < q ≤ 2` and `0 ≤ m ≤ n`). -/
theorem theorem2_part4_exp_subone
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
        C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) *
          ((n / 2 + 1 : ℕ) : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal)) := by
  simpa only [unshiftedMultiplierClass_def] using
    preabsoluteLinearWidth_multiplierClass_exp_subone hp1 hpq hq_top hγ0 hγ1 hμ 0

/-- **Theorem 2, Part 4 doubled-index estimate (`main.tex:645`)**: for `1 < p ≤ q < ∞`,
`0 < γ < 1`, `μ > 0`, `1 ≤ n`, and `m : ℕ` (in particular `m = 2 * m₀` with `0 ≤ m₀ ≤ n`),
`exp (-μ * n ^ γ) ≪ Λ_{2*n, m}(Λ U_p, L_q) ≪ exp (-μ * n ^ γ) * n ^ ((1 - γ) * (1 / p - 1 / q))`. -/
theorem theorem2_part4_exp_subone_double
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * Real.exp (-μ * (n : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n) m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n) m ≤
        C₂ * Real.exp (-μ * (n : ℝ) ^ γ) *
          (n : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal)) := by
  intro lam
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    theorem2_part4_exp_subone hp1 hpq hq_top hγ0 hγ1 hμ
  have hq_top' : q ≠ ∞ := hq_top
  have hp_top : p ≠ ∞ := (lt_of_le_of_lt hpq (lt_top_iff_ne_top.mpr hq_top')).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  let e : ℝ := (1 - γ) * (1 / p.toReal - 1 / q.toReal)
  have he_nn : 0 ≤ e :=
    mul_nonneg (sub_nonneg.mpr hγ1.le)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos (ENNReal.toReal_mono hq_top' hpq)))
  refine ⟨c₁ * Real.exp (-μ), mul_pos hc₁_pos (Real.exp_pos _),
    c₂ * (2 : ℝ) ^ e, mul_pos hc₂_pos (Real.rpow_pos_of_pos zero_lt_two e), fun {n} hn m ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hbounds (2 * n) m
  have hdiv : (2 * n) / 2 + 1 = n + 1 := by omega
  rw [hdiv] at hl hu
  constructor
  · have hsubadd : ((n + 1 : ℕ) : ℝ) ^ γ ≤ (n : ℝ) ^ γ + 1 := by
      push_cast
      simpa using Real.rpow_add_le_add_rpow (Nat.cast_nonneg n) zero_le_one hγ0.le hγ1.le
    have hexp_ge : Real.exp (-μ) * Real.exp (-μ * (n : ℝ) ^ γ) ≤
        Real.exp (-μ * ((n + 1 : ℕ) : ℝ) ^ γ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hμ, hsubadd])
    calc c₁ * Real.exp (-μ) * Real.exp (-μ * (n : ℝ) ^ γ)
        = c₁ * (Real.exp (-μ) * Real.exp (-μ * (n : ℝ) ^ γ)) := by ring
      _ ≤ c₁ * Real.exp (-μ * ((n + 1 : ℕ) : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left hexp_ge hc₁_pos.le
      _ ≤ preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n) m := hl
  · have hexp_le : Real.exp (-μ * ((n + 1 : ℕ) : ℝ) ^ γ) ≤ Real.exp (-μ * (n : ℝ) ^ γ) := by
      refine Real.exp_le_exp.mpr ?_
      have hrp : (n : ℝ) ^ γ ≤ ((n + 1 : ℕ) : ℝ) ^ γ :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by push_cast; linarith) hγ0.le
      nlinarith [hμ, hrp]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ e ≤ (2 : ℝ) ^ e * (n : ℝ) ^ e := by
      refine (Real.rpow_le_rpow (by positivity) hn1 he_nn).trans_eq ?_
      exact Real.mul_rpow zero_le_two (Nat.cast_nonneg n)
    calc preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n) m
        ≤ c₂ * Real.exp (-μ * ((n + 1 : ℕ) : ℝ) ^ γ) * ((n + 1 : ℕ) : ℝ) ^ e := hu
      _ ≤ c₂ * Real.exp (-μ * (n : ℝ) ^ γ) * ((2 : ℝ) ^ e * (n : ℝ) ^ e) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hc₂_pos.le) hpow_le
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = c₂ * (2 : ℝ) ^ e * Real.exp (-μ * (n : ℝ) ^ γ) * (n : ℝ) ^ e := by ring

/-- **Theorem 2, Part 4 odd-index exact estimate**: at width `2 * n - 1` (`1 ≤ n`, `m : ℕ`),
`(2 * n - 1) / 2 + 1 = n`, yielding the exact unshifted `exp (-μ * n ^ γ)` and
`n ^ ((1 - γ) * (1 / p - 1 / q))` orders without halving `n`. -/
theorem theorem2_part4_exp_subone_double_pred
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hpq : p ≤ q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * Real.exp (-μ * (n : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n - 1) m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n - 1) m ≤
        C₂ * Real.exp (-μ * (n : ℝ) ^ γ) *
          (n : ℝ) ^ ((1 - γ) * (1 / p.toReal - 1 / q.toReal)) := by
  intro lam
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ := theorem2_part4_exp_subone hp1 hpq hq_top hγ0 hγ1 hμ
  refine ⟨C₁, hC₁, C₂, hC₂, fun {n} hn m ↦ ?_⟩
  have hdiv : (2 * n - 1) / 2 + 1 = n := by omega
  simpa only [hdiv] using hbounds (2 * n - 1) m

end InfiniteSmoothness

/-! ### 3. Super-High Smoothness (`Theorem 2 Part 5`, `\label{shs}`, `γ ≥ 1`) -/

section SuperHighSmoothness

private lemma exp_ge_one_lower_haar_aux (p p' q q' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    [p.HolderConjugate p'] [q.HolderConjugate q']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    (hp'1 : 1 < p') (hp'_top : p' ≠ ∞) (hq'1 : 1 < q') (hq'_top : q' ≠ ∞)
    (γ μ : ℝ) (hγ : 1 ≤ γ) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m := by
  intro lam
  obtain ⟨T, hT, -⟩ := exists_tendsto_truncMultiplierCLM_exp_ge_one (q := q) hp1 hp_top hγ hμ β
  have hbdd_dual : Bornology.IsBounded (multiplierClassHaar lam β q' p') :=
    isBounded_multiplierClassHaar_dual_exp p p' q q' hp1 hp_top hq1 hq_top hq'1 hq'_top hT
  let C₁ : ℝ := (1 - Real.exp (-μ)) / 8
  have hC₁_pos : 0 < C₁ := by
    have hlt1 : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
    dsimp [C₁]; linarith
  refine ⟨C₁, hC₁_pos, fun n m ↦ ?_⟩
  have hlow := exists_const_mul_le_kolmogorovWidth_multiplierClassHaar_exp_ge_one
    (r₁ := q') (r₂ := p') hp'1 hp'_top hγ hμ β n hbdd_dual
  exact hlow.trans (kolmogorovWidth_multiplierClassHaar_dual_le_preabsoluteLinearWidth p p' q q'
    hp1 hp_top hq1 hq_top hT n m)

/-- **Theorem 2, Part 5 (`multiplierClassHaar` form; super-high smoothness, `\label{shs}`,
`main.tex:516-523`)**: for all `1 < p, q < ∞`, `γ ≥ 1`, `μ > 0`, and `β : ℝ`, letting
`lam k := Real.exp (-μ * (k : ℝ) ^ γ)`,
`Λ_{n,m}(Λ_β U_p, L_q(𝕋, Haar)) ≍ exp (-μ * (n / 2 + 1) ^ γ)` for all `n, m : ℕ`. -/
theorem preabsoluteLinearWidth_multiplierClassHaar_exp_ge_one
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ∧
      preabsoluteLinearWidth (CircleHaarLp q) (multiplierClassHaar lam β p q) n m ≤
        C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) := by
  intro lam
  have hp'1 : 1 < ENNReal.conjExponent p := conjExponent_one_lt_exp hp_top
  have hp'_top : ENNReal.conjExponent p ≠ ∞ := conjExponent_ne_top_exp hp1
  have hq'1 : 1 < ENNReal.conjExponent q := conjExponent_one_lt_exp hq_top
  have hq'_top : ENNReal.conjExponent q ≠ ∞ := conjExponent_ne_top_exp hq1
  obtain ⟨C₁, hC₁_pos, hlow⟩ :=
    @exp_ge_one_lower_haar_aux p (ENNReal.conjExponent p) q (ENNReal.conjExponent q)
      _ _ ⟨hp'1.le⟩ ⟨hq'1.le⟩ (ENNReal.HolderConjugate.conjExponent Fact.out)
      (ENNReal.HolderConjugate.conjExponent Fact.out)
      hp1 hp_top hq1 hq_top hp'1 hp'_top hq'1 hq'_top γ μ hγ hμ β
  obtain ⟨T, hT, C₂, hC₂_pos, htail⟩ :=
    exists_tendsto_truncMultiplierCLM_exp_ge_one (q := q) hp1 hp_top hγ hμ β
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun n m ↦ ⟨hlow n m, ?_⟩⟩
  let N : ℕ := n / 2
  have hNn : 2 * N ≤ n := Nat.mul_div_le n 2
  have hB_nn : 0 ≤ C₂ * Real.exp (-μ * (N + 1 : ℝ) ^ γ) := by positivity
  have hup := preabsoluteLinearWidth_multiplierClassHaar_le_of_tendsto (m := m) hp1 hp_top hT
    hNn hB_nn (htail N)
  refine hup.trans_eq ?_
  have hcast : ((n / 2 + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast [N]; ring
  rw [hcast]

/-- **Theorem 2, Part 5 (`CircleLp` volume form; super-high smoothness, `\label{shs}`,
`main.tex:516-523`)**: for all `1 < p, q < ∞`, `γ ≥ 1`, `μ > 0`, and `β : ℝ`,
`Λ_{n,m}(Λ_β U_p, L_q(𝕋, dx)) ≍ exp (-μ * (n / 2 + 1) ^ γ)` for all `n, m : ℕ`. -/
theorem preabsoluteLinearWidth_multiplierClass_exp_ge_one
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) (β : ℝ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (multiplierClass lam β p q) n m ≤
        C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) := by
  intro lam
  obtain ⟨T, hT, -⟩ := exists_tendsto_truncMultiplierCLM_exp_ge_one (q := q) hp1 hp_top hγ hμ β
  have hbdd : Bornology.IsBounded (multiplierClassHaar lam β p q) :=
    (isCompact_multiplierClassHaar hp1 hp_top hT).isBounded
  exact preabsoluteLinearWidth_multiplierClass_of_haar_nat
    (L := fun n ↦ Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ))
    (U := fun n ↦ Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ)) hbdd
    (preabsoluteLinearWidth_multiplierClassHaar_exp_ge_one hp1 hp_top hq1 hq_top hγ hμ β)

/-- **Theorem 2, Part 5 (`\label{shs}`, unshifted `β = 0` specialization, `main.tex:516-523`)**:
replaces the sign-typo `exp (μ k^γ)` (`main.tex:516`) with `exp (-μ k^γ)` and the unhalved `n`
with `n / 2 + 1`, proved for all `1 < p, q < ∞`, `γ ≥ 1`, `μ > 0`, and `n, m : ℕ`. -/
theorem theorem2_part5_exp_ge_one
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
        C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) := by
  simpa only [unshiftedMultiplierClass_def] using
    preabsoluteLinearWidth_multiplierClass_exp_ge_one hp1 hp_top hq1 hq_top hγ hμ 0

/-- **Analytic specialization (`γ = 1`) of Theorem 2, Part 5 (`main.tex:246-247, 516-523`)**:
for all `1 < p, q < ∞`, `μ > 0`, and `n, m : ℕ`,
`Λ_{n,m}(Λ U_p, L_q(𝕋, dx)) ≍ exp (-μ * n / 2)`. -/
theorem theorem2_part5_exp_one_half
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {μ : ℝ} (hμ : 0 < μ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ (1 : ℝ))
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
      C₁ * Real.exp (-μ * (n : ℝ) / 2) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
        C₂ * Real.exp (-μ * (n : ℝ) / 2) := by
  intro lam
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    theorem2_part5_exp_ge_one hp1 hp_top hq1 hq_top le_rfl hμ
  refine ⟨c₁ * Real.exp (-μ), mul_pos hc₁_pos (Real.exp_pos _), c₂, hc₂_pos, fun n m ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hbounds n m
  rw [Real.rpow_one] at hl hu
  have hle_half : (n : ℝ) / 2 ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n / 2 + 1) := by omega
    have hreal : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hhalf_le : ((n / 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 + 1 := by
    have hnat : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    push_cast; linarith
  constructor
  · have hexp_ge : Real.exp (-μ) * Real.exp (-μ * (n : ℝ) / 2) ≤
        Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hμ, hhalf_le])
    calc c₁ * Real.exp (-μ) * Real.exp (-μ * (n : ℝ) / 2)
        = c₁ * (Real.exp (-μ) * Real.exp (-μ * (n : ℝ) / 2)) := by ring
      _ ≤ c₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge hc₁_pos.le
      _ ≤ preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m := hl
  · have hexp_le : Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ)) ≤ Real.exp (-μ * (n : ℝ) / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hμ, hle_half])
    exact hu.trans (mul_le_mul_of_nonneg_left hexp_le hc₂_pos.le)

/-- **Odd-index exact specialization of Theorem 2, Part 5**: at width `2 * n - 1` (`1 ≤ n`,
`m : ℕ`), `(2 * n - 1) / 2 + 1 = n`, giving `Λ_{2*n - 1, m}(Λ U_p, L_q) ≍ exp (-μ * n ^ γ)` for
all `1 < p, q < ∞`, `γ ≥ 1`, and `μ > 0`. -/
theorem theorem2_part5_double_pred
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hq1 : 1 < q) (hq_top : q ≠ ∞)
    {γ μ : ℝ} (hγ : 1 ≤ γ) (hμ : 0 < μ) :
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ m : ℕ,
      C₁ * Real.exp (-μ * (n : ℝ) ^ γ) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n - 1) m ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n - 1) m ≤
        C₂ * Real.exp (-μ * (n : ℝ) ^ γ) := by
  intro lam
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    theorem2_part5_exp_ge_one hp1 hp_top hq1 hq_top hγ hμ
  refine ⟨C₁, hC₁, C₂, hC₂, fun {n} hn m ↦ ?_⟩
  have hdiv : (2 * n - 1) / 2 + 1 = n := by omega
  simpa only [hdiv] using hbounds (2 * n - 1) m

end SuperHighSmoothness

/-! ### 4. Section 3 Errata Disproofs and Intended-Domain Non-Vacuity (`p = 3/2`, `q = 2`) -/

section ExpErrataAndNonVacuity

private lemma concrete_three_halves_two_facts :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    1 < p ∧ p ≠ ∞ ∧ 1 < q ∧ q ≠ ∞ ∧ p < q ∧ q ≤ 2 ∧
      p.toReal = 3 / 2 ∧ q.toReal = 2 := by
  let p : ℝ≥0∞ := 3 / 2
  let q : ℝ≥0∞ := 2
  have hp1 : 1 < p := by
    dsimp [p]
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hp_top : p ≠ ∞ := by dsimp [p]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hq1 : 1 < q := by dsimp [q]; norm_num
  have hq_top : q ≠ ∞ := by dsimp [q]; norm_num
  have hpq : p < q := by
    dsimp [p, q]
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hq2 : q ≤ 2 := by dsimp [q]; norm_num
  have hp_real : p.toReal = 3 / 2 := by dsimp [p]; rw [ENNReal.toReal_div]; norm_num
  have hq_real : q.toReal = 2 := by dsimp [q]; norm_num
  exact ⟨hp1, hp_top, hq1, hq_top, hpq, hq2, hp_real, hq_real⟩

/-- **Section 3 erratum disproof (`\label{is}`, `main.tex:512`)**: with `p = 3/2`, `q = 2`,
`γ = 1/2`, `μ = 1` (so `(1 - γ) * (1/p - 1/q) = 1/12`), the unhalved upper bound
`Λ_{n,m}(Λ U_p, L_q) ≤ C₂ * exp (-n ^ (1/2)) * n ^ (1/12)` fails along `m = 0`, `n = 2 * k ^ 2`. -/
theorem errata_theorem2_part4_unhalved_upper :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ (1 / 2 : ℝ))
    ¬ ∃ C₂ > 0, ∀ {n m : ℕ}, 1 ≤ n → m ≤ n →
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
        C₂ * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) *
          (n : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 / p.toReal - 1 / q.toReal)) := by
  intro p q lam
  rintro ⟨C₂, hC₂_pos, hup⟩
  obtain ⟨hp1, -, hq1, hq_top, hpq, -, hp_real, hq_real⟩ := concrete_three_halves_two_facts
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨C₁, hC₁_pos, _, _, hbounds⟩ :=
    @theorem2_part4_exp_subone p q hp_fact hq_fact hp1 hpq.le hq_top (1 / 2) 1
      (by norm_num) (by norm_num) zero_lt_one
  have hexp_val : (1 - (1 / 2 : ℝ)) * (1 / p.toReal - 1 / q.toReal) = 1 / 12 := by
    rw [hp_real, hq_real]; norm_num
  have hsqrt2 : (5 / 4 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((5 / 4 : ℝ)) ^ 2 < 2 := by norm_num
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (by norm_num)).mpr hsq
  let K : ℝ := C₂ * Real.exp 1 / C₁
  let k : ℕ := Nat.ceil (max (3456 * K) 0) + 1
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_gt : 3456 * K < (k : ℝ) := by
    have h1 : 3456 * K ≤ max (3456 * K) 0 := le_max_left _ _
    have h2 : max (3456 * K) 0 ≤ Nat.ceil (max (3456 * K) 0) := Nat.le_ceil _
    dsimp [k]; push_cast; linarith
  let n : ℕ := 2 * k ^ 2
  have hn1 : 1 ≤ n := by dsimp [n]; nlinarith
  have hl_n := (hbounds n 0).1
  have hu_n := hup hn1 (Nat.zero_le n)
  rw [hexp_val] at hu_n
  have hdiv : n / 2 + 1 = k ^ 2 + 1 := by dsimp [n]; omega
  rw [hdiv] at hl_n
  simp only [neg_one_mul] at hl_n
  have hlow_exp : Real.exp (-1) * Real.exp (-(k : ℝ)) ≤
      Real.exp (-((k ^ 2 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
    have hk_sq : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [hk_pos]
    have hrp_le : ((k ^ 2 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) + 1 := by
      calc ((k ^ 2 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
          ≤ (((k : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hk_sq (by norm_num)
        _ = (k : ℝ) + 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hup_exp : Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) ≤ Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) := by
    have hn_rpow : (5 / 4 : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hcast : (n : ℝ) = 2 * (k : ℝ) ^ 2 := by dsimp [n]; push_cast; ring
      rw [hcast, Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul hk_pos.le, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hsqrt2.le hk_pos.le
    exact Real.exp_le_exp.mpr (by linarith)
  have hn_pow_le : (n : ℝ) ^ (1 / 12 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have h1 : (n : ℝ) ^ (1 / 12 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact h1.trans_eq (by dsimp [n]; push_cast; ring)
  have hchain : C₁ * (Real.exp (-1) * Real.exp (-(k : ℝ))) ≤
      C₂ * Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) * (2 * (k : ℝ) ^ 2) := by
    calc C₁ * (Real.exp (-1) * Real.exp (-(k : ℝ)))
        ≤ C₁ * Real.exp (-((k ^ 2 + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlow_exp hC₁_pos.le
      _ ≤ preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n 0 := hl_n
      _ ≤ C₂ * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 12 : ℝ) := hu_n
      _ ≤ C₂ * Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) * (2 * (k : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hup_exp hC₂_pos.le) hn_pow_le
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hratio : Real.exp ((k : ℝ) / 4) ≤ K * (2 * (k : ℝ) ^ 2) := by
    have hmul : C₁ * Real.exp (-1) * Real.exp ((k : ℝ) / 4) ≤
        C₂ * (2 * (k : ℝ) ^ 2) := by
      have hre : Real.exp ((k : ℝ) / 4) =
          Real.exp (-(k : ℝ)) * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hre2 : Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) = 1 := by
        rw [← Real.exp_add, show -(5 / 4 : ℝ) * (k : ℝ) + (5 / 4 : ℝ) * (k : ℝ) = 0 by ring,
          Real.exp_zero]
      calc C₁ * Real.exp (-1) * Real.exp ((k : ℝ) / 4)
          = (C₁ * (Real.exp (-1) * Real.exp (-(k : ℝ)))) * Real.exp ((5 / 4 : ℝ) * (k : ℝ)) := by
              rw [hre]; ring
        _ ≤ (C₂ * Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) * (2 * (k : ℝ) ^ 2)) *
              Real.exp ((5 / 4 : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hchain (Real.exp_pos _).le
        _ = C₂ * (Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) * Real.exp ((5 / 4 : ℝ) * (k : ℝ))) *
              (2 * (k : ℝ) ^ 2) := by ring
        _ = C₂ * (2 * (k : ℝ) ^ 2) := by rw [hre2, mul_one]
    have hdiv_le : Real.exp ((k : ℝ) / 4) ≤ (C₂ * (2 * (k : ℝ) ^ 2)) / (C₁ * Real.exp (-1)) :=
      (le_div_iff₀' (mul_pos hC₁_pos (Real.exp_pos (-1)))).mpr hmul
    refine hdiv_le.trans_eq ?_
    dsimp [K]
    rw [Real.exp_neg]
    field_simp [hC₁_pos.ne', (Real.exp_pos 1).ne']
  have hexp_cube : ((k : ℝ) / 12) ^ 3 ≤ Real.exp ((k : ℝ) / 4) := by
    have h1 : (k : ℝ) / 12 ≤ Real.exp ((k : ℝ) / 12) := by
      linarith [Real.add_one_le_exp ((k : ℝ) / 12)]
    have h3 : ((k : ℝ) / 12) ^ 3 ≤ (Real.exp ((k : ℝ) / 12)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    refine h3.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hpoly : (k : ℝ) ^ 3 ≤ (3456 * K) * (k : ℝ) ^ 2 := by
    have hdiv3 : ((k : ℝ) ^ 3) / 1728 = ((k : ℝ) / 12) ^ 3 := by ring
    linarith
  have hk_le : (k : ℝ) ≤ 3456 * K := by
    nlinarith [sq_pos_of_pos hk_pos, show (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 by ring]
  linarith

/-- **Section 3 erratum disproof (`\label{shs}`, `main.tex:520`)**: with `p = 3/2`, `q = 2`,
`γ = 1`, `μ = 1`, the unhalved upper bound `Λ_{n,m}(Λ U_p, L_q) ≤ C₂ * exp (-n)` fails along
`m = 0`, `n = 2 * k`. -/
theorem errata_theorem2_part5_unhalved_upper :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ (1 : ℝ))
    ¬ ∃ C₂ > 0, ∀ {n m : ℕ}, 1 ≤ n → m ≤ n →
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
        C₂ * Real.exp (-(n : ℝ) ^ (1 : ℝ)) := by
  intro p q lam
  rintro ⟨C₂, -, hup⟩
  obtain ⟨hp1, hp_top, hq1, hq_top, -, -, -, -⟩ := concrete_three_halves_two_facts
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨C₁, hC₁_pos, _, _, hbounds⟩ :=
    @theorem2_part5_exp_one_half p q hp_fact hq_fact hp1 hp_top hq1 hq_top 1 zero_lt_one
  let k : ℕ := Nat.ceil (max (C₂ / C₁) 0) + 1
  have hbound : C₁ * Real.exp (-((2 * k : ℕ) : ℝ) / 2) ≤
      C₂ * Real.exp (-((2 * k : ℕ) : ℝ) ^ (1 : ℝ)) := by
    have h1 := (hbounds (2 * k) 0).1
    have h2 := hup (n := 2 * k) (m := 0) (by omega) (Nat.zero_le _)
    simp only [neg_one_mul] at h1
    exact h1.trans h2
  have hcast : (-((2 * k : ℕ) : ℝ) / 2) = -(k : ℝ) := by push_cast; ring
  have hcast2 : (-((2 * k : ℕ) : ℝ) ^ (1 : ℝ)) = -(2 * (k : ℝ)) := by
    rw [Real.rpow_one]; push_cast; ring
  rw [hcast, hcast2] at hbound
  have hexp_le : Real.exp (k : ℝ) ≤ C₂ / C₁ := by
    have hprod : C₁ * Real.exp (k : ℝ) ≤ C₂ := by
      have hid1 : Real.exp (k : ℝ) = Real.exp (-(k : ℝ)) * Real.exp (2 * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hid2 : Real.exp (-(2 * (k : ℝ))) * Real.exp (2 * (k : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc C₁ * Real.exp (k : ℝ)
          = (C₁ * Real.exp (-(k : ℝ))) * Real.exp (2 * (k : ℝ)) := by rw [hid1]; ring
        _ ≤ (C₂ * Real.exp (-(2 * (k : ℝ)))) * Real.exp (2 * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
        _ = C₂ * (Real.exp (-(2 * (k : ℝ))) * Real.exp (2 * (k : ℝ))) := by ring
        _ = C₂ := by rw [hid2, mul_one]
    exact (le_div_iff₀' hC₁_pos).mpr hprod
  have hk_le : (k : ℝ) + 1 ≤ C₂ / C₁ := (Real.add_one_le_exp (k : ℝ)).trans hexp_le
  have hceil : C₂ / C₁ < (k : ℝ) := by
    have h1 : C₂ / C₁ ≤ max (C₂ / C₁) 0 := le_max_left _ _
    have h2 : max (C₂ / C₁) 0 ≤ Nat.ceil (max (C₂ / C₁) 0) := Nat.le_ceil _
    dsimp [k]; push_cast; linarith
  linarith

private lemma errata_even_quadratic_upper_aux {C₁ : ℝ} (hC₁_pos : 0 < C₁) :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ (2 : ℝ))
    ∃ k : ℕ, 1 ≤ k ∧
      preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * k) 0 <
        C₁ * Real.exp (-(k : ℝ) ^ (2 : ℝ)) := by
  intro p q lam
  obtain ⟨hp1, hp_top, hq1, hq_top, -, -, -, -⟩ := concrete_three_halves_two_facts
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨_, _, C₂, _, hbounds⟩ :=
    @theorem2_part5_exp_ge_one p q hp_fact hq_fact hp1 hp_top hq1 hq_top 2 1
      (by norm_num) zero_lt_one
  let k : ℕ := Nat.ceil (max (C₂ / C₁) 0) + 1
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  have hu := (hbounds (2 * k) 0).2
  have hdiv : (2 * k) / 2 + 1 = k + 1 := by omega
  rw [hdiv] at hu
  simp only [neg_one_mul] at hu
  have hexp_split : Real.exp (-((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) =
      Real.exp (-(k : ℝ) ^ (2 : ℝ)) * Real.exp (-(2 * (k : ℝ) + 1)) := by
    rw [← Real.exp_add]
    congr 1
    rw [Real.rpow_two, Real.rpow_two]
    push_cast
    ring
  have hratio : C₂ * Real.exp (-(2 * (k : ℝ) + 1)) < C₁ := by
    have hgt : C₂ / C₁ < 2 * (k : ℝ) + 2 := by
      have h1 : C₂ / C₁ ≤ max (C₂ / C₁) 0 := le_max_left _ _
      have h2 : max (C₂ / C₁) 0 ≤ Nat.ceil (max (C₂ / C₁) 0) := Nat.le_ceil _
      have hk_gt : C₂ / C₁ < (k : ℝ) := by dsimp [k]; push_cast; linarith
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hexp_gt : C₂ / C₁ < Real.exp (2 * (k : ℝ) + 1) :=
      lt_of_lt_of_le hgt (by linarith [Real.add_one_le_exp (2 * (k : ℝ) + 1)])
    have hmul := (div_lt_iff₀' hC₁_pos).mp hexp_gt
    have hpos : 0 < Real.exp (2 * (k : ℝ) + 1) := Real.exp_pos _
    calc C₂ * Real.exp (-(2 * (k : ℝ) + 1))
        = C₂ / Real.exp (2 * (k : ℝ) + 1) := by rw [Real.exp_neg, div_eq_mul_inv]
      _ < C₁ := (div_lt_iff₀ hpos).mpr hmul
  calc preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * k) 0
      ≤ C₂ * Real.exp (-((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) := hu
    _ = (C₂ * Real.exp (-(2 * (k : ℝ) + 1))) * Real.exp (-(k : ℝ) ^ (2 : ℝ)) := by
        rw [hexp_split]; ring
    _ < C₁ * Real.exp (-(k : ℝ) ^ (2 : ℝ)) :=
        mul_lt_mul_of_pos_right hratio (Real.exp_pos _)

/-- **Section 3 erratum disproof (`main.tex:664`, preabsolute width at `2 * n`)**: for `p = 3/2`,
`q = 2`, `γ = 2`, `μ = 1`, the lower bound `C₁ * exp (-n ^ 2) ≤ Λ_{2*n, 0}(Λ U_p, L_q)` fails
because `(k + 1) ^ 2 - k ^ 2 = 2 * k + 1 → ∞`. -/
theorem errata_theorem2_part5_unshifted_even_lower :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ (2 : ℝ))
    ¬ ∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
      C₁ * Real.exp (-(n : ℝ) ^ (2 : ℝ)) ≤
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) (2 * n) 0 := by
  intro p q lam
  rintro ⟨C₁, hC₁_pos, hlow⟩
  obtain ⟨k, hk1, hk_lt⟩ := errata_even_quadratic_upper_aux hC₁_pos
  linarith [hlow hk1]

/-- **Section 3 erratum disproof (`main.tex:664`, Gelfand width `d^{2*n}`)**: for `p = 3/2`,
`q = 2`, `γ = 2`, `μ = 1`, the claimed lower bound `C₁ * exp (-n ^ 2) ≤ d^{2*n}(Λ U_p, L_q)`
also fails, since `d^{2*n} ≤ Λ_{2*n, 0}`. -/
theorem errata_theorem2_part5_gelfand_even_lower :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-(k : ℝ) ^ (2 : ℝ))
    ¬ ∃ C₁ > 0, ∀ {n : ℕ}, 1 ≤ n →
      C₁ * Real.exp (-(n : ℝ) ^ (2 : ℝ)) ≤
        Metric.setGelfandWidth ℝ (unshiftedMultiplierClass lam p q) (2 * n) := by
  intro p q lam
  rintro ⟨C₁, hC₁_pos, hlow⟩
  obtain ⟨hp1, hp_top, hq1, -, -, -, -, -⟩ := concrete_three_halves_two_facts
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨T, hT, -⟩ :=
    @exists_tendsto_truncMultiplierCLM_exp_ge_one p q hp_fact hq_fact hp1 hp_top 2 1
      (by norm_num) zero_lt_one 0
  have hlam_eq : lam = fun k : ℕ ↦ Real.exp (-1 * (k : ℝ) ^ (2 : ℝ)) := by
    ext k; dsimp [lam]; simp only [neg_one_mul]
  have hbdd : Bornology.IsBounded (unshiftedMultiplierClass lam p q) := by
    rw [hlam_eq, unshiftedMultiplierClass_def]
    exact (isCompact_multiplierClass hp1 hp_top hT).isBounded
  obtain ⟨k, hk1, hk_lt⟩ := errata_even_quadratic_upper_aux hC₁_pos
  have hgelf_le := gelfandWidth_le_preabsoluteLinearWidth hbdd (2 * k) 0
  linarith [hlow hk1, hgelf_le]

/-- Intended-domain non-vacuity witness for Theorem 2 Part 4 (`p = 3/2`, `q = 2`, `γ = 1/2`,
`μ = 1`): all hypotheses hold jointly on `CircleLp 2`, yielding `(1 - γ) * (1/p - 1/q) = 1/12` and
sharp two-sided infinite-smoothness bounds for all `n, m : ℕ`. -/
theorem intendedDomain_theorem2_part4_witness :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let γ : ℝ := 1 / 2
    let μ : ℝ := 1
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    1 < p ∧ p < q ∧ q ≤ 2 ∧ 0 < γ ∧ γ < 1 ∧ 0 < μ ∧
      (1 - γ) * (1 / p.toReal - 1 / q.toReal) = 1 / 12 ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
        C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
          preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
          C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) *
            ((n / 2 + 1 : ℕ) : ℝ) ^ (1 / 12 : ℝ) := by
  let p : ℝ≥0∞ := 3 / 2
  let q : ℝ≥0∞ := 2
  obtain ⟨hp1, -, hq1, hq_top, hpq, hq2, hp_real, hq_real⟩ := concrete_three_halves_two_facts
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hexp_val : (1 - (1 / 2 : ℝ)) * (1 / p.toReal - 1 / q.toReal) = 1 / 12 := by
    rw [hp_real, hq_real]; norm_num
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    @theorem2_part4_exp_subone p q hp_fact hq_fact hp1 hpq.le hq_top (1 / 2) 1
      (by norm_num) (by norm_num) zero_lt_one
  refine ⟨hp1, hpq, hq2, by norm_num, by norm_num, zero_lt_one, hexp_val,
    C₁, hC₁, C₂, hC₂, fun n m ↦ ?_⟩
  have hb := hbounds n m
  rwa [hexp_val] at hb

/-- Intended-domain non-vacuity witness for Theorem 2 Part 5 (`p = 3/2`, `q = 2`, `γ = 2`,
`μ = 1`): all hypotheses hold jointly on `CircleLp 2`, yielding two-sided super-high smoothness
bounds `Λ_{n,m}(Λ U_{3/2}, L_2) ≍ exp (-((n / 2 + 1) ^ 2))` for all `n, m : ℕ`. -/
theorem intendedDomain_theorem2_part5_witness :
    let p : ℝ≥0∞ := 3 / 2
    let q : ℝ≥0∞ := 2
    let γ : ℝ := 2
    let μ : ℝ := 1
    let lam : ℕ → ℝ := fun k ↦ Real.exp (-μ * (k : ℝ) ^ γ)
    1 < p ∧ p < q ∧ q ≤ 2 ∧ 1 ≤ γ ∧ 0 < μ ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ (n m : ℕ),
        C₁ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) ≤
          preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ∧
        preabsoluteLinearWidth (CircleLp q) (unshiftedMultiplierClass lam p q) n m ≤
          C₂ * Real.exp (-μ * ((n / 2 + 1 : ℕ) : ℝ) ^ γ) := by
  let p : ℝ≥0∞ := 3 / 2
  let q : ℝ≥0∞ := 2
  obtain ⟨hp1, hp_top, hq1, hq_top, hpq, hq2, -, -⟩ := concrete_three_halves_two_facts
  have hp_fact : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq_fact : Fact (1 ≤ q) := ⟨hq1.le⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, hbounds⟩ :=
    @theorem2_part5_exp_ge_one p q hp_fact hq_fact hp1 hp_top hq1 hq_top 2 1
      (by norm_num) zero_lt_one
  exact ⟨hp1, hpq, hq2, by norm_num, zero_lt_one, C₁, hC₁, C₂, hC₂, hbounds⟩

end ExpErrataAndNonVacuity

end Papers.arxiv_2402_05475
