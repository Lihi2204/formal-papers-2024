module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Homogeneous
   Polynomials and the Generalized $q$-Exponential Operator", arXiv:2409.06878,
   https://arxiv.org/abs/2409.06878, DOI: https://doi.org/10.46298/cm.16723. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06878.QDifferentialOps
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3: Deformed Basic Hypergeometric Series, ${}_2\Phi_1$, and ${}_2\mathrm{F}_1$

Formalization of Section 3 (`cimart.tex:241-405`) of Ronald Orozco
López, *Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7):

1. Parameter specializations of ${}_r\Phi_s$ at $u = 1, q, q^2, \sqrt{q}$ and term ratios.
2. Convergence/divergence theorem (`cimart.tex:318-324`): counterexamples at $z = 0$ and for
   terminating series, repaired entire/disk/divergence theorems, and $1 + s - r \ne 0$ / $= 0$
   corollaries.
3. $\mathrm{e}_q(z, u) = {}_1\Phi_0(0; -; q, u, z)$, ${}_2\Phi_1$, $D_q^n {}_2\Phi_1$, and its
   $q$-difference equation (`eqn_qdiff_dbh`).
4. ${}_2\mathrm{F}_1(a, b; c; u, z)$, its functional-differential equation (`eqn_fdiff_hyp`) in
   direct and chain-rule forms, the classical $u = 1$ ODE, and formal $q \to 1$ limits.

## Source correspondence

* `cimart.tex:258-316`: `deformedBasicHypergeom_one_mid`,
  `deformedBasicHypergeom_snoc_zero_eq_basicHypergeom`, `deformedBasicHypergeom_sq_mul_eq`,
  `deformedBasicHypergeom_exton_eq`, `deformedBasicHypergeom_cpow_half_eq`,
  `deformedBasicHypergeomTerm_succ`, `deformedBasicHypergeomTerm_div`.
* `cimart.tex:318-324`: `deformedBasicHypergeom_div_cimart_false_at_zero`,
  `deformedBasicHypergeom_div_cimart_false_terminating`,
  `summable_norm_deformedBasicHypergeomTerm_of_norm_lt_one`,
  `deformedBasicHypergeom_entire_of_norm_lt_one`,
  `deformedBasicHypergeom_summable_of_norm_eq_one`,
  `deformedBasicHypergeom_not_summable_of_one_lt_norm`,
  `deformedBasicHypergeom_convergence_ne_zero`, `deformedBasicHypergeom_convergence_eq_zero`.
* `cimart.tex:327-388` (`eqn_def_he`, `eqn_qdiff_dbh`): `deformedQExp_eq_deformedPhi10`,
  `deformedPhi21_eq_tsum`, `iterate_chenLiuDeriv_deformedPhi21`, `deformedPhi21_qDiffEq`.
* `cimart.tex:389-405` (`eqn_fdiff_hyp`): `deformedHypergeom2F1`, `deformedHypergeom2F1_def`,
  `deformedHypergeom2F1_zero_right`, `deformedHypergeom2F1_one_mid`, `deformedHypergeom2F1_fdiffEq`,
  `deformedHypergeom2F1_fdiffEq_chain`, `deformedHypergeom2F1_ode_one_mid`,
  `tendsto_deformedPhi21_ratio_nhds_one`, `tendsto_deformedPhi21_qDiffEq_coeffs_nhds_one`.

## Formalization Notes

* `cimart.tex:318-324`: the divergence claim for $\lvert u q^{1 + s - r} \rvert > 1$ omits
  $z \ne 0$ and non-termination ($a_i q^k \ne 1$), and $u = 0$ is also entire; refuted in
  `deformedBasicHypergeom_div_cimart_false_at_zero` and
  `deformedBasicHypergeom_div_cimart_false_terminating`, and repaired in the convergence theorems.
-/

public section

namespace Papers.arxiv_2409_06878

section SpecializationsAndRatios

/-- Specialization at $u = 1$ (`cimart.tex:258`):
${}_r\Phi_s(a; b; q, 1, z) = {}_r\phi_s(a; b; q, z)$. -/
theorem deformedBasicHypergeom_one_mid {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q 1 z = QCalculus.basicHypergeom a b q z :=
  QCalculus.deformedBasicHypergeom_one_left a b q z

/-- Specialization at $u = q$ (`cimart.tex:260-275`):
${}_{r + 1}\Phi_r(a_1, \dots, a_r, 0; b_1, \dots, b_r; q, q, z) =
{}_r\phi_r(a_1, \dots, a_r; b_1, \dots, b_r; q, -z)$. -/
theorem deformedBasicHypergeom_snoc_zero_eq_basicHypergeom {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    (a : Fin r → 𝕜) (b : Fin r → 𝕜) (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom (Fin.snoc a 0) b q q z =
      QCalculus.basicHypergeom a b q (-z) := by
  rw [QCalculus.deformedBasicHypergeom_def, QCalculus.basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def]
  have hsnoc : (∏ i : Fin (r + 1), TauCeti.qPochhammer (Fin.snoc a 0 i) q k) =
      ∏ i : Fin r, TauCeti.qPochhammer (a i) q k := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, TauCeti.qPochhammer_zero_left, mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc]
  have hexp0 : ((1 : ℤ) + (r : ℕ) - ((r + 1 : ℕ) : ℤ)) = 0 := by omega
  have hexp1 : ((1 : ℤ) + (r : ℕ) - (r : ℕ)) = 1 := by omega
  have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsnoc, hexp0, hexp1, zpow_zero, zpow_one, mul_one, neg_pow z k]
  calc q ^ (k.choose 2) *
        ((∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
          (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) * z ^ k)
      = (∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
          (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
          (((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (q ^ (k.choose 2) * z ^ k)) := by
        rw [h1, one_mul]; ring
    _ = _ := by ring

/-- Specialization at $u = q^2$ (`cimart.tex:276-292`):
${}_{r + 1}\Phi_r(a; b; q, q^2, q z) = {}_{r + 1}\phi_{r + 2}(a; b, 0, 0; q, q z)$. -/
theorem deformedBasicHypergeom_sq_mul_eq {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜) (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q (q ^ 2) (q * z) =
      QCalculus.basicHypergeom a (Fin.snoc (Fin.snoc b 0) 0) q (q * z) :=
  QCalculus.deformedBasicHypergeom_sq_mul_eq_basicHypergeom a b q z

/-- Exton specialization at $u = \sqrt{q}$ (`cimart.tex:293-310`). -/
theorem deformedBasicHypergeom_exton_eq {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    {a : Fin (r + 1) → 𝕜} {b : Fin r → 𝕜} {q sqq : 𝕜}
    {sa : Fin (r + 1) → 𝕜} {sb : Fin r → 𝕜} (hsq : sqq ^ 2 = q)
    (hsa : ∀ i, sa i ^ 2 = a i) (hsb : ∀ j, sb j ^ 2 = b j) (z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q sqq z =
      QCalculus.basicHypergeom
        (fun i : Fin (2 * (r + 1)) ↦
          if i.1 % 2 = 0 then sa ⟨i.1 / 2, by omega⟩ else -sa ⟨i.1 / 2, by omega⟩)
        (Fin.snoc (Fin.snoc (fun j : Fin (2 * r) ↦
          if j.1 % 2 = 0 then sb ⟨j.1 / 2, by omega⟩ else -sb ⟨j.1 / 2, by omega⟩) (-sqq)) 0)
        sqq (-z) :=
  QCalculus.deformedBasicHypergeom_exton_eq_basicHypergeom hsq hsa hsb z

/-- Complex principal square-root specialization of `deformedBasicHypergeom_exton_eq`. -/
theorem deformedBasicHypergeom_cpow_half_eq {r : ℕ} (a : Fin (r + 1) → ℂ) (b : Fin r → ℂ)
    (q z : ℂ) :
    QCalculus.deformedBasicHypergeom a b q (q ^ (1 / 2 : ℂ)) z =
      QCalculus.basicHypergeom
        (fun i : Fin (2 * (r + 1)) ↦
          if i.1 % 2 = 0 then a ⟨i.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)
          else -(a ⟨i.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)))
        (Fin.snoc (Fin.snoc (fun j : Fin (2 * r) ↦
          if j.1 % 2 = 0 then b ⟨j.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)
          else -(b ⟨j.1 / 2, by omega⟩ ^ (1 / 2 : ℂ))) (-(q ^ (1 / 2 : ℂ)))) 0)
        (q ^ (1 / 2 : ℂ)) (-z) :=
  @deformedBasicHypergeom_exton_eq ℂ _ r a b q (q ^ (1 / 2 : ℂ))
    (fun i ↦ a i ^ (1 / 2 : ℂ)) (fun j ↦ b j ^ (1 / 2 : ℂ))
    (by rw [← Complex.cpow_nat_mul]; norm_num)
    (fun i ↦ by rw [← Complex.cpow_nat_mul]; norm_num)
    (fun j ↦ by rw [← Complex.cpow_nat_mul]; norm_num) z

/-- Successor recurrence for the terms of ${}_r\Phi_s$ (`cimart.tex:314-316`):
$v_{n + 1} = u^n \frac{\prod_i (1 - a_i q^n)}{(1 - q^{n + 1}) \prod_j (1 - b_j q^n)}
(-q^n)^{1 + s - r} z \cdot v_n$. -/
theorem deformedBasicHypergeomTerm_succ {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) {q : 𝕜} (hq0 : q ≠ 0 ∨ r ≤ s + 1) (u z : 𝕜) (n : ℕ) :
    QCalculus.deformedBasicHypergeomTerm a b q u z (n + 1) =
      u ^ n *
        ((∏ i : Fin r, (1 - a i * q ^ n)) /
          ((1 - q ^ (n + 1)) * ∏ j : Fin s, (1 - b j * q ^ n))) *
        (-q ^ n) ^ ((1 : ℤ) + s - r) * z *
        QCalculus.deformedBasicHypergeomTerm a b q u z n := by
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  have hnum : (∏ i : Fin r, TauCeti.qPochhammer (a i) q (n + 1)) =
      (∏ i : Fin r, TauCeti.qPochhammer (a i) q n) * ∏ i : Fin r, (1 - a i * q ^ n) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ TauCeti.qPochhammer_succ (a i) q n
  have hden : (∏ j : Fin s, TauCeti.qPochhammer (b j) q (n + 1)) =
      (∏ j : Fin s, TauCeti.qPochhammer (b j) q n) * ∏ j : Fin s, (1 - b j * q ^ n) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ TauCeti.qPochhammer_succ (b j) q n
  have hzpow : ((-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1).choose 2)) ^ ((1 : ℤ) + s - r) =
      ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) ^ ((1 : ℤ) + s - r) *
        (-q ^ n) ^ ((1 : ℤ) + s - r) := by
    rw [show (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1).choose 2) =
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (-q ^ n) by
      rw [hch, pow_add q (n.choose 2) n, pow_succ (-1 : 𝕜) n]; ring]
    rcases hq0 with _ | hrs
    · exact mul_zpow _ _ _
    · have hnn : 0 ≤ (1 : ℤ) + s - r := by omega
      lift (1 : ℤ) + s - r to ℕ using hnn with d
      simp only [zpow_natCast, mul_pow]
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.deformedBasicHypergeomTerm_def,
    QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, hzpow, hch, pow_add u,
    hnum, hden, TauCeti.qPochhammer_succ q q n, ← pow_succ' q n, pow_succ z n]
  rw [show TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) *
      ((∏ j : Fin s, TauCeti.qPochhammer (b j) q n) * ∏ j : Fin s, (1 - b j * q ^ n)) =
      (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n) *
        ((1 - q ^ (n + 1)) * ∏ j : Fin s, (1 - b j * q ^ n)) by ring, ← div_mul_div_comm]
  ring

/-- Quotient ratio $v_{n + 1} / v_n$ (`cimart.tex:314-316`) when $v_n \ne 0$. -/
theorem deformedBasicHypergeomTerm_div {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) {q u z : 𝕜} (hq0 : q ≠ 0) (hu0 : u ≠ 0) (hz0 : z ≠ 0)
    (n : ℕ) (hqq : ∀ k < n, 1 - q ^ (k + 1) ≠ 0)
    (ha : ∀ i : Fin r, ∀ k < n, 1 - a i * q ^ k ≠ 0)
    (hb : ∀ j : Fin s, ∀ k < n, 1 - b j * q ^ k ≠ 0) :
    QCalculus.deformedBasicHypergeomTerm a b q u z (n + 1) /
        QCalculus.deformedBasicHypergeomTerm a b q u z n =
      u ^ n *
        ((∏ i : Fin r, (1 - a i * q ^ n)) /
          ((1 - q ^ (n + 1)) * ∏ j : Fin s, (1 - b j * q ^ n))) *
        (-q ^ n) ^ ((1 : ℤ) + s - r) * z := by
  have hvn_ne : QCalculus.deformedBasicHypergeomTerm a b q u z n ≠ 0 := by
    rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
    have ha_p : (∏ i : Fin r, TauCeti.qPochhammer (a i) q n) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk ↦ (sub_ne_zero.mp (ha i k hk)).symm
    have hq_p : TauCeti.qPochhammer q q n ≠ 0 := TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk ↦ by
      rw [← pow_succ' q k]; exact (sub_ne_zero.mp (hqq k hk)).symm
    have hb_p : (∏ j : Fin s, TauCeti.qPochhammer (b j) q n) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk ↦ (sub_ne_zero.mp (hb j k hk)).symm
    have hmid : (-1 : 𝕜) ^ n * q ^ (n.choose 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
    exact mul_ne_zero (pow_ne_zero _ hu0) (mul_ne_zero (mul_ne_zero
      (div_ne_zero ha_p (mul_ne_zero hq_p hb_p)) (zpow_ne_zero _ hmid)) (pow_ne_zero _ hz0))
  rw [deformedBasicHypergeomTerm_succ a b (Or.inl hq0) u z n, mul_div_cancel_right₀ _ hvn_ne]

end SpecializationsAndRatios

section ConvergenceTheorem

/-- Counterexample 1 to `cimart.tex:318-324`: when $1 + s - r = 0$, $0 < \lvert q \rvert < 1$,
and $\lvert u \rvert > 1$, the series still converges at $z = 0$. -/
theorem deformedBasicHypergeom_div_cimart_false_at_zero :
    (0 : ℝ) < ‖(1 / 2 : ℝ)‖ ∧ ‖(1 / 2 : ℝ)‖ < 1 ∧ 1 < ‖(2 : ℝ)‖ ∧
      Summable (QCalculus.deformedBasicHypergeomTerm ![(1 / 2 : ℝ)] ![] (1 / 2) 2 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_⟩
  rw [Finset.mem_singleton] at hn
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    zero_pow hn, mul_zero, mul_zero]

/-- Counterexample 2 to `cimart.tex:318-324`: even for $z \ne 0$, $1 + s - r = 0$,
$0 < \lvert q \rvert < 1$, and $\lvert u \rvert > 1$, a terminating series ($a_0 = 1$) converges. -/
theorem deformedBasicHypergeom_div_cimart_false_terminating :
    (0 : ℝ) < ‖(1 / 2 : ℝ)‖ ∧ ‖(1 / 2 : ℝ)‖ < 1 ∧ 1 < ‖(2 : ℝ)‖ ∧ (1 : ℝ) ≠ 0 ∧
      Summable (QCalculus.deformedBasicHypergeomTerm ![(1 : ℝ)] ![] (1 / 2) 2 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, one_ne_zero,
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_⟩
  rw [Finset.mem_singleton] at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_one_left_succ, zero_div,
    zero_mul, zero_mul, mul_zero]

private lemma tendsto_qPochhammer_ratio {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ (∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k))
      Filter.atTop
      (nhds ((∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
        (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q))) := by
  have hnum := tendsto_finsetProd (Finset.univ : Finset (Fin r))
    fun i _ ↦ TauCeti.tendsto_qPochhammer hq (a i)
  have hden := (TauCeti.tendsto_qPochhammer hq q).mul
    (tendsto_finsetProd (Finset.univ : Finset (Fin s))
      fun j _ ↦ TauCeti.tendsto_qPochhammer hq (b j))
  have hden_ne : TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ TauCeti.qPochhammerInf_ne_zero hq (hb j))
  exact hnum.div hden hden_ne

private lemma eventually_norm_qPochhammer_ratio_bound {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)‖ ≤ C := by
  set L := (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
    (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  filter_upwards [(tendsto_qPochhammer_ratio a hq hb).eventually
    (Metric.ball_mem_nhds L one_pos)] with k hk
  rw [dist_eq_norm] at hk
  exact (norm_le_norm_sub_add _ L).trans (by linarith)

private lemma norm_deformedBasicHypergeomTerm_eq {𝕜 : Type*} [NormedField 𝕜] {r s : ℕ}
    (a : Fin r → 𝕜) (b : Fin s → 𝕜) {q u z : 𝕜} (hq0 : (1 : ℤ) + s - r < 0 → q ≠ 0) (n : ℕ) :
    ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖ =
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
        (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n)‖ *
        (‖u * q ^ ((1 : ℤ) + s - r)‖ ^ (n.choose 2) * ‖z‖ ^ n) := by
  have hneg : ‖(-1 : 𝕜) ^ n * q ^ (n.choose 2)‖ = ‖q‖ ^ (n.choose 2) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  have hpow : (‖q‖ ^ (n.choose 2)) ^ ((1 : ℤ) + s - r) =
      (‖q‖ ^ ((1 : ℤ) + s - r)) ^ (n.choose 2) := by
    rcases le_or_gt 0 ((1 : ℤ) + s - r) with hd | hd
    · lift (1 : ℤ) + s - r to ℕ using hd with d; simp only [zpow_natCast, pow_right_comm]
    · have _ := hq0 hd
      rw [← zpow_natCast (‖q‖) (n.choose 2), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_zpow, hneg, hpow]
  set P : ℝ := ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
    (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n)‖
  calc ‖u‖ ^ n.choose 2 * (P * (‖q‖ ^ ((1 : ℤ) + s - r)) ^ n.choose 2 * ‖z‖ ^ n)
      = P * ((‖u‖ ^ n.choose 2 * (‖q‖ ^ ((1 : ℤ) + s - r)) ^ n.choose 2) * ‖z‖ ^ n) := by ring
    _ = P * (‖u * q ^ ((1 : ℤ) + s - r)‖ ^ n.choose 2 * ‖z‖ ^ n) := by
        rw [← mul_pow, ← norm_zpow, ← norm_mul]

private lemma summable_real_pow_choose_two_mul_pow (p : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ (k + 1 : ℝ) ^ p * ρ ^ (k.choose 2) * R ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ p * ρ ^ k * R)
      Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, add_comm] using
        (tendsto_add_mul_div_add_mul_atTop_nhds (2 : ℝ) 1 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
    simpa using (((hnat.pow p).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1))).mul_const R
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ (k + 1 : ℝ) ^ p * ρ ^ (k.choose 2) * R ^ k := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  push_cast
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  calc ((k : ℝ) + 1 + 1) ^ p * (ρ ^ (k.choose 2) * ρ ^ k) * (R ^ k * R)
      = (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p * ρ ^ k * R *
          ((k + 1 : ℝ) ^ p * ρ ^ (k.choose 2) * R ^ k) := by
        rw [div_pow]; field_simp [hk1]; ring
    _ ≤ (1 / 2) * ((k + 1 : ℝ) ^ p * ρ ^ (k.choose 2) * R ^ k) :=
        mul_le_mul_of_nonneg_right hk.le hnn

private lemma hasDerivAt_power_series_on_ball {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖c (n + 1)‖ * r ^ n) {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (fun t : ℂ ↦ ∑' n : ℕ, c n * t ^ n)
      (∑' n : ℕ, (n + 1 : ℂ) * c (n + 1) * z ^ n) z := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * ‖c n‖ * r ^ (n - 1)
  have hu : Summable u := (summable_nat_add_iff 1).mp <| hsum.congr fun n ↦ by simp [u]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hr
  have hbound : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖c n * ((n : ℂ) * y ^ (n - 1))‖ ≤ u n := fun n y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hpow : ‖y‖ ^ (n - 1) ≤ r ^ (n - 1) := pow_le_pow_left₀ (norm_nonneg y) hy.le _
    calc ‖c n‖ * ((n : ℝ) * ‖y‖ ^ (n - 1)) = ((n : ℝ) * ‖c n‖) * ‖y‖ ^ (n - 1) := by ring
      _ ≤ ((n : ℝ) * ‖c n‖) * r ^ (n - 1) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hs0 : Summable fun n : ℕ ↦ c n * (0 : ℂ) ^ n :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn; rw [zero_pow hn, mul_zero]
  have hder := hasDerivAt_tsum_of_isPreconnected (y₀ := (0 : ℂ)) hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (c n)) hbound h0_mem hs0 hz_mem
  have hs_z : Summable fun n : ℕ ↦ c n * ((n : ℂ) * z ^ (n - 1)) :=
    Summable.of_norm_bounded hu fun n ↦ hbound n z hz_mem
  rw [hs_z.tsum_eq_zero_add] at hder
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel] at hder
  exact hder.congr_deriv (tsum_congr fun n ↦ by push_cast; ring)

/-- Absolute summability of ${}_r\Phi_s$ for $\lVert q \rVert < 1$ and
$\lVert u q^{1 + s - r} \rVert < 1$ over any complete normed field `𝕜` (`cimart.tex:318-324`). -/
theorem summable_norm_deformedBasicHypergeomTerm_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q u : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) (hq0 : (1 : ℤ) + s - r < 0 → q ≠ 0)
    (huq : ‖u * q ^ ((1 : ℤ) + s - r)‖ < 1) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖ := by
  obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_bound a hq hb
  have hsum : Summable fun n : ℕ ↦ C * (‖u * q ^ ((1 : ℤ) + s - r)‖ ^ (n.choose 2) * ‖z‖ ^ n) :=
    ((summable_real_pow_choose_two_mul_pow 0 (norm_nonneg _) huq ‖z‖
      (norm_nonneg z)).mul_left C).congr fun n ↦ by simp only [pow_zero, one_mul]
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with n hn
  rw [norm_norm, norm_deformedBasicHypergeomTerm_eq a b hq0 n]
  gcongr

/-- Repaired entire convergence theorem for ${}_r\Phi_s$ over $\mathbb{C}$ (`cimart.tex:318-324`):
when $\lVert q \rVert < 1$, $b_j q^k \ne 1$, and $\lVert u q^{1 + s - r} \rVert < 1$ (including
$u = 0$), the series is absolutely summable everywhere and defines an entire function on
$\mathbb{C}$. -/
theorem deformedBasicHypergeom_entire_of_norm_lt_one {r s : ℕ} (a : Fin r → ℂ) {b : Fin s → ℂ}
    {q u : ℂ} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hq0 : (1 : ℤ) + s - r < 0 → q ≠ 0) (huq : ‖u * q ^ ((1 : ℤ) + s - r)‖ < 1) :
    (∀ z : ℂ, Summable fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖) ∧
      Differentiable ℂ (fun z : ℂ ↦ QCalculus.deformedBasicHypergeom a b q u z) := by
  refine ⟨fun z ↦ summable_norm_deformedBasicHypergeomTerm_of_norm_lt_one a hq hb hq0 huq z, ?_⟩
  intro z₀
  let c : ℕ → ℂ := fun n ↦ u ^ (n.choose 2) *
    ((∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
      (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n)) *
    ((-1 : ℂ) ^ n * q ^ (n.choose 2)) ^ ((1 : ℤ) + s - r)
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_bound a hq hb
  have hsum_deriv : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖c (n + 1)‖ * R ^ n := by
    have hshift : Summable fun n : ℕ ↦
        C * ((n + 2 : ℝ) * ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ ((n + 1).choose 2) * R ^ (n + 1)) :=
      (((summable_nat_add_iff 1).mpr
        (summable_real_pow_choose_two_mul_pow 1 (norm_nonneg _) huq R hR.le)).mul_left C).congr
        fun n ↦ by push_cast; simp only [pow_one]; ring
    refine Summable.of_norm_bounded_eventually (hshift.div_const R) ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
    refine ⟨N, fun n hn ↦ ?_⟩
    have hratio := hN (n + 1) (Nat.le_succ_of_le hn)
    have hnorm : ‖c (n + 1)‖ ≤ C * ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ ((n + 1).choose 2) := by
      have hterm := norm_deformedBasicHypergeomTerm_eq a b hq0 (u := u) (z := (1 : ℂ)) (n + 1)
      have hcn : ‖c (n + 1)‖ = ‖QCalculus.deformedBasicHypergeomTerm a b q u 1 (n + 1)‖ := by
        rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
        dsimp [c]; congr 1; ring
      rw [hcn, hterm, norm_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right hratio (by positivity)
    rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ hR]
    have h12 : (n + 1 : ℝ) ≤ n + 2 := by linarith
    calc (n + 1 : ℝ) * ‖c (n + 1)‖ * R ^ n * R
        = (n + 1 : ℝ) * ‖c (n + 1)‖ * R ^ (n + 1) := by rw [pow_succ]; ring
      _ ≤ (n + 2 : ℝ) * (C * ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ ((n + 1).choose 2)) * R ^ (n + 1) := by
          gcongr
      _ = _ := by ring
  have hfun : (fun z : ℂ ↦ QCalculus.deformedBasicHypergeom a b q u z) =
      fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n := funext fun z ↦ by
    rw [QCalculus.deformedBasicHypergeom_def]
    exact tsum_congr fun n ↦ by
      rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
      dsimp [c]; ring
  rw [hfun]
  exact (hasDerivAt_power_series_on_ball hR hsum_deriv (z := z₀) (by simp [R])).differentiableAt

/-- Convergence of ${}_r\Phi_s$ on the unit disk (`cimart.tex:318-324`): when $\lVert q \rVert < 1$,
$b_j q^k \ne 1$, $\lVert u q^{1 + s - r} \rVert = 1$, and $\lVert z \rVert < 1$, the series
converges absolutely. -/
theorem deformedBasicHypergeom_summable_of_norm_eq_one {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q u z : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) (hq0 : (1 : ℤ) + s - r < 0 → q ≠ 0)
    (huq : ‖u * q ^ ((1 : ℤ) + s - r)‖ = 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖) ∧
      Summable (QCalculus.deformedBasicHypergeomTerm a b q u z) := by
  obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_bound a hq hb
  have hs : Summable fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖ := by
    refine Summable.of_norm_bounded_eventually
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hC] with n hn
    rw [norm_norm, norm_deformedBasicHypergeomTerm_eq a b hq0 n, huq, one_pow, one_mul]
    gcongr
  exact ⟨hs, hs.of_norm⟩

/-- Repaired divergence theorem for ${}_r\Phi_s$ (`cimart.tex:318-324`): when
$0 < \lVert q \rVert < 1$, $1 < \lVert u q^{1 + s - r} \rVert$, $z \ne 0$, and the series is
well-defined and non-terminating ($a_i q^k \ne 1$, $b_j q^k \ne 1$), the series diverges. -/
theorem deformedBasicHypergeom_not_summable_of_one_lt_norm {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q u z : 𝕜}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha : ∀ i : Fin r, ∀ k : ℕ, a i * q ^ k ≠ 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (huq : 1 < ‖u * q ^ ((1 : ℤ) + s - r)‖) (hz : z ≠ 0) :
    ¬ Summable (QCalculus.deformedBasicHypergeomTerm a b q u z) := by
  intro hs
  set L := (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
    (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)
  have hL_ne : L ≠ 0 := div_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ TauCeti.qPochhammerInf_ne_zero hq1 (ha i))
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ TauCeti.qPochhammerInf_ne_zero hq1 (hb j)))
  have hL_pos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL_ne)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖z‖⁻¹) huq
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hMz : (1 : ℝ) ≤ ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ M * ‖z‖ := by
    calc (1 : ℝ) = ‖z‖⁻¹ * ‖z‖ := (inv_mul_cancel₀ hz_pos.ne').symm
      _ ≤ ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ M * ‖z‖ := by gcongr
  have hratio := (tendsto_qPochhammer_ratio a hq1 hb).eventually (Metric.ball_mem_nhds L hL_pos)
  have hzero := (tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero).eventually
    (gt_mem_nhds hL_pos)
  obtain ⟨n, hn_ratio, hn_zero, hn_ge⟩ :=
    (hratio.and (hzero.and (Filter.eventually_ge_atTop (2 * M + 1)))).exists
  rw [dist_eq_norm] at hn_ratio
  have h_lb : ‖L‖ / 2 ≤
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
        (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n)‖ := by
    have htri := norm_le_norm_sub_add L ((∏ i : Fin r, TauCeti.qPochhammer (a i) q n) /
      (TauCeti.qPochhammer q q n * ∏ j : Fin s, TauCeti.qPochhammer (b j) q n))
    rw [norm_sub_rev] at htri; linarith
  have hch : M * n ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr <| by
      calc M * n * 2 = n * (2 * M) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  have h_geom : (1 : ℝ) ≤ ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ (n.choose 2) * ‖z‖ ^ n := by
    calc (1 : ℝ) = 1 ^ n := (one_pow n).symm
      _ ≤ (‖u * q ^ ((1 : ℤ) + s - r)‖ ^ M * ‖z‖) ^ n := pow_le_pow_left₀ zero_le_one hMz n
      _ = ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ (M * n) * ‖z‖ ^ n := by rw [mul_pow, ← pow_mul]
      _ ≤ ‖u * q ^ ((1 : ℤ) + s - r)‖ ^ (n.choose 2) * ‖z‖ ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ huq.le hch) (by positivity)
  have h_term : ‖L‖ / 2 ≤ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖ := by
    rw [norm_deformedBasicHypergeomTerm_eq a b (fun _ ↦ hq0) n]
    calc ‖L‖ / 2 = (‖L‖ / 2) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  linarith

/-- First case of the convergence theorem (`cimart.tex:321`): $1 + s - r \ne 0$. -/
theorem deformedBasicHypergeom_convergence_ne_zero {r s : ℕ} (a : Fin r → ℂ) {b : Fin s → ℂ}
    {q u : ℂ} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hrs : (1 : ℤ) + s - r ≠ 0) :
    ((0 < ‖u * q ^ ((1 : ℤ) + s - r)‖ ∧ ‖u * q ^ ((1 : ℤ) + s - r)‖ < 1) →
      (∀ z : ℂ, Summable fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖) ∧
        Differentiable ℂ (fun z : ℂ ↦ QCalculus.deformedBasicHypergeom a b q u z)) ∧
    (‖u * q ^ ((1 : ℤ) + s - r)‖ = 1 → ∀ {z : ℂ}, ‖z‖ < 1 →
      Summable (fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖) ∧
        Summable (QCalculus.deformedBasicHypergeomTerm a b q u z)) ∧
    ((∀ i : Fin r, ∀ k : ℕ, a i * q ^ k ≠ 1) → 1 < ‖u * q ^ ((1 : ℤ) + s - r)‖ →
      ∀ {z : ℂ}, z ≠ 0 → ¬ Summable (QCalculus.deformedBasicHypergeomTerm a b q u z)) := by
  have q_ne_zero_of_pos : 0 < ‖u * q ^ ((1 : ℤ) + s - r)‖ → q ≠ 0 := fun hpos hq0 ↦ by
    simp [hq0, zero_zpow _ hrs] at hpos
  refine ⟨fun ⟨hpos, hlt⟩ ↦ deformedBasicHypergeom_entire_of_norm_lt_one a hq hb
      (fun _ ↦ q_ne_zero_of_pos hpos) hlt,
    fun heq _ hz ↦ deformedBasicHypergeom_summable_of_norm_eq_one a hq hb
      (fun _ ↦ q_ne_zero_of_pos (heq.symm ▸ zero_lt_one)) heq hz,
    fun ha hgt _ hz ↦ deformedBasicHypergeom_not_summable_of_one_lt_norm a
      (q_ne_zero_of_pos (zero_lt_one.trans hgt)) hq ha hb hgt hz⟩

/-- Second case of the convergence theorem (`cimart.tex:322`): $1 + s - r = 0$. -/
theorem deformedBasicHypergeom_convergence_eq_zero {r s : ℕ} (a : Fin r → ℂ) {b : Fin s → ℂ}
    {q u : ℂ} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (hrs : (1 : ℤ) + s - r = 0) :
    (‖u‖ < 1 →
      (∀ z : ℂ, Summable fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖) ∧
        Differentiable ℂ (fun z : ℂ ↦ QCalculus.deformedBasicHypergeom a b q u z)) ∧
    (‖u‖ = 1 → ∀ {z : ℂ}, ‖z‖ < 1 →
      Summable (fun n : ℕ ↦ ‖QCalculus.deformedBasicHypergeomTerm a b q u z n‖) ∧
        Summable (QCalculus.deformedBasicHypergeomTerm a b q u z)) ∧
    (q ≠ 0 → (∀ i : Fin r, ∀ k : ℕ, a i * q ^ k ≠ 1) → 1 < ‖u‖ →
      ∀ {z : ℂ}, z ≠ 0 → ¬ Summable (QCalculus.deformedBasicHypergeomTerm a b q u z)) := by
  have hnotneg : ¬ (1 : ℤ) + s - r < 0 := by omega
  have huq : u * q ^ ((1 : ℤ) + s - r) = u := by rw [hrs, zpow_zero, mul_one]
  refine ⟨fun hu ↦ deformedBasicHypergeom_entire_of_norm_lt_one a hq hb
      (fun h ↦ absurd h hnotneg) (by rwa [huq]),
    fun hu _ hz ↦ deformedBasicHypergeom_summable_of_norm_eq_one a hq hb
      (fun h ↦ absurd h hnotneg) (by rwa [huq]) hz,
    fun hq0 ha hu _ hz ↦ deformedBasicHypergeom_not_summable_of_one_lt_norm a hq0 hq ha hb
      (by rwa [huq]) hz⟩

end ConvergenceTheorem

section DeformedPhi21

/-- Hypergeometric representation of the deformed $q$-exponential (`cimart.tex:327`):
$\mathrm{e}_q(z, u) = {}_1\Phi_0(0; -; q, u, z)$. -/
theorem deformedQExp_eq_deformedPhi10 {𝕜 : Type*} [NormedField 𝕜] (q u z : 𝕜) :
    QCalculus.deformedQExp q u z = QCalculus.deformedBasicHypergeom ![0] ![] q u z :=
  QCalculus.deformedQExp_eq_deformedBasicHypergeom_zero q u z

private noncomputable def phi21Coeff {𝕜 : Type*} [NormedField 𝕜] (a b c q u : 𝕜) (m : ℕ) : 𝕜 :=
  u ^ (m.choose 2) *
    (TauCeti.qPochhammer a q m * TauCeti.qPochhammer b q m /
      (TauCeti.qPochhammer c q m * TauCeti.qPochhammer q q m))

private lemma deformedPhi21Term_eq {𝕜 : Type*} [NormedField 𝕜] (a b c q u z : 𝕜) (n : ℕ) :
    QCalculus.deformedBasicHypergeomTerm ![a, b] ![c] q u z n =
      phi21Coeff a b c q u n * z ^ n := by
  rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def]
  simp only [Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = 0 from rfl, zpow_zero, mul_one, phi21Coeff]
  ring

/-- Explicit series definition of ${}_2\Phi_1(a, b; c; q, u, z)$ (`cimart.tex:336-343`,
`eqn_def_he`). -/
theorem deformedPhi21_eq_tsum {𝕜 : Type*} [NormedField 𝕜] (a b c q u z : 𝕜) :
    QCalculus.deformedBasicHypergeom ![a, b] ![c] q u z =
      ∑' n : ℕ, u ^ (n.choose 2) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n /
          (TauCeti.qPochhammer c q n * TauCeti.qPochhammer q q n)) * z ^ n := by
  rw [QCalculus.deformedBasicHypergeom_def]
  exact tsum_congr fun n ↦ deformedPhi21Term_eq a b c q u z n

private lemma deformedPhi21_hasSum_pow_on_ball {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a b c : 𝕜) {q u z : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    ∃ r : ℝ, 0 < r ∧ ‖z‖ < r ∧ ‖u * z‖ < r ∧
      (∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖phi21Coeff a b c q u m‖ * ‖t‖ ^ m) ∧
      (∀ t : 𝕜, ‖t‖ < r → QCalculus.deformedBasicHypergeom ![a, b] ![c] q u t =
        ∑' m : ℕ, phi21Coeff a b c q u m * t ^ m) := by
  obtain ⟨r, hr, hzr, hdom⟩ :=
    deformedQExp_radius_pos_and_bound (a := (1 : 𝕜)) (by simpa only [one_mul] using huz)
  have hu_le : ‖u‖ ≤ 1 := by rcases huz with hu | ⟨hu, _⟩ <;> [exact hu.le; exact hu]
  have huzr : ‖u * z‖ < r := by
    calc ‖u * z‖ = ‖u‖ * ‖z‖ := norm_mul u z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg z)
      _ < r := by rwa [one_mul]
  refine ⟨r, hr, hzr, huzr, fun t ht ↦ ?_, fun t _ ↦ deformedPhi21_eq_tsum a b c q u t⟩
  have hdom' : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖t‖ < 1) := by simpa only [one_mul] using hdom t ht
  refine (QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ rfl ![a, b]
    (b := ![c]) hq (fun _ k ↦ by simpa using hc k) hdom').congr fun m ↦ ?_
  rw [deformedPhi21Term_eq, norm_mul, norm_pow]

private lemma iterate_chenLiuDeriv_deformedPhi21_term {𝕜 : Type*} [NormedField 𝕜]
    (a b c : 𝕜) {q u z : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (m n : ℕ) :
    QAnalogue.qBinom q (m + n) n * TauCeti.qPochhammer q q n *
        phi21Coeff a b c q u (m + n) * z ^ m =
      u ^ (n.choose 2) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n / TauCeti.qPochhammer c q n) *
        (phi21Coeff (a * q ^ n) (b * q ^ n) (c * q ^ n) q u m * (u ^ n * z) ^ m) := by
  have hcn : TauCeti.qPochhammer c q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hc k
  have hcmn : TauCeti.qPochhammer (c * q ^ n) q m ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by rw [mul_assoc, ← pow_add]; exact hc (n + k)
  have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hqmn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + n)
  have hbin : QAnalogue.qBinom q (m + n) n * TauCeti.qPochhammer q q n =
      TauCeti.qPochhammer q q (m + n) / TauCeti.qPochhammer q q m := by
    have hm := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_left n m)
    rw [Nat.add_sub_cancel] at hm
    exact eq_div_of_mul_eq hqm (by linear_combination hm)
  have hadd : m + n = n + m := Nat.add_comm m n
  have ha_mn : TauCeti.qPochhammer a q (m + n) =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (a * q ^ n) q m := by
    rw [hadd, TauCeti.qPochhammer_add]
  have hb_mn : TauCeti.qPochhammer b q (m + n) =
      TauCeti.qPochhammer b q n * TauCeti.qPochhammer (b * q ^ n) q m := by
    rw [hadd, TauCeti.qPochhammer_add]
  have hc_mn : TauCeti.qPochhammer c q (m + n) =
      TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c * q ^ n) q m := by
    rw [hadd, TauCeti.qPochhammer_add]
  have hu_mn : u ^ ((m + n).choose 2) =
      u ^ (n.choose 2) * u ^ (m.choose 2) * (u ^ n) ^ m := by
    rw [hadd, choose_two_add n m, pow_add u, pow_add u, ← pow_mul u n m]
  rw [hbin, phi21Coeff, phi21Coeff, ha_mn, hb_mn, hc_mn, hu_mn, mul_pow (u ^ n) z m]
  set qa := TauCeti.qPochhammer a q n
  set qb := TauCeti.qPochhammer b q n
  set qc := TauCeti.qPochhammer c q n
  set qam := TauCeti.qPochhammer (a * q ^ n) q m
  set qbm := TauCeti.qPochhammer (b * q ^ n) q m
  set qcm := TauCeti.qPochhammer (c * q ^ n) q m
  set qqm := TauCeti.qPochhammer q q m
  set qqmn := TauCeti.qPochhammer q q (m + n)
  have hcn' : qc ≠ 0 := hcn
  have hcmn' : qcm ≠ 0 := hcmn
  have hqm' : qqm ≠ 0 := hqm
  have hqmn' : qqmn ≠ 0 := hqmn
  field_simp [hcn', hcmn', hqm', hqmn']

/-- Iterated $q$-derivative of ${}_2\Phi_1$ (`cimart.tex:345-359`):
$D_q^n\,{}_2\Phi_1(a, b; c; q, u, z) = u^{\binom{n}{2}} \frac{(a, b; q)_n}{(c; q)_n}
{}_2\Phi_1(a q^n, b q^n; c q^n; q, u, u^n z)$. -/
theorem iterate_chenLiuDeriv_deformedPhi21 {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] (a b c : 𝕜) {q u z : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) (n : ℕ) :
    (QCalculus.chenLiuDeriv q)^[n]
        (fun t ↦ QCalculus.deformedBasicHypergeom ![a, b] ![c] q u t) z =
      u ^ (n.choose 2) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n / TauCeti.qPochhammer c q n) *
        QCalculus.deformedBasicHypergeom ![a * q ^ n, b * q ^ n] ![c * q ^ n] q u (u ^ n * z) := by
  obtain ⟨r, hr, hzr, _, hsum, hf⟩ := deformedPhi21_hasSum_pow_on_ball a b c hq hc huz
  rw [(QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf n).2 z hzr,
    deformedPhi21_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  change QAnalogue.qBinom q (m + n) n * TauCeti.qPochhammer q q n *
      phi21Coeff a b c q u (m + n) * z ^ m =
    u ^ (n.choose 2) *
      (TauCeti.qPochhammer a q n * TauCeti.qPochhammer b q n / TauCeti.qPochhammer c q n) *
      (phi21Coeff (a * q ^ n) (b * q ^ n) (c * q ^ n) q u m * (u ^ n * z) ^ m)
  exact iterate_chenLiuDeriv_deformedPhi21_term a b c hq hc m n

private lemma qBinom_succ_one_mul_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) :
    QAnalogue.qBinom q (m + 1) 1 * TauCeti.qPochhammer q q 1 = 1 - q ^ (m + 1) := by
  have hm := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_left 1 m)
  rw [Nat.add_sub_cancel, TauCeti.qPochhammer_succ q q m, ← pow_succ' q m] at hm
  exact mul_right_cancel₀ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m)
    (by linear_combination hm)

private lemma qBinom_add_two_mul_qPochhammer {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m : ℕ) :
    QAnalogue.qBinom q (m + 2) 2 * TauCeti.qPochhammer q q 2 =
      (1 - q ^ (m + 1)) * (1 - q ^ (m + 2)) := by
  have hm := QCalculus.qBinom_mul_qPochhammer_mul_qPochhammer q (Nat.le_add_left 2 m)
  rw [Nat.add_sub_cancel, show m + 2 = (m + 1) + 1 by omega, TauCeti.qPochhammer_succ q q (m + 1),
    TauCeti.qPochhammer_succ q q m, ← pow_succ' q m, ← pow_succ' q (m + 1)] at hm
  exact mul_right_cancel₀ (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m)
    (by linear_combination hm)

private lemma phi21Coeff_rec {𝕜 : Type*} [NormedField 𝕜] (a b c : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (u : 𝕜) (n : ℕ) :
    (1 - q ^ (n + 1)) * (1 - c * q ^ n) * phi21Coeff a b c q u (n + 1) =
      u ^ n * (1 - a * q ^ n) * (1 - b * q ^ n) * phi21Coeff a b c q u n := by
  have hc_ne : TauCeti.qPochhammer c q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hc k
  have hq_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have hch : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
  have hcq : 1 - c * q ^ n ≠ 0 := sub_ne_zero.mpr (hc n).symm
  have hqq : 1 - q ^ (n + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
  simp only [phi21Coeff, hch, pow_add u, TauCeti.qPochhammer_succ a q n,
    TauCeti.qPochhammer_succ b q n, TauCeti.qPochhammer_succ c q n,
    TauCeti.qPochhammer_succ q q n, ← pow_succ' q n]
  field_simp [hc_ne, hq_ne, hcq, hqq]

private lemma qDiffEq_summable_shifted {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {q w : 𝕜} (hq : ‖q‖ < 1) {v : ℕ → 𝕜} {r : ℝ} (hr : 0 < r) (hwr : ‖w‖ < r)
    (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖v m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, v m * t ^ m) :
    Summable (fun m : ℕ ↦ (1 - q ^ (m + 1)) * v (m + 1) * w ^ m) ∧
      Summable (fun m : ℕ ↦ (1 - q ^ (m + 1)) * (1 - q ^ (m + 2)) * v (m + 2) * w ^ m) := by
  have hd1 := QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf 1
  have hd2 := QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf 2
  refine ⟨(Summable.of_norm ((hd1.1 w hwr).congr fun m ↦ by rw [← norm_pow, ← norm_mul])).congr
      fun m ↦ by rw [qBinom_succ_one_mul_qPochhammer hq m],
    (Summable.of_norm ((hd2.1 w hwr).congr fun m ↦ by rw [← norm_pow, ← norm_mul])).congr
      fun m ↦ by rw [qBinom_add_two_mul_qPochhammer hq m]⟩

private lemma qDiffEq_lhs_part1 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (c : 𝕜) {q z : 𝕜} (hq : ‖q‖ < 1) {v : ℕ → 𝕜} {r : ℝ} (hr : 0 < r) (hzr : ‖z‖ < r)
    (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖v m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, v m * t ^ m) :
    Summable (fun n : ℕ ↦ (1 - q ^ (n + 1)) * (1 - c * q ^ n) * v (n + 1) * z ^ n) ∧
      c * z * (QCalculus.chenLiuDeriv q)^[2] f z + (1 - c) * QCalculus.chenLiuDeriv q f z =
        ∑' n : ℕ, (1 - q ^ (n + 1)) * (1 - c * q ^ n) * v (n + 1) * z ^ n := by
  have hd1 := (QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf 1).2 z hzr
  have hd2 := (QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf 2).2 z hzr
  obtain ⟨hs1, hs2⟩ := qDiffEq_summable_shifted hq hr hzr hsum hf
  let t1 : ℕ → 𝕜 := fun n ↦ c * (1 - q ^ n) * (1 - q ^ (n + 1)) * v (n + 1) * z ^ n
  let t2 : ℕ → 𝕜 := fun n ↦ (1 - c) * (1 - q ^ (n + 1)) * v (n + 1) * z ^ n
  have ht1 : Summable t1 := (summable_nat_add_iff 1).mp <|
    (hs2.mul_left (c * z)).congr fun m ↦ by dsimp [t1]; rw [pow_succ z m]; ring
  have ht2 : Summable t2 := (hs1.mul_left (1 - c)).congr fun m ↦ by dsimp [t2]; ring
  have h1 : c * z * (QCalculus.chenLiuDeriv q)^[2] f z = ∑' n : ℕ, t1 n := by
    rw [ht1.tsum_eq_zero_add]
    simp only [t1, pow_zero, sub_self, mul_zero, zero_mul, zero_add]
    rw [hd2, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [qBinom_add_two_mul_qPochhammer hq m, pow_succ z m]; ring
  have h2 : (1 - c) * QCalculus.chenLiuDeriv q f z = ∑' n : ℕ, t2 n := by
    change (1 - c) * (QCalculus.chenLiuDeriv q)^[1] f z = ∑' n : ℕ, t2 n
    rw [hd1, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp [t2]; rw [qBinom_succ_one_mul_qPochhammer hq m]; ring
  have hcomb : ∀ n : ℕ, t1 n + t2 n = (1 - q ^ (n + 1)) * (1 - c * q ^ n) * v (n + 1) * z ^ n :=
    fun n ↦ by dsimp [t1, t2]; ring
  refine ⟨(ht1.add ht2).congr hcomb, ?_⟩
  rw [h1, h2, ← ht1.tsum_add ht2]
  exact tsum_congr hcomb

private lemma qDiffEq_lhs_part2 {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a b : 𝕜) {q u z : 𝕜} (hq : ‖q‖ < 1) {v : ℕ → 𝕜} {r : ℝ} (hr : 0 < r) (huzr : ‖u * z‖ < r)
    (hsum : ∀ t : 𝕜, ‖t‖ < r → Summable fun m : ℕ ↦ ‖v m‖ * ‖t‖ ^ m)
    {f : 𝕜 → 𝕜} (hf : ∀ t : 𝕜, ‖t‖ < r → f t = ∑' m : ℕ, v m * t ^ m) :
    Summable (fun n : ℕ ↦ -(u ^ n * (1 - a * q ^ n) * (1 - b * q ^ n) * v n * z ^ n)) ∧
      -a * b * q * z ^ 2 * (QCalculus.chenLiuDeriv q)^[2] (fun t ↦ f (u * t)) z +
          ((1 - a) * (1 - b) - (1 - a * b * q)) * z *
            QCalculus.chenLiuDeriv q (fun t ↦ f (u * t)) z -
          (1 - a) * (1 - b) * f (u * z) =
        ∑' n : ℕ, -(u ^ n * (1 - a * q ^ n) * (1 - b * q ^ n) * v n * z ^ n) := by
  have hd1 := (QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf 1).2 (u * z) huzr
  have hd2 := (QCalculus.iterate_chenLiuDeriv_of_hasSum_pow hq.le hr hsum hf 2).2 (u * z) huzr
  obtain ⟨hs1u, hs2u⟩ := qDiffEq_summable_shifted hq hr huzr hsum hf
  have hs0u : Summable fun m : ℕ ↦ v m * (u * z) ^ m :=
    Summable.of_norm ((hsum (u * z) huzr).congr fun m ↦ by rw [← norm_pow, ← norm_mul])
  let t3 : ℕ → 𝕜 := fun n ↦
    -a * b * q * (1 - q ^ n) * (1 - q ^ (n - 1)) * v n * u ^ n * z ^ n
  let t4 : ℕ → 𝕜 := fun n ↦
    ((1 - a) * (1 - b) - (1 - a * b * q)) * (1 - q ^ n) * v n * u ^ n * z ^ n
  let t5 : ℕ → 𝕜 := fun n ↦ -(1 - a) * (1 - b) * v n * u ^ n * z ^ n
  have ht3 : Summable t3 := (summable_nat_add_iff 2).mp <|
    (hs2u.mul_left (-a * b * q * z ^ 2 * u ^ 2)).congr fun m ↦ by
      dsimp [t3]; rw [pow_add u m 2, pow_add z m 2, mul_pow u z m]; ring
  have ht4 : Summable t4 := (summable_nat_add_iff 1).mp <|
    (hs1u.mul_left (((1 - a) * (1 - b) - (1 - a * b * q)) * z * u)).congr fun m ↦ by
      dsimp [t4]; rw [pow_succ u m, pow_succ z m, mul_pow u z m]; ring
  have ht5 : Summable t5 :=
    (hs0u.mul_left (-(1 - a) * (1 - b))).congr fun m ↦ by dsimp [t5]; rw [mul_pow]; ring
  have h3 : -a * b * q * z ^ 2 * (QCalculus.chenLiuDeriv q)^[2] (fun t ↦ f (u * t)) z =
      ∑' n : ℕ, t3 n := by
    rw [ht3.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr ht3).tsum_eq_zero_add]
    simp only [t3, Nat.zero_sub, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_add]
    rw [QCalculus.iterate_chenLiuDeriv_comp_mul_left, hd2, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [qBinom_add_two_mul_qPochhammer hq m, show m + 1 + 1 - 1 = m + 1 by omega,
      show m + 1 + 1 = m + 2 by omega, pow_add u m 2, pow_add z m 2, mul_pow u z m]; ring
  have h4 : ((1 - a) * (1 - b) - (1 - a * b * q)) * z *
      QCalculus.chenLiuDeriv q (fun t ↦ f (u * t)) z = ∑' n : ℕ, t4 n := by
    rw [ht4.tsum_eq_zero_add]
    simp only [t4, pow_zero, sub_self, mul_zero, zero_mul, zero_add]
    change ((1 - a) * (1 - b) - (1 - a * b * q)) * z *
        (QCalculus.chenLiuDeriv q)^[1] (fun t ↦ f (u * t)) z = _
    rw [QCalculus.iterate_chenLiuDeriv_comp_mul_left, hd1, ← mul_assoc, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by
      rw [qBinom_succ_one_mul_qPochhammer hq m, pow_succ u m, pow_succ z m, mul_pow u z m]; ring
  have h5 : -(1 - a) * (1 - b) * f (u * z) = ∑' n : ℕ, t5 n := by
    rw [hf (u * z) huzr, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp [t5]; rw [mul_pow]; ring
  have hcomb : ∀ n : ℕ,
      t3 n + t4 n + t5 n = -(u ^ n * (1 - a * q ^ n) * (1 - b * q ^ n) * v n * z ^ n) := by
    rintro (_ | n)
    · simp [t3, t4, t5]; ring
    · dsimp [t3, t4, t5]; rw [pow_succ' q n]; ring
  refine ⟨((ht3.add ht4).add ht5).congr hcomb, ?_⟩
  rw [sub_eq_add_neg _ ((1 - a) * (1 - b) * _),
    show -((1 - a) * (1 - b) * f (u * z)) = -(1 - a) * (1 - b) * f (u * z) by ring,
    h3, h4, h5, ← ht3.tsum_add ht4, ← (ht3.add ht4).tsum_add ht5]
  exact tsum_congr hcomb

/-- $q$-difference equation satisfied by ${}_2\Phi_1(a, b; c; q, u, z)$ (`cimart.tex:361-388`,
`eqn_qdiff_dbh`). -/
theorem deformedPhi21_qDiffEq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (a b c : 𝕜) {q u z : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ k : ℕ, c * q ^ k ≠ 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    let f : 𝕜 → 𝕜 := fun t ↦ QCalculus.deformedBasicHypergeom ![a, b] ![c] q u t
    c * z * (QCalculus.chenLiuDeriv q)^[2] f z -
      a * b * q * z ^ 2 * (QCalculus.chenLiuDeriv q)^[2] (fun t ↦ f (u * t)) z +
      (1 - c) * QCalculus.chenLiuDeriv q f z +
      ((1 - a) * (1 - b) - (1 - a * b * q)) * z * QCalculus.chenLiuDeriv q (fun t ↦ f (u * t)) z -
      (1 - a) * (1 - b) * f (u * z) = 0 := by
  intro f
  obtain ⟨r, hr, hzr, huzr, hsum, hf⟩ := deformedPhi21_hasSum_pow_on_ball a b c hq hc huz
  obtain ⟨hs_p1, hp1⟩ := qDiffEq_lhs_part1 c hq hr hzr hsum hf
  obtain ⟨hs_p2, hp2⟩ := qDiffEq_lhs_part2 a b hq hr huzr hsum hf
  have hre : c * z * (QCalculus.chenLiuDeriv q)^[2] f z -
      a * b * q * z ^ 2 * (QCalculus.chenLiuDeriv q)^[2] (fun t ↦ f (u * t)) z +
      (1 - c) * QCalculus.chenLiuDeriv q f z +
      ((1 - a) * (1 - b) - (1 - a * b * q)) * z * QCalculus.chenLiuDeriv q (fun t ↦ f (u * t)) z -
      (1 - a) * (1 - b) * f (u * z) =
      (c * z * (QCalculus.chenLiuDeriv q)^[2] f z + (1 - c) * QCalculus.chenLiuDeriv q f z) +
      (-a * b * q * z ^ 2 * (QCalculus.chenLiuDeriv q)^[2] (fun t ↦ f (u * t)) z +
        ((1 - a) * (1 - b) - (1 - a * b * q)) * z * QCalculus.chenLiuDeriv q (fun t ↦ f (u * t)) z -
        (1 - a) * (1 - b) * f (u * z)) := by ring
  rw [hre, hp1, hp2, ← hs_p1.tsum_add hs_p2,
    show (fun n : ℕ ↦ (1 - q ^ (n + 1)) * (1 - c * q ^ n) * phi21Coeff a b c q u (n + 1) * z ^ n +
      -(u ^ n * (1 - a * q ^ n) * (1 - b * q ^ n) * phi21Coeff a b c q u n * z ^ n)) =
      fun _ ↦ (0 : 𝕜) from funext fun n ↦ by rw [phi21Coeff_rec a b c hq hc u n]; ring,
    tsum_zero]

end DeformedPhi21

section DeformedHypergeom2F1

/-- The $u$-deformed hypergeometric function
${}_2\mathrm{F}_1(a, b; c; u, z) = \sum_{n = 0}^\infty u^{\binom{n}{2}}
\frac{(a)_n (b)_n}{(c)_n} \frac{z^n}{n!}$ over $\mathbb{C}$ (`cimart.tex:395-403`). -/
noncomputable def deformedHypergeom2F1 (a b c u z : ℂ) : ℂ :=
  ∑' n : ℕ, u ^ (n.choose 2) * ordinaryHypergeometricCoefficient a b c n * z ^ n

/-- Explicit series definition of `deformedHypergeom2F1`. -/
theorem deformedHypergeom2F1_def (a b c u z : ℂ) :
    deformedHypergeom2F1 a b c u z =
      ∑' n : ℕ, u ^ (n.choose 2) * ordinaryHypergeometricCoefficient a b c n * z ^ n := by
  rfl

/-- Evaluation at $z = 0$: ${}_2\mathrm{F}_1(a, b; c; u, 0) = 1$. -/
@[simp, grind =]
theorem deformedHypergeom2F1_zero_right (a b c u : ℂ) :
    deformedHypergeom2F1 a b c u 0 = 1 := by
  rw [deformedHypergeom2F1_def, tsum_eq_single 0]
  · simp [ordinaryHypergeometricCoefficient]
  · intro n hn; rw [zero_pow hn, mul_zero]

/-- Specialization at $u = 1$ (`cimart.tex:404`):
${}_2\mathrm{F}_1(a, b; c; 1, z) = {}_2\mathrm{F}_1(a, b; c; z)$. -/
theorem deformedHypergeom2F1_one_mid (a b c z : ℂ) :
    deformedHypergeom2F1 a b c 1 z = ₂F₁ a b c z := by
  rw [deformedHypergeom2F1_def, ordinaryHypergeometric_eq_tsum]
  exact tsum_congr fun n ↦ by simp [smul_eq_mul]

private lemma ordinaryHypergeometricCoefficient_succ (a b c : ℂ) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ((a + n) * (b + n) / ((c + n) * ((n : ℂ) + 1))) *
        ordinaryHypergeometricCoefficient a b c n := by
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ascPochhammer_succ_eval]
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv, mul_inv]
  by_cases hc : c + n = 0
  · simp [hc]
  · by_cases hcn : (ascPochhammer ℂ n).eval c = 0
    · simp [hcn]
    · field_simp [hfac, hn1, hc, hcn]

private lemma exists_norm_ordinaryHypergeometricCoefficient_le (a b c : ℂ) {η : ℝ} (hη : 1 < η) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, ‖ordinaryHypergeometricCoefficient a b c n‖ ≤ C * η ^ n := by
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ ‖(a + n) * (b + n) / ((c + n) * ((n : ℂ) + 1))‖) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (a + (n : ℂ)) / (c + (n : ℂ)))
        Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, add_comm] using
        (tendsto_add_mul_div_add_mul_atTop_nhds a c 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (b + (n : ℂ)) / ((n : ℂ) + 1))
        Filter.atTop (nhds 1) := by
      simpa [Function.comp_def, add_comm] using
        (tendsto_add_mul_div_add_mul_atTop_nhds b (1 : ℂ) 1 one_ne_zero).comp
          tendsto_natCast_atTop_atTop
    simpa only [mul_div_mul_comm, mul_one, norm_one] using (h1.mul h2).norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hratio.eventually (gt_mem_nhds hη))
  have hη_pos : 0 < η := zero_lt_one.trans hη
  have hstep : ∀ k : ℕ, ‖ordinaryHypergeometricCoefficient a b c (N + k)‖ ≤
      ‖ordinaryHypergeometricCoefficient a b c N‖ * η ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, ordinaryHypergeometricCoefficient_succ, norm_mul, pow_succ']
      exact (mul_le_mul (hN (N + k) (Nat.le_add_right N k)).le ih (norm_nonneg _)
        hη_pos.le).trans_eq (by ring)
  let C : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), ‖ordinaryHypergeometricCoefficient a b c k‖ / η ^ k
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1),
      ‖ordinaryHypergeometricCoefficient a b c k‖ / η ^ k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hη_pos.le k)
  have hC : 0 < C := by dsimp [C]; linarith
  have hle (m : ℕ) (hm : m ≤ N) : ‖ordinaryHypergeometricCoefficient a b c m‖ / η ^ m ≤ C := by
    dsimp [C]
    have hsingle := Finset.single_le_sum (f := fun (k : ℕ) ↦
        ‖ordinaryHypergeometricCoefficient a b c k‖ / η ^ k)
      (fun (k : ℕ) _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hη_pos.le k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith
  refine ⟨C, hC, fun n ↦ ?_⟩
  rcases le_total n N with hn | hn
  · exact (div_le_iff₀ (pow_pos hη_pos n)).mp (hle n hn)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc ‖ordinaryHypergeometricCoefficient a b c (N + k)‖
        ≤ ‖ordinaryHypergeometricCoefficient a b c N‖ * η ^ k := hstep k
      _ = (‖ordinaryHypergeometricCoefficient a b c N‖ / η ^ N) * η ^ (N + k) := by
          rw [pow_add]; field_simp [(pow_pos hη_pos N).ne']
      _ ≤ C * η ^ (N + k) := mul_le_mul_of_nonneg_right (hle N le_rfl) (pow_nonneg hη_pos.le _)

private lemma deformedHypergeom2F1_summable_deriv_bound (a b c : ℂ) {u z : ℂ}
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    ∃ r : ℝ, 0 < r ∧ ‖z‖ < r ∧ ‖u * z‖ < r ∧
      Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 *
        ‖u ^ (n.choose 2) * ordinaryHypergeometricCoefficient a b c n‖ * r ^ n := by
  have hu_le : ‖u‖ ≤ 1 := by rcases huz with hu | ⟨hu, _⟩ <;> [exact hu.le; exact hu]
  rcases huz with hu | ⟨_, hz⟩
  · refine ⟨‖z‖ + 1, by positivity, by linarith, ?_, ?_⟩
    · calc ‖u * z‖ = ‖u‖ * ‖z‖ := norm_mul u z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg z)
        _ < ‖z‖ + 1 := by linarith
    · obtain ⟨C, _, hC⟩ := exists_norm_ordinaryHypergeometricCoefficient_le a b c
        (by norm_num : (1 : ℝ) < 2)
      have hbase := (summable_real_pow_choose_two_mul_pow 2 (norm_nonneg u) hu (2 * (‖z‖ + 1))
        (by positivity)).mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hbase
      rw [norm_mul, norm_pow]
      calc (n + 1 : ℝ) ^ 2 * (‖u‖ ^ (n.choose 2) * ‖ordinaryHypergeometricCoefficient a b c n‖) *
            (‖z‖ + 1) ^ n
          ≤ (n + 1 : ℝ) ^ 2 * (‖u‖ ^ (n.choose 2) * (C * 2 ^ n)) * (‖z‖ + 1) ^ n := by
              gcongr; exact hC n
        _ = C * ((n + 1 : ℝ) ^ 2 * ‖u‖ ^ (n.choose 2) * (2 * (‖z‖ + 1)) ^ n) := by
            rw [mul_pow]; ring
  · set r : ℝ := (‖z‖ + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    have huzr : ‖u * z‖ < r := by
      calc ‖u * z‖ = ‖u‖ * ‖z‖ := norm_mul u z
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg z)
        _ < r := by rwa [one_mul]
    set ρ : ℝ := (r + 1) / 2
    have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp [ρ, r]; linarith
    have hη : 1 < ρ / r := (one_lt_div hr0).mpr (by dsimp [ρ, r]; linarith)
    obtain ⟨C, _, hC⟩ := exists_norm_ordinaryHypergeometricCoefficient_le a b c hη
    have hgeom : Summable fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2 * ρ ^ n) := by
      have h0 : Summable fun m : ℕ ↦ (m : ℝ) ^ 2 * ρ ^ m :=
        summable_pow_mul_geometric_of_norm_lt_one 2
          (by simpa [Real.norm_of_nonneg hρ0.le] using hρ1)
      have h1 := ((summable_nat_add_iff 1).mpr h0).mul_right ρ⁻¹
      exact (h1.mul_left C).congr fun n ↦ by
        push_cast; rw [pow_succ ρ n]; field_simp [hρ0.ne']
    refine ⟨r, hr0, hzr, huzr, Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom⟩
    rw [norm_mul, norm_pow]
    have hu_pow : ‖u‖ ^ (n.choose 2) ≤ 1 := pow_le_one₀ (norm_nonneg u) hu_le
    calc (n + 1 : ℝ) ^ 2 * (‖u‖ ^ (n.choose 2) * ‖ordinaryHypergeometricCoefficient a b c n‖) *
          r ^ n
        ≤ (n + 1 : ℝ) ^ 2 * (1 * (C * (ρ / r) ^ n)) * r ^ n := by gcongr; exact hC n
      _ = C * ((n + 1 : ℝ) ^ 2 * ρ ^ n) := by
          rw [one_mul, div_pow]; field_simp [(pow_pos hr0 n).ne']

private lemma norm_natCast_add_one (n : ℕ) : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
  rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]

private lemma hasDerivAt_tsum_pow_first_second {v : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum2 : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * ‖v n‖ * r ^ n) :
    ∀ {w : ℂ}, ‖w‖ < r →
      Summable (fun n : ℕ ↦ v n * w ^ n) ∧
      Summable (fun n : ℕ ↦ (n + 1 : ℂ) * v (n + 1) * w ^ n) ∧
      Summable (fun n : ℕ ↦ (n + 1 : ℂ) * (n + 2 : ℂ) * v (n + 2) * w ^ n) ∧
      HasDerivAt (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n)
        (∑' n : ℕ, (n + 1 : ℂ) * v (n + 1) * w ^ n) w ∧
      HasDerivAt (deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n))
        (∑' n : ℕ, (n + 1 : ℂ) * (n + 2 : ℂ) * v (n + 2) * w ^ n) w := by
  let c : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) * v (n + 1)
  have hs1_r : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖v (n + 1)‖ * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).mpr hsum2).div_const r)
    rw [le_div_iff₀ hr]
    have hle : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (n + 1 : ℝ) * ‖v (n + 1)‖ * r ^ n * r
        = (n + 1 : ℝ) * ‖v (n + 1)‖ * (r ^ n * r) := by ring
      _ ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ‖v (n + 1)‖ * (r ^ n * r) := by gcongr
      _ = _ := by rw [← pow_succ r n]
  have hs2_r : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ‖c (n + 1)‖ * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((summable_nat_add_iff 2).mpr hsum2).div_const (r ^ 2))
    rw [le_div_iff₀ (pow_pos hr 2)]
    dsimp [c]
    rw [norm_mul, norm_natCast_add_one (n + 1)]
    have hle : (n + 1 : ℝ) * ((n + 1 : ℕ) + 1 : ℝ) ≤ ((n + 2 : ℕ) + 1 : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (n + 1 : ℝ) * (((n + 1 : ℕ) + 1 : ℝ) * ‖v (n + 2)‖) * r ^ n * r ^ 2
        = ((n + 1 : ℝ) * ((n + 1 : ℕ) + 1 : ℝ)) * ‖v (n + 2)‖ * (r ^ n * r ^ 2) := by ring
      _ ≤ ((n + 2 : ℕ) + 1 : ℝ) ^ 2 * ‖v (n + 2)‖ * (r ^ n * r ^ 2) := by gcongr
      _ = _ := by rw [← pow_add r n 2]
  have hfd1 : ∀ {w : ℂ}, ‖w‖ < r → HasDerivAt (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n)
      (∑' n : ℕ, (n + 1 : ℂ) * v (n + 1) * w ^ n) w :=
    fun hw ↦ hasDerivAt_power_series_on_ball hr hs1_r hw
  intro w hw
  have hs0 : Summable fun n : ℕ ↦ v n * w ^ n := by
    refine Summable.of_norm_bounded hsum2 fun n ↦ ?_
    rw [norm_mul, norm_pow]
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ‖w‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
    calc ‖v n‖ * ‖w‖ ^ n = 1 * ‖v n‖ * ‖w‖ ^ n := by ring
      _ ≤ (n + 1 : ℝ) ^ 2 * ‖v n‖ * r ^ n := by gcongr
  have hs1 : Summable fun n : ℕ ↦ (n + 1 : ℂ) * v (n + 1) * w ^ n := by
    refine Summable.of_norm_bounded hs1_r fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_natCast_add_one, norm_pow]
    have hpow : ‖w‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
    gcongr
  have hs2 : Summable fun n : ℕ ↦ (n + 1 : ℂ) * (n + 2 : ℂ) * v (n + 2) * w ^ n := by
    refine Summable.of_norm_bounded hs2_r fun n ↦ ?_
    rw [show (n + 1 : ℂ) * (n + 2 : ℂ) * v (n + 2) * w ^ n =
        (n + 1 : ℂ) * c (n + 1) * w ^ n by dsimp [c]; push_cast; ring,
      norm_mul, norm_mul, norm_natCast_add_one, norm_pow]
    have hpow : ‖w‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg w) hw.le n
    gcongr
  have hd2_c := hasDerivAt_power_series_on_ball (c := c) hr hs2_r hw
  have hev : deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n) =ᶠ[nhds w]
      fun t : ℂ ↦ ∑' n : ℕ, c n * t ^ n := by
    have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    filter_upwards [Metric.isOpen_ball.mem_nhds hw_mem] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact (hfd1 ht).deriv
  refine ⟨hs0, hs1, hs2, hfd1 hw, (hd2_c.congr_of_eventuallyEq hev).congr_deriv ?_⟩
  exact tsum_congr fun n ↦ by dsimp [c]; push_cast; ring

private lemma fdiffEq_part1 (c : ℂ) {v : ℕ → ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r)
    (hsum2 : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * ‖v n‖ * r ^ n) :
    Summable (fun n : ℕ ↦ (n + 1 : ℂ) * (c + n) * v (n + 1) * z ^ n) ∧
      z * deriv (deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n)) z +
          c * deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n) z =
        ∑' n : ℕ, (n + 1 : ℂ) * (c + n) * v (n + 1) * z ^ n := by
  obtain ⟨_, hs1, hs2, hd1, hd2⟩ := hasDerivAt_tsum_pow_first_second hr hsum2 hz
  let s1 : ℕ → ℂ := fun n ↦ (n : ℂ) * (n + 1 : ℂ) * v (n + 1) * z ^ n
  let s2 : ℕ → ℂ := fun n ↦ c * (n + 1 : ℂ) * v (n + 1) * z ^ n
  have hs1_sum : Summable s1 := (summable_nat_add_iff 1).mp <|
    (hs2.mul_left z).congr fun m ↦ by dsimp [s1]; push_cast; rw [pow_succ z m]; ring
  have hs2_sum : Summable s2 := (hs1.mul_left c).congr fun m ↦ by dsimp [s2]; ring
  have h1 : z * deriv (deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n)) z = ∑' n : ℕ, s1 n := by
    rw [hs1_sum.tsum_eq_zero_add]
    simp only [s1, Nat.cast_zero, zero_mul, zero_add]
    rw [hd2.deriv, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by push_cast; rw [pow_succ z m]; ring
  have h2 : c * deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n) z = ∑' n : ℕ, s2 n := by
    rw [hd1.deriv, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp [s2]; ring
  have hcomb : ∀ n : ℕ, s1 n + s2 n = (n + 1 : ℂ) * (c + n) * v (n + 1) * z ^ n :=
    fun n ↦ by dsimp [s1, s2]; ring
  refine ⟨(hs1_sum.add hs2_sum).congr hcomb, ?_⟩
  rw [h1, h2, ← hs1_sum.tsum_add hs2_sum]
  exact tsum_congr hcomb

private lemma fdiffEq_part2 (a b : ℂ) {v : ℕ → ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r)
    (hsum2 : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * ‖v n‖ * r ^ n) :
    Summable (fun n : ℕ ↦ -((a + n) * (b + n) * v n * z ^ n)) ∧
      -(z ^ 2 * deriv (deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n)) z) -
          (a + b + 1) * z * deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n) z -
          a * b * ∑' n : ℕ, v n * z ^ n =
        ∑' n : ℕ, -((a + n) * (b + n) * v n * z ^ n) := by
  obtain ⟨hs0, hs1, hs2, hd1, hd2⟩ := hasDerivAt_tsum_pow_first_second hr hsum2 hz
  let s3 : ℕ → ℂ := fun n ↦ -((n : ℂ) * ((n : ℂ) - 1) * v n * z ^ n)
  let s4 : ℕ → ℂ := fun n ↦ -((a + b + 1) * (n : ℂ) * v n * z ^ n)
  let s5 : ℕ → ℂ := fun n ↦ -(a * b * v n * z ^ n)
  have hs3 : Summable s3 := (summable_nat_add_iff 2).mp <|
    (hs2.mul_left (-z ^ 2)).congr fun m ↦ by dsimp [s3]; push_cast; rw [pow_add z m 2]; ring
  have hs4 : Summable s4 := (summable_nat_add_iff 1).mp <|
    (hs1.mul_left (-(a + b + 1) * z)).congr fun m ↦ by
      dsimp [s4]; push_cast; rw [pow_succ z m]; ring
  have hs5 : Summable s5 := (hs0.mul_left (-(a * b))).congr fun m ↦ by dsimp [s5]; ring
  have h3 : -(z ^ 2 * deriv (deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n)) z) = ∑' n : ℕ, s3 n := by
    rw [hs3.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs3).tsum_eq_zero_add]
    simp only [s3, Nat.cast_zero, zero_mul, neg_zero, zero_add, Nat.cast_one, sub_self, mul_zero]
    rw [hd2.deriv, ← neg_mul, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by push_cast; rw [pow_add z m 2]; ring
  have h4 : -((a + b + 1) * z * deriv (fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n) z) =
      ∑' n : ℕ, s4 n := by
    rw [hs4.tsum_eq_zero_add]
    simp only [s4, Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_add]
    rw [hd1.deriv, ← neg_mul, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by push_cast; rw [pow_succ z m]; ring
  have h5 : -(a * b * ∑' n : ℕ, v n * z ^ n) = ∑' n : ℕ, s5 n := by
    rw [← neg_mul, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by dsimp [s5]; ring
  have hcomb : ∀ n : ℕ, s3 n + s4 n + s5 n = -((a + n) * (b + n) * v n * z ^ n) :=
    fun n ↦ by dsimp [s3, s4, s5]; ring
  refine ⟨((hs3.add hs4).add hs5).congr hcomb, ?_⟩
  rw [sub_eq_add_neg _ ((a + b + 1) * z * _), sub_eq_add_neg _ (a * b * _), h3, h4, h5,
    ← hs3.tsum_add hs4, ← (hs3.add hs4).tsum_add hs5]
  exact tsum_congr hcomb

/-- Functional-differential equation satisfied by ${}_2\mathrm{F}_1(a, b; c; u, z)$
(`cimart.tex:391-403`, `eqn_fdiff_hyp`):
$z f''(z) - z^2 f''(u z) + c f'(z) - (a + b + 1) z f'(u z) - a b f(u z) = 0$.
Here $f'(u z)$ and $f''(u z)$ denote $\frac{d}{dz}[f(u z)]$ and $\frac{d^2}{dz^2}[f(u z)]$
(`deriv (fun t ↦ f (u * t)) z` and `deriv (deriv (fun t ↦ f (u * t))) z`), matching $D_q f(u z)$
in `deformedPhi21_qDiffEq` (`eqn_qdiff_dbh`). -/
theorem deformedHypergeom2F1_fdiffEq (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {u z : ℂ}
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    let f : ℂ → ℂ := fun t ↦ deformedHypergeom2F1 a b c u t
    z * deriv (deriv f) z - z ^ 2 * deriv (deriv (fun t ↦ f (u * t))) z +
      c * deriv f z - (a + b + 1) * z * deriv (fun t ↦ f (u * t)) z - a * b * f (u * z) = 0 := by
  intro f
  obtain ⟨r, hr, hzr, _, hsum⟩ := deformedHypergeom2F1_summable_deriv_bound a b c huz
  let v : ℕ → ℂ := fun n ↦ u ^ (n.choose 2) * ordinaryHypergeometricCoefficient a b c n
  have hf_eq : f = fun t : ℂ ↦ ∑' n : ℕ, v n * t ^ n := funext fun t ↦ by
    dsimp [f, v]; exact deformedHypergeom2F1_def a b c u t
  have hu_le : ‖u‖ ≤ 1 := by rcases huz with hu | ⟨hu, _⟩ <;> [exact hu.le; exact hu]
  have hsum_u : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 * ‖u ^ n * v n‖ * r ^ n := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    rw [norm_mul, norm_pow]
    have hup : ‖u‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg u) hu_le
    calc (n + 1 : ℝ) ^ 2 * (‖u‖ ^ n * ‖v n‖) * r ^ n
        ≤ (n + 1 : ℝ) ^ 2 * (1 * ‖v n‖) * r ^ n := by gcongr
      _ = (n + 1 : ℝ) ^ 2 * ‖v n‖ * r ^ n := by ring
  have hfu_eq : (fun t : ℂ ↦ f (u * t)) = fun t : ℂ ↦ ∑' n : ℕ, (u ^ n * v n) * t ^ n :=
    funext fun t ↦ by
      rw [hf_eq]
      exact tsum_congr fun n ↦ by rw [mul_pow]; ring
  obtain ⟨hs1, hp1⟩ := fdiffEq_part1 c hr hzr hsum
  obtain ⟨hs2, hp2⟩ := fdiffEq_part2 a b hr hzr hsum_u
  have hrec : ∀ n : ℕ, (n + 1 : ℂ) * (c + n) * v (n + 1) =
      (a + n) * (b + n) * (u ^ n * v n) := fun n ↦ by
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
    have hcn : c + n ≠ 0 := hc n
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp [v]
    rw [hch, pow_add u, ordinaryHypergeometricCoefficient_succ]
    field_simp [hcn, hn1]
  have huz_z : (∑' n : ℕ, v n * (u * z) ^ n) = ∑' n : ℕ, (u ^ n * v n) * z ^ n :=
    tsum_congr fun n ↦ by rw [mul_pow]; ring
  rw [hfu_eq, hf_eq]
  dsimp only
  rw [huz_z]
  have hre : z * deriv (deriv (fun t ↦ ∑' n, v n * t ^ n)) z -
      z ^ 2 * deriv (deriv (fun t ↦ ∑' n, (u ^ n * v n) * t ^ n)) z +
      c * deriv (fun t ↦ ∑' n, v n * t ^ n) z -
      (a + b + 1) * z * deriv (fun t ↦ ∑' n, (u ^ n * v n) * t ^ n) z -
      a * b * ∑' n, (u ^ n * v n) * z ^ n =
      (z * deriv (deriv (fun t ↦ ∑' n, v n * t ^ n)) z +
        c * deriv (fun t ↦ ∑' n, v n * t ^ n) z) +
      (-(z ^ 2 * deriv (deriv (fun t ↦ ∑' n, (u ^ n * v n) * t ^ n)) z) -
        (a + b + 1) * z * deriv (fun t ↦ ∑' n, (u ^ n * v n) * t ^ n) z -
        a * b * ∑' n, (u ^ n * v n) * z ^ n) := by ring
  rw [hre, hp1, hp2, ← hs1.tsum_add hs2,
    show (fun n : ℕ ↦ (n + 1 : ℂ) * (c + n) * v (n + 1) * z ^ n +
      -((a + n) * (b + n) * (u ^ n * v n) * z ^ n)) =
      fun _ ↦ (0 : ℂ) from funext fun n ↦ by rw [hrec n]; ring,
    tsum_zero]

/-- Chain-rule form of `deformedHypergeom2F1_fdiffEq`, writing the derivatives of
$t \mapsto f(u t)$ explicitly in terms of $f'(u z)$ and $f''(u z)$:
$z f''(z) - u^2 z^2 f''(u z) + c f'(z) - (a + b + 1) u z f'(u z) - a b f(u z) = 0$. -/
theorem deformedHypergeom2F1_fdiffEq_chain (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {u z : ℂ}
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    let f : ℂ → ℂ := fun t ↦ deformedHypergeom2F1 a b c u t
    z * deriv (deriv f) z - z ^ 2 * u ^ 2 * deriv (deriv f) (u * z) +
      c * deriv f z - (a + b + 1) * z * u * deriv f (u * z) - a * b * f (u * z) = 0 := by
  intro f
  obtain ⟨r, hr, hzr, huzr, hsum⟩ := deformedHypergeom2F1_summable_deriv_bound a b c huz
  have hf_eq : f = fun t : ℂ ↦
      ∑' n : ℕ, (u ^ (n.choose 2) * ordinaryHypergeometricCoefficient a b c n) * t ^ n :=
    funext fun t ↦ deformedHypergeom2F1_def a b c u t
  have hu_le : ‖u‖ ≤ 1 := by rcases huz with hu | ⟨hu, _⟩ <;> [exact hu.le; exact hu]
  have hd_comp : ∀ {t : ℂ}, ‖t‖ < r →
      deriv (fun s : ℂ ↦ f (u * s)) t = u * deriv f (u * t) := fun {t} ht ↦ by
    have hut : ‖u * t‖ < r := by
      calc ‖u * t‖ = ‖u‖ * ‖t‖ := norm_mul u t
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg t)
        _ < r := by rwa [one_mul]
    have hd1 := (hasDerivAt_tsum_pow_first_second hr hsum hut).2.2.2.1
    have hdf : HasDerivAt f (deriv f (u * t)) (u * t) := by
      rw [hf_eq]; exact hd1.congr_deriv hd1.deriv.symm
    have hcomp : HasDerivAt (fun s : ℂ ↦ f (u * s)) (deriv f (u * t) * u) t :=
      hdf.comp t (by simpa using (hasDerivAt_id t).const_mul u)
    rw [hcomp.deriv, mul_comm]
  have hd2_comp : deriv (deriv (fun t ↦ f (u * t))) z = u ^ 2 * deriv (deriv f) (u * z) := by
    have hev : deriv (fun s : ℂ ↦ f (u * s)) =ᶠ[nhds z] fun s : ℂ ↦ u * deriv f (u * s) := by
      have hz_mem : z ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right] using hzr
      filter_upwards [Metric.isOpen_ball.mem_nhds hz_mem] with s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      exact hd_comp hs
    have hd2 := (hasDerivAt_tsum_pow_first_second hr hsum huzr).2.2.2.2
    have hd2f : HasDerivAt (deriv f) (deriv (deriv f) (u * z)) (u * z) := by
      rw [hf_eq]; exact hd2.congr_deriv hd2.deriv.symm
    have hcomp := (hd2f.comp z (by simpa using (hasDerivAt_id z).const_mul u)).const_mul u
    rw [(hcomp.congr_of_eventuallyEq hev).deriv]
    ring
  have hmain := deformedHypergeom2F1_fdiffEq a b c hc huz
  dsimp only at hmain ⊢
  rw [hd_comp hzr, hd2_comp] at hmain
  linear_combination hmain

/-- Classical hypergeometric ODE recovered from `deformedHypergeom2F1_fdiffEq` at $u = 1$
(`cimart.tex:404`): for $\lVert z \rVert < 1$,
$z (1 - z) f''(z) + (c - (a + b + 1) z) f'(z) - a b f(z) = 0$ where $f = {}_2\mathrm{F}_1(a, b; c)$.
-/
theorem deformedHypergeom2F1_ode_one_mid (a b c : ℂ) (hc : ∀ k : ℕ, c + k ≠ 0) {z : ℂ}
    (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (deriv (₂F₁ a b c)) z +
      (c - (a + b + 1) * z) * deriv (₂F₁ a b c) z - a * b * ₂F₁ a b c z = 0 := by
  have hmain := deformedHypergeom2F1_fdiffEq a b c hc (u := 1) (Or.inr ⟨norm_one.le, hz⟩)
  simp only [one_mul, deformedHypergeom2F1_one_mid] at hmain
  change z * deriv (deriv (₂F₁ a b c)) z - z ^ 2 * deriv (deriv (₂F₁ a b c)) z +
    c * deriv (₂F₁ a b c) z - (a + b + 1) * z * deriv (₂F₁ a b c) z - a * b * ₂F₁ a b c z = 0
    at hmain
  linear_combination hmain

private lemma tendsto_one_sub_cpow_div_one_sub_nhdsNE_one (α : ℂ) :
    Filter.Tendsto (fun q : ℂ ↦ (1 - q ^ α) / (1 - q)) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds α) := by
  have hderiv : HasDerivAt (fun q : ℂ ↦ q ^ α) α 1 := by
    simpa only [Complex.one_cpow, mul_one] using
      (Complex.hasStrictDerivAt_cpow_const (c := α) Complex.one_mem_slitPlane).hasDerivAt
  have hslope : Filter.Tendsto (fun q : ℂ ↦ (q ^ α - 1) / (q - 1))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds α) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun _ ↦ by simp [slope_def_field]
  exact hslope.congr fun q ↦ by rw [← neg_div_neg_eq, neg_sub, neg_sub]

private lemma tendsto_cpow_one_nhdsNE_one (α : ℂ) :
    Filter.Tendsto (fun q : ℂ ↦ q ^ α) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 1) := by
  have hid : Filter.Tendsto (fun q : ℂ ↦ q) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 1) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 : Filter.Tendsto (fun q : ℂ ↦ (1 - q) * ((1 - q ^ α) / (1 - q)))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds ((1 - 1) * α)) :=
    ((tendsto_const_nhds.sub hid).mul (tendsto_one_sub_cpow_div_one_sub_nhdsNE_one α))
  rw [sub_self, zero_mul] at h0
  have h1 : Filter.Tendsto (fun q : ℂ ↦ 1 - (1 - q ^ α))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds ((1 : ℂ) - 0)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).sub <| h0.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hq).symm
      exact mul_div_cancel₀ _ h1q
  simpa using h1

/-- Formal $q \to 1$ limit of the ${}_2\Phi_1$ coefficient ratio after substituting
$a \mapsto q^a$, $b \mapsto q^b$, $c \mapsto q^c$ (`cimart.tex:389-393`):
$\lim_{q \to 1} \frac{(1 - q^{a + n})(1 - q^{b + n})}{(1 - q^{c + n})(1 - q^{n + 1})} =
\frac{(a + n)(b + n)}{(c + n)(n + 1)}$. -/
theorem tendsto_deformedPhi21_ratio_nhds_one (a b c : ℂ) (n : ℕ) (hc : c + (n : ℂ) ≠ 0) :
    Filter.Tendsto
      (fun q : ℂ ↦ (1 - q ^ (a + (n : ℂ))) * (1 - q ^ (b + (n : ℂ))) /
        ((1 - q ^ (c + (n : ℂ))) * (1 - q ^ (n + 1))))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ)
      (nhds ((a + (n : ℂ)) * (b + (n : ℂ)) / ((c + (n : ℂ)) * ((n : ℂ) + 1)))) := by
  have ha_lim := tendsto_one_sub_cpow_div_one_sub_nhdsNE_one (a + (n : ℂ))
  have hb_lim := tendsto_one_sub_cpow_div_one_sub_nhdsNE_one (b + (n : ℂ))
  have hc_lim := tendsto_one_sub_cpow_div_one_sub_nhdsNE_one (c + (n : ℂ))
  have hn_lim : Filter.Tendsto (fun q : ℂ ↦ (1 - q ^ (n + 1)) / (1 - q))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds ((n : ℂ) + 1)) :=
    (tendsto_one_sub_cpow_div_one_sub_nhdsNE_one ((n : ℂ) + 1)).congr fun q ↦ by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
  have hden_ne : (c + (n : ℂ)) * ((n : ℂ) + 1) ≠ 0 :=
    mul_ne_zero hc (by exact_mod_cast Nat.succ_ne_zero n)
  refine ((ha_lim.mul hb_lim).div (hc_lim.mul hn_lim) hden_ne).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hq).symm
  simp only [Pi.div_apply]
  field_simp [h1q]

/-- Formal $q \to 1$ coefficient limits of `deformedPhi21_qDiffEq` (`eqn_qdiff_dbh`) after
substituting $a \mapsto q^a$, $b \mapsto q^b$, $c \mapsto q^c$ and dividing by $(1 - q)^2$
(`cimart.tex:389-393`). -/
theorem tendsto_deformedPhi21_qDiffEq_coeffs_nhds_one (a b c : ℂ) :
    Filter.Tendsto (fun q : ℂ ↦ q ^ c) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 1) ∧
    Filter.Tendsto (fun q : ℂ ↦ q ^ a * q ^ b * q) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 1) ∧
    Filter.Tendsto (fun q : ℂ ↦ (1 - q ^ c) / (1 - q)) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds c) ∧
    Filter.Tendsto (fun q : ℂ ↦ ((1 - q ^ a) * (1 - q ^ b) - (1 - q ^ a * q ^ b * q)) / (1 - q))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (-(a + b + 1))) ∧
    Filter.Tendsto (fun q : ℂ ↦ (1 - q ^ a) * (1 - q ^ b) / (1 - q) ^ 2)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (a * b)) := by
  have ha := tendsto_one_sub_cpow_div_one_sub_nhdsNE_one a
  have hb := tendsto_one_sub_cpow_div_one_sub_nhdsNE_one b
  have h1a : Filter.Tendsto (fun q : ℂ ↦ 1 - q ^ a) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_cpow_one_nhdsNE_one a)
  have h3 : Filter.Tendsto (fun q : ℂ ↦ (1 - q ^ (a + b + 1)) / (1 - q))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (a + b + 1)) :=
    tendsto_one_sub_cpow_div_one_sub_nhdsNE_one (a + b + 1)
  have hmid : Filter.Tendsto
      (fun q : ℂ ↦ (1 - q ^ a) * ((1 - q ^ b) / (1 - q)) - (1 - q ^ (a + b + 1)) / (1 - q))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (0 * b - (a + b + 1))) :=
    (h1a.mul hb).sub h3
  rw [zero_mul, zero_sub] at hmid
  refine ⟨tendsto_cpow_one_nhdsNE_one c, ?_, tendsto_one_sub_cpow_div_one_sub_nhdsNE_one c, ?_, ?_⟩
  · simpa using ((tendsto_cpow_one_nhdsNE_one a).mul (tendsto_cpow_one_nhdsNE_one b)).mul
      (Filter.tendsto_id.mono_left nhdsWithin_le_nhds)
  · refine hmid.congr' ?_
    have hne0 : ∀ᶠ q : ℂ in nhdsWithin 1 {(1 : ℂ)}ᶜ, q ≠ 0 :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_half_pos))
        fun q hq h0 ↦ by
          rw [h0, dist_zero_left, norm_one] at hq
          norm_num at hq
    filter_upwards [hne0] with q hq0
    rw [Complex.cpow_add _ _ hq0, Complex.cpow_add _ _ hq0, Complex.cpow_one,
      mul_div_assoc', ← sub_div]
  · exact (ha.mul hb).congr fun q ↦ by rw [div_mul_div_comm, ← sq]

end DeformedHypergeom2F1

end Papers.arxiv_2409_06878
