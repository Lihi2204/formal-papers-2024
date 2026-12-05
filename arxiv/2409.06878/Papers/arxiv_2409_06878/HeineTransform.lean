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

public import Papers.arxiv_2409_06878.GenFuncsBinomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 6.2: Generalization of Heine's Transformation Formula

Formalization of Section 6.2 (`cimart.tex:1038-1368`) of Ronald
Orozco López, *Deformed homogeneous polynomials and the deformed $q$-exponential operator*
(`arXiv:2409.06878`, Communications in Mathematics 34 (2026), no. 2, 7), covering:

1. **Classical Heine first transformation** (`eqn_heine`): `heine_first_transform_cimart`,
   bridging directly to `QCalculus.heine_first_transform`.
2. **Specializations of ${}_r\mathcal{R}_s$**: `deformedBasicHypergeomPoly_zero_zero_inv`
   (from `eqn_qRq_inv`), `deformedBasicHypergeomPoly_one_zero` (with disproof of the $t$ vs. $z$
   typo), and `deformedBasicHypergeomPoly_zero_zero` (from `coro7`).
3. **Theorem `theo_repre_DHP` and its four corollaries**: counterexample to the literal
   ${}_1\mathcal{R}_1$ index, repaired ${}_2\mathcal{R}_1$ formula
   `deformedBasicHypergeomPoly_two_one`, specializations `rogersSzegoHypergeom_two_one`,
   `cauchyHypergeom_two_one` (`coro11`, plus the derivation `cauchyHypergeom_two_one_eq_heine` of
   `eqn_heine`), `stieltjesWigertHypergeom_two_one`, and `extonHypergeom_two_one`.
4. **Generalized Heine transformation** (`theo_heine`) and its five specializations: counterexample
   to the literal ${}_1\mathcal{R}_1$ identity, repaired ${}_2\mathcal{R}_1$ transformation
   `heine_deformed_two_one`, the Cauchy specializations (`heine_deformed_two_one_cauchy_eq_special`
   and Heine's second transformation `heine_deformed_two_one_cauchy_eq`), and the repaired
   ${}_2\mathrm{R}_1$, ${}_2\mathrm{P}_1$, ${}_2\mathrm{S}_1$, and ${}_2\mathrm{E}_1$
   transformations together with counterexamples to the literal ${}_1\mathrm{R}_1$,
   ${}_1\mathrm{P}_1$, ${}_1\mathrm{S}_1$, and ${}_1\mathrm{E}_1$ statements.

## Source correspondence

* `cimart.tex:1040-1055` (`eqn_heine`): `heine_first_transform_cimart`.
* `cimart.tex:1115-1150`: `deformedBasicHypergeomPoly_zero_zero_inv`,
  `deformedBasicHypergeomPoly_one_zero_cimart_false`, `deformedBasicHypergeomPoly_one_zero`,
  `deformedBasicHypergeomPoly_zero_zero`.
* `cimart.tex:1154-1180` (`theo_repre_DHP`): `deformedBasicHypergeomPoly_one_one_cimart_false`,
  `deformedBasicHypergeomPoly_two_one`.
* `cimart.tex:1182-1272`: `rogersSzegoHypergeom_two_one`, `cauchyHypergeom_two_one`,
  `cauchyHypergeom_two_one_eq_heine`, `stieltjesWigertHypergeom_two_one`,
  `extonHypergeom_two_one`.
* `cimart.tex:1275-1368` (`theo_heine` and specializations):
  `heine_deformed_one_one_cimart_false`, `heine_deformed_two_one`,
  `heine_deformed_two_one_cauchy_eq_special`, `heine_deformed_two_one_cauchy_eq`,
  `rogersSzegoHypergeom_heine`, `cauchyHypergeom_heine`, `stieltjesWigertHypergeom_heine`,
  `extonHypergeom_heine`, `heine_specializations_one_one_cimart_false`.

## Formalization Notes

* `cimart.tex:1136`: writes $\mathrm{e}_q(y t, u) / (x t; q)_\infty$ with $t$ instead of $z$
  (`deformedBasicHypergeomPoly_one_zero_cimart_false`, `deformedBasicHypergeomPoly_one_zero`).
* `cimart.tex:1157` (`theo_repre_DHP`): writes ${}_1\mathcal{R}_1(x, y; u; z; a z; q, b)$ instead
  of ${}_2\mathcal{R}_1(x, y; u; z, 0; a z; q, b)$ (since $1 + 1 - 1 = 1$ inserts
  $(-1)^n q^{\binom{n}{2}}$; refuted in `deformedBasicHypergeomPoly_one_one_cimart_false`, repaired
  in `deformedBasicHypergeomPoly_two_one`).
* `cimart.tex:1277-1289, 1305-1367` (`theo_heine` and its ${}_1\mathrm{R}_1$, ${}_1\mathrm{P}_1$,
  ${}_1\mathrm{S}_1$, ${}_1\mathrm{E}_1$ bullets): same ${}_1\mathcal{R}_1 \mapsto
  {}_2\mathcal{R}_1$ index error (`heine_deformed_one_one_cimart_false`,
  `heine_specializations_one_one_cimart_false`, repaired in `heine_deformed_two_one` and its
  four polynomial specializations).
* `cimart.tex:1303`: setting $u = q$, $x = 1$, $y = -c / b$, $z = b$, and $a = b$ in
  `theo_heine` yields only the diagonal specialization ${}_2\phi_1(c / b, b; b^2; q, b) =
  {}_2\phi_1(c / b, b; b^2; q, b)$ (`heine_deformed_two_one_cauchy_eq_special`); instead,
  `cauchyHypergeom_two_one` (`coro11`) at $x = 1$ gives Heine's first transformation (`eqn_heine`,
  `cauchyHypergeom_two_one_eq_heine`), while `heine_deformed_two_one` at $u = q$, $x = 1$,
  $y = -a'$, $z = b'$, $a = c' / b'$, $b = z'$ gives Heine's second transformation
  (`heine_deformed_two_one_cauchy_eq`).
-/

public section

namespace Papers.arxiv_2409_06878

section PrivateHelpers

private lemma norm_pow_mul_lt_one' {𝕜 : Type*} [NormedField 𝕜] {q c : 𝕜} (hq : ‖q‖ < 1)
    (hc : ‖c‖ < 1) (k : ℕ) : ‖c * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hc

private lemma inv_qPochhammerInf_split_div' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (k : ℕ) :
    (TauCeti.qPochhammerInf (c * q ^ k) q)⁻¹ =
      TauCeti.qPochhammer c q k / TauCeti.qPochhammerInf c q := by
  refine eq_div_of_mul_eq (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc) ?_
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k, mul_comm, mul_inv_cancel_right₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_pow_mul_lt_one' hq hc k))]

private lemma qPochhammerInf_split_div' {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q c : 𝕜} (hq : ‖q‖ < 1) (hc : ∀ j : ℕ, c * q ^ j ≠ 1) (k : ℕ) :
    TauCeti.qPochhammerInf (c * q ^ k) q =
      TauCeti.qPochhammerInf c q / TauCeti.qPochhammer c q k :=
  eq_div_of_mul_eq (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hc j)
    (by rw [mul_comm, ← TauCeti.qPochhammerInf_eq_qPochhammer_mul hq c k])

private lemma cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]
  norm_num

private lemma norm_cpow_half_lt_one' {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ (1 / 2 : ℂ)‖ < 1 := by
  have h2 : ‖q ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by rw [← norm_pow, cpow_half_sq']; exact hq
  by_contra h
  push Not at h
  have : (1 : ℝ) ≤ ‖q ^ (1 / 2 : ℂ)‖ ^ 2 := by nlinarith
  linarith

private lemma neg_one_pow_sq_self' {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma cauchyPoly_eq_pow_mul_qPochhammer' {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    (y q : K) (n : ℕ) :
    cauchyPoly x y q n = x ^ n * TauCeti.qPochhammer (y / x) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cauchyPoly_def, Finset.prod_range_succ, ← cauchyPoly_def, ih,
      TauCeti.qPochhammer_succ, pow_succ]
    have h : x - q ^ n * y = x * (1 - y / x * q ^ n) := by field_simp [hx]
    rw [h]
    ring

private lemma qBinom_div_qPochhammer' {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {k m : ℕ} (hkm : k ≤ m) :
    QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m =
      (TauCeti.qPochhammer q q k)⁻¹ * (TauCeti.qPochhammer q q (m - k))⁻¹ := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkm, div_div,
    mul_comm (TauCeti.qPochhammer q q k * _), ← div_div,
    div_self (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m), one_div, mul_inv]

private lemma ofReal_qPochhammer' (a q : ℝ) (n : ℕ) :
    ((TauCeti.qPochhammer a q n : ℝ) : ℂ) = TauCeti.qPochhammer (a : ℂ) (q : ℂ) n := by
  have h := TauCeti.map_qPochhammer Complex.ofRealHom a q n
  simp only [Complex.ofRealHom_eq_coe] at h
  exact h

private lemma ofReal_qPochhammerInf' {a q : ℝ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq
  have ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n)
      Filter.atTop (nhds ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) := by
    rw [show (fun n : ℕ ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) n) =
        Complex.ofReal ∘ TauCeti.qPochhammer a q from
      funext fun n ↦ (ofReal_qPochhammer' a q n).symm]
    exact (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  exact tendsto_nhds_unique ht (TauCeti.tendsto_qPochhammer hqc (a : ℂ))

private lemma qPochhammer_real_le_one' {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (m : ℕ) : TauCeti.qPochhammer a q m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have h0 := (TauCeti.qPochhammer_pos ha1 hq0 hq1 m).le
    exact (mul_le_of_le_one_right h0 (sub_le_self _ (by positivity))).trans ih

private lemma qPochhammerInf_half_le_one' {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    TauCeti.qPochhammerInf c (1 / 2) ≤ 1 :=
  le_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num) c)
    (Filter.Eventually.of_forall (qPochhammer_real_le_one' hc0 hc1 (by norm_num) (by norm_num)))

private lemma qPochhammerInf_half_pos' {c : ℝ} (hc : c < 1) (hc' : ‖c‖ < 1) :
    0 < TauCeti.qPochhammerInf c (1 / 2) :=
  lt_of_le_of_ne (ge_of_tendsto (TauCeti.tendsto_qPochhammer (by norm_num) c)
    (Filter.Eventually.of_forall fun m ↦
      (TauCeti.qPochhammer_pos hc (by norm_num) (by norm_num) m).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) hc').symm

private lemma tsum_alternating_pair_le' {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ m : ℕ, f (2 * m + 1) + f (2 * m + 2) ≤ 0) : ∑' k : ℕ, f k ≤ f 0 := by
  rw [hf.tsum_eq_zero_add]
  have hf1 : Summable fun k : ℕ ↦ f (k + 1) := (summable_nat_add_iff 1).mpr hf
  have he : Summable fun m : ℕ ↦ f (2 * m + 1) :=
    hf1.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun m : ℕ ↦ f (2 * m + 2) :=
    hf1.comp_injective (fun _ _ h ↦ by omega)
  have hsum : (∑' k : ℕ, f (k + 1)) = ∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)) := by
    rw [← tsum_even_add_odd (f := fun k ↦ f (k + 1)) he ho, he.tsum_add ho]
  rw [hsum]
  have hn : ∑' m : ℕ, (f (2 * m + 1) + f (2 * m + 2)) ≤ 0 := tsum_nonpos hpair
  linarith

private lemma lt_tsum_alternating_pair_two' {f : ℕ → ℝ} (hf : Summable f)
    (hpair : ∀ m : ℕ, 0 ≤ f (2 * m + 2) + f (2 * m + 3)) (h0 : 0 < f 2 + f 3) :
    f 0 + f 1 < ∑' k : ℕ, f k := by
  rw [hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add]
  have hf2 : Summable fun k : ℕ ↦ f (k + 2) := (summable_nat_add_iff 2).mpr hf
  have he : Summable fun m : ℕ ↦ f (2 * m + 2) :=
    hf2.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable fun m : ℕ ↦ f (2 * m + 3) :=
    hf2.comp_injective (fun _ _ h ↦ by omega)
  have hsum : (∑' k : ℕ, f (k + 2)) = ∑' m : ℕ, (f (2 * m + 2) + f (2 * m + 3)) := by
    rw [← tsum_even_add_odd (f := fun k ↦ f (k + 2)) he ho, he.tsum_add ho]
  have hpos : f 2 + f 3 ≤ ∑' m : ℕ, (f (2 * m + 2) + f (2 * m + 3)) := by
    have hs := (he.add ho).sum_le_tsum {0} (fun m _ ↦ hpair m)
    simpa only [Finset.sum_singleton, mul_zero, zero_add] using hs
  rw [hsum]
  linarith

end PrivateHelpers

section ClassicalHeine

/-- Classical Heine first transformation (`cimart.tex:1040-1055`, `eqn_heine`), bridging directly
to `QCalculus.heine_first_transform`. -/
theorem heine_first_transform_cimart {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : 𝕜) {b c q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : ∀ k : ℕ, c * q ^ k ≠ 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    QCalculus.phi21 a b c q z =
      (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (a * z) q) /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf z q) *
        QCalculus.phi21 (c / b) z (a * z) q b :=
  QCalculus.heine_first_transform a hq hz hb hb0 hc haz

end ClassicalHeine

section DeformedHypergeomPolySpecializations

/-- First specialization of `eqn_qRq_inv` (`cimart.tex:1117-1129`). -/
theorem deformedBasicHypergeomPoly_zero_zero_inv {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y z : 𝕜) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hyz : ‖y * z‖ < 1) :
    deformedBasicHypergeomPoly x y q⁻¹ ![] ![] q (-z) =
      (TauCeti.qPochhammerInf (y * z) q)⁻¹ * QCalculus.phi11 (y * z) 0 q (-(x * z)) := by
  rw [← eqn_qRq_inv x y z hq0 hq hyz, deformedBasicHypergeomPoly_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, mul_one,
    show ((1 : ℤ) + (0 : ℕ) - (0 : ℕ)) = (1 : ℤ) from rfl, zpow_one, neg_pow z n]
  calc
    deformedHomogPoly x y q⁻¹ q n *
        (1 / TauCeti.qPochhammer q q n * ((-1 : 𝕜) ^ n * q ^ n.choose 2) * ((-1 : 𝕜) ^ n * z ^ n))
        = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) * (q ^ n.choose 2 * deformedHomogPoly x y q⁻¹ q n *
            (z ^ n / TauCeti.qPochhammer q q n)) := by ring
    _ = q ^ n.choose 2 * deformedHomogPoly x y q⁻¹ q n * (z ^ n / TauCeti.qPochhammer q q n) := by
          rw [neg_one_pow_sq_self', one_mul]

/-- Repaired second specialization (`cimart.tex:1130-1136`, replacing $t$ with $z$ on the
right-hand side). -/
theorem deformedBasicHypergeomPoly_one_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y u z : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hxz : ‖x * z‖ < 1)
    (huyz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * z‖ < 1)) :
    deformedBasicHypergeomPoly x y u ![0] ![] q z =
      QCalculus.deformedQExp q u (y * z) / TauCeti.qPochhammerInf (x * z) q := by
  rw [← coro6 x y u z hq hxz huyz, deformedBasicHypergeomPoly_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero,
    Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, mul_one]
  ring

/-- Disproof of the literal `cimart.tex:1136` formula with $t \ne z$ at
$(x, y, u, q, z, t) = (0, 1, 1, 1/2, 1/2, 0)$. -/
theorem deformedBasicHypergeomPoly_one_zero_cimart_false :
    deformedBasicHypergeomPoly (0 : ℂ) 1 1 ![0] ![] (1 / 2) (1 / 2) ≠
      QCalculus.deformedQExp (1 / 2 : ℂ) 1 ((1 : ℂ) * 0) /
        TauCeti.qPochhammerInf ((0 : ℂ) * 0) (1 / 2) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hqR : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [deformedBasicHypergeomPoly_one_zero (0 : ℂ) 1 1 (1 / 2) hq (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩)]
  simp only [mul_zero, zero_mul, one_mul, TauCeti.qPochhammerInf_zero_left, div_one,
    QCalculus.deformedQExp_zero_right]
  rw [QCalculus.deformedQExp_one_mid hq (by norm_num),
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_qPochhammerInf' hqR,
    show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_inv]
  intro h
  have hreal : (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))⁻¹ = 1 := Complex.ofReal_injective h
  have hpos : 0 < TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) :=
    qPochhammerInf_half_pos' (by norm_num) hqR
  have hle : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≤ 1 / 2 := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hqR (1 / 2 : ℝ),
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    linarith [qPochhammerInf_half_le_one' (c := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
  have hmul := congrArg (· * TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2)) hreal
  rw [inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  linarith

/-- Third specialization (`cimart.tex:1137-1149`), obtained directly from `coro7`. -/
theorem deformedBasicHypergeomPoly_zero_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y u z : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (huqyz : ‖u * q‖ < 1 ∨ (‖u * q‖ ≤ 1 ∧ ‖y * z‖ < 1))
    (hxz : ∀ k : ℕ, x * z * q ^ k ≠ 1) :
    deformedBasicHypergeomPoly x y u ![] ![] q z =
      TauCeti.qPochhammerInf (x * z) q *
        QCalculus.deformedBasicHypergeom ![0] ![x * z] q u (y * z) := by
  rw [← coro7 x y u z hq huqyz hxz, deformedBasicHypergeomPoly_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_zero, mul_one,
    show ((1 : ℤ) + (0 : ℕ) - (0 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  ring

end DeformedHypergeomPolySpecializations

section RepreDHP

private noncomputable def repreDhpTerm {𝕜 : Type*} [NormedField 𝕜]
    (x y u a z q b : 𝕜) (m n : ℕ) : 𝕜 :=
  deformedHomogPoly x y u q m * (b ^ m / TauCeti.qPochhammer q q m) *
    (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * (z * q ^ m) ^ n)

private lemma summable_norm_deformedHomogPoly_div_qPochhammer {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] (x y u b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hxb : ‖x * b‖ < 1)
    (huyb : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * b‖ < 1)) :
    Summable fun m : ℕ ↦ ‖deformedHomogPoly x y u q m * (b ^ m / TauCeti.qPochhammer q q m)‖ := by
  let G : ℕ → ℕ → ℝ := fun k l ↦
    ‖QCalculus.deformedQExpTerm q u (y * b) k‖ * ‖QCalculus.deformedQExpTerm q 1 (x * b) l‖
  have hG : Summable (Function.uncurry G) :=
    (QCalculus.summable_norm_deformedQExpTerm hq huyb).mul_of_nonneg
      (QCalculus.summable_norm_deformedQExpTerm hq (Or.inr ⟨norm_one.le, hxb⟩))
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hdiag : Summable fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1), G k (m - k) :=
    summable_diag_of_summable_prod hG
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdiag
  have hsum : deformedHomogPoly x y u q m * (b ^ m / TauCeti.qPochhammer q q m) =
      ∑ k ∈ Finset.range (m + 1),
        QCalculus.deformedQExpTerm q u (y * b) k *
          QCalculus.deformedQExpTerm q 1 (x * b) (m - k) := by
    rw [deformedHomogPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hbm : b ^ m = b ^ (m - k) * b ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def, one_pow, one_mul,
      show QAnalogue.qBinom q m k * u ^ k.choose 2 * x ^ (m - k) * y ^ k *
          (b ^ m / TauCeti.qPochhammer q q m) =
        (QAnalogue.qBinom q m k / TauCeti.qPochhammer q q m) *
          (u ^ k.choose 2 * x ^ (m - k) * y ^ k * b ^ m) by ring,
      qBinom_div_qPochhammer' hq hkm, hbm, mul_pow y b, mul_pow x b]
    ring
  rw [hsum]
  refine (norm_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun k _ ↦ norm_mul _ _

private lemma summable_repreDhpTerm_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y u a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hxb : ‖x * b‖ < 1)
    (huyb : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * b‖ < 1)) :
    Summable (Function.uncurry (repreDhpTerm x y u a z q b)) := by
  have hm := summable_norm_deformedHomogPoly_div_qPochhammer x y u b hq hxb huyb
  have hn := QCalculus.summable_norm_qBinomial_term a hq hz
  have hprod := hm.mul_of_nonneg hn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  refine Summable.of_norm_bounded hprod fun ⟨m, n⟩ ↦ ?_
  dsimp only [Function.uncurry, repreDhpTerm]
  rw [norm_mul, mul_pow, ← pow_mul,
    ← mul_assoc (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) (z ^ n) (q ^ (m * n)),
    norm_mul _ (q ^ (m * n))]
  have hqn : ‖q ^ (m * n)‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  rw [← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hqn

/-- Repaired Theorem `theo_repre_DHP` (`cimart.tex:1154-1180`), replacing ${}_1\mathcal{R}_1$
with ${}_2\mathcal{R}_1(x, y; u; z, 0; a z; q, b)$. -/
theorem deformedBasicHypergeomPoly_two_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y u a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hxb : ‖x * b‖ < 1)
    (huyb : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * b‖ < 1)) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    deformedBasicHypergeomPoly x y u ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf z q /
          (TauCeti.qPochhammerInf (x * b) q * TauCeti.qPochhammerInf (a * z) q)) *
        ∑' n : ℕ, QCalculus.deformedQExp q u (y * b * q ^ n) *
          (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
            TauCeti.qPochhammer q q n) * z ^ n := by
  have hF := summable_repreDhpTerm_prod x y u a z b hq hz hxb huyb
  have hxb_inf : TauCeti.qPochhammerInf (x * b) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hxb
  have haz_inf : TauCeti.qPochhammerInf (a * z) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq haz
  have hz_inf : TauCeti.qPochhammerInf z q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hrow : ∀ m : ℕ, (∑' n : ℕ, repreDhpTerm x y u a z q b m n) =
      (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        deformedBasicHypergeomPolyTerm x y u ![z, 0] ![a * z] q b m := fun m ↦ by
    have hzm : ‖z * q ^ m‖ < 1 := norm_pow_mul_lt_one' hq hz m
    dsimp only [repreDhpTerm]
    rw [tsum_mul_left, QCalculus.tsum_qBinomial a hq hzm, ← mul_assoc a z (q ^ m),
      qPochhammerInf_split_div' hq haz m,
      div_eq_mul_inv (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammer (a * z) q m),
      inv_qPochhammerInf_split_div' hq hz m, deformedBasicHypergeomPolyTerm_def,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero]
    ring
  have hcol : ∀ n : ℕ, TauCeti.qPochhammerInf (x * b) q *
        (∑' m : ℕ, repreDhpTerm x y u a z q b m n) =
      QCalculus.deformedQExp q u (y * b * q ^ n) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
          TauCeti.qPochhammer q q n) * z ^ n := fun n ↦ by
    have hq_n : ‖q ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hxb_n : ‖x * (b * q ^ n)‖ < 1 := by
      rw [← mul_assoc, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt
        hxb
    have huyb_n : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * (b * q ^ n)‖ < 1) := by
      rcases huyb with hu | ⟨hu, hyb⟩
      · exact Or.inl hu
      · refine Or.inr ⟨hu, ?_⟩
        rw [← mul_assoc, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hq_n).trans_lt hyb
    have hterm : (fun m : ℕ ↦ repreDhpTerm x y u a z q b m n) = fun m ↦
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n) *
          (deformedHomogPoly x y u q m * ((b * q ^ n) ^ m / TauCeti.qPochhammer q q m)) :=
      funext fun m ↦ by
        dsimp only [repreDhpTerm]
        rw [mul_pow z (q ^ m), mul_pow b (q ^ n), ← pow_mul q n m, ← pow_mul q m n, mul_comm n m]
        ring
    rw [hterm, tsum_mul_left, coro6 x y u (b * q ^ n) hq hxb_n huyb_n,
      show x * (b * q ^ n) = (x * b) * q ^ n by ring,
      div_eq_mul_inv (QCalculus.deformedQExp q u (y * (b * q ^ n)))
        (TauCeti.qPochhammerInf (x * b * q ^ n) q),
      inv_qPochhammerInf_split_div' hq hxb n, show y * (b * q ^ n) = y * b * q ^ n by ring]
    field_simp [hxb_inf]
  have hdouble : (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
        deformedBasicHypergeomPoly x y u ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf (x * b) q)⁻¹ *
        ∑' n : ℕ, QCalculus.deformedQExp q u (y * b * q ^ n) *
          (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
            TauCeti.qPochhammer q q n) * z ^ n := by
    rw [deformedBasicHypergeomPoly_def, ← tsum_mul_left, ← tsum_congr hrow, hF.tsum_comm.symm]
    have hcol' : (fun n : ℕ ↦ ∑' m : ℕ, repreDhpTerm x y u a z q b m n) = fun n ↦
        (TauCeti.qPochhammerInf (x * b) q)⁻¹ *
          (QCalculus.deformedQExp q u (y * b * q ^ n) *
            (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
              TauCeti.qPochhammer q q n) * z ^ n) := funext fun n ↦ by
      rw [← hcol n, inv_mul_cancel_left₀ hxb_inf]
    rw [hcol', tsum_mul_left]
  calc
    deformedBasicHypergeomPoly x y u ![z, 0] ![a * z] q b
        = (TauCeti.qPochhammerInf z q / TauCeti.qPochhammerInf (a * z) q) *
            ((TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q) *
              deformedBasicHypergeomPoly x y u ![z, 0] ![a * z] q b) := by
          field_simp [haz_inf, hz_inf]
    _ = (TauCeti.qPochhammerInf z q / TauCeti.qPochhammerInf (a * z) q) *
          ((TauCeti.qPochhammerInf (x * b) q)⁻¹ *
            ∑' n : ℕ, QCalculus.deformedQExp q u (y * b * q ^ n) *
              (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
                TauCeti.qPochhammer q q n) * z ^ n) := by rw [hdouble]
    _ = _ := by field_simp [hxb_inf, haz_inf]

/-- Disproof of the literal ${}_1\mathcal{R}_1$ identity in `theo_repre_DHP` (`cimart.tex:1157`)
at $(x, y, u, a, z, q, b) = (1, 0, 1, 0, 1/2, 1/2, 1/2)$ over $\mathbb{C}$. -/
theorem deformedBasicHypergeomPoly_one_one_cimart_false :
    deformedBasicHypergeomPoly (1 : ℂ) 0 1 ![1 / 2] ![(0 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) /
          (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2) *
            TauCeti.qPochhammerInf ((0 : ℂ) * (1 / 2)) (1 / 2))) *
        ∑' n : ℕ, QCalculus.deformedQExp (1 / 2 : ℂ) 1 ((0 : ℂ) * (1 / 2) * (1 / 2) ^ n) *
          (TauCeti.qPochhammer (0 : ℂ) (1 / 2) n *
            TauCeti.qPochhammer ((1 : ℂ) * (1 / 2)) (1 / 2) n /
            TauCeti.qPochhammer (1 / 2) (1 / 2) n) * (1 / 2 : ℂ) ^ n := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h12_inf : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hRHS : (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((0 : ℂ) * (1 / 2)) (1 / 2))) *
      ∑' n : ℕ, QCalculus.deformedQExp (1 / 2 : ℂ) 1 ((0 : ℂ) * (1 / 2) * (1 / 2) ^ n) *
        (TauCeti.qPochhammer (0 : ℂ) (1 / 2) n *
          TauCeti.qPochhammer ((1 : ℂ) * (1 / 2)) (1 / 2) n /
          TauCeti.qPochhammer (1 / 2) (1 / 2) n) * (1 / 2 : ℂ) ^ n = (2 : ℂ) := by
    have hpre : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((0 : ℂ) * (1 / 2)) (1 / 2)) = 1 := by
      simp only [one_mul, zero_mul, TauCeti.qPochhammerInf_zero_left, mul_one, div_self h12_inf]
    have hsum : (∑' n : ℕ, QCalculus.deformedQExp (1 / 2 : ℂ) 1 ((0 : ℂ) * (1 / 2) * (1 / 2) ^ n) *
          (TauCeti.qPochhammer (0 : ℂ) (1 / 2) n *
            TauCeti.qPochhammer ((1 : ℂ) * (1 / 2)) (1 / 2) n /
            TauCeti.qPochhammer (1 / 2) (1 / 2) n) * (1 / 2 : ℂ) ^ n) =
        ∑' n : ℕ, (1 / 2 : ℂ) ^ n := tsum_congr fun n ↦ by
      have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      simp only [zero_mul, QCalculus.deformedQExp_zero_right, one_mul,
        TauCeti.qPochhammer_zero_left, div_self hqn, mul_one]
    rw [hpre, one_mul, hsum, tsum_geometric_of_norm_lt_one hq]
    norm_num
  have hLHS : deformedBasicHypergeomPoly (1 : ℂ) 0 1 ![1 / 2] ![(0 : ℂ) * (1 / 2)] (1 / 2)
        (1 / 2) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n.choose 2) * (1 / 2 : ℂ) ^ n := by
    rw [deformedBasicHypergeomPoly_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    rw [deformedHomogPoly_zero_right, one_pow, one_mul, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, zero_mul, TauCeti.qPochhammer_zero_left, mul_one,
      div_self hqn, one_mul, show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  have hs_geom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs_norm : Summable fun n : ℕ ↦
      ‖(-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n.choose 2) * (1 / 2 : ℂ) ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs_geom
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_div,
      Complex.norm_ofNat]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hlt : ‖∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n.choose 2) * (1 / 2 : ℂ) ^ n‖ <
      ‖(2 : ℂ)‖ := by
    refine (norm_tsum_le_tsum_norm hs_norm).trans_lt ?_
    have hlt_real : (∑' n : ℕ, ‖(-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ (n.choose 2) * (1 / 2 : ℂ) ^ n‖) <
        ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
      refine hs_norm.tsum_lt_tsum (fun n ↦ ?_) (i := 2) ?_ hs_geom
      · simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_div,
          Complex.norm_ofNat]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      · norm_num [Nat.choose]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hlt_real
    norm_num at hlt_real ⊢
    exact hlt_real
  rw [hLHS, hRHS]
  exact fun h ↦ hlt.ne (congrArg norm h)

/-- Corollary 1 of `theo_repre_DHP` (`cimart.tex:1182-1199`): representation of
${}_2\mathrm{R}_1(x, y; z, 0; a z; q, b)$ as a ${}_3\phi_2$ series. -/
theorem rogersSzegoHypergeom_two_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hbx : ‖b * x‖ < 1)
    (hby : ‖b * y‖ < 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    rogersSzegoHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf z q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q *
            TauCeti.qPochhammerInf (b * y) q)) *
        QCalculus.phi32 a (b * x) (b * y) 0 0 q z := by
  have h := deformedBasicHypergeomPoly_two_one x y 1 a z b hq hz
    (by simpa only [mul_comm x b] using hbx)
    (Or.inr ⟨norm_one.le, by simpa only [mul_comm y b] using hby⟩) haz
  rw [rogersSzegoHypergeom_def, h, QCalculus.phi32_eq_tsum]
  have hsum_eq : (∑' n : ℕ, QCalculus.deformedQExp q 1 (y * b * q ^ n) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
          TauCeti.qPochhammer q q n) * z ^ n) =
      (TauCeti.qPochhammerInf (b * y) q)⁻¹ *
        ∑' n : ℕ, (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (b * x) q n *
          TauCeti.qPochhammer (b * y) q n /
          (TauCeti.qPochhammer q q n *
            (TauCeti.qPochhammer 0 q n * TauCeti.qPochhammer 0 q n))) * z ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hbyn : ‖b * y * q ^ n‖ < 1 := norm_pow_mul_lt_one' hq hby n
    rw [show y * b * q ^ n = b * y * q ^ n by ring, QCalculus.deformedQExp_one_mid hq hbyn,
      inv_qPochhammerInf_split_div' hq hby n, TauCeti.qPochhammer_zero_left, mul_one, mul_one,
      mul_comm x b]
    ring
  rw [hsum_eq, mul_comm x b, ← mul_assoc]
  congr 1
  rw [← div_eq_mul_inv, div_div, mul_comm (TauCeti.qPochhammerInf (b * x) q)
    (TauCeti.qPochhammerInf (a * z) q)]

/-- Corollary 11 (`cimart.tex:1214-1245`, `coro11`): representation of
${}_2\mathrm{P}_1(x, y; z, 0; a z; q, b)$ as a ${}_2\phi_1$ series. -/
theorem cauchyHypergeom_two_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hbx : ‖b * x‖ < 1)
    (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) (hby : ∀ k : ℕ, b * y * q ^ k ≠ 1) :
    cauchyHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (b * y) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
        QCalculus.phi21 a (b * x) (b * y) q z := by
  have h := deformedBasicHypergeomPoly_two_one x (-y) q a z b hq hz
    (by simpa only [mul_comm x b] using hbx) (Or.inl hq) haz
  rw [cauchyHypergeom_def, h, QCalculus.phi21_eq_tsum]
  have hsum_eq : (∑' n : ℕ, QCalculus.deformedQExp q q ((-y) * b * q ^ n) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
          TauCeti.qPochhammer q q n) * z ^ n) =
      TauCeti.qPochhammerInf (b * y) q *
        ∑' n : ℕ, (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (b * x) q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * y) q n)) * z ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show (-y) * b * q ^ n = -(b * y * q ^ n) by ring, QCalculus.deformedQExp_self_mid hq,
      qPochhammerInf_split_div' hq hby n, mul_comm x b]
    ring
  rw [hsum_eq, mul_comm x b]
  ring

/-- Deriving Heine's first transformation (`eqn_heine`) directly from `cauchyHypergeom_two_one`
(`coro11`) at $x = 1$, $y = c' / b'$, $a = a'$, $b = b'$, $z = z'$. -/
theorem cauchyHypergeom_two_one_eq_heine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a' : 𝕜) {b' c' q z' : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z'‖ < 1) (hb : ‖b'‖ < 1) (hb0 : b' ≠ 0)
    (hc : ∀ k : ℕ, c' * q ^ k ≠ 1) (haz : ∀ k : ℕ, a' * z' * q ^ k ≠ 1) :
    cauchyHypergeom 1 (c' / b') ![z', 0] ![a' * z'] q b' =
        QCalculus.phi21 (c' / b') z' (a' * z') q b' ∧
      QCalculus.phi21 a' b' c' q z' =
        (TauCeti.qPochhammerInf b' q * TauCeti.qPochhammerInf (a' * z') q) /
          (TauCeti.qPochhammerInf c' q * TauCeti.qPochhammerInf z' q) *
          QCalculus.phi21 (c' / b') z' (a' * z') q b' := by
  have hbridge : cauchyHypergeom 1 (c' / b') ![z', 0] ![a' * z'] q b' =
      QCalculus.phi21 (c' / b') z' (a' * z') q b' := by
    rw [cauchyHypergeom_eq_tsum, QCalculus.phi21_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [cauchyPoly_one_left, QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero]
    ring
  refine ⟨hbridge, ?_⟩
  have hcoro := cauchyHypergeom_two_one 1 (c' / b') a' z' b' hq hz
    (by simpa only [mul_one] using hb) haz (by simpa only [mul_div_cancel₀ _ hb0] using hc)
  rw [mul_one, mul_div_cancel₀ _ hb0, hbridge] at hcoro
  have hbz_inf : TauCeti.qPochhammerInf b' q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hb
  have hz_inf : TauCeti.qPochhammerInf z' q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hz
  have hc_inf : TauCeti.qPochhammerInf c' q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq hc
  have haz_inf : TauCeti.qPochhammerInf (a' * z') q ≠ 0 := TauCeti.qPochhammerInf_ne_zero hq haz
  calc
    QCalculus.phi21 a' b' c' q z'
        = (TauCeti.qPochhammerInf b' q * TauCeti.qPochhammerInf (a' * z') q /
            (TauCeti.qPochhammerInf c' q * TauCeti.qPochhammerInf z' q)) *
          ((TauCeti.qPochhammerInf z' q * TauCeti.qPochhammerInf c' q /
            (TauCeti.qPochhammerInf (a' * z') q * TauCeti.qPochhammerInf b' q)) *
            QCalculus.phi21 a' b' c' q z') := by
          field_simp [hbz_inf, hz_inf, hc_inf, haz_inf]
    _ = _ := by rw [← hcoro]

/-- Corollary 3 of `theo_repre_DHP` (`cimart.tex:1248-1259`): representation of
${}_2\mathrm{S}_1(x, y; z, 0; a z; q, b)$ in terms of `QCalculus.rogersRamanujanQExp`. -/
theorem stieltjesWigertHypergeom_two_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (hxb : ‖x * b‖ < 1)
    (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    stieltjesWigertHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf z q /
          (TauCeti.qPochhammerInf (x * b) q * TauCeti.qPochhammerInf (a * z) q)) *
        ∑' n : ℕ, QCalculus.rogersRamanujanQExp q (y * b * q ^ n) *
          (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
            TauCeti.qPochhammer q q n) * z ^ n := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h := deformedBasicHypergeomPoly_two_one x (q * y) (q ^ 2) a z b hq hz hxb (Or.inl hq2) haz
  rw [stieltjesWigertHypergeom_def, h]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [show q * y * b * q ^ n = q * (y * b * q ^ n) by ring, ← QCalculus.rogersRamanujanQExp_def]

/-- Corollary 4 of `theo_repre_DHP` (`cimart.tex:1260-1272`): representation of
${}_2\mathrm{E}_1(x, y; z, 0; a z; q, b)$ in terms of `QCalculus.extonQExp` over $\mathbb{C}$. -/
theorem extonHypergeom_two_one (x y a z b : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (hxb : ‖x * b‖ < 1) (haz : ∀ k : ℕ, a * z * q ^ k ≠ 1) :
    extonHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf z q /
          (TauCeti.qPochhammerInf (x * b) q * TauCeti.qPochhammerInf (a * z) q)) *
        ∑' n : ℕ, QCalculus.extonQExp q (y * b * q ^ n) *
          (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
            TauCeti.qPochhammer q q n) * z ^ n := by
  have h := deformedBasicHypergeomPoly_two_one x y (q ^ (1 / 2 : ℂ)) a z b hq hz hxb
    (Or.inl (norm_cpow_half_lt_one' hq)) haz
  rw [extonHypergeom_def, h]
  simp only [← QCalculus.extonQExp_def]

end RepreDHP

section GeneralizedHeine

private noncomputable def altQTerm (c w : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n.choose 2) * w ^ n / TauCeti.qPochhammer c (1 / 2) n

private lemma altQTerm_summable {c w : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (altQTerm c w) := by
  have hqR : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hb : ∀ j : Fin 1, ∀ k : ℕ, ![c] j * (1 / 2 : ℝ) ^ k ≠ 1 := fun j k h ↦ by
    fin_cases j
    dsimp at h
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : c * (1 / 2 : ℝ) ^ k ≤ c := mul_le_of_le_one_right hc0 hpow
    linarith
  refine (QCalculus.summable_basicHypergeomTerm_of_le (r := 1) (s := 1) le_rfl
    ![1 / 2] hqR hb w).congr fun n ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl, zpow_one]
  have hqn := (TauCeti.qPochhammer_pos (a := (1 / 2 : ℝ)) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) n).ne'
  dsimp only [altQTerm]
  field_simp [hqn]

private lemma altQTerm_abs_step {c w : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) (m : ℕ) :
    (1 / 2 : ℝ) ^ ((m + 1).choose 2) * w ^ (m + 1) / TauCeti.qPochhammer c (1 / 2) (m + 1) ≤
      (1 / 2 : ℝ) ^ (m.choose 2) * w ^ m / TauCeti.qPochhammer c (1 / 2) m := by
  have hch : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
  have hqp : 0 < TauCeti.qPochhammer c (1 / 2) m :=
    TauCeti.qPochhammer_pos (by linarith) (by norm_num) (by norm_num) m
  have hden : TauCeti.qPochhammer c (1 / 2) (m + 1) =
      TauCeti.qPochhammer c (1 / 2) m * (1 - c * (1 / 2 : ℝ) ^ m) := TauCeti.qPochhammer_succ c _ m
  have hpowm : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnum : (1 / 2 : ℝ) ^ m * w ≤ 1 / 2 := mul_le_of_le_one_left hw0 hpowm |>.trans hw1
  have hsub : (1 / 2 : ℝ) ≤ 1 - c * (1 / 2 : ℝ) ^ m := by
    have : c * (1 / 2 : ℝ) ^ m ≤ 1 / 2 := (mul_le_of_le_one_right hc0 hpowm).trans hc1
    linarith
  have hrat : (1 / 2 : ℝ) ^ m * w / (1 - c * (1 / 2 : ℝ) ^ m) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  rw [hch, pow_add, pow_succ w m, hden, div_eq_mul_inv, mul_inv]
  have hfac : (1 / 2 : ℝ) ^ m.choose 2 * (1 / 2 : ℝ) ^ m * (w ^ m * w) *
        ((TauCeti.qPochhammer c (1 / 2) m)⁻¹ * (1 - c * (1 / 2 : ℝ) ^ m)⁻¹) =
      ((1 / 2 : ℝ) ^ m.choose 2 * w ^ m / TauCeti.qPochhammer c (1 / 2) m) *
        ((1 / 2 : ℝ) ^ m * w / (1 - c * (1 / 2 : ℝ) ^ m)) := by ring
  exact hfac ▸ mul_le_of_le_one_right (by positivity) hrat

private lemma heine_one_one_counterexample (u : ℂ) :
    deformedBasicHypergeomPoly (1 : ℂ) 0 u ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2))) *
        deformedBasicHypergeomPoly ((1 / 4 : ℂ) / (1 / 2)) 0 u ![1 / 2]
          ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h14_inf : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h18_inf : TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hpre : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
      (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2)) = (3 / 2 : ℂ) := by
    have hsh1 : TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) =
        (3 / 4 : ℂ) * TauCeti.qPochhammerInf (1 / 8 : ℂ) (1 / 2) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 4 : ℂ)]
      norm_num
    have hsh2 : TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2) =
        (1 / 2 : ℂ) * TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) := by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq (1 / 2 : ℂ)]
      norm_num
    rw [show (1 / 2 : ℂ) * 1 * (1 / 2) = 1 / 4 by norm_num,
      show (1 / 4 : ℂ) * (1 / 2) = 1 / 8 by norm_num,
      show (1 / 2 : ℂ) * 1 = 1 / 2 by norm_num, hsh2, hsh1]
    field_simp [h14_inf, h18_inf]
    norm_num
  have hLHS : deformedBasicHypergeomPoly (1 : ℂ) 0 u ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2)
        (1 / 2) =
      ((∑' n : ℕ, altQTerm (1 / 8) (1 / 2) n : ℝ) : ℂ) := by
    rw [deformedBasicHypergeomPoly_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hqn : ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n).ne'
    rw [deformedHomogPoly_zero_right, one_pow, one_mul, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl,
      zpow_one]
    rw [show (1 / 4 : ℂ) * (1 / 2) = ((1 / 8 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simp only [← ofReal_qPochhammer']
    dsimp only [altQTerm]
    push_cast
    field_simp [hqn]
  have hRHS_series : deformedBasicHypergeomPoly ((1 / 4 : ℂ) / (1 / 2)) 0 u ![1 / 2]
        ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2) =
      ((∑' n : ℕ, altQTerm (1 / 4) (1 / 4) n : ℝ) : ℂ) := by
    rw [deformedBasicHypergeomPoly_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hqn : ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n).ne'
    rw [deformedHomogPoly_zero_right, show (1 / 4 : ℂ) / (1 / 2) = 1 / 2 by norm_num,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, show ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) from rfl,
      zpow_one]
    rw [show (1 / 2 : ℂ) * 1 * (1 / 2) = ((1 / 4 : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
    simp only [← ofReal_qPochhammer']
    dsimp only [altQTerm]
    push_cast
    rw [show (1 / 4 : ℂ) = (1 / 2 : ℂ) * (1 / 2) by norm_num, mul_pow]
    field_simp [hqn]
  have hsL : Summable (altQTerm (1 / 8) (1 / 2)) := altQTerm_summable (by norm_num) (by norm_num)
  have hsR : Summable (altQTerm (1 / 4) (1 / 4)) := altQTerm_summable (by norm_num) (by norm_num)
  have hev : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m) = 1 := fun m ↦ by rw [pow_mul, neg_one_sq, one_pow]
  have hod : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m + 1) = -1 := fun m ↦ by rw [pow_succ, hev, one_mul]
  have hLHS_le : ∑' n : ℕ, altQTerm (1 / 8) (1 / 2) n ≤ 1 := by
    have hpair : ∀ m : ℕ, altQTerm (1 / 8) (1 / 2) (2 * m + 1) +
        altQTerm (1 / 8) (1 / 2) (2 * m + 2) ≤ 0 := fun m ↦ by
      dsimp only [altQTerm]
      rw [hod m, show 2 * m + 2 = 2 * (m + 1) by omega, hev (m + 1)]
      simp only [one_mul, neg_mul, neg_div]
      have hstep := altQTerm_abs_step (c := 1 / 8) (w := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (2 * m + 1)
      rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega] at hstep
      linarith
    simpa only [altQTerm, pow_zero, Nat.choose_zero_succ, TauCeti.qPochhammer_zero,
      one_mul, div_one] using tsum_alternating_pair_le' hsL hpair
  have hRHS_gt : (2 / 3 : ℝ) < ∑' n : ℕ, altQTerm (1 / 4) (1 / 4) n := by
    have hpair : ∀ m : ℕ, 0 ≤ altQTerm (1 / 4) (1 / 4) (2 * m + 2) +
        altQTerm (1 / 4) (1 / 4) (2 * m + 3) := fun m ↦ by
      dsimp only [altQTerm]
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, hev (m + 1),
        show 2 * m + 3 = 2 * (m + 1) + 1 by omega, hod (m + 1)]
      simp only [one_mul, neg_mul, neg_div]
      linarith [altQTerm_abs_step (c := 1 / 4) (w := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (2 * (m + 1))]
    have h23 : 0 < altQTerm (1 / 4) (1 / 4) 2 + altQTerm (1 / 4) (1 / 4) 3 := by
      dsimp only [altQTerm]
      norm_num [TauCeti.qPochhammer_succ, Nat.choose]
    have h01 : altQTerm (1 / 4) (1 / 4) 0 + altQTerm (1 / 4) (1 / 4) 1 = 2 / 3 := by
      dsimp only [altQTerm]
      norm_num [TauCeti.qPochhammer_succ]
    linarith [lt_tsum_alternating_pair_two' hsR hpair h23]
  rw [hLHS, hpre, hRHS_series, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul]
  intro h
  have hreal := Complex.ofReal_injective h
  linarith

/-- Disproof of the literal ${}_1\mathcal{R}_1$ generalized Heine transformation in `theo_heine`
(`cimart.tex:1277-1289`) at $(x, y, u, a, z, b, q) = (1, 0, 1, 1/4, 1/2, 1/2, 1/2)$ over
$\mathbb{C}$. -/
theorem heine_deformed_one_one_cimart_false :
    deformedBasicHypergeomPoly (1 : ℂ) 0 1 ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2))) *
        deformedBasicHypergeomPoly ((1 / 4 : ℂ) / (1 / 2)) 0 1 ![1 / 2]
          ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2) :=
  heine_one_one_counterexample 1

/-- Repaired Theorem `theo_heine` (`cimart.tex:1275-1298`, Generalized Heine transformation)
for ${}_2\mathcal{R}_1$. -/
theorem heine_deformed_two_one {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y u a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hb0 : b ≠ 0)
    (hxb : ‖x * b‖ < 1) (huyb : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖y * b‖ < 1)) :
    deformedBasicHypergeomPoly x y u ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
        deformedBasicHypergeomPoly (a / b) y u ![z, 0] ![b * x * z] q b := by
  have haz_norm : ‖a * z‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg a) hz.le).trans_lt ha
  have hbxz_norm : ‖b * x * z‖ < 1 := by
    rw [norm_mul, mul_comm b x]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt hxb
  have haz : ∀ k : ℕ, a * z * q ^ k ≠ 1 := fun k h ↦
    (norm_pow_mul_lt_one' hq haz_norm k).ne (by rw [h, norm_one])
  have hbxz : ∀ k : ℕ, b * x * z * q ^ k ≠ 1 := fun k h ↦
    (norm_pow_mul_lt_one' hq hbxz_norm k).ne (by rw [h, norm_one])
  have ha_inf : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hbxz_inf : TauCeti.qPochhammerInf (b * x * z) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hbxz_norm
  have hL := deformedBasicHypergeomPoly_two_one x y u a z b hq hz hxb huyb haz
  have hR := deformedBasicHypergeomPoly_two_one (a / b) y u (b * x) z b hq hz
    (by simpa only [div_mul_cancel₀ _ hb0] using ha) huyb hbxz
  rw [div_mul_cancel₀ _ hb0] at hR
  rw [hL, hR]
  have hsum : (∑' n : ℕ, QCalculus.deformedQExp q u (y * b * q ^ n) *
        (TauCeti.qPochhammer a q n * TauCeti.qPochhammer (x * b) q n /
          TauCeti.qPochhammer q q n) * z ^ n) =
      ∑' n : ℕ, QCalculus.deformedQExp q u (y * b * q ^ n) *
        (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer a q n /
          TauCeti.qPochhammer q q n) * z ^ n := tsum_congr fun n ↦ by
    rw [mul_comm (TauCeti.qPochhammer a q n), mul_comm x b]
  rw [hsum, mul_comm x b]
  set S := ∑' n : ℕ, QCalculus.deformedQExp q u (y * b * q ^ n) *
    (TauCeti.qPochhammer (b * x) q n * TauCeti.qPochhammer a q n /
      TauCeti.qPochhammer q q n) * z ^ n
  calc
    TauCeti.qPochhammerInf z q /
        (TauCeti.qPochhammerInf (b * x) q * TauCeti.qPochhammerInf (a * z) q) * S
        = (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q /
            (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
          (TauCeti.qPochhammerInf z q /
            (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q) * S) := by
          field_simp [ha_inf, hbxz_inf]

/-- Literal `cimart.tex:1303` specialization $u = q, x = 1, y = -c / b, z = b, a = b$ of
`heine_deformed_two_one`, reducing diagonally to ${}_2\phi_1(c / b, b; b^2; q, b)$. -/
theorem heine_deformed_two_one_cauchy_eq_special {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (c : 𝕜) {b q : 𝕜} (hq : ‖q‖ < 1) (hb0 : b ≠ 0) (hb : ‖b‖ < 1) :
    deformedBasicHypergeomPoly 1 (-c / b) q ![b, 0] ![b * b] q b =
      (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (b * 1 * b) q /
        (TauCeti.qPochhammerInf (b * b) q * TauCeti.qPochhammerInf (b * 1) q)) *
        deformedBasicHypergeomPoly (b / b) (-c / b) q ![b, 0] ![b * 1 * b] q b ∧
      deformedBasicHypergeomPoly 1 (-c / b) q ![b, 0] ![b * b] q b =
        QCalculus.phi21 (c / b) b (b ^ 2) q b := by
  refine ⟨heine_deformed_two_one 1 (-c / b) q b b b hq hb hb hb0
    (by simpa only [one_mul] using hb) (Or.inl hq), ?_⟩
  rw [deformedBasicHypergeomPoly_eq_tsum, QCalculus.phi21_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [show (-c / b : 𝕜) = -(c / b) by ring, ← cauchyPoly_eq_deformedHomogPoly, cauchyPoly_one_left,
    QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
    show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero, sq]
  ring

/-- General specialization $u = q, x = 1, y = -a', z = b', a = c' / b', b = z'$ of
`heine_deformed_two_one`, yielding Heine's second transformation (with $z' = 0$ handled directly).
-/
theorem heine_deformed_two_one_cauchy_eq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a' : 𝕜) {b' c' q z' : 𝕜} (hq : ‖q‖ < 1) (hb : ‖b'‖ < 1) (hz : ‖z'‖ < 1)
    (hcb : ‖c' / b'‖ < 1) (hb0 : b' ≠ 0) (hc0 : c' ≠ 0) :
    QCalculus.phi21 a' b' c' q z' =
      (TauCeti.qPochhammerInf (c' / b') q * TauCeti.qPochhammerInf (b' * z') q /
          (TauCeti.qPochhammerInf c' q * TauCeti.qPochhammerInf z' q)) *
        QCalculus.phi21 (a' * b' * z' / c') b' (b' * z') q (c' / b') := by
  have hc_norm : ‖c'‖ < 1 := by
    rw [← div_mul_cancel₀ c' hb0, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt hcb
  have hc_inf : TauCeti.qPochhammerInf c' q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hc_norm
  have hcb_inf : TauCeti.qPochhammerInf (c' / b') q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcb
  by_cases hz0 : z' = 0
  · subst hz0
    simp only [mul_zero, TauCeti.qPochhammerInf_zero_left, mul_one,
      QCalculus.phi21_eq_tsum, zero_div]
    have hLHS : (∑' k : ℕ, TauCeti.qPochhammer a' q k * TauCeti.qPochhammer b' q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c' q k) * (0 : 𝕜) ^ k) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; rw [zero_pow hk, mul_zero]
    have hRHS : (∑' k : ℕ, TauCeti.qPochhammer (0 : 𝕜) q k * TauCeti.qPochhammer b' q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer 0 q k) * (c' / b') ^ k) =
        TauCeti.qPochhammerInf c' q / TauCeti.qPochhammerInf (c' / b') q := by
      have hsimp : (∑' k : ℕ, TauCeti.qPochhammer (0 : 𝕜) q k * TauCeti.qPochhammer b' q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer 0 q k) * (c' / b') ^ k) =
          ∑' k : ℕ, TauCeti.qPochhammer b' q k / TauCeti.qPochhammer q q k * (c' / b') ^ k :=
        tsum_congr fun k ↦ by rw [TauCeti.qPochhammer_zero_left, one_mul, mul_one]
      rw [hsimp, QCalculus.tsum_qBinomial b' hq hcb, mul_comm b' (c' / b'), div_mul_cancel₀ _ hb0]
    rw [hLHS, hRHS, div_mul_div_cancel₀ hc_inf, div_self hcb_inf]
  · have h := heine_deformed_two_one 1 (-a') q (c' / b') b' z' hq hb hcb hz0
      (by simpa only [one_mul] using hz) (Or.inl hq)
    have hLHS : deformedBasicHypergeomPoly 1 (-a') q ![b', 0] ![c' / b' * b'] q z' =
        QCalculus.phi21 a' b' c' q z' := by
      rw [deformedBasicHypergeomPoly_eq_tsum, QCalculus.phi21_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [div_mul_cancel₀ _ hb0, ← neg_neg a', ← cauchyPoly_eq_deformedHomogPoly,
        cauchyPoly_one_left, QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
        show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero]
      ring
    have hRHS : deformedBasicHypergeomPoly (c' / b' / z') (-a') q ![b', 0] ![z' * 1 * b'] q z' =
        QCalculus.phi21 (a' * b' * z' / c') b' (b' * z') q (c' / b') := by
      rw [deformedBasicHypergeomPoly_eq_tsum, QCalculus.phi21_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      have hcbz : c' / b' / z' ≠ 0 := div_ne_zero (div_ne_zero hc0 hb0) hz0
      rw [← cauchyPoly_eq_deformedHomogPoly, cauchyPoly_eq_pow_mul_qPochhammer' hcbz a' q n,
        QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
        show ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) from rfl, zpow_zero]
      have harg : a' / (c' / b' / z') = a' * b' * z' / c' := by
        field_simp [hb0, hc0, hz0]
      have hpow : (c' / b' / z') ^ n * z' ^ n = (c' / b') ^ n := by
        rw [← mul_pow, div_mul_cancel₀ _ hz0]
      rw [harg, mul_comm z' b']
      calc
        ((c' / b' / z') ^ n * TauCeti.qPochhammer (a' * b' * z' / c') q n) *
            (TauCeti.qPochhammer b' q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b' * z') q n) * z' ^ n)
            = ((c' / b' / z') ^ n * z' ^ n) *
                (TauCeti.qPochhammer (a' * b' * z' / c') q n * TauCeti.qPochhammer b' q n /
                  (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b' * z') q n)) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hLHS, hRHS, div_mul_cancel₀ _ hb0, mul_one, mul_comm z' b'] at h
    exact h

/-- Repaired Rogers--Szegő specialization of `theo_heine` (`cimart.tex:1305-1319`), using
${}_2\mathrm{R}_1$. -/
theorem rogersSzegoHypergeom_heine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hb0 : b ≠ 0)
    (hbx : ‖b * x‖ < 1) (hby : ‖b * y‖ < 1) :
    rogersSzegoHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
        rogersSzegoHypergeom (a / b) y ![z, 0] ![b * x * z] q b := by
  rw [rogersSzegoHypergeom_def, rogersSzegoHypergeom_def]
  exact heine_deformed_two_one x y 1 a z b hq hz ha hb0 (by simpa only [mul_comm x b] using hbx)
    (Or.inr ⟨norm_one.le, by simpa only [mul_comm y b] using hby⟩)

/-- Repaired Cauchy specialization of `theo_heine` (`cimart.tex:1321-1335`), using
${}_2\mathrm{P}_1$. -/
theorem cauchyHypergeom_heine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hb0 : b ≠ 0)
    (hbx : ‖b * x‖ < 1) :
    cauchyHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
        cauchyHypergeom (a / b) y ![z, 0] ![b * x * z] q b := by
  rw [cauchyHypergeom_def, cauchyHypergeom_def]
  exact heine_deformed_two_one x (-y) q a z b hq hz ha hb0 (by simpa only [mul_comm x b] using hbx)
    (Or.inl hq)

/-- Repaired Stieltjes--Wigert specialization of `theo_heine` (`cimart.tex:1337-1351`), using
${}_2\mathrm{S}_1$. -/
theorem stieltjesWigertHypergeom_heine {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (x y a z b : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hb0 : b ≠ 0)
    (hbx : ‖b * x‖ < 1) :
    stieltjesWigertHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
        stieltjesWigertHypergeom (a / b) y ![z, 0] ![b * x * z] q b := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [stieltjesWigertHypergeom_def, stieltjesWigertHypergeom_def]
  exact heine_deformed_two_one x (q * y) (q ^ 2) a z b hq hz ha hb0
    (by simpa only [mul_comm x b] using hbx) (Or.inl hq2)

/-- Repaired Exton specialization of `theo_heine` (`cimart.tex:1353-1367`), using
${}_2\mathrm{E}_1$ over $\mathbb{C}$. -/
theorem extonHypergeom_heine (x y a z b : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1)
    (ha : ‖a‖ < 1) (hb0 : b ≠ 0) (hbx : ‖b * x‖ < 1) :
    extonHypergeom x y ![z, 0] ![a * z] q b =
      (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (b * x * z) q /
          (TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b * x) q)) *
        extonHypergeom (a / b) y ![z, 0] ![b * x * z] q b := by
  rw [extonHypergeom_def, extonHypergeom_def]
  exact heine_deformed_two_one x y (q ^ (1 / 2 : ℂ)) a z b hq hz ha hb0
    (by simpa only [mul_comm x b] using hbx) (Or.inl (norm_cpow_half_lt_one' hq))

/-- Disproof of the literal ${}_1\mathrm{R}_1$, ${}_1\mathrm{P}_1$, ${}_1\mathrm{S}_1$, and
${}_1\mathrm{E}_1$ statements in `cimart.tex:1305-1367` at
$(x, y, a, z, b, q) = (1, 0, 1/4, 1/2, 1/2, 1/2)$ over $\mathbb{C}$. -/
theorem heine_specializations_one_one_cimart_false :
    (rogersSzegoHypergeom (1 : ℂ) 0 ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2))) *
        rogersSzegoHypergeom ((1 / 4 : ℂ) / (1 / 2)) 0 ![1 / 2]
          ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2)) ∧
    (cauchyHypergeom (1 : ℂ) 0 ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2))) *
        cauchyHypergeom ((1 / 4 : ℂ) / (1 / 2)) 0 ![1 / 2]
          ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2)) ∧
    (stieltjesWigertHypergeom (1 : ℂ) 0 ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2))) *
        stieltjesWigertHypergeom ((1 / 4 : ℂ) / (1 / 2)) 0 ![1 / 2]
          ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2)) ∧
    (extonHypergeom (1 : ℂ) 0 ![1 / 2] ![(1 / 4 : ℂ) * (1 / 2)] (1 / 2) (1 / 2) ≠
      (TauCeti.qPochhammerInf (1 / 4 : ℂ) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1 * (1 / 2)) (1 / 2) /
        (TauCeti.qPochhammerInf ((1 / 4 : ℂ) * (1 / 2)) (1 / 2) *
          TauCeti.qPochhammerInf ((1 / 2 : ℂ) * 1) (1 / 2))) *
        extonHypergeom ((1 / 4 : ℂ) / (1 / 2)) 0 ![1 / 2]
          ![(1 / 2 : ℂ) * 1 * (1 / 2)] (1 / 2) (1 / 2)) := by
  rw [rogersSzegoHypergeom_def, rogersSzegoHypergeom_def,
    cauchyHypergeom_def, cauchyHypergeom_def,
    stieltjesWigertHypergeom_def, stieltjesWigertHypergeom_def,
    extonHypergeom_def, extonHypergeom_def]
  simp only [neg_zero, mul_zero]
  exact ⟨heine_one_one_counterexample 1, heine_one_one_counterexample (1 / 2 : ℂ),
    heine_one_one_counterexample ((1 / 2 : ℂ) ^ 2),
    heine_one_one_counterexample ((1 / 2 : ℂ) ^ (1 / 2 : ℂ))⟩

end GeneralizedHeine

end Papers.arxiv_2409_06878
