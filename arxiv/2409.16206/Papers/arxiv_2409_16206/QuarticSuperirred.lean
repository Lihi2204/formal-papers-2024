module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v7),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16206.Defs
public import Papers.arxiv_2409_16206.DescentQuartics
public import Papers.arxiv_2409_16206.SchinzelCriterion
public import PaperLib.FieldTheory.KummerExtension.Capelli
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Polynomial.Content

import Papers.arxiv_2409_16206.MordellCurveSix
import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# $2$-Superirreducible Families in Degree $4$ and Higher Even Degrees

This module formalizes Section 5 and Theorem 1.3 / Remark 1.4 of Lara Du's paper
*$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
(arXiv:2409.16206v7). All results in this file are proved under standard Lean axioms.

## Main declarations

* `not_isKSuperirreducible_of_even_terms`, `thm_eventerms_counterexample`,
  `not_isKSuperirreducible_two_monic_quartic`: non-$N$-superirreducibility for degree-$2N$
  polynomials with nonzero linear term and vanishing higher odd terms ($N \ge 2$), counterexample
  $X^2 + X + 1$ at $N = 1$, and quartic criterion $8c - 4ab + a^3 \neq 0$.
* `not_irreducible_X_pow_four_mul_sub_C_iff`, `irreducible_X_pow_four_mul_add_C_iff`,
  `irreducible_X_pow_eight_mul_add_C_div`: Capelli criteria for $X^{4k} \pm c$ over $\mathbb{Q}$ and
  the degree-doubling irreducibility lemma for $X^{8k} + E / b^{4k}$.
* `algebra_norm_rat_linear_root_X_pow_even_add_C`, `isKSuperirreducible_two_X_pow_four_mul_add_C`,
  `isKSuperirreducible_two_X_pow_add_C_mul_pow`: norm formula
  $N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(u \alpha + v) = v^{2m} + E u^{2m}$, $2$-superirreducibility
  criterion for $X^{4k} + E$, and scaling invariance for $X^d + E a^d$.
* `irreducible_X_pow_four_add_one`, `irreducible_X_pow_four_add_two`,
  `irreducible_X_pow_four_add_prime`, `irreducible_X_pow_four_add_two_prime`,
  `irreducible_X_pow_four_add_four_prime`, `irreducible_X_pow_four_sub_prime`,
  `isKSuperirreducible_two_X_pow_four_add_one`, `isKSuperirreducible_two_X_pow_four_add_two`,
  `isKSuperirreducible_two_X_pow_four_add_prime`,
  `isKSuperirreducible_two_X_pow_four_add_two_prime`,
  `isKSuperirreducible_two_X_pow_four_add_four_prime`,
  `isKSuperirreducible_two_X_pow_four_sub_prime`: irreducibility and $2$-superirreducibility of
  $X^4 + 1$, $X^4 + 2$, $X^4 + p$, $X^4 + 2p$, $X^4 + 4p$, and $X^4 - p$, with scaled families.
* `isKSuperirreducible_two_X_pow_four_add_of_elliptic_no_nonzero_rat`,
  `isKSuperirreducible_two_X_pow_four_add_of_weierstrassCurve`: $2$-superirreducibility of
  $X^4 + c$ when $y^2 = x^3 + c x$ has only the rational points $\mathcal{O}$ and $(0, 0)$.
* `nontrivial_sol_X4_add_3Y4_eq_Z2`, `nontrivial_sol_X4_add_5Y4_eq_Z2`,
  `isKSuperirreducible_two_X_pow_four_sub_three`, `isKSuperirreducible_two_X_pow_four_add_six`,
  `isKSuperirreducible_two_X_pow_four_add_seven`: $d = 3, 5$ counterexamples and
  $2$-superirreducibility of $X^4 - 3$, $X^4 + 6$, and $X^4 + 7$.
* `isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four`,
  `isKSuperirreducible_two_X_pow_four_mul_two_pow_add_coeff_mul_pow_four`,
  `rmk_deg4best_counterexample`: higher-degree families $X^{4k} + D a^4$ for
  $D \in \{1, 2, -3, 6, 7\}$ and counterexample $X^{12} + 1$ at $k = 3$.
* `genquartics_norm_identity`, `ternary_diag_universal_sol`,
  `thm_genquartics_counterexample_rat_and_int`, `thm_genquartics_counterexample_int_content`,
  `isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat`,
  `irreducible_C_mul_X_pow_four_mul_add_C_comp_of_isPrimitive`,
  `irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic`: norm identity, counterexamples, and
  repaired theorems over $\mathbb{Q}$ and $\mathbb{Z}$ for $a X^{4k} + b$.
* `no_rat_sol_y2_eq_x6_add_6`, `irreducible_X_pow_six_mul_add_six_mul_pow`,
  `isKSuperirreducible_two_X_pow_six_mul_add_six_mul_pow`: non-existence of rational solutions to
  $y^2 = x^6 + 6$, irreducibility, and unconditional $2$-superirreducibility of
  $X^{6k} + 6 a^{6k}$ over $\mathbb{Q}$.
* `intro_fraction_field_counterexample`: joint counterexample showing $X^4 + 1$ is
  $2$-superirreducible over $\mathbb{Q}$ yet fails $2$-superirreducibility over $\mathbb{Z}$.

## Source correspondence

* Section 5, Theorem 5.1 & Corollary 5.2:
  `not_isKSuperirreducible_of_even_terms`, `thm_eventerms_counterexample`,
  `not_isKSuperirreducible_two_monic_quartic`.
* Section 5, Remark 5.5: `not_irreducible_X_pow_four_mul_sub_C_iff`,
  `irreducible_X_pow_four_mul_add_C_iff`, `irreducible_X_pow_eight_mul_add_C_div`.
* Section 1, Theorem 1.3 & Remark 1.4:
  `isKSuperirreducible_two_X_pow_four_add_one`, `isKSuperirreducible_two_X_pow_four_add_two`,
  `isKSuperirreducible_two_X_pow_four_add_prime`,
  `isKSuperirreducible_two_X_pow_four_add_two_prime`,
  `isKSuperirreducible_two_X_pow_four_add_four_prime`,
  `isKSuperirreducible_two_X_pow_four_sub_prime`, and scaled variants.
* Section 1, fraction-field vs. domain remark: `intro_fraction_field_counterexample`.
* Section 5, Referee Remark, $d = 3, 5$ examples & Remark 5.6:
  `isKSuperirreducible_two_X_pow_four_add_of_elliptic_no_nonzero_rat`,
  `isKSuperirreducible_two_X_pow_four_add_of_weierstrassCurve`,
  `nontrivial_sol_X4_add_3Y4_eq_Z2`, `nontrivial_sol_X4_add_5Y4_eq_Z2`,
  `isKSuperirreducible_two_X_pow_four_sub_three`, `isKSuperirreducible_two_X_pow_four_add_six`,
  `isKSuperirreducible_two_X_pow_four_add_seven`.
* Section 5, Remark 5.8:
  `isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four`,
  `isKSuperirreducible_two_X_pow_four_mul_two_pow_add_coeff_mul_pow_four`,
  `rmk_deg4best_counterexample`.
* Section 5, Theorem 5.9 & Remark 5.10: `genquartics_norm_identity`,
  `ternary_diag_universal_sol`, `thm_genquartics_counterexample_rat_and_int`,
  `thm_genquartics_counterexample_int_content`,
  `isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat`,
  `irreducible_C_mul_X_pow_four_mul_add_C_comp_of_isPrimitive`,
  `irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic`,
  `no_rat_sol_y2_eq_x6_add_6`, `irreducible_X_pow_six_mul_add_six_mul_pow`,
  `isKSuperirreducible_two_X_pow_six_mul_add_six_mul_pow`.

## Formalization Notes

* Section 1 (line 334 of arXiv:2409.16206v7) states that $2$-superirreducibility over the
  fraction field $F$ implies $2$-superirreducibility over $R$. `intro_fraction_field_counterexample`
  combines `isKSuperirreducible_two_X_pow_four_add_one` and
  `not_isKSuperirreducible_two_X_pow_four_add_one_int` to show this fails for $X^4 + 1$ over
  $\mathbb{Q}$ vs. $\mathbb{Z}$.
* Theorem 5.1 of arXiv:2409.16206v7 omits the lower bound $N \ge 2$: when
  $N = 1$, $f(X) = X^2 + X + 1 \in \mathbb{Q}[X]$ has degree $2 = 2 \cdot 1$, nonzero linear
  coefficient, and no higher odd terms, yet is $1$-superirreducible over $\mathbb{Q}$
  (`thm_eventerms_counterexample`). The theorem holds for all $N \ge 2$
  (`not_isKSuperirreducible_of_even_terms`).
* Remark 5.8 claims that all polynomials in $\{X^{4k} + D a^4\}$ for
  $D \in \{1, 2, -3, 6, 7\}$ and $k \ge 1$ are $2$-superirreducible over $\mathbb{Q}$. When $k$ has
  an odd prime factor, $X^{4k} + D a^4$ can be reducible over $\mathbb{Q}$ (for instance
  $X^{12} + 1 = (X^4 + 1)(X^8 - X^4 + 1)$ at $k = 3, D = 1, a = 1$, formalized in
  `rmk_deg4best_counterexample`). Adding irreducibility of $X^{4k} + D a^4$ (which holds
  unconditionally when $k = 2^m$) repairs the statement.
* Theorem 5.9 states that for coprime integers $a, b$, $a X^{4k} + b$ is
  $2$-superirreducible over $\mathbb{Z}$ whenever it is irreducible and either $a$ is a non-square
  mod $b$ or $b$ is a non-square mod $a$. First, the norm equation
  $N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(m \alpha + n) = z^2$ yields
  $a (n^{2k})^2 + b (m^{2k})^2 = a z^2$ (`genquartics_norm_identity`) rather than
  $a x^2 + b y^2 - z^2 = 0$, and $a X^2 + b Y^2 = a Z^2$ admits the universal non-trivial
  solution $(a b - 1, 2 a, a b + 1)$ (`ternary_diag_universal_sol`). Second, $f(X) = 9 X^4 + 11$
  has $\gcd(9, 11) = 1$, is irreducible over $\mathbb{Z}$ and $\mathbb{Q}$, and $11$ is a
  non-square mod $9$, yet $f(30 X^2 + 14 X)$ factors over both $\mathbb{Z}$ and $\mathbb{Q}$
  (`thm_genquartics_counterexample_rat_and_int`). Third, $f(X) = 2 X^4 + 3$ has $\gcd(2, 3) = 1$
  with $2$ a non-square mod $3$ (and $3 \equiv 1^2 \pmod 2$), and $f(5 X^2 + 1)$ is irreducible
  over $\mathbb{Q}$, yet $f(5 X^2 + 1) = 5 (250 X^8 + 200 X^6 + 60 X^4 + 8 X^2 + 1)$ is reducible
  over $\mathbb{Z}$ (`thm_genquartics_counterexample_int_content`). Repaired versions over
  $\mathbb{Q}$ and $\mathbb{Z}$ are formalized in
  `isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat`,
  `irreducible_C_mul_X_pow_four_mul_add_C_comp_of_isPrimitive`, and
  `irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16206

open Polynomial IntermediateField

section Helpers

private lemma not_irreducible_of_dvd_of_natDegree_lt_rat {p h : ℚ[X]} (hh : h ≠ 0) (hdvd : p ∣ h)
    (hp0 : 0 < p.natDegree) (hph : p.natDegree < h.natDegree) : ¬ Irreducible h := by
  intro hirr
  obtain ⟨q, rfl⟩ := hdvd
  have hdeg : p.natDegree + q.natDegree = (p * q).natDegree :=
    (natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)).symm
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_of_natDegree_pos p hp0 hu
  · exact not_isUnit_of_natDegree_pos q (by omega) hu

private lemma exists_root_splittingField {f : ℚ[X]} (hf : 0 < f.natDegree) :
    ∃ α : f.SplittingField, aeval α f = 0 := by
  let K := f.SplittingField
  have hmap_ne : f.map (algebraMap ℚ K) ≠ 0 := Polynomial.map_ne_zero (ne_zero_of_natDegree_gt hf)
  have hcard : (f.map (algebraMap ℚ K)).roots.card = f.natDegree := by
    rw [← (SplittingField.splits f).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ K).injective]
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (hcard ▸ hf))
  exact ⟨α, by simpa [aeval_def] using (mem_roots hmap_ne).mp hα⟩

private lemma minpoly_and_finrank_of_irreducible {K : Type*} [Field K] [Algebra ℚ K] {f : ℚ[X]}
    (hirr : Irreducible f) {α : K} (hα : aeval α f = 0) :
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
    aeval α₀ f = 0 ∧
      @Module.finrank ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra.toModule = f.natDegree ∧
      @FiniteDimensional ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra.toModule := by
  intro α₀
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hirr.ne_zero
  let f₀ : ℚ[X] := C f.leadingCoeff⁻¹ * f
  have hf₀_mon : f₀.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hf₀_irr : Irreducible f₀ :=
    (associated_unit_mul_left f _ (isUnit_C.mpr (inv_ne_zero hlc).isUnit)).irreducible_iff.mpr hirr
  have hα_f₀ : aeval α f₀ = 0 := by rw [aeval_mul, hα, mul_zero]
  have hα_int : IsIntegral ℚ α := ⟨f₀, hf₀_mon, hα_f₀⟩
  have halg : (ℚ⟮α⟯.algebra' : Algebra ℚ ↥ℚ⟮α⟯) = DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  have hα₀ : aeval α₀ f = 0 := by
    rw [← halg]; exact Subtype.ext ((IntermediateField.aeval_coe (S := ℚ⟮α⟯) α₀ f).symm.trans hα)
  have hmin : minpoly ℚ α = f₀ := (minpoly.eq_of_irreducible_of_monic hf₀_irr hα_f₀ hf₀_mon).symm
  have hmod : (ℚ⟮α⟯.module' : Module ℚ ↥ℚ⟮α⟯) = DivisionRing.toRatAlgebra.toModule :=
    congrArg (@Algebra.toModule ℚ ↥ℚ⟮α⟯ _ _) halg
  have hfin : @Module.finrank ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra.toModule = f.natDegree := by
    rw [← hmod, IntermediateField.adjoin.finrank hα_int, hmin, natDegree_C_mul (inv_ne_zero hlc)]
  exact ⟨hα₀, hfin, hmod ▸ IntermediateField.adjoin.finiteDimensional hα_int⟩

private lemma norm_algebraMap_sub_root_eq_eval_field {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {m : ℕ} (hm : 1 ≤ m) (E : ℚ)
    (hirr : Irreducible (X ^ (2 * m) + C E : ℚ[X])) (hfin : Module.finrank ℚ L = 2 * m)
    {α₀ : L} (hα₀ : aeval α₀ (X ^ (2 * m) + C E : ℚ[X]) = 0) (r : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ L r - α₀) = r ^ (2 * m) + E := by
  let f : ℚ[X] := X ^ (2 * m) + C E
  let β : L := algebraMap ℚ L r - α₀
  let lin : ℚ[X] := C (-1) * X + C r
  have hlin_deg : lin.natDegree = 1 :=
    natDegree_eq_one.mpr ⟨-1, neg_ne_zero.mpr one_ne_zero, r, rfl⟩
  let g : ℚ[X] := f.comp lin
  have hg_irr : Irreducible g :=
    ((isKSuperirreducible_iff 1 f).mp (Irreducible.isKSuperirreducible_one hirr)).2
      lin (hlin_deg ▸ by decide) (hlin_deg ▸ le_rfl)
  let q : ℚ[X] := X ^ 2 + C (-2 * r) * X + C (r ^ 2)
  have hlin_sq : lin ^ 2 = q := by
    refine Polynomial.funext fun x => ?_
    simp only [lin, q, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hq_mon : q.Monic := by
    have hlt : (C (-2 * r) * X + C (r ^ 2) : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      have hle : (C (-2 * r) * X + C (r ^ 2) : ℚ[X]).natDegree ≤ 1 := by compute_degree!
      rw [natDegree_X_pow]; omega
    rw [show q = X ^ 2 + (C (-2 * r) * X + C (r ^ 2)) by ring]
    exact (monic_X_pow 2).add_of_left (degree_lt_degree hlt)
  have hq_deg : q.natDegree = 2 := by
    refine le_antisymm (by dsimp only [q]; compute_degree!) (le_natDegree_of_ne_zero (by
      dsimp only [q]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num))
  have hg_eq : g = q ^ m + C E := by
    dsimp only [g, f]; rw [add_comp, pow_comp, C_comp, X_comp, pow_mul, hlin_sq]
  have hqm_deg : (q ^ m).natDegree = 2 * m := by rw [hq_mon.natDegree_pow, hq_deg, mul_comm]
  have hce_lt : (C E : ℚ[X]).natDegree < (q ^ m).natDegree := by rw [natDegree_C, hqm_deg]; omega
  have hg_mon : g.Monic := hg_eq ▸ (hq_mon.pow m).add_of_left (degree_lt_degree hce_lt)
  have hg_deg : g.natDegree = 2 * m := by
    rw [hg_eq, natDegree_add_eq_left_of_natDegree_lt hce_lt, hqm_deg]
  have hβ_root : aeval β g = 0 := by
    simp only [g, lin, f, aeval_comp, aeval_add, aeval_mul, aeval_C, aeval_X]
    have harg : algebraMap ℚ L (-1) * β + algebraMap ℚ L r = α₀ := by
      dsimp only [β]; rw [map_neg, map_one]; ring
    rw [harg]
    simpa [f] using hα₀
  have hmin_β : minpoly ℚ β = g := (minpoly.eq_of_irreducible_of_monic hg_irr hβ_root hg_mon).symm
  have hrel : Module.finrank ℚ⟮β⟯ L = 1 := by
    have hmul := minpoly.natDegree_mul_finrank_adjoin (K := ℚ) β
    rw [hmin_β, hg_deg, hfin] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m) (hmul.trans (mul_one _).symm)
  have hg0 : g.coeff 0 = r ^ (2 * m) + E := by
    rw [coeff_zero_eq_eval_zero, eval_comp]; simp [f, lin]
  rw [Algebra.norm_eq_neg_one_pow_mul_coeff_zero_pow β,
    hmin_β, hg_deg, hg0, hrel, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma algebra_norm_rat_linear_root_field {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {m : ℕ} (hm : 1 ≤ m) (E : ℚ)
    (hirr : Irreducible (X ^ (2 * m) + C E : ℚ[X])) (hfin : Module.finrank ℚ L = 2 * m)
    {α₀ : L} (hα₀ : aeval α₀ (X ^ (2 * m) + C E : ℚ[X]) = 0) (u v : ℚ) :
    Algebra.norm ℚ (u • α₀ + algebraMap ℚ L v) = v ^ (2 * m) + E * u ^ (2 * m) := by
  by_cases hu : u = 0
  · subst hu
    rw [zero_smul, zero_add, Algebra.norm_algebraMap, hfin, zero_pow (by omega), mul_zero,
      add_zero]
  · have hfac : u • α₀ + algebraMap ℚ L v =
        algebraMap ℚ L (-u) * (algebraMap ℚ L (-v / u) - α₀) := by
      rw [Algebra.smul_def]
      have h1 : (-u) * (-v / u) = v := by field_simp
      calc algebraMap ℚ L u * α₀ + algebraMap ℚ L v
          = algebraMap ℚ L ((-u) * (-v / u)) - algebraMap ℚ L (-u) * α₀ := by
              rw [h1, map_neg]; ring
        _ = algebraMap ℚ L (-u) * (algebraMap ℚ L (-v / u) - α₀) := by
              rw [map_mul, mul_sub]
    have hnorm_sub : Algebra.norm ℚ (algebraMap ℚ L (-v / u) - α₀) = (-v / u) ^ (2 * m) + E :=
      norm_algebraMap_sub_root_eq_eval_field hm E hirr hfin hα₀ (-v / u)
    rw [hfac, map_mul, Algebra.norm_algebraMap, hfin, hnorm_sub]
    have hneg_u : (-u) ^ (2 * m) = u ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    have hneg_vu : (-v / u) ^ (2 * m) = v ^ (2 * m) / u ^ (2 * m) := by
      rw [neg_div, pow_mul, neg_sq, ← pow_mul, div_pow]
    rw [hneg_u, hneg_vu]; field_simp

private lemma irreducible_C_mul_iff_rat {a : ℚ} (ha : a ≠ 0) (f : ℚ[X]) :
    Irreducible (C a * f) ↔ Irreducible f :=
  (associated_unit_mul_left f (C a) (isUnit_C.mpr ha.isUnit)).irreducible_iff

private lemma irreducible_scalePoly_iff_rat (k : ℕ) (E a : ℚ) (ha : a ≠ 0) :
    Irreducible (X ^ k + C (E * a ^ k) : ℚ[X]) ↔ Irreducible (X ^ k + C E : ℚ[X]) := by
  let f : ℚ[X] := X ^ k + C E
  have hf_deg : f.natDegree = k := natDegree_X_pow_add_C
  have hscale : scalePoly a f = X ^ k + C (E * a ^ k) := by
    rw [scalePoly_apply, hf_deg]
    simp only [f, add_comp, pow_comp, C_comp, X_comp]
    rw [mul_add, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← C_mul,
      ← mul_pow, mul_inv_cancel₀ ha, one_pow, map_one, one_mul, mul_comm (a ^ k) E]
  rw [← hscale, scalePoly_apply, irreducible_C_mul_iff_rat (pow_ne_zero f.natDegree ha)]
  have h1 : IsKSuperirreducible 1 f ↔ Irreducible f :=
    ⟨fun h => h.irreducible, fun h => Irreducible.isKSuperirreducible_one h⟩
  have h2 : IsKSuperirreducible 1 (f.comp (C a⁻¹ * X + C 0)) ↔ IsKSuperirreducible 1 f :=
    isKSuperirreducible_comp_linear_iff (inv_ne_zero ha)
  have h3 : IsKSuperirreducible 1 (f.comp (C a⁻¹ * X)) ↔ Irreducible (f.comp (C a⁻¹ * X)) :=
    ⟨fun h => h.irreducible, fun h => Irreducible.isKSuperirreducible_one h⟩
  rw [show C a⁻¹ * X + C (0 : ℚ) = C a⁻¹ * X by simp] at h2
  exact h3.symm.trans (h2.trans h1)

private lemma factorization_two_pow_two (k : ℕ) : (2 ^ k : ℕ).factorization 2 = k := by
  rw [Nat.factorization_pow]; simp [Nat.prime_two.factorization_self]

private lemma shortWeierstrass_isElliptic {c : ℚ} (hc : c ≠ 0) :
    (⟨0, 0, 0, c, 0⟩ : WeierstrassCurve ℚ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hΔ : -(0 ^ 2 + 4 * 0 : ℚ) ^ 2 *
      (0 ^ 2 * 0 + 4 * 0 * 0 - 0 * 0 * c + 0 * 0 ^ 2 - c ^ 2) -
      8 * (2 * c + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 +
      9 * (0 ^ 2 + 4 * 0) * (2 * c + 0 * 0) * (0 ^ 2 + 4 * 0) = -64 * c ^ 3 := by ring
  dsimp only; rw [hΔ]
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)).isUnit

end Helpers

section EvenTermsAndSimpleQuartic

/-- If `f : ℚ[X]` has degree `2 * N` (`2 ≤ N`), nonzero linear coefficient, and vanishing odd
coefficients of degree `> 1`, then `f` is not `N`-superirreducible over `ℚ`. -/
theorem not_isKSuperirreducible_of_even_terms {N : ℕ} (hN : 2 ≤ N) (f : ℚ[X])
    (hf_deg : f.natDegree = 2 * N) (hf1 : f.coeff 1 ≠ 0)
    (hf_odd : ∀ k : ℕ, Odd k → k ≠ 1 → f.coeff k = 0) :
    ¬ IsKSuperirreducible N f := by
  by_cases hirr : Irreducible f
  · have hf0 : f ≠ 0 := hirr.ne_zero
    let F : ℚ[X] := ∑ j ∈ Finset.range (N + 1), C (f.coeff (2 * j)) * X ^ j
    have hF_coeff : ∀ j : ℕ, F.coeff j = f.coeff (2 * j) := by
      intro j
      simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hj
      · rfl
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hF_deg : F.natDegree = N := le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
        hF_coeff n ▸ coeff_eq_zero_of_natDegree_lt (by omega))
      (le_natDegree_of_ne_zero (hF_coeff N ▸ hf_deg ▸ leadingCoeff_ne_zero.mpr hf0))
    have hf_eq : f = C (f.coeff 1) * X + F.comp (X ^ 2) := by
      have hF_comp : F.comp (X ^ 2) =
          ∑ j ∈ Finset.range (N + 1), C (f.coeff (2 * j)) * X ^ (2 * j) := by
        simp only [F, sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
      ext n
      rw [coeff_add, coeff_C_mul_X, hF_comp, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn_odd
      · rw [ite_eq_right (by omega : m + m ≠ 1), zero_add]
        by_cases hm : m < N + 1
        · rw [Finset.sum_eq_single m]
          · simp [two_mul]
          · exact fun j _ hjm => ite_eq_right (by omega)
          · exact fun hm_not => absurd (Finset.mem_range.mpr hm) hm_not
        · rw [Finset.sum_eq_zero]
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
          · intro j hj; rw [Finset.mem_range] at hj; exact ite_eq_right (by omega)
      · have hsum0 : ∑ j ∈ Finset.range (N + 1), (if n = 2 * j then f.coeff (2 * j) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ =>
            ite_eq_right fun hnj => Nat.not_odd_iff_even.mpr ⟨j, by omega⟩ (hnj ▸ hn_odd)
        rw [hsum0, add_zero]
        by_cases hn1 : n = 1
        · subst hn1; simp
        · rw [ite_eq_right hn1, hf_odd n hn_odd hn1]
    obtain ⟨α, hα⟩ := exists_root_splittingField (by omega : 0 < f.natDegree)
    obtain ⟨hα₀, hfin, hfd⟩ := minpoly_and_finrank_of_irreducible hirr hα
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
    let β₀ : ℚ⟮α⟯ := α₀ ^ 2
    let g : ℚ[X] := C (-(f.coeff 1)⁻¹) * F
    have hg_deg : g.natDegree = N := by
      rw [natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero hf1)), hF_deg]
    have hβ₀_eq : aeval β₀ g = α₀ := by
      have h0 : aeval α₀ (C (f.coeff 1) * X + F.comp (X ^ 2)) = 0 := hf_eq ▸ hα₀
      rw [map_add, map_mul, aeval_C, aeval_X, aeval_comp, map_pow, aeval_X] at h0
      have hFβ : aeval β₀ F = -(algebraMap ℚ ℚ⟮α⟯ (f.coeff 1) * α₀) := by linear_combination h0
      calc aeval β₀ g
          = algebraMap ℚ ℚ⟮α⟯ (-(f.coeff 1)⁻¹) * aeval β₀ F := by simp only [g, map_mul, aeval_C]
        _ = (algebraMap ℚ ℚ⟮α⟯ ((f.coeff 1)⁻¹ * f.coeff 1)) * α₀ := by
            rw [hFβ, map_neg, map_mul]; ring
        _ = α₀ := by rw [inv_mul_cancel₀ hf1, map_one, one_mul]
    have hβ₀_root : aeval β₀ (f.comp g) = 0 := by rw [aeval_comp, hβ₀_eq]; exact hα₀
    have hint : @Algebra.IsIntegral ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra :=
      @Algebra.IsIntegral.of_finite ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra hfd
    have hβ₀_int : IsIntegral ℚ β₀ :=
      @Algebra.IsIntegral.isIntegral ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra hint β₀
    let m := minpoly ℚ β₀
    have hm_irr : Irreducible m := minpoly.irreducible hβ₀_int
    have hm_le : m.natDegree ≤ 2 * N := by
      have hdvd := @minpoly.natDegree_dvd_finrank ℚ ↥ℚ⟮α⟯ _ _ DivisionRing.toRatAlgebra hfd β₀
      exact hf_deg ▸ hfin ▸ Nat.le_of_dvd (hfin ▸ hirr.natDegree_pos) hdvd
    have hcomp_deg : (f.comp g).natDegree = (2 * N) * N := by rw [natDegree_comp, hf_deg, hg_deg]
    have hcomp_ne : f.comp g ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by nlinarith)
    have hnot : ¬ Irreducible (f.comp g) :=
      not_irreducible_of_dvd_of_natDegree_lt_rat hcomp_ne (minpoly.dvd ℚ β₀ hβ₀_root)
        hm_irr.natDegree_pos (by rw [hcomp_deg]; nlinarith)
    rw [isKSuperirreducible_iff]; push Not
    exact fun _ => ⟨g, by omega, by omega, hnot⟩
  · exact fun h => hirr h.irreducible

/-- Counterexample at `N = 1`: `X ^ 2 + X + 1` has degree `2 * 1`, nonzero linear term, and
vanishing higher odd terms, yet is `1`-superirreducible over `ℚ`. -/
theorem thm_eventerms_counterexample :
    let f : ℚ[X] := X ^ 2 + X + 1
    f.natDegree = 2 * 1 ∧ f.coeff 1 ≠ 0 ∧
      (∀ k : ℕ, Odd k → k ≠ 1 → f.coeff k = 0) ∧ IsKSuperirreducible 1 f := by
  intro f
  have hf_deg : f.natDegree = 2 * 1 := le_antisymm (by dsimp only [f]; compute_degree!)
    (le_natDegree_of_ne_zero (by simp [f, coeff_X, coeff_one]))
  refine ⟨hf_deg, by simp [f, coeff_X, coeff_one], fun k hk hk1 => ?_, ?_⟩
  · by_cases hk2 : k ≤ 2
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact absurd hk (by decide)
      · exact absurd rfl hk1
      · exact absurd hk (by decide)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have hcyc : cyclotomic 3 ℚ = f := by rw [cyclotomic_three ℚ]
    exact Irreducible.isKSuperirreducible_one (hcyc ▸ cyclotomic.irreducible_rat (by decide))

/-- A monic quartic `X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d` over `ℚ` with
`8 * c - 4 * a * b + a ^ 3 ≠ 0` is not `2`-superirreducible over `ℚ`. -/
theorem not_isKSuperirreducible_two_monic_quartic {a b c d : ℚ}
    (hc : 8 * c - 4 * a * b + a ^ 3 ≠ 0) :
    ¬ IsKSuperirreducible 2 (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : ℚ[X]) := by
  let f : ℚ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
  let f₁ : ℚ[X] := f.comp (C 1 * X + C (-a / 4))
  let c₂ : ℚ := b - 3 / 8 * a ^ 2
  let c₁ : ℚ := (8 * c - 4 * a * b + a ^ 3) / 8
  let c₀ : ℚ := d - a * c / 4 + a ^ 2 * b / 16 - 3 * a ^ 4 / 256
  have hf₁_eq : f₁ = X ^ 4 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := by
    refine Polynomial.funext fun x => ?_
    dsimp only [f₁, f, c₂, c₁, c₀]
    simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hf₁_deg : f₁.natDegree = 2 * 2 := by
    rw [hf₁_eq]; refine le_antisymm (by compute_degree!) (le_natDegree_of_ne_zero (by
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num))
  have hf₁_c1 : f₁.coeff 1 ≠ 0 := by
    rw [hf₁_eq]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
    exact div_ne_zero hc (by norm_num)
  have hf₁_odd : ∀ k : ℕ, Odd k → k ≠ 1 → f₁.coeff k = 0 := by
    intro k hk hk1
    by_cases hk3 : k = 3
    · subst hk3
      rw [hf₁_eq]; simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
    · by_cases hk4 : k ≤ 4
      · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
          rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hk (by decide) | exact absurd rfl ‹_›
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hnot1 : ¬ IsKSuperirreducible 2 f₁ :=
    not_isKSuperirreducible_of_even_terms (N := 2) le_rfl f₁ hf₁_deg hf₁_c1 hf₁_odd
  dsimp only [f₁, f] at hnot1
  rwa [isKSuperirreducible_comp_linear_iff (one_ne_zero : (1 : ℚ) ≠ 0)] at hnot1

end EvenTermsAndSimpleQuartic

section CapelliCriteria

/-- Capelli's reducibility criterion specialized to `X ^ (4 * k) - C c` over `ℚ`. -/
theorem not_irreducible_X_pow_four_mul_sub_C_iff {k : ℕ} (hk : 1 ≤ k) (c : ℚ) :
    ¬ Irreducible (X ^ (4 * k) - C c) ↔
      (∃ b : ℚ, b ^ 4 = -4 * c) ∨
        (∃ p : ℕ, p.Prime ∧ p ∣ 4 * k ∧ ∃ b : ℚ, b ^ p = c) := by
  rw [PaperLib.Polynomial.irreducible_X_pow_sub_C_iff_forall_dvd
      (by omega : 4 * k ≠ 0) (a := c),
    not_and_or, or_comm]
  refine or_congr ?_ ?_
  · constructor
    · intro h; push Not at h; obtain ⟨_, B, hB⟩ := h; exact ⟨2 * B, by linear_combination -4 * hB⟩
    · rintro ⟨b, hb⟩ h; refine h (dvd_mul_right 4 k) (b / 2) (by linear_combination -hb / 4)
  · constructor
    · intro h; push Not at h; obtain ⟨d, hd_dvd, hd1, b, hbd⟩ := h
      obtain ⟨p, hp, e, rfl⟩ := Nat.exists_prime_and_dvd hd1
      exact ⟨p, hp, dvd_trans ⟨e, rfl⟩ hd_dvd, b ^ e, by rw [← pow_mul, mul_comm, hbd]⟩
    · rintro ⟨p, hp, hpk, b, hbp⟩ h; exact h p hpk hp.ne_one b hbp

/-- Capelli's irreducibility criterion specialized to `X ^ (4 * k) + C E` over `ℚ`. -/
theorem irreducible_X_pow_four_mul_add_C_iff {k : ℕ} (hk : 1 ≤ k) (E : ℚ) :
    Irreducible (X ^ (4 * k) + C E) ↔
      (∀ b : ℚ, b ^ 4 ≠ 4 * E) ∧
        (∀ p : ℕ, p.Prime → p ∣ 4 * k → ∀ b : ℚ, b ^ p ≠ -E) := by
  have hrew : (X ^ (4 * k) + C E : ℚ[X]) = X ^ (4 * k) - C (-E) := by
    rw [map_neg, sub_neg_eq_add]
  rw [hrew, ← not_iff_not, not_irreducible_X_pow_four_mul_sub_C_iff hk (-E), not_and_or]
  push Not; rw [show (-4 : ℚ) * -E = 4 * E by ring]

/-- Degree-doubling irreducibility lemma: if `1 ≤ k`, `b ≠ 0`, and `X ^ (4 * k) + C E` is
irreducible over `ℚ`, then `X ^ (8 * k) + C (E / b ^ (4 * k))` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_eight_mul_add_C_div {k : ℕ} (hk : 1 ≤ k) {E b : ℚ} (hb : b ≠ 0)
    (hirr : Irreducible (X ^ (4 * k) + C E : ℚ[X])) :
    Irreducible (X ^ (8 * k) + C (E / b ^ (4 * k)) : ℚ[X]) := by
  rw [irreducible_X_pow_four_mul_add_C_iff hk E] at hirr
  obtain ⟨h4, hp⟩ := hirr
  have h8 : (8 * k : ℕ) = 4 * (2 * k) := by ring
  rw [h8, irreducible_X_pow_four_mul_add_C_iff (by omega : 1 ≤ 2 * k) (E / b ^ (4 * k))]
  have hb4k : b ^ (4 * k) ≠ 0 := pow_ne_zero (4 * k) hb
  refine ⟨fun x hx => ?_, fun p hprime hpk x hx => ?_⟩
  · apply h4 (x * b ^ k)
    calc (x * b ^ k) ^ 4 = x ^ 4 * b ^ (4 * k) := by ring
      _ = 4 * (E / b ^ (4 * k)) * b ^ (4 * k) := by rw [hx]
      _ = 4 * E := by field_simp
  · have hpk1 : p ∣ 4 * k := by
      have hmul : p ∣ 2 * (4 * k) := by
        simpa [show 4 * (2 * k) = 2 * (4 * k) by ring] using hpk
      rcases hprime.dvd_mul.mp hmul with hp2 | hpk2
      · exact dvd_trans hp2 ⟨2 * k, by ring⟩
      · exact hpk2
    obtain ⟨m, hm⟩ := hpk1
    apply hp p hprime ⟨m, hm⟩ (x * b ^ m)
    calc (x * b ^ m) ^ p = x ^ p * b ^ (p * m) := by rw [mul_pow, ← pow_mul, mul_comm m p]
      _ = -(E / b ^ (4 * k)) * b ^ (4 * k) := by rw [hx, ← hm]
      _ = -E := by field_simp

end CapelliCriteria

section NormAndSuperirreducibilityEngine

/-- For an irreducible polynomial `X ^ (2 * m) + C E` (`1 ≤ m`) over `ℚ` with root `α` in a
field extension `K / ℚ`, the field norm of `u • α₀ + algebraMap ℚ ℚ⟮α⟯ v` equals
`v ^ (2 * m) + E * u ^ (2 * m)`. -/
theorem algebra_norm_rat_linear_root_X_pow_even_add_C {K : Type*} [Field K] [Algebra ℚ K]
    {m : ℕ} (hm : 1 ≤ m) (E : ℚ) (hirr : Irreducible (X ^ (2 * m) + C E : ℚ[X]))
    {α : K} (hα : aeval α (X ^ (2 * m) + C E : ℚ[X]) = 0) (u v : ℚ) :
    let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
    Algebra.norm ℚ (u • α₀ + algebraMap ℚ ℚ⟮α⟯ v) = v ^ (2 * m) + E * u ^ (2 * m) := by
  intro α₀
  obtain ⟨hα₀, hfin, hfd⟩ := minpoly_and_finrank_of_irreducible hirr hα
  have halg : (ℚ⟮α⟯.algebra' : Algebra ℚ ↥ℚ⟮α⟯) = DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  rw [halg]
  exact @algebra_norm_rat_linear_root_field ↥ℚ⟮α⟯ _ DivisionRing.toRatAlgebra hfd m hm E hirr
    (hfin.trans natDegree_X_pow_add_C) α₀ hα₀ u v

private lemma quadratic_decomp {g : ℚ[X]} (hg : g.natDegree = 2) :
    g = C (g.coeff 2) * X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn3
  · simp
  · simp
  · simp
  · have h0 : g.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [h0, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      ite_eq_right (by omega : n ≠ 2), ite_eq_right (by omega : 1 ≠ n),
      ite_eq_right (by omega : n ≠ 0), mul_zero, add_zero]

private lemma norm_identity_of_even_add_C {m : ℕ} (hm : 1 ≤ m) (E : ℚ)
    (hirr : Irreducible (X ^ (2 * m) + C E : ℚ[X])) {g : ℚ[X]} (hg : g.natDegree = 2)
    (hred : ¬ Irreducible ((X ^ (2 * m) + C E : ℚ[X]).comp g)) :
    let B := g.coeff 2; let C₁ := g.coeff 1; let D := g.coeff 0
    let M := 4 * B; let N := C₁ ^ 2 - 4 * B * D
    ∃ z : ℚ, N ^ (2 * m) + E * M ^ (2 * m) = z ^ 2 := by
  intro B C₁ D M N
  let f : ℚ[X] := X ^ (2 * m) + C E
  have hf_mon : f.Monic := monic_X_pow_add_C E (by omega)
  have hf_deg : f.natDegree = 2 * m := natDegree_X_pow_add_C
  obtain ⟨α, hα⟩ := exists_root_splittingField (by omega : 0 < f.natDegree)
  obtain ⟨β, hβ⟩ := (not_irreducible_comp_iff_exists_root_quadratic hf_mon hirr hα hg).mp hred
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  have halg : (ℚ⟮α⟯.algebra' : Algebra ℚ ↥ℚ⟮α⟯) = DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  have hβ₀ : aeval β g = α₀ := by
    rw [← halg]; exact Subtype.ext ((IntermediateField.aeval_coe (S := ℚ⟮α⟯) β g).symm.trans hβ)
  have hquad : algebraMap ℚ ℚ⟮α⟯ B * β ^ 2 + algebraMap ℚ ℚ⟮α⟯ C₁ * β +
      algebraMap ℚ ℚ⟮α⟯ D = α₀ := by
    have h1 := hβ₀
    rw [quadratic_decomp hg, map_add, map_add, map_mul, map_mul, map_pow, aeval_C, aeval_C,
      aeval_C, aeval_X] at h1
    exact h1
  have hsq : (2 * B • β + algebraMap ℚ ℚ⟮α⟯ C₁) ^ 2 = M • α₀ + algebraMap ℚ ℚ⟮α⟯ N := by
    rw [← halg]
    let φ := @algebraMap ℚ ↥ℚ⟮α⟯ _ _ ℚ⟮α⟯.algebra'
    have hN : φ N = φ C₁ ^ 2 - 4 * φ B * φ D := by
      dsimp only [φ, N]; simp only [map_sub, map_pow, map_mul, map_ofNat]
    have hM : φ M = 4 * φ B := by dsimp only [φ, M]; simp only [map_mul, map_ofNat]
    simp only [Algebra.smul_def] at hquad ⊢
    change (2 * (φ B * β) + φ C₁) ^ 2 = φ M * α₀ + φ N
    rw [hM, hN]; linear_combination 4 * φ B * hquad
  refine ⟨Algebra.norm ℚ (2 * B • β + algebraMap ℚ ℚ⟮α⟯ C₁), ?_⟩
  rw [← map_pow, hsq, algebra_norm_rat_linear_root_X_pow_even_add_C hm E hirr hα M N]

/-- General $2$-superirreducibility criterion for `X ^ (4 * k) + C E` over `ℚ`: if `1 ≤ k`,
`X ^ (4 * k) + C E` is irreducible over `ℚ`, and `x ^ 4 + E * y ^ 4 = z ^ 2` has no non-trivial
rational solutions (`x = 0 ∨ y = 0`), then `X ^ (4 * k) + C E` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_mul_add_C {k : ℕ} (hk : 1 ≤ k) {E : ℚ}
    (hirr : Irreducible (X ^ (4 * k) + C E : ℚ[X]))
    (hdescent : ∀ x y z : ℚ, x ^ 4 + E * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0) :
    IsKSuperirreducible 2 (X ^ (4 * k) + C E : ℚ[X]) := by
  let f : ℚ[X] := X ^ (4 * k) + C E
  rw [isKSuperirreducible_iff]
  refine ⟨hirr, fun g hg0 hg2 => ?_⟩
  rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with hg1 | hg2'
  · exact ((isKSuperirreducible_iff 1 f).mp (Irreducible.isKSuperirreducible_one hirr)).2
      g (by omega) (by omega)
  · by_contra hred
    let B := g.coeff 2
    let C₁ := g.coeff 1
    let D := g.coeff 0
    have hB : B ≠ 0 := by
      dsimp only [B]; rw [← hg2']; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg0)
    have h4k : 4 * k = 2 * (2 * k) := by ring
    obtain ⟨z, hz⟩ := norm_identity_of_even_add_C (by omega : 1 ≤ 2 * k) E (h4k ▸ hirr) hg2'
      (h4k ▸ hred)
    rw [← h4k] at hz
    set M := 4 * B
    set N := C₁ ^ 2 - 4 * B * D
    have hM : M ≠ 0 := mul_ne_zero (by norm_num) hB
    have hpow4 : (N ^ k) ^ 4 + E * (M ^ k) ^ 4 = z ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm k 4]; exact hz
    rcases hdescent (N ^ k) (M ^ k) z hpow4 with hNk | hMk
    · have hD : D = C₁ ^ 2 / (4 * B) := by
        have hsub : C₁ ^ 2 - 4 * B * D = 0 := eq_zero_of_pow_eq_zero hNk
        field_simp; linear_combination -hsub
      have hg_sq : g = C B * (X + C (C₁ / (2 * B))) ^ 2 := by
        rw [quadratic_decomp hg2']
        refine Polynomial.funext fun x => ?_
        simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
        change B * x ^ 2 + C₁ * x + D = B * (x + C₁ / (2 * B)) ^ 2
        rw [hD]; field_simp; ring
      let P : ℚ[X] := X ^ (8 * k) + C (E / B ^ (4 * k))
      have hP_irr : Irreducible P := irreducible_X_pow_eight_mul_add_C_div hk hB hirr
      have hcomp_eq : f.comp g = C (B ^ (4 * k)) * P.comp (C 1 * X + C (C₁ / (2 * B))) := by
        refine Polynomial.funext fun x => ?_
        dsimp only [f, P]; rw [hg_sq]
        simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        rw [mul_pow, ← pow_mul, show (2 * (4 * k) : ℕ) = 8 * k by ring]; field_simp
      have hlin_deg : (C 1 * X + C (C₁ / (2 * B)) : ℚ[X]).natDegree = 1 :=
        natDegree_eq_one.mpr ⟨1, one_ne_zero, C₁ / (2 * B), rfl⟩
      have hP_comp_irr : Irreducible (P.comp (C 1 * X + C (C₁ / (2 * B)))) :=
        ((isKSuperirreducible_iff 1 P).mp (Irreducible.isKSuperirreducible_one hP_irr)).2
          (C 1 * X + C (C₁ / (2 * B))) (hlin_deg ▸ by decide) (hlin_deg ▸ le_rfl)
      exact hred (hcomp_eq ▸ (irreducible_C_mul_iff_rat (pow_ne_zero (4 * k) hB) _).mpr hP_comp_irr)
    · exact hM (eq_zero_of_pow_eq_zero hMk)

/-- Scaling invariance for binomials `X ^ d + C (E * a ^ d)` over `ℚ` when `a ≠ 0`. -/
theorem isKSuperirreducible_two_X_pow_add_C_mul_pow (d : ℕ) (E a : ℚ) (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ d + C (E * a ^ d) : ℚ[X]) ↔
      IsKSuperirreducible 2 (X ^ d + C E : ℚ[X]) := by
  let f : ℚ[X] := X ^ d + C E
  have hf_deg : f.natDegree = d := natDegree_X_pow_add_C
  have hscale : scalePoly a f = X ^ d + C (E * a ^ d) := by
    rw [scalePoly_apply, hf_deg]
    simp only [f, add_comp, pow_comp, C_comp, X_comp]
    rw [mul_add, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← C_mul,
      ← mul_pow, mul_inv_cancel₀ ha, one_pow, map_one, one_mul, mul_comm (a ^ d) E]
  rw [← hscale]; exact isKSuperirreducible_scalePoly_iff ha

end NormAndSuperirreducibilityEngine

section QuarticFamiliesAndEllipticCurves

/-- Prime-factorization criterion ruling out rational `n`-th roots of positive rationals `A / B`. -/
theorem not_rat_pow_eq_of_factorization {n A B p : ℕ} (hn : 1 ≤ n) (hA : 0 < A) (hB : 0 < B)
    (hndvd : ¬ (n : ℤ) ∣ (A.factorization p : ℤ) - (B.factorization p : ℤ)) :
    ∀ x : ℚ, x ^ n ≠ (A : ℚ) / B := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hx
    have hpos : (0 : ℚ) < (A : ℚ) / B := by positivity
    linarith
  have hxnum : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx0)
  have hxden : 0 < x.den := x.den_pos
  have hq : (x.num : ℚ) ^ n * (B : ℚ) = (A : ℚ) * (x.den : ℚ) ^ n := by
    rw [← x.num_div_den, div_pow] at hx
    have hden0 : (x.den : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hxden.ne')
    have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    field_simp at hx; linear_combination hx
  have hint : x.num ^ n * (B : ℤ) = (A : ℤ) * (x.den : ℤ) ^ n := by exact_mod_cast hq
  have hnat : x.num.natAbs ^ n * B = A * x.den ^ n := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
  have hfac := congrArg (fun m : ℕ => m.factorization p) hnat
  rw [Nat.factorization_mul (pow_ne_zero n hxnum.ne') hB.ne',
    Nat.factorization_mul hA.ne' (pow_ne_zero n hxden.ne'),
    Nat.factorization_pow, Nat.factorization_pow] at hfac
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
  have hfacZ : (n : ℤ) * (x.num.natAbs.factorization p : ℤ) + (B.factorization p : ℤ) =
      (A.factorization p : ℤ) + (n : ℤ) * (x.den.factorization p : ℤ) := by exact_mod_cast hfac
  exact hndvd ⟨(x.num.natAbs.factorization p : ℤ) - (x.den.factorization p : ℤ),
    by linear_combination -hfacZ⟩

private lemma factor_pow_two_mul_prime {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ k * p).factorization p = 1 := by
  rw [Nat.factorization_mul (pow_ne_zero k (by decide)) hp.ne_zero, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h2 : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  rw [h2, hp.factorization_self, mul_zero, zero_add]

private lemma irreducible_X_pow_four_add_div_of_pos {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h4 : ∀ b : ℚ, b ^ 4 ≠ 4 * ((A : ℚ) / B)) :
    Irreducible (X ^ 4 + C ((A : ℚ) / B) : ℚ[X]) := by
  have h1 : (X ^ 4 + C ((A : ℚ) / B) : ℚ[X]) = X ^ (4 * 1) + C ((A : ℚ) / B) := by simp
  rw [h1, irreducible_X_pow_four_mul_add_C_iff le_rfl _]
  refine ⟨h4, fun p hp hpk b hb => ?_⟩
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hpk)
  subst hp2
  have hsq : 0 ≤ b ^ 2 := sq_nonneg b
  have hpos : (0 : ℚ) < (A : ℚ) / B := by positivity
  linarith

private lemma not_rat_pow_four_eq_two_pow {k : ℕ} (hk : ¬ (4 : ℤ) ∣ k) (x : ℚ) :
    x ^ 4 ≠ ((2 ^ k : ℕ) : ℚ) := by
  have hndvd :
      ¬ ((4 : ℕ) : ℤ) ∣ ((2 ^ k).factorization 2 : ℤ) - ((1 : ℕ).factorization 2 : ℤ) := by
    rw [factorization_two_pow_two, Nat.factorization_one]; simpa using hk
  simpa using not_rat_pow_eq_of_factorization (n := 4) (A := 2 ^ k) (B := 1) (p := 2)
    (by decide) (pow_pos (by decide) _) (by decide) hndvd x

/-- The polynomial `X ^ 4 + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_four_add_one : Irreducible (X ^ 4 + 1 : ℚ[X]) := by
  have h := irreducible_X_pow_four_add_div_of_pos (A := 1) (B := 1) (by decide) (by decide)
    fun b hb => not_rat_pow_four_eq_two_pow (k := 2) (by decide) b (by norm_num [hb])
  simpa using h

/-- The polynomial `X ^ 4 + C 2` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_four_add_two : Irreducible (X ^ 4 + C 2 : ℚ[X]) := by
  have h := irreducible_X_pow_four_add_div_of_pos (A := 2) (B := 1) (by decide) (by decide)
    fun b hb => not_rat_pow_four_eq_two_pow (k := 3) (by decide) b (by norm_num [hb])
  simpa using h

private lemma irreducible_X_pow_four_add_pow_two_mul_prime {k p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) : Irreducible (X ^ 4 + C ((2 ^ k * p : ℕ) : ℚ) : ℚ[X]) := by
  have hA_pos : 0 < 2 ^ k * p := Nat.mul_pos (pow_pos (by decide) _) hp.pos
  have h : Irreducible (X ^ 4 + C (((2 ^ k * p : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) : ℚ[X]) := by
    refine irreducible_X_pow_four_add_div_of_pos hA_pos (by decide) fun b hb => ?_
    have hA_eq : 4 * (((2 ^ k * p : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) =
        ((2 ^ (k + 2) * p : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by push_cast; ring
    have hndvd : ¬ ((4 : ℕ) : ℤ) ∣
        ((2 ^ (k + 2) * p).factorization p : ℤ) - ((1 : ℕ).factorization p : ℤ) := by
      rw [factor_pow_two_mul_prime hp hp2, Nat.factorization_one]; norm_num
    exact not_rat_pow_eq_of_factorization (n := 4) (A := 2 ^ (k + 2) * p) (B := 1) (p := p)
      (by decide) (Nat.mul_pos (pow_pos (by decide) _) hp.pos) (by decide) hndvd b
      (hb.trans hA_eq)
  simpa using h

/-- For any odd prime `p`, `X ^ 4 + C (p : ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_four_add_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Irreducible (X ^ 4 + C (p : ℚ) : ℚ[X]) := by
  simpa using irreducible_X_pow_four_add_pow_two_mul_prime (k := 0) hp hp2

/-- For any odd prime `p`, `X ^ 4 + C (2 * p : ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_four_add_two_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Irreducible (X ^ 4 + C (2 * (p : ℚ)) : ℚ[X]) := by
  simpa [pow_one, Nat.cast_mul, Nat.cast_ofNat] using
    irreducible_X_pow_four_add_pow_two_mul_prime (k := 1) hp hp2

/-- For any odd prime `p`, `X ^ 4 + C (4 * p : ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_four_add_four_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Irreducible (X ^ 4 + C (4 * (p : ℚ)) : ℚ[X]) := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    irreducible_X_pow_four_add_pow_two_mul_prime (k := 2) hp hp2

/-- For any prime `p`, `X ^ 4 - C (p : ℚ)` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_four_sub_prime {p : ℕ} (hp : p.Prime) :
    Irreducible (X ^ 4 - C (p : ℚ) : ℚ[X]) := by
  have h1 : (X ^ 4 - C (p : ℚ) : ℚ[X]) = X ^ (4 * 1) + C (-(p : ℚ)) := by
    rw [mul_one, map_neg, sub_eq_add_neg]
  rw [h1, irreducible_X_pow_four_mul_add_C_iff le_rfl (-(p : ℚ))]
  refine ⟨fun b hb => ?_, fun q hq hqk b hb => ?_⟩
  · have h4 : 0 ≤ (b ^ 2) ^ 2 := sq_nonneg (b ^ 2)
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
    linarith [show b ^ 4 = (b ^ 2) ^ 2 by ring]
  · have hq2 : q = 2 :=
      (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (n := 2) hqk)
    subst hq2
    have hndvd : ¬ ((2 : ℕ) : ℤ) ∣
        (p.factorization p : ℤ) - ((1 : ℕ).factorization p : ℤ) := by
      rw [hp.factorization_self, Nat.factorization_one]; norm_num
    rw [neg_neg] at hb
    exact not_rat_pow_eq_of_factorization (n := 2) (A := p) (B := 1) (p := p)
      (by decide) hp.pos (by decide) hndvd b (by norm_num [hb])

private lemma isKSuperirreducible_two_X_pow_four_add_of_descent {c : ℚ}
    (hirr : Irreducible (X ^ 4 + C c : ℚ[X]))
    (hdescent : ∀ x y z : ℚ, x ^ 4 + c * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0) :
    IsKSuperirreducible 2 (X ^ 4 + C c : ℚ[X]) := by
  have h1 : (X ^ 4 + C c : ℚ[X]) = X ^ (4 * 1) + C c := by simp
  rw [h1]; exact isKSuperirreducible_two_X_pow_four_mul_add_C le_rfl (h1 ▸ hirr) hdescent

/-- The polynomial `X ^ 4 + 1` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_one :
    IsKSuperirreducible 2 (X ^ 4 + 1 : ℚ[X]) := by
  rw [show (X ^ 4 + 1 : ℚ[X]) = X ^ 4 + C 1 by simp]
  exact isKSuperirreducible_two_X_pow_four_add_of_descent
    (by simpa using irreducible_X_pow_four_add_one) fun x y z h =>
      no_nontrivial_rat_sol_X4_add_Y4_eq_Z2 x y z (by linear_combination h)

/-- The polynomial `X ^ 4 + C 2` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_two :
    IsKSuperirreducible 2 (X ^ 4 + C 2 : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_of_descent
    irreducible_X_pow_four_add_two no_nontrivial_rat_sol_X4_add_2Y4_eq_Z2

/-- For any prime `p ≡ 7, 11 (mod 16)`, if `X ^ 4 + C (p : ℚ)` is irreducible over `ℚ`, then it is
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_prime_of_irreducible {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 7 ∨ p % 16 = 11) (hirr : Irreducible (X ^ 4 + C (p : ℚ) : ℚ[X])) :
    IsKSuperirreducible 2 (X ^ 4 + C (p : ℚ) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_of_descent
    hirr (no_nontrivial_rat_sol_X4_add_pY4_eq_Z2 hp hmod)

/-- For any prime `p ≡ 7, 11 (mod 16)`, `X ^ 4 + C (p : ℚ)` is unconditionally
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_prime {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 7 ∨ p % 16 = 11) :
    IsKSuperirreducible 2 (X ^ 4 + C (p : ℚ) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_prime_of_irreducible hp hmod
    (irreducible_X_pow_four_add_prime hp (by omega))

/-- For any prime `p ≡ 3, 5 (mod 8)`, if `X ^ 4 + C (2 * p : ℚ)` is irreducible over `ℚ`, then
it is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_two_prime_of_irreducible {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) (hirr : Irreducible (X ^ 4 + C (2 * (p : ℚ)) : ℚ[X])) :
    IsKSuperirreducible 2 (X ^ 4 + C (2 * (p : ℚ)) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_of_descent
    hirr (no_nontrivial_rat_sol_X4_add_2pY4_eq_Z2 hp hmod)

/-- For any prime `p ≡ 3, 5 (mod 8)`, `X ^ 4 + C (2 * p : ℚ)` is unconditionally
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_two_prime {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    IsKSuperirreducible 2 (X ^ 4 + C (2 * (p : ℚ)) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_two_prime_of_irreducible hp hmod
    (irreducible_X_pow_four_add_two_prime hp (by omega))

/-- For any prime `p ≡ 3, 11, 13 (mod 16)`, if `X ^ 4 + C (4 * p : ℚ)` is irreducible over `ℚ`,
then it is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_four_prime_of_irreducible {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13)
    (hirr : Irreducible (X ^ 4 + C (4 * (p : ℚ)) : ℚ[X])) :
    IsKSuperirreducible 2 (X ^ 4 + C (4 * (p : ℚ)) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_of_descent
    hirr (no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2 hp hmod).1

/-- For any prime `p ≡ 3, 11, 13 (mod 16)`, `X ^ 4 + C (4 * p : ℚ)` is unconditionally
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_four_prime {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) :
    IsKSuperirreducible 2 (X ^ 4 + C (4 * (p : ℚ)) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_add_four_prime_of_irreducible hp hmod
    (irreducible_X_pow_four_add_four_prime hp (by omega))

/-- For any prime `p ≡ 3, 11, 13 (mod 16)`, if `X ^ 4 - C (p : ℚ)` is irreducible over `ℚ`, then
it is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_sub_prime_of_irreducible {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13)
    (hirr : Irreducible (X ^ 4 - C (p : ℚ) : ℚ[X])) :
    IsKSuperirreducible 2 (X ^ 4 - C (p : ℚ) : ℚ[X]) := by
  rw [show (X ^ 4 - C (p : ℚ) : ℚ[X]) = X ^ 4 + C (-(p : ℚ)) by rw [map_neg, sub_eq_add_neg]]
  refine isKSuperirreducible_two_X_pow_four_add_of_descent
    (by simpa [sub_eq_add_neg] using hirr) fun x y z h =>
      (no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2 hp hmod).2 x y z
        (by linear_combination h)

/-- For any prime `p ≡ 3, 11, 13 (mod 16)`, `X ^ 4 - C (p : ℚ)` is unconditionally
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_sub_prime {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) :
    IsKSuperirreducible 2 (X ^ 4 - C (p : ℚ) : ℚ[X]) :=
  isKSuperirreducible_two_X_pow_four_sub_prime_of_irreducible hp hmod
    (irreducible_X_pow_four_sub_prime hp)

/-- For any `a : ℚ` with `a ≠ 0`, `X ^ 4 + C (a ^ 4)` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_pow_four {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ 4 + C (a ^ 4) : ℚ[X]) := by
  rw [show a ^ 4 = 1 * a ^ 4 by ring,
    isKSuperirreducible_two_X_pow_add_C_mul_pow 4 1 a ha, map_one]
  exact isKSuperirreducible_two_X_pow_four_add_one

/-- For any `a : ℚ` with `a ≠ 0`, `X ^ 4 + C (2 * a ^ 4)` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_two_mul_pow_four {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ 4 + C (2 * a ^ 4) : ℚ[X]) :=
  (isKSuperirreducible_two_X_pow_add_C_mul_pow 4 2 a ha).mpr
    isKSuperirreducible_two_X_pow_four_add_two

/-- For any prime `p ≡ 7, 11 (mod 16)` and `a ≠ 0`, `X ^ 4 + C (p * a ^ 4)` is
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_prime_mul_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 7 ∨ p % 16 = 11) {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ 4 + C ((p : ℚ) * a ^ 4) : ℚ[X]) :=
  (isKSuperirreducible_two_X_pow_add_C_mul_pow 4 (p : ℚ) a ha).mpr
    (isKSuperirreducible_two_X_pow_four_add_prime hp hmod)

/-- For any prime `p ≡ 3, 5 (mod 8)` and `a ≠ 0`, `X ^ 4 + C (2 * p * a ^ 4)` is
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_two_prime_mul_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ 4 + C (2 * (p : ℚ) * a ^ 4) : ℚ[X]) := by
  have h := (isKSuperirreducible_two_X_pow_add_C_mul_pow 4 (2 * (p : ℚ)) a ha).mpr
    (isKSuperirreducible_two_X_pow_four_add_two_prime hp hmod)
  simpa only [mul_assoc] using h

/-- For any prime `p ≡ 3, 11, 13 (mod 16)` and `a ≠ 0`, `X ^ 4 + C (4 * p * a ^ 4)` is
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_four_prime_mul_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ 4 + C (4 * (p : ℚ) * a ^ 4) : ℚ[X]) := by
  have h := (isKSuperirreducible_two_X_pow_add_C_mul_pow 4 (4 * (p : ℚ)) a ha).mpr
    (isKSuperirreducible_two_X_pow_four_add_four_prime hp hmod)
  simpa only [mul_assoc] using h

/-- For any prime `p ≡ 3, 11, 13 (mod 16)` and `a ≠ 0`, `X ^ 4 - C (p * a ^ 4)` is
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_sub_prime_mul_pow_four {p : ℕ} (hp : p.Prime)
    (hmod : p % 16 = 3 ∨ p % 16 = 11 ∨ p % 16 = 13) {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ 4 - C ((p : ℚ) * a ^ 4) : ℚ[X]) := by
  rw [show (X ^ 4 - C ((p : ℚ) * a ^ 4) : ℚ[X]) = X ^ 4 + C (-(p : ℚ) * a ^ 4) by
    rw [neg_mul, map_neg, sub_eq_add_neg]]
  rw [isKSuperirreducible_two_X_pow_add_C_mul_pow 4 (-(p : ℚ)) a ha,
    map_neg, ← sub_eq_add_neg]
  exact isKSuperirreducible_two_X_pow_four_sub_prime hp hmod

/-- If `c : ℚ` (`c ≠ 0`) and `y ^ 2 = x ^ 3 + c * x` has no rational solution with `x ≠ 0`, then
`X ^ 4 + C c` is irreducible and `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_of_elliptic_no_nonzero_rat {c : ℚ} (hc : c ≠ 0)
    (hcurve : ∀ x y : ℚ, y ^ 2 = x ^ 3 + c * x → x = 0) :
    IsKSuperirreducible 2 (X ^ 4 + C c : ℚ[X]) := by
  have hirr : Irreducible (X ^ (4 * 1) + C c : ℚ[X]) := by
    rw [irreducible_X_pow_four_mul_add_C_iff le_rfl c]
    refine ⟨fun b hb => ?_, fun p hp hpk b hb => ?_⟩
    · have hpt : (b ^ 3 / 2) ^ 2 = (b ^ 2 / 2) ^ 3 + c * (b ^ 2 / 2) := by
        rw [show c = b ^ 4 / 4 by linear_combination -hb / 4]; ring
      have hb2 : b ^ 2 = 0 := by linear_combination 2 * hcurve (b ^ 2 / 2) (b ^ 3 / 2) hpt
      have hb0 : b = 0 := eq_zero_of_pow_eq_zero hb2
      rw [hb0, zero_pow (by decide)] at hb; exact hc (by linear_combination -hb / 4)
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hpk)
      subst hp2
      have hb0 : b = 0 := hcurve b 0 (by linear_combination -(b * hb))
      rw [hb0, sq, zero_mul] at hb; exact hc (by linear_combination hb)
  refine isKSuperirreducible_two_X_pow_four_add_of_descent (by simpa using hirr)
    fun x y z h => ?_
  by_cases hy : y = 0
  · exact Or.inr hy
  · refine Or.inl ?_
    have hpt : (x * z / y ^ 3) ^ 2 = (x ^ 2 / y ^ 2) ^ 3 + c * (x ^ 2 / y ^ 2) := by
      field_simp; linear_combination x ^ 2 * h.symm
    have hx2 : x ^ 2 / y ^ 2 = 0 := hcurve (x ^ 2 / y ^ 2) (x * z / y ^ 3) hpt
    exact eq_zero_of_pow_eq_zero ((div_eq_zero_iff.mp hx2).resolve_right (pow_ne_zero 2 hy))

/-- Weierstrass curve formulation: if `E : WeierstrassCurve ℚ := ⟨0, 0, 0, c, 0⟩` (`c ≠ 0`) has
only the two rational points `0` and `(0, 0)` on `E.toAffine.Point`, then `X ^ 4 + C c` is
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_of_weierstrassCurve {c : ℚ} (hc : c ≠ 0)
    (hE : let E : WeierstrassCurve ℚ := ⟨0, 0, 0, c, 0⟩
      have : E.IsElliptic := ⟨by
        rw [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        simp only [E]
        have hΔ : -(0 ^ 2 + 4 * 0 : ℚ) ^ 2 *
            (0 ^ 2 * 0 + 4 * 0 * 0 - 0 * 0 * c + 0 * 0 ^ 2 - c ^ 2) -
            8 * (2 * c + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * 0) ^ 2 +
            9 * (0 ^ 2 + 4 * 0) * (2 * c + 0 * 0) * (0 ^ 2 + 4 * 0) = -64 * c ^ 3 := by ring
        rw [hΔ]; exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hc)).isUnit⟩
      ∀ P : E.toAffine.Point,
        P = 0 ∨ P = WeierstrassCurve.Affine.Point.mk (x := 0) (y := 0) (by simp [E])) :
    IsKSuperirreducible 2 (X ^ 4 + C c : ℚ[X]) := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, c, 0⟩
  have hEll : E.IsElliptic := shortWeierstrass_isElliptic hc
  refine isKSuperirreducible_two_X_pow_four_add_of_elliptic_no_nonzero_rat hc fun x y hy => ?_
  have hEq : E.toAffine.Equation x y := by rw [WeierstrassCurve.Affine.equation_iff]; simp [E, hy]
  rcases hE (WeierstrassCurve.Affine.Point.mk hEq) with h0 | h00
  · cases h0
  · exact (WeierstrassCurve.Affine.Point.some.inj h00).1

/-- Explicit non-trivial rational solution `(1, 1, 2)` to `x ^ 4 + 3 * y ^ 4 = z ^ 2`. -/
theorem nontrivial_sol_X4_add_3Y4_eq_Z2 :
    ∃ x y z : ℚ, x ≠ 0 ∧ y ≠ 0 ∧ x ^ 4 + 3 * y ^ 4 = z ^ 2 :=
  ⟨1, 1, 2, by norm_num, by norm_num, by norm_num⟩

/-- Explicit non-trivial rational solution `(1, 2, 9)` to `x ^ 4 + 5 * y ^ 4 = z ^ 2`. -/
theorem nontrivial_sol_X4_add_5Y4_eq_Z2 :
    ∃ x y z : ℚ, x ≠ 0 ∧ y ≠ 0 ∧ x ^ 4 + 5 * y ^ 4 = z ^ 2 :=
  ⟨1, 2, 9, by norm_num, by norm_num, by norm_num⟩

/-- The polynomial `X ^ 4 - C 3` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_sub_three :
    IsKSuperirreducible 2 (X ^ 4 - C 3 : ℚ[X]) := by
  simpa using isKSuperirreducible_two_X_pow_four_sub_prime (p := 3) (by decide) (by decide)

/-- The polynomial `X ^ 4 + C 6` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_six :
    IsKSuperirreducible 2 (X ^ 4 + C 6 : ℚ[X]) := by
  rw [show (C 6 : ℚ[X]) = C (2 * ((3 : ℕ) : ℚ)) by norm_num]
  exact isKSuperirreducible_two_X_pow_four_add_two_prime (p := 3) (by decide) (by decide)

/-- The polynomial `X ^ 4 + C 7` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_seven :
    IsKSuperirreducible 2 (X ^ 4 + C 7 : ℚ[X]) := by
  simpa using isKSuperirreducible_two_X_pow_four_add_prime (p := 7) (by decide) (by decide)

private lemma no_nontrivial_sol_of_coeff_mem {D : ℚ}
    (hD : D = 1 ∨ D = 2 ∨ D = -3 ∨ D = 6 ∨ D = 7) :
    ∀ x y z : ℚ, x ^ 4 + D * y ^ 4 = z ^ 2 → x = 0 ∨ y = 0 := by
  intro x y z h
  rcases hD with rfl | rfl | rfl | rfl | rfl
  · exact no_nontrivial_rat_sol_X4_add_Y4_eq_Z2 x y z (by linear_combination h)
  · exact no_nontrivial_rat_sol_X4_add_2Y4_eq_Z2 x y z h
  · exact (no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2 (p := 3) (by decide) (by decide)).2
      x y z (by linear_combination h)
  · exact no_nontrivial_rat_sol_X4_add_2pY4_eq_Z2 (p := 3) (by decide) (by decide) x y z
      (by linear_combination h)
  · exact no_nontrivial_rat_sol_X4_add_pY4_eq_Z2 (p := 7) (by decide) (by decide) x y z
      (by linear_combination h)

/-- Repaired higher-degree families: for `D ∈ {1, 2, -3, 6, 7}`, `1 ≤ k`, and `a ≠ 0`, whenever
`X ^ (4 * k) + C (D * a ^ 4)` is irreducible over `ℚ`, it is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four {D : ℚ}
    (hD : D = 1 ∨ D = 2 ∨ D = -3 ∨ D = 6 ∨ D = 7) {k : ℕ} (hk : 1 ≤ k) {a : ℚ} (ha : a ≠ 0)
    (hirr : Irreducible (X ^ (4 * k) + C (D * a ^ 4) : ℚ[X])) :
    IsKSuperirreducible 2 (X ^ (4 * k) + C (D * a ^ 4) : ℚ[X]) := by
  refine isKSuperirreducible_two_X_pow_four_mul_add_C hk hirr fun x y z h => ?_
  rcases no_nontrivial_sol_of_coeff_mem hD x (a * y) z (by linear_combination h) with hx | hay
  · exact Or.inl hx
  · exact Or.inr ((mul_eq_zero.mp hay).resolve_left ha)

private lemma not_rat_pow_four_eq_four_mul_two_pow_prime {k p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (x : ℚ) : x ^ 4 ≠ 4 * ((2 ^ k * p : ℕ) : ℚ) := by
  intro hx
  have hA : 4 * ((2 ^ k * p : ℕ) : ℚ) = ((2 ^ (k + 2) * p : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
    push_cast; ring
  have hndvd : ¬ ((4 : ℕ) : ℤ) ∣
      ((2 ^ (k + 2) * p).factorization p : ℤ) - ((1 : ℕ).factorization p : ℤ) := by
    rw [factor_pow_two_mul_prime hp hp2, Nat.factorization_one]; norm_num
  exact not_rat_pow_eq_of_factorization (n := 4) (A := 2 ^ (k + 2) * p) (B := 1) (p := p)
    (by decide) (Nat.mul_pos (pow_pos (by decide) _) hp.pos) (by decide) hndvd x (hx.trans hA)

/-- Unconditional two-power case: for `D ∈ {1, 2, -3, 6, 7}`, `m : ℕ`, and `a ≠ 0`,
`X ^ (4 * 2 ^ m) + C (D * a ^ 4)` is irreducible and `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_mul_two_pow_add_coeff_mul_pow_four {D : ℚ}
    (hD : D = 1 ∨ D = 2 ∨ D = -3 ∨ D = 6 ∨ D = 7) (m : ℕ) {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ (4 * 2 ^ m) + C (D * a ^ 4) : ℚ[X]) := by
  have hk : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hirr : Irreducible (X ^ (4 * 2 ^ m) + C (D * a ^ 4) : ℚ[X]) := by
    rw [irreducible_X_pow_four_mul_add_C_iff hk (D * a ^ 4)]
    refine ⟨fun b hb => ?_, fun p hp hpk b hb => ?_⟩
    · have hba : (b / a) ^ 4 = 4 * D := by field_simp; linear_combination hb
      rcases hD with rfl | rfl | rfl | rfl | rfl
      · exact not_rat_pow_four_eq_two_pow (k := 2) (by decide) (b / a) (by norm_num [hba])
      · exact not_rat_pow_four_eq_two_pow (k := 3) (by decide) (b / a) (by norm_num [hba])
      · have hpos : 0 ≤ ((b / a) ^ 2) ^ 2 := sq_nonneg ((b / a) ^ 2)
        linarith [show ((b / a) ^ 2) ^ 2 = -12 by linear_combination hba]
      · exact not_rat_pow_four_eq_four_mul_two_pow_prime (k := 1) (p := 3) (by decide) (by decide)
          (b / a) (by norm_num [hba])
      · exact not_rat_pow_four_eq_four_mul_two_pow_prime (k := 0) (p := 7) (by decide) (by decide)
          (b / a) (by norm_num [hba])
    · rw [show 4 * 2 ^ m = 2 ^ (m + 2) by ring] at hpk
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpk)
      subst hp2
      have hba : (b / a ^ 2) ^ 2 = -D := by field_simp; linear_combination hb
      have hsq : 0 ≤ (b / a ^ 2) ^ 2 := sq_nonneg (b / a ^ 2)
      rcases hD with rfl | rfl | rfl | rfl | rfl <;> first | linarith |
        exact not_rat_pow_eq_of_factorization (n := 2) (A := 3) (B := 1) (p := 3)
          (by decide) (by decide) (by decide)
          (by rw [(by decide : Nat.Prime 3).factorization_self, Nat.factorization_one]; norm_num)
          (b / a ^ 2) (by norm_num [hba])
  exact isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four hD hk ha hirr

/-- Counterexample at `k = 3, D = 1, a = 1`: `X ^ (4 * 3) + C (1 ^ 4)` factors as
`(X ^ 4 + 1) * (X ^ 8 - X ^ 4 + 1)` over `ℚ` and is not `2`-superirreducible. -/
theorem rmk_deg4best_counterexample :
    ¬ IsKSuperirreducible 2 (X ^ (4 * 3) + C ((1 : ℚ) ^ 4) : ℚ[X]) := by
  intro h
  have hirr := h.irreducible
  have hfac : (X ^ (4 * 3) + C ((1 : ℚ) ^ 4) : ℚ[X]) = (X ^ 4 + 1) * (X ^ 8 - X ^ 4 + 1) := by
    norm_num; ring
  have hd1 : (X ^ 4 + 1 : ℚ[X]).natDegree = 4 := le_antisymm (by compute_degree!)
    (le_natDegree_of_ne_zero (by simp only [coeff_add, coeff_X_pow, coeff_one]; norm_num))
  have hd2 : (X ^ 8 - X ^ 4 + 1 : ℚ[X]).natDegree = 8 := le_antisymm (by compute_degree!)
    (le_natDegree_of_ne_zero (by
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_one]; norm_num))
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact not_isUnit_of_natDegree_pos _ (by omega) hu
  · exact not_isUnit_of_natDegree_pos _ (by omega) hu

end QuarticFamiliesAndEllipticCurves

section GeneralQuarticsAndHigherDegree

/-- Norm identity for `C a * X ^ (4 * k) + C b`: if `a ≠ 0`, `b ≠ 0`, `1 ≤ k`,
`C a * X ^ (4 * k) + C b` is irreducible over `ℚ`, and its composition with quadratic `g` is
reducible over `ℚ`, then `a * (n ^ (2 * k)) ^ 2 + b * (m ^ (2 * k)) ^ 2 = a * z ^ 2` for some
`z : ℚ`, where `m = 4 * B` and `n = C₁ ^ 2 - 4 * B * D`. -/
theorem genquartics_norm_identity {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (hirr : Irreducible (C a * X ^ (4 * k) + C b : ℚ[X])) {g : ℚ[X]} (hg : g.natDegree = 2)
    (hred : ¬ Irreducible ((C a * X ^ (4 * k) + C b : ℚ[X]).comp g)) :
    let B := g.coeff 2
    let C₁ := g.coeff 1
    let D := g.coeff 0
    let m := 4 * B
    let n := C₁ ^ 2 - 4 * B * D
    ∃ z : ℚ, a * (n ^ (2 * k)) ^ 2 + b * (m ^ (2 * k)) ^ 2 = a * z ^ 2 := by
  intro B C₁ D m n
  have hba : b / a ≠ 0 := div_ne_zero hb ha
  have h4k : 4 * k = 2 * (2 * k) := by ring
  have hf_eq : (C a * X ^ (4 * k) + C b : ℚ[X]) = C a * (X ^ (2 * (2 * k)) + C (b / a)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ b ha, h4k]
  have hirr₀ : Irreducible (X ^ (2 * (2 * k)) + C (b / a) : ℚ[X]) :=
    (irreducible_C_mul_iff_rat ha _).mp (hf_eq ▸ hirr)
  have hred₀ : ¬ Irreducible ((X ^ (2 * (2 * k)) + C (b / a) : ℚ[X]).comp g) := by
    rw [hf_eq, C_mul_comp, irreducible_C_mul_iff_rat ha] at hred; exact hred
  obtain ⟨z, hz⟩ := norm_identity_of_even_add_C (by omega : 1 ≤ 2 * k) (b / a) hirr₀ hg hred₀
  refine ⟨z, ?_⟩
  rw [← pow_mul, ← pow_mul, mul_comm (2 * k) 2]
  have hmul := congrArg (fun t : ℚ => a * t) hz
  dsimp only [m, n]; field_simp at hmul ⊢; linear_combination hmul

/-- Universal non-trivial integer solution `(a * b - 1, 2 * a, a * b + 1)` to the ternary
diagonal quadratic equation `a * x ^ 2 + b * y ^ 2 = a * z ^ 2`. -/
theorem ternary_diag_universal_sol (a b : ℤ) :
    a * (a * b - 1) ^ 2 + b * (2 * a) ^ 2 = a * (a * b + 1) ^ 2 := by ring

private lemma isPrimitive_C_mul_monic_pow_add_C {a b : ℤ} (ha : a ≠ 0)
    (hcop : Nat.Coprime a.natAbs b.natAbs) {n : ℕ} (hn : 0 < n) {g : ℤ[X]}
    (hg_mon : g.Monic) (hg0 : 0 < g.natDegree) :
    (C a * g ^ n + C b : ℤ[X]).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r ⟨Q, hQ⟩
  set P : ℤ[X] := C a * g ^ n + C b
  have hgn_mon : (g ^ n).Monic := hg_mon.pow n
  have hgn_deg : (g ^ n).natDegree = n * g.natDegree := by rw [hg_mon.natDegree_pow, mul_comm]
  set N := n * g.natDegree
  have hN_pos : 0 < N := Nat.mul_pos hn hg0
  have hmul_ne : a * (g ^ n).leadingCoeff ≠ 0 := by rw [hgn_mon.leadingCoeff, mul_one]; exact ha
  have hca_deg : (C a * g ^ n).natDegree = N := by
    rw [natDegree_mul' (by simpa using hmul_ne), natDegree_C, zero_add, hgn_deg]
  have hca_lc : (C a * g ^ n).leadingCoeff = a := by
    rw [leadingCoeff_mul' (by simpa using hmul_ne), leadingCoeff_C, hgn_mon.leadingCoeff, mul_one]
  have hcb_lt : (C b).natDegree < (C a * g ^ n).natDegree := by
    rw [natDegree_C, hca_deg]; exact hN_pos
  have hP_deg : P.natDegree = N := by rw [natDegree_add_eq_left_of_natDegree_lt hcb_lt, hca_deg]
  have hP_lc : P.leadingCoeff = a := by
    rw [← coeff_natDegree, natDegree_add_eq_left_of_natDegree_lt hcb_lt,
      coeff_add, coeff_eq_zero_of_natDegree_lt hcb_lt, add_zero, coeff_natDegree, hca_lc]
  have hr_a : r ∣ a := by
    have hN_coeff := congrArg (fun u : ℤ[X] => u.coeff N) hQ
    have hLHS : P.coeff N = a := by rw [← hP_deg, coeff_natDegree, hP_lc]
    rw [hLHS, coeff_C_mul] at hN_coeff; exact ⟨_, hN_coeff⟩
  have hr_b : r ∣ b := by
    have h3 : C r ∣ C b := (dvd_add_right (dvd_mul_of_dvd_left (map_dvd C hr_a) _)).mp ⟨Q, hQ⟩
    have h0 := congrArg (fun u : ℤ[X] => u.coeff 0) (Classical.choose_spec h3)
    simp only [coeff_C_mul, coeff_C] at h0; norm_num at h0; exact ⟨_, h0⟩
  have hr_abs : r.natAbs ∣ 1 :=
    hcop ▸ Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hr_a) (Int.natAbs_dvd_natAbs.mpr hr_b)
  exact Int.isUnit_iff.mpr (Int.natAbs_eq_iff.mp (Nat.dvd_one.mp hr_abs))

private lemma irreducible_int_quartic_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (h4 : ∀ x : ℚ, x ^ 4 ≠ 4 * ((b : ℚ) / a)) :
    Irreducible (C (a : ℤ) * X ^ 4 + C (b : ℤ) : ℤ[X]) ∧
      Irreducible (C (a : ℚ) * X ^ 4 + C (b : ℚ) : ℚ[X]) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hirrQ : Irreducible (C (a : ℚ) * X ^ 4 + C (b : ℚ) : ℚ[X]) := by
    have hfQ :
        (C (a : ℚ) * X ^ 4 + C (b : ℚ) : ℚ[X]) = C (a : ℚ) * (X ^ 4 + C ((b : ℚ) / a)) := by
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ haQ]
    rw [hfQ, irreducible_C_mul_iff_rat haQ]
    exact irreducible_X_pow_four_add_div_of_pos hb ha h4
  have hirrZ : Irreducible (C (a : ℤ) * X ^ 4 + C (b : ℤ) : ℤ[X]) := by
    have hprim : (C (a : ℤ) * X ^ 4 + C (b : ℤ) : ℤ[X]).IsPrimitive :=
      isPrimitive_C_mul_monic_pow_add_C (Int.natCast_ne_zero.mpr ha.ne')
        (by simpa using hcop) (by decide) monic_X (by simp)
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
    have hmap : (C (a : ℤ) * X ^ 4 + C (b : ℤ) : ℤ[X]).map (Int.castRingHom ℚ) =
        C (a : ℚ) * X ^ 4 + C (b : ℚ) := by simp
    rwa [hmap]
  exact ⟨hirrZ, hirrQ⟩

/-- Counterexample over both `ℚ` and `ℤ`: `f = 9 * X ^ 4 + 11` has coprime coefficients, is
irreducible over `ℤ` and `ℚ`, and `11` is a non-square modulo `9`, yet
`f.comp (30 * X ^ 2 + 14 * X)` factors over both `ℤ` and `ℚ`. -/
theorem thm_genquartics_counterexample_rat_and_int :
    let fZ : ℤ[X] := C 9 * X ^ 4 + C 11
    let gZ : ℤ[X] := C 30 * X ^ 2 + C 14 * X
    let fQ : ℚ[X] := C 9 * X ^ 4 + C 11
    let gQ : ℚ[X] := C 30 * X ^ 2 + C 14 * X
    Nat.Coprime 9 11 ∧ Irreducible fZ ∧ Irreducible fQ ∧
      (∀ x : ZMod 9, x ^ 2 ≠ 11) ∧
      fZ.comp gZ =
        (C 13500 * X ^ 4 + C 9900 * X ^ 3 + C 1320 * X ^ 2 - C 198 * X + C 11) *
          (C 540 * X ^ 4 + C 612 * X ^ 3 + C 204 * X ^ 2 + C 18 * X + C 1) ∧
      ¬ Irreducible (fZ.comp gZ) ∧ ¬ Irreducible (fQ.comp gQ) := by
  intro fZ gZ fQ gQ
  obtain ⟨hirrZ, hirrQ⟩ :=
    irreducible_int_quartic_of_pos (a := 9) (b := 11) (by decide) (by decide) (by decide)
      fun b hb => not_rat_pow_eq_of_factorization (n := 4) (A := 44) (B := 9) (p := 11)
        (by decide) (by decide) (by decide)
        (by rw [show (44 : ℕ) = 2 ^ 2 * 11 by norm_num,
          factor_pow_two_mul_prime (by decide) (by decide),
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 9)]; norm_num)
        b (by norm_num [hb])
  let p₁ : ℤ[X] := C 13500 * X ^ 4 + C 9900 * X ^ 3 + C 1320 * X ^ 2 - C 198 * X + C 11
  let p₂ : ℤ[X] := C 540 * X ^ 4 + C 612 * X ^ 3 + C 204 * X ^ 2 + C 18 * X + C 1
  have hfacZ : fZ.comp gZ = p₁ * p₂ := by
    refine Polynomial.funext fun x => ?_; dsimp only [fZ, gZ, p₁, p₂]
    simp only [eval_comp, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hp₁_deg : p₁.natDegree = 4 := le_antisymm (by dsimp only [p₁]; compute_degree!)
    (le_natDegree_of_ne_zero (by dsimp only [p₁]; simp only [coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C]; norm_num))
  have hp₂_deg : p₂.natDegree = 4 := le_antisymm (by dsimp only [p₂]; compute_degree!)
    (le_natDegree_of_ne_zero (by dsimp only [p₂]; simp only [coeff_add, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_C]; norm_num))
  refine ⟨by decide, hirrZ, hirrQ, by decide, hfacZ, fun h => ?_, fun h => ?_⟩
  · rcases h.isUnit_or_isUnit hfacZ with hu | hu
    · exact not_isUnit_of_natDegree_pos p₁ (by omega) hu
    · exact not_isUnit_of_natDegree_pos p₂ (by omega) hu
  · have hfacQ : fQ.comp gQ = p₁.map (Int.castRingHom ℚ) * p₂.map (Int.castRingHom ℚ) := by
      refine Polynomial.funext fun x => ?_; dsimp only [fQ, gQ, p₁, p₂]
      simp only [eval_comp, eval_mul, eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
        eval₂_X, eval_add, eval_pow, eval_C, eval_X, eq_intCast]; norm_num; ring
    have hq₁_deg : (p₁.map (Int.castRingHom ℚ)).natDegree = 4 := by
      rw [natDegree_map_eq_of_injective Int.cast_injective, hp₁_deg]
    have hq₂_deg : (p₂.map (Int.castRingHom ℚ)).natDegree = 4 := by
      rw [natDegree_map_eq_of_injective Int.cast_injective, hp₂_deg]
    rcases h.isUnit_or_isUnit hfacQ with hu | hu
    · exact not_isUnit_of_natDegree_pos _ (by omega) hu
    · exact not_isUnit_of_natDegree_pos _ (by omega) hu

/-- Counterexample over `ℤ` via integer content: `f = 2 * X ^ 4 + 3` has coprime coefficients,
`2` is a non-square mod `3` (while `3 ≡ 1^2` mod `2`), and `f.comp (5 * X ^ 2 + 1)` is irreducible
over `ℚ`, yet `f.comp (5 * X ^ 2 + 1)` is divisible by `C 5` in `ℤ[X]`. -/
theorem thm_genquartics_counterexample_int_content :
    let fZ : ℤ[X] := C 2 * X ^ 4 + C 3
    let gZ : ℤ[X] := C 5 * X ^ 2 + C 1
    let fQ : ℚ[X] := C 2 * X ^ 4 + C 3
    let gQ : ℚ[X] := C 5 * X ^ 2 + C 1
    Nat.Coprime 2 3 ∧ Irreducible fZ ∧ Irreducible fQ ∧
      (∀ x : ZMod 3, x ^ 2 ≠ 2) ∧
      Irreducible (fQ.comp gQ) ∧
      fZ.comp gZ = C 5 * (C 250 * X ^ 8 + C 200 * X ^ 6 + C 60 * X ^ 4 + C 8 * X ^ 2 + C 1) ∧
      ¬ Irreducible (fZ.comp gZ) := by
  intro fZ gZ fQ gQ
  obtain ⟨hirrZ, hirrQ⟩ :=
    irreducible_int_quartic_of_pos (a := 2) (b := 3) (by decide) (by decide) (by decide)
      fun b hb => not_rat_pow_eq_of_factorization (n := 4) (A := 6) (B := 1) (p := 2)
        (by decide) (by decide) (by decide)
        (by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide)]
          simp [Finsupp.add_apply, Nat.prime_two.factorization_self,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),
            Nat.factorization_one]) b (by norm_num [hb])
  let H : ℤ[X] := C 250 * X ^ 8 + C 200 * X ^ 6 + C 60 * X ^ 4 + C 8 * X ^ 2 + C 1
  have hfacZ : fZ.comp gZ = C 5 * H := by
    refine Polynomial.funext fun x => ?_; dsimp only [fZ, gZ, H]
    simp only [eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hH_deg : H.natDegree = 8 := by
    refine le_antisymm (by dsimp only [H]; compute_degree!) (le_natDegree_of_ne_zero (by
      dsimp only [H]; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num))
  have hirr_compQ : Irreducible (fQ.comp gQ) := by
    let R : ℤ[X] := H.reflect 8
    have hR_eq : R = X ^ 8 + C 8 * X ^ 6 + C 60 * X ^ 4 + C 200 * X ^ 2 + C 250 := by
      dsimp only [R, H]
      rw [reflect_add, reflect_add, reflect_add, reflect_add, reflect_C_mul_X_pow,
        reflect_C_mul_X_pow, reflect_C_mul_X_pow, reflect_C_mul_X_pow, reflect_C]
      have h88 : revAt 8 8 = 0 := rfl; have h86 : revAt 8 6 = 2 := rfl
      have h84 : revAt 8 4 = 4 := rfl; have h82 : revAt 8 2 = 6 := rfl
      rw [h88, h86, h84, h82, pow_zero, mul_one, map_one, one_mul]; ring
    have hR_deg : R.natDegree = 8 := by
      rw [hR_eq]; refine le_antisymm (by compute_degree!) (le_natDegree_of_ne_zero (by
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num))
    have hR_mon : R.Monic := hR_eq ▸ monic_of_natDegree_le_of_coeff_eq_one 8 (by compute_degree!)
      (by simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num)
    have hp2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
    have hR_irr : Irreducible R := by
      have hdeg_pos : (0 : WithBot ℕ) < R.degree := by
        rw [Polynomial.degree_eq_natDegree hR_mon.ne_zero, hR_deg]
        exact WithBot.coe_pos.mpr (by decide)
      refine Polynomial.irreducible_of_eisenstein_criterion hp2 ?_ ?_ hdeg_pos ?_
        (Polynomial.Monic.isPrimitive hR_mon)
      · rw [hR_mon.leadingCoeff, Ideal.mem_span_singleton]; decide
      · intro n hn
        rw [Polynomial.degree_eq_natDegree hR_mon.ne_zero, hR_deg, Nat.cast_lt] at hn
        rw [hR_eq, Ideal.mem_span_singleton]
        interval_cases n <;> simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C] <;> decide
      · rw [hR_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]; decide
    have hRQ_irr : Irreducible (R.map (Int.castRingHom ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        (Polynomial.Monic.isPrimitive hR_mon)).mp hR_irr
    let HQ : ℚ[X] := H.map (Int.castRingHom ℚ)
    have hHQ_deg : HQ.natDegree = 8 := by
      rw [natDegree_map_eq_of_injective Int.cast_injective, hH_deg]
    have hHQ_irr : Irreducible HQ := by
      have hHQ_ref : HQ.reflect 8 = R.map (Int.castRingHom ℚ) := by
        dsimp only [HQ, R]; rw [reflect_map]
      rw [irreducible_iff]
      refine ⟨fun hu => not_isUnit_of_natDegree_pos HQ (by omega) hu, fun p q hpq => ?_⟩
      have hp0 : p ≠ 0 := by rintro rfl; simp [hpq] at hHQ_deg
      have hq0 : q ≠ 0 := by rintro rfl; simp [hpq] at hHQ_deg
      have hdeg_sum : p.natDegree + q.natDegree = 8 := by
        rw [← natDegree_mul hp0 hq0, ← hpq, hHQ_deg]
      have hrev_mul : R.map (Int.castRingHom ℚ) = p.reverse * q.reverse := by
        rw [← hHQ_ref, hpq, ← hdeg_sum]; exact reflect_mul p q le_rfl le_rfl
      have hHQ0 : HQ.coeff 0 = 1 := by
        dsimp only [HQ, H]
        simp only [coeff_map, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]; norm_num
      have hp_c0 : p.coeff 0 ≠ 0 :=
        left_ne_zero_of_mul (by rw [← mul_coeff_zero, ← hpq, hHQ0]; exact one_ne_zero)
      have hq_c0 : q.coeff 0 ≠ 0 :=
        right_ne_zero_of_mul (by rw [← mul_coeff_zero, ← hpq, hHQ0]; exact one_ne_zero)
      have hp_rev : p.reverse.natDegree = p.natDegree := by
        simpa [natTrailingDegree_eq_zero.mpr (Or.inr hp_c0)] using
          p.natDegree_eq_reverse_natDegree_add_natTrailingDegree.symm
      have hq_rev : q.reverse.natDegree = q.natDegree := by
        simpa [natTrailingDegree_eq_zero.mpr (Or.inr hq_c0)] using
          q.natDegree_eq_reverse_natDegree_add_natTrailingDegree.symm
      rcases hRQ_irr.isUnit_or_isUnit hrev_mul with hu | hu
      · have hrev0 : p.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
        rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]
        exact Or.inl (isUnit_C.mpr (Ne.isUnit hp_c0))
      · have hrev0 : q.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
        rw [eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)]
        exact Or.inr (isUnit_C.mpr (Ne.isUnit hq_c0))
    have hcompQ : fQ.comp gQ = C 5 * HQ := by
      refine Polynomial.funext fun x => ?_; dsimp only [fQ, gQ, HQ, H]
      simp only [eval_comp, eval_mul, eval_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
        eval_add, eval_pow, eval_C, eval_X, eq_intCast]; norm_num; ring
    rw [hcompQ]; exact (irreducible_C_mul_iff_rat (by norm_num) HQ).mpr hHQ_irr
  refine ⟨by decide, hirrZ, hirrQ, by decide, hirr_compQ, hfacZ, fun h => ?_⟩
  rcases h.isUnit_or_isUnit hfacZ with hu | hu
  · rw [isUnit_C, Int.isUnit_iff] at hu; omega
  · exact not_isUnit_of_natDegree_pos H (by omega) hu

/-- Repaired statement over `ℚ`: if `a ≠ 0`, `1 ≤ k`, `C a * X ^ (4 * k) + C b` is
irreducible over `ℚ`, and `a * x ^ 4 + b * y ^ 4 = a * z ^ 2` has no non-trivial rational
solutions (`x = 0 ∨ y = 0`), then `C a * X ^ (4 * k) + C b` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat {a b : ℚ} (ha : a ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hirr : Irreducible (C a * X ^ (4 * k) + C b : ℚ[X]))
    (hdescent : ∀ x y z : ℚ, a * x ^ 4 + b * y ^ 4 = a * z ^ 2 → x = 0 ∨ y = 0) :
    IsKSuperirreducible 2 (C a * X ^ (4 * k) + C b : ℚ[X]) := by
  have hf_eq : (C a * X ^ (4 * k) + C b : ℚ[X]) = C a * (X ^ (4 * k) + C (b / a)) := by
    rw [mul_add, ← C_mul, mul_div_cancel₀ b ha]
  have hirr₀ : Irreducible (X ^ (4 * k) + C (b / a) : ℚ[X]) :=
    (irreducible_C_mul_iff_rat ha _).mp (hf_eq ▸ hirr)
  have hsup₀ : IsKSuperirreducible 2 (X ^ (4 * k) + C (b / a) : ℚ[X]) := by
    refine isKSuperirreducible_two_X_pow_four_mul_add_C hk hirr₀ fun x y z h => hdescent x y z ?_
    have hmul := congrArg (fun t : ℚ => a * t) h
    field_simp at hmul; linear_combination hmul
  rw [hf_eq, isKSuperirreducible_iff]
  refine ⟨hf_eq ▸ hirr, fun g hg0 hg2 => ?_⟩
  rw [C_mul_comp, irreducible_C_mul_iff_rat ha]
  exact ((isKSuperirreducible_iff 2 _).mp hsup₀).2 g hg0 hg2

/-- Repaired statement over `ℤ` for primitive compositions: under the same hypotheses, for any
`g : ℤ[X]` with `0 < g.natDegree ≤ 2` such that `(C a * X ^ (4 * k) + C b).comp g` is primitive,
the composition `(C a * X ^ (4 * k) + C b).comp g` is irreducible over `ℤ`. -/
theorem irreducible_C_mul_X_pow_four_mul_add_C_comp_of_isPrimitive {a b : ℤ} (ha : a ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hirr : Irreducible (C a * X ^ (4 * k) + C b : ℤ[X]))
    (hdescent : ∀ x y z : ℚ, (a : ℚ) * x ^ 4 + (b : ℚ) * y ^ 4 = (a : ℚ) * z ^ 2 →
      x = 0 ∨ y = 0)
    {g : ℤ[X]} (hg0 : 0 < g.natDegree) (hg2 : g.natDegree ≤ 2)
    (hprim : ((C a * X ^ (4 * k) + C b : ℤ[X]).comp g).IsPrimitive) :
    Irreducible ((C a * X ^ (4 * k) + C b : ℤ[X]).comp g) := by
  have hdeg_pos : 0 < (C a * X ^ (4 * k) + C b : ℤ[X]).natDegree := by
    have hcb : (C b : ℤ[X]).natDegree < (C a * X ^ (4 * k) : ℤ[X]).natDegree := by
      rw [natDegree_C, natDegree_C_mul_X_pow (4 * k) a ha]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt hcb, natDegree_C_mul_X_pow (4 * k) a ha]; omega
  have hmap_f : (C a * X ^ (4 * k) + C b : ℤ[X]).map (Int.castRingHom ℚ) =
      C (a : ℚ) * X ^ (4 * k) + C (b : ℚ) := by
    refine Polynomial.funext fun x => ?_; simp [eq_intCast]
  have hirrQ : Irreducible (C (a : ℚ) * X ^ (4 * k) + C (b : ℚ) : ℚ[X]) :=
    hmap_f ▸ (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (hirr.isPrimitive hdeg_pos.ne')).mp hirr
  have hsupQ : IsKSuperirreducible 2 (C (a : ℚ) * X ^ (4 * k) + C (b : ℚ) : ℚ[X]) :=
    isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat (Int.cast_ne_zero.mpr ha)
      hk hirrQ hdescent
  let gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := fun x y h => by simpa using h
  have hgQ_deg : gQ.natDegree = g.natDegree := natDegree_map_eq_of_injective hinj g
  have hcompQ : Irreducible ((C (a : ℚ) * X ^ (4 * k) + C (b : ℚ) : ℚ[X]).comp gQ) :=
    ((isKSuperirreducible_iff 2 _).mp hsupQ).2 gQ (hgQ_deg ▸ hg0) (hgQ_deg ▸ hg2)
  rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hmap_eq : ((C a * X ^ (4 * k) + C b : ℤ[X]).comp g).map (Int.castRingHom ℚ) =
      (C (a : ℚ) * X ^ (4 * k) + C (b : ℚ) : ℚ[X]).comp gQ := by
    rw [Polynomial.map_comp, hmap_f]
  rwa [hmap_eq]

/-- Automatic primitivity for monic substitutions: when `Nat.Coprime a.natAbs b.natAbs`, the
composition `(C a * X ^ (4 * k) + C b).comp g` is automatically primitive and hence irreducible
over `ℤ` for every monic `g : ℤ[X]` with `0 < g.natDegree ≤ 2`. -/
theorem irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic {a b : ℤ} (ha : a ≠ 0)
    (hcop : Nat.Coprime a.natAbs b.natAbs) {k : ℕ} (hk : 1 ≤ k)
    (hirr : Irreducible (C a * X ^ (4 * k) + C b : ℤ[X]))
    (hdescent : ∀ x y z : ℚ, (a : ℚ) * x ^ 4 + (b : ℚ) * y ^ 4 = (a : ℚ) * z ^ 2 →
      x = 0 ∨ y = 0)
    {g : ℤ[X]} (hg_mon : g.Monic) (hg0 : 0 < g.natDegree) (hg2 : g.natDegree ≤ 2) :
    Irreducible ((C a * X ^ (4 * k) + C b : ℤ[X]).comp g) := by
  have hcomp_eq : (C a * X ^ (4 * k) + C b : ℤ[X]).comp g = C a * g ^ (4 * k) + C b := by
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  have hprim : ((C a * X ^ (4 * k) + C b : ℤ[X]).comp g).IsPrimitive :=
    hcomp_eq ▸ isPrimitive_C_mul_monic_pow_add_C ha hcop (by omega) hg_mon hg0
  exact irreducible_C_mul_X_pow_four_mul_add_C_comp_of_isPrimitive ha hk hirr hdescent
    hg0 hg2 hprim

/-- Unconditional irreducibility over `ℚ` of `X ^ (6 * k) + C (6 * a ^ (6 * k))` for `1 ≤ k`
and `a ≠ 0`. -/
theorem irreducible_X_pow_six_mul_add_six_mul_pow {k : ℕ} (hk : 1 ≤ k) {a : ℚ} (ha : a ≠ 0) :
    Irreducible (X ^ (6 * k) + C (6 * a ^ (6 * k)) : ℚ[X]) := by
  rw [irreducible_scalePoly_iff_rat (6 * k) 6 a ha]
  have hrew : (X ^ (6 * k) + C 6 : ℚ[X]) = X ^ (6 * k) - C (-6) := by
    rw [map_neg, sub_neg_eq_add]
  rw [hrew,
    PaperLib.Polynomial.irreducible_X_pow_sub_C_iff_forall_dvd
      (by omega : 6 * k ≠ 0) (a := (-6 : ℚ))]
  refine ⟨fun d hd_dvd hd1 b hb => ?_, fun _ b hb => ?_⟩
  · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd2 : 2 ≤ d := by omega
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | hd_odd
    · have hsq : 0 ≤ (b ^ m) ^ 2 := sq_nonneg (b ^ m)
      have hpow : (b ^ m) ^ 2 = -6 := by rw [← pow_mul, mul_comm, two_mul, hb]
      linarith
    · have hneg : (-b) ^ d = (6 : ℚ) / ((1 : ℕ) : ℚ) := by
        rw [hd_odd.neg_pow, hb]; norm_num
      have hf6 : (6 : ℕ).factorization 2 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by decide) (by decide)]
        simp [Finsupp.add_apply, Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      have hndvd :
          ¬ (d : ℤ) ∣ ((6 : ℕ).factorization 2 : ℤ) - ((1 : ℕ).factorization 2 : ℤ) := by
        rw [hf6, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
        intro ⟨q, hq⟩
        have hq1 : (d : ℤ) * q = 1 := by linear_combination -hq
        have hd_unit : IsUnit (d : ℤ) := ⟨⟨(d : ℤ), q, hq1, by linear_combination hq1⟩, rfl⟩
        rw [Int.isUnit_iff] at hd_unit; omega
      exact not_rat_pow_eq_of_factorization (n := d) (A := 6) (B := 1) (p := 2)
        (by omega) (by decide) (by decide) hndvd (-b) hneg
  · have hdiv : b ^ 4 = ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by linear_combination -hb / 4
    have hf3 : (3 : ℕ).factorization 3 = 1 := (by decide : Nat.Prime 3).factorization_self
    have hf2 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    exact not_rat_pow_eq_of_factorization (n := 4) (A := 3) (B := 2) (p := 3)
      (by decide) (by decide) (by decide) (by rw [hf3, hf2]; norm_num) b hdiv

/-- The equation `y ^ 2 = x ^ 6 + 6` has no rational solutions. -/
theorem no_rat_sol_y2_eq_x6_add_6 (x y : ℚ) : y ^ 2 ≠ x ^ 6 + 6 := fun h =>
  no_rat_sol_y2_eq_x3_add_6 (x ^ 2) y (by linear_combination h)

/-- For every `1 ≤ k` and `a ≠ 0`, `X ^ (6 * k) + C (6 * a ^ (6 * k))` is `2`-superirreducible
over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_six_mul_add_six_mul_pow {k : ℕ} (hk : 1 ≤ k) {a : ℚ}
    (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ (6 * k) + C (6 * a ^ (6 * k)) : ℚ[X]) := by
  rw [isKSuperirreducible_two_X_pow_add_C_mul_pow (6 * k) 6 a ha]
  have hirr : Irreducible (X ^ (6 * k) + C 6 : ℚ[X]) := by
    simpa using irreducible_X_pow_six_mul_add_six_mul_pow hk one_ne_zero
  rw [isKSuperirreducible_iff]
  refine ⟨hirr, fun g hg0 hg2 => ?_⟩
  rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with hg1 | hg2'
  · exact ((isKSuperirreducible_iff 1 _).mp (Irreducible.isKSuperirreducible_one hirr)).2
      g (by omega) (by omega)
  · by_contra hred
    let B := g.coeff 2
    let C₁ := g.coeff 1
    let D := g.coeff 0
    have hB : B ≠ 0 := by
      dsimp only [B]; rw [← hg2']; exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg0)
    have h6k : 6 * k = 2 * (3 * k) := by ring
    obtain ⟨z, hz⟩ := norm_identity_of_even_add_C (by omega : 1 ≤ 3 * k) 6 (h6k ▸ hirr) hg2'
      (h6k ▸ hred)
    rw [← h6k] at hz
    set M := 4 * B
    set N := C₁ ^ 2 - 4 * B * D
    have hM : M ≠ 0 := mul_ne_zero (by norm_num) hB
    apply no_rat_sol_y2_eq_x3_add_6 ((N / M) ^ (2 * k)) (z / M ^ (3 * k))
    have hM6k : M ^ (6 * k) ≠ 0 := pow_ne_zero (6 * k) hM
    have hX3 : ((N / M) ^ (2 * k)) ^ 3 = N ^ (6 * k) / M ^ (6 * k) := by
      rw [div_pow, div_pow, ← pow_mul, ← pow_mul, show 2 * k * 3 = 6 * k by ring]
    have hY2 : (z / M ^ (3 * k)) ^ 2 = z ^ 2 / M ^ (6 * k) := by
      rw [div_pow, ← pow_mul, show 3 * k * 2 = 6 * k by ring]
    rw [hX3, hY2]; field_simp; linear_combination -hz

/-- Counterexample showing that `2`-superirreducibility over `ℚ` does not imply
`2`-superirreducibility over `ℤ`: `X ^ 4 + 1` is `2`-superirreducible over `ℚ`, yet fails
`2`-superirreducibility over `ℤ` under `2 * X ^ 2 + 1`. -/
theorem intro_fraction_field_counterexample :
    IsKSuperirreducible 2 (X ^ 4 + 1 : ℚ[X]) ∧
      ¬ IsKSuperirreducible 2 (X ^ 4 + 1 : ℤ[X]) :=
  ⟨isKSuperirreducible_two_X_pow_four_add_one, not_isKSuperirreducible_two_X_pow_four_add_one_int⟩

end GeneralQuarticsAndHigherDegree

end Papers.arxiv_2409_16206
