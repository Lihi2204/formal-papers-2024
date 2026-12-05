module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2404_09347.GraphicFoundations
public import Papers.arxiv_2404_09347.MatroidMain
public import Papers.arxiv_2404_09347.TutteConvolution

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Kung's Specialization Proof, Tutte's Dichromatic EGF, and the Iterated-Derivative Flow Formula

Formalizes Section 3.2 (the specialization proof of the matroid Matiyasevich identities from Kung's
four-parameter convolution-multiplication identity) and Section 3.3 (Tutte's dichromatic polynomial
$Q_G(u, v)$, its complete-graph integer-partition expansion, Tutte's exponential generating
function, the complete-graph flow exponential generating function, and the real-analytic
iterated-derivative formula for $F_{K_n}(x)$) of E. Yu. Lerner, *Matroid variant of Matiyasevich
formula and its application* (`arXiv:2404.09347`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09347.charPoly_dual_mul_zetaZ_neg_one_via_kung`,
  `Papers.arxiv_2404_09347.charPoly_dual_div_pow_mul_zetaZ_one_via_kung`: independent proofs of
  the two matroid Matiyasevich identities obtained directly by specializing Kung's identity
  `aeval_whitneyRankPoly_kung` at $(\lambda, \xi, x, y) = (q, -q^{-1}, 1, -q)$ and
  $(q^{-1}, -q, q, -1)$.
- `Papers.arxiv_2404_09347.dichromaticPoly`,
  `Papers.arxiv_2404_09347.pow_mul_dichromaticPoly_eq_finsum`,
  `Papers.arxiv_2404_09347.aeval_neg_one_dichromaticPoly_eq_graphFlowPoly`,
  `Papers.arxiv_2404_09347.neg_one_pow_mul_graphFlowPoly_completeGraph`: Tutte's dichromatic
  polynomial $Q_G(u, v) = u^{c(G)} R_{M_G}(u, v)$, its spanning-subgraph subset expansion, and its
  cographic specialization to `graphFlowPoly`.
- `Papers.arxiv_2404_09347.pow_mul_dichromaticPoly_completeGraph`,
  `Papers.arxiv_2404_09347.aeval_dichromaticPoly_completeGraph`: Tutte's Faà di Bruno partition
  expansion of $Q_{K_n}(u, v)$ in polynomial and field-division forms.
- `Papers.arxiv_2404_09347.completeGraphEdgeWeightSeq`,
  `Papers.arxiv_2404_09347.one_add_egf_completeGraphEdgeWeightSeq`,
  `Papers.arxiv_2404_09347.tutte_dichromatic_egf`,
  `Papers.arxiv_2404_09347.completeGraph_flowPoly_egf`: Tutte's exponential generating function
  for $v^n Q_{K_n}(u, v)$ and the deduced exponential generating function for
  $x^i (-1)^{i(i-1)/2} F_{K_i}(x)$.
- `Papers.arxiv_2404_09347.completeGraph_flowPoly_eval_eq_iteratedDeriv`,
  `Papers.arxiv_2404_09347.completeGraph_four_flowCount_zmod_four`: the real-analytic $n$-th
  iterated-derivative formula at $z = 0$ for $F_{K_n}(x)$ and its concrete verification on $K_4$ at
  $x = 4$.

## Source correspondence

In `main.tex`:

- Section 3.2, lines 451–457 (proof of `\label{main}` / `\label{one}` / `\label{two}` via
  `\label{eq:kung2}`, and `\label{last2}`):
  `charPoly_dual_mul_zetaZ_neg_one_via_kung`, `charPoly_dual_div_pow_mul_zetaZ_one_via_kung`.
- Section 3.3, lines 478–490 ($Q_G(u, v) = u^{c(G)} R_{M_G}(u, v)$, complete-graph partition sum,
  and specialization via `\label{chifromR}` to $F_{K_n}$): `dichromaticPoly`, `dichromaticPoly_def`,
  `pow_mul_dichromaticPoly_eq_finsum`, `aeval_neg_one_dichromaticPoly_eq_graphFlowPoly`,
  `neg_one_pow_mul_graphFlowPoly_completeGraph`, `pow_mul_dichromaticPoly_completeGraph`,
  `aeval_dichromaticPoly_completeGraph`.
- Section 3.3, lines 491–495 and lines 506–509: `completeGraphEdgeWeightSeq`,
  `completeGraphEdgeWeightSeq_def`, `one_add_egf_completeGraphEdgeWeightSeq`,
  `tutte_dichromatic_egf`, `completeGraph_flowPoly_egf`.
- Section 3.3, Corollary 4 (`\label{concl4}`, equation `\label{tutFlowDif}`, lines 497–511):
  `completeGraph_flowPoly_eval_eq_iteratedDeriv`, `completeGraph_four_flowCount_zmod_four`.

## Formalization Notes

None in the sections formalized by this module (uses the corrected Faà di Bruno set-partition
coefficient `faaDiBrunoCoeff` documented in `GraphicFoundations`).
-/

public section

open Set Function Matroid
open scoped Graph PowerSeries

namespace Papers.arxiv_2404_09347

/-! ### 1. Kung's Identity Specialization Proof of the Matroid Matiyasevich Formula -/

section KungSpecialization

variable {α : Type*} {M : Matroid α}

private lemma aeval_poly_comp_mvAeval {R : Type*} [CommRing R] (q : R)
    (a b : Polynomial ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    (MvPolynomial.aeval ![a, b] p).eval₂ (algebraMap ℤ R) q =
      MvPolynomial.aeval ![a.eval₂ (algebraMap ℤ R) q, b.eval₂ (algebraMap ℤ R) q] p := by
  have h : (Polynomial.aeval (R := ℤ) q).comp (MvPolynomial.aeval ![a, b]) =
      MvPolynomial.aeval ![Polynomial.aeval q a, Polynomial.aeval q b] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  have hp := AlgHom.congr_fun h p
  simpa only [AlgHom.comp_apply, Polynomial.aeval_def] using hp

private lemma aeval_whitneyRankPoly_neg_left_eq_charPoly (N : Matroid α) [N.Finite]
    {R : Type*} [CommRing R] (q : R) :
    MvPolynomial.aeval ![-q, -1] (whitneyRankPoly N) =
      (-1 : R) ^ N.rank * N.charPoly.eval₂ (algebraMap ℤ R) q := by
  have h := congrArg (Polynomial.eval₂RingHom (algebraMap ℤ R) q)
    (charPoly_eq_aeval_whitneyRankPoly (M := N))
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_neg, Polynomial.eval₂_one, aeval_poly_comp_mvAeval, Polynomial.eval₂_X] at h
  calc MvPolynomial.aeval ![-q, -1] (whitneyRankPoly N)
      = ((-1 : R) ^ N.rank * (-1 : R) ^ N.rank) *
          MvPolynomial.aeval ![-q, -1] (whitneyRankPoly N) := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : R) ^ N.rank *
          ((-1 : R) ^ N.rank * MvPolynomial.aeval ![-q, -1] (whitneyRankPoly N)) := by ring
    _ = (-1 : R) ^ N.rank * N.charPoly.eval₂ (algebraMap ℤ R) q := by rw [← h]

private lemma aeval_whitneyRankPoly_neg_right_eq_dual_charPoly (N : Matroid α) [N.Finite]
    {R : Type*} [CommRing R] (q : R) :
    MvPolynomial.aeval ![-1, -q] (whitneyRankPoly N) =
      (-1 : R) ^ (N.E.ncard - N.rank) * N✶.charPoly.eval₂ (algebraMap ℤ R) q := by
  have h := congrArg (Polynomial.eval₂RingHom (algebraMap ℤ R) q)
    (charPoly_dual_eq_aeval_whitneyRankPoly (M := N))
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_neg, Polynomial.eval₂_one, aeval_poly_comp_mvAeval, Polynomial.eval₂_X] at h
  calc MvPolynomial.aeval ![-1, -q] (whitneyRankPoly N)
      = ((-1 : R) ^ (N.E.ncard - N.rank) * (-1 : R) ^ (N.E.ncard - N.rank)) *
          MvPolynomial.aeval ![-1, -q] (whitneyRankPoly N) := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1 : R) ^ (N.E.ncard - N.rank) *
          ((-1 : R) ^ (N.E.ncard - N.rank) *
            MvPolynomial.aeval ![-1, -q] (whitneyRankPoly N)) := by ring
    _ = (-1 : R) ^ (N.E.ncard - N.rank) * N✶.charPoly.eval₂ (algebraMap ℤ R) q := by rw [← h]

private lemma aeval_whitneyRankPoly_neg_inv_neg (N : Matroid α) [N.Finite]
    {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) :
    MvPolynomial.aeval ![-q⁻¹, -q] (whitneyRankPoly N) =
      (-1 : K) ^ N.rank * (1 - q) ^ N.E.ncard * (q⁻¹) ^ N.E.ncard *
        q ^ (N.E.ncard - N.rank) := by
  have hnq : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq0)
  have hinv : (-q⁻¹)⁻¹ = -q := by rw [inv_neg, inv_inv]
  have h := aeval_whitneyRankPoly_inv (M := N) hnq
  rw [hinv] at h
  have hrle : N.rank ≤ N.E.ncard := by have := N.rank_add_dual_rank; omega
  have hzpow : (-q⁻¹) ^ ((N.rank : ℤ) - (N.E.ncard : ℤ)) = (-q) ^ (N.E.ncard - N.rank) := by
    have hexp : (N.rank : ℤ) - (N.E.ncard : ℤ) = -((N.E.ncard - N.rank : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, hinv]
  have h1 : -q⁻¹ + 1 = (-1 : K) * (1 - q) * q⁻¹ := by
    apply mul_right_cancel₀ hq0
    calc (-q⁻¹ + 1) * q = -(q⁻¹ * q) + q := by ring
      _ = -1 + q := by rw [inv_mul_cancel₀ hq0]
      _ = -(1 - q) := by ring
      _ = (-1 : K) * (1 - q) * (q⁻¹ * q) := by rw [inv_mul_cancel₀ hq0]; ring
      _ = (-1 : K) * (1 - q) * q⁻¹ * q := by ring
  have hsign : (-1 : K) ^ N.E.ncard * (-1 : K) ^ (N.E.ncard - N.rank) = (-1 : K) ^ N.rank := by
    have hsum : N.E.ncard + (N.E.ncard - N.rank) = N.rank + 2 * (N.E.ncard - N.rank) := by omega
    rw [← pow_add, hsum, pow_add, pow_mul]
    simp
  rw [h, hzpow, h1, show (-q : K) = (-1 : K) * q by ring, mul_pow, mul_pow, mul_pow]
  calc ((-1 : K) ^ N.E.ncard * (1 - q) ^ N.E.ncard * (q⁻¹) ^ N.E.ncard) *
        ((-1 : K) ^ (N.E.ncard - N.rank) * q ^ (N.E.ncard - N.rank))
      = ((-1 : K) ^ N.E.ncard * (-1 : K) ^ (N.E.ncard - N.rank)) *
          (1 - q) ^ N.E.ncard * (q⁻¹) ^ N.E.ncard * q ^ (N.E.ncard - N.rank) := by ring
    _ = (-1 : K) ^ N.rank * (1 - q) ^ N.E.ncard * (q⁻¹) ^ N.E.ncard *
          q ^ (N.E.ncard - N.rank) := by rw [hsign]

/-- Specialization proof of the first matroid Matiyasevich identity directly from Kung's
convolution-multiplication identity `aeval_whitneyRankPoly_kung` at
$(\lambda, \xi, x, y) = (q, -q^{-1}, 1, -q)$: for any finite matroid `M` and `q ∉ {0, 1}`,
$$\chi_{M^*}(q)\,\zeta_q(-1)^{|E|} =
  \sum_{A \subseteq E} (-1)^{|E|-|A|} \frac{\chi_{M|A}(q)}{q^{r(A)}} \zeta_q(1)^{|A|}.$$ -/
theorem charPoly_dual_mul_zetaZ_neg_one_via_kung [M.Finite] {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M✶.charPoly.eval₂ (algebraMap ℤ K) q * zetaZ q (-1) ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, (-1 : K) ^ (M.E.ncard - A.ncard) *
        ((M ↾ A).charPoly.eval₂ (algebraMap ℤ K) q / q ^ M.rk A) * zetaZ q 1 ^ A.ncard := by
  have hkung := aeval_whitneyRankPoly_kung (M := M) q (-q⁻¹) (1 : K) (-q)
  have hvec : (![q * -q⁻¹, (1 : K) * -q] : Fin 2 → K) = ![-1, -q] := by
    ext i; fin_cases i
    · simp [mul_inv_cancel₀ hq0]
    · simp
  rw [hvec, aeval_whitneyRankPoly_neg_right_eq_dual_charPoly M q] at hkung
  have hlhs : M✶.charPoly.eval₂ (algebraMap ℤ K) q * zetaZ q (-1) ^ M.E.ncard =
      (-1 : K) ^ (M.E.ncard - M.rank) *
        ((-1 : K) ^ (M.E.ncard - M.rank) * M✶.charPoly.eval₂ (algebraMap ℤ K) q) *
        zetaZ q (-1) ^ M.E.ncard := by
    rw [← mul_assoc ((-1 : K) ^ _), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hlhs, hkung, mul_assoc, mul_comm (∑ᶠ A ∈ 𝒫 M.E, _) _, mul_finsum_mem, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hAE ↦ ?_
  rw [mul_comm (zetaZ q (-1) ^ M.E.ncard)]
  have hfinR : (M ↾ A).Finite := ⟨M.set_finite A hAE⟩
  have hfinC : (M ／ A).Finite := ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
  have hrkR : (M ↾ A).rank = M.rk A := by
    rw [← rk_ground, restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
  have hrkC_add : (M ／ A).rank + M.rk A = M.rank := by
    have h := M.contract_rk_add_rk_eq A (M.E \ A)
    rwa [sdiff_union_of_subset hAE, rk_ground, ← contract_ground, rk_ground] at h
  have hcardC_add : A.ncard + (M ／ A).E.ncard = M.E.ncard := by
    rw [contract_ground, ← ncard_union_eq disjoint_sdiff_right (M.set_finite A hAE)
      M.ground_finite.sdiff, union_sdiff_cancel hAE]
  have hrkC_le : (M ／ A).rank ≤ (M ／ A).E.ncard := by
    have := (M ／ A).rank_add_dual_rank; omega
  have hrkA_le_card : M.rk A ≤ A.ncard := rk_le_ncard (M.set_finite A hAE)
  have hcorank : M.corank A = (M ／ A).rank := by rw [M.corank_def]; omega
  have hnull : M.nullity A = A.ncard - M.rk A := by
    rw [M.nullity_def, inter_eq_self_of_subset_left hAE]
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hzeta_cancel : (1 - q) * zetaZ q (-1) = 1 := by
    rw [zetaZ_neg_one_eq, mul_one_div_cancel h1mq]
  have hzeta_split : zetaZ q (-1) ^ M.E.ncard =
      zetaZ q (-1) ^ A.ncard * zetaZ q (-1) ^ (M ／ A).E.ncard := by
    rw [← pow_add, hcardC_add]
  have hzeta_rel : zetaZ q (-1) = (-1 : K) * q⁻¹ * zetaZ q 1 := by
    rw [zetaZ_one_eq_neg_mul_neg_one hq0 hq1]
    calc zetaZ q (-1) = (q⁻¹ * q) * zetaZ q (-1) := by rw [inv_mul_cancel₀ hq0, one_mul]
      _ = (-1 : K) * q⁻¹ * (-q * zetaZ q (-1)) := by ring
  rw [neg_neg, aeval_whitneyRankPoly_neg_left_eq_charPoly (M ↾ A) q,
    aeval_whitneyRankPoly_neg_inv_neg (M ／ A) hq0, hrkR, hcorank, hnull, hzeta_split]
  nth_rw 1 [hzeta_rel]
  rw [mul_pow, mul_pow]
  have hcancelC : (1 - q) ^ (M ／ A).E.ncard * zetaZ q (-1) ^ (M ／ A).E.ncard = 1 := by
    rw [← mul_pow, hzeta_cancel, one_pow]
  have hq_exp : (M ／ A).rank + (A.ncard - M.rk A) + ((M ／ A).E.ncard - (M ／ A).rank) =
      M.E.ncard - M.rk A := by omega
  have hq_inv_exp : A.ncard + (M ／ A).E.ncard = (M.E.ncard - M.rk A) + M.rk A := by omega
  have hq_prod : q ^ (M ／ A).rank * q ^ (A.ncard - M.rk A) *
      q ^ ((M ／ A).E.ncard - (M ／ A).rank) * ((q⁻¹) ^ A.ncard * (q⁻¹) ^ (M ／ A).E.ncard) =
      (q ^ M.rk A)⁻¹ := by
    rw [← pow_add, ← pow_add, hq_exp, ← pow_add, hq_inv_exp, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hq0, one_pow, one_mul, inv_pow]
  have hsign : (-1 : K) ^ (M.E.ncard - M.rank) * (-1 : K) ^ M.rk A *
      (-1 : K) ^ (M ／ A).rank * (-1 : K) ^ A.ncard = (-1 : K) ^ (M.E.ncard - A.ncard) := by
    have hexp : (M.E.ncard - M.rank) + M.rk A + (M ／ A).rank + A.ncard =
        (M.E.ncard - A.ncard) + 2 * A.ncard := by omega
    rw [← pow_add, ← pow_add, ← pow_add, hexp, pow_add, pow_mul]
    simp
  calc (-1 : K) ^ (M.E.ncard - M.rank) *
        (q ^ (M ／ A).rank * q ^ (A.ncard - M.rk A) *
          ((-1 : K) ^ M.rk A * (M ↾ A).charPoly.eval₂ (algebraMap ℤ K) q) *
          ((-1 : K) ^ (M ／ A).rank * (1 - q) ^ (M ／ A).E.ncard * (q⁻¹) ^ (M ／ A).E.ncard *
            q ^ ((M ／ A).E.ncard - (M ／ A).rank)) *
          (((-1 : K) ^ A.ncard * (q⁻¹) ^ A.ncard * zetaZ q 1 ^ A.ncard) *
            zetaZ q (-1) ^ (M ／ A).E.ncard))
      = ((-1 : K) ^ (M.E.ncard - M.rank) * (-1 : K) ^ M.rk A *
            (-1 : K) ^ (M ／ A).rank * (-1 : K) ^ A.ncard) *
          ((1 - q) ^ (M ／ A).E.ncard * zetaZ q (-1) ^ (M ／ A).E.ncard) *
          ((M ↾ A).charPoly.eval₂ (algebraMap ℤ K) q *
            (q ^ (M ／ A).rank * q ^ (A.ncard - M.rk A) *
              q ^ ((M ／ A).E.ncard - (M ／ A).rank) *
              ((q⁻¹) ^ A.ncard * (q⁻¹) ^ (M ／ A).E.ncard))) *
          zetaZ q 1 ^ A.ncard := by ring
    _ = (-1 : K) ^ (M.E.ncard - A.ncard) *
          ((M ↾ A).charPoly.eval₂ (algebraMap ℤ K) q / q ^ M.rk A) *
          zetaZ q 1 ^ A.ncard := by rw [hsign, hcancelC, hq_prod, mul_one, div_eq_mul_inv]

/-- Specialization proof of the second matroid Matiyasevich identity directly from Kung's
convolution-multiplication identity `aeval_whitneyRankPoly_kung` at
$(\lambda, \xi, x, y) = (q^{-1}, -q, q, -1)$: for any finite matroid `M` and `q ∉ {0, 1}`,
$$\frac{\chi_{M^*}(q)}{q^{r^*(E)}} \zeta_q(1)^{|E|} =
  \sum_{A \subseteq E} \zeta_q(-1)^{|E|-|A|} \chi_{M/A}(q).$$ -/
theorem charPoly_dual_div_pow_mul_zetaZ_one_via_kung [M.Finite] {K : Type*} [Field K] {q : K}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    M✶.charPoly.eval₂ (algebraMap ℤ K) q / q ^ M✶.rank * zetaZ q 1 ^ M.E.ncard =
      ∑ᶠ A ∈ 𝒫 M.E, zetaZ q (-1) ^ (M.E.ncard - A.ncard) *
        (M ／ A).charPoly.eval₂ (algebraMap ℤ K) q := by
  have hkung := aeval_whitneyRankPoly_kung (M := M) (q⁻¹) (-q) q (-1 : K)
  have hvec : (![q⁻¹ * -q, q * -1] : Fin 2 → K) = ![-1, -q] := by
    ext i; fin_cases i
    · simp [inv_mul_cancel₀ hq0]
    · simp
  rw [hvec, aeval_whitneyRankPoly_neg_right_eq_dual_charPoly M q] at hkung
  have hdrk : M✶.rank = M.E.ncard - M.rank := by have := M.rank_add_dual_rank; omega
  have hlhs : M✶.charPoly.eval₂ (algebraMap ℤ K) q / q ^ M✶.rank * zetaZ q 1 ^ M.E.ncard =
      ((-1 : K) ^ (M.E.ncard - M.rank) * (q ^ M✶.rank)⁻¹ * zetaZ q 1 ^ M.E.ncard) *
        ((-1 : K) ^ (M.E.ncard - M.rank) * M✶.charPoly.eval₂ (algebraMap ℤ K) q) := by
    have h1 : (-1 : K) ^ (M.E.ncard - M.rank) * (-1 : K) ^ (M.E.ncard - M.rank) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [div_eq_mul_inv]
    linear_combination
      -(M✶.charPoly.eval₂ (algebraMap ℤ K) q * (q ^ M✶.rank)⁻¹ * zetaZ q 1 ^ M.E.ncard) * h1
  rw [hlhs, hkung, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A hAE ↦ ?_
  have hfinR : (M ↾ A).Finite := ⟨M.set_finite A hAE⟩
  have hfinC : (M ／ A).Finite := ⟨by rw [contract_ground]; exact M.ground_finite.sdiff⟩
  have hrkR : (M ↾ A).rank = M.rk A := by
    rw [← rk_ground, restrict_ground_eq, M.restrict_rk_eq Subset.rfl]
  have hER : (M ↾ A).E.ncard = A.ncard := by rw [restrict_ground_eq]
  have hrkC_add : (M ／ A).rank + M.rk A = M.rank := by
    have h := M.contract_rk_add_rk_eq A (M.E \ A)
    rwa [sdiff_union_of_subset hAE, rk_ground, ← contract_ground, rk_ground] at h
  have hAle : A.ncard ≤ M.E.ncard := ncard_le_ncard hAE M.ground_finite
  have hrkA_le_card : M.rk A ≤ A.ncard := rk_le_ncard (M.set_finite A hAE)
  have hrk_le_E : M.rank ≤ M.E.ncard := by have := M.rank_add_dual_rank; omega
  have hcorank : M.corank A = (M ／ A).rank := by rw [M.corank_def]; omega
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hzeta_cancel : (1 - q) * zetaZ q (-1) = 1 := by
    rw [zetaZ_neg_one_eq, mul_one_div_cancel h1mq]
  have hzeta1 : zetaZ q 1 ^ M.E.ncard =
      (-1 : K) ^ M.E.ncard * q ^ M.E.ncard *
        zetaZ q (-1) ^ A.ncard * zetaZ q (-1) ^ (M.E.ncard - A.ncard) := by
    have hcard_split : A.ncard + (M.E.ncard - A.ncard) = M.E.ncard := Nat.add_sub_of_le hAle
    rw [zetaZ_one_eq_neg_mul_neg_one hq0 hq1,
      show (-q * zetaZ q (-1) : K) = (-1 : K) * q * zetaZ q (-1) by ring,
      mul_pow, mul_pow]
    nth_rw 3 [← hcard_split]
    rw [pow_add, ← mul_assoc]
  rw [neg_neg, one_pow, mul_one, aeval_whitneyRankPoly_neg_inv_neg (M ↾ A) hq0,
    aeval_whitneyRankPoly_neg_left_eq_charPoly (M ／ A) q, hrkR, hER, hcorank, hzeta1, hdrk,
    ← inv_pow]
  have hcancelA : (1 - q) ^ A.ncard * zetaZ q (-1) ^ A.ncard = 1 := by
    rw [← mul_pow, hzeta_cancel, one_pow]
  have hq_exp1 : M.E.ncard + (A.ncard - M.rk A) =
      (M.E.ncard - M.rank) + (M ／ A).rank + A.ncard := by omega
  have hq_prod : q ^ M.E.ncard * q ^ (A.ncard - M.rk A) *
      ((q⁻¹) ^ (M.E.ncard - M.rank) * (q⁻¹) ^ (M ／ A).rank * (q⁻¹) ^ A.ncard) = 1 := by
    rw [← pow_add, hq_exp1, ← pow_add (q⁻¹), ← pow_add (q⁻¹), ← mul_pow, mul_inv_cancel₀ hq0,
      one_pow]
  have hsign : (-1 : K) ^ (M.E.ncard - M.rank) * (-1 : K) ^ M.E.ncard *
      (-1 : K) ^ M.rk A * (-1 : K) ^ (M ／ A).rank = 1 := by
    have hexp : (M.E.ncard - M.rank) + M.E.ncard + M.rk A + (M ／ A).rank =
        2 * M.E.ncard := by omega
    rw [← pow_add, ← pow_add, ← pow_add, hexp, pow_mul]
    simp
  calc ((-1 : K) ^ (M.E.ncard - M.rank) * (q⁻¹) ^ (M.E.ncard - M.rank) *
          ((-1 : K) ^ M.E.ncard * q ^ M.E.ncard *
            zetaZ q (-1) ^ A.ncard * zetaZ q (-1) ^ (M.E.ncard - A.ncard))) *
        ((q⁻¹) ^ (M ／ A).rank *
          ((-1 : K) ^ M.rk A * (1 - q) ^ A.ncard * (q⁻¹) ^ A.ncard * q ^ (A.ncard - M.rk A)) *
          ((-1 : K) ^ (M ／ A).rank * (M ／ A).charPoly.eval₂ (algebraMap ℤ K) q))
      = ((-1 : K) ^ (M.E.ncard - M.rank) * (-1 : K) ^ M.E.ncard *
            (-1 : K) ^ M.rk A * (-1 : K) ^ (M ／ A).rank) *
          ((1 - q) ^ A.ncard * zetaZ q (-1) ^ A.ncard) *
          (q ^ M.E.ncard * q ^ (A.ncard - M.rk A) *
            ((q⁻¹) ^ (M.E.ncard - M.rank) * (q⁻¹) ^ (M ／ A).rank * (q⁻¹) ^ A.ncard)) *
          (zetaZ q (-1) ^ (M.E.ncard - A.ncard) *
            (M ／ A).charPoly.eval₂ (algebraMap ℤ K) q) := by ring
    _ = zetaZ q (-1) ^ (M.E.ncard - A.ncard) *
          (M ／ A).charPoly.eval₂ (algebraMap ℤ K) q := by
            rw [hsign, hcancelA, hq_prod, one_mul, one_mul, one_mul]

end KungSpecialization

/-! ### 2. Dichromatic Tutte Polynomial $Q_G(u, v)$ and Complete-Graph Partition Expansion -/

section DichromaticPolynomial

variable {α β : Type*}

/-- Tutte's bivariate dichromatic polynomial $Q_G(u, v) = u^{c(G)} R_{M_G}(u, v)$ of a multigraph
`G`, defined in $\mathbb{Z}[X_0, X_1]$ via its connected-component count and graphic Whitney rank
generating function. -/
noncomputable def dichromaticPoly (G : Graph α β) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ G.componentCount * whitneyRankPoly G.cycleMatroid

/-- Unfolded definition of `dichromaticPoly`. -/
theorem dichromaticPoly_def (G : Graph α β) :
    dichromaticPoly G = MvPolynomial.X 0 ^ G.componentCount * whitneyRankPoly G.cycleMatroid := by
  rfl

/-- Spanning-subgraph subset expansion of $X_1^{|V(G)|} Q_G(X_0, X_1)$ over all edge subsets
`A ⊆ E(G)`:
$$X_1^{|V(G)|} Q_G(X_0, X_1) =
  \sum_{A \subseteq E(G)} (X_0 X_1)^{c(G \upharpoonright A)} X_1^{|A|}.$$ -/
theorem pow_mul_dichromaticPoly_eq_finsum (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    MvPolynomial.X 1 ^ V(G).ncard * dichromaticPoly G =
      ∑ᶠ A ∈ 𝒫 E(G),
        (MvPolynomial.X 0 * MvPolynomial.X 1) ^ (G.restrict A).componentCount *
          MvPolynomial.X 1 ^ A.ncard := by
  have hwhit : whitneyRankPoly G.cycleMatroid =
      ∑ᶠ A ∈ 𝒫 E(G),
        MvPolynomial.X 0 ^ G.cycleMatroid.corank A *
          MvPolynomial.X 1 ^ G.cycleMatroid.nullity A := by
    rw [whitneyRankPoly_def]
    exact finsum_mem_congr (congrArg Set.powerset G.cycleMatroid_ground) fun _ _ ↦ rfl
  rw [dichromaticPoly_def, hwhit, ← mul_assoc, mul_finsum_mem]
  refine finsum_mem_congr rfl fun A (hA : A ⊆ E(G)) ↦ ?_
  have _ : Finite V(G.restrict A) := by rw [Graph.vertexSet_restrict]; infer_instance
  have hrankG := G.cycleMatroid_rank_add_componentCount
  have hrankA := (G.restrict A).cycleMatroid_rank_add_componentCount
  rw [Graph.vertexSet_restrict, G.cycleMatroid_restrict hA] at hrankA
  have hrkA : (G.cycleMatroid ↾ A).rank = G.cycleMatroid.rk A := by
    rw [← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
  rw [hrkA] at hrankA
  have hrk_le_rank : G.cycleMatroid.rk A ≤ G.cycleMatroid.rank := G.cycleMatroid.rk_le_rank A
  have hrk_le_card : G.cycleMatroid.rk A ≤ A.ncard :=
    Matroid.rk_le_ncard ((Set.toFinite E(G)).subset hA)
  have hexp0 : G.componentCount + G.cycleMatroid.corank A = (G.restrict A).componentCount := by
    rw [G.cycleMatroid.corank_def]; omega
  have hinter : A ∩ G.cycleMatroid.E = A := by
    rw [G.cycleMatroid_ground]
    exact Set.inter_eq_self_of_subset_left hA
  have hnull : G.cycleMatroid.nullity A = A.ncard - G.cycleMatroid.rk A := by
    rw [G.cycleMatroid.nullity_def, hinter]
  have hexp1 : V(G).ncard + G.cycleMatroid.nullity A =
      (G.restrict A).componentCount + A.ncard := by
    omega
  let u : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  change v ^ V(G).ncard * u ^ G.componentCount *
      (u ^ G.cycleMatroid.corank A * v ^ G.cycleMatroid.nullity A) =
    (u * v) ^ (G.restrict A).componentCount * v ^ A.ncard
  calc v ^ V(G).ncard * u ^ G.componentCount *
        (u ^ G.cycleMatroid.corank A * v ^ G.cycleMatroid.nullity A)
      = (u ^ G.componentCount * u ^ G.cycleMatroid.corank A) *
          (v ^ V(G).ncard * v ^ G.cycleMatroid.nullity A) := by ring
    _ = u ^ (G.restrict A).componentCount *
          v ^ ((G.restrict A).componentCount + A.ncard) := by
            rw [← pow_add, ← pow_add, hexp0, hexp1]
    _ = (u * v) ^ (G.restrict A).componentCount * v ^ A.ncard := by
          rw [pow_add, ← mul_assoc, ← mul_pow]

/-- Cographic specialization of Tutte's dichromatic polynomial at $(-1, -X)$:
$$Q_G(-1, -X) = (-1)^{|E(G)| - r(M_G) + c(G)} F_G(X).$$ -/
theorem aeval_neg_one_dichromaticPoly_eq_graphFlowPoly (G : Graph α β) [Finite E(G)] :
    MvPolynomial.aeval ![-1, -Polynomial.X] (dichromaticPoly G) =
      (-1 : Polynomial ℤ) ^ (E(G).ncard - G.cycleMatroid.rank + G.componentCount) *
        graphFlowPoly G := by
  have _ : G.cycleMatroid.Finite := ⟨by rw [G.cycleMatroid_ground]; exact Set.toFinite E(G)⟩
  have hdual := charPoly_dual_eq_aeval_whitneyRankPoly (M := G.cycleMatroid)
  rw [G.cycleMatroid_ground] at hdual
  have hflow : graphFlowPoly G = G.cycleMatroid✶.charPoly := by
    rw [graphFlowPoly_def, Graph.bondMatroid_def]
  rw [dichromaticPoly_def, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, hflow,
    hdual]
  have hsq : (-1 : Polynomial ℤ) ^ (E(G).ncard - G.cycleMatroid.rank) *
      (-1 : Polynomial ℤ) ^ (E(G).ncard - G.cycleMatroid.rank) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [pow_add]
  linear_combination
    -((-1 : Polynomial ℤ) ^ G.componentCount *
      MvPolynomial.aeval ![-1, -Polynomial.X] (whitneyRankPoly G.cycleMatroid)) * hsq

private lemma completeGraph_componentCount (n : ℕ) :
    (completeGraph n).componentCount = if n = 0 then 0 else 1 := by
  rw [completeGraph_def, Graph.componentCount_ofSimpleGraph]
  cases n with
  | zero =>
    have : IsEmpty (SimpleGraph.ConnectedComponent (⊤ : SimpleGraph (Fin 0))) :=
      ⟨fun C ↦ C.ind fun v ↦ Fin.elim0 v⟩
    simp
  | succ m =>
    have hsub : Subsingleton (SimpleGraph.ConnectedComponent (⊤ : SimpleGraph (Fin (m + 1)))) :=
      ⟨fun C₁ C₂ ↦ C₁.ind fun u ↦ C₂.ind fun v ↦ by
        by_cases huv : u = v
        · subst huv; rfl
        · have hadj : (⊤ : SimpleGraph (Fin (m + 1))).Adj u v := by simpa using huv
          exact SimpleGraph.ConnectedComponent.sound hadj.reachable⟩
    have : Unique (SimpleGraph.ConnectedComponent (⊤ : SimpleGraph (Fin (m + 1)))) :=
      uniqueOfSubsingleton ((⊤ : SimpleGraph _).connectedComponentMk 0)
    simp

/-- Complete-graph flow polynomial expressed via $Q_{K_n}(-1, -X)$, uniformly for all $n \ge 0$
(including $n = 0$):
$$(-1)^n X^n (-1)^{n(n-1)/2} F_{K_n}(X) = X^n Q_{K_n}(-1, -X).$$ -/
theorem neg_one_pow_mul_graphFlowPoly_completeGraph (n : ℕ) :
    (-1 : Polynomial ℤ) ^ n * Polynomial.X ^ n *
        (-1 : Polynomial ℤ) ^ (n * (n - 1) / 2) * graphFlowPoly (completeGraph n) =
      Polynomial.X ^ n *
        MvPolynomial.aeval ![-1, -Polynomial.X] (dichromaticPoly (completeGraph n)) := by
  have _ : Finite V(completeGraph n) := by rw [completeGraph_def]; infer_instance
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective (fun p : Fin n × Fin n ↦ s(p.1, p.2))
    fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  have _ : (completeGraph n).cycleMatroid.Finite :=
    ⟨by rw [(completeGraph n).cycleMatroid_ground]; exact Set.toFinite _⟩
  rw [aeval_neg_one_dichromaticPoly_eq_graphFlowPoly (completeGraph n)]
  have hsign : (-1 : Polynomial ℤ) ^
      (E(completeGraph n).ncard - (completeGraph n).cycleMatroid.rank +
        (completeGraph n).componentCount) =
      (-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ (n * (n - 1) / 2) := by
    have hE := edgeSet_completeGraph_ncard n
    have hrc := (completeGraph n).cycleMatroid_rank_add_componentCount
    rw [vertexSet_completeGraph_ncard, completeGraph_componentCount] at hrc
    have hrle : (completeGraph n).cycleMatroid.rank ≤ E(completeGraph n).ncard := by
      have h := (completeGraph n).cycleMatroid.rank_add_dual_rank
      rw [(completeGraph n).cycleMatroid_ground] at h
      omega
    rw [hE] at hrle
    rw [completeGraph_componentCount, hE]
    cases n with
    | zero => simp at hrc ⊢
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrc hrle ⊢
      have hrk : (completeGraph (m + 1)).cycleMatroid.rank = m := by omega
      rw [hrk] at hrle ⊢
      have hexp : (m + 1) + (m + 1) * m / 2 =
          ((m + 1) * m / 2 - m + 1) + 2 * m := by omega
      rw [← pow_add, hexp, pow_add _ _ (2 * m), pow_mul]
      simp
  rw [hsign]
  ring

private lemma neg_X_pow_mul_aeval_dichromaticPoly_completeGraph (n : ℕ) :
    (-Polynomial.X) ^ n *
        MvPolynomial.aeval ![-1, -Polynomial.X] (dichromaticPoly (completeGraph n)) =
      Polynomial.X ^ n * (-1 : Polynomial ℤ) ^ (n * (n - 1) / 2) *
        graphFlowPoly (completeGraph n) := by
  have h := neg_one_pow_mul_graphFlowPoly_completeGraph n
  have hneg : (-Polynomial.X : Polynomial ℤ) ^ n = (-1 : Polynomial ℤ) ^ n * Polynomial.X ^ n := by
    rw [← mul_pow, neg_one_mul]
  have hsq : (-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hneg, mul_assoc ((-1 : Polynomial ℤ) ^ n), ← h]
  linear_combination
    (Polynomial.X ^ n * (-1 : Polynomial ℤ) ^ (n * (n - 1) / 2) *
      graphFlowPoly (completeGraph n)) * hsq

/-! #### Double-counting helpers for Tutte's complete-graph partition formula -/

private def kerSetoid {n k : ℕ} (c : Fin n → Fin k) : Setoid (Fin n) where
  r x y := c x = c y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private instance instDecidableRelKerSetoid {n k : ℕ} (c : Fin n → Fin k) :
    DecidableRel (kerSetoid c).r :=
  fun x y ↦ inferInstanceAs (Decidable (c x = c y))

private def monoEdgeFinset {n k : ℕ} (c : Fin n → Fin k) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset.filter fun e ↦ ∀ x y : Fin n, e = s(x, y) → c x = c y

private lemma mem_monoEdgeFinset_iff {n k : ℕ} (c : Fin n → Fin k) (e : Sym2 (Fin n)) :
    e ∈ monoEdgeFinset c ↔
      e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset ∧ ∀ x y : Fin n, e = s(x, y) → c x = c y :=
  Finset.mem_filter

private noncomputable def completeGraphMonoColoringEquiv {n k : ℕ} {A : Finset (Sym2 (Fin n))}
    (hA : A ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    {c : Fin n → Fin k // A ⊆ monoEdgeFinset c} ≃
      (((completeGraph n).restrict (A : Set (Sym2 (Fin n)))).toSimpleGraph.ConnectedComponent →
        Fin k) := by
  let H := (completeGraph n).restrict (A : Set (Sym2 (Fin n)))
  have hwalk : ∀ (c : Fin n → Fin k), A ⊆ monoEdgeFinset c →
      ∀ (u v : V(H)), H.toSimpleGraph.Walk u v → c u.1 = c v.1 := by
    intro c hc u v p
    induction p with
    | nil => rfl
    | @cons a b w hadj _ ih =>
      obtain ⟨_, e, heA, hlink⟩ := hadj
      rw [completeGraph_def, Graph.ofSimpleGraph_isLink] at hlink
      exact ((mem_monoEdgeFinset_iff c e).mp (hc heA)).2 a.1 b.1 hlink.1 |>.trans ih
  refine
    { toFun := fun ⟨c, hc⟩ ↦ SimpleGraph.ConnectedComponent.lift (fun u ↦ c u.1)
        (fun u v p _ ↦ hwalk c hc u v p)
      invFun := fun g ↦ ⟨fun x ↦ g (H.toSimpleGraph.connectedComponentMk
          ⟨x, by simp [H, completeGraph_def]⟩),
        fun e heA ↦ (mem_monoEdgeFinset_iff _ e).mpr ⟨hA heA, fun x y hexy ↦ by
          by_cases hxy : x = y
          · subst hxy; rfl
          · have he_top : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet :=
              (⊤ : SimpleGraph (Fin n)).mem_edgeFinset.mp (hA heA)
            have hlink : (completeGraph n).IsLink e x y := by
              rw [completeGraph_def, Graph.ofSimpleGraph_isLink]
              exact ⟨hexy, he_top⟩
            let ux : V(H) := ⟨x, by simp [H, completeGraph_def]⟩
            let uy : V(H) := ⟨y, by simp [H, completeGraph_def]⟩
            have hadj : H.toSimpleGraph.Adj ux uy :=
              ⟨fun h ↦ hxy (congrArg Subtype.val h), e, heA, hlink⟩
            exact congrArg g (SimpleGraph.ConnectedComponent.sound hadj.reachable)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun C ↦ C.ind fun ⟨_, _⟩ ↦ rfl }

private lemma card_monoEdgeFinset_eq_partEdgeSum {n k : ℕ} (c : Fin n → Fin k) :
    (monoEdgeFinset c).card =
      partEdgeSum (finpartitionShape (Finpartition.ofSetoid (kerSetoid c))) := by
  let P := Finpartition.ofSetoid (kerSetoid c)
  let pairs := (Finset.univ : Finset (Fin n)).offDiag.filter fun p ↦ c p.1 = c p.2
  have htwice_mono : 2 * (monoEdgeFinset c).card = pairs.card := by
    have hmaps : Set.MapsTo (fun p : Fin n × Fin n ↦ s(p.1, p.2)) pairs (monoEdgeFinset c) := by
      intro p hp
      obtain ⟨hp_off, hcp⟩ := Finset.mem_filter.mp hp
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp_off).2.2
      refine (mem_monoEdgeFinset_iff c s(p.1, p.2)).mpr ⟨?_, fun x y hxy ↦ ?_⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
        exact hne
      · rcases Sym2.eq_iff.mp hxy.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcp
        · exact hcp.symm
    have hfib_sum := Finset.card_eq_sum_card_fiberwise hmaps
    have hfib_two : ∀ e ∈ monoEdgeFinset c,
        (pairs.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he
      obtain ⟨he_top, hmono⟩ := (mem_monoEdgeFinset_iff c e).mp he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he_top
          exact he_top
        have hcab : c a = c b := hmono a b rfl
        have hset : pairs.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
            Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          refine ⟨fun ⟨⟨_, _⟩, hxy⟩ ↦ hxy, fun hxy ↦ ?_⟩
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨⟨hab, hcab⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hab.symm, hcab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
    rw [hfib_sum, Finset.sum_congr rfl hfib_two, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpairs_eq : pairs = P.parts.biUnion Finset.offDiag := by
    ext ⟨x, y⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    refine ⟨fun ⟨hne, hcxy⟩ ↦ ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x),
      ⟨P.mem_part (Finset.mem_univ x),
       (Finpartition.mem_part_ofSetoid_iff_rel (s := kerSetoid c) (a := x) (b := y)).mpr hcxy,
       hne⟩⟩,
      fun ⟨B, hB, hxB, hyB, hne⟩ ↦ ⟨hne, ?_⟩⟩
    have hpx : P.part x = B := P.part_eq_of_mem hB hxB
    exact (Finpartition.mem_part_ofSetoid_iff_rel (s := kerSetoid c) (a := x) (b := y)).mp
      (hpx.symm ▸ hyB)
  have hdisj : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint Finset.offDiag := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    exact Finset.disjoint_left.mp (P.disjoint hB₁ hB₂ hne)
      (Finset.mem_offDiag.mp hp₁).1 (Finset.mem_offDiag.mp hp₂).1
  have hpairs_card : pairs.card = 2 * partEdgeSum (finpartitionShape P) := by
    rw [hpairs_eq, Finset.card_biUnion hdisj, partEdgeSum_finpartitionShape, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.offDiag_card, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self B.card)]
    cases B.card with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]
  dsimp only [P] at hpairs_card
  omega

private lemma ofSetoid_ker_eq_iff {n k : ℕ} (c : Fin n → Fin k)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition.ofSetoid (kerSetoid c) = P ↔
      ∀ x y : Fin n, c x = c y ↔ P.part x = P.part y := by
  constructor
  · rintro rfl x y
    rw [← Finpartition.mem_part_iff_part_eq_part (P := Finpartition.ofSetoid (kerSetoid c))
      (Finset.mem_univ x) (Finset.mem_univ y)]
    exact ⟨fun hxy ↦ (Finpartition.mem_part_ofSetoid_iff_rel (s := kerSetoid c)
      (a := y) (b := x)).mpr hxy.symm,
      fun hmem ↦ ((Finpartition.mem_part_ofSetoid_iff_rel (s := kerSetoid c)
        (a := y) (b := x)).mp hmem).symm⟩
  · intro h
    have hpart_eq : ∀ x : Fin n, (Finpartition.ofSetoid (kerSetoid c)).part x = P.part x := by
      intro x
      ext y
      rw [Finpartition.mem_part_ofSetoid_iff_rel (s := kerSetoid c),
        Finpartition.mem_part_iff_part_eq_part (P := P) (Finset.mem_univ y) (Finset.mem_univ x),
        eq_comm]
      exact h x y
    ext B
    refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨x, hxB⟩ := (Finpartition.ofSetoid (kerSetoid c)).nonempty_of_mem_parts hB
      have hxEq := (Finpartition.ofSetoid (kerSetoid c)).part_eq_of_mem hB hxB
      rw [← hxEq, hpart_eq x]
      exact P.part_mem.mpr (Finset.mem_univ x)
    · obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
      have hxEq := P.part_eq_of_mem hB hxB
      rw [← hxEq, ← hpart_eq x]
      exact (Finpartition.ofSetoid (kerSetoid c)).part_mem.mpr (Finset.mem_univ x)

private noncomputable def kerPartitionColoringEquiv {n k : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    {c : Fin n → Fin k // Finpartition.ofSetoid (kerSetoid c) = P} ≃ (P.parts ↪ Fin k) := by
  let rep : P.parts → Fin n := fun B ↦ (P.nonempty_of_mem_parts B.2).choose
  have hrep_part : ∀ B : P.parts, P.part (rep B) = B.1 := fun B ↦
    P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec
  refine
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨fun B ↦ c (rep B), fun B₁ B₂ hEq ↦ Subtype.ext <| by
          rw [← hrep_part B₁, ← hrep_part B₂]
          exact ((ofSetoid_ker_eq_iff c P).mp hc _ _).mp hEq⟩
      invFun := fun g ↦
        ⟨fun x ↦ g ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩,
          (ofSetoid_ker_eq_iff
            (fun x : Fin n ↦ g ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩) P).mpr
            fun x y ↦ by rw [g.injective.eq_iff, Subtype.ext_iff]⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| funext fun x ↦ by
        let Bx : P.parts := ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩
        exact ((ofSetoid_ker_eq_iff c P).mp hc (rep Bx) x).mpr (hrep_part Bx)
      right_inv := fun g ↦ Function.Embedding.ext fun B ↦ by
        change g ⟨P.part (rep B), _⟩ = g B
        congr 1
        exact Subtype.ext (hrep_part B) }

private lemma descFactorial_cast_eq_prod_sub {R : Type*} [CommRing R] (k m : ℕ) :
    (k.descFactorial m : R) = ∏ i ∈ Finset.range m, ((k : R) - (i : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih]
    rcases le_or_gt m k with hmk | hkm
    · rw [Nat.cast_mul, Nat.cast_sub hmk, mul_comm]
    · have h0 : k.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkm
      rw [h0, mul_zero, Nat.cast_zero, zero_mul]

private def partitionCastEquiv {a b : ℕ} (h : a = b) : a.Partition ≃ b.Partition where
  toFun lam := ⟨lam.parts, lam.parts_pos, lam.parts_sum.trans h⟩
  invFun mu := ⟨mu.parts, mu.parts_pos, mu.parts_sum.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Tutte's Complete-Graph Dichromatic Partition Formula** (polynomial form in
$\mathbb{Z}[X_0, X_1]$):
$$X_1^n Q_{K_n}(X_0, X_1) =
  \sum_{\lambda \vdash n} f(\lambda)\,(1 + X_1)^{s(\lambda)}
    \prod_{i = 0}^{\ell(\lambda) - 1} (X_0 X_1 - i).$$ -/
theorem pow_mul_dichromaticPoly_completeGraph (n : ℕ) :
    MvPolynomial.X 1 ^ n * dichromaticPoly (completeGraph n) =
      ∑ lam : n.Partition,
        (faaDiBrunoCoeff lam : MvPolynomial (Fin 2) ℤ) *
          (1 + MvPolynomial.X 1) ^ partEdgeSum lam *
          ∏ i ∈ Finset.range (partLength lam),
            (MvPolynomial.X 0 * MvPolynomial.X 1 - (i : MvPolynomial (Fin 2) ℤ)) := by
  classical
  have _ : Finite V(completeGraph n) := by rw [completeGraph_def]; infer_instance
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective (fun p : Fin n × Fin n ↦ s(p.1, p.2))
    fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  let E₀ : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hE₀_coe : (E₀ : Set (Sym2 (Fin n))) = E(completeGraph n) := by
    rw [completeGraph_def, Graph.edgeSet_ofSimpleGraph, SimpleGraph.coe_edgeFinset]
  let liftY : Polynomial ℤ →+* MvPolynomial (Fin 2) ℤ :=
    Polynomial.eval₂RingHom (Int.castRingHom _) (MvPolynomial.X 1)
  let liftYW : Polynomial (Polynomial ℤ) →+* MvPolynomial (Fin 2) ℤ :=
    Polynomial.eval₂RingHom liftY (MvPolynomial.X 0 * MvPolynomial.X 1)
  let P_lhs : Polynomial (Polynomial ℤ) :=
    ∑ A ∈ E₀.powerset,
      Polynomial.C (Polynomial.X ^ A.card) *
        Polynomial.X ^ ((completeGraph n).restrict (A : Set (Sym2 (Fin n)))).componentCount
  let P_rhs : Polynomial (Polynomial ℤ) :=
    ∑ lam : n.Partition,
      Polynomial.C ((faaDiBrunoCoeff lam : Polynomial ℤ) *
          (1 + Polynomial.X) ^ partEdgeSum lam) *
        ∏ i ∈ Finset.range (partLength lam),
          (Polynomial.X - (i : Polynomial (Polynomial ℤ)))
  have hlhs_map : liftYW P_lhs = MvPolynomial.X 1 ^ n * dichromaticPoly (completeGraph n) := by
    have hv : V(completeGraph n).ncard = n := vertexSet_completeGraph_ncard n
    nth_rw 1 [← hv]
    rw [pow_mul_dichromaticPoly_eq_finsum (completeGraph n), ← hE₀_coe]
    have hbij : BijOn (fun A : Finset (Sym2 (Fin n)) ↦ (A : Set (Sym2 (Fin n))))
        (E₀.powerset : Set (Finset (Sym2 (Fin n)))) (𝒫 (E₀ : Set (Sym2 (Fin n)))) := by
      refine ⟨fun A hA ↦ Finset.coe_subset.mpr (Finset.mem_powerset.mp hA),
        Finset.coe_injective.injOn, fun B hB ↦ ?_⟩
      have hBfin : B.Finite := E₀.finite_toSet.subset hB
      exact ⟨hBfin.toFinset, Finset.mem_coe.mpr (Finset.mem_powerset.mpr
        (Finset.coe_subset.mp (by rwa [hBfin.coe_toFinset]))), hBfin.coe_toFinset⟩
    rw [← finsum_mem_eq_of_bijOn _ hbij (fun _ _ ↦ rfl), finsum_mem_coe_finset]
    simp only [P_lhs, liftYW, liftY, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, Set.ncard_coe_finset, mul_comm]
  have hrhs_map : liftYW P_rhs =
      ∑ lam : n.Partition,
        (faaDiBrunoCoeff lam : MvPolynomial (Fin 2) ℤ) *
          (1 + MvPolynomial.X 1) ^ partEdgeSum lam *
          ∏ i ∈ Finset.range (partLength lam),
            (MvPolynomial.X 0 * MvPolynomial.X 1 - (i : MvPolynomial (Fin 2) ℤ)) := by
    simp only [P_rhs, liftYW, liftY, map_sum, map_mul, map_prod]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_natCast,
      Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X,
      Polynomial.eval₂_sub]
  rw [← hlhs_map, ← hrhs_map]
  congr 1
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ (k : Polynomial ℤ))
    (fun a b hab ↦ Nat.cast_injective hab)).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, P_lhs, P_rhs, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_natCast]
  have hstep1 : ∀ A ∈ E₀.powerset,
      Polynomial.X ^ A.card *
          (k : Polynomial ℤ) ^
            ((completeGraph n).restrict (A : Set (Sym2 (Fin n)))).componentCount =
        ∑ c : Fin n → Fin k, if A ⊆ monoEdgeFinset c then Polynomial.X ^ A.card else 0 := by
    intro A hA
    have hAE₀ : A ⊆ E₀ := Finset.mem_powerset.mp hA
    let H := (completeGraph n).restrict (A : Set (Sym2 (Fin n)))
    have _ : Finite V(H) := by rw [Graph.vertexSet_restrict]; infer_instance
    have _ : Finite H.toSimpleGraph.ConnectedComponent :=
      Finite.of_surjective H.toSimpleGraph.connectedComponentMk fun C ↦ C.ind fun u ↦ ⟨u, rfl⟩
    have hcard : (k : Polynomial ℤ) ^ H.componentCount =
        (Fintype.card {c : Fin n → Fin k // A ⊆ monoEdgeFinset c} : Polynomial ℤ) := by
      rw [← Nat.cast_pow, ← Nat.card_eq_fintype_card,
        Nat.card_congr (completeGraphMonoColoringEquiv hAE₀),
        Nat.card_fun, Nat.card_fin, ← H.componentCount_eq_natCard_toSimpleGraph]
    rw [hcard, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  have hstep2 : ∀ c : Fin n → Fin k,
      (∑ A ∈ E₀.powerset,
          if A ⊆ monoEdgeFinset c then (Polynomial.X : Polynomial ℤ) ^ A.card else 0) =
        (1 + Polynomial.X : Polynomial ℤ) ^
          partEdgeSum (finpartitionShape (Finpartition.ofSetoid (kerSetoid c))) := by
    intro c
    have hsub : (monoEdgeFinset c).powerset ⊆ E₀.powerset :=
      Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub (fun A _ hnot ↦ ite_eq_right_iff.mpr fun hAm ↦
      (hnot (Finset.mem_powerset.mpr hAm)).elim)]
    have hite : ∀ A ∈ (monoEdgeFinset c).powerset,
        (if A ⊆ monoEdgeFinset c then (Polynomial.X : Polynomial ℤ) ^ A.card else 0) =
          (Polynomial.X : Polynomial ℤ) ^ A.card *
            (1 : Polynomial ℤ) ^ ((monoEdgeFinset c).card - A.card) := by
      intro A hA
      rw [ite_eq_left (Finset.mem_powerset.mp hA), one_pow, mul_one]
    rw [Finset.sum_congr rfl hite, Finset.sum_pow_mul_eq_add_pow, add_comm,
      card_monoEdgeFinset_eq_partEdgeSum]
  rw [Finset.sum_congr rfl fun c _ ↦ hstep2 c]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun c : Fin n → Fin k ↦ Finpartition.ofSetoid (kerSetoid c))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hstep3 : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      (∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin k ↦
          Finpartition.ofSetoid (kerSetoid c) = P),
        (1 + Polynomial.X : Polynomial ℤ) ^
          partEdgeSum (finpartitionShape (Finpartition.ofSetoid (kerSetoid c)))) =
      (1 + Polynomial.X) ^ partEdgeSum (finpartitionShape P) *
        ∏ i ∈ Finset.range (partLength (finpartitionShape P)),
          ((k : Polynomial ℤ) - (i : Polynomial ℤ)) := by
    intro P
    have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin n → Fin k ↦
          Finpartition.ofSetoid (kerSetoid c) = P),
        (1 + Polynomial.X : Polynomial ℤ) ^
            partEdgeSum (finpartitionShape (Finpartition.ofSetoid (kerSetoid c))) =
          (1 + Polynomial.X) ^ partEdgeSum (finpartitionShape P) :=
      fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Fintype.card_subtype,
      Fintype.card_congr (kerPartitionColoringEquiv P), Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, mul_comm,
      descFactorial_cast_eq_prod_sub, partLength_finpartitionShape]
  rw [Finset.sum_congr rfl fun P _ ↦ hstep3 P]
  rw [← Finset.sum_fiberwise_of_maps_to (g := finpartitionShape)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hstep4 : ∀ lam : (Fintype.card (Fin n)).Partition,
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          finpartitionShape P = lam),
        (1 + Polynomial.X : Polynomial ℤ) ^ partEdgeSum (finpartitionShape P) *
          ∏ i ∈ Finset.range (partLength (finpartitionShape P)),
            ((k : Polynomial ℤ) - (i : Polynomial ℤ))) =
      (faaDiBrunoCoeff lam : Polynomial ℤ) * (1 + Polynomial.X) ^ partEdgeSum lam *
        ∏ i ∈ Finset.range (partLength lam), ((k : Polynomial ℤ) - (i : Polynomial ℤ)) := by
    intro lam
    have hconst : ∀ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          finpartitionShape P = lam),
        (1 + Polynomial.X : Polynomial ℤ) ^ partEdgeSum (finpartitionShape P) *
            ∏ i ∈ Finset.range (partLength (finpartitionShape P)),
              ((k : Polynomial ℤ) - (i : Polynomial ℤ)) =
          (1 + Polynomial.X) ^ partEdgeSum lam *
            ∏ i ∈ Finset.range (partLength lam), ((k : Polynomial ℤ) - (i : Polynomial ℤ)) :=
      fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_finpartition_with_shape, nsmul_eq_mul,
      ← mul_assoc]
  rw [Finset.sum_congr rfl fun lam _ ↦ hstep4 lam]
  refine Fintype.sum_equiv (partitionCastEquiv (Fintype.card_fin n)) _ _ fun lam ↦ ?_
  have h1 : faaDiBrunoCoeff (partitionCastEquiv (Fintype.card_fin n) lam) =
      faaDiBrunoCoeff lam := by
    simp [faaDiBrunoCoeff_def, partFactProd_def, multFactProd_def, partitionCastEquiv,
      Fintype.card_fin]
  have h2 : partEdgeSum (partitionCastEquiv (Fintype.card_fin n) lam) = partEdgeSum lam := by
    rw [partEdgeSum_def, partEdgeSum_def]; rfl
  have h3 : partLength (partitionCastEquiv (Fintype.card_fin n) lam) = partLength lam := by
    rw [partLength_def, partLength_def]; rfl
  rw [h1, h2, h3]

/-- **Tutte's Complete-Graph Dichromatic Partition Formula** (field-evaluation division form):
for any field `K`, `u : K`, and nonzero `v : K`,
$$Q_{K_n}(u, v) = \frac{1}{v^n} \sum_{\lambda \vdash n}
  f(\lambda)\,(1 + v)^{s(\lambda)} \prod_{i = 0}^{\ell(\lambda) - 1} (u v - i).$$ -/
theorem aeval_dichromaticPoly_completeGraph (n : ℕ) {K : Type*} [Field K] (u : K) {v : K}
    (hv : v ≠ 0) :
    MvPolynomial.aeval ![u, v] (dichromaticPoly (completeGraph n)) =
      1 / v ^ n * ∑ lam : n.Partition,
        (faaDiBrunoCoeff lam : K) * (1 + v) ^ partEdgeSum lam *
          ∏ i ∈ Finset.range (partLength lam), (u * v - (i : K)) := by
  have h := congrArg (MvPolynomial.aeval ![u, v]) (pow_mul_dichromaticPoly_completeGraph n)
  simp only [map_mul, map_pow, map_sum, map_add, map_one, map_prod, map_sub, map_natCast,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hvn : v ^ n ≠ 0 := pow_ne_zero n hv
  rw [one_div_mul_eq_div, eq_div_iff hvn, mul_comm, h]

end DichromaticPolynomial

/-! ### 3. Tutte's Exponential Generating Function and the Flow EGF -/

section GeneratingFunctions

/-- Zero-constant-term sequence of complete-graph edge weights: $0$ at $n = 0$ and
$w^{\binom{n}{2}}$ for $n \ge 1$. -/
def completeGraphEdgeWeightSeq {A : Type*} [Semiring A] (w : A) : ℕ → A
  | 0 => 0
  | n + 1 => w ^ ((n + 1) * n / 2)

/-- Unfolded characterization of `completeGraphEdgeWeightSeq`. -/
theorem completeGraphEdgeWeightSeq_def {A : Type*} [Semiring A] (w : A) (n : ℕ) :
    completeGraphEdgeWeightSeq w n = if n = 0 then 0 else w ^ (n * (n - 1) / 2) := by
  cases n <;> rfl

/-- At index `0`, `completeGraphEdgeWeightSeq w 0 = 0`. -/
@[simp, grind =]
theorem completeGraphEdgeWeightSeq_zero {A : Type*} [Semiring A] (w : A) :
    completeGraphEdgeWeightSeq w 0 = 0 := by rfl

/-- At successor index `n + 1`, `completeGraphEdgeWeightSeq w (n + 1) = w ^ ((n + 1) * n / 2)`. -/
@[simp, grind =]
theorem completeGraphEdgeWeightSeq_succ {A : Type*} [Semiring A] (w : A) (n : ℕ) :
    completeGraphEdgeWeightSeq w (n + 1) = w ^ ((n + 1) * n / 2) := by rfl

/-- Adding `1` to the exponential generating function of `completeGraphEdgeWeightSeq w` yields the
full exponential generating function $\sum_{n = 0}^\infty w^{n(n-1)/2} \frac{X^n}{n!}$. -/
theorem one_add_egf_completeGraphEdgeWeightSeq {A : Type*} [CommRing A] [Algebra ℚ A] (w : A) :
    1 + PowerSeries.egf (completeGraphEdgeWeightSeq w) =
      PowerSeries.egf (fun n ↦ w ^ (n * (n - 1) / 2)) :=
  PowerSeries.ext fun n ↦ by
    cases n with
    | zero => simp [PowerSeries.coeff_egf]
    | succ k => simp [PowerSeries.coeff_egf]

private lemma descPochhammer_eval_eq_prod_range {A : Type*} [CommRing A] (a : A) (m : ℕ) :
    (descPochhammer A m).eval a = ∏ i ∈ Finset.range m, (a - (i : A)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, Finset.prod_range_succ, ih]

/-- **Tutte's Dichromatic Exponential Generating Function Identity**: over any commutative
$\mathbb{Q}$-algebra `A`,
$$\sum_{n = 0}^\infty Q_{K_n}(u, v)\,v^n \frac{X^n}{n!} =
  \Bigl(1 + \sum_{n = 1}^\infty (1 + v)^{n(n-1)/2} \frac{X^n}{n!}\Bigr)^{u v}.$$ -/
theorem tutte_dichromatic_egf {A : Type*} [CommRing A] [Algebra ℚ A] (u v : A) :
    PowerSeries.egf
        (fun n ↦ v ^ n * MvPolynomial.aeval ![u, v] (dichromaticPoly (completeGraph n))) =
      PowerSeries.oneAddPow (u * v)
        (PowerSeries.egf (completeGraphEdgeWeightSeq (1 + v))) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_egf,
    PowerSeries.coeff_oneAddPow_egf (u * v) (completeGraphEdgeWeightSeq_zero (1 + v)) n]
  congr 1
  have hlhs : v ^ n * MvPolynomial.aeval ![u, v] (dichromaticPoly (completeGraph n)) =
      ∑ lam : n.Partition,
        (faaDiBrunoCoeff lam : A) * (1 + v) ^ partEdgeSum lam *
          ∏ i ∈ Finset.range (partLength lam), (u * v - (i : A)) := by
    have h := congrArg (MvPolynomial.aeval ![u, v]) (pow_mul_dichromaticPoly_completeGraph n)
    simpa only [map_mul, map_pow, map_sum, map_add, map_one, map_prod, map_sub, map_natCast,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  rw [hlhs]
  have hterm : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      (descPochhammer A P.parts.card).eval (u * v) *
          ∏ B ∈ P.parts, completeGraphEdgeWeightSeq (1 + v) B.card =
        (1 + v) ^ partEdgeSum (finpartitionShape P) *
          ∏ i ∈ Finset.range (partLength (finpartitionShape P)), (u * v - (i : A)) := by
    intro P
    have hprod : ∏ B ∈ P.parts, completeGraphEdgeWeightSeq (1 + v) B.card =
        (1 + v) ^ partEdgeSum (finpartitionShape P) := by
      have hB : ∀ B ∈ P.parts, completeGraphEdgeWeightSeq (1 + v) B.card =
          (1 + v) ^ (B.card * (B.card - 1) / 2) := fun B hB ↦ by
        rw [completeGraphEdgeWeightSeq_def,
          ite_eq_right (Finset.card_ne_zero.mpr (P.nonempty_of_mem_parts hB))]
      rw [Finset.prod_congr rfl hB, Finset.prod_pow_eq_pow_sum, partEdgeSum_finpartitionShape]
    rw [hprod, descPochhammer_eval_eq_prod_range, partLength_finpartitionShape, mul_comm]
  rw [Fintype.sum_congr _ _ hterm,
    ← Finset.sum_fiberwise_of_maps_to (g := finpartitionShape)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ lam : (Fintype.card (Fin n)).Partition,
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          finpartitionShape P = lam),
        (1 + v) ^ partEdgeSum (finpartitionShape P) *
          ∏ i ∈ Finset.range (partLength (finpartitionShape P)), (u * v - (i : A))) =
      (faaDiBrunoCoeff lam : A) * (1 + v) ^ partEdgeSum lam *
        ∏ i ∈ Finset.range (partLength lam), (u * v - (i : A)) := by
    intro lam
    have hconst : ∀ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          finpartitionShape P = lam),
        (1 + v) ^ partEdgeSum (finpartitionShape P) *
            ∏ i ∈ Finset.range (partLength (finpartitionShape P)), (u * v - (i : A)) =
          (1 + v) ^ partEdgeSum lam *
            ∏ i ∈ Finset.range (partLength lam), (u * v - (i : A)) :=
      fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_finpartition_with_shape, nsmul_eq_mul,
      ← mul_assoc]
  rw [Finset.sum_congr rfl fun lam _ ↦ hfib lam]
  refine (Fintype.sum_equiv (partitionCastEquiv (Fintype.card_fin n)) _ _ fun lam ↦ ?_).symm
  have h1 : faaDiBrunoCoeff (partitionCastEquiv (Fintype.card_fin n) lam) =
      faaDiBrunoCoeff lam := by
    simp [faaDiBrunoCoeff_def, partFactProd_def, multFactProd_def, partitionCastEquiv,
      Fintype.card_fin]
  have h2 : partEdgeSum (partitionCastEquiv (Fintype.card_fin n) lam) = partEdgeSum lam := by
    rw [partEdgeSum_def, partEdgeSum_def]; rfl
  have h3 : partLength (partitionCastEquiv (Fintype.card_fin n) lam) = partLength lam := by
    rw [partLength_def, partLength_def]; rfl
  rw [h1, h2, h3]

/-- **Complete-Graph Flow Exponential Generating Function**: over any commutative
$\mathbb{Q}$-algebra `A`,
$$\sum_{i = 0}^\infty x^i (-1)^{i(i-1)/2} F_{K_i}(x) \frac{X^i}{i!} =
  \Bigl(1 + \sum_{i = 1}^\infty (1 - x)^{i(i-1)/2} \frac{X^i}{i!}\Bigr)^x.$$ -/
theorem completeGraph_flowPoly_egf {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    PowerSeries.egf (fun i ↦
        x ^ i * (-1 : A) ^ (i * (i - 1) / 2) *
          (graphFlowPoly (completeGraph i)).eval₂ (algebraMap ℤ A) x) =
      PowerSeries.oneAddPow x
        (PowerSeries.egf (completeGraphEdgeWeightSeq (1 - x))) := by
  have htutte := tutte_dichromatic_egf (-1 : A) (-x)
  have hux : (-1 : A) * (-x) = x := by ring
  have h1v : (1 : A) + (-x) = 1 - x := sub_eq_add_neg 1 x |>.symm
  rw [hux, h1v] at htutte
  rw [← htutte]
  congr 1
  funext i
  have hpoly := congrArg (Polynomial.eval₂RingHom (algebraMap ℤ A) x)
    (neg_X_pow_mul_aeval_dichromaticPoly_completeGraph i)
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_neg, Polynomial.eval₂_one, Polynomial.eval₂_X,
    aeval_poly_comp_mvAeval] using hpoly.symm

end GeneratingFunctions

/-! ### 4. Real-Analytic Iterated-Derivative Formula for $F_{K_n}(x)$ -/

section IteratedDerivativeFlow

private lemma hasFPowerSeriesOnBall_finset_sum_pow (s : Finset ℕ) (a : ℕ → ℝ) :
    HasFPowerSeriesOnBall (fun z : ℝ ↦ ∑ i ∈ s, a i * z ^ i)
      (FormalMultilinearSeries.ofScalars ℝ fun i ↦ if i ∈ s then a i else 0) 0 ⊤ := by
  refine
    { r_le := ?_
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ ↦ ?_ }
  · have hrad : (FormalMultilinearSeries.ofScalars ℝ
        (fun i ↦ if i ∈ s then a i else 0)).radius = ⊤ := by
      apply FormalMultilinearSeries.radius_eq_top_of_eventually_eq_zero
      refine Filter.eventually_atTop.mpr ⟨s.sup id + 1, fun m hm ↦ ?_⟩
      have hnot : m ∉ s := fun hms ↦ by
        have hle : m ≤ s.sup id := Finset.le_sup (f := id) hms
        omega
      exact FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ (ite_eq_right hnot)
    rw [hrad]
  · simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hsum_eq : (∑ i ∈ s, a i * y ^ i) =
        ∑ i ∈ s, (if i ∈ s then a i else 0) * y ^ i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
    rw [hsum_eq]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by rw [ite_eq_right hm, zero_mul]

private lemma iteratedDeriv_zero_of_hasFPowerSeriesAt {f : ℝ → ℝ}
    {S : FormalMultilinearSeries ℝ ℝ ℝ} (hf : HasFPowerSeriesAt f S 0) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℝ) * S n (fun _ ↦ 1) := by
  obtain ⟨r, hr⟩ := hf
  have h := (hr.factorial_smul (1 : ℝ) n).symm
  rwa [nsmul_eq_mul] at h

private lemma iteratedDeriv_eval_polynomial_zero (Q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun z : ℝ ↦ Q.eval z) 0 = (n.factorial : ℝ) * Q.coeff n := by
  have hfun : (fun z : ℝ ↦ Q.eval z) =
      fun z : ℝ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * z ^ i := by
    funext z
    exact Q.eval_eq_sum_range z
  rw [hfun]
  have hf := (hasFPowerSeriesOnBall_finset_sum_pow
    (Finset.range (Q.natDegree + 1)) (fun i ↦ Q.coeff i)).hasFPowerSeriesAt
  rw [iteratedDeriv_zero_of_hasFPowerSeriesAt hf n,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
  congr 1
  by_cases hn : n ∈ Finset.range (Q.natDegree + 1)
  · exact ite_eq_left hn
  · rw [ite_eq_right hn]
    simp only [Finset.mem_range, not_lt] at hn
    exact (Q.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma poly_coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff R m) f s

private lemma coe_pow_powerSeries {R : Type*} [CommSemiring R] (P : Polynomial R) (k : ℕ) :
    ((P ^ k : Polynomial R) : R⟦X⟧) = (P : R⟦X⟧) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Polynomial.coe_mul, ih, pow_succ]

private lemma coeff_pow_eq_of_coeff_eq_le {R : Type*} [CommSemiring R] {F₁ F₂ : R⟦X⟧} {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m F₁ = PowerSeries.coeff m F₂) :
    ∀ (k : ℕ) {m : ℕ}, m ≤ n → PowerSeries.coeff m (F₁ ^ k) = PowerSeries.coeff m (F₂ ^ k)
  | 0, m, _ => by simp
  | k + 1, m, hm => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
    rw [coeff_pow_eq_of_coeff_eq_le h k (by omega), h ij.2 (by omega)]

/-- **Iterated-Derivative Formula for the Flow Polynomial of a Complete Graph**: for every
`n : ℕ` and nonzero real `x : ℝ`,
$$F_{K_n}(x) = \frac{(-1)^{n(n-1)/2}}{x^n} \left.\frac{d^n}{dz^n}
  \Bigl(\sum_{i = 0}^n \frac{z^i}{i!} (1 - x)^{i(i-1)/2}\Bigr)^x\right|_{z = 0}.$$ -/
theorem completeGraph_flowPoly_eval_eq_iteratedDeriv (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (graphFlowPoly (completeGraph n)).eval₂ (algebraMap ℤ ℝ) x =
      (-1 : ℝ) ^ (n * (n - 1) / 2) / x ^ n *
        iteratedDeriv n
          (fun z : ℝ ↦
            (∑ i ∈ Finset.range (n + 1),
              z ^ i / (i.factorial : ℝ) * (1 - x) ^ (i * (i - 1) / 2)) ^ x) 0 := by
  let c : ℕ → ℝ := completeGraphEdgeWeightSeq (1 - x)
  let a : ℕ → ℝ := fun i ↦ c i / (i.factorial : ℝ)
  let p : ℝ → ℝ := fun z ↦ ∑ i ∈ Finset.Icc 1 n, a i * z ^ i
  -- Step 1: Rewrite the inner finite sum as `1 + p z` with `p 0 = 0`
  have h1_add_p : ∀ z : ℝ,
      (∑ i ∈ Finset.range (n + 1),
          z ^ i / (i.factorial : ℝ) * (1 - x) ^ (i * (i - 1) / 2)) =
        1 + p z := by
    intro z
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_mul, Nat.zero_div,
      one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simp only [a, c, completeGraphEdgeWeightSeq_def, ite_eq_right hi0]
    ring
  have hp0 : p 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    rw [zero_pow hi0, mul_zero]
  -- Step 2: Compare `iteratedDeriv n (fun z ↦ (1 + p z) ^ x) 0` with the truncated binomial sum
  let g : ℝ → ℝ := fun w ↦ (1 + w) ^ x
  let g_trunc : ℝ → ℝ := fun w ↦ ∑ k ∈ Finset.range (n + 1), Ring.choose x k * w ^ k
  let P_fms : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun i ↦ if i ∈ Finset.Icc 1 n then a i else 0
  let B_trunc : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦
      if k ∈ Finset.range (n + 1) then Ring.choose x k else 0
  have hp_fms : HasFPowerSeriesAt p P_fms 0 :=
    (hasFPowerSeriesOnBall_finset_sum_pow (Finset.Icc 1 n) a).hasFPowerSeriesAt
  have hg_fms : HasFPowerSeriesAt g (binomialSeries ℝ x) (p 0) := by
    rw [hp0]; exact Real.one_add_rpow_hasFPowerSeriesAt_zero
  have hgt_fms : HasFPowerSeriesAt g_trunc B_trunc (p 0) := by
    rw [hp0]; exact (hasFPowerSeriesOnBall_finset_sum_pow
      (Finset.range (n + 1)) (Ring.choose x ·)).hasFPowerSeriesAt
  have hcomp_eq : ((binomialSeries ℝ x).comp P_fms) n = (B_trunc.comp P_fms) n := by
    change (∑ comp : Composition n, (binomialSeries ℝ x).compAlongComposition P_fms comp) =
      ∑ comp : Composition n, B_trunc.compAlongComposition P_fms comp
    refine Finset.sum_congr rfl fun comp _ ↦ ?_
    have hlen : comp.length ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le comp.length_le)
    refine ContinuousMultilinearMap.ext fun v ↦ ?_
    simp only [FormalMultilinearSeries.compAlongComposition_apply, B_trunc, binomialSeries,
      FormalMultilinearSeries.ofScalars, smul_apply, ite_eq_left hlen]
  have hderiv_eq :
      iteratedDeriv n (fun z : ℝ ↦ (1 + p z) ^ x) 0 =
        iteratedDeriv n (fun z : ℝ ↦ g_trunc (p z)) 0 := by
    change iteratedDeriv n (g ∘ p) 0 = iteratedDeriv n (g_trunc ∘ p) 0
    rw [iteratedDeriv_zero_of_hasFPowerSeriesAt (hg_fms.comp hp_fms) n,
      iteratedDeriv_zero_of_hasFPowerSeriesAt (hgt_fms.comp hp_fms) n, hcomp_eq]
  -- Step 3: Express `g_trunc (p z)` as `Q_poly.eval z` and extract its `n`-th coefficient
  let P_poly : Polynomial ℝ :=
    ∑ i ∈ Finset.Icc 1 n, Polynomial.C (a i) * Polynomial.X ^ i
  let Q_poly : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (Ring.choose x k) * P_poly ^ k
  have hQ_eval : (fun z : ℝ ↦ g_trunc (p z)) = fun z : ℝ ↦ Q_poly.eval z := by
    funext z
    have hP_eval : P_poly.eval z = p z := by
      simp [P_poly, p, Polynomial.eval_finsetSum]
    simp [Q_poly, g_trunc, Polynomial.eval_finsetSum, hP_eval]
  have hQ_coeff : Q_poly.coeff n =
      PowerSeries.coeff n (PowerSeries.oneAddPow x (PowerSeries.egf c)) := by
    let P_ps : ℝ⟦X⟧ := (P_poly : ℝ⟦X⟧)
    have hQ_ps : Q_poly.coeff n =
        ∑ k ∈ Finset.range (n + 1), Ring.choose x k * PowerSeries.coeff n (P_ps ^ k) := by
      dsimp only [Q_poly]
      rw [poly_coeff_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_C_mul, ← Polynomial.coeff_coe, coe_pow_powerSeries]
    have hagree : ∀ m ≤ n, PowerSeries.coeff m P_ps = PowerSeries.coeff m (PowerSeries.egf c) := by
      intro m hm
      rw [PowerSeries.coeff_egf]
      have halg : algebraMap ℚ ℝ (1 / (m.factorial : ℚ)) * c m = c m / (m.factorial : ℝ) := by
        simp [div_eq_mul_inv, mul_comm]
      rw [halg, show P_ps = (P_poly : ℝ⟦X⟧) from rfl, Polynomial.coeff_coe]
      dsimp only [P_poly]
      rw [poly_coeff_sum]
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.sum_eq_zero (fun i hi ↦ by
          have hi_ne : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hi_ne.symm, mul_zero])]
        simp [c]
      · have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hm⟩
        rw [Finset.sum_eq_single m
          (fun i _ him ↦ by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right him.symm, mul_zero])
          (fun hnot ↦ (hnot hmem).elim),
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
    have hc0 : PowerSeries.constantCoeff (PowerSeries.egf c) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_egf]
      simp [c]
    rw [hQ_ps, PowerSeries.oneAddPow_def,
      PowerSeries.coeff_subst_eq_sum_range _ hc0 n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hbinom_k : PowerSeries.coeff k (PowerSeries.oneAddPow x (PowerSeries.X : ℝ⟦X⟧)) =
        Ring.choose x k := by
      rw [PowerSeries.oneAddPow_X_eq_binomialSeries, PowerSeries.binomialSeries_coeff,
        smul_eq_mul, mul_one]
    rw [PowerSeries.coeff_mk, ← PowerSeries.coeff_oneAddPow_X, hbinom_k, smul_eq_mul,
      coeff_pow_eq_of_coeff_eq_le hagree k le_rfl]
  -- Step 4: Conclude via `completeGraph_flowPoly_egf`
  have hegf := congrArg (PowerSeries.coeff n) (completeGraph_flowPoly_egf (A := ℝ) x)
  rw [PowerSeries.coeff_egf] at hegf
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have halg_cancel : (n.factorial : ℝ) * algebraMap ℚ ℝ (1 / (n.factorial : ℚ)) = 1 := by
    simp [mul_inv_cancel₀ hfac_ne]
  have hiter_val :
      iteratedDeriv n
          (fun z : ℝ ↦
            (∑ i ∈ Finset.range (n + 1),
              z ^ i / (i.factorial : ℝ) * (1 - x) ^ (i * (i - 1) / 2)) ^ x) 0 =
        x ^ n * (-1 : ℝ) ^ (n * (n - 1) / 2) *
          (graphFlowPoly (completeGraph n)).eval₂ (algebraMap ℤ ℝ) x := by
    simp_rw [h1_add_p]
    rw [hderiv_eq, hQ_eval, iteratedDeriv_eval_polynomial_zero, hQ_coeff, ← hegf, ← mul_assoc,
      halg_cancel, one_mul]
  have hxn_ne : x ^ n ≠ 0 := pow_ne_zero n hx
  have hsign_sq : (-1 : ℝ) ^ (n * (n - 1) / 2) * (-1 : ℝ) ^ (n * (n - 1) / 2) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [hiter_val, div_mul_eq_mul_div, eq_div_iff hxn_ne]
  linear_combination
    -(x ^ n * (graphFlowPoly (completeGraph n)).eval₂ (algebraMap ℤ ℝ) x) * hsign_sq

/-- Concrete benchmark verification on $K_4$ at $x = 4$: the nowhere-zero $\mathbb{Z}/4\mathbb{Z}$
flow count of `completeGraph 4` equals `6`, matching the fourth iterated derivative formula at
$z = 0$ (`1536 / 4^4 = 6`). -/
theorem completeGraph_four_flowCount_zmod_four :
    (completeGraph 4).flowCount (ZMod 4) = 6 := by
  have _ : Finite (Sym2 (Fin 4)) := Finite.of_surjective (fun p : Fin 4 × Fin 4 ↦ s(p.1, p.2))
    fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph 4) := Subtype.finite
  let P4 : Polynomial ℝ :=
    1 + Polynomial.X + Polynomial.C (-3 / 2 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (-9 / 2 : ℝ) * Polynomial.X ^ 3 +
      Polynomial.C (243 / 8 : ℝ) * Polynomial.X ^ 4
  have hfun : (fun z : ℝ ↦
        (∑ i ∈ Finset.range (4 + 1),
          z ^ i / (i.factorial : ℝ) * (1 - (4 : ℝ)) ^ (i * (i - 1) / 2)) ^ (4 : ℝ)) =
      fun z : ℝ ↦ (P4 ^ 4).eval z := by
    funext z
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [P4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C]
    norm_num
    ring
  have hcoeff4 : (P4 ^ 4).coeff 4 = 64 := by
    let PA : Polynomial ℝ :=
      1 + Polynomial.C 2 * Polynomial.X + Polynomial.C (-2 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (-12 : ℝ) * Polynomial.X ^ 3 + Polynomial.C 54 * Polynomial.X ^ 4
    let PB : Polynomial ℝ :=
      Polynomial.C (297 / 4 : ℝ) + Polynomial.C (-567 / 8 : ℝ) * Polynomial.X +
        Polynomial.C (-2187 / 8 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (59049 / 64 : ℝ) * Polynomial.X ^ 3
    let PC : Polynomial ℝ :=
      Polynomial.C 264 + Polynomial.C (-72 : ℝ) * Polynomial.X +
        Polynomial.C (-1296 : ℝ) * Polynomial.X ^ 2 + Polynomial.C 2916 * Polynomial.X ^ 3
    let Plow : Polynomial ℝ :=
      1 + Polynomial.C 4 * Polynomial.X + Polynomial.C (-32 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C 64 * Polynomial.X ^ 4
    let PR : Polynomial ℝ := PC + Polynomial.C 2 * PA * PB + Polynomial.X ^ 5 * PB ^ 2
    have hpoly_eq : P4 ^ 4 = Plow + Polynomial.X ^ 5 * PR := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.infinite_univ.mono fun z _ ↦ ?_
      simp only [Set.mem_ofPred_eq, P4, PA, PB, PC, Plow, PR, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C]
      ring
    rw [hpoly_eq, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul' PR 5 4]
    simp only [Plow, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    norm_num
  have hreal := completeGraph_flowPoly_eval_eq_iteratedDeriv 4 (by norm_num : (4 : ℝ) ≠ 0)
  rw [hfun, iteratedDeriv_eval_polynomial_zero, hcoeff4] at hreal
  have heval_real : (graphFlowPoly (completeGraph 4)).eval₂ (algebraMap ℤ ℝ) (4 : ℝ) = 6 := by
    rw [hreal]; norm_num [Nat.factorial]
  have heval_int : (graphFlowPoly (completeGraph 4)).eval (4 : ℤ) = 6 := by
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    have h := Polynomial.eval_map_apply (Int.castRingHom ℝ)
      (p := graphFlowPoly (completeGraph 4)) (4 : ℤ)
    rw [Polynomial.eval_map] at h
    calc (((graphFlowPoly (completeGraph 4)).eval (4 : ℤ) : ℤ) : ℝ)
        = (Int.castRingHom ℝ) ((graphFlowPoly (completeGraph 4)).eval (4 : ℤ)) := rfl
      _ = (graphFlowPoly (completeGraph 4)).eval₂ (Int.castRingHom ℝ)
            ((Int.castRingHom ℝ) (4 : ℤ)) := h.symm
      _ = (graphFlowPoly (completeGraph 4)).eval₂ (algebraMap ℤ ℝ) (4 : ℝ) := by
            rw [Subsingleton.elim (Int.castRingHom ℝ) (algebraMap ℤ ℝ)]
            congr 2
      _ = ((6 : ℤ) : ℝ) := by rw [heval_real]; norm_num
  have hfc := eval_graphFlowPoly_card (completeGraph 4) (ZMod 4)
  rw [ZMod.card 4] at hfc
  change (graphFlowPoly (completeGraph 4)).eval (4 : ℤ) =
    ((completeGraph 4).flowCount (ZMod 4) : ℤ) at hfc
  rw [heval_int] at hfc
  exact (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)) hfc.symm

end IteratedDerivativeFlow

end Papers.arxiv_2404_09347
