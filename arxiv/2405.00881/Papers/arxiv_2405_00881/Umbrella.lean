module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Doron Zeilberger, "Bijective and
   Automated Approaches to Abel Sums", arXiv:2405.00881, https://arxiv.org/abs/2405.00881v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00881.BijectiveIdentities
public import Papers.arxiv_2405_00881.DifferentialRecurrences
public import Papers.arxiv_2405_00881.MajewiczRecurrences
public import Papers.arxiv_2405_00881.SisterCeline

/-!
# Bijective and Automated Approaches to Abel Sums

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Gil Kalai and Doron Zeilberger, *Bijective and Automated Approaches to Abel Sums*,
`arXiv:2405.00881` (`arXiv:2405.00881v1`, May 1, 2024).

## Mathematical overview and module organization

* **Part I — Bijective proofs (à la Foata) of Cauchy's and Kalai's Abel-type identities**
  (`Papers.arxiv_2405_00881.BijectiveIdentities`):
  models $[n]$ as `Fin n` and $[n + p]$ as `Fin (n + p)`, constructs explicit fiberwise
  Foata-style equivalences (`splitEquiv`, `extendedSplitEquiv`) between forward-invariant splits
  and cycle-core / surjective-core splits for every function, derives Kalai's Abel–Stirling
  identity (`kalai_abel_stirling_identity`, Equation (1)) and Cauchy's identity
  (`cauchy_abel_identity`, Equation (2)) by stratified triple enumeration, proves the Hurwitz-type
  vertex-weighted generalizations (`hurwitz_weighted_cauchy_identity`,
  `hurwitz_weighted_stirling_identity`), and establishes concrete finite counterexamples for the
  minor bijection-formula discrepancies documented in `README.md#formalization-notes`.
* **Part II — Ekhad–Majewicz WZ proof and Sister Celine's technique**
  (`Papers.arxiv_2405_00881.SisterCeline`):
  formalizes the Ekhad–Majewicz WZ certificate `abelWZCert`, proves the summand telescoping
  identity `abelSummand_wz_eq_sub` and functional recurrence `abelSum_recurrence_eq_zero`
  (Equation (9)), deduces the cleared polynomial identity `mul_abel_poly_identity` over any
  commutative ring and Abel's original identity `abel_identity` (Equation (8)) over any field with
  `r ≠ 0`, proves Sister Celine's summation and operator-existence theorems
  (`celineSum_recurrence_eq_zero`, `exists_celine_poly_operator`), and establishes the cleared
  binomial shift numerators `binomClearedNumerator`, their exact evaluation certificate
  `choose_mul_eval_binomClearedNumerator`, and the explicit Pascal polynomial annihilator
  `pascal_binomClearedNumerator_sum_eq_zero`.
* **Part II — Majewicz's Abel–Celine technique and Sample Outputs 1–2**
  (`Papers.arxiv_2405_00881.MajewiczRecurrences`):
  formalizes Majewicz's Abel–Celine forward and backward summation theorems
  (`majewiczSum_recurrence_eq_zero`, `majewiczSum_backward_recurrence_eq_zero`), the
  `(p, q)`-independent kernel shift ratio (`majewiczKernel_shift_div`), operator existence
  (`exists_majewicz_operator`), and Sample Outputs 1 and 2 (`binomAbelSum_recurrence`,
  `besselAbelSum_recurrence`, plus polynomial-exponent and formal rational-function
  specializations).
* **Part II — Differential recurrences and rational-logarithmic kernels**
  (`Papers.arxiv_2405_00881.DifferentialRecurrences`):
  formalizes general kernel sums `kernelSum`, higher-order analytic `iteratedDeriv` summation
  transfer (`kernelDiff_recurrence_r_of_summand`, `kernelDiff_recurrence_s_of_summand`),
  operator-existence theorems for kernels with rational logarithmic derivatives, both algebraic
  (`MvPolynomial.pderiv`) and analytic (`deriv`) proofs of the `PaperD` pair of first-order
  differential-recurrence equations (`abelDiffSum_deriv_r_recurrence`,
  `abelDiffSum_deriv_s_recurrence`), ODE initial-value uniqueness (`abel_diff_uniqueness_real`),
  and the automatic differential proof of Abel's identity over `ℝ`
  (`abelDiffSum_zero_zero_one_eq`).

## Main declarations

* `Papers.arxiv_2405_00881.kalai_abel_stirling_identity`,
  `Papers.arxiv_2405_00881.cauchy_abel_identity`,
  `Papers.arxiv_2405_00881.extendedSplitEquiv`, `Papers.arxiv_2405_00881.splitEquiv`,
  `Papers.arxiv_2405_00881.hurwitz_weighted_stirling_identity`,
  `Papers.arxiv_2405_00881.hurwitz_weighted_cauchy_identity`.
* `Papers.arxiv_2405_00881.abel_identity`, `Papers.arxiv_2405_00881.abelSummand_wz_eq_sub`,
  `Papers.arxiv_2405_00881.abelSum_recurrence_eq_zero`,
  `Papers.arxiv_2405_00881.celineSum_recurrence_eq_zero`,
  `Papers.arxiv_2405_00881.exists_celine_poly_operator`,
  `Papers.arxiv_2405_00881.choose_mul_eval_binomClearedNumerator`,
  `Papers.arxiv_2405_00881.pascal_binomClearedNumerator_sum_eq_zero`.
* `Papers.arxiv_2405_00881.majewiczSum_recurrence_eq_zero`,
  `Papers.arxiv_2405_00881.majewiczKernel_shift_div`,
  `Papers.arxiv_2405_00881.exists_majewicz_operator`,
  `Papers.arxiv_2405_00881.binomAbelSum_recurrence`,
  `Papers.arxiv_2405_00881.besselAbelSum_recurrence`.
* `Papers.arxiv_2405_00881.abelDiffSum_deriv_r_recurrence`,
  `Papers.arxiv_2405_00881.abelDiffSum_deriv_s_recurrence`,
  `Papers.arxiv_2405_00881.abel_diff_uniqueness_real`,
  `Papers.arxiv_2405_00881.abelDiffSum_zero_zero_one_eq`,
  `Papers.arxiv_2405_00881.abelDiffSum_eq_binomAbelSum`.

## Source correspondence

Source preprint: Gil Kalai and Doron Zeilberger, *Bijective and Automated Approaches to Abel Sums*,
`arXiv:2405.00881` (`arXiv:2405.00881v1`, May 1, 2024; `main.tex`,
lines 1–437).

* Part I (`main.tex`, lines 52–148): `Papers.arxiv_2405_00881.BijectiveIdentities`.
* Part II, Abel's identity, Ekhad–Majewicz WZ proof, and Sister Celine's technique (`main.tex`,
  lines 149–206): `Papers.arxiv_2405_00881.SisterCeline`.
* Part II, Majewicz's Abel–Celine technique and Sample Outputs 1–2 (`main.tex`, lines 209–303):
  `Papers.arxiv_2405_00881.MajewiczRecurrences`.
* Part II, Differential recurrences and rational-logarithmic kernels (`main.tex`,
  lines 305–361): `Papers.arxiv_2405_00881.DifferentialRecurrences`.

## Formalization Notes

All main identities and recurrences in `arXiv:2405.00881v1` hold as stated. Four minor prose /
bijection-formula discrepancies in Part I (`main.tex`, lines 61, 110, 115, and 134–135) are
documented with compiling finite counterexamples and repaired equivalences in
`README.md#formalization-notes` and `Papers.arxiv_2405_00881.BijectiveIdentities`.
-/

public section

namespace Papers.arxiv_2405_00881

/-- Unification of the generalized binomial Abel sum across the shift-recurrence and
differential-recurrence developments: `abelDiffSum p q x n r s` coincides identically with
`binomAbelSum p q x n r s` over every field `K`. -/
theorem abelDiffSum_eq_binomAbelSum {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    abelDiffSum p q x n r s = binomAbelSum p q x n r s := by
  rw [abelDiffSum_def, binomAbelSum_def, majewiczSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_natCast]

end Papers.arxiv_2405_00881
