# Jacobson Radicals of Ore Extensions (`arXiv:2405.16342v3`)

Lean 4 formalization of Jooyoung Shin, *"Jacobson radicals of Ore extensions"*
(`arXiv:2405.16342v3`), verified on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

> **Scope Notice (Theorem 1 `\label{t1}`):** **Theorem 1** (`\label{t1}`, `main.tex:240-281`;
> also stated in the Abstract `main.tex:29` and Introduction `main.tex:65`) asserts that if $D$
> commutes with $\sigma$ ($D\sigma = \sigma D$), then $J(R[x;\sigma,D]) \subseteq A[x;\sigma,D]$,
> where $A = \{\mathrm{lc}(f) \mid f \in J(R[x;\sigma,D])\}$ is the set of leading coefficients of
> polynomials in $J(R[x;\sigma,D])$. This inclusion is **false as stated** when $D \neq 0$, even
> over a commutative, reduced, unital $\mathbb{Q}$-algebra with $D\sigma = \sigma D$. This
> formalization proves every sound result in `main.tex`
> (**Propositions 1–2**, **Lemmas 1–6**, **Example 1**, the Dorroh reduction, **Theorem 2**, and
> **Theorem 3**), proves the sharp $D = 0$ Bedi–Ram (1980) theory and sharp $D = 0$ restriction of
> Theorem 1 over fields, and commits a public counterexample and universal negations refuting
> Theorem 1 in general. See [Refuted Key Results](#refuted-key-results) and
> [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Jacobson radicals of Ore extensions*
- **Author(s)**: Jooyoung Shin
- **Copyright**: Copyright © 2026 Jooyoung Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16342 (`arXiv:2405.16342v3`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 1** (`\label{t1}`, `main.tex:240-281`; Abstract `main.tex:29`, Introduction `main.tex:65`,
  `arXiv:2405.16342v3`):
  Constructed on the commutative, reduced, unital $\mathbb{Q}$-algebra
  `Papers.arxiv_2405_16342.CounterRing` (`Papers.arxiv_2405_16342.CounterSubalgebra`,
  `Papers.arxiv_2405_16342.counterRing_isReduced`) with bilateral shift automorphism
  `Papers.arxiv_2405_16342.counterAut` and commuting `counterAut`-derivation
  `Papers.arxiv_2405_16342.counterDeriv` (`Papers.arxiv_2405_16342.counterDeriv_commute`),
  the degree-$1$ polynomial `Papers.arxiv_2405_16342.counterWitness` ($f = a_0 x - b_0$)
  lies in $J(R[x;\sigma,D])$ (`Papers.arxiv_2405_16342.counterWitness_mem_jacobson`) while its
  constant term $-b_0$ does not lie in $A$
  (`Papers.arxiv_2405_16342.coeff_zero_counterWitness_notMem_leadingCoeffJacobsonSet`).
  - Standing-hypothesis non-vacuity witness:
    `Papers.arxiv_2405_16342.theorem1_standingHypotheses_nonvacuous`
  - Counterexample theorem: `Papers.arxiv_2405_16342.theorem1_disproof`
  - Universal negations: `Papers.arxiv_2405_16342.not_theorem1_general_commAlgebra` and
    `Papers.arxiv_2405_16342.not_theorem1_general`

All remaining results in Section 3 — Lemma 4, Lemma 5, Lemma 6, Theorem 2, and Theorem 3 — are independent of
Theorem 1 and are proved unconditionally (no downstream results depend on Theorem 1). Moreover, the
sharp $D = 0$ restriction over fields holds unconditionally via
`Papers.arxiv_2405_16342.theorem1_zeroDeriv_subset_oreCoeff`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2405_16342`)

| Module | Contents |
|---|---|
| `Papers/arxiv_2405_16342.lean` | Top-level re-export umbrella. |
| `Papers/arxiv_2405_16342/Defs.lean` | Core predicates (`IsLocallyTorsion`, `IsLocallyNilpotent`, `IsQSkewSigmaDerivation`), Proposition 1, Proposition 2, Lemma 1, Lemma 2, and radical coefficient sets (`jacobsonInterIdeal`, `shiftedJacobsonLeftIdeal`, `leadingCoeffJacobsonSet`, `oreCoeffMemSet`). |
| `Papers/arxiv_2405_16342/Section2Setup.lean` | Dorroh extension (`main.tex:82-84`), radical contraction, Bedi–Ram Example 1, Lemma 3 (`\label{l3}`, $(\sigma,D)$-ideal property of `leadingCoeffJacobsonIdeal`), and Ore ideal extensions `oreIdealExtension`. |
| `Papers/arxiv_2405_16342/Section2Counterexamples.lean` | Explicit counterexample `CounterRing` with commuting $(\sigma, D)$ refuting Theorem 1, standing-hypothesis non-vacuity witness, and universal negations. |
| `Papers/arxiv_2405_16342/Section2ZeroDeriv.lean` | Bedi–Ram (1980) $D = 0$ theory over fields (background cited in `main.tex:64,171`) and the sharp $D = 0$ restriction of Theorem 1 (`theorem1_zeroDeriv_subset_oreCoeff`). |
| `Papers/arxiv_2405_16342/Section3CharP.lean` | Lemma 4 (`\label{l10}`, Greenfeld–Smoktunowicz–Ziembowski Theorem 5.3), Theorem 3 (`\label{t4}`, characteristic $p > 0$), and concrete non-vacuity witness on $\mathbb{F}_2[t] \times \mathbb{F}_2[t]$. |
| `Papers/arxiv_2405_16342/Section3PI.lean` | Lemma 5 (`\label{l11}`, Rowen's Center Theorem), Lemma 6, Theorem 2 (`\label{t3}`, PI rings with locally torsion $\sigma$), and concrete noncommutative non-vacuity witness on $M_2(\mathbb{Q}[t])$. |

### Supporting Reusable `PaperLib` Modules

| Module | Contents |
|---|---|
| `PaperLib/Algebra/OreExtension/Basic.lean` | Ore extension maps and universal algebra morphisms. |
| `PaperLib/Algebra/OreExtension/SigmaDerivation.lean` | $\sigma$-derivations, inner $\sigma$-derivations, and module operations. |
| `PaperLib/Algebra/OreExtension/VariableChange.lean` | Affine/inner variable change trivialization for Ore extensions. |
| `PaperLib/LinearAlgebra/FiniteDimensional/GaussianBinomial.lean` | $q$-binomial coefficients $\binom{k}{i}_q$ and recurrences. |
| `PaperLib/RingTheory/Nilpotent/Levitzki.lean` | Upper nilradical `Ring.upperNilradical` and Levitzki radical. |
| `PaperLib/RingTheory/Jacobson/NormalizingBasis.lean` | Passman Theorems 16.3 & 16.5 for normalizing bases and left direct summands (`Subring.NormalizingBasis`, `Subring.HasLeftRetraction`). |
| `PaperLib/RingTheory/PowerSeries/OrePowerSeries.lean` | General Ore Leibniz word-sum formula and skew power series ring $R[[x;\sigma,D]]$ under local nilpotency of $D$ (Greenfeld–Smoktunowicz–Ziembowski Theorem 5.3). |
| `PaperLib/Algebra/PolynomialIdentity/RowenCenter.lean` | Quotient by upper nilradical, Amitsur's theorem ($N(R) = 0 \implies J(R[X]) = 0$), and Rowen's Center Theorem (Rowen 1980, Theorem 1.6.14). |

## Paper-to-Lean Correspondence

| Paper Item | Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2405_16342`) | Status |
|---|---|---|---|
| Locally torsion / locally nilpotent / $q$-skew | `main.tex:50,86` | `IsLocallyTorsion`, `IsLocallyNilpotent`, `IsQSkewSigmaDerivation` | Formalized |
| Dorroh extension | `main.tex:82-84` | `dorrohAut`, `dorrohDeriv`, `dorrohQuotHom`, `dorroh_jacobson_coeff_fst_eq_zero` | Proved |
| Proposition 1 | `main.tex:89-99` | `prop1_X_pow_mul_C`, `prop1_qBinom_mul_eq_choose` | Proved |
| Proposition 2 | `main.tex:104-109` | `prop2_X_pow_mul_C`, `prop2_X_pow_mul_C_eq_sum_monomial` | Proved |
| Lemma 1 | `main.tex:113-142` | `lemma1_jacobson_inter_mapsTo_sigma`, `lemma1_jacobson_inter_mapsTo_sigma_symm` | Proved |
| Lemma 2 | `main.tex:145-156` | `lemma2_jacobson_inter_mapsTo_deriv` | Proved |
| Example 1 | `main.tex:166-172` | `example1_prod_eq_zero_of_support_subset`, `example1_inr_mem_shiftedJacobsonLeftIdeal`, `example1_jacobson_ne_coeff_extension`, `example1_field_witness` | Proved |
| Lemma 3 | `main.tex:185-231` | `leadingCoeffJacobsonIdeal`, `lemma3_leadingCoeff_isSigmaDerivIdeal`, `lemma3_leadingCoeff_isSigmaDerivIdeal_ring`, `oreIdealExtension`, `oreIdealExtension_isTwoSided` | Proved |
| Theorem 1 | `main.tex:29,65,240-281` | `theorem1_standingHypotheses_nonvacuous`, `theorem1_disproof`, `not_theorem1_general_commAlgebra`, `not_theorem1_general`; `theorem1_zeroDeriv_subset_oreCoeff` ($D = 0$ over fields) | Refuted in general; sharp $D = 0$ over fields proved |
| Bedi–Ram (1980) background | `main.tex:64,171` | `monomial_coeff_mem_jacobson_zeroDeriv`, `bediRam_leadingMonomial_mem_jacobson_part1`, `bediRam_leadingMonomial_mem_jacobson_part2`, `bediRam_minimalDegree_eq_monomial`, `bediRam_shiftedJacobsonLeftIdeal_ne_bot`, `bediRam_jacobson_eq`, `bediRam_jacobson_addSubgroup_eq` | Proved (over fields) |
| Lemma 4 | `main.tex:296-298` | `lemma4_orePowerSeries_ring`, `lemma4_ofOreExtension_injective`, `lemma4_X_mul_C` | Proved |
| Lemma 5 | `main.tex:303-306` | `lemma5_rowen_center` | Proved |
| Lemma 6 | `main.tex:309-317` | `lemma6_mem_upperNilradical_of_pow_mem` | Proved |
| Theorem 2 | `main.tex:322-473` | `theorem2_pi_jacobson_inter_nil_sigmaDerivIdeal`, `theorem2_pi_jacobson_inter_nil`, `theorem2_pi_jacobson_inter_le_upperNilradical`, `theorem2_pi_jacobson_inter_nil_ring`, `theorem2_nonvacuity_witness` | Proved |
| Theorem 3 | `main.tex:478-526` | `theorem3_jacobson_inter_nil`, `theorem3_jacobson_inter_le_upperNilradical`, `theorem3_nonvacuity_witness` | Proved |

## Formalization Notes

This note records the mathematical points identified during the Lean 4 formalization of Jooyoung
Shin, *"Jacobson radicals of Ore extensions"* (`arXiv:2405.16342v3`, source file
`main.tex`). All proofs, disproofs, and non-vacuity witnesses are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2405_16342/`.

### 1. Theorem 1 (`\label{t1}`, `main.tex:240-281`): Proof Analysis and Counterexample

In **Theorem 1** (`\label{t1}`, `main.tex:240-244`; Abstract `main.tex:29`, Introduction
`main.tex:65`), the paper states that if $\sigma$ is an automorphism of $R$, $D$ is a
($\sigma$-)derivation of $R$ with $D\sigma = \sigma D$ (note: `main.tex:241` writes "derivation" as
a typographical abbreviation for "$\sigma$-derivation", as indicated in `main.tex:29,65,186,251`),
and $A$ is the collection of all leading coefficients of polynomials in $J(R[x;\sigma,D])$, then
$J(R[x;\sigma,D]) \subseteq A[x;\sigma,D]$.

- **Source of the proof issue (`main.tex:255-278`)**: Given a nonzero class
  $f(x) + A[x;\sigma,D] \in K = (J(R[x;\sigma,D]) + A[x;\sigma,D])/A[x;\sigma,D]$, the argument
  picks $p(x) \in J(R[x;\sigma,D])$ with $p(x) + A[x;\sigma,D] = f(x) + A[x;\sigma,D]$ and
  deduces at `main.tex:267` that $f(x)g(x) + k(x) + f(x)g(x)k(x) \in J(R[x;\sigma,D]) \cap
  A[x;\sigma,D]$. However, $f(x)$ differs from $p(x)$ by an element of $A[x;\sigma,D]$ (not
  necessarily an element of $J(R[x;\sigma,D])$), so $f(x)g(x)$ need not lie in $J(R[x;\sigma,D])$
  when $f(x) \notin J(R[x;\sigma,D])$. Even if one takes $f(x) = p(x) \in J(R[x;\sigma,D])$, its
  leading coefficient lies in $A$, which only means its leading monomial belongs to $A[x;\sigma,D]$
  — subtracting that leading monomial from $p(x)$ does not necessarily keep the remainder in
  $J(R[x;\sigma,D])$.
- **Counterexample (`Papers/arxiv_2405_16342/Section2Counterexamples.lean`)**: Let
  $B := (\mathbb{Q}[\gamma])[\alpha]$ (`BasePoly`) and $T := \mathbb{Z} \to B$ (`AmbientRing`)
  with right shift $\sigma(t)(i) = t(i - 1)$, constant weight $\mathbf{c}(i) = \gamma$, and inner
  $\sigma$-derivation $D(t)(i) = \gamma(t(i) - t(i-1))$ (commuting with $\sigma$). Let
  $R \subseteq T$ (`CounterRing`) be the unital commutative reduced $\mathbb{Q}$-subalgebra of
  sequences $t$ with constant rational $\alpha^0$-term $c$, finite deviation from $c$, and
  vanishing summed $\alpha\gamma^n$-coefficient $\sum_{i \in \mathbb{Z}} \mathrm{coeff}_{\alpha\gamma^n}(t(i)) = 0$
  for all $n \ge 2$. Then:
  1. $R$ is closed under $\sigma^{\pm 1}$ and $D$, and all standing hypotheses of Theorem 1 hold
     non-vacuously (`theorem1_standingHypotheses_nonvacuous`).
  2. Taking $a_0$ (value $\alpha$ at $0$) and $b_0$ (value $\alpha\gamma$ at $0$), the degree-$1$
     polynomial $f = a_0 x - b_0$ (`counterWitness`) maps to $a_0 y$ under $y = x - \mathbf{c}$ in
     $T[x;\sigma,D] \cong T[y;\sigma,0]$, giving $(g f)^2 = 0$ for all $g \in R[x;\sigma,D]$ and
     hence $f \in J(R[x;\sigma,D])$ (`counterWitness_mem_jacobson`).
  3. On the other hand, evaluating $x \mapsto \mathbf{c}$ at each coordinate $i$ gives a
     surjective homomorphism onto $B$, and $J(B) = 0$ forces every $g \in J(R[x;\sigma,D])$ to
     vanish under $x \mapsto \mathbf{c}$. Taking the $\alpha\gamma^{\deg(g)+1}$-sum over $i$ shows
     that no element of $J(R[x;\sigma,D])$ can have leading coefficient $\pm b_0$, so
     $-b_0 \notin A$ (`coeff_zero_counterWitness_notMem_leadingCoeffJacobsonSet`) and
     $f \notin A[x;\sigma,D]$ (`theorem1_disproof`, `not_theorem1_general_commAlgebra`,
     `not_theorem1_general`).
- **Sharp $D = 0$ case over fields (`Papers/arxiv_2405_16342/Section2ZeroDeriv.lean`)**: When
  $D = 0$ and $R$ is an algebra over a field $F$, $J(R[x;\sigma,0])$ is homogeneous in $x$
  (`monomial_coeff_mem_jacobson_zeroDeriv`), yielding both Bedi–Ram's decomposition
  $J(R[x;\sigma,0]) = (I \cap J(R)) + I_0$ (`bediRam_jacobson_eq`) and the inclusion
  $J(R[x;\sigma,0]) \subseteq A[x;\sigma,0]$ (`theorem1_zeroDeriv_subset_oreCoeff`).

### 2. Section 3 Theorems

Both **Theorem 2** (`\label{t3}`, `main.tex:322-473`) and **Theorem 3** (`\label{t4}`,
`main.tex:478-526`) are true and are proved unconditionally in `Section3PI.lean` and
`Section3CharP.lean`. Note:
- In **Theorem 2**, `theorem2_pi_jacobson_inter_nil_sigmaDerivIdeal` matches the exact statement of
  `main.tex:322-326` (concluding $J(R[x;\sigma,D]) \cap R$ is a nil $(\sigma,D)$-ideal when $D$ is
  $q$-skew), while `theorem2_pi_jacobson_inter_nil` and `theorem2_pi_jacobson_inter_le_upperNilradical`
  show that nilness itself holds without assuming $q$-skewness (by working directly with
  $p(x) = \sum_{k=0}^{d-1} x^k a_1 x^{d-k} \in J(R[x;\sigma,D])$). Minor typographical slips in the
  proof prose (`main.tex:356` writing $w_n$ for $w_1$, `main.tex:378` writing "locally nilpotent"
  for locally torsion $\sigma$, and `main.tex:390` writing $\sigma^k$ for $\sigma^{k-1}$) do not
  affect the validity of the theorem.
- Both Section 3 theorems are paired with concrete infinite-dimensional non-vacuity witnesses
  (`theorem2_nonvacuity_witness` on $M_2(\mathbb{Q}[t])$, `theorem3_nonvacuity_witness` on
  $\mathbb{F}_2[t] \times \mathbb{F}_2[t]$).
