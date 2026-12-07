# Full Galois Groups of Polynomials with Slowly Growing Coefficients (`arXiv:2404.13559v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lior Bary-Soroker and Noam Goldgraber, *Full Galois groups of polynomials with slowly growing coefficients* (`arXiv:2404.13559v2`, *Bull. Lond. Math. Soc.* 2025).

## Formalization Notes

The notes below record statement and intermediate-step discrepancies encountered while formalizing `arXiv:2404.13559v2` (*Full Galois groups of polynomials with slowly growing coefficients*, by Lior Bary-Soroker and Noam Goldgraber). Each item cites the exact compiled source location in `main.tex` (`arXiv:2404.13559v2`), links a compiling Lean 4 counterexample (proved under standard Lean axioms), and notes the repaired mathematical conditions.

---

### 1. Theorem 2.2: Degree `n = 1` Hypothesis Omission

* **Source location**: `arXiv:2404.13559v2`, `main.tex` lines 301–306 (Section 2.2, Theorem 2.2).
* **Note**: Theorem 2.2 states that for every $0 < \varepsilon < 1/4$ there exists $q_0 > 0$ such that for every prime power $q \ge q_0$,
  $$
  \max_{\vartheta \in \mathbb{T}} \lvert \widehat{\mu}_q(\vartheta) \rvert \le q^{(3/4 + \varepsilon) n},
  $$
  without explicitly imposing $n \ge 2$ (or $n \neq 1$). For $n = 1$, every monic linear polynomial $T + c \in \mathbb{F}_q[T]$ is irreducible, so $\mu_q(T + c) = -1$ and at $\vartheta = 0$ we have $\lvert \widehat{\mu}_q(0) \rvert = q$, whereas $q^{3/4 + \varepsilon} < q$ for every $\varepsilon < 1/4$ and prime power $q \ge 2$. (In the cited sources—Porritt, *Finite Fields Appl.* 51, 2018, Theorem 1; Bienvenu–Lê, *Mathematika* 65(3), 2019, Theorem 1.2—the bound is stated with $n \ge 2$ or $n \to \infty$.) At $n = 0$, the single monic polynomial $1$ gives $\lvert \widehat{\mu}_q(\vartheta) \rvert = 1 = q^0$, so $n \neq 1$ is the exact sharp boundary.
* **Lean counterexample**: `Papers.arxiv_2404_13559.counterexample_thm_mu_exp_sum_deg_one` and `Papers.arxiv_2404_13559.not_thm_mu_exp_sum_all_pos_deg` in `Papers/arxiv_2404_13559/Errata.lean` (and `Polynomial.not_porritt_bienvenuLe_at_degree_one` in `PaperLib/NumberTheory/FunctionField/MoebiusExpSum.lean`, proved from `Polynomial.norm_moebiusFourier_one_zero`).
* **Formalized statement**: `Polynomial.porritt_bienvenuLe_moebius_exp_sum` (`2 ≤ n`) and `Polynomial.exists_moebiusFourier_bound_of_ne_one` (`n ≠ 1`, combining with `Polynomial.norm_moebiusFourier_zero_le`) in `PaperLib/NumberTheory/FunctionField/MoebiusExpSum.lean`.

---

### 2. Proposition 2.1: Degree `n = 1` Hypothesis Omission

* **Source location**: `arXiv:2404.13559v2`, `main.tex` lines 258–285 (Section 2.2, Proposition 2.1).
* **Note**: Proposition 2.1 omits an explicit hypothesis excluding degree $n = 1$. Every monic linear polynomial $f = X + \zeta_0 \in \mathbb{Z}[X]$ has discriminant $\mathrm{disc}(f) = 1 = 1^2$, so $\mathbb{P}(\mathrm{disc}(f) = \square) = 1$ deterministically. On the other hand, for any threshold $C > 0$, taking a three-prime set $\mathcal{P} = \{p_1, p_2, p_3\}$ with $\min \mathcal{P} \ge \max(\lceil C \rceil_+, 10^8)$, $\alpha = 2$, $\gamma = 1$, $c = 1/8$, $\omega(p) = 100$, and i.i.d. uniform coefficients on $(0, p_1 p_2 p_3] \cap \mathbb{Z}$ satisfies all three hypotheses `(2.1.1)`–`(2.1.3)`: the $L^1$ Fourier norm equals $1 \le 2$, and modulo each $p \in \mathcal{P}$ every monic linear polynomial is irreducible so all non-squarefree alternating sums vanish for $\mathcal{Q} \neq \emptyset$ (and equal $1 \le 1$ for $\mathcal{Q} = \emptyset$). Yet the stated upper bound satisfies
  $$
  \prod_{p \in \mathcal{P}} \left(1 + \frac{1}{2 p^{1/8}}\right) - 1 + 2^{-3} \prod_{p \in \mathcal{P}} (1 + 100^{-1}) \le \left(\frac{21}{20}\right)^3 - 1 + \frac{1}{8}\left(\frac{101}{100}\right)^3 < 1 = \mathbb{P}(\mathrm{disc}(f) = \square).
  $$
  (Note that at $n = 0$, the inequality $\left(\frac{3}{2}\right)^s - 1 + \left(\frac{1}{2}\right)^s \ge 1$ holds for all $s = \#\mathcal{P} \ge 0$, so `n ≠ 1` is again exact.)
* **Lean counterexample**: `Papers.arxiv_2404_13559.counterexample_prop_general_result_deg_one` in `Papers/arxiv_2404_13559/Errata.lean` (realized on the product probability space `ℕ → ℤ` with `Measure.infinitePi`).
* **Formalized statement**: `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_fourier_and_sqDivisor` in `Papers/arxiv_2404_13559/GeneralMeasures.lean` includes the explicit hypothesis `n ≠ 1`.

---

### 3. Proposition 2.3: Odd Characteristic, `n ≠ 1`, and Absolute Value in Condition 2

* **Source location**: `arXiv:2404.13559v2`, `main.tex` lines 309–326 (Section 2.2, Proposition 2.3).
* **Discrepancies**: Proposition 2.3 omits three independent hypotheses (while the surrounding prose in `main.tex` line 290 introduces an odd prime power $q$):
  1. **Odd characteristic (`ringChar F ≠ 2`)**: Over $\mathbb{F}_{2^k}$ with $2^k \ge \max(C, 2^{16})$ at degree $n = 2$, the Stickelberger–Swan identity fails and every polynomial has a square discriminant ($\mathrm{disc}(X^2 + b X + c) = b^2$), giving $\lvert \mathbb{P}(\mathrm{disc}(F) = \square) - 1/2 \rvert = 1/2$ for i.i.d. uniform coefficients, while Condition 1 ($L^1$ norm $= 1 \le 4$) and Condition 2 (even with absolute value, equal to $2^{-k} = \omega_q^{-1}$) hold with $\frac{1}{2 (2^k)^{1/4}} + \frac{1}{2 \cdot 2^k} < \frac{1}{2}$.
  2. **Degree `n ≠ 1`**: Over $\mathbb{Z}/p\mathbb{Z}$ for an odd prime $p \ge \max(\lceil C \rceil_+, 10^8)$ at $n = 1$, i.i.d. uniform coefficients satisfy Condition 1 ($L^1$ norm $= 1 \le 2$) and Condition 2 (empty sum $= 0 \le 100^{-1}$), while $\mathrm{disc}(X + \zeta_0) = 1 = 1^2$ gives $\lvert \mathbb{P}(\mathrm{disc}(F) = \square) - 1/2 \rvert = 1/2 > \frac{1}{2 p^{1/8}} + \frac{1}{200}$.
  3. **Absolute value in Condition 2**: In lines 319–320 of `main.tex`, Condition 2 reads $\sum_{i=1}^{\lfloor n/2 \rfloor} \sum_{D \in \mathcal{M}_{q,i}} \mu(D) \cdot \mathbb{P}(D^2 \mid F) \le \omega_q^{-1}$ without absolute value bars. Over $\mathbb{Z}/p\mathbb{Z}$ ($p \ge \max(\lceil C \rceil_+, 256)$ odd) at degree $n = 2p \ge 2$, taking $\zeta_0 = \zeta_1 = 0$ almost surely and $\zeta_2, \dots, \zeta_{n-1}$ i.i.d. uniform on $\mathbb{Z}/p\mathbb{Z}$ forces $X^2 \mid F$ almost surely. Then Condition 1 holds ($L^1$ Fourier norm $= p^2 \le 2^{2p}$), the literal sum in Condition 2 equals $-\mathbb{P}(\mu(F) = 0) = -1 \le 100^{-1}$ (whereas Section 3.4 line 518 takes its absolute value), and $\mathrm{disc}(F) = 0 = 0^2$ almost surely gives $\lvert \mathbb{P}(\mathrm{disc}(F) = \square) - 1/2 \rvert = 1/2 > \frac{1}{2 p^{n/8}} + \frac{1}{200}$.
* **Lean counterexamples**: `Papers.arxiv_2404_13559.counterexample_prop_result_over_Fq_char_two`, `Papers.arxiv_2404_13559.counterexample_prop_result_over_Fq_deg_one`, and `Papers.arxiv_2404_13559.counterexample_prop_result_over_Fq_missing_abs` in `Papers/arxiv_2404_13559/Errata.lean`.
* **Formalized statement**: `Papers.arxiv_2404_13559.abs_prob_isSquare_discr_sub_half_le_of_finiteField` in `Papers/arxiv_2404_13559/GeneralMeasures.lean` imposes `ringChar F ≠ 2`, `n ≠ 1`, and absolute value bars on Condition 2.

---

### 4. Section 3.3 Inequality (Eq. (18)): Sign Cancellation Failure Outside Expectation

* **Source location**: `arXiv:2404.13559v2`, `main.tex` lines 443–446 (Section 3.3, Eq. (18)).
* **Note**: In the proof of Proposition 2.1, Section 3.3 defines
  $$
  \mathfrak{S} := 2^{-s} \left\lvert \sum_{\emptyset \neq \mathcal{Q} \subseteq \mathcal{P}} (-1)^{n \lvert \mathcal{Q} \rvert} \mathbb{E}_{\mathcal{P}}\left(\mu_{\mathcal{Q}} \sum_{\mathcal{R} \subseteq \mathcal{P} \setminus \mathcal{Q}} \eta_{\mathcal{R}}\right) \right\rvert
  $$
  and deduces Eq. (18):
  $$
  \mathfrak{S} \le \sum_{\emptyset \neq \mathcal{Q} \subseteq \mathcal{P}} 2^{-\lvert \mathcal{Q} \rvert} \lvert \mathbb{E}_{\mathcal{P}}(\mu_{\mathcal{Q}}) \rvert
  $$
  from the pointwise estimate $\lvert \sum_{\mathcal{R} \subseteq \mathcal{P} \setminus \mathcal{Q}} \eta_{\mathcal{R}}(\mathbf{F}) \rvert \le 2^{s - \lvert \mathcal{Q} \rvert}$. Because $\mu_{\mathcal{Q}}(\mathbf{F})$ takes both positive and negative values, a pointwise upper bound on a nonnegative factor cannot in general be factored out of $\lvert \mathbb{E}_{\mathcal{P}}(\mu_{\mathcal{Q}} \cdot \cdots) \rvert$. Specifically, fix $\alpha = 2$, $\gamma = 1$, and $c = 1/8$ first (respecting Proposition 2.1's quantifier order). For any threshold $C > 0$, take two odd primes $\mathcal{P} = \{p_1, p_2\}$ with $p_1, p_2 \ge \max(C, 5)$, degree $n = 2$, $\omega(p) = 1$, $M = p_1 p_2$, and independent coefficients on $\mathbb{Z}$ where $\zeta_1$ is uniform on $(0, M] \cap \mathbb{Z}$ and $\zeta_0$ has law $(1 - M^{-1}) \cdot \mathrm{Unif}(0, M] + M^{-1} \cdot \sigma$, with $\sigma$ assigning CRT masses $(1, p_1 - 1, p_2 - 1, (p_1 - 1)(p_2 - 1)) / M$ to $(0, 0), (1, 0), (0, 1), (1, u_2) \in \mathbb{F}_{p_1} \times \mathbb{F}_{p_2}$ ($u_2$ a non-square in $\mathbb{F}_{p_2}^\times$). Then all three hypotheses `(2.1.1)`–`(2.1.3)` hold ($L^1$ Fourier norm $\le 1 + (M - 1)/M < 2 \le \alpha^{\gamma n}$), $\mathbb{E}_{\mathcal{P}}(\mu_{\mathcal{Q}}) = 0$ for every $\emptyset \neq \mathcal{Q} \subseteq \mathcal{P}$, whereas $\mathfrak{S} = \frac{(p_1 - 1)(p_2 - 1)}{2 p_1^3 p_2^3} > 0$.
* **Lean counterexample**: `Papers.arxiv_2404_13559.counterexample_prop_general_result_bd_S` in `Papers/arxiv_2404_13559/ErrataBdS.lean` (constructed on the infinite product space `(ℕ → ℤ, μ)` with independent coefficients).
* **Amended proof**: `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_fourier_and_sqDivisor` in `Papers/arxiv_2404_13559/GeneralMeasures.lean` bypasses Eq. (18) and proves the bound $\sum_{\emptyset \neq \mathcal{Q} \subseteq \mathcal{P}} 2^{-\lvert \mathcal{Q} \rvert} \prod_{p \in \mathcal{Q}} p^{-c n}$ directly by applying Parseval–Plancherel and Hölder's inequality to $\mathbb{E}_{\mathcal{P}}\!\left(\prod_{p \in \mathcal{Q}} \mu_p \prod_{p \in \mathcal{P} \setminus \mathcal{Q}} (1 + \eta_p)\right)$ using $0 \le 1 + \eta_p \le 2$ and Plancherel–$L^\infty$ interpolation on the complement primes $\mathcal{P} \setminus \mathcal{Q}$.

## Source & Attribution

- **Title**: *Full Galois groups of polynomials with slowly growing coefficients*
- **Author(s)**: Lior Bary-Soroker, Noam Goldgraber
- **Copyright**: Copyright © 2025 Lior Bary-Soroker, Noam Goldgraber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13559 (`arXiv:2404.13559v2`); DOI: https://doi.org/10.1112/blms.70008; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled lemma, proposition, and theorem in `main.tex` (`arXiv:2404.13559v2`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Section-to-Module Map

| Source section / statement (`arXiv:2404.13559v2`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| §1, Theorem 1.1 & §4.1, Theorem 4.1 | `Papers/arxiv_2404_13559/MainTheorems.lean` | `Papers.arxiv_2404_13559.prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox`, `Papers.arxiv_2404_13559.exists_prob_hasFullSymmetricGaloisGroup_of_uniformSymmetricBox`, `Papers.arxiv_2404_13559.prob_hasFullSymmetricGaloisGroup_of_isUniformIntIoc` |
| §1, Theorem 1.2 & §4.3 | `Papers/arxiv_2404_13559/UniformMeasures.lean` | `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc`, `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc_of_c`, `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_isUniformIntIoc_of_eps` |
| §2.1 (single-field Fourier analysis) | `PaperLib/NumberTheory/FunctionField/FourierAnalysis.lean` | `Polynomial.monicFourier`, `Polynomial.sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem`, `Polynomial.monicFourier_inversion`, `Polynomial.monicFourier_parseval` |
| §2.1 (Eqs. (2)–(4)) | `Papers/arxiv_2404_13559/MultiPrimeFourier.lean` | `Papers.arxiv_2404_13559.multiMonicFourier`, `Papers.arxiv_2404_13559.sum_multiMonicPolys_multiAddChar_shiftPoly_of_mem`, `Papers.arxiv_2404_13559.multiMonicFourier_inversion`, `Papers.arxiv_2404_13559.multiMonicFourier_parseval` |
| §2.2, Stickelberger–Swan (Eq. (7)) & §3.2 (Eq. (15)) | `PaperLib/NumberTheory/FunctionField/StickelbergerSwan.lean` | `Polynomial.Monic.quadraticChar_discr`, `Polynomial.indicator_isSquare_discr_eq`, `Polynomial.ite_not_squarefree_eq_neg_sum_monicPolysOfNatDegree_real` |
| §2.2, Theorem 2.2 | `PaperLib/NumberTheory/FunctionField/MoebiusExpSum.lean` | `Polynomial.moebiusFourier`, `Polynomial.porritt_bienvenuLe_moebius_exp_sum`, `Polynomial.norm_moebiusFourier_le_zmod`, `Polynomial.norm_moebiusFourier_zero_le`, `Polynomial.moebiusFourier_two_zero_eq_zero`, `Polynomial.not_porritt_bienvenuLe_at_degree_one` |
| §2.2, Propositions 2.1 & 2.3 & §§3.3–3.4 | `Papers/arxiv_2404_13559/GeneralMeasures.lean` | `Papers.arxiv_2404_13559.prob_isSquare_discr_le_of_fourier_and_sqDivisor`, `Papers.arxiv_2404_13559.abs_prob_isSquare_discr_sub_half_le_of_finiteField` |
| §3.1 (Eqs. (8)–(12)) | `Papers/arxiv_2404_13559/DyadicPrimes.lean` | `Papers.arxiv_2404_13559.primesInRealIoc`, `Papers.arxiv_2404_13559.sum_inv_primesInRealIoc_dyadic_le`, `Papers.arxiv_2404_13559.prod_one_add_inv_le_exp_of_dyadic`, `Papers.arxiv_2404_13559.tendsto_card_primesInRealIoc_dyadic`, `Papers.arxiv_2404_13559.tendsto_sum_log_primesInRealIoc_dyadic`, `Papers.arxiv_2404_13559.prod_one_add_rpow_sub_one_le` |
| §3.2 (Eqs. (13)–(15), Lemma 3.1, Proposition 3.2) & §3.3 (Eq. (16)) | `Papers/arxiv_2404_13559/SquarefreeIndicator.lean` | `Papers.arxiv_2404_13559.multiMoebius`, `Papers.arxiv_2404_13559.multiNonSqFreeInd`, `Papers.arxiv_2404_13559.measureReal_inter_moebius_eq_zero`, `Papers.arxiv_2404_13559.pushforwardExpect_multiNonSqFreeInd`, `Papers.arxiv_2404_13559.measureReal_isSquare_discr_le_pushforwardExpect` |
| §§3.3–3.4 (Eqs. (17)–(22)) | `Papers/arxiv_2404_13559/FourierHolderBounds.lean` | `Papers.arxiv_2404_13559.sum_pushforwardExpect_multiNonSqFreeInd_le_prod`, `Papers.arxiv_2404_13559.pushforwardExpect_multiMoebius_eq_subset_sum`, `Papers.arxiv_2404_13559.abs_pushforwardExpect_multiMoebius_le_holder`, `Papers.arxiv_2404_13559.fieldPushforwardExpect_isSquare_discr_eq`, `Papers.arxiv_2404_13559.abs_fieldPushforwardExpect_moebius_le_holder` |
| §4.1 algebraic Galois–discriminant bridges & box pillars | `PaperLib/FieldTheory/GaloisGroups/Alternating.lean`, `PaperLib/FieldTheory/Galois/RandomBox.lean` | `Polynomial.monicOfCoeffs`, `Polynomial.ContainsAlternatingGaloisGroup`, `Polynomial.hasFullSymmetricGaloisGroup_of_containsAlternating_of_not_isSquare_discr`, `PaperLib.Polynomial.gallagher_large_sieve_galois`, `PaperLib.Polynomial.bkk_containsAlternating_of_const_ne_zero`, `PaperLib.Polynomial.card_box_not_containsAlternatingGaloisGroup_le_bkk` |
| §4.1 box probability transfer & §4.2 (Eq. (23)) | `Papers/arxiv_2404_13559/UniformBoxGalois.lean` | `Papers.arxiv_2404_13559.IsUniformIntIoc`, `Papers.arxiv_2404_13559.IsUniformIntIoc.abs_measureReal_modEq_sub_inv_le`, `Papers.arxiv_2404_13559.measureReal_preimage_fin_eq_box_card`, `Papers.arxiv_2404_13559.measureReal_not_hasFullSymmetricGaloisGroup_le_gallagher`, `Papers.arxiv_2404_13559.measureReal_not_containsAlternatingGaloisGroup_le_bkk` |
| §4.2, Lemmas 4.2 & 4.3 | `Papers/arxiv_2404_13559/UniformPrelims.lean` | `Papers.arxiv_2404_13559.sum_norm_multiMonicFourier_le_of_isUniformIntIoc`, `Papers.arxiv_2404_13559.abs_nonSqFreeAlternatingSum_le_of_modEq_bound` |
| §4.3 (Eq. (24)) | `Papers/arxiv_2404_13559/UniformSection43.lean` | `Papers.arxiv_2404_13559.uniformPrimeSet`, `Papers.arxiv_2404_13559.uniformWeight`, `Papers.arxiv_2404_13559.section43_cond1_eventually`, `Papers.arxiv_2404_13559.section43_cond2_eventually`, `Papers.arxiv_2404_13559.section43_cond3_eventually`, `Papers.arxiv_2404_13559.section43_eq_bounddisc_rhs_eventually` |
| Discrepancy witnesses & domain checks | `Papers/arxiv_2404_13559/Errata.lean`, `Papers/arxiv_2404_13559/ErrataBdS.lean` | `Papers.arxiv_2404_13559.counterexample_*`, `Papers.arxiv_2404_13559.intended_domain_slow_growth_witness` |
