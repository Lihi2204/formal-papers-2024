# New Results on Sparse Representations in Unions of Orthonormal Bases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Tao Zhang and Gennian Ge
* **Source**: `arXiv:2401.15571v1`
* **Journal**: *Applied and Computational Harmonic Analysis* (2025), DOI: `10.1016/j.acha.2025.101786`
* **Umbrella module**: `Papers.arxiv_2401_15571` (`Papers/arxiv_2401_15571.lean`)

## Formalization Notes

None. Every definition, lemma, corollary, and theorem in Tao Zhang and Gennian Ge, *New results on sparse representations in unions of orthonormal bases* (`arXiv:2401.15571v1`, *Applied and Computational Harmonic Analysis*, DOI: `10.1016/j.acha.2025.101786`), holds as stated under the paper's standing assumptions and is formalized under standard Lean axioms.

## Source & Attribution

- **Title**: *New results on sparse representations in unions of orthonormal bases*
- **Author(s)**: Tao Zhang, Gennian Ge
- **Copyright**: Copyright © 2024 Tao Zhang, Gennian Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15571v1 (`arXiv:2401.15571v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, corollary, and theorem in `arXiv:2401.15571v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external megatheorems, or open-conjecture hypotheses are used, and no sections or cases of the paper are omitted.

For arbitrary positive integers $t$ and $r$ with $q = 2^r$, $m = t r$, and $n = 2 m = 2 t r$, the formalization constructs a unit-column dictionary $D$ in $\mathbb{R}^{q^{2t}}$ that is a union of $q + 1$ orthonormal bases with mutual coherence

\[
  \mu(D) = \frac{1}{q^t}
\]

and exact spark

\[
  \eta(D) = q^t + q^{t-1} = \left(1 + \frac{1}{q}\right) \frac{1}{\mu(D)},
\]

attaining the Gribonval–Nielsen spark lower bound for all $(n, d) = (q^{2t}, q + 1)$ and extending the $t \in \{1, 2\}$ construction of Shen, Yu, Shen, and Li (2022) to all positive integers $t$.

## Section-to-Module Mapping

| Paper section | Mathematical content | Lean module and key declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions 1.1–1.3, `(1)`–`(2)`) | Unit-column dictionaries, mutual coherence $\mu(D)$, spark $\eta(D)$, $\ell_0$ sparse-recovery uniqueness below $\eta(D)/2$, Donoho–Elad bound $\eta(D) \ge 1 + 1/\mu(D)$, Elad–Bruckstein bound $\eta(D) \ge 2/\mu(D)$, and Gribonval–Nielsen bound $\eta(D) \ge (1 + 1/q)/\mu(D)$ | `PaperLib.LinearAlgebra.Matrix.Spark` (`Matrix.spark`, `Matrix.mutualCoherence`, `Matrix.one_add_inv_mutualCoherence_le_spark_toNat`), `PaperLib.LinearAlgebra.Matrix.OrthonormalDictionary` (`Matrix.IsDictionary`, `Matrix.IsSparsestRepresentation`, `Matrix.IsOrthonormalBasisUnion`, `Matrix.isSparsestRepresentation_unique_of_lt_half_spark_toNat`, `Matrix.elad_bruckstein_spark_bound`, `Matrix.gribonval_nielsen_spark_bound`) |
| Section 1 (Problem 1, Theorem 1.4) | Existence of a $(q + 1)$-orthonormal-basis dictionary $D$ in $\mathbb{R}^{q^{2t}}$ ($q = 2^r$) with $\eta(D) = q^t + q^{t-1}$ and $\mu(D) = 1 / q^t$ attaining the Gribonval–Nielsen bound, plus concrete instantiation at $(t, r) = (3, 2)$ ($q = 4$, $\mathbb{R}^{4096}$, $5$ bases, $\eta = 80$, $\mu = 1/64$) | `Papers.arxiv_2401_15571.TraceDictionary` (`Papers.arxiv_2401_15571.exists_dictionary_orthonormalBasisUnion_spark_and_mutualCoherence`, `Papers.arxiv_2401_15571.exists_orthonormalBasisUnion_attaining_gribonval_nielsen`, `Papers.arxiv_2401_15571.zhangGeDict`, `Papers.arxiv_2401_15571.zhangGeFinDict`, `Papers.arxiv_2401_15571.isSparsestRepresentation_unique_zhangGeFinDict`, `Papers.arxiv_2401_15571.zhangGeFinDictThreeTwo`, `Papers.arxiv_2401_15571.isDictionary_and_spark_zhangGeFinDictThreeTwo`) |
| Section 2 (Lemmas 2.1–2.2, Corollary 2.3, Lemma 2.4) | Coherent Frobenius-fixed subfield tower $\mathbb{F}_{2^k} \subseteq \mathbb{F}_{2^n}$, explicit polynomial relative trace $\mathrm{Tr}_m^n$, additivity, $\mathbb{F}_{2^m}$-linearity, Frobenius invariance, uniform fiber size $2^{n-m}$, trace transitivity $\mathrm{Tr}_l^n = \mathrm{Tr}_l^m \circ \mathrm{Tr}_m^n$, balanced character sum $\sum_{x \in \mathbb{F}_{2^n}} (-1)^{\mathrm{Tr}_1^n(x)} = 0$, and quadratic solvability criterion $\mathrm{Tr}_1^n(b/a^2) = 0$ for $x^2 + a x + b = 0$ ($a \ne 0$) | `Papers.arxiv_2401_15571.FiniteFieldTrace` (`Papers.arxiv_2401_15571.binarySubfield`, `Papers.arxiv_2401_15571.binarySubfieldFinset`, `Papers.arxiv_2401_15571.relTraceSum`, `Papers.arxiv_2401_15571.relTraceSum_mem_binarySubfield`, `Papers.arxiv_2401_15571.relTraceSum_add`, `Papers.arxiv_2401_15571.relTraceSum_mul_of_mem`, `Papers.arxiv_2401_15571.relTraceSum_pow_two_pow`, `Papers.arxiv_2401_15571.card_filter_relTraceSum_eq`, `Papers.arxiv_2401_15571.relTraceSum_trans`, `Papers.arxiv_2401_15571.gf2Sign`, `Papers.arxiv_2401_15571.sum_gf2Sign_relTraceSum_one`, `Papers.arxiv_2401_15571.exists_sq_add_mul_add_eq_zero_iff`) |
| Section 3 (Polar factorization, Lemmas 3.1–3.6, Proof of Theorem 1.4) | Conjugation $\overline{a} = a^{2^m}$, unit circle $U = \{u \in \mathbb{F}_{2^{2m}} : u^{2^m+1} = 1\}$, unique polar factorization $a = u v$ on $\mathbb{F}_{2^{2m}}^\times$, trace orthonormal bases $B_a$, cross-basis inner products $|\langle B_{a_1,b_1}, B_{a_2,b_2} \rangle| = 1/2^m$ and $|\langle B_{a,b}, e_x \rangle| = 1/2^m$, joint trace-kernel counts ($2^{m-r}$ vs. $2^{m-r-1}$), explicit linear dependency over $S$, and $|S| = 2^{m-r}$ | `Papers.arxiv_2401_15571.FiniteFieldTrace` (`Papers.arxiv_2401_15571.gf2Conj`, `Papers.arxiv_2401_15571.gf2UnitCircle`, `Papers.arxiv_2401_15571.existsUnique_unitCircle_mul_subfield`, `Papers.arxiv_2401_15571.polarEquiv`), `Papers.arxiv_2401_15571.TraceDictionary` (`Papers.arxiv_2401_15571.traceBasisVec`, `Papers.arxiv_2401_15571.orthonormal_traceBasisVec_of_mem_subfield`, `Papers.arxiv_2401_15571.traceOrthonormalBasis`, `Papers.arxiv_2401_15571.abs_inner_traceBasisVec`, `Papers.arxiv_2401_15571.abs_inner_traceBasisVec_basisFun`, `Papers.arxiv_2401_15571.card_filter_binarySubfieldFinset_relTraceSum_one_mul_and_relTraceSum_eq_zero`, `Papers.arxiv_2401_15571.card_filter_relTraceSum_one_mul_and_relTraceSum_eq_zero`, `Papers.arxiv_2401_15571.traceNormSupportSet`, `Papers.arxiv_2401_15571.traceBasisVec_double_sum_sub_basisFun_sum_eq_zero_mul`, `Papers.arxiv_2401_15571.card_traceNormSupportSet`, `Papers.arxiv_2401_15571.mutualCoherence_zhangGeFinDict`, `Papers.arxiv_2401_15571.spark_zhangGeFinDict`) |
