# Bounds on MLDR Codes Over $\mathbb{Z}_{p^t}$ (`arXiv:2408.11107v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, theorems, corollaries, remarks, and worked
examples of Tim L. Alderson, *"Bounds on MLDR Codes Over $\mathbb{Z}_{p^t}$"* (`arXiv:2408.11107v3`).

## Formalization Notes

The notes below record five minor boundary-case hypothesis omissions in the compiled LaTeX source
`MLDR_Codes_v2.tex` (`arXiv:2408.11107v3`, Tim L. Alderson,
*"Bounds on MLDR Codes Over $\mathbb{Z}_{p^t}$"*). Each item affects only a degenerate or rank-one
boundary parameter value under the paper's standing conventions ($p$ prime, $t \ge 1$, $1 \le K \le n$);
for each, the Lean formalization includes both a verified counterexample to the unguarded statement
on canonical `LinearCode` carriers and the sharp amended theorem under standard Lean axioms.

---

### 1. Sporadic $(n, \lfloor\kappa\rfloor, p^t) = (2, 1, 5)$ Exception in the Alderson–Huntemann Bound

- **Source location**: Section 2.4, Theorem 5 (`MLDR_Codes_v2.tex` lines 262–271, citing Alderson
  and Huntemann, *J. Discrete Math.* 2013) and Corollary 6 (lines 275–280).
- **Statement note**: Theorem 5 states that for prime $p$ and $q = p^t > 3$, any code
  $\mathcal{C} \subseteq (\mathbb{Z}_{p^t})^n$ of $p^t$-type $\kappa < n$ satisfies
  $d_L(\mathcal{C}) \le M_L(q)(n - \lfloor\kappa\rfloor)$, and Corollary 6 deduces
  $\Phi(n, K, p^t) \le M_L(q)(n - \lfloor K / t \rfloor)$ for $p^t > 3$ and $n > K$. At
  $(n, K, p, t) = (2, 1, 5, 1)$, one has $p^t = 5 > 3$ and $n = 2 > 1 = K$, yet the linear
  $[2, 1]_5$ code $\mathcal{C} = \langle (1, 2) \rangle \le (\mathbb{Z}_5)^2$ has $p^t$-type
  $\kappa(\mathcal{C}) = 1 < 2$ and minimum Lee distance $d_L(\mathcal{C}) = 3 = \Phi(2, 1, 5)$,
  whereas $M_L(5)(2 - 1) = \lfloor 5 / 2 \rfloor \cdot 1 = 2$.
- **Counterexamples & amended theorems** (`Papers.arxiv_2408_11107.EstablishedBounds`):
  - Counterexamples: `alderson_huntemann_counterexample_two_one_five_one`,
    `alderson_huntemann_mldr_counterexample_two_one_five_one`.
  - Amended bounds (excluding only $(n, \lfloor\kappa\rfloor, p^t) = (2, 1, 5)$ /
    $(n, K, p^t) = (2, 1, 5)$): `leeMinDist_le_maxElemLeeWeight_mul_sub_floor_ptType`,
    `leeMinDist_linearCode_le_maxElemLeeWeight_mul_sub_floor_ptType`,
    `mldrMaxLeeMinDist_le_maxElemLeeWeight_mul_sub_div`.

---

### 2. Positive Free Rank ($k_1 \ge 1$) and $t \le K$ in the Chiang–Wolf / Prime-Power Average-Weight Bounds

- **Source location**: Section 2.4, Theorem 7 (`MLDR_Codes_v2.tex` lines 284–289, citing Chiang and
  Wolf, *Inform. and Control* 19 (1971), 159–173) and Corollary 10 (lines 311–316).
- **Statement note**: Chiang and Wolf originally proved $d_L(\mathcal{C}) \le \mu_q(n - k_1 + 1)$
  for free codes ($k_1 = K \ge 1$). When $t \ge 2$, a nonzero linear code of rank $K \ge 1$ over
  $\mathbb{Z}_{p^t}$ can have free rank $k_1 = 0$ (and $\lfloor K / t \rfloor = 0$ when
  $1 \le K < t$). At $(n, K, p, t) = (3, 1, 2, 2)$ over $\mathbb{Z}_4$, the linear code
  $\mathcal{C} = \langle (2, 2, 2) \rangle \le (\mathbb{Z}_4)^3$ has rank $K = 1$, free rank
  $k_1 = 0$, and $d_L(\mathcal{C}) = 6 = \Phi(3, 1, 2^2)$, exceeding
  $\mu_4(3 - 0 + 1) = \frac{4}{3} \cdot 4 = \frac{16}{3}$.
- **Counterexamples & amended theorems** (`Papers.arxiv_2408_11107.EstablishedBounds`):
  - Counterexamples: `chiang_wolf_counterexample_freeRank_zero`,
    `chiang_wolf_general_mldr_counterexample_lt`.
  - Amended bounds (requiring $1 \le k_1$ in Theorem 7 and $t \le K$ in Corollary 10):
    `chiang_wolf_bound`, `chiang_wolf_general_mldr_bound`.

---

### 3. Rank Lower Bound $k \ge 2$ in the $n > p + 1$ Branch of Corollary 16

- **Source location**: Section 3.1, Corollary 16 (`MLDR_Codes_v2.tex` lines 402–407).
- **Statement note**: Corollary 16 states that for prime $p$, if $n > p + 1$ and $k \le p$, or if
  $n > k + 1$ and $k \ge p$, then $\Phi(n, k, p) \le \lfloor \mu_p(n - k) \rfloor$. The first
  branch invokes Ball's prime-field MDS bound ($n \le p + 1$), which requires $2 \le k \le p$
  (at $k = 1$, 1-dimensional repetition codes are MDS for every length $n$; note that Theorem 27(B)
  explicitly includes $2 \le K \le p$). At $k = 1$, for
  $(p, n, k) = (2, 4, 1)$ and $(5, 8, 1)$, one has $n > p + 1$ and $k \le p$, while
  $\Phi(4, 1, 2) = 4 > 3 = \lfloor \mu_2(4 - 1) \rfloor$ and
  $\Phi(8, 1, 5) \ge 12 > 10 = \lfloor \mu_5(8 - 1) \rfloor$.
- **Counterexample & amended theorem** (`Papers.arxiv_2408_11107.PrimeBounds`):
  - Counterexample: `not_mldr_prime_not_mds_bound_at_rank_one`.
  - Amended bound (requiring $2 \le k$ in the first branch):
    `mldrMaxLeeMinDist_le_floor_of_not_mds_regime`.

---

### 4. Non-Degenerate Codimension ($n \ge k + 1$) in the Second Bullet of Remark 2

- **Source location**: Section 3.1, Remark 2 (second bullet, `MLDR_Codes_v2.tex` lines 485–486).
- **Statement note**: Remark 2 states that when $\mu_p(n - k + 1)$ is not an integer, the MDS
  bound $\lfloor \mu_p(n - k + 1)\frac{p - 1}{p} \rfloor + 1$ in Theorem 18 (part 1)
  subsumes the Chiang–Wolf / Byrne–Weger bound. In the equal-length case $n = k$ (permitted by
  Theorem 18 for $k \ge 2$) at $(p, n, k) = (5, 2, 2)$, one has
  $\mu_5(2 - 2 + 1) = 3 / 2 \notin \mathbb{Z}$, whereas
  $\lfloor \frac{3}{2} \cdot \frac{4}{5} \rfloor + 1 = 2 > \frac{3}{2} > 1 = \lfloor \frac{3}{2} \rfloor$.
- **Counterexample & amended theorems** (`Papers.arxiv_2408_11107.PrimeBounds`):
  - Counterexample: `not_prime_mds_bound_le_chiang_wolf_at_eq_length`.
  - Repaired comparisons (requiring $k + 1 \le n$ for subsumption, with strict improvement for
    $k + 5 \le n$): `prime_mds_bound_le_chiang_wolf_of_not_int`,
    `prime_mds_bound_lt_chiang_wolf_of_not_int`.

---

### 5. Rank Lower Bound $K \ge 2$ in Corollary 31 Over $\mathbb{Z}_{2^t}$

- **Source location**: Section 3.3, Corollary 31 (`MLDR_Codes_v2.tex` lines 716–721).
- **Statement note**: Corollary 31 states that if $n > K + 1$, then
  $\Phi(n, K, 2^t) \le 2^{t - 1}(n - K)$, deduced from Lemma 30.
  The first branch of Lemma 30 permits MDR codes of rank $K = 1$ at arbitrary length $n$ with
  $d_L(\mathcal{C}) \le n \cdot 2^{t - 1}$: for every $t \ge 1$ and $n > 2$, the scaled repetition
  code $\langle (2^{t - 1}, \dots, 2^{t - 1}) \rangle \le (\mathbb{Z}_{2^t})^n$ achieves
  $\Phi(n, 1, 2^t) = 2^{t - 1} n > 2^{t - 1}(n - 1)$ (in particular, $\Phi(3, 1, 2^2) = 6 > 4$).
- **Counterexamples & amended theorem** (`Papers.arxiv_2408_11107.PrimePowerBounds`):
  - Exact rank-one formula and counterexamples: `mldrMaxLeeMinDist_two_pow_rank_one`,
    `not_mldr_two_pow_bound_at_rank_one`, `not_mldr_two_pow_bound_three_one_two`.
  - Amended bound (requiring $2 \le K$ and $K + 1 < n$): `mldrMaxLeeMinDist_two_pow_le`.

## Source & Attribution

- **Title**: *Bounds on MLDR Codes Over $\mathbb{Z}_{p^t}$* (metadata title: *Bounds on MLDR Codes Over 𝕫 pt*)
- **Author(s)**: Tim L. Alderson (Department of Mathematics and Statistics, University of New Brunswick Saint John)
- **Copyright**: Copyright © 2025 Tim L. Alderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11107 (`arXiv:2408.11107v3`, compiled source `MLDR_Codes_v2.tex`); DOI: https://doi.org/10.1109/tit.2025.3579249; *IEEE Transactions on Information Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2408.11107.lean` and `Papers/arxiv-2408.11107/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every mathematical definition, lemma, theorem, corollary, analytical remark, optimal-regime table,
and worked code example in Sections 2 and 3 of `arXiv:2408.11107v3` (together with the prime-field
bound coincidence noted in Section 4) is formalized and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorem
axioms, and zero unproved conjecture hypotheses. In particular, the cited external coding-theory
results used in the paper — Bush's MDS bound (1952), Ball's prime-field MDS theorem via Segre's
Lemma of Tangents (2012), Wood's constant-Lee-weight divisibility theorem via nonvanishing of
even-character Dirichlet $L$-values $L(-1, \chi)$ (2002), and the Wyner–Graham (1968),
Shiromoto–Yoshida (2001), Chiang–Wolf (1971), Alderson–Huntemann (2013), and Byrne–Weger (2023)
Lee-distance bounds — are all proved unconditionally under standard Lean axioms. Section 4
(*Some Contextual Comparisons*) otherwise consists of numerical comparison plots and benchmark table
evaluations of the bounds proved in Sections 2.4, 3.1, and 3.2. Five minor boundary-case hypothesis
omissions in `arXiv:2408.11107v3` are documented with compiling counterexamples and adjusted formulations
in `## Formalization Notes`.

## Shared Upstream Foundations (`PaperLib` & `TauCeti`)

All declarations in `Papers.arxiv_2408_11107` are stated on shared coding-theory and group-theory
carriers:

- `TauCeti.LinearCode` and `Set.hammingMinDist` (`TauCeti.InformationTheory.Coding.Basic`,
  `TauCeti.InformationTheory.Coding.MinimumDistance.Basic`), `TauCeti.IsMDS`
  (`PaperLib.InformationTheory.Coding.SingletonBound`), and `AddCommGroup.pRank` /
  `AddCommGroup.ulmInvariant` (`PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm`).
- `PaperLib.InformationTheory.Coding.LeeMetric.Basic`: `ZMod.leeWeight`, `ZMod.maxElemLeeWeight`,
  `ZMod.avgNonzeroLeeWeight`, `InformationTheory.Coding.leeNorm`,
  `InformationTheory.Coding.leeDist`, `Set.leeMinDist`,
  `InformationTheory.Coding.mldrMaxLeeMinDist` ($\Phi(n, K, p^t)$), and
  `InformationTheory.Coding.IsMLDR`.
- `PaperLib.InformationTheory.Coding.LeeMetric.WoodDivisibility`: Wood's constant-Lee-weight
  multiplicity and $(p - 1) / 2$ divisibility theorems (`wood_constant_leeWeight`,
  `half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq`).
- `PaperLib.InformationTheory.Coding.PrimePowerCodes`: canonical $p^{t - 1}$ embedding
  `ZMod.primePowMulHom` and `InformationTheory.Coding.primePowWordEmbed`, code socle
  `TauCeti.LinearCode.socle` and $\mathbb{F}_p$-socle code `TauCeti.LinearCode.socleCode`, rank
  Singleton bound, and `TauCeti.LinearCode.IsMDR`.
- `PaperLib.InformationTheory.Coding.MDSBounds.Defect` &
  `PaperLib.InformationTheory.Coding.MDSBounds.Ball`: `InformationTheory.Coding.singletonDefect`,
  Singleton-defect length bounds, Bush's bound, binary MDS classification (`binary_mds_cases`), and
  Ball's prime-field MDS bound (`card_le_prime_add_one_of_isMDS`).

## Paper Module Map (`namespace Papers.arxiv_2408_11107`)

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2408.11107/Defs.lean` | Sections 2.1–2.3, Remark 1 | `IsAsMDS`, `IsAMDS`, `maxMDSLength`, Bush/Ball identities (`maxMDSLength_eq_add_one_of_card_le`, `maxMDSLength_prime_le`), Singleton-defect length bounds (`singletonDefect_length_bounds`), $p^t$-type `ptType` and `HasIntegralPtType`, `freeRank`, `IsFreeLinearCode`, Ulm decomposition (`exists_ulm_addEquiv_linearCode`), Remark 1 (`ptType_bounds_of_pRank`), Lemma 1 (`singleton_bound_prime_pow`), prime-field $\Phi(n, k, p)$ bridges (`mldrMaxLeeMinDist_one_eq_sSup_finrank`) |
| `Papers/arxiv-2408.11107/EstablishedBounds.lean` | Section 2.4, Section 4.1 | Wyner–Graham bounds (`wyner_graham_bound`, `wyner_graham_mldr_bound`), Shiromoto–Yoshida bounds (`shiromoto_yoshida_bound`, `shiromoto_yoshida_mldr_bound`), Chiang–Wolf & Alderson–Huntemann $p^t$-type bounds (`chiang_wolf_bound`, `chiang_wolf_prime_mldr_bound`, `chiang_wolf_integral_ptType_bound`, `chiang_wolf_general_mldr_bound`, `leeMinDist_le_maxElemLeeWeight_mul_sub_floor_ptType`, `mldrMaxLeeMinDist_le_maxElemLeeWeight_mul_sub_div`), Byrne–Weger & Bariffi–Weger bounds (`byrne_weger_bound`, `bariffi_weger_bound`), prime-field coincidence (`prime_established_mldr_bounds_coincide`) |
| `Papers/arxiv-2408.11107/PrimeBounds.lean` | Section 3.1 (lines 346–536) | MDS & Singleton-defect Lee criteria (`isMDS_of_floor_lt_leeMinDist`, `singletonDefect_le_of_floor_lt_leeMinDist`), $\mathrm{A}^s\mathrm{MDS}$ bound (`IsAsMDS.leeMinDist_le_floor`), $I_k$ and $[I_k \mid \mathbf{1}]$ MDS examples (`top_code_prime_params`, `identityAllOnesGen_code_params`, `mldrMaxLeeMinDist_succ_two_and_three`), non-MDS & defect floor bounds (`mldrMaxLeeMinDist_le_floor_of_not_mds_regime`, `mldrMaxLeeMinDist_le_defect_floor_bound`), Theorem 18 (`leeMinDist_le_prime_mds_bound`, `main_theorem_prime_bound`), Remark 2 comparisons, Table 1 (`table_one_optimal_prime_bounds`), $[5, 2, 4]_5$ MLDR code (`example525_code_properties`) |
| `Papers/arxiv-2408.11107/PhiProperties.lean` | Section 3.1 (lines 538–602) | Interval pigeonhole lemma (`exists_mem_union_abs_sub_le_div`), six elementary properties of $\Phi(n, k, p)$ (`mldrMaxLeeMinDist_prime_properties`), Wood divisibility & integrality gap (`half_sub_one_dvd_of_leeMinDist_eq_mul_avg`, `leeMinDist_le_hammingMinDist_mul_avg_sub_one`), short-code strict inequality (`mldrMaxLeeMinDist_lt_avgNonzeroLeeWeight_mul`) |
| `Papers/arxiv-2408.11107/PrimePowerBounds.lean` | Sections 3.2–3.3 | Socle scaling $\Phi(n, K, p^t) \le p^{t - 1}\Phi(n, K, p)$ (`mldrMaxLeeMinDist_le_pow_sub_one_mul_one`), $p^{t - 1}I_K$ and $p^{t - 1}G_1$ examples (`primePowScalarIdentityGen_code_params`, `primePowIdentityAllOnesGen_code_params`), four-part main prime-power theorem (`main_theorem_prime_power_bounds`), regime comparisons & $t = 2$ MLDR witness (`example5225_mldr_witness`), MDR/socle-MDS criteria (`isMDR_iff_isMDS_socleCode_paper`, `isMDR_of_pow_mul_avgNonzeroLeeWeight_lt_leeMinDist`), $\mathbb{Z}_{2^t}$ MDR classification & MLDR bound (`mdr_two_pow_cases`, `mldrMaxLeeMinDist_two_pow_le`, `mldrMaxLeeMinDist_two_pow_rank_one`) |
| `Papers/arxiv-2408.11107.lean` | All sections | Top-level umbrella module exporting `Papers.arxiv_2408_11107` |
