# On Kepler's Geometric Approach to Consonances (`arXiv:2409.04119v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Urs Frauenfelder, *On Kepler's geometric approach to consonances* (`arXiv:2409.04119v1`). Every mathematical definition, lemma, corollary, theorem, proof argument, and worked example in the paper is formalized inside `namespace Papers.arxiv_2409_04119` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conditional hypotheses.

## Formalization Notes

Source: Urs Frauenfelder, *On Kepler's geometric approach to consonances*, `arXiv:2409.04119v1` (`main.tex`).

1. **Direction of inclusion between Euclidean and Gaussian consonants (`main.tex`, Section 2, line 273)**.
   Immediately following the definitions of Euclidean consonant ($\mathfrak{K}_2(\sigma) \in \mathfrak{E}^{\mathfrak{h}(\sigma)+1}$) and Gaussian consonant ($\mathfrak{K}_2(\sigma) \in \mathfrak{G}^{\mathfrak{h}(\sigma)+1}$), line 273 writes:
   > *"Since $\mathfrak{E} \subset \mathfrak{G}$ every Gaussian consonant is as well a Euclidean consonant."*

   Because $\mathfrak{E} \subset \mathfrak{G}$, membership of every entry of $\mathfrak{K}_2(\sigma)$ in $\mathfrak{E}$ implies membership in $\mathfrak{G}$, so the intended implication runs in the opposite direction: every Euclidean consonant is a Gaussian consonant (`Papers.arxiv_2409_04119.IsEuclideanConsonant.isGaussianConsonant` and `Papers.arxiv_2409_04119.euclideanConsonants_subset_gaussianConsonants`). As shown later in the same section (`main.tex`, lines 339–348), the musical intervals $[16/17]$, $[256/257]$, $[65536/65537]$, and $[12/17]$ are Gaussian consonants that are not Euclidean consonants (`Papers.arxiv_2409_04119.exists_isGaussianConsonant_and_not_isEuclideanConsonant`, `Papers.arxiv_2409_04119.not_forall_isGaussianConsonant_imp_isEuclideanConsonant`, and `Papers.arxiv_2409_04119.euclideanConsonants_ssubset_gaussianConsonants`, witnessed explicitly by `sixteenSeventeenths` $= [16/17]$ in `Papers/arxiv_2409_04119/Consonances.lean`).

## Source & Attribution

- **Title**: *On Kepler's geometric approach to consonances*
- **Author(s)**: Urs Frauenfelder
- **Copyright**: Copyright © 2024 Urs Frauenfelder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04119 (`arXiv:2409.04119v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in Section 2 (*Euclidean and Gaussian consonances*, `main.tex` lines 56–349; Section 1 is historical introduction) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Group of musical intervals & canonical representatives (`MusicalIntervals.lean`)**:
  - Positive rationals $\mathbb{Q}_+ = \{q \in \mathbb{Q} : 0 < q\}$ (`PosRat`), octave equivalence $q_1 \sim q_2 \iff \exists n \in \mathbb{Z},\, q_1 = 2^n q_2$ (`octaveRel`, `equivalence_octaveRel`), and the quotient abelian group $\mathfrak{S} = \mathbb{Q}_+ / \langle 2 \rangle$ (`MusicalInterval`) with identity $\mathfrak{o} = [1] = [1/2]$ (`octave`, `octave_eq_mkInterval_one`, `octave_eq_mkInterval_half`).
  - Unique reduced fraction representative $m_\sigma / n_\sigma \in [1/2, 1)$ with $\gcd(n_\sigma, m_\sigma) = 1$ (`IsCanonicalRep`, `existsUnique_canonicalRep`) and induced numerator/denominator maps $\mathcal{M}, \mathcal{N} : \mathfrak{S} \to \mathbb{N}$ (`intervalNum`, `intervalDen`).
- **Kepler map, denominator monotonicity, height & Kepler sequences (`KeplerMap.lean`)**:
  - Kepler map $K(\sigma) = [(n_\sigma - m_\sigma) / m_\sigma]$ (`keplerRatio`, `kepler`, `keplerRatio_pos`, `keplerRatio_le_one`).
  - **Lemma 2.1**: $(\mathcal{N} \circ K)(\sigma) \le \mathcal{N}(\sigma)$, with equality if and only if $\sigma = \mathfrak{o}$ (`intervalDen_comp_kepler`), via the explicit canonical fraction formula for $K(\sigma)$ (`intervalDen_and_intervalNum_kepler_of_ne_octave`, `exists_two_pow_mul_intervalDen_kepler_eq_intervalNum`).
  - **Corollary 2.2**: finite termination $\exists \ell > 0,\, K^\ell(\sigma) = \mathfrak{o}$ (`exists_pos_iterate_kepler_eq_octave`).
  - **Definition 2.3**: height $\mathfrak{h}(\sigma) = \min\{\ell \in \mathbb{N}_0 : K^\ell(\sigma) = \mathfrak{o}\}$ (`height`, `height_eq_iff`, `height_eq_sInf`, `height_eq_zero_iff`), first and second Kepler sequences $\mathfrak{K}_1(\sigma), \mathfrak{K}_2(\sigma)$ (`firstKeplerSeq`, `secondKeplerSeq`), and worked sequences for $[5/8]$, $[5/6]$, and $[3/4]$.
- **Gauss–Wantzel and Euclidean Gauss–Wantzel numbers (`GaussWantzel.lean`)**:
  - Fermat primes via `Nat.IsFermatPrime` and `Nat.fermatNumber`, including the five known Fermat primes $F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537$ (`isFermatPrime_iff_exists_fermatNumber`, `known_five_fermatPrimes`).
  - **Definitions 2.4 & 2.5**: Gauss–Wantzel numbers $\mathfrak{G}$ (`IsGaussWantzelNumber`, `gaussWantzelNumbers`) and Euclidean Gauss–Wantzel numbers $\mathfrak{E}$ (`IsEuclideanGaussWantzelNumber`, `euclideanGaussWantzelNumbers`), strict inclusion $\mathfrak{E} \subset \mathfrak{G}$ (`euclideanGaussWantzelNumbers_ssubset_gaussWantzelNumbers`), odd classification $\{3, 5, 15\}$ (`odd_isEuclideanGaussWantzelNumber_iff`), the eleven Euclidean Gauss–Wantzel numbers up to $20$ (`first_eleven_euclideanGaussWantzelNumbers`), and $17$ as the smallest non-Euclidean Gauss–Wantzel number (`smallest_non_euclidean_gaussWantzelNumber`).
- **Euclidean and Gaussian consonances (`Consonances.lean`)**:
  - **Definitions 2.6 & 2.7**: Euclidean and Gaussian consonant intervals (`IsEuclideanConsonant`, `euclideanConsonants`, `IsGaussianConsonant`, `gaussianConsonants`), strict inclusion (`IsEuclideanConsonant.isGaussianConsonant`, `euclideanConsonants_ssubset_gaussianConsonants`; see `## Formalization Notes` for a reversed prose phrasing on `main.tex` line 273), and invariance along $\mathfrak{K}_1(\sigma)$ (`IsEuclideanConsonant.of_mem_firstKeplerSeq`, `IsGaussianConsonant.of_mem_firstKeplerSeq`).
  - **Theorem 2.8**: there are precisely seven Euclidean consonants, namely $\{[5/6], [4/5], [3/4], [2/3], [5/8], [3/5], [1/2]\}$ (`isEuclideanConsonant_iff`, `euclideanConsonants_eq`, `ncard_euclideanConsonants`), including the exclusion of $[8/15]$ and $[15/16]$ (`intervalDen_kepler_sq_eightFifteenths`, `not_isEuclideanConsonant_eightFifteenths`, `not_isEuclideanConsonant_fifteenSixteenths`).
  - **Lemma 2.9** and examples: for every Fermat prime $F$, $[(F - 1)/F]$ is a Gaussian consonant (`isGaussianConsonant_fermatPrimeInterval`, `isGaussianConsonant_mkInterval_fermatPrime`), yielding the non-Euclidean Gaussian consonants $[16/17]$, $[256/257]$, $[65536/65537]$, together with $[12/17]$ (`isGaussianConsonant_twelveSeventeenths`, `not_isEuclideanConsonant_twelveSeventeenths`).

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2409_04119.lean` | Umbrella module re-exporting all modules of the formalization |
| `Papers/arxiv_2409_04119/MusicalIntervals.lean` | Positive rationals $\mathbb{Q}_+$, octave equivalence, musical interval group $\mathfrak{S}$, and canonical reduced representatives $(m_\sigma, n_\sigma)$ |
| `Papers/arxiv_2409_04119/KeplerMap.lean` | Kepler map $K$, denominator monotonicity (Lemma 2.1), termination (Corollary 2.2), height $\mathfrak{h}$, and Kepler sequences $\mathfrak{K}_1, \mathfrak{K}_2$ |
| `Papers/arxiv_2409_04119/GaussWantzel.lean` | Fermat primes $F_0, \dots, F_4$, Gauss–Wantzel numbers $\mathfrak{G}$, and Euclidean Gauss–Wantzel numbers $\mathfrak{E}$ |
| `Papers/arxiv_2409_04119/Consonances.lean` | Euclidean and Gaussian consonances, classification of the seven Euclidean consonants (Theorem 2.8), Fermat-prime Gaussian consonants (Lemma 2.9), and non-Euclidean examples |
| `## Formalization Notes` | Formalization note on the inclusion sentence on `main.tex` line 273 |
