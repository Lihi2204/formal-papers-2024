module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Sobolev spaces of
   vector-valued functions on compact groups", arXiv:2406.10191v3 (2024-06-14),
   https://arxiv.org/abs/2406.10191v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10191.Counterexamples
public import Papers.arxiv_2406_10191.Preliminaries
public import Papers.arxiv_2406_10191.SobolevEmbeddings
public import Papers.arxiv_2406_10191.SobolevSpace

/-!
# Sobolev Spaces of Vector-Valued Functions on Compact Groups

Formalization of Yaogan Mensah, *"Sobolev spaces of vector-valued functions on compact groups"*
(`arXiv:2406.10191v3`, 2024-06-14), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero additional axioms.

## Scope and faithful formulation

Every formalizable definition, lemma, and theorem of Section 2 and
Section 3 in `arXiv:2406.10191v3` is formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `Papers.arxiv_2406_10191.Preliminaries`: $SU(2)$ matrix characterization and
  non-commutativity; unitary dual $\widehat{G}$ and matrix coefficients $u_{i,j}^\sigma$;
  sesquilinear vector-valued Fourier transform $\widehat{f}$, $L^p$ uniqueness, finite inversion
  sum, and Hilbert-space $L^2$ Plancherel isometric equivalence and Fourier inversion series
  (`fourierPlancherelEquiv`, `norm_sq_fourierTransformLp`, `fourierSingleModeLp`,
  `hasSum_fourierSingleModeLp`, `tsum_fourierSingleModeLp`); weighted Schatten sequence spaces
  $\mathscr{S}_p(\widehat{G}, E)$ ($p \in [0, \infty]$) with completeness for $1 \le p \le \infty$;
  finite-dimensional $\ell^p$–$\ell^q$ comparisons.
* `Papers.arxiv_2406_10191.SobolevSpace`: weighted Sobolev spaces $H_\gamma^s(G, E)$, norm
  identities, isometric equivalence $H_\gamma^s(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$ and
  completeness (Theorem 3.1 when $E$ is a complex Hilbert space or under supercritical weight
  summability $\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$), order monotonicity
  $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ for $t > s$ (Theorem 3.2), and
  continuous embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ for complex Hilbert spaces $E$
  (Theorem 3.3).
* `Papers.arxiv_2406_10191.SobolevEmbeddings`: neighborhood continuity of matrix coefficients
  (Lemma 3.4), supercritical continuity and uniform $L^\infty$ supremum bounds (Lemmas 3.5–3.6,
  including `bddAbove_range_norm_sobolevContinuousRep`, `iSup_norm_sobolevContinuousRep_eq_norm`,
  `sSup_range_norm_sobolevContinuousRep_eq_norm`, `sSup_range_norm_sobolevContinuousRep_le`),
  embedding $H_\gamma^s(G, E) \hookrightarrow C(G, E)$ and $L^2(G, E)$ consequence for general
  Banach spaces (Theorem 3.7 and supercritical Banach Theorem 3.3), block $\ell^p$–$\ell^q$
  comparison (Lemma 3.8), subcritical estimates into $\mathscr{S}_\alpha(\widehat{G}, E)$ and
  $L^{\alpha'}(G, E)$ with $\alpha' = 2t/(t - s)$ (Theorem 3.9: `norm_toLp_subcritical_le_sobolev`,
  `sobolevToSubcriticalLpHilbert`, `norm_sobolevToSubcriticalLpHilbert_le`), and a joint
  non-abelian infinite-dimensional witness on $SU(2)$ and $\ell^2(\mathbb{N}, \mathbb{C})$
  (`su2_hilbert_sobolev_nonvacuous`).
* `Papers.arxiv_2406_10191.Counterexamples`: compiling counterexamples on $O(1)$ with
  $\ell^\infty_2(\mathbb{C})$ and on $\mathrm{Circle}$ with $\ell^1(\mathbb{N}, \mathbb{C})$
  demonstrating that Theorems 3.1, 3.3, and 3.9 do not hold in full generality for arbitrary
  complex Banach spaces $E$ without Hilbert/Fourier-type or supercritical-summability hypotheses.

## Source correspondence

* Section 2 (`main.tex:93-145`): `Papers.arxiv_2406_10191.Preliminaries`.
* Section 3, Theorems 3.1–3.3 (`main.tex:147-182`): `Papers.arxiv_2406_10191.SobolevSpace`.
* Section 3, Lemmas 3.4–3.8 and Theorems 3.7, 3.9 (`main.tex:184-299`):
  `Papers.arxiv_2406_10191.SobolevEmbeddings`.
* Section 3 Banach counterexamples: `Papers.arxiv_2406_10191.Counterexamples` and
  `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for three statement discrepancies in Section 3 of
`arXiv:2406.10191v3` concerning arbitrary complex Banach spaces $E$ vs. complex Hilbert spaces (or
supercritical weight summability), together with their compiling Lean counterexamples and repaired
theorems.
-/

public section

namespace Papers.arxiv_2406_10191

end Papers.arxiv_2406_10191
