# Formalization of *"$q$-identities for parafermion theories"* (`arXiv:2403.03464v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Bouwknegt, Shane Chern, and Bolin Han,
*"$q$-identities for parafermion theories"* (`arXiv:2403.03464v2`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms and no
`sorry`s.

## Scope & Verification Summary

Every theorem, lemma, and analytic display in the compiled text of `arXiv:2403.03464v2` (Sections
2–5 and Appendices A–C) is formalized in `namespace Papers.arxiv_2403_03464` on canonical shared
carriers (`UpperHalfPlane`, `ModularForm.eta`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`,
`TauCeti.IntegralLattice.typeARootLattice`, `CartanMatrix.Realisation`, and
`AffineKacMoody.stringFunction`).

- **Section 2 (String functions for level-2 $\mathfrak{sl}_4$ parafermions)**: Rather than
  relying on computer-algebra verification up to $q^{100}$ via Sturm's bound, Theorem 1 is proved
  analytically on the concrete $A_3 \cong D_3$ root system (`CartanMatrix.A 3`) via the Weyl–Kac
  character equation, level-$(4, 2) \to (6, 12)$ affine theta-product reduction, closed-form
  Dedekind $\eta$-quotient evaluations of the level-12 theta constants, and Kac–Peterson
  string-function uniqueness (`AffineKacMoody.stringFunction`). All seven modular
  $S$-transformations from the proof of Theorem 1 are also proved directly both for the explicit
  $\eta$-quotients and for the affine string functions.
- **Section 3 (Universal chiral partition functions)**: Theorems 2, 3 (including the intermediate
  Kac–Peterson/Rogers–Ramanujan identities and degree-5 modular equation), and 4.
- **Section 4 (Scaled root lattices and $\mathbb{Z}_2$-orbifolds)**: Scaled $A_n/\sqrt{2}$
  lattice characters on `TauCeti.IntegralLattice.typeARootLattice n`, the $A_1/\sqrt{2}$ and
  $A_2/\sqrt{2}$ discriminant coset decompositions, Theorem 5, and Theorem 6 (the twisted
  $A_2/\sqrt{2}$ lattice character theorem of Section 4.2).
- **Section 5 ($q$-series transforms)**: Theorems 7, 8, and 9.
- **Appendices A, B, and C**: All eleven lemmas of Appendix A (Lemmas 10–20: Euler summations,
  Jacobi triple product, $q$-binomial theorem, seven 2-dissections of Euler products, cubic/sextic
  eta identities, Rogers–Ramanujan $G/H$ product identities, Slater's identities S15/S19/S44/S46,
  Sears–Hall ${}_3\phi_2$ transformation and its confluent limit, specialized $q$-Chu–Vandermonde
  and $q$-Gauss summations, and the bilateral double-sum representation), both lemmas of Appendix B
  (Lemmas 21–22: $S_M$, $T_M$, and $\widetilde{T}_M$), and all three Rogers–Ramanujan type theorems
  of Appendix C (Theorems 23, 24, and 25).
- **Formalization notes**: Three minor printed discrepancies in `arXiv:2403.03464v2` (one
  subscript typo in Section 2.4, Theorem 1, and two omitted factors of $2$ in Sections 4.1 and 4.2)
  are documented under [`## Formalization Notes`](#formalization-notes), each accompanied by a
  compiling counterexample and a proved corrected theorem.

## Formalization Notes

Three minor printed discrepancies were identified in `arXiv:2403.03464v2`. For each item, the
formalization includes both a compiling counterexample under standard Lean axioms showing that the
literal printed expression disagrees on the upper half-plane and a complete proof of the intended
statement:

1. **Subscript typo $b^{0101}_{0002}$ in Section 2.4, Theorem 1**
   (`main.tex`, lines 386 and 399, `arXiv:2403.03464v2`):
   The printed theorem states
   $$b^{0101}_{2000}(\tau) = b^{0101}_{0002}(\tau) = \frac{3\eta(6\tau)^3}{\eta(\tau)^2\eta(2\tau)},$$
   with a corresponding equality for $b^{0101}_{0002}(-1/\tau)$ in the proof's list of modular
   $S$-transformations. In the affine weight lattice of $(\widehat{\mathfrak{sl}}_4)_2$, the finite
   part of $(0,1,0,1)$ lies in the root lattice $Q = D_3$, whereas the finite part of $(0,0,0,2)$
   is $2\omega_3 \notin Q$ (congruence class $2 \bmod 4$, not $0 \bmod 4$). Hence
   $c^{0101}_{0002}(\tau) = 0$ and $b^{0101}_{0002}(\tau) = 0$ identically on $\mathbb{H}$, while
   $b^{0101}_{2000}(\tau) \neq 0$ everywhere on $\mathbb{H}$. Under the order-$2$ Dynkin diagram
   automorphism $\sigma^2(k_0, k_1, k_2, k_3) = (k_2, k_3, k_0, k_1)$ fixing $(0,1,0,1)$, the image
   of $(2,0,0,0)$ is $(0,0,2,0)$, giving $b^{0101}_{2000} = b^{0101}_{0020}$.
   - **Disproofs**: `Papers.arxiv_2403_03464.stringFunction_a3_0101_0002_eq_zero`,
     `Papers.arxiv_2403_03464.stringFunction_a3_0101_0002_ne_printed`,
     `Papers.arxiv_2403_03464.stringFunction_a3_0101_0002_ne_printed_I` ($\tau = i$),
     `Papers.arxiv_2403_03464.pf2Sl4Char_0101_0002_eq_zero`,
     `Papers.arxiv_2403_03464.pf2Sl4Char_0101_0002_ne_printed`,
     `Papers.arxiv_2403_03464.pf2Sl4Char_0101_0002_ne_printed_I` ($\tau = i$),
     `Papers.arxiv_2403_03464.pf2Sl4Char_0101_0002_S_transform_ne_printed`, and
     `Papers.arxiv_2403_03464.pf2Sl4Char_0101_0002_S_transform_ne_printed_I` ($\tau = \tau' = i$).
   - **Repaired theorems**: `Papers.arxiv_2403_03464.stringFunction_a3_0101_0020`,
     `Papers.arxiv_2403_03464.stringFunction_a3_0101_2000_eq_0020`,
     `Papers.arxiv_2403_03464.theorem_sl4strfun`, and
     `Papers.arxiv_2403_03464.pf2Sl4Char_0101_0020_S_transform`.

2. **Missing factor of $2$ in the $A_1/\sqrt{2}$ character $\chi_1$ in Section 4.1**
   (`main.tex`, line 638, `arXiv:2403.03464v2`):
   The unnumbered display prints $\chi_1(\tau) = \eta(\tau)^{-1} \sum_{n \in \mathbb{Z}}
   q^{\frac{1}{2}(n + 1/2)^2} = \eta(\tau)^{-2}\eta(2\tau)^2$. Pairing $n \ge 0$ with
   $-1 - n < 0$ in the bilateral sum yields $2 q^{1/8}\psi(q) = 2\eta(\tau)^{-2}\eta(2\tau)^2$,
   which disagrees with the unscaled expression for all $\tau \in \mathbb{H}$.
   - **Disproofs**: `Papers.arxiv_2403_03464.chiA1_1_ne_printed` and
     `Papers.arxiv_2403_03464.chiA1_1_ne_printed_I` ($\tau = i$).
   - **Repaired theorem**: `Papers.arxiv_2403_03464.chiA1_1_eq_two_mul_eta`.

3. **Missing factor of $2$ in Section 4.2, Theorem 6, eq. (4.4a)**
   (`main.tex`, line 695, `arXiv:2403.03464v2`):
   The printed statement writes $\chi_{\gamma_0}^T = b^{2000}_{2000} + b^{2000}_{0020} -
   b^{2000}_{0101}$, omitting a factor of $2$ on the last term; the paper's own proof immediately
   below (`main.tex`, lines 709–710) obtains the $\eta$-quotient identity with
   $-2 q E(q^4)^2 E(q^{12})^2 / (E(q^2)^3 E(q^6)) = -2 b^{2000}_{0101}(\tau)$, and since
   $b^{2000}_{0101}(\tau) \neq 0$ on $\mathbb{H}$, the printed formula disagrees on $\mathbb{H}$.
   - **Disproofs**: `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_ne_printed`,
     `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_ne_printed_I` ($\tau = i$),
     `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed`, and
     `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_pf2Sl4Char_ne_printed_I` ($\tau = i$).
   - **Repaired theorems**: `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted` and
     `Papers.arxiv_2403_03464.theorem_A2lat_twisted_unshifted_pf2Sl4Char`.

## Module Map

### Paper Modules (`Papers/arxiv_2403_03464/`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_03464.lean` | Umbrella re-exporting all modules below. |
| `Defs.lean` | Core $q$-series notation (`qPow`, `eulerE`, `ramanujanPhi`, `ramanujanPsi`, `rogersG`, `rogersH`), Dedekind $\eta$ bridge (`eta_eq_qPow_mul_eulerE`), UCPF quadratic forms (`matrixG2`/`G3`/`G4`), and explicit parafermionic character formulas. |
| `QSeriesPrereqs.lean` | Appendix A, Lemmas 10–12 and 18–20: Euler summations (A.3a)–(A.3b), Jacobi triple product (A.4), $q$-binomial theorem (A.5), specialized $q$-Chu–Vandermonde (A.11) and $q$-Gauss (A.12) sums, and bilateral double-sum representation (A.13). |
| `SearsHall.lean` | Appendix A, Lemma 17: Sears–Hall ${}_3\phi_2$ transformation (A.10) and its confluent limit used in Theorem 9. |
| `EtaDissections.lean` | Appendix A, Lemmas 13–14: all seven 2-dissections (A.6a)–(A.6g) and cubic/sextic Euler-product identities (A.7a)–(A.7b). |
| `QuinticIdentities.lean` | Appendix A, Lemma 15 and Section 3.3: Rogers–Ramanujan $G/H$ identities (A.8a)–(A.8b) and the degree-5 modular equation (3.8). |
| `SlaterIdentities.lean` | Appendix A, Lemma 16: Slater's identities (A.9a)–(A.9d) proved analytically via Bailey pairs. |
| `AuxiliarySeries.lean` | Appendix B, Lemma 21: auxiliary series $S_M$ (B.1a)–(B.1b) and closed forms for $S_{2M}$ and $S_{2M+1}$ (B.2)–(B.3). |
| `AuxiliarySeriesT.lean` | Appendix B, Lemma 22: auxiliary series $T_M$ and $\widetilde{T}_M$ (B.4)–(B.7) and their even/odd closed forms. |
| `Transforms.lean` | Section 5, Theorems 7 and 8. |
| `TransformsG4.lean` | Section 5, Theorem 9 and Appendix C, Theorem 25. |
| `UCPF.lean` | Section 3.2, Theorem 2; Section 3.3, Theorem 3; and Appendix C, Theorem 23. |
| `UCPFSl4.lean` | Section 3.4, Theorem 4 (both on `bSl4_*` and on `pf2Sl4Char`) and Appendix C, Theorem 24. |
| `ScaledRootLattice.lean` | Section 4.1 scaled root lattice characters $A_n/\sqrt{2}$ (including $A_1/\sqrt{2}$ repair and counterexample) and Section 4.2, Theorem 5. |
| `LatticeCharacters.lean` | Section 4.2 twisted $A_2/\sqrt{2}$ lattice orbifold characters, Theorem 6 (both on `bSl4_*` and on `pf2Sl4Char`), and counterexample/repair for eq. (4.4a). |
| `A3RootSystem.lean` | Concrete $A_3 \cong D_3$ `RootPairing` on $\mathbb{Q}^3$ via `CartanMatrix.A 3`, affine Kac–Moody invariants ($h^\vee = 4$, $\bar{\rho}$, $\omega_i$, $P_{\mathrm{wt}}$, $D_3$), level-2 integrable dominant weights, and the 24-element signed-permutation model of $W(D_3)$. |
| `A3ThetaReduction.lean` | Level-12 one-variable theta constants `theta12`/`theta12Sign`, 3D $D_3$ factorization, level-$(4, 2) \to (6, 12)$ Weyl–Kac denominator product decomposition, and $W(D_3) \ltimes 6 D_3$ alcove classification. |
| `A3ThetaKernels.lean` | Explicit evaluations of the five 24-term level-12 Weyl–Kac theta kernels (`a3ThetaKernel_2000`, `_0020`, `_0101`, `_1100`, `_0011`). |
| `Sl4Modular.lean` | Dedekind $\eta$-ratio $S$-transformations, cubic $\eta$-quotient relations, 3-dissections of $\phi(-q)$ and $\psi(q)$, and all seven modular $S$-transformations from the proof of Theorem 1. |
| `Sl4StringFunctions.lean` | Closed-form Dedekind $\eta$-quotient evaluations of `theta12 0..6`, quadratic theta identities, Section 2.4, Theorem 1 (`theorem_sl4strfun`), counterexample/repair for $b^{0101}_{0002}$, and modular $S$-transformations of `pf2Sl4Char`. |

### Shared Library Additions (`PaperLib/RepresentationTheory/AffineKacMoody/`)

Paper-independent untwisted affine Kac–Moody foundations added to `PaperLib/`:

- `PaperLib/RepresentationTheory/AffineKacMoody/Basic.lean`: affine weights, normalized root
  and affine bilinear forms, fundamental weights, dual Coxeter number, and Dynkin diagram actions.
- `PaperLib/RepresentationTheory/AffineKacMoody/Lattice.lean`: finite weight and long-root
  lattices, Weyl signs, integrable dominant weights $P_+^k$, and Kac–Peterson string exponents.
- `PaperLib/RepresentationTheory/AffineKacMoody/StringFunctions.lean`: affine lattice theta
  functions, Weyl–Kac alternating sums and denominator nonvanishing, linear independence of
  level-$k$ theta functions, `IsStringFunctionFamily`, and uniqueness of `stringFunction`.

## Source & Attribution

- **Title**: *q-Identities for parafermion theories*
- **Author(s)**: Peter Bouwknegt, Shane Chern, Bolin Han
- **Copyright**: Copyright © 2024 Peter Bouwknegt, Shane Chern, Bolin Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03464 (`arXiv:2403.03464v2`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
