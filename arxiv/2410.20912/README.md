# An RSA Cryptosystem over a Halidon Group Ring of a Dihedral Group (`arXiv:2410.20912`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An RSA Cryptosystem over a Halidon Group Ring of a Dihedral Group*
- **Author(s)**: A. Telveenus
- **Copyright**: Copyright © 2024 A. Telveenus (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20912 (`arXiv:2410.20912v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algebraic theory and two-stage cryptosystem of A. Telveenus,
*An RSA Cryptosystem over a Halidon Group Ring of a Dihedral Group* (`arXiv:2410.20912`),
in Lean 4 (`v4.36.0`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Every compiled mathematical definition, theorem, proposition, remark, and both
stages of the worked cryptographic example (including the full 100-component plaintext/ciphertext
inversion in `(ZMod 105851) D_50`) from `main.tex` are formalized in `namespace Papers.arxiv_2410_20912`
over canonical `Mathlib` carriers (`MonoidAlgebra`, `DihedralGroup`, `Matrix.circulant`, `ZMod`,
`IsPrimitiveRoot`, `Nat.totient`).

## Modules and Main Results

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1 (`L65-L71`): halidon primitive root & halidon ring | `IsHalidonPrimitiveRoot`, `IsHalidonRing`, `isHalidonRing_int_one`, `isPrimitiveRoot_and_not_halidon_zmod15` | `Defs.lean` |
| Section 2 (`L74-L81`, eq. (1)): dihedral group `D_m` & `R D_m` | `dihedralGenA`, `dihedralGenB`, `rotCoeff`, `refCoeff`, `ofDihedralCoeffs`, `ofDihedralCoeffs_rotCoeff_refCoeff` | `Defs.lean` |
| Theorem 1 (`L82-L93`): `R D_m ≅ V` and `U(R D_m) ≅ U(V)` | `dihedralMatrixSubalgebra`, `theorem1_algebraEquiv`, `theorem1_unitsEquiv`, `dihedralMatrix_antiEquiv`, `dihedralMatrix_not_mulHom_three` | `MatrixRep.lean` |
| Theorem 2 (, `L94-L110`, eqs. (2)–(3)): inverse formula in `R D_m` | `halidonDihedralInv`, `theorem2_rd5`, `theorem2_rd5_explicit`, `halidonDihedralInv_involutive` | `HalidonInverse.lean` |
| Theorem 3 (, `L111-L121`): Fourier symmetries & reduced `l_i, s_i` | `theorem3_lambda_neg`, `theorem3_gamma_neg`, `theorem3_lCoeff`, `theorem3_sCoeff`, `theorem3_rd6` | `HalidonInverse.lean` |
| Remark 1 (`L313-L315`): invertibility criterion | `isUnit_iff_forall_isUnit_blockDet` | `HalidonInverse.lean` |
| Proposition 4 (, `L286-L289`): RSA modular exponentiation | `proposition4_counterexample`, `proposition4_not_all_of_not_squarefree`, `proposition4_rd8_squarefree`, `proposition4_rd8_coprime`, `proposition4_rd8_prime_mul` | `Cryptosystem.lean` |
| Section 3 (`L291`, `L365`): halidon structure & `φ(m)^2` root count of `ZMod (p₁ * p₂)` | `isHalidonPrimitiveRoot_zmod_mul_iff`, `isHalidonRing_zmod_mul_iff`, `isHalidonRing_zmod_mul_max_index`, `card_halidonPrimitiveRoots_zmod_mul` | `Cryptosystem.lean` |
| Section 3 (`L317-L356`): two-stage RSA-Dihedral cryptosystem | `rsaEncrypt`, `rsaDecrypt`, `stage1_decrypt_encrypt`, `twoStageCryptosystem_roundtrip` | `Cryptosystem.lean` |
| Example 1 (`L357-L461`) & non-abelian witness | `example1_stage1`, `example1Plaintext`, `example1Ciphertext`, `example1_stage2`, `nonabelian_cryptosystem_witness` | `Cryptosystem.lean` |

All declarations are re-exported by `Papers/arxiv_2410_20912.lean`.

## Formalization Notes

1. **Theorem 1 (`main.tex:82-93`, `arXiv:2410.20912`) — algebra isomorphism vs. anti-isomorphism:**
   The algebra isomorphism $R D_m \cong V$ onto the $2m \times 2m$ block-circulant matrix
   subalgebra $V \le \mathrm{Mat}_{2m}(R)$ and the resulting unit-group isomorphism
   $U(R D_m) \cong U(V)$ (correcting the minor subscript typo `$U(RD_{2m})$` at `main.tex:84`)
   hold as stated (`Papers.arxiv_2410_20912.theorem1_algebraEquiv`,
   `Papers.arxiv_2410_20912.theorem1_unitsEquiv`). For the specific matrix $A_u$ displayed at
   `main.tex:87-92` (with row-circulant blocks matching the Fourier formulas of lines 104–108),
   matrix multiplication reverses order: $A_{uv} = A_v A_u$
   (`Papers.arxiv_2410_20912.dihedralMatrix_mul`). Thus $u \mapsto A_u$ is an $R$-algebra
   anti-isomorphism $(R D_m)^{\mathrm{op}} \xrightarrow{\sim} V$
   (`Papers.arxiv_2410_20912.dihedralMatrix_antiEquiv`) rather than a direct algebra
   homomorphism for $m \ge 3$; this is witnessed over $\mathbb{Z}$ for $m = 3$ by
   `Papers.arxiv_2410_20912.dihedralMatrix_not_mulHom_three`. Composing with the group-inversion
   involution $g \mapsto g^{-1}$ yields the transpose map $u \mapsto A_u^{\mathsf{T}} = A_{\iota(u)}$,
   which is a direct $R$-algebra isomorphism onto the same subalgebra $V$. Because an
   anti-isomorphism preserves units and inverses ($A_{u^{-1}} = A_u^{-1}$), all formulas in
   Theorems 2 and 3 hold verbatim.

2. **Proposition 4 (, `main.tex:286-289`, `arXiv:2410.20912`) — squarefree/coprime hypothesis:**
   The source states Proposition 4 for a general prime-power factorization
   $n = p_1^{e_1} p_2^{e_2} \cdots p_k^{e_k}$ and asserts $x^{ed} \equiv x \pmod n$ for all
   integers $x$ whenever $ed \equiv 1 \pmod{\phi(n)}$. When $n$ is not squarefree and $ed \ge 2$,
   this congruence fails for integers $x$ sharing a prime factor with $n$. Concretely, for
   $n = 4 = 2^2$, $e = 3$, $d = 3$, and $x = 2$, both $\gcd(3, \phi(4)) = 1$ and
   $3 \cdot 3 \equiv 1 \pmod{\phi(4)}$ hold while $2^9 \not\equiv 2 \pmod 4$
   (`Papers.arxiv_2410_20912.proposition4_counterexample`); more generally, every positive
   non-squarefree $n$ admits a counterexample whenever $ed \ge 2$
   (`Papers.arxiv_2410_20912.proposition4_not_all_of_not_squarefree`). We prove both sharp
   repairs: for all $x \in \mathbb{Z}$ under `Squarefree n` and $0 < ed$
   (`Papers.arxiv_2410_20912.proposition4_rd8_squarefree`, specializing to $n = p_1 p_2$ for
   distinct primes $p_1 \ne p_2$ in `Papers.arxiv_2410_20912.proposition4_rd8_prime_mul`, which
   is the exact case used in Stage 1 of Section 3), and for arbitrary $n \in \mathbb{N}$ under
   $\gcd(x, n) = 1$ and $0 < ed$ (`Papers.arxiv_2410_20912.proposition4_rd8_coprime`).
