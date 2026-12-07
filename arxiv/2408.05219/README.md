# LightPHE: Partially Homomorphic Encryption Schemes (`arXiv:2408.05219`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, decryption correctness proofs, homomorphic
properties (additive, multiplicative, XOR, scalar multiplication, and ciphertext regeneration),
and negative non-homomorphism results for all ten partially homomorphic encryption (PHE) schemes
presented in Section 2 (`sec:algorithms`) and Table 1 (`tab:algorithms`) of *LightPHE:
Integrating Partially Homomorphic Encryption into Python with Extensive Cloud Environment
Evaluations* (`arXiv:2408.05219`).

## Source & Attribution

- **Title**: *LightPHE: Integrating Partially Homomorphic Encryption into Python with Extensive Cloud Environment Evaluations*
- **Author(s)**: Sefik Ilkin Serengil, Alper Ozpinar
- **Copyright**: Copyright © 2024 Sefik Ilkin Serengil, Alper Ozpinar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05219 (`arXiv:2408.05219v1`); DOI: https://doi.org/10.3390/sym18050832
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical claims and algebraic derivations in Section 2 (`main.tex:129–1015`, Sections
2.1–2.10 and Table 1) are formalized with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), directly building on canonical upstream `Mathlib` and
`CslibFrontier` carriers (`WeierstrassCurve.Affine.Point`, `ZMod`,
`Cslib.Crypto.RSADesc`/`rsaEval`/`rsaInvert`/`rsaEval_mul`/`rsaInvert_rsaEval_mul`,
`Cslib.Crypto.Paillier`, and `Cslib.Crypto.GoldwasserMicali`).

Section 3 (`sec:software_architecture`, Python/UML class design) and Section 4
(`sec:implementation`, Python API listings and empirical laptop/cloud timing benchmarks in Tables
3–9 and Figures 2–5) are software-engineering and empirical benchmark sections outside the
mathematical formalization scope.

## Modules & Correspondence

All declarations live inside `namespace Papers.arxiv_2408_05219` and are re-exported by
`Papers/arxiv_2408_05219.lean`.

| Section (`main.tex`) | Module | Key Lean declarations |
| :--- | :--- | :--- |
| §2.1 RSA (`L162–210`, `eq:rsa_generic`–`eq:rsa_summary`) | `RSA.lean` | `rsaEncrypt`, `rsaDecrypt`, `rsa_mul_homomorphic`, `rsa_decrypt_encrypt`, `rsa_decrypt_mul_homomorphic`, `rsa_not_additively_homomorphic` |
| §2.2 ElGamal (`L214–267`, `eq:elgamal_generic`–`eq:elgamal_summary`) | `ElGamal.lean` | `ElGamalKey`, `elGamalEncrypt`, `elGamalDecrypt`, `elGamal_mul_homomorphic`, `elGamal_decrypt_encrypt`, `elGamal_decrypt_mul_homomorphic`, `elGamal_not_additively_homomorphic` |
| §2.3 Exponential ElGamal (`L271–385`, `eq:exponential_elgamal_generic`–`eq:exponential_elgamal_scalar_3`) | `ElGamal.lean` | `expElGamalEncrypt`, `expElGamalDecryptRaw`, `expElGamalDecrypt`, `expElGamal_add_homomorphic`, `expElGamal_decrypt_encrypt`, `expElGamal_regen_decryptRaw`, `expElGamal_regen_ne_iff`, `expElGamal_scalar_mul`, `expElGamal_not_multiplicatively_homomorphic` |
| §2.4 Elliptic Curve ElGamal (`L388–471`, `eq:ecelgamal_generic`–`eq:ecelgamal_scalar_3`) | `EllipticCurveElGamal.lean` | `ECElGamalKey`, `ecElGamalEncrypt`, `ecElGamalDecryptRaw`, `ecElGamalDecrypt`, `ecElGamal_add_homomorphic`, `ecElGamal_decrypt_encrypt`, `ecElGamal_scalar_mul`, `ecElGamal_not_multiplicatively_homomorphic` |
| §2.5 Paillier (`L474–565`, `eq:paillier_generic`–`eq:paillier_scalar_3`) | `PaillierDamgardJurik.lean` | `PaillierKey`, `paillierEncrypt`, `paillierDecryptGeneral`, `paillier_add_homomorphic`, `paillier_scalar_mul`, `paillier_decrypt_cslib_add_homomorphic`, `paillier_decrypt_general_encrypt`, `paillier_regen_ne_iff`, `paillier_not_multiplicatively_homomorphic` |
| §2.6 Damgård–Jurik (`L568–659`, `eq:damgard_generic`–`eq:damgard_scalar_3`) | `PaillierDamgardJurik.lean` | `DamgardJurikKey`, `damgardJurikEncrypt`, `damgardJurikEncrypt_one_eq_paillier`, `damgardJurikLog`, `damgardJurikDecrypt`, `damgardJurik_add_homomorphic`, `damgardJurik_scalar_mul`, `damgardJurik_decrypt_encrypt`, `damgardJurik_regen_ne_iff`, `damgardJurik_not_multiplicatively_homomorphic` |
| §2.7 Okamoto–Uchiyama (`L662–767`, `eq:okamoto_generic`–`eq:okamoto_scalar_3`) | `OkamotoUchiyama.lean` | `OkamotoUchiyamaKey`, `okamotoUchiyamaEncrypt`, `okamotoUchiyamaDecrypt`, `okamotoUchiyama_add_homomorphic`, `okamotoUchiyama_decrypt_encrypt`, `okamotoUchiyama_regen_ne_iff`, `okamotoUchiyama_scalar_mul`, `okamotoUchiyama_not_multiplicatively_homomorphic` |
| §2.8 Goldwasser–Micali (`L770–824`, `eq:goldwasser_generic`–`eq:goldwasser_summary`) | `GoldwasserMicali.lean` | `gmEncrypt`, `gmDecrypt`, `gmMulCiphertext`, `gm_mul_intermediate`, `gm_mul_homomorphic_repaired`, `gm_decrypt_xor_homomorphic`, `gm_summary_counterexample`, `gm_not_and_homomorphic` |
| §2.9 Benaloh (`L827–926`, `eq:benaloh_generic`–`eq:benaloh_scalar_3`) | `BenalohNaccacheStern.lean` | `BenalohKey`, `benalohPaperEncrypt`, `benalohPaper_add_homomorphic`, `benalohPaper_scalar_mul`, `benalohEncrypt`, `benalohDecrypt`, `benaloh_decrypt_encrypt`, `benaloh_decrypt_add_homomorphic`, `benaloh_not_multiplicatively_homomorphic` |
| §2.10 Naccache–Stern (`L929–1015`, `eq:naccache_generic`–`eq:naccache_scalar_3`) | `BenalohNaccacheStern.lean` | `NaccacheSternKey`, `naccacheSternPaperEncrypt`, `naccacheSternPaper_add_homomorphic`, `naccacheSternPaper_scalar_mul`, `naccacheSternEncrypt`, `naccacheSternDecryptFactor`, `naccacheSternDecrypt`, `naccacheStern_decrypt_encrypt`, `naccacheStern_not_multiplicatively_homomorphic` |

## Formalization Notes

During formalization of `arXiv:2408.05219` (`main.tex`), three
statement discrepancies and clarified hypotheses were identified and addressed with compiling
witnesses and sharp repairs under standard Lean axioms:

1. **Goldwasser–Micali ciphertext-product randomness (`eq:golwasser_m1_plus_m2_encrypted` and
   `eq:goldwasser_summary`, `main.tex:815,822`, `arXiv:2408.05219`)**:
   The paper writes $\varepsilon(b_1, r_1) \times \varepsilon(b_2, r_2) = \varepsilon(b_1 \oplus b_2, r_1 \times r_2)$.
   When $b_1 = b_2 = 1$, the product equals $(r_1 r_2)^2 x^2 = (r_1 r_2 x)^2 \pmod n$, whereas
   $\varepsilon(0, r_1 r_2) = (r_1 r_2)^2 \pmod n$, which differs whenever $x^2 \not\equiv 1 \pmod n$.
   - *Counterexample*: `Papers.arxiv_2408_05219.gm_summary_counterexample` exhibits the valid
     Goldwasser–Micali key $p = 3, q = 5, n = 15, x = 2$ with $b_1 = b_2 = \mathrm{true}$ and
     $r_1 = r_2 = 1$, where $4 \neq 1 \pmod{15}$.
   - *Sharp characterization and repair*: `gm_summary_true_true_eq_iff` proves that the literal
     ciphertext equality at $b_1 = b_2 = \mathrm{true}$ holds iff $x^2 \equiv 1 \pmod n$;
     `gm_mul_homomorphic_repaired` (via `Cslib.Crypto.GoldwasserMicali.mulCiphertextsNat_ciphertext`)
     gives the exact ciphertext identity with randomness $(x \text{ if } b_1 \wedge b_2 \text{ else } 1) \cdot r_1 r_2$,
     and `gm_decrypt_xor_homomorphic` proves exact XOR homomorphism under decryption.

2. **Non-triviality condition for ciphertext regeneration inequalities
   (`eq:exponential_elgamal_neutral_1` at `main.tex:351`, `eq:paillier_neutral_1` at `main.tex:535`,
   `eq:damgard_neutral_1` at `main.tex:629`, `eq:okamoto_neutral_1` at `main.tex:733`,
   `eq:benaloh_neutral_1` at `main.tex:892`, and `eq:naccache_neutral_1` at `main.tex:987`,
   `arXiv:2408.05219`)**:
   Each subsection states unconditionally that multiplying $\varepsilon(m_1, r_1)$ by
   $\varepsilon(0, r_2)$ yields a strictly different ciphertext. This fails whenever the blinding
   factor evaluates to $1$ in the ciphertext group (e.g., $r_2 = 0$ or $\mathrm{ord}(g) \mid r_2$
   in Exponential ElGamal, $r_2 \equiv 1 \pmod n$ in Paillier/Damgård–Jurik, or $r_2 = 0$ in
   Okamoto–Uchiyama/Benaloh/Naccache–Stern).
   - *Counterexamples*: `expElGamal_regen_counterexample`, `paillier_regen_counterexample`,
     `damgardJurik_regen_counterexample`, `okamotoUchiyama_regen_counterexample`,
     `benalohPaper_regen_counterexample`, and `naccacheSternPaper_regen_counterexample`.
   - *Sharp repairs*: `expElGamal_regen_ne_iff` (`expElGamal_regen_ne_iff_not_dvd`),
     `paillier_regen_ne_iff` (`paillier_regen_ne_iff_mod_modulus`), `damgardJurik_regen_ne_iff`,
     `okamotoUchiyama_regen_ne_iff`, `benalohPaper_regen_ne_iff` (`benaloh_regen_ne_iff`), and
     `naccacheSternPaper_regen_ne_iff` (`naccacheStern_regen_ne_iff`) prove exact necessary and
     sufficient conditions for strict ciphertext change, while the corresponding `*_regen_decrypt*`
     theorems establish unconditional preservation of decryption.

3. **Parameter-role swap in Benaloh and Naccache–Stern (Sections 2.9–2.10, `main.tex:834–1014`,
   `arXiv:2408.05219`)**:
   In the classical Benaloh (`y ^ m * u ^ r mod n`) and Naccache–Stern (`g ^ m * r ^ σ mod n`)
   cryptosystems, the block-size exponent ($r$, resp. $\sigma = \prod p_i$) is a fixed public
   parameter and the base ($u$, resp. $r$) is the per-encryption random unit, so ciphertext
   multiplication multiplies the random bases. The displayed equations in Sections 2.9–2.10
   instead hold the base fixed and vary the exponent (adding exponents $r_1 + r_2$, resp.
   $\sigma_1 + \sigma_2$, while `main.tex:939` refers in prose to random keys $r_1$ and $r_2$).
   - Both formulations are formalized in `BenalohNaccacheStern.lean`: the paper's literal
     fixed-base equations (`benalohPaper_*`, `naccacheSternPaper_*`), exact decryption conditions
     when the fixed base is itself an $r$-th / $\sigma$-th power (`benalohPaper_decrypt_of_pow`,
     `naccacheSternPaper_decrypt_of_pow`), counterexamples showing decryption failure for a
     non-power base (`benalohPaper_role_swap_counterexample`,
     `naccacheSternPaper_role_swap_counterexample`), and the canonical fixed-exponent schemes with
     full discrete-log / CRT decryption (`benaloh_*`, `naccacheStern_*`).
   - Additionally, `main.tex:759` in Section 2.7.2 contains an editorial prose reference to
     `eq:damgard_scalar_3` and "$r_1$ to the power of $k$", whereas the adjacent displayed equation
     `eq:okamoto_scalar_3` (`main.tex:763`) correctly writes $\varepsilon(m_1 \times k, r_1 \times k)$
     (formalized in `okamotoUchiyama_scalar_mul`).
