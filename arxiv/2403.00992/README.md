# Introducing a Novel Quantum-Resistant Secret Key Establishment Method (`arXiv:2403.00992v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
key establishment protocol, key-size analysis, discrete-logarithm security analysis, and Perfect
Forward Secrecy (PFS) key-renewal properties from Luis Adrián Lizama-Pérez, *Introducing a Novel
Quantum-Resistant Secret Key Establishment Method* (`arXiv:2403.00992v2`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing the compiled
source `SECRET.tex` (lines 82–681) of Luis Adrián Lizama-Pérez,
*Introducing a Novel Quantum-Resistant Secret Key Establishment Method* (`arXiv:2403.00992v2`).
Each item includes the exact compiled source location, a factual mathematical explanation, a
compiling Lean 4 counterexample on the paper's canonical algebraic carriers, and the sharp
amended theorem proved under standard Lean axioms.

---

### 1. Channel Analysis: Variable Counting and Linear Elimination (Equation (7))

- **Source location**: `SECRET.tex`, Section 2.1.2
  ("Channel Analysis", Equation (7), lines 427–445) and Section 2.1 conclusion (line 466) of
  `arXiv:2403.00992v2`.
- **Source claim**: The text writes the six-equation system
  $$\begin{aligned}
  x_a + z_a &= c_1, & y_a + z_a &= c_2, \\
  x_b + z_b &= c_3, & y_b + z_b &= c_4, \\
  w_a x_a x_b + w_a y_a y_b + z_b &= c_5, &
  w_b x_a x_b + w_b y_a y_b + z_a &= c_6
  \end{aligned}$$
  in $\mathbb{Z}_{p-1}$, describes it as "a system of 6 equations ... involving 8 variables:
  $x_a, y_a, z_a, w_a, x_b, y_b, z_b, w_b$", and concludes (line 466) that even with a quantum
  computer capable of solving discrete logarithms, Eve cannot derive Alice's private key.
- **Note**: In $\mathbb{Z}_{p-1}$, $w_a = (x_a + y_a)^{-1}$ and $w_b = (x_b + y_b)^{-1}$ are
  not independent free variables; they are algebraically determined by $(x_a, y_a)$ and
  $(x_b, y_b)$. Substituting $x_a = c_1 - z_a$, $y_a = c_2 - z_a$, $x_b = c_3 - z_b$,
  $y_b = c_4 - z_b$ and multiplying the fifth equation by $x_a + y_a = c_1 + c_2 - 2 z_a$ cancels
  all quadratic $z_a z_b$ and linear $z_b$ terms via
  $$(x_a x_b + y_a y_b) + z_b (x_a + y_a) = x_a c_3 + y_a c_4 = (c_1 c_3 + c_2 c_4) - (c_3 + c_4) z_a,$$
  reducing the system to the decoupled linear congruences
  $$(2 c_5 - c_3 - c_4) z_a \equiv c_5 (c_1 + c_2) - (c_1 c_3 + c_2 c_4) \pmod{p - 1},$$
  $$(2 c_6 - c_1 - c_2) z_b \equiv c_6 (c_3 + c_4) - (c_1 c_3 + c_2 c_4) \pmod{p - 1}.$$
  Whenever $2 c_5 - c_3 - c_4$ and $2 c_6 - c_1 - c_2$ are invertible in $\mathbb{Z}_{p-1}$,
  $(z_a, x_a, y_a, w_a)$ and $(z_b, x_b, y_b, w_b)$ are uniquely determined.
- **Lean counterexample**: `Papers.arxiv_2403_00992.erratum_channelAnalysis_counterexample` in
  `Papers/arxiv-2403.00992/SecurityAnalysis.lean` instantiates valid public parameters `params7`
  ($p = 7$, primitive root $g = 3$) and valid private keys `aliceKey7 = (1, 0, 2)` and
  `bobKey7 = (2, 3, 1)` (satisfying $1 + 0 = 1 \in \mathbb{Z}_6^\times$ and
  $2 + 3 = 5 \in \mathbb{Z}_6^\times$), and proves that every pair `(skA', skB')` of valid
  private keys matching Alice and Bob's public keys and channel messages satisfies
  `skA' = aliceKey7 ∧ skB' = bobKey7`.
- **Sharp amended statement**: `Papers.arxiv_2403_00992.channelEquations_linear_reduction`
  establishes the exact linear elimination identities for any modulus $p$, and
  `Papers.arxiv_2403_00992.channelEquations_unique_of_isUnit` proves unique recovery of both
  private keys whenever `IsUnit (2 * c₅ - c₃ - c₄)` and `IsUnit (2 * c₆ - c₁ - c₂)` in
  `ZMod (p - 1)`. Sharpness of the unit condition is witnessed by
  `Papers.arxiv_2403_00992.channelAnalysis_ambiguous_witness7`, where $2 c_5 - c_3 - c_4$ is
  non-invertible in `ZMod 6` and two distinct valid keys `aliceAmbKey7 = (1, 4, 0)` and
  `aliceAmbKey7' = (5, 2, 2)` yield identical transcripts with `bobAmbKey7 = (2, 3, 0)`.

---

### 2. Malicious-Receiver Secret-Key Analysis (Equation (8))

- **Source location**: `SECRET.tex`, Section 2.1.3
  ("Secret Key Analysis", Equation (8), lines 447–466) of `arXiv:2403.00992v2`. (Minor
  typographic note: line 452 prints $u^{(w_e w_a)(x_a x_e + y_a y_e)} \bmod p$ with $u$ in place of
  the generator $g$.)
- **Source claim**: When Bob acts maliciously with known $(x_e, y_e)$ and shared key $k_{ae}$,
  Equation (8) writes
  $$x_a + z_a = c_1, \qquad y_a + z_a = c_2, \qquad w_a x_a x_e + w_a y_a y_e = c_3$$
  and states that this leaves "a system of 3 equations with 4 variables: $x_a, y_a, z_a, w_a$",
  concluding (line 466) that Eve cannot derive Alice's private key.
- **Note**: Because $w_a = (x_a + y_a)^{-1}$, eliminating $x_a = c_1 - z_a$ and
  $y_a = c_2 - z_a$ yields the single linear congruence
  $$(2 c_3 - x_e - y_e) z_a \equiv c_3 (c_1 + c_2) - (c_1 x_e + c_2 y_e) \pmod{p - 1},$$
  and the leading coefficient factors algebraically as
  $$2 c_3 - x_e - y_e = w_a (x_a - y_a)(x_e - y_e).$$
  Hence Alice's private key is uniquely determined whenever $2 c_3 - x_e - y_e \in \mathbb{Z}_{p-1}^\times$.
  In particular, whenever $x_a - y_a \in \mathbb{Z}_{p-1}^\times$, a malicious receiver who
  selects $(x_e, y_e, z_e) = (1, 0, 0)$ (so $x_e + y_e = 1 \in \mathbb{Z}_{p-1}^\times$ and
  $x_e - y_e = 1$) forces $2 c_3 - x_e - y_e = w_a (x_a - y_a) \in \mathbb{Z}_{p-1}^\times$ and
  always recovers Alice's private key uniquely.
- **Lean counterexample**: `Papers.arxiv_2403_00992.erratum_secretKeyAnalysis_counterexample` in
  `Papers/arxiv-2403.00992/SecurityAnalysis.lean` proves over `params7` that any valid key `skA'`
  matching `aliceKey7`'s public key and derived shared key with `bobKey7` satisfies
  `skA' = aliceKey7`.
- **Sharp amended statement**: `Papers.arxiv_2403_00992.maliciousReceiverEquations_linear_reduction`
  establishes both the linear equation for `skA.z` and the factorization
  `2 * c₃ - xE - yE = skA.w * (skA.x - skA.y) * (xE - yE)`;
  `maliciousReceiverEquations_unique_of_isUnit` proves uniqueness when `IsUnit (2 * c₃ - xE - yE)`;
  and `maliciousReceiver_active_recovery_of_diff_isUnit` proves active recovery via `(1, 0, 0)`
  whenever `IsUnit (skA.x - skA.y)`. Sharpness is shown by
  `Papers.arxiv_2403_00992.secretKeyAnalysis_ambiguous_witness7`, proving that at $p = 7$ (where
  $1 - 4 = 3 \notin \mathbb{Z}_6^\times$), the distinct keys `aliceAmbKey7 = (1, 4, 0)` and
  `aliceAmbKey7' = (5, 2, 2)` produce identical public keys and identical shared keys for **every**
  receiver key `skE : PrivateKey 7`.

---

### 3. Perfect Forward Secrecy: Invertibility in $\mathbb{Z}_p$, Zero Key Exclusion, and Pair Count (Equation (9))

- **Source location**: `SECRET.tex`, Section 4
  ("Perfect Forward Secrecy (PFS)", Equation (9), lines 536–550) of `arXiv:2403.00992v2`.
- **Source claims**: Discussing $k_{ab} \equiv g^{k_0} \cdot g^{k_1} \pmod p$, line 548 states:
  1. "This is true because every integer in the ring $\mathbb{Z}_p$ is invertible, which allows us
     to compute $g^{k_1}$ as $g^{k_1} \equiv k_{ab} \cdot (g^{-k_0}) \pmod p$."
  2. "For any given pair $(g^{k_0}, k_{ab}) \in \mathbb{Z}_p$, there always exists $g^{k_1}$ such
     that $k_{ab} \equiv g^{k_0} \cdot g^{k_1} \pmod p$."
  3. "Consequently, if only $k_{ab}$ is known to the attacker, there are $p-1$ possible pairs
     $(g^{k_0}_i, g^{k_1}_i)$ that satisfy the equation $k_{ab} \equiv g^{k_0}_i \cdot g^{k_1}_i \pmod p$,
     for $1 \leq i < p-1$."
- **Discrepancies**:
  1. The additive identity $0 \in \mathbb{Z}_p$ is never invertible; rather, $\mathbb{Z}_p$ is a
     field, so every **nonzero** element of $\mathbb{Z}_p$ is invertible (in particular, $g^{k_0} \not\equiv 0 \pmod p$
     because $g$ is a primitive root modulo $p$).
  2. Since $g \not\equiv 0 \pmod p$, every product $g^{k_0} \cdot g^{k_1} \pmod p$ is nonzero.
     Thus when $k_{ab} \equiv 0 \pmod p$, no $k_0, k_1 \in \mathbb{Z}_p$ satisfy
     $k_{ab} \equiv g^{k_0} \cdot g^{k_1} \pmod p$. (When $k_{ab}$ is generated by Equation (9),
     $k_{ab} \not\equiv 0 \pmod p$ holds automatically.)
  3. For any prime $p > 2$, the half-open index range $1 \le i < p - 1$ contains only $p - 2$
     integers ($1, 2, \dots, p - 2$), whereas there are $p - 1$ pairs, indexed by $1 \le i \le p - 1$
     (or $0 \le i < p - 1$).
- **Lean counterexamples**:
  - `Papers.arxiv_2403_00992.erratum_zero_not_unit_zmod` and `erratum_zero_not_unit_zmod7` in
    `Papers/arxiv-2403.00992/PerfectForwardSecrecy.lean` prove `¬ IsUnit (0 : ZMod p)` for every
    prime $p$ and concretely for $p = 7$.
  - `Papers.arxiv_2403_00992.erratum_pfs_zero_key_unachievable` proves `pfsRenewKey g k₀ k₁ ≠ 0`
    for all $k_0, k_1 \in \mathbb{Z}_p$ when $g$ is a primitive root modulo a prime $p$.
  - `Papers.arxiv_2403_00992.erratum_pfs_strict_ico_card`, `erratum_pfs_strict_ico_ne`, and
    `erratum_pfs_strict_ico_7` prove `(Finset.Ico 1 (p - 1)).card = p - 2 ≠ p - 1` for primes
    $p > 2$ (and `(Finset.Ico 1 6).card = 5` at $p = 7$).
- **Sharp amended statements**: Under the nonzero hypothesis `hk : k_ab ≠ 0` in `ZMod p`,
  `Papers.arxiv_2403_00992.existsUnique_pfs_second_key` proves unique existence of
  `k₁ : ZMod p` with `k₁.val < p - 1` satisfying `pfsRenewKey g k₀ k₁ = k_ab`,
  `Papers.arxiv_2403_00992.card_pfs_unit_factorizations` proves that the set of unit pairs
  `(u, v) : (ZMod p)ˣ × (ZMod p)ˣ` with `u * v = k_ab` has cardinality `p - 1`, and
  `Papers.arxiv_2403_00992.pfs_factorization_bij_Icc` explicitly constructs all `p - 1` distinct
  factorizations indexed by `i ∈ Finset.Icc 1 (p - 1)` ($1 \le i \le p - 1$).

## Source & Attribution

- **Title**: *Introducing a Novel Quantum-Resistant Secret Key Establishment Method*
- **Author(s)**: Luis Adrián Lizama-Pérez
- **Copyright**: Copyright © 2024 Luis Adrián Lizama-Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00992 (`arXiv:2403.00992v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization models all mathematical definitions, protocol computations, algebraic
identities, bit-length bounds, security analyses, and PFS key-renewal properties in the compiled
source `SECRET.tex` (lines 82–681, ending at `\end{document}`)
using canonical Mathlib prime residue rings (`ZMod p` and `ZMod (p - 1)`), primitive roots
(`IsPrimitiveRoot`), and finite cardinality (`Finset`, `Fintype.card`):

1. **Modular Exponentiation, Diffie–Hellman, and ElGamal** (`ModularPrelims.lean`):
   - Modular exponentiation `modPow g a` for `g : ZMod p` and `a : ZMod (p - 1)` when `p` is prime
     and `g ≠ 0`, together with additive, multiplicative, inverse, and integer-power laws via
     Fermat's Little Theorem.
   - Existence of primitive roots modulo every prime (`exists_primitiveRoot_zmod`), injectivity of
     modular exponentiation (`modPow_injective`), unique discrete logarithms
     (`existsUnique_modPow_eq`), and the explicit equivalence `dlogEquiv : ZMod (p - 1) ≃ (ZMod p)ˣ`.
   - Algebraic correctness of Diffie–Hellman key agreement (`diffieHellman_key_agreement`) and
     ElGamal encryption/decryption (`elgamal_decrypt_encrypt`).
2. **Three-Step Key Establishment Protocol** (`KeyEstablishment.lean`):
   - Public parameters `PublicParams` (prime `p` and primitive root `g` modulo `p`), private keys
     `PrivateKey p` consisting of `(x, y, z)` in `ZMod (p - 1)` with `IsUnit (x + y)` and inverse
     `w = (x + y)⁻¹` (including the integer Bézout characterization `PrivateKey.exists_int_bezout`
     and `PrivateKey.ofIntBezout`), and public keys `PublicKey p` given by `(g^(x+z), g^(y+z))`.
   - Step-by-step verification of `step1Combine`, `step2Mask`, `step3Derive`, and key agreement
     `kem_key_agreement` (and `kem_key_agreement_int` for integer Bézout witnesses), plus a concrete
     intended-domain witness `kem_witness7` over `ZMod 7` with primitive root `3`.
3. **Security Analysis Under a Discrete-Logarithm Oracle** (`SecurityAnalysis.lean`):
   - **Public-key analysis**: Exact parametrization `publicKeyEquations_param` and proof that for
     every prime `p ≥ 3` and every valid private key `sk`, there exists a distinct valid private key
     `sk' ≠ sk` with the same public key (`exists_distinct_privateKey_same_publicKey`), together
     with uniqueness at `p = 2` (`privateKey_unique_of_p_eq_two`).
   - **Channel analysis**: Algebraic elimination `channelEquations_linear_reduction` showing that
     eliminating `(x_a, y_a, x_b, y_b)` reduces the six-equation channel system to decoupled linear
     equations for `z_a` and `z_b` in `ZMod (p - 1)`, yielding unique private-key recovery whenever
     `2 * c₅ - c₃ - c₄` and `2 * c₆ - c₁ - c₂` are units (`channelEquations_unique_of_isUnit`).
   - **Malicious-receiver analysis**: Algebraic elimination
     `maliciousReceiverEquations_linear_reduction` reducing the three-equation receiver system to a
     linear equation for `z_a` with coefficient `w_a * (x_a - y_a) * (x_e - y_e)`, yielding unique
     recovery when `2 * c₃ - x_e - y_e` is a unit (`maliciousReceiverEquations_unique_of_isUnit`) and
     active recovery via `(x_e, y_e, z_e) = (1, 0, 0)` whenever `x_a - y_a` is a unit
     (`maliciousReceiver_active_recovery_of_diff_isUnit`).
4. **Key-Size Formulas and Bit-Length Bounds** (`KeySizes.lean`):
   - Bit length `bitLength p = Nat.clog 2 p`, residue-ring representation bounds
     (`zmod_val_lt_two_pow_bitLength`, `zmod_pred_val_lt_two_pow_bitLength`), parametric key-size
     identities (`3|p|`, `2|p|`, `|p|` bits), and exact evaluations at `128`, `256` (`768`/`512`/`256`
     bits and `96`/`64` bytes), and `512` bits (`keySizes_128`, `keySizes_256`, `keyBytes_256`,
     `keySizes_512`), plus concrete prime witnesses `bitLength_mersenne17` and `bitLength_257`.
     Comparative benchmark figures quoted from external literature for Kyber512 and ECDH in
     `tab:KeySizeComparison` are non-theorem reference values.
5. **Perfect Forward Secrecy (PFS)** (`PerfectForwardSecrecy.lean`):
   - Key renewal `pfsRenewKey g k₀ k₁ = g ^ k₀.val * g ^ k₁.val`, unique recovery of `k₁` for any
     nonzero `k_ab` (`existsUnique_pfs_second_key`), exact count `p - 1` of unit factorizations
     (`card_pfs_unit_factorizations`), and explicit bijection with `Finset.Icc 1 (p - 1)`
     (`pfs_factorization_bij_Icc`).

## Module Organization

| File | Description |
|:--- |:--- |
| `Papers/arxiv-2403.00992.lean` | Umbrella module re-exporting all formalization components |
| `Papers/arxiv-2403.00992/ModularPrelims.lean` | Modular exponentiation, primitive roots, discrete logs, Diffie–Hellman, ElGamal |
| `Papers/arxiv-2403.00992/KeyEstablishment.lean` | Protocol structures, three-step key agreement, integer Bézout form, `ZMod 7` witness |
| `Papers/arxiv-2403.00992/SecurityAnalysis.lean` | Public-key, channel, and malicious-receiver analyses, counterexamples, and repairs |
| `Papers/arxiv-2403.00992/KeySizes.lean` | Bit-length bounds and parametric/concrete bit and byte key-size theorems |
| `Papers/arxiv-2403.00992/PerfectForwardSecrecy.lean` | PFS key renewal, counterexamples, and `(p - 1)`-factorization theorems |
| `## Formalization Notes` | Statement discrepancies, counterexamples, and sharp amended statements |
