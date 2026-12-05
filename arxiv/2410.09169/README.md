# Efficient Zero-Knowledge Proofs for Set Membership in Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach (`arXiv:2410.09169`)

Lean 4 formalization of the mathematical definitions, Sigma-protocol OR-composition theorem, and
Section 4 protocol security analysis of Oleksandr Kuznetsov, Emanuele Frontoni, Marco Arnesano,
and Kateryna Kuznetsova (`arXiv:2410.09169`, DOI: `10.3390/jsan13060078`).

## Source & Attribution

- **Title**: *Efficient Zero-Knowledge Proofs for Set Membership in Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach*
- **Author(s)**: Oleksandr Kuznetsov, Emanuele Frontoni, Marco Arnesano, Kateryna Kuznetsova
- **Copyright**: Copyright © 2024 Oleksandr Kuznetsov, Emanuele Frontoni, Marco Arnesano, Kateryna Kuznetsova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09169 (`arXiv:2410.09169`); DOI: https://doi.org/10.3390/jsan13060078
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization is proved strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) using canonical upstream carriers from `Mathlib`, `Cslib`,
and `CslibFrontier`:

- **Section 3 (Definitions 1–6 & Theorem 1)**: Fully formalized and proved, including RSA
  encryption/decryption correctness (`Cslib.Crypto.RSADesc`), short Weierstrass elliptic curves
  `y² = x³ + a x + b` with `4 a³ + 27 b² ≠ 0` (`WeierstrassCurve`,
  `WeierstrassCurve.Affine.Point`), ECDLP (`IsECDiscreteLog`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`), Sigma protocols
  (`Cslib.Crypto.Protocols.SigmaProtocol`), and **Theorem 1 (OR-composition of Sigma
  protocols)** both via `CslibFrontier`'s canonical `SigmaProtocol.orProof` (with efficient
  special soundness and efficient special HVZK) and via the paper's verbatim paired-witness,
  four-component `(c₀, c₁, z₀, z₁)` XOR-challenge specification.
- **Section 4 (OR-Aggregation Protocol & Theorem 3)**: Both the elliptic-curve and RSA variants
  of the Section 4.1–4.3 protocol are formalized faithfully, and **Theorem 3 is formally
  refuted** under all standing and local hypotheses across completeness, soundness, extractor
  validity, and special HVZK, accompanied by unconditional non-degenerate intended-domain
  instantiations on the prime-order elliptic curve `E : y² = x³ + x + 1` over `𝔽₇` (order `5`)
  and the standard RSA key `N = 5 * 7 = 35` (`e = d = 5`), as well as an information-theoretic
  collision impossibility theorem for the additive/multiplicative set-aggregation commitment.
- **Theorem 2**: Omitted as strictly dependent on the refuted Section 4 OR-aggregation protocol
  (Theorem 3); see `## Refuted Key Results` below.
- **Sections 5–9**: Python implementation notes, empirical timing/size benchmark tables, and
  application discussion contain no additional mathematical theorems.

## Refuted Key Results

- **Theorem 3 (EC variant)** (`main.tex:200-221`, `paper.md:308-317`, `arXiv:2410.09169`) — formally refuted under all standing and local hypotheses (under standard Lean axioms) by `Papers.arxiv_2410_09169.theorem_3_ec_completeness_false` (exact dichotomy `Papers.arxiv_2410_09169.ecOrAgg_complete_iff_card_le_one`, `Papers.arxiv_2410_09169.theorem_3_ec_two_elem_all_members_rejected`), `Papers.arxiv_2410_09169.theorem_3_ec_nonmember_forgery` (`Papers.arxiv_2410_09169.theorem_3_ec_nonmember_forgery_odd_prime`, `Papers.arxiv_2410_09169.theorem_3_ec_paper_extractor_fails`, `Papers.arxiv_2410_09169.theorem_3_ec_no_universal_extractor`), `Papers.arxiv_2410_09169.theorem_3_ec_specialHVZK_false`, `Papers.arxiv_2410_09169.theorem_2_ec_additive_commitment_impossibility` (`Papers.arxiv_2410_09169.ecSetup_disjoint_pair_collision`), and concrete elliptic-curve instantiation `Papers.arxiv_2410_09169.theorem_3_ec_refuted_on_concrete_curve` on `E : y² = x³ + x + 1` over `𝔽₇` (prime order `5`).
- **Theorem 3 (RSA variant)** (`main.tex:162, 177, 200-221`, `paper.md:253, 268, 308-317`, `arXiv:2410.09169`) — formally refuted under all standing and local hypotheses (under standard Lean axioms) by `Papers.arxiv_2410_09169.theorem_rsa_units_not_cyclic_of_odd_primes` (non-existence of a generator of `(ZMod (p * q))ˣ` for distinct odd primes), `Papers.arxiv_2410_09169.theorem_3_rsa_completeness_false` (`Papers.arxiv_2410_09169.theorem_3_rsa_completeness_false_pair`), `Papers.arxiv_2410_09169.theorem_3_rsa_nonmember_forgery`, `Papers.arxiv_2410_09169.theorem_3_rsa_extractor_diff_not_unit`, `Papers.arxiv_2410_09169.theorem_3_rsa_specialHVZK_false`, `Papers.arxiv_2410_09169.theorem_2_rsa_multiplicative_commitment_impossibility`, and concrete RSA instantiation `Papers.arxiv_2410_09169.theorem_3_rsa_refuted_on_concrete_key` on `N = 5 * 7 = 35`.

Downstream results not formalized (depend on refuted Theorem 3): Theorem 2 (OR-Aggregation Set Membership, `main.tex:125-133`, `paper.md:226-231`); see also the commitment-collision impossibility theorems `Papers.arxiv_2410_09169.theorem_2_ec_additive_commitment_impossibility` and `Papers.arxiv_2410_09169.theorem_2_rsa_multiplicative_commitment_impossibility`.

## Formalization Notes

1. **Statement discrepancy in Theorem 3 (EC variant, `main.tex:200-221`, `paper.md:308-315`, `arXiv:2410.09169`)**:
   In Section 4.3 (`main.tex:171-196`, `paper.md:272-304`), Setup aggregates a finite set `S = {x₁, …, xₙ} ⊆ 𝔽_q`
   into a single group element `Y = ∑_{i=1}^n x_i G = (∑_{i=1}^n x_i) G`, while the prover
   holding an element `x ∈ S` sends `A = r G` and responds `t = r + c x (mod q)` and the
   verifier checks `t G = A + c Y`. In the proof of Theorem 3(1b) (`main.tex:209`, `paper.md:312`), the step
   `r G + c x G = A + c Y` implicitly identifies `x G` with `Y = (∑_{s ∈ S} s) G`.
   Algebraically, `t G = A + c Y` holds iff `c = 0 ∨ x = ∑_{s ∈ S} s`
   (`Papers.arxiv_2410_09169.ecOrAgg_honest_accepts_iff`). Consequently:
   - Completeness holds if and only if `|S| ≤ 1` (`Papers.arxiv_2410_09169.ecOrAgg_complete_iff_card_le_one`),
     so completeness fails whenever `|S| ≥ 2` (`Papers.arxiv_2410_09169.theorem_3_ec_completeness_false`).
     On `S = {1, 2}` over any prime-order group of odd prime order `q ≥ 3`, *every* member
     `x ∈ S` is rejected for *every* nonzero challenge `c ≠ 0`
     (`Papers.arxiv_2410_09169.theorem_3_ec_two_elem_all_members_rejected`).
   - Conversely, whenever `x* = ∑_{s ∈ S} s ∉ S` (e.g. `x* = 3 ∉ {1, 2}` for every odd prime
     `q ≥ 3`), running the prover with `x*` passes verification for every challenge with
     probability 1 (`Papers.arxiv_2410_09169.theorem_3_ec_nonmember_forgery`,
     `Papers.arxiv_2410_09169.theorem_3_ec_nonmember_forgery_odd_prime`), the stated extractor
     `(t - t')(c - c')⁻¹` extracts `x* ∉ S` (`Papers.arxiv_2410_09169.theorem_3_ec_paper_extractor_fails`),
     and no universal extractor works across nonempty sets
     (`Papers.arxiv_2410_09169.theorem_3_ec_no_universal_extractor`).
   - Because any `SpecialHVZK` simulator must output accepting transcripts matching the honest
     transcript law, no simulator can exist when `|S| ≥ 2`
     (`Papers.arxiv_2410_09169.theorem_3_ec_specialHVZK_false`).
   - More fundamentally, the additive commitment `S ↦ ∑_{x ∈ S} x G` collides on disjoint
     nonempty sets (`{1, 2}` and `{3}` for `q ≥ 3`, and equal-size `{1, 4}` and `{2, 3}` for
     `q ≥ 5`, `Papers.arxiv_2410_09169.ecSetup_disjoint_pair_collision`), so no
     `(Setup, Prove, Verify)` system with `setup = ecSetup g` can satisfy both completeness and
     non-member soundness (`Papers.arxiv_2410_09169.theorem_2_ec_additive_commitment_impossibility`).
   - All four failures are instantiated unconditionally on the nonsingular prime-order elliptic
     curve `E : y² = x³ + x + 1` over `𝔽₇` (order `5`, generator `(0, 1)`) in
     `Papers.arxiv_2410_09169.theorem_3_ec_refuted_on_concrete_curve`.
   - For the discrete-logarithm sum relation `w • g = Y` (which agrees with set membership iff
     `|S| = 1`), the Section 4.3 EC protocol coincides identically with Schnorr's protocol and
     satisfies completeness, special soundness, and special HVZK (`ecOrAgg_complete_sumRel`,
     `ecOrAgg_specialSoundness_sumRel`, `ecOrAgg_specialHVZK_sumRel`).

2. **Statement discrepancy in Theorem 3 (RSA variant, `main.tex:162, 177, 200-221`,
   `paper.md:253, 268, 308-315`, `arXiv:2410.09169`)**:
   - Section 4.2–4.3 specifies choosing a generator `g` of `ℤ_N*` for an RSA modulus `N = p q`.
     For any two distinct odd primes `p ≠ q`, `(ZMod (p * q))ˣ` is never cyclic
     (`Papers.arxiv_2410_09169.theorem_rsa_units_not_cyclic_of_odd_primes`), because every
     element has order dividing `lcm (p - 1) (q - 1) ≤ φ(N) / 2 < φ(N)`.
   - Even when `g` is relaxed to an arbitrary nontrivial unit `g ∈ (ZMod N)ˣ` (`g ≠ 1`), Setup
     computes `y = ∏_{x ∈ S} g^x = g^(∑_{x ∈ S} x)`, so the honest prover's `g^t = a (g^x)^c`
     matches `a y^c` iff `(g^x)^c = y^c` (`rsaOrAgg_honest_accepts_iff`), refuting completeness
     (`Papers.arxiv_2410_09169.theorem_3_rsa_completeness_false`,
     `Papers.arxiv_2410_09169.theorem_3_rsa_completeness_false_pair`), soundness
     (`Papers.arxiv_2410_09169.theorem_3_rsa_nonmember_forgery`), and special HVZK
     (`Papers.arxiv_2410_09169.theorem_3_rsa_specialHVZK_false`), while multiplicative
     aggregation collides on disjoint sets
     (`Papers.arxiv_2410_09169.theorem_2_rsa_multiplicative_commitment_impossibility`).
   - Furthermore, the RSA extraction formula `(t - t')(c - c')⁻¹ mod φ(N)` (`main.tex:213`, `paper.md:313`) has
     no modular inverse whenever `c` and `c'` have the same parity (`4 ∣ φ(p q)` for distinct
     odd primes `p, q`; `Papers.arxiv_2410_09169.theorem_3_rsa_extractor_diff_not_unit`), and
     the RSA exponents `(e, d)` from Setup do not appear in Proof Generation or Verification.
   - All five failures are instantiated unconditionally on the standard RSA key `N = 5 * 7 = 35`
     (`e = d = 5`, `g = 2`) in `Papers.arxiv_2410_09169.theorem_3_rsa_refuted_on_concrete_key`.

3. **Dependency of Theorem 2 (`main.tex:125-133`, `paper.md:226-235`, `arXiv:2410.09169`)**:
   Theorem 2 ("OR-Aggregation Set Membership") has no separate proof in Section 3.3; its
   construction and security proof are explicitly deferred to Section 4 (Theorem 3). Because
   Theorem 3 is refuted and the additive aggregation commitment `Y = ∑_{x ∈ S} x G` suffers
   information-theoretic collisions across disjoint nonempty sets, Theorem 2 is omitted rather
   than formalized under an unsound assumption.

4. **Theorem 1 witness representation (`main.tex:87-103`, `paper.md:196-205`)**:
   In `paper.md:196`, the OR relation is stated over paired witnesses `(w₀, w₁)` with response
   `(c₀, c₁, z₀, z₁)` and XOR check `c = c₀ ⊕ c₁`. We formalize both the canonical sum-witness
   `CslibFrontier` version (`X₀ ⊕ X₁`, requiring no `Inhabited` witness types and preserving
   strict-PPT/poly-time efficiency) and the verbatim paired-witness `(w₀, w₁)` / `(c₀, c₁, z₀, z₁)`
   version (with `[Inhabited W₀] [Inhabited W₁]` supplying the unused coordinate during
   extraction, and explicit equivalence to bitwise XOR `^^` on `Cslib.BitString m`).

## Module Structure & Upstream Dependencies

| Module | Contents | Primary Upstream Reuse |
| :--- | :--- | :--- |
| `Papers.arxiv_2410_09169.Defs` | Definitions 1–6 (RSA, short Weierstrass curves, ECDLP, Sigma protocols, set membership proof systems) | `CslibFrontier.Crypto.Computational.{RSATrapdoor,DiscreteLog}`, `CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic`, `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point` |
| `Papers.arxiv_2410_09169.ORComposition` | Theorem 1 (canonical `CslibFrontier` recalls + verbatim paired-witness XOR-split protocol) | `CslibFrontier.Crypto.Protocols.SigmaProtocol.{Composition,Efficient}`, `CslibFrontier.Foundations.Data.BitString.Basic` |
| `Papers.arxiv_2410_09169.ECProtocol` | Section 4 EC OR-aggregation protocol, Theorem 3 EC refutations, additive collision impossibility, valid Schnorr sum-relation core | `CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear` |
| `Papers.arxiv_2410_09169.RSAProtocol` | Section 4 RSA OR-aggregation protocol, non-cyclicity of `(ZMod (p * q))ˣ`, Theorem 3 RSA refutations, multiplicative collision impossibility | `CslibFrontier.Crypto.Computational.RSATrapdoor`, `Mathlib.Data.ZMod.Units`, `Mathlib.GroupTheory.SpecificGroups.Cyclic` |
| `Papers.arxiv_2410_09169.Witnesses` | Unconditional non-degenerate witnesses on `E : y² = x³ + x + 1` over `𝔽₇` (prime order `5`) and RSA key `N = 35` (`e = d = 5`) | `Mathlib.Algebra.Module.ZMod`, `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point` |
| `Papers.arxiv_2410_09169` | Umbrella re-export module | All five submodules |
