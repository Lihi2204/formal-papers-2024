# Implementation of Entropically Secure Encryption: Securing Personal Health Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, entropy bounds, and
cryptographic security results in *Implementation of Entropically Secure Encryption: Securing
Personal Health Data* (`arXiv:2404.16857`, `main.tex`), proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Implementation of Entropically Secure Encryption: Securing Personal Health Data*
- **Author(s)**: Mehmet Hüseyin Temel, Boris Skoric, Idelfonso Tafur Monroy
- **Copyright**: Copyright © 2024 Mehmet Hüseyin Temel, Boris Skoric, Idelfonso Tafur Monroy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16857 (`arXiv:2404.16857v1`); DOI: https://doi.org/10.1049/ell2.70065
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical components present in the compiled paper
(`main.tex`, `arXiv:2404.16857`) under standard Lean axioms:

1. **One-Time Pad perfect secrecy** (`main.tex` §1, lines 276–279), recalled directly from
   `Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad`.
2. **Collision entropy, Shannon entropy, and lossless compression** (`main.tex` §1.1, lines
   294–295; §4, lines 463–468): definition of collision entropy
   `H₂(X) = -log₂(∑ pₓ²)`, the inequality `H₂(X) ≤ H(X)` with its exact uniform-on-support
   equality characterization, and the lossless source-coding chain
   `H₂(X) ≤ H(X) ≤ E[|code(X)|]` for uniquely decodable and prefix-free binary codes.
3. **Key expansion via `simplemult`, `t_simplemult`, and modular reduction** (`main.tex` §3.1.1,
   Equation (2), lines 374–387; §3.2, lines 413–422): block decomposition of binary polynomials in
   `(ZMod 2)[X]` at key width `1 + deg(q)`, exact correctness `simplemult p q = p * q`,
   balanced-operand degree bounds `deg(pᵢ) ≤ deg(q)`, disjoint-support parity and thread-striped
   decompositions for multithreaded `t_simplemult`, and modular reduction modulo an irreducible
   binary polynomial `f` realizing exact multiplication in `AdjoinRoot f ≅ 𝔽₂[x] / (f(x))`.
4. **Entropically Secure Encryption (ESE) security and chunking** (`main.tex` §1.1, Equation (1), lines 282–298; §5, lines 556–575 and 615–619): the Galois-field ESE
   construction formalized as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, two-universality
   of finite-field masking, ciphertext indistinguishability via the Leftover Hash Lemma,
   predicate entropic security against arbitrary randomized adversaries, end-to-end security of
   the concrete `simplemult` + modulo-`f` reduction + XOR implementation `binaryPolyESE` under
   Equation (1) (`ℓ ≥ n - t + 2 log₂(1 / ε)`), chunked key-length overhead (`256` bits per
   additional chunk at `ε = 2⁻¹²⁸`), multi-chunk hybrid statistical security, and the heuristic
   compression-gap formula.
5. **Non-degenerate intended-domain witnesses** (`Witnesses.lean`): unconditional proofs that all
   hypotheses of the main theorems are simultaneously inhabited on concrete non-degenerate objects
   (irreducible `X⁴ + X + 1` over `ZMod 2`, short key `ℓ = 3 < 4`, strictly non-uniform
   full-support 4-bit source, prefix-free Huffman code on a non-uniform 3-symbol source, and
   unbalanced `simplemult` polynomials with exact block divisibility).

**Empirical sections outside formal mathematical scope:** Hardware execution benchmarks
(`Add-FFT`, `gf2x`, `simplemult`, `t_simplemult`, `redBCP`, `t_redBCP`, and full ESE timings in
Tables 1–4 and 7–9), empirical lossless compression ratios on the MIMIC-IV X-ray and 1000 Genomes
DNA datasets (Tables 5–6), and QKD link-rate comparisons (§2, §6) are experimental measurements
rather than mathematical theorems and are not formalized. In §3.2, `main.tex` cites Banegas et al.
(2019) for the concrete reduction routine `redBCP` without stating that polynomial family; our
formalization models modular reduction modulo any irreducible binary polynomial `f ∈ (ZMod 2)[X]`,
which covers all such irreducible moduli.

## Modules

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2404_16857/Entropy.lean` | Collision entropy `H₂`, `H₂ ≤ H` and uniform-on-support equality characterization, Kraft–McMillan / Gibbs lossless compression lower bound `H₂ ≤ H ≤ E[|code|]`. |
| `Papers/arxiv_2404_16857/SimpleMult.lean` | Bit/polynomial conversions over `ZMod 2`, block slicing `polyBlock`, `simplemult` correctness (Eq. (2)), disjoint-support `t_simplemult` decompositions, and modular reduction in `AdjoinRoot f`. |
| `Papers/arxiv_2404_16857/ESE.lean` | OTP recall, Eq. (1) key-length and chunking identities, general finite-field `eseScheme` indistinguishability and predicate entropic security, concrete `binaryPolyESE` end-to-end security, and multi-chunk hybrid security. |
| `Papers/arxiv_2404_16857/Witnesses.lean` | Irreducibility of `X⁴ + X + 1` over `ZMod 2` and unconditional non-degenerate joint-hypothesis witnesses for all headline theorems. |
| `Papers/arxiv_2404_16857.lean` | Root umbrella re-exporting all submodules. |

## Correspondence to Source Paper (`main.tex`, `arXiv:2404.16857`)

| Source location (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2404_16857` |
| :--- | :--- |
| §1 (lines 276–279): One-Time Pad perfect security | `oneTimePad`, `oneTimePad_perfectlySecret` |
| §1.1 (lines 294–295): Collision entropy `H₂(X) = -log₂(∑ pₓ²)` | `collisionEntropy`, `collisionEntropy_eq_neg_logb_sum`, `le_collisionEntropy_iff` |
| §1.1 Eq. (1) `\label{keylength}` (lines 286–298): ESE key length `ℓ = n - t + 2 log₂(1/ε)` and Galois-field ESE security | `eseKeyLength`, `eseScheme`, `isTwoUniversal_eseHash`, `eseScheme_dist_le`, `eseScheme_entropic_security_joint`, `eseScheme_predicate_advantage_le` |
| §3.1.1 (lines 378–380): Key-width polynomial block decomposition | `polyBlock`, `blockCount`, `blockCount_eq_div_of_dvd`, `natDegree_polyBlock_le`, `eq_sum_polyBlock_keyWidth` |
| §3.1.1 Eq. (2) (lines 382–384): `simplemult` polynomial multiplication | `simplemult`, `simplemult_eq_mul`, `natDegree_polyBlock_mul_le` |
| §3.1.1 (line 387): Multithreaded `t_simplemult` | `simplemultTerm_disjoint_of_parity`, `simplemultEven_add_simplemultOdd`, `simplemult_eq_sum_threads` |
| §3.2 (lines 413–422): Modular reduction modulo irreducible `f` | `keyExpandPoly`, `keyExpandPoly_eq_modByMonic`, `natDegree_keyExpandPoly_lt`, `mk_keyExpandPoly`, `bitsEquivAdjoinRoot_keyExpandBits` |
| §4 (line 466): Collision entropy vs. Shannon entropy | `collisionEntropy_le_entropy`, `collisionEntropy_eq_entropy_iff_uniformOnSupport`, `collisionEntropy_lt_entropy_of_not_uniformOnSupport`, `collisionEntropy_eq_entropy_iff_uniform_of_fullSupport` |
| §4 (lines 463–468): Lossless compression lower bound | `expectedCodeLength`, `entropy_le_expectedCodeLength_of_isUniquelyDecodable`, `entropy_le_expectedCodeLength_of_isPrefixFree`, `collisionEntropy_le_expectedCodeLength_of_isUniquelyDecodable`, `collisionEntropy_le_expectedCodeLength_of_isPrefixFree` |
| §4 (lines 537–538): Ideal uniform compression key length `2 log₂(1/ε)` | `eseKeyLength_uniform` |
| §5 (lines 556–564): Complete ESE implementation (`simplemult` + reduction + XOR) and `ε = 2⁻¹²⁸` overhead `256` | `binaryPolyESE`, `binaryPolyESE_dist_le`, `binaryPolyESE_dist_le_of_keyLength`, `binaryPolyESE_predicate_advantage_le_of_keyLength`, `securityOverhead_two_neg_128` |
| §5 (lines 570–575): Chunked encryption overhead and hybrid security | `chunked_eseKeyLength_sum`, `chunked_eseKeyLength_sum_256`, `dist_pi_le_sum`, `chunked_binaryPolyESE_dist_le` |
| §5 (lines 615–618): Compression-gap per-chunk key length identity | `heuristic_chunk_key_gap` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.{Encryption,Defs,OneTimePad}` (`EncScheme`,
  `PerfectlySecret`, `otp`, `otp_perfectlySecret`), `Cslib.Probability.PMF` (`uniformOfFinset`,
  `uniformOfFintype`), `Cslib.Probability.StatisticalDistance` (`dist`, `dist_bind_le`,
  `dist_map_le`).
- **`CslibFrontier`**: `CslibFrontier.Probability.{Collision,Entropy,MinEntropy,Divergence}`
  (`collisionProbability`, `entropy`, `minEntropy`, `entropy_le_sum_mul_surprisal`),
  `CslibFrontier.Probability.{HashFamily,UniversalHash}` (`IsTwoUniversal`, `seededHash`,
  `IsTwoUniversal.leftover_hash`), `CslibFrontier.Probability.{Conditioning,Product,StatisticalDistance}`
  (`conditionalSnd`, `PMF.pi`, `dist_bind_pair`).
- **`Mathlib`**: `Mathlib.InformationTheory.Coding.{PrefixFree,UniquelyDecodable,KraftMcMillan}`,
  `Mathlib.Algebra.Polynomial.Div`, `Mathlib.RingTheory.AdjoinRoot`, `Mathlib.Data.ZMod.Basic`.

## Formalization Notes

- **Block degree and block count in `simplemult` (`main.tex` §3.1.1, lines 379–380):** The source
  text writes `N = (1 + deg p) / (1 + deg q)` and states that the blocks `pᵢ` have degree `deg(q)`.
  In general, individual blocks may have leading zero coefficients (so `deg(pᵢ) ≤ deg(q)`, proved
  in `natDegree_polyBlock_le`), and when `1 + deg(q)` does not divide `1 + deg(p)` the block count
  is the ceiling quotient `⌈(1 + deg p) / (1 + deg q)⌉` (`blockCount`), which coincides with exact
  division whenever `(1 + deg q) ∣ (1 + deg p)` (`blockCount_eq_div_of_dvd`).
- **Equality condition for collision and Shannon entropy (`main.tex` §4, line 466):** The source
  text remarks that collision entropy is smaller than Shannon entropy "unless the distribution is
  entirely uniform." More precisely, for a finite distribution `p` on an alphabet `α`, equality
  `H₂(p) = H(p)` holds if and only if `p` is uniform on its support
  (`collisionEntropy_eq_entropy_iff_uniformOnSupport`); when `p` has full support (`∀ a, p a ≠ 0`),
  this reduces to uniformity on the entire alphabet `α`
  (`collisionEntropy_eq_entropy_iff_uniform_of_fullSupport`).
