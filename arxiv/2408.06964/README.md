# Lean 4 Formalization of `arXiv:2408.06964`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Multi-Layered Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance Steganographic Security* by Arman Sykot, Md Shawmoon Azad, Wahida Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, and M. R. C. Mahdy (`arXiv:2408.06964`).

All formalized definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `Cslib`, and `CslibFrontier`. Experimental benchmarks, Qiskit runtime tables, CNN training pipelines, and empirical image histograms reported in Sections 3.5 and 4.3–4.6 of `main.tex` are empirical measurements rather than mathematical theorems and remain outside the formal proof scope.

## Source & Attribution

- **Title**: *Multi-Layered Security System: Integrating Quantum Key Distribution with Classical Cryptography to Enhance Steganographic Security*
- **Author(s)**: Arman Sykot, Md Shawmoon Azad, Wahida Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy
- **Copyright**: Copyright © 2024 Arman Sykot, Md Shawmoon Azad, Wahida Rahman Tanha, BM Monjur Morshed, Syed Emad Uddin Shubha, M. R. C. Mahdy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.06964 (`arXiv:2408.06964v1`); DOI: https://doi.org/10.1016/j.aej.2025.02.056
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Formalized Results

All public declarations live under `namespace Papers.arxiv_2408_06964` and are re-exported by `Papers/arxiv_2408_06964.lean`.

| Module | Paper Sections (`main.tex`) | Key Formalized Definitions & Theorems |
| :--- | :--- | :--- |
| `QuantumStates.lean` | §§3.1, 7.1, 7.2, 7.4 | `qubitState`, `norm_qubitState_eq_one_iff`, `measureProb_qubitState_univ`, `IsEntangledState`, `IsNonProductDensity`, the four Bell states (`bellPhiPlus = Cslib.Quantum.bell`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`), `orthonormal_bellBasisVec`, `isNonProductDensity_bellPsiMinus`, `partialTraceLeft_pureState_bellPsiMinus`, quantum logic gates (`phaseS`, `gateT`, `Cslib.Quantum.pauliX`, `Gate.hadamardMatrix`, `Gate.cnotMatrix`), `bellEntanglingMatrix_mulVec_one_one`, and `singletCircuit_run_zero` (`Cslib.Quantum.Circuit 2`). |
| `E91Protocol.lean` | §§3.2, 5, 7.3 | `spinObs`, `spinPOVM`, `singlet_spin_correlation`, `singlet_matched_anticorrelation`, `isotropicSinglet`, `isDensityMatrix_isotropicSinglet`, `densityCorrelation_isotropicSinglet`, `e91CHSH`, `e91CHSH_isotropicSinglet`, `e91CHSH_singlet` (`-2√2`), `e91CHSH_isotropicSinglet_violates_iff`, `e91CHSH_lhv_bounds` (`-2 ≤ E ≤ 2`), `e91CHSH_quantum_bounds` (`-2√2 ≤ E ≤ 2√2` via `Cslib.PCP.QuantumStrategy.chsh_correlation_le`), and `e91_basis_pair_counts`. |
| `AesGF256.lean` | §7.5 | `aesModPoly`, `aesModPoly_irreducible`, `AesGF256` (`Field`, `Algebra (ZMod 2)`, `CharP _ 2`, `Fintype`), `card_aesGF256`, `aesGF256AlgEquivGaloisField`, `byteXor`, `byteEquivGF256`, `byteEquivGF256_xor`, and `mixColumns_inv_identities`. |
| `AesCipher.lean` | §§3.4, 7.5 | `AesState`, `aesSBox`/`subBytes` (`invSubBytes_subBytes`, `aesSBox_zero`), `shiftRows` (`invShiftRows_shiftRows`, `shiftRows_iterate_four`), `mixColumns` and `mixColumnsPoly_mod_eq_matrix` (polynomial mod `x^4 + 1` equals matrix multiplication) + `invMixColumns_mixColumns`, `addRoundKey`, `aesEncryptWithSchedule`/`aesDecryptWithSchedule`, FIPS 197 `aes256KeySchedule`, `aes256Decrypt_aes256Encrypt`, and `aes256CbcDecrypt_aes256CbcEncrypt` (via `Cslib.Crypto.cbcDecryptBlocks_cbcEncryptBlocks`). |
| `SecurityMetrics.lean` | §§4.1, 4.2 | `shannonEntropyBase`, `shannonEntropyBase_two` (`= Cslib.Probability.PMF.entropy`), `entropy_byte_bounds` (`0 ≤ H ≤ 8`), `entropy_byte_eq_eight_iff` (`H = 8 ↔ uniform`), `imageHistogramPMF`, `imageEntropy_bounds`, `npcr`, `uaci`, `npcr_bounds`, `uaci_bounds`, `npcr_uaci_comparison`, `npcr_eq_zero_iff`, `uaci_eq_zero_iff`, `npcr_eq_hundred_iff`, `expectedUniformNPCR_eq` (`25500/256`), and `expectedUniformUACI_eq` (`6425/192`). |
| `HashAndSystem.lean` | §§3.3–3.5, 4.6, 7.6–7.8 | `encodeKeyBits`, `deriveHashedKey` (via `Cslib.Crypto.SHA2.sha256`), `deriveHashedKey_length` (fixed 32 bytes), `sha256Pad_encodeKeyBits_length_mod`, `shaRoundStep`/`shaRoundInvStep_shaRoundStep`, `RgbPixel`, `lsbExtractPixel_lsbEmbedPixel`, `lsbEmbedByte_distortion`, `lsbEmbedByte_ne_iff`, `deepStegaLoss`, `deepStegaLoss_eq_zero_iff`, `hybridDecryptBlock_hybridEncryptBlock`, `hybridEncryptBlock_preserves_entropy`, `multiLayeredSystem_end_to_end`, and `multiLayeredSystem_nonvacuity_witness`. |

## Upstream Libraries Reused

- **`Mathlib`**: `EuclideanSpace`, `Matrix`, `Polynomial`, `AdjoinRoot`, `GaloisField`, `ZMod`, `CharP`, `Real.log`, `Real.logb`, `Real.cos`, `Real.sin`, `Complex.exp`.
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.BitString`, and `PMF` lemmas.
- **`CslibFrontier`**:
  - `Cslib.Quantum.{ket, measureProb, pureState, IsDensityMatrix, partialTraceLeft, partialTraceRight, prodState, bell, pauliX, pauliZ, POVM, POVM.ofObservable, POVM.kronecker, unitaryEquiv, Circuit, PlacedGate, Gate.hadamardMatrix, Gate.cnotMatrix, Gate.hadamard, Gate.cnot, Gate.not}`
  - `Cslib.PCP.{QuantumStrategy, QuantumStrategy.chsh_correlation_le}`
  - `Cslib.Crypto.{Byte, FixedBytes, cbcEncryptBlocks, cbcDecryptBlocks, cbcDecryptBlocks_cbcEncryptBlocks}` and `Cslib.Crypto.SHA2.{sha256, sha256Bytes, sha256Pad, sha256Pad_length_mod, ValidSHA256Input, Word32}`
  - `Cslib.BitString.equivFin`
  - `Cslib.Probability.PMF.{entropy, entropy_nonneg, entropy_le_log_card, entropy_uniform, entropy_map_of_injective}`

## Formalization Notes

The following clarifications and compiled-source discrepancies in `main.tex` (`arXiv:2408.06964`) are resolved and formally witnessed under standard Lean axioms:

1. **Bob's third E91 measurement angle (`main.tex:606` vs. `main.tex:608`)**: Line 606 lists Bob's angles as $b_1 = \pi/4, b_2 = \pi/2, b_3 = 3\pi/2$, whereas line 608 explicitly specifies the corresponding measurement bases as $\frac{X+Z}{\sqrt{2}}, X, \frac{X-Z}{\sqrt{2}}$. Under the planar observable parameterization $O(\theta) = \cos\theta\,Z + \sin\theta\,X$ matching Alice's angles $a_1 = 0, a_2 = \pi/4, a_3 = \pi/2$, the operator $\frac{X-Z}{\sqrt{2}}$ corresponds to $\theta = 3\pi/4$, whereas $O(3\pi/2) = -X$. The formalization uses $b_3 = 3\pi/4$ to match the stated operator $\frac{X-Z}{\sqrt{2}}$ and achieve $E = -2\sqrt{2}$ (`e91CHSH_singlet`), and proves the witness `Papers.arxiv_2408_06964.e91CHSH_literal_three_pi_div_two` showing that literal $b_3 = 3\pi/2$ yields $E = 1 - \sqrt{2} \in [-2, 2]$ (failing to violate the CHSH bound).
2. **Singlet state sign and normalization parentheses (`main.tex:180, 585–586, 594`)**: Lines 180, 585–586, and 594 write $\psi_\pm = \frac{1}{\sqrt{2}}|01\rangle \pm |10\rangle$ and $\phi_\pm = \frac{1}{\sqrt{2}}|00\rangle \pm |11\rangle$ without grouping parentheses around the two kets; the formalization uses the standard unit-norm Bell states $\frac{1}{\sqrt{2}}(|01\rangle \pm |10\rangle)$ and $\frac{1}{\sqrt{2}}(|00\rangle \pm |11\rangle)$ consistent with the normalization law at `main.tex:566–571`. Moreover, while `main.tex:594` displays $\psi_\pm$, the prose at `main.tex:592` specifies the singlet state $\psi_-$. The witness `Papers.arxiv_2408_06964.e91CHSH_bellPsiPlus` confirms that $\psi_+$ yields $E = 0 \in [-2, 2]$ and positive correlation $+1$ on the matched $X$ basis $(a_3, b_2)$, whereas $\psi_-$ attains $E = -2\sqrt{2}$ and universal anti-correlation $-1$ on matched bases.
3. **SHA-256 rotation vs. logical-shift notation (`main.tex:837, 847, 852–853`)**: Lines 837 and 852–853 write $\gg$ for every shift in $\sigma_0, \sigma_1, \Sigma_0, \Sigma_1$ instead of distinguishing FIPS 180-4 circular right rotation (`ROTR`) from logical right shift (`SHR`), and line 847 writes $e = d + T_i$ in place of $e = d + T_1$. The formalization uses FIPS 180-4 SHA-256 (via `Cslib.Crypto.SHA2.sha256` and `shaRoundStep`), which also matches all six concrete SHA-256 hex digests printed in `main.tex:245–262` and `main.tex:478`. The witness `Papers.arxiv_2408_06964.sha_shift_vs_rotr_discrepancy` verifies at `x = 1 : Word32` that logical right shifts vanish while the FIPS 180-4 rotation definitions are nonzero.
4. **AES and sifting-rate notation clarifications (`main.tex:547, 750, 782–792`)**: Line 750 writes `a(x) ⊕ s(x)` for the `MixColumns` polynomial product modulo $x^4 + 1$ (described in prose at `main.tex:743` and matrix form at `main.tex:751–770`), and lines 782–792 print primed $s'_{i,c}$ on both sides of the `AddRoundKey` update equation. In Section 5 (`main.tex:547`), the prose summarizes the sifted fraction of singlet states as "around 25%"; `Papers.arxiv_2408_06964.e91_basis_pair_counts` records the exact uniform basis-grid partition ($2/9 \approx 22.2\%$ matched key pairs, $4/9$ CHSH pairs, and $3/9$ discarded pairs).
