# Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, number-theoretic algorithms,
32-bit RNS prime-system constructions, signed Montgomery arithmetic, lazy reduction bounds,
and kernel-fusion algebraic equivalences in Wonseok Choi, Jongmin Kim, and Jung Ho Ahn,
*Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
(`arXiv:2407.13055`, `main.tex`).

## Source & Attribution

- **Title**: *Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
- **Author(s)**: Wonseok Choi, Jongmin Kim, Jung Ho Ahn
- **Copyright**: Copyright © 2026 Wonseok Choi, Jongmin Kim, Jung Ho Ahn
- **Source**: https://arxiv.org/abs/2407.13055 (`arXiv:2407.13055`); DOI: https://doi.org/10.1145/3760250.3762223
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic identities, number-theoretic
observations, algorithm specifications, range/overflow invariants, and operational-sequence
equivalences in Sections 2--6 of `arXiv:2407.13055`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical GPU timing measurements,
roofline plots, C++/CUDA implementation metrics, and workload accuracy benchmarks in Sections 6--7
are hardware/experimental evaluations outside formalization scope.

The formalization builds directly on canonical upstream carriers from `CslibFrontier` and
`Mathlib`:
- `Cslib.Negacyclic` (`CslibFrontier.Foundations.Algebra.Negacyclic`) and
  `Cslib.Crypto.negacyclicEquiv` (`CslibFrontier.Crypto.Computational.SIS.Polynomial`) for
  the cyclotomic polynomial ring $\mathcal{R}_Q = \mathbb{Z}_Q[X]/(X^N + 1)$,
- `Cslib.dft` (`CslibFrontier.Foundations.Algebra.DFT`) and `IsPrincipalRoot`
  (`CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal`) for the negacyclic NTT/INTT
  isomorphism,
- `Cslib.BitString.lowBits` and `Cslib.BitString.binaryValue`
  (`CslibFrontier.Foundations.Data.BitString.List.Binary`) for fixed-width bit-reversal in EOT,
- `ZMod.chineseRemainder` (`Mathlib.Data.ZMod.Basic`) and `ZMod.valMinAbs`
  (`Mathlib.Data.ZMod.ValMinAbs`) for RNS decomposition and centered basis conversion.

## Module Structure

- `Papers/arxiv_2407_13055.lean`: public umbrella re-exporting all modules under
  `namespace Papers.arxiv_2407_13055`.
- `Papers/arxiv_2407_13055/CkksRns.lean`: cyclotomic ring `CkksRing`, CKKS encryption and
  homomorphic operations (`HAdd`, `PAdd`, `PMult`, `HMult` tensor + relinearization),
  post-rescaling scale formula, RNS CRT ring isomorphism, standard and centered BConv (Eq. (2)),
  and the Algorithm 1 truncated-loop counterexample.
- `Papers/arxiv_2407_13055/NttAutomorphism.lean`: NTT prime root existence (Eq. (3)), negacyclic
  NTT/INTT ring isomorphism, ModSwitch (Algorithm 1), automorphism permutation $\phi_r$ (Eq. (4))
  and its intertwining with the algebraic Galois automorphism $X \mapsto X^{5^r}$, plus OT and
  EOT twiddle factor generation identities.
- `Papers/arxiv_2407_13055/PrimeSystem2530.lean`: prime scarcity for double rescaling at
  $N = 2^{16}$ (`786433` unique below $2^{20}$), 25-30 prime system rescaling cycles (Table 2
  and scales $2^{30}$--$2^{50}$), scale-divergence bounds within $[2^{39.9}, 2^{40.1}]$,
  bootstrapping double rescaling with zero modulus gap and `evk` divisibility, and the
  inverted-terminal data layout.
- `Papers/arxiv_2407_13055/SignedMontgomery.lean`: 32-bit signed Montgomery reduction
  (Algorithm 2) over both `ℤ` and hardware `Int64`/`Int32`, boundary sharpness, Montgomery
  multiplication closure, and SMR-based lazy BConv accumulation (8-product initial batch,
  repeated $\pm 2^{32} p$ range adjustment + 4-product batches, zero 64-bit signed overflow).
- `Papers/arxiv_2407_13055/KernelFusion.lean`: rational rescaling exactness and centered rounding
  bound, sequential fusion `Seq.2` (constant absorption & Montgomery elimination) and `Seq.3`
  (limb-split `Q_add` reordering), parallel fusion `Par.4` (Eq. (5) automorphism accumulation),
  and merged complex bootstrapping for pairs of real vectors.
- `Papers/arxiv_2407_13055/Witnesses.lean`: unconditional non-degenerate joint witnesses on real
  32-bit NTT primes for $N = 2^{16}$, a full $N = 4$ two-limb pipeline, and a concrete
  level $3 \to 2$ scale-divergence instance.

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Content | Key Lean Declarations (`Papers.arxiv_2407_13055.*`) |
| :--- | :--- | :--- |
| §2.1, Table 1 (`L257, 316`) | Cyclotomic ring $\mathcal{R}_Q = \mathbb{Z}_Q[X]/(X^N+1)$ | `CkksRing`, `ckksRingEquivAdjoinRoot` |
| §2.1, Eq. (1) (`L263--275`) | CKKS encryption & `HAdd`/`PAdd`/`PMult`/`HMult` | `CkksCiphertext`, `decrypt_encrypt`, `decrypt_hadd`, `decrypt_padd`, `decrypt_pmult`, `decrypt_hmultTensor`, `decrypt_relinearized` |
| §2.1 (`L284--300`) | RNS decomposition $\mathcal{R}_Q \simeq \prod_j \mathcal{R}_{q_j}$ | `zmodRnsEquiv`, `rnsEquiv` |
| §2.1 (`L336`) | Rescaling scale update $\Delta' = \Delta^2 / (Q/Q')$ | `rescaledScale`, `rescaledScale_eq_mul_div`, `rescaledScale_eq_self` |
| §2.2, Eq. (2) (`L361`) | Basis conversion (standard & centered BConv) | `bconvLift`, `bconv`, `bconvLift_modEq`, `bconvLift_lt_mul_prod`, `bconvCenteredLift_modEq`, `two_mul_abs_bconvCenteredLift_lt` |
| §2.2, Eq. (3) (`L365--374`) | NTT prime condition $q_i \equiv 1 \pmod{2N}$ & NTT/INTT | `exists_primitive_root_of_nttPrime`, `negacyclicNTT`, `negacyclicINTT`, `negacyclicNTT_mul`, `negacyclicNTTEquiv` |
| §2.2, Eq. (4) (`L376--383`) | Automorphism $\phi_r(i)$ & Galois intertwining | `automorphismIdx`, `automorphismPerm`, `automorphismPerm_symm`, `five_pow_half_modEq_one`, `galoisAut`, `negacyclicNTT_galoisAut` |
| §2.3, Alg. 1 (`L393--413`) | ModSwitch routine `INTT → BConv → NTT` | `modSwitch`, `modSwitch_correct`, `alg1_truncated_bconv_const_counterexample` |
| §3.1 (`L490`) | Prime scarcity below $2^{20}$ for $N = 2^{16}$ | `prime_786433`, `ntt_prime_lt_two_pow_twenty_unique`, `card_ntt_primes_lt_two_pow_twenty` |
| §3.2, Table 2 (`L522--552`) | 25-30 prime system, cycles for $2^{30}$--$2^{50}$, scale bound | `tauCount40`, `qCount40`, `bitWidth_40`, `rescaling_cycle_40`, `table2_nonboot_exact`, `exists_schedule_le_five_terminal`, `scale_divergence_within_tenth_bit` |
| §3.2, Table 2 (`L561--570`) | Bootstrapping double rescaling & zero modulus gap | `fullTauCount`, `fullQCount`, `table2_boot_exact`, `boot_level_bitWidth_step`, `zero_modulus_gap`, `evk_modulus_divisibility` |
| §3.3 (`L574--584`) | Inverted-terminal data layout | `invertedTerminalLayout`, `invertedTerminalLayout_level3_example`, `invertedTerminalLayout_eq_slice`, `invertedTerminalLayout_getElem` |
| §4.1, Alg. 2 (`L599--618`) | 32-bit signed Montgomery reduction (SMR) | `smr32`, `smr32_exact_eq`, `smr32_modEq`, `smr32_zmod_eq`, `smr32_bounds`, `smr32_montMul_closed`, `smr32_upper_boundary_sharp`, `smr32Hw`, `smr32Hw_toInt_eq_smr32` |
| §4.2 (`L655--670`) | SMR-based lazy reduction for BConv | `bconvLazyProduct_bounds`, `bconvLazy_eight_sum_bounds`, `adjustRange32`, `bconvLazy_four_more_bounds`, `lazyBConvAcc_correct`, `lazyBConvSmr_correct`, `unsigned_vs_signed_product_width` |
| §4.2 (`L705--727`) | OT & extended OT (EOT) twiddle generation | `bitRev`, `ot_factorization`, `bitRev_two_mul`, `eot_squaring_step`, `eot_three_stage`, `eot_iterated_sq` |
| §5.1 (`L775--789`) | Rational rescaling & sequential fusion `Seq.2`/`Seq.3` | `rationalRescale_exact`, `rationalRescale_centered_bconv_error`, `seqFusion2_intt_bconv_eq`, `seqFusion3_rescale_limbs_eq` |
| §5.2, Eq. (5) (`L807--813`) | Parallel fusion `Par.4` automorphism accumulation | `applyAuto`, `parFusion4_automorphism_sum_eq`, `parFusion4_galois_ntt_eq` |
| §6 (`L855`) | Merged real bootstrapping via complex packing | `packRealPair`, `mergedRealBts_recover_re`, `mergedRealBts_recover_im`, `mergedRealBts_error_bounds` |

## Formalization Notes

1. **Algorithm 1 (`main.tex:399-407`, `arXiv:2407.13055`) limb-count and loop-bound notation:**
   Lines 399--400 print the input/output dimensions as $a[\alpha][N] \in \mathcal{R}_Q$ and
   $\hat{a}[L][N] \in \mathcal{R}_P$, whereas line 401 allocates $temp[L][N]$ and
   $\hat{a}[\alpha][N]$ and lines 406--407 iterate $i \in \{0, \dots, \alpha - 1\}$ and
   $j \in \{0, \dots, L - 1\}$ (consistent with $Q = \prod_{j=0}^{L-1} q_j$ and
   $P = \prod_{i=0}^{\alpha-1} p_i$ in Section 2.1 and Eq. (2)). In addition, line 403 prints the
   BConv constant-multiplication loop bound as `for j := 0 to α - 1` rather than `L - 1`. When
   $\alpha < L$, omitting indices $\alpha \le j < L$ leaves those limbs unscaled by
   $(Q/q_j)^{-1} \bmod q_j$ and breaks CRT congruence; the compiling counterexample
   `Papers.arxiv_2407_13055.alg1_truncated_bconv_const_counterexample` demonstrates this for
   $L = 2$, $\alpha = 1$, $q = [3, 5]$, $p = [7]$, $a = [1, 1]$ (giving lift $13 \equiv 3 \not\equiv 1 \pmod 5$
   and $6 \not\equiv 2 \pmod 7$). `Papers.arxiv_2407_13055.modSwitch` implements the intended full
   $0 \le j < L$ loop matching Eq. (2) (`main.tex:361`).

2. **Section 4.2 (`main.tex:665`, `arXiv:2407.13055`) BConv matrix constant notation:**
   Line 665 writes $(Q/q_j)^{-1} \bmod p_i$ for the second factor of the BConv matrix product,
   whereas Eq. (2) (`main.tex:361`) and Algorithm 1 line 6 (`main.tex:408`) use $(Q/q_j) \bmod p_i$
   (with $(Q/q_j)^{-1} \bmod q_j$ already applied to $temp[j]$). The lazy-reduction range analysis
   in `Papers.arxiv_2407_13055.bconvLazyProduct_bounds` and `lazyBConvSmr_correct` holds for any
   centered matrix constants in $(-p_i/2, p_i/2)$, including Montgomery-scaled
   $(Q/q_j) \cdot 2^{32} \bmod p_i$ (`main.tex:784`).

3. **Section 4.2 (`main.tex:667`, `arXiv:2407.13055`) range-adjustment endpoint:**
   Adjusting an accumulator $S \in (-2^{32} p_i, 2^{32} p_i)$ by $\pm 2^{32} p_i$ maps into the
   half-open interval $[-2^{31} p_i, 2^{31} p_i)$ (the boundary value $S = -2^{31} p_i$ shifts to
   $+2^{31} p_i$ under $+2^{32} p_i$). This matches Algorithm 2's half-open input range
   $[-p_i \cdot 2^{31}, p_i \cdot 2^{31})$ (`main.tex:611`), and adding up to four strictly
   centered products in $(-2^{29} p_i, 2^{29} p_i)$ still remains strictly inside
   $(-2^{32} p_i, 2^{32} p_i) \subseteq (-2^{63}, 2^{63})$, as proved in
   `Papers.arxiv_2407_13055.adjustRange32_bounds` and `bconvLazy_four_more_bounds`.

4. **Section 5.1 (`main.tex:777`, `arXiv:2407.13055`) level-2 target modulus typo:**
   Line 777 prints $\tau_3 \tau_2 \tau_1 \tau_1 q_0$ for the level-2 target modulus of the
   level $3 \to 2$ rescaling example, where Table 2 (`main.tex:531-532`) and Section 3.3
   (`main.tex:581`) use the four distinct terminal primes $\tau_3 \tau_2 \tau_1 \tau_0 q_0$.
   `Papers.arxiv_2407_13055.rationalRescale_exact` and `seqFusion3_rescale_limbs_eq` formalize
   the general pairwise-coprime decomposition $Q_{\mathrm{new}} = Q_{\mathrm{add}} \cdot Q_{\mathrm{keep}}$.
