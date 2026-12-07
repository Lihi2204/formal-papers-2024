# OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in Recurrent Neural Network

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi Weng, and Jian Weng,
*OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in
Recurrent Neural Network* (`arXiv:2403.00239`).

All declarations live in `namespace Papers.arxiv_2403_00239` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical
`Mathlib`, `Cslib`, and `CslibFrontier` carriers (`ZMod`, `Real.exp`, `Real.sigmoid`,
`Real.tanh`, `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme`,
`Cslib.ProbComp.sampleAdditiveShares`, and `Cslib.Crypto.Protocols.MPC`).

**Scope:** Every mathematical definition, algebraic identity, fixed-point precision/ULP bound,
2-party protocol construction, correctness theorem, hybrid-model semi-honest privacy proof,
Table 6 building-block count, communication complexity formula, and 64-bit ring bound in
`main.tex` is formalized. Empirical C++/EzPC LAN/WAN latency,
measured traffic, and FastGRNN Google-30 accuracy tables (§6.3–§6.5) are experimental system
benchmarks rather than mathematical theorems. For Algorithm 4 (`F_Tanh`, `main.tex:724-725, 729`),
see [Formalization Notes](#formalization-notes) below for the formalized parity analysis of the
unmodified output share `[y]_2 = 2 · [z]_2`, the exact doubled-share security theorem, and the
zero-share refresh repair restoring uniform-share privacy.

## Source & Attribution

- **Title**: *OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in Recurrent Neural Network*
- **Author(s)**: Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi Weng, Jian Weng
- **Copyright**: Copyright © 2024 Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi Weng, Jian Weng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00239 (`arXiv:2403.00239v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2403_00239/FixedPoint.lean`: §3.1 fixed-point representation (`fix`, `msb`,
  `sfp`, `rev`), §3.2 ULP distance/integer error metrics, §3.3 2-out-of-2 additive and Boolean
  secret sharing (`wrap`, `reconstAdd`, `reconstBool`, instantiated via
  `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme 1` and bridged to
  `Cslib.ProbComp.sampleAdditiveShares 2`), §4.1 Eq. 9 signed-share reconstruction, and exact
  local doubling/rescaling lemmas (`liftDouble`, `sfp_two_mul_same_ring`,
  `rev_two_mul_sub_fix_one`).
- `Papers/arxiv_2403_00239/Activations.lean`: §4.1 and §4.2 divide-and-conquer exponential
  decompositions, local factorizations, modular cancellation identities, analytical ULP bounds
  (`exp_ulp_le_six`, `expn_ulp_le_one`), §4.3 sigmoid symmetry, fine-tuning error bound
  (`≤ 2^(-s)/4`), zero-overflow `negx`, `F_Rec` domain range `[1, 2)`, and §4.4 `tanh`
  identities.
- `Papers/arxiv_2403_00239/ExpProtocols.lean`: reusable 2-party additive-sharing privacy lemmas,
  full `CslibFrontier.Crypto.Protocols.MPC` formalizations of Algorithm 1 (`F_exp`) and
  Algorithm 2 (`F_expn`) with exact correctness and `PerfectSemiHonestPrivateProper` proofs, and
  explicit no-overflow ring-to-ULP bridge theorems (`expProtocol_ulp_le_six`,
  `expnProtocol_ulp_le_one`).
- `Papers/arxiv_2403_00239/SigmoidTanhProtocols.lean`: full `CslibFrontier.Crypto.Protocols.MPC`
  formalizations of Algorithm 3 (`F_sigmoid`, correctness and exact hybrid-model privacy),
  Algorithm 4 (`F_Tanh`, correctness, marginal view independence, exact doubled-share privacy,
  parity non-uniformity & `1 / 2`-advantage disproof against uniform-share ideal functionality),
  and the zero-share refresh repair (`tanhProtocolRefreshed`).
- `Papers/arxiv_2403_00239/Complexity.lean`: exact Table 6 building-block counts directly on the
  formal schedules, §3.5/§6.2 communication bit formulas (including Algorithm 2 `F_CrossTerm`
  operand bitwidth bounds `expLocalB_val_lt_pow`, `expLocalC_val_lt_pow`) and SIRNN comparisons,
  §6.1 signed input range and 64-bit ring overflow bounds, and unconditional non-degenerate
  intended-domain joint-hypothesis witnesses (`s = 16, l = 20`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2403_00239` |
| :--- | :--- |
| §3.1 Eqs. 1–4 (`equ:Fix`, `equ:msb`, `equ:sfp`, `equ:rev`, lines 245–280) | `fix`, `msb`, `sfp`, `rev`, `sfp_bounds`, `msb_eq_one_iff_rev_neg`, `msb_eq_zero_iff_rev_nonneg`, `sfp_fix_of_bounds`, `rev_fix_of_bounds`, `rev_fix_one` |
| §3.2 ULP error metric (lines 284–286) | `ulpDist`, `ulpIntError` |
| §3.3 Eqs. 5–7 (`wrap`, `equ:Reconst`, `equ:Reconstb`, lines 291–317) | `wrap`, `reconstAdd`, `reconstBool`, `reconstAdd_val_eq`, `additiveSharingScheme`, `additiveSharingScheme_correct`, `additiveSharingScheme_private`, `booleanSharingScheme`, `booleanSharingScheme_correct`, `booleanSharingScheme_private` |
| §4.1 Eq. 9 (`equ:rev1`, lines 377–384) | `rev_reconstAdd_eq` |
| §4.1 Table 2 & Eqs. 10–12 (`tab:sfpcase`, `equ:revsegment0`, `equ:Exponent`, `equ:ExponentOpt`, lines 389–449) | `rev_piecewise`, `exp_rev_eq_indicator`, `exp_rev_eq_opt`, `exp_factorization_two_L`, `exp_factorization_L`, `exp_factorization_zero` |
| §4.1 Algorithm 1 (`alg:Exponential`, lines 455–484) | `expLocalA`, `expLocalB`, `expLocalC`, `expRstRing_eq_selected`, `expSpec`, `expWorld`, `expSchedule`, `expProtocolTarget`, `expFunctionality`, `expProtocol`, `expProtocol_correct`, `expProtocolTarget_val_eq_expTruncApprox`, `sfp_expProtocolTarget_eq_expTruncApprox`, `expProtocol_ulp_le_six`, `expSim`, `perfectSemiHonestPrivateProper_expProtocol`, `expProtocol_semiHonestAdvantage_eq_zero` |
| §4.2 Table 3 & Eqs. 13–15 (`tab:sfpcase2`, `equ:rev2`, `equ:Exponentn`, `equ:ExponentnOpt`, lines 492–534) | `rev_neg_eq`, `exp_rev_neg_eq_indicator`, `exp_rev_neg_eq_opt` |
| §4.2 Algorithm 2 (`alg:ExponentialN`, lines 539–562) | `expnRstRing_eq_selected`, `expnSpec`, `expnWorld`, `expnSchedule`, `expnProtocolTarget`, `expnProtocolTarget_eq_expProtocolTarget`, `expnFunctionality`, `expnProtocol`, `expnProtocol_correct`, `expnProtocolTarget_val_eq_expnTruncApprox`, `sfp_expnProtocolTarget_eq_expnTruncApprox`, `expnProtocol_ulp_le_one`, `expnSim`, `perfectSemiHonestPrivateProper_expnProtocol`, `expnProtocol_semiHonestAdvantage_eq_zero` |
| §4.3 Eqs. 16–21 (`equ:sigmoid`, `equ:SigmoidPiece`, `equ:SigmoidOpt1`, `equ:SigmoidOpt1-1`, `equ:SigmoidOpt2`, `equ:negx`, lines 568–655) | `one_add_exp_neg_mem_Ico`, `one_add_exp_mem_Ico`, `sigmoid_piecewise_sirnn`, `sigmoid_piecewise_symmetry`, `sigmoid_piecewise_two_branch`, `sigmoidApprox`, `sigmoidApprox_error_bounds`, `negx`, `negx_eq_mux_formula`, `sfp_negx_eq`, `rev_negx_eq`, `rev_negx_neg`, `msb_negx_eq_one`, `sigmoidApprox_rev_eq_negx`, `rec_input_in_range`, `sigmoid_output_mux_formula` |
| §4.3 Algorithm 3 (`alg:Sigmoid`, lines 668–698) | `sigmoidSpec`, `sigmoidWorld`, `sigmoidSchedule`, `sigmoidProtocolTarget`, `sigmoidFunctionality`, `sigmoidProtocol`, `sigmoidProtocol_correct`, `sigmoidSim`, `perfectSemiHonestPrivateProper_sigmoidProtocol`, `sigmoidProtocol_semiHonestAdvantage_eq_zero` |
| §4.4 Tanh identities (lines 704–707) | `tanh_eq_one_sub_exp_div`, `tanh_eq_two_mul_sigmoid_sub_one`, `liftDouble`, `sfp_liftDouble`, `rev_liftDouble`, `sfp_two_mul_same_ring`, `rev_two_mul_same_ring`, `rev_two_mul_sub_fix_one` |
| §4.4 Algorithm 4 (`alg:Tanh`, lines 710–729) | `tanhSpec`, `tanhWorld`, `tanhSchedule`, `tanhLocalPost`, `tanhProtocolTarget`, `tanhUniformFunctionality`, `tanhDoubledFunctionality`, `tanhProtocol`, `tanhProtocol_correct`, `tanhProtocol_view_indep`, `perfectSemiHonestPrivateProper_tanhDoubled`, `tanhProtocol_party1_output_even`, `tanhProtocol_output_not_uniform`, `tanhProtocol_parity_advantage`, `tanhProtocol_not_private_uniform`, `tanhProtocolRefreshed`, `tanhProtocolRefreshed_correct`, `perfectSemiHonestPrivateProper_tanhProtocolRefreshed` |
| §5 & §6.1 Tables 4–5 analytical ULP bounds & 64-bit ring constraints (lines 768–802, 854–858, 903–904) | `expTruncApprox`, `exp_trunc_le_floor`, `exp_trunc_gt_lower`, `exp_ulp_le_six`, `expnTruncApprox`, `expn_ulp_le_one`, `rev_mem_Ico_neg_eight_eight`, `ring64_bound_exp_iff`, `ring64_bound_expn_iff` |
| §3.5 & §6.2 Table 6 building-block counts & communication formulas (lines 334–351, 912–955) | `countOracleRounds`, `expSchedule_counts`, `expnSchedule_counts`, `sigmoidSchedule_counts`, `tanhSchedule_counts`, `expn_blocks_opaf_lt_sirnn`, `sigmoid_blocks_opaf_lt_sirnn`, `expLocalB_val_lt_pow`, `expLocalC_val_lt_pow`, `commMsb`, `commMsbToWrap`, `commMux`, `commMuxCryptflow`, `commAnd`, `commCrossTerm`, `commCrossTerm_eq_rat`, `commMult`, `commB2A`, `commTR`, `commDigDec`, `commLUT`, `commMux_lt_cryptflow`, `commSigmoidWrapper_opaf_lt_sirnn`, `commExpnOpaf`, `commExpn_opaf_lt_sirnn_s16`, `commExpn_opaf_worstCase_lt_sirnn_s16` |
| Intended-domain joint-hypothesis witnesses (`s = 16, l = 20`) | `nonvacuity_exp_ulp`, `nonvacuity_expn_ulp`, `nonvacuity_exp_protocol_ulp`, `nonvacuity_expn_protocol_ulp`, `nonvacuity_sigmoid_and_rec`, `nonvacuity_tanh_disproof_and_repair` |

## Formalization Notes

1. **Output-share parity in Algorithm 4 (`alg:Tanh`, `main.tex:724-725, 729`, `arXiv:2403.00239`):**
   In Step 3 of Algorithm 4 (`main.tex:724-725`), $P_1$ sets $[y]_1 = 2 \cdot [z]_1 - \mathsf{Fix}(1, s)$
   and $P_2$ sets $[y]_2 = 2 \cdot [z]_2$ in $\mathbb{Z}_{2^{\mathrm{bw}}}$, and the accompanying
   security paragraph (`main.tex:729`) states that *"$[y]_i$ is randomly uniform, so that the
   $\mathcal{F}_{\mathsf{Tanh}}$ is as safe as $\mathcal{F}_{\mathsf{sigmoid}}$"*.
   Over $\mathbb{Z}_{2^{\mathrm{bw}}}$ for every $\mathrm{bw} \ge 1$, multiplication by $2$ maps
   $\mathbb{Z}_{2^{\mathrm{bw}}}$ onto its index-$2$ subgroup of even residues, so party $P_2$'s
   output share $[y]_2 = 2 \cdot [z]_2$ is always even (`tanhProtocol_party1_output_even`), assigns
   probability $0$ to $1 \in \mathbb{Z}_{2^{\mathrm{bw}}}$, and is therefore not uniformly
   distributed (`tanhProtocol_output_not_uniform`). Consequently, the single-bit parity
   distinguisher `tanhParityDistinguisher` achieves exact distinguishing advantage $1/2$ between
   Algorithm 4 and the standard uniform-share ideal functionality `tanhUniformFunctionality` for
   every coalition $I$, every simulator $S$, and every input $x$ (`tanhProtocol_parity_advantage`),
   ruling out `PerfectSemiHonestPrivateProper` against `tanhUniformFunctionality`
   (`tanhProtocol_not_private_uniform`).
   - **What Algorithm 4 does satisfy as written:** For every proper coalition $I \ne \mathrm{univ}$,
     the coalition's marginal view distribution is uniform and independent of the honest party's
     input (`tanhProtocol_view_indep`), and the protocol satisfies exact
     `PerfectSemiHonestPrivateProper` against the doubled-share ideal functionality
     `tanhDoubledFunctionality` (`perfectSemiHonestPrivateProper_tanhDoubled`, proved by pairing
     each even output share with a single uniform high-bit preimage coin in `tanhDoubledSim`).
   - **Sharp repair:** Adding one zero-share refresh call (`tanhProtocolRefreshed`, adding fresh
     uniform shares of $0 \in \mathbb{Z}_{2^{\mathrm{bw}}}$ to the locally doubled outputs)
     preserves exact output correctness (`tanhProtocolRefreshed_correct`) and restores exact
     `PerfectSemiHonestPrivateProper` against the standard uniform-share functionality
     `tanhUniformFunctionality` (`perfectSemiHonestPrivateProper_tanhProtocolRefreshed`). All
     disproof and repair theorems are jointly witnessed on concrete benchmark parameters
     ($s = 16, l = 20, \mathrm{bw} = 18$) by `nonvacuity_tanh_disproof_and_repair`.

2. **Overflow conventions, operand bitwidths, and minor source notation notes (`arXiv:2403.00239`):**
   - In Algorithm 4 Step 1 (`main.tex:721`), local doubling $2 \cdot [x]_i$ in the same ring
     $\mathbb{Z}_{2^l}$ agrees with $2 \cdot \mathsf{sfp}(x)$ whenever
     $-2^{l-2} \le \mathsf{sfp}(x) < 2^{l-2}$ (`sfp_two_mul_same_ring`, `rev_two_mul_same_ring`),
     while lifting to $\mathbb{Z}_{2^{l+1}}$ via `liftDouble` avoids overflow across the entire
     input domain (`sfp_liftDouble`, `rev_liftDouble`).
   - In Algorithm 2 (`main.tex:548-551`), Table 6 omits a closed-form communication formula.
     Because $[x]_i \in [0, 2^{s+4})$ for $l = s + 4$, the first operand
     $a_i = \mathsf{Fix}(e^{([x]_i - L/2)/2^s}, s')$ satisfies $a_i < e^8 \cdot 2^{s'} < 2^{s'+12}$
     (`expLocalB_val_lt_pow`), requiring bitwidth $(s' + 12, s' + 12)$ in its $\mathcal{F}_{\mathsf{CrossTerm}}$
     call, while $b_i = \mathsf{Fix}(e^{([x]_i - L)/2^s}, s') < 2^{s'}$ (`expLocalC_val_lt_pow`)
     uses $(s', s')$; `commExpnOpaf` models these exact widths and still achieves strict savings
     over SIRNN at $s = 16$ (`commExpn_opaf_lt_sirnn_s16`, and even with both calls at
     $(s' + 12, s' + 12)$ in `commExpn_opaf_worstCase_lt_sirnn_s16`).
   - In `main.tex:476-477` (Algorithm 1 Steps 4–5), the Boolean-shared expressions
     $\langle \mathsf{wrap} \oplus \mathsf{msb} \rangle_i$ and
     $\langle \mathsf{wrap} \& \mathsf{msb} \rangle_i$ are typeset with arithmetic brackets
     $[\cdot]_i$; in `main.tex:616` (Eq. `equ:SigmoidOpt1-1`), the condition $x_f \le 0$ is a
     typographical slip corrected to $x_f \ge 0$ in the prose at line 629; in `main.tex:721`
     (Algorithm 4 Step 1), the second assignment writes $P_1$ where $P_2$ is intended; and
     the equation label `equ:msb` appears on both lines 256 and 292.
