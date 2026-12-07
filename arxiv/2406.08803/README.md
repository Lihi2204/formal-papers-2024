# Asymptotic Birkhoff-Violation in Operational Theories (`arXiv:2406.08803v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Ananya Chakraborty, Sahil Gopalkrishna Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal,
> Mir Alimuddin, and Manik Banik, *Asymptotic Birkhoff-Violation in Operational Theories:
> Thermodynamic Implications and Information Processing*, `arXiv:2406.08803v1`.

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing
`Manuscript.tex` (`arXiv:2406.08803v1`, *Asymptotic
Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information Processing*),
along with compiling counterexamples on the paper's intended domains and proved repairs.

### 1. Theorem 3 (`Manuscript.tex` lines 206–208, Appendix D lines 1320 and 1333): Bias vs. Worst-Case Success Probability

- **Compiled claim (`arXiv:2406.08803v1`)**:
  Line 207 (`Theorem 3`) states that for a state
  $\omega = (2p - 1, 2q - 1, 1)^\intercal \in \mathbf{S}_{\bm\square}$,
  $$P_\omega[\mathrm{RaRe}_{\bm\square}] = \tfrac{1}{2}\bigl(|2p - 1| + |2q - 1|\bigr) \le \max\{|2p - 1|, |2q - 1|\} = P_\omega[\mathrm{BiSto}_{\bm\square}],$$
  where $P_\omega[\mathbf{T}']$ is defined on line 205 as the optimal worst-case success probability in
  the $2 \mapsto 1$ Random Access Code. In Appendix D (lines 1320 and 1333), the inner products
  $T_{x_0 x_1}(\omega) \cdot e_{x_y}^y$ are equated with $\alpha = \tfrac{1}{2}((2p - 1) + (2q - 1))$
  and $\beta = \max\{|2p - 1|, |2q - 1|\}$ respectively.
- **Note**:
  Because $e_1 = \tfrac{1}{2}(0, 1, 1)^\intercal$, $e_2 = \tfrac{1}{2}(1, 0, 1)^\intercal$,
  $e_3 = \tfrac{1}{2}(0, -1, 1)^\intercal$, and $e_4 = \tfrac{1}{2}(-1, 0, 1)^\intercal$ (Figure 1,
  line 75), the outcome probabilities at $\omega_{x_0 x_1} = (\pm \gamma, \pm \gamma, 1)^\intercal$
  equal $\tfrac{1 + \gamma}{2}$, whereas $\alpha$ and $\beta$ are the corresponding *biases*
  $2P - 1 \in [0, 1]$ rather than the success probabilities $P \in [\tfrac{1}{2}, 1]$. Note that
  Appendix D.1 (line 1273) correctly writes the qubit worst-case success probability as
  $\tfrac{1}{2}(1 + \tfrac{1}{\sqrt{2}})$ rather than the bias $\tfrac{1}{\sqrt{2}}$.
- **Counterexample (`theorem3_literal_false_at_mixedState` in `RandomAccessCode.lean`)**:
  At the completely mixed state $\omega_m = (0, 0, 1)^\intercal = \omega(\tfrac{1}{2}, \tfrac{1}{2})$,
  every outcome of the unbiased measurements $M_{13}$ and $M_{24}$ yields probability
  $P_{\omega_m}[\mathrm{RaRe}_{\bm\square}] = P_{\omega_m}[\mathrm{BiSto}_{\bm\square}] = \tfrac{1}{2}$,
  whereas the literal expressions $\tfrac{1}{2}(|2p - 1| + |2q - 1|)$ and
  $\max\{|2p - 1|, |2q - 1|\}$ both evaluate to $0 \neq \tfrac{1}{2}$.
- **Formalized statement**:
  For all $p, q \in [0, 1]$ and $\omega = (2p - 1, 2q - 1, 1)^\intercal \in \mathbf{S}_{\bm\square}$
  (proved over all channel encodings in the class and all binary GPT measurements in `E_□` in
  `squareBit_channelRAC_raRe` and `squareBit_channelRAC_biSto`, with bias corollaries
  `squareBit_channelRAC_raRe_bias` and `squareBit_channelRAC_biSto_bias`):
  $$P_\omega[\mathrm{RaRe}_{\bm\square}] = \frac{1}{2}\left(1 + \frac{|2p - 1| + |2q - 1|}{2}\right) \le \frac{1}{2}\bigl(1 + \max\{|2p - 1|, |2q - 1|\}\bigr) = P_\omega[\mathrm{BiSto}_{\bm\square}],$$
  with equality iff $|2p - 1| = |2q - 1|$.

### 2. Theorems 4 and 5 (`Manuscript.tex` lines 214–221, Appendix E lines 1346–1459): Missing First-Quadrant Restriction

- **Compiled claim (`arXiv:2406.08803v1`)**:
  `Theorem 4` (line 215) states that for arbitrary $\omega, \omega' \in \mathbf{S}_{\bm\square}$,
  $\omega \to \omega'$ is possible under $\mathrm{BiSto}_{\bm\square}$ iff
  $\max\{p, q\} \ge \max\{p', q'\}$. `Theorem 5` (line 219) states that for arbitrary
  $\omega, \omega' \in \mathbf{S}_{\bm\square}$, $\omega \to \omega'$ is possible under
  $\mathrm{RaRe}_{\bm\square}$ iff $\max\{p, q\} \ge \max\{p', q'\}$ and $p + q \ge p' + q'$.
- **Note**:
  In Appendix E (line 1346), the proof invokes reversible dihedral operations to reduce both states
  to the first quadrant $p, q, p', q' \in [\tfrac{1}{2}, 1]$, and derives the inequalities only for
  those first-quadrant representatives. The unguarded inequalities stated in the main-text theorem
  displays are false outside the first quadrant.
- **Counterexample (`theorem4_literal_false_on_full_square` and `theorem5_literal_false_on_full_square` in `StateTransformations.lean`)**:
  Take $\omega = \omega_3 = (-1, -1, 1)^\intercal$ ($p = q = 0$) and
  $\omega' = \omega_1 = (1, 1, 1)^\intercal$ ($p' = q' = 1$). Both lie in $\mathbf{S}_{\bm\square}$,
  and the $\pi$-rotation `squareBitSignFlip false false` belongs to
  $\mathrm{RaRe}_{\bm\square} \subseteq \mathrm{BiSto}_{\bm\square}$ and maps $\omega_3 \mapsto \omega_1$,
  yet $\max\{0, 0\} = 0 < 1 = \max\{1, 1\}$ and $0 + 0 = 0 < 2 = 1 + 1$.
- **Formalized statement**:
  1. Restricting to the first quadrant $p, q, p', q' \in [\tfrac{1}{2}, 1]$, the literal criteria hold
     (`squareBit_biSto_transform_iff_firstQuadrant`, `squareBit_raRe_transform_iff_firstQuadrant`).
  2. Across all of $\mathbf{S}_{\bm\square}$ ($p, q, p', q' \in [0, 1]$), letting
     $\bar{p} := \max\{p, 1 - p\} = \tfrac{1 + |2p - 1|}{2}$ and $\bar{q} := \max\{q, 1 - q\}$, the
     exact necessary and sufficient criteria are $\max\{\bar{p}', \bar{q}'\} \le \max\{\bar{p}, \bar{q}\}$
     for $\mathrm{BiSto}_{\bm\square}$ (`squareBit_biSto_transform_iff`) and additionally
     $\bar{p}' + \bar{q}' \le \bar{p} + \bar{q}$ for $\mathrm{RaRe}_{\bm\square}$
     (`squareBit_raRe_transform_iff`).

### 3. Equation (1) / Zero-Entropy Remark (`Manuscript.tex` lines 228, 235, 237): Missing First-Quadrant Folding in $S_{vN}(\omega) := H(\max\{p, q\})$

- **Compiled claim (`arXiv:2406.08803v1`)**:
  Equation (1) (lines 228 and 235) defines $S_{vN}(\omega) := H(\eta)$ with $\eta := \max\{p, q\}$
  and claims it is a non-decreasing monotone under $\mathrm{BiSto}_{\bm\square}$ and
  $\mathrm{RaRe}_{\bm\square}$ across $\mathbf{S}_{\bm\square}$, and line 237 states that boundary
  states of $\mathbf{S}_{\bm\square}$ have zero entropy under this definition.
- **Note**:
  As in Theorems 4 and 5, $\eta = \max\{p, q\}$ omits the quadrant-folding operation
  $p \mapsto \max\{p, 1 - p\}$ outside $p, q \in [\tfrac{1}{2}, 1]$. Note that for the second
  monotone $S_{tot}(\omega) = H(p) + H(q)$, binary entropy symmetry $H(1 - x) = H(x)$ makes the
  expression invariant under quadrant reflection on all of $\mathbf{S}_{\bm\square}$, whereas
  $H(\max\{p, q\})$ is neither invariant on the boundary nor monotone outside the first quadrant.
- **Counterexample (`literal_vnEntropy_false_on_boundary_and_not_monotone` in `EntropicMonotones.lean`)**:
  At the boundary state $\omega = (-1, 0, 1)^\intercal$ ($p = 0$, $q = \tfrac{1}{2}$), $\omega$ is
  operationally pure ($e_4(\omega) = 1$), yet $H(\max\{0, \tfrac{1}{2}\}) = \log 2 > 0$. Moreover,
  a reversible symmetry maps $\omega(0, \tfrac{1}{2}) \mapsto \omega(\tfrac{1}{2}, 1)$, strictly
  decreasing $H(\max\{p, q\})$ from $\log 2$ to $0$.
- **Formalized statement**:
  Defining $S_{vN}(\omega) := H\!\bigl(\tfrac{1 + \max\{|2p - 1|, |2q - 1|\}}{2}\bigr) = H(\max\{\bar{p}, \bar{q}\})$
  (`squareBitVNEntropy`) makes $S_{vN}$ agree with $H(\max\{p, q\})$ on the first quadrant, serve
  as a non-decreasing monotone under both $\mathrm{BiSto}_{\bm\square}$ and $\mathrm{RaRe}_{\bm\square}$
  on all of $\mathbf{S}_{\bm\square}$, vanish iff $\omega$ is operationally pure (`frontier`), and
  coincide with the Short–Wehner operational measurement entropy on all of $\mathbf{S}_{\bm\square}$
  (`squareBit_measurementEntropy_eq_vnEntropy`).

### Notes on Minor Notation / Index Conventions (Non-Formalization notes)

1. In `Manuscript.tex` line 71, the text writes $p := e_1(\omega)$ and $q := e_2(\omega)$, while
   Figure 1 (line 75) explicitly defines $e_1 = \tfrac{1}{2}(0, 1, 1)^\intercal$ and
   $e_2 = \tfrac{1}{2}(1, 0, 1)^\intercal$, which evaluate to $e_1 \cdot \omega = q$ and
   $e_2 \cdot \omega = p$ on $\omega = (2p - 1, 2q - 1, 1)^\intercal$. The formalization follows the
   explicit vector definitions in Figure 1, Figure 2, and Appendices B–E.
2. In `Manuscript.tex` lines 200, 1295, and 1315, the second effect of $M_{24}$ is printed as
   $e_1^1 := e_3$ instead of $e_4$ (compare Figure 1 where $M_{24} \equiv \{e_2, e_4\}$ and
   $e_2 + e_4 = u$). The formalization uses $M_{24} = \{e_2, e_4\}$ (`squareBitM24`).

## Source & Attribution

- **Title**: *Asymptotic Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information Processing*
- **Author(s)**: Ananya Chakraborty, Sahil Gopalkrishna Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik
- **Copyright**: Copyright © 2024 Ananya Chakraborty, Sahil Gopalkrishna Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08803 (`arXiv:2406.08803v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- Every definition, proposition, theorem, remark, and appendix argument compiled in
  `Manuscript.tex` (`arXiv:2406.08803v1`) is formalized in
  `Papers/arxiv-2406.08803/` inside `namespace Papers.arxiv_2406_08803` under **standard Lean
  axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- No custom axioms or external `megatheorem` axioms are introduced.
- Three literal formulation discrepancies in `arXiv:2406.08803v1` (`Theorem 3`, `Theorem 4` &
  `Theorem 5`, and `Equation (1)` / zero-entropy boundary remark) are documented with formal
  counterexamples and proved adjusted formulations in `## Formalization Notes`; note also the informal
  index typos documented there (`e_1^1 := e_3` in `Fig. 2`/`Appendix D` and `p/q` swap in text
  vs. `Fig. 1`).

## Module Map

| Module | Contents | Source Reference |
|:--- |:--- |:--- |
| `Papers/arxiv-2406.08803.lean` | Umbrella re-exporting all modules | Full manuscript (`arXiv:2406.08803v1`) |
| `Papers/arxiv-2406.08803/GPTFramework.lean` | GPT spaces, refinements, fine-grained measurements, operational purity, Short-Wehner measurement entropy, `RaRe` & `BiSto` channels, monotones | Framework of GPT, Entropy of a GPT State, Appendix A |
| `Papers/arxiv-2406.08803/ClassicalQuantumGPT.lean` | Classical `d`-simplex GPT (`RaRe = BiSto` via Birkhoff-von Neumann, Shannon entropy) and `d`-level quantum GPT (CPTP & unitary channels, purity = rank-1 extremality, von Neumann entropy) | Introduction, Thermodynamic Implications, Entropy of a GPT State |
| `Papers/arxiv-2406.08803/SquareBit.lean` | Square-bit state/effect polytopes `S_□, E_□`, sub-normalized states, no-restriction property, fiducial incompatibility of `M₁₃` & `M₂₄` | Square-bit model, `Fig. 1`, Appendix B |
| `Papers/arxiv-2406.08803/SquareBitChannels.lean` | `6`-vertex octahedron, `36` extreme channels (`Prop. 1`, `Remark 1`, `Table 1`), `8` reversible symmetries & `16`-vertex `BiSto_□` (`Remark 2`), single-copy violation `RaRe_□ ⊂ BiSto_□` (`Theorem 1`) | Birkhoff-Violation in Non-Quantum GPTs, Appendix B (`Fig. 3`) |
| `Papers/arxiv-2406.08803/AsymptoticBirkhoff.lean` | `⊗_min` & intermediate multipartite compositions, Janotta PR-box entangled state & complete positivity of all `36` extreme channels (`Remark 3`), square-bit asymptotic Birkhoff violation (`Theorem 2`) | `Theorem 2`, Appendix B `Remark 3`, Appendix C |
| `Papers/arxiv-2406.08803/EvengonBirkhoff.lean` | `⊗_max` multipartite compositions (`minTensorGPT` & `maxTensorGPT`), symmetric `2k`-gon GPTs (`k ≥ 2`), and asymptotic Birkhoff violation in all evengon models | Appendix C (`Fig. 4`) |
| `Papers/arxiv-2406.08803/RandomAccessCode.lean` | `2 ↦ 1` RAC optimal values `1/2 < (1 + 1/√2)/2 < 1` across bit, qubit, square-bit (`Appendix D.1`), and channel-restricted square-bit RAC formulas & separation (`Theorem 3`, `Appendix D.2`, bias forms & `ωₘ` counterexample) | Implications in Information Processing, `Fig. 2`, Appendix D |
| `Papers/arxiv-2406.08803/StateTransformations.lean` | Quadrant folding, reachable polytopes `S^ω_BiSto` & `S^ω_RaRe`, first-quadrant and full-`S_□` criteria (`Theorems 4 & 5`, `Appendix E.1-E.2`), formalization notes counterexamples, and strict separation | Thermodynamic Implications, Appendix E (`Figs. 5-6`) |
| `Papers/arxiv-2406.08803/EntropicMonotones.lean` | Majorization & Schur-concavity (`Appendix E.3`), monotones `S_vN` & `S_tot`, formalization note counterexample, operational purity = `frontier` = `{S_vN = 0}`, and Short-Wehner measurement entropy coincidence on `squareBitGPT` | Thermodynamic Implications, Entropy of a GPT State, Appendix E.3 |
