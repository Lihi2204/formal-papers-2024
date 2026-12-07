# Quantum $U$-channels on $S$-spaces (`arXiv:2404.18160v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled TeX of `main.tex` (`arXiv:2404.18160v1`, `2024-04-28`). For each discrepancy, both the literal source formula and the mathematically sound amended statement are formalized, and explicit counterexample proofs are checked in `Papers/arxiv-2404.18160/ErrataWitnesses.lean`.

---

### 1. Definition 1.6 (line 195): $(U_1, U_2)$-Hermitian Adjoint Identity

- **Source location**: `main.tex`, Definition 1.6, line 195 (`\psi(U_1 V^* U_1^*) = U_2 \psi(V^*) U_2^*`).
- **Note**: For a completely $(U_1, U_2)$-positive map $\psi(V) = U_2 \phi(U_1^* V)$ (where $\phi$ is completely positive and hence $*$-preserving, $\phi(X^*) = \phi(X)^*$), direct computation gives
  $$\psi(U_1 V^* U_1) = U_2 \phi(V^* U_1) = U_2 \phi(U_1^* V)^* = U_2 \psi(V)^* U_2,$$
  not $\psi(U_1 V^* U_1^*) = U_2 \psi(V^*) U_2^*$, whenever $U_1$ or $U_2$ is not self-adjoint ($U_i^* \neq U_i$).
- **Formalization & Counterexample**:
  - `Defs.lean` defines both `IsU1U2HermitianLit` (literal line 195) and `IsU1U2Hermitian` (amended identity $\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$).
  - `ErrataWitnesses.lean` (`erratum1_isU1U2Hermitian`, `erratum1_not_isU1U2HermitianLit`) exhibits $\psi(X) = U_2 R^* X R$ on $B(\mathbb{C}^2)$ with $U_1 = I$, $U_2 = \mathrm{diag}(1, i)$, and $R = |e_0\rangle\langle e_0 + e_1|$, which satisfies `IsU1U2Hermitian 1 U₂ ψ` while failing `IsU1U2HermitianLit 1 U₂ ψ` at $V = I$.

---

### 2. Proposition 4.1(3) (line 409): Missing $U^*$ Cancellation in Rank-One Zero-Set Formula

- **Source location**: `main.tex`, Proposition 4.1(3), line 409 (`\{h \in \mathcal{H} : \psi(|U h\rangle\langle h|) = 0\} = \bigcap_i \ker(R_i^* U^*)`).
- **Note**: Because $\mathrm{ran}(|U h\rangle\langle h|) = \mathbb{C} \cdot U h$, Proposition 4.1(2) ($\psi(X) = 0 \iff \mathrm{ran}(X) \subseteq \bigcap_i \ker(R_i^* U^*)$) evaluates at $X = |U h\rangle\langle h|$ to
  $$U h \in \bigcap_i \ker(R_i^* U^*) \iff \forall i,\; R_i^* U^* (U h) = R_i^* h = 0 \iff h \in \bigcap_i \ker(R_i^*).$$
  Writing $\bigcap_i \ker(R_i^* U^*)$ leaves an uncancelled factor of $U^*$.
- **Formalization & Counterexample**:
  - `Nilpotent.lean` (`setOf_krausUOp_rankOneU_eq_zero`) proves $\{h \in \mathcal{H} \mid \psi(|U h\rangle\langle h|) = 0\} = \bigcap_i \ker(R_i^*)$.
  - `ErrataWitnesses.lean` (`erratum2_krausUOp_rankOneU_eq_zero`, `erratum2_not_mem_ker_star_mul_star`) takes the swap unitary $U(x_0, x_1) = (x_1, x_0)$ and $R = |e_0\rangle\langle e_0|$ on $\mathbb{C}^2$, showing $\psi(|U e_1\rangle\langle e_1|) = 0$ while $e_1 \notin \ker(R^* U^*)$.

---

### 3. Definition 5.1(2) & Proposition 5.5 (lines 466–468, 495–505): Trace Preservation vs. $U$-Trace Preservation

- **Source location**: `main.tex`, Definition 5.1(2) (lines 466–468, defining quantum $(U_A, U_B)$-channels as $(U_A, U_B)$-CP and literally trace-preserving $\mathrm{Tr}(\psi(V)) = \mathrm{Tr}(V)$) and Proposition 5.5 (lines 495–505, claiming $\psi(\rho)$ is a quantum $U_B$-state for every quantum $U_A$-state $\rho$).
- **Note**: A quantum $U_A$-state $\rho$ is normalized by $\mathrm{Tr}(U_A^* \rho) = 1$, not $\mathrm{Tr}(\rho) = 1$. Under $\psi(V) = U_B \phi(U_A^* V)$ with $\phi$ trace-preserving, one has $\mathrm{Tr}(U_B^* \psi(V)) = \mathrm{Tr}(\phi(U_A^* V)) = \mathrm{Tr}(U_A^* V)$ ($U$-trace preservation), whereas literal trace preservation $\mathrm{Tr}(\psi(V)) = \mathrm{Tr}(V)$ is incompatible with Proposition 5.5 for general $(U_A, U_B)$ such as $(U_1, I)$ (even though special cases such as rank-one channels $\psi(V) = \mathrm{Tr}(V) E_{00}$ for $U_A = I$, $U_B = \mathrm{diag}(1, i)$ can satisfy `IsQuantumUChannelLit` and preserve quantum $U$-states).
- **Formalization & Counterexample**:
  - `Channels.lean` defines both `IsQuantumUChannelLit` (literal trace preservation) and `IsQuantumUChannel` (repaired $(U_A, U_B)$-trace preservation $\mathrm{Tr}(U_B^* \psi(V)) = \mathrm{Tr}(U_A^* V)$), and proves Proposition 5.5 (`IsQuantumUChannel.map_isQuantumUState`) and the Kraus $U$-channel characterization (`isQuantumUChannel_iff_exists_krausU`).
  - `ErrataWitnesses.lean` (`erratum3_exists_isQuantumUChannel`, `erratum3_quantumUChannelLit_fails_prop5_4`) proves that `uTwist unitaryU1 1 LinearMap.id` is a quantum $(U_1, I)$-channel under `IsQuantumUChannel`, while every map $\psi$ satisfying `IsQuantumUChannelLit unitaryU1 1 ψ` maps the quantum $U_1$-state $\rho = i E_{11}$ to an operator with trace $i \notin \mathbb{R}_{\ge 0}$.

---

### 4. Section 7 Item 1 ($U_1 = \mathrm{diag}(1, i)$, lines 679, 682–694): Omitted $\Im(a) \ge 0$ and Real-$t$ Family $\rho_t$

- **Source location**: `main.tex`, Section 7 Item 1, lines 679 and 682–694.
- **Note**:
  1. For $A = \begin{pmatrix} 2\Re(a) & b + \overline{c} \\ b - \overline{c} & 2i\Im(a) \end{pmatrix}$ with $-ib = \overline{b}$ and $-ic = \overline{c}$, $U_1^* A = \begin{pmatrix} 2\Re(a) & b + \overline{c} \\ c + \overline{b} & 2\Im(a) \end{pmatrix}$ is positive semidefinite if and only if $0 \le \Re(a)$, **$0 \le \Im(a)$**, and $|b + \overline{c}|^2 \le 4\Re(a)\Im(a)$ (for instance, at $a = -i, b = c = 0$, $0 \le \Re(a)$ and $0 \le 4\Re(a)\Im(a)$ both hold, while $U_1^* A = \mathrm{diag}(0, -2) \not\ge 0$). Line 679 omits $0 \le \Im(a)$.
  2. Lines 682–686 specialize to $a = 1/2 \in \mathbb{R}$, $b = t$, and $c = -t$ for real $t \ge 0$, yielding $\rho_t = \begin{pmatrix} 1 & 0 \\ 2t & 0 \end{pmatrix}$; however, real $b = t > 0$ does not satisfy the $U_1$-self-adjointness constraint $-i b = \overline{b}$, so $U_1^* \rho_t = \begin{pmatrix} 1 & 0 \\ -2i t & 0 \end{pmatrix}$ is self-adjoint (and positive semidefinite) only at $t = 0$. In addition, lines 688–693 include a spurious $\frac{1}{16}$ prefactor on $\rho_t \otimes \rho_t$, giving $(U_1 \otimes U_1)$-trace $1/16 \neq 1$ even at $t = 0$.
- **Formalization & Counterexample**:
  - `ExamplesTwoDim.lean` (`isUPositive_u1_iff`, `isQuantumUState_u1_diag_one_zero`) proves the exact repaired $U_1$-positivity equivalence including $0 \le \Im(a)$ and verifies the $t = 0$ quantum $U_1$-state $\rho_0 = \mathrm{diag}(1, 0)$.
  - `ErrataWitnesses.lean` (`erratum4_u1_counterexample_neg_im`, `erratum4_u1_counterexample_t_one`) verifies that $(a, b, c) = (-i, 0, 0)$ is not $U_1$-positive, $\rho_1$ is not $U_1$-self-adjoint, and $\frac{1}{16}(\rho_0 \otimes \rho_0)$ is not a quantum $(U_1 \otimes U_1)$-state.

---

### 5. Section 7 Item 2 ($U_2 = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$, lines 791, 815–827): Omitted $\Re(a) \ge 0$ and Non-Commuting $W$ in $\phi(A)$

- **Source location**: `main.tex`, Section 7 Item 2, line 791 and lines 815–827.
- **Note**:
  1. For $A = \begin{pmatrix} a + d & -\overline{a} + b \\ \overline{a} + b & a - d \end{pmatrix}$ ($a \in \mathbb{C}$, $b, d \in \mathbb{R}$), $U_2^* A = \frac{1}{\sqrt{2}} \begin{pmatrix} 2\Re(a) + b + d & (b - d) + 2i\Im(a) \\ (b - d) - 2i\Im(a) & 2\Re(a) - b - d \end{pmatrix}$ has trace $\frac{4\Re(a)}{\sqrt{2}}$ and determinant $\frac{1}{2}(4\Re(a)^2 - 4\Im(a)^2 - 2b^2 - 2d^2)$. It is positive semidefinite if and only if **$0 \le \Re(a)$**, $-(b + d) \le 2\Re(a)$, and $b^2 + d^2 \le 2(\Re(a)^2 - \Im(a)^2)$. Line 791 omits $0 \le \Re(a)$ (when $\Re(a) < 0$ and $b + d = -2\Re(a)$, the diagonal entries of $\sqrt{2} U_2^* A$ are $0$ and $4\Re(a) < 0$; note that in the subsequent quantum $U_2$-state condition at line 793, $\Re(a) = \sqrt{2}/4 > 0$ holds automatically).
  2. In lines 815–827, the Stinespring formula $\phi(A) = V^{\#} (W^* A W) V$ for diagonal $V = \mathrm{diag}(\alpha, \beta)$ and $W = \mathrm{diag}(\gamma, \delta)$ was expanded as if $W$ commuted with $U_2$, which holds only when $\gamma = \delta$. When $\gamma \neq \delta$, the displayed linear map `u2CPMap α β γ δ` need not be $(U_2, U_2)$-CP.
- **Formalization & Counterexample**:
  - `ExamplesTwoDim.lean` proves the exact $U_2$-positivity characterization (`isUPositive_u2_iff`), the $U_2$-CP property for commuting $W = \gamma I$ (`isCompletelyUPositive_u2CPMap_of_comm`), and the general Stinespring map `u2CPMapRep` (`isCompletelyUPositive_u2CPMapRep`).
  - `ErrataWitnesses.lean` (`erratum5_u2_positivity_counterexample`, `erratum5_u2CPMap_not_isCompletelyUPositive`) verifies that $(a, b, d) = (-2, 2, 2)$ satisfies both inequalities at line 791 without being $U_2$-positive, and that `u2CPMap 1 0 1 (-1)` is not $(U_2, U_2)$-CP.

---

### 6. Section 7 Item 3 ($U_3$, lines 921–923): Leading Principal Minors vs. All Principal Minors

- **Source location**: `main.tex`, Section 7 Item 3, lines 921–923.
- **Note**: Sylvester's criterion via leading principal minors alone characterizes positive *definiteness* ($> 0$), not positive *semidefiniteness* ($\ge 0$). For $U_3^* A = \sqrt{2} \begin{pmatrix} a_1 & a_2 & a_3 \\ \overline{a_2} & a_5 & a_6 \\ \overline{a_3} & \overline{a_6} & a_9 \end{pmatrix}$, $A$ is $U_3$-positive if and only if all seven principal minors are nonnegative ($a_1, a_5, a_9 \ge 0$, $a_1 a_5 - |a_2|^2 \ge 0$, $a_1 a_9 - |a_3|^2 \ge 0$, $a_5 a_9 - |a_6|^2 \ge 0$, and $\det(A') \ge 0$).
- **Formalization & Counterexample**:
  - `ExamplesThreeDim.lean` (`herm3Mat_nonneg_iff`, `isUPositive_u3_iff`) proves the complete seven-minor characterization.
  - `ErrataWitnesses.lean` (`erratum6_u3_positivity_counterexample`) verifies that $(a_1, a_5, a_9, a_2, a_3, a_6) = (0, -1, 0, 0, 0, 0)$ satisfies the three leading principal minor inequalities ($0 \ge 0$) while failing $U_3$-positivity because $a_5 = -1 < 0$.

## Source & Attribution

- **Title**: *Quantum $U$-channels on $S$-spaces*
- **Authors**: Priyabrata Bag, Azad Rohilla, and Harsh Trivedi
- **arXiv ID & Version**: `arXiv:2404.18160v1` (2024-04-28), https://arxiv.org/abs/2404.18160
- **Primary Category**: `math.FA` (Functional Analysis)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/
- **Adapted Work Notice**: This directory contains an AI-generated Lean 4 formalization adapted from `main.tex` (`arXiv:2404.18160v1`). Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0, provided without warranties. Mathematical statements and proofs were translated and formalized in Lean 4; no endorsement by the original authors is implied.
- **Axioms**: Every declaration in `Papers.arxiv_2404_18160` is proved completely (`0` `sorry`s) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero external megatheorems.

## Module Architecture (`Papers.arxiv_2404_18160`)

All declarations in `Papers/arxiv-2404.18160/` live inside `namespace Papers.arxiv_2404_18160` (with subnamespace `Papers.arxiv_2404_18160.Mat` for matrix-algebra Sections 3, 5, 6, and 7) and are re-exported by `Papers/arxiv-2404.18160.lean`:

| Module | Sections | Key Definitions & Theorems |
| --- | --- | --- |
| `Papers/arxiv-2404.18160/Defs.lean` | Sec. 1 & 1.1 | `kreinInner`, `jAdjoint`, `sInner`, `sInnerVec`, `uAdjoint`, `uAdjointCross`, `IsUPositive`, `diagUnitary`, `IsUlPositive`, `IsU1U2Positive`, `IsCompletelyUPositive`, `IsUPositiveMap`, `IsUCP`, `IsLCoUPositive`, `IsCompletelyCoUPositive`, `IsUPPT`, `IsCompletelyUCoPositive`, `IsUPPTMap`, `IsU1U2HermitianLit`, `IsU1U2Hermitian`, `uTwist`, `uUntwist`, `UStinespringDilation` |
| `Papers/arxiv-2404.18160/Stinespring.lean` | Sec. 2 | `IsPositive`, `isPositive_iff_isU1U2Positive_uTwist`, `isCompletelyPositive_iff_isCompletelyUPositive_uTwist` (Prop. 2.1), `uStinespringDilation`, `exists_uStinespringDilation`, `UStinespringDilation.op_adjoint_comp_self_eq_one` (Thm. 2.2), `isCompletelyPositive_iff_isCompletelyUPositive_of_comm` (Thm. 2.3), `isCompletelyPositive_iff_isUCP_of_comm` (Rem. 2.4), `isCompletelyCoPositive_iff_isCompletelyCoUPositive_uTwist` (Prop. 2.6), `isPPT_iff_isUPPT_uTwist` |
| `Papers/arxiv-2404.18160/KrausChoi.lean` | Sec. 3 | `Mat.IsUPositive`, `Mat.diagUnitary`, `Mat.IsUkPositive`, `Mat.IsCompletelyUPositive`, `Mat.IsCompletelyPositive`, `Mat.uTwist`, `Mat.uUntwist`, `Mat.uAdjointMat`, `Mat.krausULinearMap`, `Mat.isCompletelyUPositive_iff_exists_krausU` (Thm. 3.1), `Mat.kronCStar`, `Mat.unitaryKron`, `Mat.universalUChoi`, `Mat.isUkPositive_universalUChoi`, `Mat.choiUMatrix`, `Mat.isCompletelyUPositive_iff_choiMatrix_uUntwist_nonneg` (Thm. 3.2), `Mat.isCompletelyUPositive_iff_choiUMatrix_isUkPositive` (Thm. 3.4 block), `Mat.isCompletelyUPositive_iff_block_choiUMatrix_isUPositive` (Thm. 3.4 flattened) |
| `Papers/arxiv-2404.18160/Nilpotent.lean` | Sec. 4 | `krausUOp`, `ker_krausUOp_unitary` (Prop. 4.1(1)), `krausUOp_eq_zero_iff_range_le` (Prop. 4.1(2)), `rankOneU`, `isUPositive_rankOneU`, `setOf_krausUOp_rankOneU_eq_zero` (Prop. 4.1(3) repaired), `range_krausUOp_unitary` (Prop. 4.1(4)), `krausUOp_iterate_eq_zero_iff` (Prop. 4.2), `exists_krausUOp_of_isUCP`, `nilpotentSubspace`, `nilpotentSubspace_orthogonal`, `iInf_nilpotentSubspace_eq_bot`, `iSup_nilpotentSubspace_eq_top`, `ucpNilpotentType`, `sum_ucpNilpotentType` (Def. 4.3) |
| `Papers/arxiv-2404.18160/Channels.lean` | Sec. 5 | `Mat.cstarTrace`, `Mat.IsTracePreserving`, `Mat.IsQuantumChannel`, `Mat.IsUTracePreserving`, `Mat.IsQuantumUChannel`, `Mat.IsQuantumUChannelLit`, `Mat.isQuantumChannel_iff_exists_kraus`, `Mat.isQuantumUChannel_iff_exists_krausU`, `Mat.IsQuantumState`, `Mat.isQuantumState_iff_isDensityMatrix`, `Mat.IsQuantumUState`, `Mat.rankOneUMat`, `Mat.isQuantumUState_rankOneUMat` (Ex. 5.4), `Mat.IsQuantumUChannel.map_isQuantumUState` (Prop. 5.5), `Mat.partialTransposeLeft`, `Mat.IsProductState`, `Mat.IsSeparable`, `Mat.isSeparable_iff_mem_convexHull`, `Mat.IsEntangled`, `Mat.IsPPTState`, `Mat.isPPTState_of_isSeparable`, `Mat.IsProductUState`, `Mat.IsUSeparable`, `Mat.isUSeparable_iff_mem_convexHull`, `Mat.isUSeparable_iff_isSeparable_mul`, `Mat.IsUEntangled`, `Mat.IsUPPTState`, `Mat.isUPPTState_of_isUSeparable` (Prop. 5.7), `Mat.isUPPTState_unitaryKron_mul_iff` |
| `Papers/arxiv-2404.18160/EntanglementBreaking.lean` | Sec. 6 | `Mat.IsPOVM`, `Mat.IsUPOVM`, `Mat.IsHolevoForm`, `Mat.IsUHolevoForm`, `Mat.idKronMap`, `Mat.IsEntanglementBreaking`, `Mat.IsUEntanglementBreaking`, `Mat.isEntanglementBreaking_iff_isHolevoForm` (Horodecki–Shor–Ruskai Thm. 4), `Mat.isUEntanglementBreaking_iff_isUHolevoForm` (Thm. 6.3), `Mat.IsPositive`, `Mat.IsU1U2Positive`, `Mat.isPositive_iff_isU1U2Positive_uTwist`, `Mat.comp_isCompletelyPositive_iff_uTwist_comp_isCompletelyUPositive`, `Mat.forall_comp_isCompletelyPositive_iff_forall_comp_isCompletelyUPositive`, `Mat.isEntanglementBreaking_iff_isUEntanglementBreaking_uTwist` (Rem. 6.4) |
| `Papers/arxiv-2404.18160/ExamplesPauli.lean` | Sec. 7 (Pauli/$SU(2)$) | `Mat.cstarMatrix_fin2_nonneg_iff`, `Mat.pauliX`, `Mat.pauliY`, `Mat.pauliZ`, `Mat.eq_pauli_combo`, `Mat.su2PhaseMat`, `Mat.su2PhaseMat_mem_unitary`, `Mat.exists_eq_su2PhaseMat_of_mem_unitary`, `Mat.phaseGate`, `Mat.uPauli`, `Mat.eq_uPauli_combo` |
| `Papers/arxiv-2404.18160/ExamplesTwoDim.lean` | Sec. 7 ($U_1, U_2$) | `Mat.unitaryU1`, `Mat.isSelfAdjoint_star_unitaryU1_mul_iff`, `Mat.u1HermitianMat`, `Mat.isUPositive_u1_iff`, `Mat.isQuantumUState_u1_iff`, `Mat.isQuantumUState_u1_diag_one_zero`, `Mat.u1CPMap`, `Mat.u1CPMap_eq_uAdjoint_mul`, `Mat.isCompletelyUPositive_u1CPMap`, `Mat.u1CPMap_of_normSq_eq_one`, `Mat.unitaryU2`, `Mat.unitaryU2_not_selfAdjoint`, `Mat.isSelfAdjoint_star_unitaryU2_mul_iff`, `Mat.u2HermitianMat`, `Mat.isUPositive_u2_iff`, `Mat.isQuantumUState_u2_iff`, `Mat.u2FamilyState`, `Mat.isQuantumUState_u2FamilyState`, `Mat.u2FamilyProd_eq`, `Mat.isUSeparable_u2FamilyProd`, `Mat.u2CPMap`, `Mat.u2CPMap_of_normSq_eq_one`, `Mat.isCompletelyUPositive_u2CPMap_of_comm`, `Mat.u2CPMapRep`, `Mat.isCompletelyUPositive_u2CPMapRep` |
| `Papers/arxiv-2404.18160/ExamplesThreeDim.lean` | Sec. 7 ($U_3$, basis & positivity) | `Mat.herm3Mat`, `Mat.herm3Mat_nonneg_iff`, `Mat.unitaryU3`, `Mat.unitaryU3_not_selfAdjoint`, `Mat.u3Basis`, `Mat.eq_u3Basis_combo`, `Mat.isSelfAdjoint_star_unitaryU3_mul_iff`, `Mat.u3HermitianMat`, `Mat.star_unitaryU3_mul_u3HermitianMat`, `Mat.isUPositive_u3_iff`, `Mat.isQuantumUState_u3_iff`, `Mat.u3ExampleState`, `Mat.isQuantumUState_u3ExampleState`, `Mat.u3ExampleProd_eq`, `Mat.isUSeparable_u3ExampleState_prod` |
| `Papers/arxiv-2404.18160/ExamplesThreeDimChoi.lean` | Sec. 7 ($3 \otimes 3$ Choi bound entanglement) | `Mat.choiEntangledMatrix`, `Mat.isQuantumState_choiEntangledMatrix`, `Mat.partialTransposeLeft_choiEntangledMatrix`, `Mat.isEntangled_choiEntangledMatrix`, `Mat.unitaryKron_u3_eq`, `Mat.u3EntangledState`, `Mat.u3EntangledState_eq`, `Mat.isQuantumUState_u3EntangledState`, `Mat.isUPPTState_u3EntangledState`, `Mat.isUEntangled_u3EntangledState` |
| `Papers/arxiv-2404.18160/ErrataWitnesses.lean` | Formalization notes Witnesses | Explicit compiling counterexamples for all 6 formalization notes (`erratum1_*` through `erratum6_*`) |

## Upstream Carrier Reuse

- `ContinuousLinearMap.IsSymmetryOperator` (`PaperLib.Analysis.NormaloidOperator.Basic`)
- `CStarAlgebra.StinespringDilation`, `CompletelyPositiveMap.stinespringDilation`, `CStarAlgebra.compressionLinearMap`, `CStarAlgebra.compressionCP` (`PaperLib.Analysis.CStarAlgebra.Stinespring`)
- `CStarMatrix`, `CStarMatrix.nonneg_iff_posSemidef` (`TauCeti.Analysis.CStarAlgebra.CStarMatrix`, `TauCeti.Analysis.CStarAlgebra.MatrixOrder`)
- `CStarMatrix.stdBasis`, `CStarMatrix.blockNonUnitalStarAlgEquiv*`, `CStarMatrix.universalChoi*`, `CStarMatrix.choiMatrix`, `CStarMatrix.kraus*`, `CStarMatrix.forall_map_cstarMatrix_nonneg_iff_*`, `CStarMatrix.transpose_nonneg_iff`, `CompletelyPositiveMap.ofChoiNonneg` (`PaperLib.Analysis.OperatorSpace.Choi`)
- `Matrix.IsDensityMatrix`, `Matrix.isDensityMatrix_iff` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`)
- `mem_convexHull_iff_exists_fintype` (`Mathlib.Analysis.Convex.Combination`), `Matrix.posSemidef_iff_dotProduct_mulVec` (`Mathlib.LinearAlgebra.Matrix.PosDef`)
