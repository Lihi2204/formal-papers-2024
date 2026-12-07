# MDS Stabilizer Poset Codes (`arXiv:2410.20993v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Mahir Bilen Can, *"MDS Stabilizer Poset Codes"* ([`arXiv:2410.20993v1`](https://arxiv.org/abs/2410.20993)).

## Scope and Mathematical Corrections

- **Formalized scope**: Sections 1, 2, 3, 4, 5, 6, and 7 of `smds.tex` (`arXiv:2410.20993v1`), covering classical and additive poset codes as well as prime-power qudit stabilizer poset codes (`|F| = p^m`, `m = [F : 𝔽_p]`), all proved under standard Lean axioms.
- **Headline results and statement discrepancies**: Five compiled statements in `arXiv:2410.20993v1` require mathematical adjustments in their hypotheses, parameters, or formulas (detailed with compiling Lean counterexamples and amended statements in `## Formalization Notes`):
  1. **Reed–Solomon Evaluation Code Minimum Distance** (Section 2.1, Example 2.2): A Reed–Solomon code $\mathcal{RS}_k$ evaluated on $\mathbb{F}_q^\times$ has block length $n = q - 1$ and dimension $k$ ($0 \le k \le q - 1$), so for $1 \le k \le q - 1$ its minimum Hamming distance is $(q - 1) - k + 1 = q - k$ rather than $q - k + 1$, while at $k = 0$ one has $\mathcal{RS}_0 = \{0\}$ (not MDS) (`hammingMinDist_reedSolomonUnitsCode`, `reedSolomonUnitsCode_zero_not_isMDS`, `reedSolomonUnitsCode_zmod_three_discrepancy`).
  2. **Qudit Error Group Order** (Section 2.2, Eq. (2.4)): The $n$-qudit error group $G_n = \{ \xi^c X(\mathbf{a}) Z(\mathbf{b}) : \mathbf{a}, \mathbf{b} \in \mathbb{F}_q^n, \, c \in \mathbb{F}_p \}$ with $q = p^m$ has order $p \cdot q^{2n} = p^{2mn + 1}$ rather than $2p^{2m + 1}$ (`natCard_quditErrorGroup_eq_pow`, `quditErrorGroup_card_discrepancy`).
  3. **Quantum Poset Singleton Bound & Purity** (Section 3, Remark 3.4 part 2; Section 5, Theorem 1.1): Theorem 1.1 ($K \le q^{n - 2 d_P(Q) + 2}$) requires $P$-purity of the quantum code $Q(S)$, and Remark 3.4 part 2 reverses the characterization of $P$-purity in terms of the additive code $D$ ($d_P(Q) \le d_P(D)$ rather than $d_P(D) \le d_P(D^{\perp_a})$). Both amended statements (`quantum_poset_singleton_bound`, `isPosetPure_stabilizer_iff_dual`) and explicit counterexamples on `Fin 2` over `𝔽_2` (`remark_pure_and_intro_T1_counterexample`) are proved.
  4. **Ideal-Perfect Characterization** (Section 1 & Section 6, Theorem 1.5): Because $D^{\perp_a} \le E^n$ has alphabet size $q^2$ rather than $q$, the integrality and ideal-size conditions use $\log_{q^2} |D^{\perp_a}| = (\log_q K + n) / 2$ (`isMDSStabilizerPosetCode_iff_idealPerfect`, `isMDSStabilizerPosetCode_logb_parity_iff`), while the base-$q$ formulation fails on $S = \langle Z \otimes Z \rangle$ over `Fin 2` (`intro_T5_log_q_counterexample`).
  5. **Existence Theorem and Characteristic-2 Lift** (Section 1 & Section 7, Theorem 1.4): For $D^{\perp_a} < D$ of $E$-dimension $k$, the lifted stabilizer code has $K = q^{2k - n}$ and $d_P(Q) = n - k + 1$ (rather than $K = q^{n - 2k}$ and $d_P(Q) = k + 1$), requires $P$ to realize minimum $P$-weight outside $D^{\perp_a}$, and in characteristic $2$ requires vanishing $\mathbb{F}_2$-symplectic trace $\mathrm{tr}_{q/2}(a \cdot b) = 0$ on $\psi^{-1}(D^{\perp_a})$ so that $Q(S) \ne \bot$. The amended theorems (`exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt`, `exists_mdsStabilizerPosetCode_of_galoisDual_lt`, `exists_mdsStabilizerPosetCode_of_lt_traceAlternatingDual`), counterexamples on `Fin 4` over `𝔽_2` (`intro_T4_counterexample`), and a concrete `[[3, 2, 2]]_2` witness (`witness_mdsStabilizerPosetCode_three_two_two`) are proved.

## Section-to-Module Mapping

| Source Section (`smds.tex`, `arXiv:2410.20993v1`) | Lean Module | Main Declarations |
| --- | --- | --- |
| Sections 2.1, 2.3, 3, 7 (Classical, poset, additive, and subfield-linear codes) | [`Papers.arxiv_2410_20993.AdditivePosetCodes`](Papers/arxiv_2410_20993/AdditivePosetCodes.lean) | `singleton_bound_classical`, `reedSolomonUnitsCode`, `hammingMinDist_reedSolomonUnitsCode`, `isMDS_reedSolomonUnitsCode`, `reedSolomonUnitsCode_zero_not_isMDS`, `reedSolomonUnitsCode_zmod_three_discrepancy`, `figure1Poset`, `posetWeight_figure1WitnessWord`, `posetDist_antichain_eq_hammingDist`, `hyun_kim_singleton_bound`, `qDim`, `nonlinearMDSPosetCode_witness`, `idealBall_*`, `symplecticPosetWeight_subadditive`, `symplecticToQuadratic_isometry`, `additive_mds_posetCode_iff_*`, `IsTraceAlternatingPosetPure`, `IsSymplecticPosetPure`, `isTraceAlternatingPosetPure_iff_isSymplecticPosetPure`, `quotient_compl_posetMinDist_eq`, `posetMinDist_le_ceil_subfield_linear`, `hammingMinDist_le_ceil_subfield_linear`, `symplecticPosetMinDist_le_ceil_linear` |
| Stabilizer poset code umbrella | [`Papers.arxiv_2410_20993.StabilizerPosetCodes`](Papers/arxiv_2410_20993/StabilizerPosetCodes.lean) | Re-exports `DefsAndTransfer`, `BoundsAndMDS`, `Existence`, and `Witnesses` |
| Sections 1, 2.2, 3, 4 (Definitions, group order, structure, symplectic transfer) | [`StabilizerPosetCodes.DefsAndTransfer`](Papers/arxiv_2410_20993/StabilizerPosetCodes/DefsAndTransfer.lean) | `opPosetWeight`, `IsNonScalarError`, `HasQuantumPosetMinDist`, `quantumPosetMinDist`, `IsPosetPureTo`, `IsPosetPure`, `IsMDSStabilizerPosetCode`, `IsIdealPerfectStabilizerPosetCode`, `stabilizer_structure_facts`, `symplecticCode_image_centralizer`, `stabilizer_transfer_self_orthogonal`, `hasQuantumPosetMinDist_transfer`, `quantumPosetMinDist_eq_sInf_symplecticPosetWeight_sdiff`, `isPosetPure_iff_symplecticPosetMinDist`, `natCard_quditErrorGroup_eq_pow` |
| Sections 3, 5, 6 (Singleton bound, purity, MDS & ideal-perfect characterizations) | [`StabilizerPosetCodes.BoundsAndMDS`](Papers/arxiv_2410_20993/StabilizerPosetCodes/BoundsAndMDS.lean) | `posetMinDist_dual_le_posetMinDist_add`, `isPosetPure_stabilizer_iff_dual`, `isPosetPure_stabilizer_iff_eq_dual`, `quantum_poset_singleton_bound_unconditional`, `quantum_poset_singleton_bound`, `remark_pure_and_intro_T1_counterexample`, `isMDSStabilizerPosetCode_iff_dual_isMDSPosetCode`, `isMDSPosetCode_of_isMDSStabilizerPosetCode`, `isMDSStabilizerPosetCode_logb_parity_iff`, `isMDSStabilizerPosetCode_iff_idealPerfect`, `intro_T5_log_q_counterexample` |
| Section 7 (Isotropic lifting & existence theorems) | [`StabilizerPosetCodes.Existence`](Papers/arxiv_2410_20993/StabilizerPosetCodes/Existence.lean) | `exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual`, `exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt`, `exists_mdsStabilizerPosetCode_of_galoisDual_lt`, `exists_mdsStabilizerPosetCode_of_lt_traceAlternatingDual` |
| Sections 2.2 & 7 (Counterexamples and `[[3, 2, 2]]_2` witness) | [`StabilizerPosetCodes.Witnesses`](Papers/arxiv_2410_20993/StabilizerPosetCodes/Witnesses.lean) | `quditErrorGroup_card_discrepancy`, `intro_T4_counterexample`, `witness_mdsStabilizerPosetCode_three_two_two` |

## Formalization Notes

All items below concern compiled source statements in `smds.tex` (`arXiv:2410.20993v1`) strictly before `\end{document}`.

---

### 1. Reed–Solomon Evaluation Code Minimum Distance (Section 2.1, Example 2.2)

- **Source location**: `smds.tex:324-334` (`arXiv:2410.20993v1`), Section 2.1 (Example 2.2).
- **Note**: The Reed–Solomon code $\mathcal{RS}_k$ evaluated on the $q - 1$ nonzero elements $\mathbb{F}_q^\times$ has block length $n = q - 1$ and dimension $k$ (for $0 \le k \le q - 1$). For $1 \le k \le q - 1$, by the Singleton bound for length $q - 1$, its minimum Hamming distance is $(q - 1) - k + 1 = q - k$ rather than $q - k + 1$ (which would exceed the Singleton bound $n - k + 1$). At $k = 0$, $\mathcal{RS}_0 = \{0\}$ has dimension $0$ and is not MDS (and $q - 0 + 1 = q + 1 > q$).
- **Lean counterexample**: `Papers.arxiv_2410_20993.reedSolomonUnitsCode_zmod_three_discrepancy` in [`AdditivePosetCodes.lean`](Papers/arxiv_2410_20993/AdditivePosetCodes.lean) over $\mathbb{F}_3 = \mathrm{ZMod}\ 3$ ($q = 3$, $k = 1$, block length $n = 2$), showing `Set.hammingMinDist (reedSolomonUnitsCode (ZMod 3) 1 : Set ((ZMod 3)ˣ → ZMod 3)) = 2 ≠ 3 - 1 + 1`, together with `Papers.arxiv_2410_20993.reedSolomonUnitsCode_zero_not_isMDS` for $k = 0$.
- **Amended Lean statements**: `Papers.arxiv_2410_20993.hammingMinDist_reedSolomonUnitsCode` and `Papers.arxiv_2410_20993.isMDS_reedSolomonUnitsCode` in [`AdditivePosetCodes.lean`](Papers/arxiv_2410_20993/AdditivePosetCodes.lean).

---

### 2. Qudit Error Group Cardinality (Section 2.2, Eq. (2.4))

- **Source location**: `smds.tex:378-383` (`arXiv:2410.20993v1`), Section 2.2 (Eq. (2.4)).
- **Note**: For $q = p^m$ ($m = [\mathbb{F}_q : \mathbb{F}_p]$) and $n$ registers, the error group $G_n := \{ \xi^c X(\mathbf{a}) Z(\mathbf{b}) : \mathbf{a}, \mathbf{b} \in \mathbb{F}_q^n, \, c \in \mathbb{F}_p \}$ is parameterized uniquely by $(c, \mathbf{a}, \mathbf{b}) \in \mathbb{F}_p \times \mathbb{F}_q^n \times \mathbb{F}_q^n$ and therefore has cardinality $p \cdot q^{2n} = p^{2mn + 1}$ rather than $2p^{2m + 1}$ (which omits the dependence on $n$ and includes an extra factor of $2$ from the half-phase generator of the full Pauli group).
- **Lean counterexample**: `Papers.arxiv_2410_20993.quditErrorGroup_card_discrepancy` in [`StabilizerPosetCodes/Witnesses.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/Witnesses.lean) for $n = 2$ qubits over $\mathbb{F}_2$ ($p = 2$, $m = 1$), showing `Nat.card (Matrix.quditErrorGroup binaryBasis binaryBasis (Fin 2)) = 2 ^ (2 * 1 * 2 + 1) = 32 ≠ 2 * 2 ^ (2 * 1 + 1)`.
- **Amended Lean statements**: `Matrix.natCard_quditErrorGroup` and `Papers.arxiv_2410_20993.natCard_quditErrorGroup_eq_pow` in [`StabilizerPosetCodes/DefsAndTransfer.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/DefsAndTransfer.lean).

---

### 3. Quantum Poset Singleton Bound and Purity (Theorem 1.1 and Remark 3.4)

- **Source location**: `smds.tex:158-162`, `smds.tex:816-820`, and `smds.tex:919-962` (`arXiv:2410.20993v1`), Section 1 / Section 5 (Theorem 1.1) and Section 3 (Remark 3.4, item 2).
- **Note**:
  1. Theorem 1.1 states the Quantum Poset Singleton Bound $K \le q^{n - 2 d_P(Q) + 2}$ without assuming that the stabilizer poset code $Q(S)$ is $P$-pure. For an impure stabilizer code, $d_P(Q)$ is the minimum $P$-weight over $C^{\perp_s} \setminus C$, which can strictly exceed the symplectic poset minimum distance $d_P(C^{\perp_s})$ and violate $K \le q^{n - 2 d_P(Q) + 2}$.
  2. Remark 3.4 (item 2) states that $Q(S)$ is $P$-pure if and only if $d_P(D) \le d_P(D^{\perp_a})$, where $D \le E^n$ is the image of $C$ under the quadratic-extension isomorphism $\psi$ and $D^{\perp_a}$ is its trace-alternating dual. Because $S$ is abelian, $C \le C^{\perp_s}$ and hence $D \le D^{\perp_a}$, so $d_P(D^{\perp_a}) \le d_P(D)$ holds unconditionally for every nontrivial stabilizer code; in fact, $Q(S)$ is $P$-pure if and only if $d_P(Q) \le d_P(D)$ (equivalently, $d_P(Q) = d_P(D^{\perp_a})$ when $K > 1$). Moreover, $d_P(Q)$ equals $\min \{ \mathrm{wt}_P(w) : w \in C^{\perp_s} \setminus C \}$ unconditionally for $K > 1$, whereas the pairwise minimum distance $d_P(C^{\perp_s} \setminus C)$ equals $d_P(Q)$ if and only if $Q(S)$ is $P$-pure.
- **Lean counterexample**: `Papers.arxiv_2410_20993.remark_pure_and_intro_T1_counterexample` in [`StabilizerPosetCodes/BoundsAndMDS.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/BoundsAndMDS.lean) on $n = 2$ qubits (`Fin 2`, $q = 2$):
  - Under the chain order $0 < 1$, $S_1 = \langle X \otimes I \rangle$ has $K = 2 > 1$ and $d_P(Q_1) = 2$, so $K = 2 > 1 = 2^{2 - 2(2) + 2}$ (violating Theorem 1.1), $d_P(D_1) = 1 \le 1 = d_P(D_1^{\perp_a})$ even though $Q_1$ is not $P$-pure ($\mathrm{wt}_P(X \otimes I) = 1 < 2$), and $d_P(C_1^{\perp_s} \setminus C_1) = 1 \ne 2 = d_P(Q_1)$.
  - Under the discrete order, $S_2 = \langle X \otimes X \rangle$ has $K = 2 > 1$ and $d_P(Q_2) = 1$, so $Q_2$ is $P$-pure ($1 \le 2$), yet $d_P(D_2) = 2 > 1 = d_P(D_2^{\perp_a})$ (violating Remark 3.4 item 2).
- **Amended Lean statements**: `Papers.arxiv_2410_20993.quantum_poset_singleton_bound`, `Papers.arxiv_2410_20993.isPosetPure_stabilizer_iff_dual`, and `Papers.arxiv_2410_20993.quantumPosetMinDist_eq_symplecticPosetMinDist_sdiff_iff` in [`StabilizerPosetCodes/BoundsAndMDS.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/BoundsAndMDS.lean) and [`StabilizerPosetCodes/DefsAndTransfer.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/DefsAndTransfer.lean).

---

### 4. Base-$q^2$ Logarithm in the Ideal-Perfect Characterization (Theorem 1.5)

- **Source location**: `smds.tex:259-263` and `smds.tex:1045-1072` (`arXiv:2410.20993v1`), Section 1 / Section 6 (Theorem 1.5).
- **Note**: Theorem 1.5 characterizes $P$-pure MDS stabilizer poset codes using $\log_q |D^{\perp_a}| \in \mathbb{Z}$ and lower order ideals $I \subseteq P$ of size $n - \log_q |D^{\perp_a}|$. Because $D^{\perp_a} \le E^n$ is an additive code over the quadratic extension $E / \mathbb{F}_q$ with $|E| = q^2$ and $|D^{\perp_a}| = K q^n$, one has $\log_q |D^{\perp_a}| = \log_q K + n$, so $n - \log_q |D^{\perp_a}| = -\log_q K < 0$ whenever $K > 1$, making the ideal condition vacuously satisfied for non-MDS codes. The classical poset-MDS characterization over $E$ instead uses the base-$q^2$ logarithm $\log_{q^2} |D^{\perp_a}| = (\log_q K + n) / 2 \in \mathbb{Z}$ (requiring $\log_q K + n \in 2\mathbb{Z}$) and ideals $I$ of cardinality $n - \log_{q^2} |D^{\perp_a}|$.
- **Lean counterexample**: `Papers.arxiv_2410_20993.intro_T5_log_q_counterexample` in [`StabilizerPosetCodes/BoundsAndMDS.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/BoundsAndMDS.lean) on $n = 2$ qubits (`Fin 2`, $q = 2$, chain order $0 < 1$) with $S = \langle Z \otimes Z \rangle$, which is $P$-pure with $K = 2 > 1$, $\log_2 K = 1 \in \mathbb{Z}$, and $n - \log_2 |D^{\perp_a}| = 2 - 3 = -1 < 0$, yet $Q(S)$ is not an MDS stabilizer $P$-code ($K \cdot 2^{2 d_P} = 2 \cdot 4 = 8 \ne 16 = 2^{n+2}$).
- **Amended Lean statements**: `Papers.arxiv_2410_20993.isMDSStabilizerPosetCode_iff_idealPerfect` and `Papers.arxiv_2410_20993.isMDSStabilizerPosetCode_logb_parity_iff` in [`StabilizerPosetCodes/BoundsAndMDS.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/BoundsAndMDS.lean).

---

### 5. Existence Theorem Parameters, Poset Compatibility, and Characteristic-2 Lift (Theorem 1.4)

- **Source location**: `smds.tex:236-239` and `smds.tex:1162-1192` (`arXiv:2410.20993v1`), Section 1 / Section 7 (Theorem 1.4).
- **Note**: For an $E$-linear MDS poset code $D \le E^n$ of $E$-dimension $k$ satisfying $D^{\perp_a} < D$ (equivalently $D^{\perp_h} < D$, note $D \not\le D^{\perp_h}$ since $\dim_E D^{\perp_h} = n - k < k$):
  1. The stabilizer code $Q(S)$ is determined by $C = \psi^{-1}(D^{\perp_a})$ (which has $E$-dimension $n - k$), so $K = q^n / |C| = q^n / q^{2(n - k)} = q^{2k - n}$ (rate parameter $2k - n$, rather than $n - 2k$, which is negative since $k > n/2$) and $d_P(Q) = d_P(D) = n - k + 1$ (rather than $k + 1$).
  2. An arbitrary partial order $P$ making $D$ an MDS $P$-code need not make $Q(S)$ $P$-pure (for instance, when all minimum-$P$-weight codewords of $D$ lie in $D^{\perp_a}$). Choosing $P$ compatible with a codeword in $D \setminus D^{\perp_a}$ ensures $d_P(Q) = d_P(D)$ and hence $P$-purity.
  3. In characteristic $p = 2$, $D^{\perp_a} < D$ alone does not guarantee that $C = \psi^{-1}(D^{\perp_a})$ lifts to a subgroup $S \le G_n$ with $Q(S) \ne \bot$: if some $(a, b) \in C$ has nonzero $\mathbb{F}_2$-symplectic trace $\mathrm{tr}_{q/2}(a \cdot b) = 1$, every Pauli lift squares to $-I$, forcing $S$ to contain $-I$ and $Q(S) = \bot$. Requiring $\mathrm{tr}_{q/2}(a \cdot b) = 0$ on $C$ for $p = 2$ ensures a valid stabilizer lift $S$ with $Q(S) \ne \bot$.
- **Lean counterexample**: `Papers.arxiv_2410_20993.intro_T4_counterexample` in [`StabilizerPosetCodes/Witnesses.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/Witnesses.lean) on `Fin 4` over $\mathbb{F}_2$ ($E = \mathbb{F}_4$), exhibiting all three obstructions explicitly, alongside the positive witness `Papers.arxiv_2410_20993.witness_mdsStabilizerPosetCode_three_two_two` constructing a `[[3, 2, 2]]_2` $P$-pure MDS stabilizer $P$-code on `Fin 3`.
- **Amended Lean statements**: `Papers.arxiv_2410_20993.exists_stabilizerSubgroup_of_symplecticCode_le_symplecticDual`, `Papers.arxiv_2410_20993.exists_mdsStabilizerPosetCode_of_traceAlternatingDual_lt`, `Papers.arxiv_2410_20993.exists_mdsStabilizerPosetCode_of_galoisDual_lt`, and `Papers.arxiv_2410_20993.exists_mdsStabilizerPosetCode_of_lt_traceAlternatingDual` in [`StabilizerPosetCodes/Existence.lean`](Papers/arxiv_2410_20993/StabilizerPosetCodes/Existence.lean).

## Source & Attribution

- **Title**: *MDS Stabilizer Poset Codes*
- **Author(s)**: Mahir Bilen Can
- **Copyright**: Copyright © 2024 Mahir Bilen Can (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20993 (`arXiv:2410.20993v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
