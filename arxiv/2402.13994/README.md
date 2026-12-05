# Clifford Circuits over Non-Cyclic Abelian Groups (`arXiv:2402.13994v1`)

Lean 4 (`v4.36.0`) formalization of Milo Moses, Jacek Horecki, Konrad Deka, and Jan Tułowiecki,
*Clifford circuits over non-cyclic abelian groups* (`arXiv:2402.13994v1`), verified unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and
zero megatheorem axioms.

Every compiled definition, lemma, proposition, and theorem in `main.tex` (`arXiv:2402.13994v1`)
is accounted for: nine results are proved faithfully as stated, three claims with statement-level
discrepancies are documented with compiling counterexamples and sharp repairs
(`## Formalization Notes`), and the Section 5 universality proposition (Proposition 7, which has
zero downstream dependents) is formally refuted on $\mathbb{Z}_2 \times \mathbb{Z}_3$
(`## Refuted Key Results`).

## Source & Attribution

- **Title**: *Clifford circuits over non-cyclic abelian groups*
- **Author(s)**: Milo Moses, Jacek Horecki, Konrad Deka, Jan Tułowiecki
- **Copyright**: Copyright © 2024 Milo Moses, Jacek Horecki, Konrad Deka, Jan Tułowiecki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13994 (`arXiv:2402.13994v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Proposition 7 (`arXiv:2402.13994v1`, Section 5 Universality)**: disproved by `Papers.arxiv_2402_13994.magic_state_universality_refutation` (in `Universality.lean`), with cyclic-subgroup proof-step counterexample `Papers.arxiv_2402_13994.non_quadratic_cyclic_subgroups_counterexample` and standing-hypothesis non-vacuity witness `Papers.arxiv_2402_13994.witness_standing_hyps_magic_state_refutation` (`Witnesses.lean`). Over $G = \mathbb{Z}_2 \times \mathbb{Z}_3$ (order $6$, coprime factors), the single-qudit $T$-gate phase $\xi(a, b) = e^{i\pi a / 4}$ satisfies both hypotheses of the proposition — $b_\xi(k, \cdot)$ is a quadratic form for every $k \in G$, while $\xi$ itself is not a quadratic form — yet every Clifford operator on $G^n$ splits as a tensor product of a $\mathbb{Z}_2^n$-Clifford operator and a $\mathbb{Z}_3^n$-Clifford operator (`Papers.arxiv_2402_13994.cliffordGroup_prod_eq_tensorOp_of_coprime`), and $S_\xi$ acts trivially on the $\mathbb{Z}_3$ factor. Consequently, no circuit built from $\mathrm{Cliff}(G^n)$ and single-qudit $S_\xi$ gates can entangle the $\mathbb{Z}_2$ and $\mathbb{Z}_3$ subsystems, and `Papers.arxiv_2402_13994.entanglingUnitary6` remains at operator-norm distance $> 1/2$ from every such circuit (up to global phase) for every $n \ge 1$. Moreover, on $G = \mathbb{Z}_2^3$, `Papers.arxiv_2402_13994.cczPhase` satisfies the hypotheses while restricting to a character (hence quadratic form) on every cyclic subgroup of $G$, refuting the intermediate cyclic-subgroup reduction step in the proof of Proposition 7.

Downstream results not formalized (depend on refuted Proposition 7): None.

## Formalization Notes

1. **Multi-qudit gate-count exponent in Theorem 2 (Section 3, `arXiv:2402.13994v1`)**:
   - *Source statement*: Theorem 2 states that every Clifford operation in $\mathrm{Cliff}(G^n)$
     decomposes into $\mathrm{polylog}|G| \cdot n$ one-qudit Clifford gates and two-qudit
     automorphism gates.
   - *Discrepancy & counterexample*: For $G = \mathbb{Z}_2$ (and any non-trivial finite abelian
     group), $|\mathrm{Cliff}(\mathbb{Z}_2^n) / U(1)| \ge 2^{n(n-1)/2}$ via diagonal symmetric
     bicharacters alone, whereas the number of circuits of length $L \le C \cdot n$ over one-qudit
     Clifford gates (modulo global phase) and two-qudit automorphisms grows only as
     $O((n^2)^{C n}) = 2^{O(C n \log n)}$. This rules out any linear-in-$n$ upper bound for
     sufficiently large $n$, as proved in
     `Papers.arxiv_2402_13994.main_theorem_2_linear_bound_counterexample` (`LocalClifford.lean`).
   - *Repair*: Every $U \in \mathrm{Cliff}(G^n)$ decomposes (up to global phase) into at most
     $108 (\lfloor \log_2 |G| \rfloor + 1)^2 (n + 1)^3$ one-qudit Clifford gates and two-qudit
     automorphism gates (`Papers.arxiv_2402_13994.clifford_multi_qudit_decomposition`,
     `MultiQudit.lean`), following the paper's Gaussian-elimination strategy with exact polynomial
     gate accounting (`Papers.arxiv_2402_13994.aut_decompose_local` in `AutDecomposition.lean`).

2. **Generating-set wording in Proposition 4 (Section 3, `arXiv:2402.13994v1`)**:
   - *Source statement*: Proposition 4 considers the subgroup $H \le \mathrm{Aut}(G^2)$
     for $G = \mathbb{Z}_2 \times \mathbb{Z}_4$ generated by "automorphisms which act by the
     identity on $G \times \{0\}$ or $\{0\} \times G$" together with the two $\mathrm{C}X$ maps,
     and asserts that $\varphi((a_0, b_0), (a_1, b_1)) = ((a_0, b_0), (a_0 + a_1, b_1))$ is not in
     $H$.
   - *Discrepancy & counterexample*: Taken literally, $\varphi$ itself fixes $\{0\} \times G$
     pointwise, so $\varphi$ is already one of the listed generators of $H$
     (`Papers.arxiv_2402_13994.counter_example_literal_disproof`, `CounterExample.lean`).
   - *Repair*: The intended subgroup (as indicated by the surrounding Section 3 discussion of
     one-qudit automorphisms plus $\mathrm{C}X$) is generated by one-qudit product automorphisms
     $(\alpha, \beta) \in \mathrm{Aut}(G) \times \mathrm{Aut}(G)$ together with the two
     $\mathrm{C}X$ automorphisms. For this subgroup `Papers.arxiv_2402_13994.oneQuditAndCXSubgroup`,
     $\varphi \notin H$, proved via the mod-$2$ reduction of the $2 \times 2$ block action on
     $2\text{-torsion}$ vs. $\mathbb{Z}_4 / 2\mathbb{Z}_4$
     (`Papers.arxiv_2402_13994.counter_example_one_qudit_and_cx`, `CounterExample.lean`).

3. **Proposition 7 (Section 5 Universality, `arXiv:2402.13994v1`)**:
   - As detailed under `## Refuted Key Results`, the literal statement does not hold for composite
     groups with coprime factors such as $G = \mathbb{Z}_2 \times \mathbb{Z}_3$
     (`Papers.arxiv_2402_13994.magic_state_universality_refutation`, with standing-hypothesis
     non-vacuity witness `Papers.arxiv_2402_13994.witness_standing_hyps_magic_state_refutation`):
     by `Papers.arxiv_2402_13994.cliffordGroup_prod_eq_tensorOp_of_coprime`, every Clifford
     circuit plus single-qudit $T$-phase leaves the $\mathbb{Z}_2$ and $\mathbb{Z}_3$ factors
     unentangled and bounded away from `Papers.arxiv_2402_13994.entanglingUnitary6`. Moreover,
     the cyclic-subgroup reduction step in the proof of Proposition 7 fails on $\mathbb{Z}_2^3$ via
     `Papers.arxiv_2402_13994.cczPhase`
     (`Papers.arxiv_2402_13994.non_quadratic_cyclic_subgroups_counterexample`).

4. **Symmetry hypothesis on $i$ in Theorem 4(3) (Section 6, `arXiv:2402.13994v1`)**:
   - *Source statement*: Theorem 4(3) writes the split-subgroup identity using an arbitrary
     isomorphism $i : \widehat{H} \xrightarrow{\sim} H$ and assumes $\mathcal{F}_i^2 = A_{-1}$ on
     $H$.
   - *Discrepancy & counterexample*: For a general dual isomorphism $i : \widehat{H} \simeq H$,
     $\mathcal{F}_i^2 = A_{-i^\dagger i^{-1}}$ rather than $A_{-1}$, where $i^\dagger$ is the
     adjoint dual isomorphism (`Papers.arxiv_2402_13994.fourierGate_sq`, `Circuits.lean`).
     When $i$ is not symmetric (`¬ IsSymmetricDualIso i`), the literal identity fails up to every
     global phase on $K \times H = \mathbb{Z}_2 \times (\mathbb{Z}_2 \times \mathbb{Z}_2)$
     (`Papers.arxiv_2402_13994.fourier_split_subgroup_nonsymmetric_counterexample`, `Circuits.lean`).
   - *Repair*: `Papers.arxiv_2402_13994.fourier_split_subgroup_general` proves the exact general
     identity for arbitrary $i$ (with the $H$-factor automorphism $(-1) \circ i^{-1} \circ i^\dagger$),
     and `Papers.arxiv_2402_13994.fourier_split_subgroup_of_isSymmetric` proves the paper's exact
     identity whenever `IsSymmetricDualIso i` holds (such a symmetric $i$ exists for every finite
     abelian group $H$, `Papers.arxiv_2402_13994.exists_isSymmetricDualIso`).

## 1-to-1 Mapping of Source Results

| Source result (`arXiv:2402.13994v1`, `main.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2402_13994`) | Module | Status |
| :--- | :--- | :--- | :--- |
| Proposition 1 (Sec. 2) | `pauli_group_proposition` | `PauliClifford.lean` | Faithful |
| Proposition 2 (Sec. 3) | `clifford_generators_proposition` | `PauliClifford.lean` | Faithful |
| Theorem 1 (Sec. 3 & 7) | `clifford_generating_set_theorem`, `cliffordToSymplectic_surjective` | `GeneratingSet.lean` | Faithful |
| Proposition 3 ($\mathrm{C}X$, Sec. 3) | `cxGate_clifford_proposition` | `PauliClifford.lean` | Faithful |
| Theorem 2 (Sec. 3) | `main_theorem_2_linear_bound_counterexample`, `clifford_multi_qudit_decomposition` | `LocalClifford.lean`, `MultiQudit.lean` | Note & repair |
| Proposition 4 (Sec. 3) | `counter_example_literal_disproof`, `counter_example_one_qudit_and_cx` | `CounterExample.lean` | Note & repair |
| Theorem 3 (Gottesman–Knill, Sec. 3) | `gottesman_knill_elementary_circuit`, `gottesman_knill_clifford_simulation`, `gottesman_knill_intermediate_measurement_step`, `simMeasureProb_sound` | `StabilizerTheory.lean`, `TableauModel.lean`, `Simulation.lean` | Faithful |
| Proposition 5 ($\mathrm{C}X$ circuit, Sec. 4) | `cx_measurement_circuit_ket`, `cx_measurement_circuit_general` | `Circuits.lean` | Faithful |
| Proposition 6 (Magic states, Sec. 5) | `magic_state_injection_ket`, `magic_state_injection`, `magic_state_correction_mem_cliffordGroup` | `Circuits.lean` | Faithful |
| Proposition 7 (Universality, Sec. 5) | `magic_state_universality_refutation`, `non_quadratic_cyclic_subgroups_counterexample` | `Universality.lean` | Refuted |
| Theorem 4(1)–(2) (Sec. 6) | `fourier_quadPhase_cube`, `fourier_dualIsoOfQuad_sq` | `Circuits.lean` | Faithful |
| Theorem 4(3) (Sec. 6) | `fourier_split_subgroup_nonsymmetric_counterexample`, `fourier_split_subgroup_general`, `fourier_split_subgroup_of_isSymmetric` | `Circuits.lean` | Note & repair |
| Proposition 8 (Sec. 7) | `short_exact_pauli_clifford_symplectic` | `PauliClifford.lean` | Faithful |
| Lemma 1 (Sec. 7) | `short_exact_char_quad_symBichar` | `PauliClifford.lean` | Faithful |

## Module Structure

- `Papers/arxiv_2402_13994.lean`: Root umbrella module re-exporting all 16 submodules.
- `Papers/arxiv_2402_13994/Defs.lean`: Characters, `UnitaryOp`, Pauli operators $X_g, Z_\chi$, `pauliGroup`, `cliffordGroup`, `tensorOp`, symplectic form $\omega$, and `symplecticGroup`.
- `Papers/arxiv_2402_13994/Gates.lean`: Symmetric bicharacters `SymBichar`, `QuadraticFormG`, dual isomorphisms, `autGate`, `diagPhaseGate`, `quadPhaseGate`, `IsSymmetricDualIso`, `fourierGate`, and `cxGate`.
- `Papers/arxiv_2402_13994/PauliClifford.lean`: Pauli normal form, centralizer, Clifford generators, $\mathrm{C}X$ conjugation, `cliffordToSymplectic`, and both Section 7 short exact sequences.
- `Papers/arxiv_2402_13994/AbelianStructure.lean`: Finite abelian group invariant-factor / primary-power structure theorems, existence of non-degenerate quadratic forms, and symmetric dual isomorphisms.
- `Papers/arxiv_2402_13994/Circuits.lean`: Section 4 $\mathrm{C}X$ measurement circuit, Section 5 magic-state injection, and Section 6 Fourier split-subgroup identities (with symmetric-$i$ counterexample and repair).
- `Papers/arxiv_2402_13994/SymplecticAction.lean`: Elementary Clifford circuits, symplectic transport along group isomorphisms, and liftable right-factor embeddings.
- `Papers/arxiv_2402_13994/GeneratingSet.lean`: Proof of Theorem 1 (`≤ 23 * Nat.log 2 |G| + 4` elementary gates) and surjectivity of `cliffordToSymplectic`.
- `Papers/arxiv_2402_13994/AutDecomposition.lean`: Polynomial decomposition of `Aut(Fin n → G)` into one- and two-qudit local automorphism steps (`≤ 3 * Nat.log 2 |G| * n^2`).
- `Papers/arxiv_2402_13994/LocalClifford.lean`: One-qudit Clifford and two-qudit automorphism circuit model, plus counting disproof of the literal linear bound in Theorem 2.
- `Papers/arxiv_2402_13994/MultiQudit.lean`: Proof of the repaired Theorem 2 (`≤ 108 * (Nat.log 2 |G| + 1)^2 * (n + 1)^3` gates).
- `Papers/arxiv_2402_13994/CounterExample.lean`: Literal disproof and repaired proof of Proposition 4 on $\mathbb{Z}_2 \times \mathbb{Z}_4$.
- `Papers/arxiv_2402_13994/Universality.lean`: Coprime Clifford splitting, $\mathbb{Z}_2 \times \mathbb{Z}_3$ refutation of the Section 5 universality proposition (Proposition 7), and $\mathbb{Z}_2^3$ cyclic-subgroup counterexample.
- `Papers/arxiv_2402_13994/StabilizerTheory.lean`: Finite abelian stabilizer subgroups, rank-one stabilizer projectors, exact Born-rule probabilities (`Cslib.Quantum.measureProb`), Clifford conjugation, and intermediate projective Pauli measurements.
- `Papers/arxiv_2402_13994/TableauModel.lean`: 100% computable integer-vector classical stabilizer tableau, Clifford gate updates, Hermite normal form row reduction, rational Born-rule readout `simMeasureProb`, and single-gate soundness.
- `Papers/arxiv_2402_13994/Simulation.lean`: Soundness of Hermite normal form readout (`simMeasureProb_sound`) and all three Generalized Gottesman–Knill theorems.
- `Papers/arxiv_2402_13994/Witnesses.lean`: Unconditional non-degenerate intended-domain witnesses over $G_{24} = \mathbb{Z}_2 \times \mathbb{Z}_4$, $G_{24}^2$, and $G_6 = \mathbb{Z}_2 \times \mathbb{Z}_3$.

## Upstream Libraries Reused

- **`CslibFrontier`**: `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `ket_apply`, `norm_ket`, `sum_smul_ket`, `Cslib.Quantum.measureProb`, `measureProb_smul`) and `CslibFrontier.Foundations.Quantum.Bipartite` (`Cslib.Quantum.prodState`, `prodState_apply`, `prodState_ket`, `prodState_smul_left`).
- **`TauCeti`**: `TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality` (character orthogonality over finite abelian groups).
- **`Mathlib`**: `EuclideanSpace`, `Unitary`, `LinearIsometryEquiv`, `ContinuousLinearMap.adjoint`, `Circle`, `ZMod`, `rootsOfUnity`, `MonoidHom`, `Subgroup`, `MulEquiv`, `Int.gcd` / `Int.gcdA` / `Int.gcdB`, `Nat.log`, and `Fintype`.
