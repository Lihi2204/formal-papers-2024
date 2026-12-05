module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.Defs
public import Papers.arxiv_2407_17210.Configurations
public import Papers.arxiv_2407_17210.CompleteConfigs
public import Papers.arxiv_2407_17210.LatticeEquivalence
public import Papers.arxiv_2407_17210.PlanarFamilies
public import Papers.arxiv_2407_17210.PlanarAut
public import Papers.arxiv_2407_17210.SmallConfigs
public import Papers.arxiv_2407_17210.CountingInvariants
public import Papers.arxiv_2407_17210.PlanarRealizations
public import Papers.arxiv_2407_17210.PlanarNonEquiv
public import Papers.arxiv_2407_17210.WordLattices
public import Papers.arxiv_2407_17210.PlanarSymmetries
public import Papers.arxiv_2407_17210.InfinitePlanar
public import Papers.arxiv_2407_17210.FivePointConfigs
public import Papers.arxiv_2407_17210.DiamondSubconfigs
public import Papers.arxiv_2407_17210.PlanarClassification
public import Papers.arxiv_2407_17210.CrossOperator
public import Papers.arxiv_2407_17210.Spatial
public import Papers.arxiv_2407_17210.PolytopeLattices

/-!
# Convex Hull Lattices Point Generated

Formalization of Carles Cardó, *Convex hull lattices point generated* (`arXiv:2407.17210v1`,
24 July 2024), verified under standard Lean axioms.

## Main declarations

* **Foundations (`Defs`, `Configurations`, `CompleteConfigs`, `LatticeEquivalence`)**:
  Convex-set lattice `ConvexLattice E`, point-generated convex hull lattice `chLattice X`
  ($\mathscr{K}^d(X)$), relative convex hull closure `rchOperator X` and lattice `RchLattice X`
  ($\mathscr{K}_X^d(X)$), configuration morphisms/isomorphisms (`ConfigHom`, `WeakConfigHom`,
  `ConfigIso`, `ConfigAut`), relative extreme points `relExtremePoints`, configuration completion
  `configCompletion X` ($\overline{X}$), complete configurations `IsCompleteConfig`, lattice
  equivalence `ConfigEquiv` ($X \cong Y$), and the structure theorem
  `configEquiv_iff_completion_iso` ($X \cong Y \iff \overline{X} \simeq \overline{Y}$).
* **Planar families, cardinalities, and word-lattice models (`PlanarFamilies`, `PlanarAut`,
  `SmallConfigs`, `CountingInvariants`, `PlanarRealizations`, `PlanarNonEquiv`, `WordLattices`,
  `PlanarSymmetries`)**:
  Canonical realizations and intrinsic predicates for $L_n$, $T_n$, $D_{p,q}$, $I_{p,q}$, and
  $S_6$; closed-form lattice cardinalities `linear_chLattice_ncard`,
  `triangular_chLattice_ncard`, `diamond_chLattice_ncard`, `subdiamond_chLattice_ncard`, and
  `stdSporadic_chLattice_ncard`; pairwise non-equivalence across all planar families; factor-word
  and pair-factor-word lattice models `FactorWord n` ($\mathscr{W}(n)$) and `PairFactorWord p q`
  ($\mathscr{W}(p, q)$); configuration automorphism groups and lattice-automorphism symmetries.
* **Complete planar finiteness classification (`InfinitePlanar`, `FivePointConfigs`,
  `DiamondSubconfigs`, `PlanarClassification`)**:
  Infiniteness of $\mathscr{K}^2(V_5)$ (`infinite_chLattice_of_isV5Config`) and of configurations
  in B position (`infinite_chLattice_of_isBPosition`), five-point dichotomy, diamond/subdiamond
  extraction, classification of complete planar configurations with finite ch-lattice
  (`complete_planar_classification`), full planar classification up to equivalence
  (`finite_chLattice_planar_classes_iff`, `finite_chLattice_planar_nonempty_iff`), and the
  forbidden-subconfiguration characterization (`finite_chLattice_complete_planar_iff`).
* **Spatial configurations, cross operator, and polytope lattices (`CrossOperator`, `Spatial`,
  `PolytopeLattices`)**:
  Hyperplane cross operator `crossConfig` ($X * c$) and finiteness criteria
  (`chLattice_crossConfig_finite_iff_of_mem_completion` and
  `chLattice_crossConfig_dim_one_finite_iff`),
  classification of the five Platonic solids (`tetrahedron_chLattice_finite`,
  `octahedron_chLattice_finite`, `cube_chLattice_infinite`, `dodecahedron_chLattice_infinite`,
  `icosahedron_chLattice_infinite`), skew-line direct sums $L_p + L_q$
  (`skewLinesSum_chLattice_orderIso`) and $T_p + L_q$, and polytope-generated convex hull lattices
  $\mathscr{K}_k^d(\mathcal{F})$ (`chLatticePolytopes_le_chLattice_extremePoints`,
  `v5_polytopes_finite_vs_extremePoints_infinite`,
  `regularHexagon_diagonals_chLatticePolytopes_infinite`).

## Source correspondence

Covers Sections 1–5 of `cdlatticepg-24-7-24.tex` (`arXiv:2407.17210v1`), including
`\label{DefCHLat}`, and
`\label{TheoSecondCharac}`.

## Formalization Notes

Minor statement discrepancies regarding weak versus strict configuration morphisms, boundedness in
relative extreme-point generation, finiteness in the relative convex-hull lattice isomorphism,
automorphism groups of small symmetric configurations ($D_{1,1}$, $I_{1,1}$, $I_{0,2}$, and
$D_{p,p}/I_{p,p}$), completeness and empty-set hypotheses in the planar classifications, the
cross-operator position hypothesis $c \in \overline{X}$ in dimension $d \ge 2$, and the strict
open half-space condition for $T_p + L_q$ are documented with formal counterexamples and sharp
repairs in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_17210

end Papers.arxiv_2407_17210
