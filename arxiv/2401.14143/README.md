# Generalized (Co)homology of Symmetric Quandles over Homogeneous Beck Modules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Biswadeep Karmakar, Deepanshi Saraf, and Mahender Singh**,
*Generalized (co)homology of symmetric quandles over homogeneous Beck modules*,
`arXiv:2401.14143v1` (DOI: `10.1016/j.jpaa.2025.107956`, Journal of Pure and Applied Algebra).

## Scope

- **Axioms**: Every theorem, proposition, lemma, corollary, and counterexample in this
  formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Coverage**: All mathematical definitions, constructions, lemmas, propositions, theorems,
  corollaries, and remarks in compiled `2024Jan25gencohomsymmetricracks.tex`
  (Sections 2–7) are formalized inside `namespace Papers.arxiv_2401_14143`, built on reusable
  symmetric rack and symmetric quandle foundations in `PaperLib.Algebra.Quandle.Symmetric.*`
  and `TauCeti.BalancedTensorProduct`.
  - Section 2.1 Example 2.5 (the fundamental symmetric quandle of an unoriented surface-link,
    cited from Kamada–Oshiro) is a motivational geometric example from external literature rather
    than a theorem proved in this paper.
- **Convention**: We use Mathlib's left-acting rack convention `y ◃ x` for `x * y` and
  `y ◃⁻¹ x` for `x *⁻¹ y`, while preserving the source paper's subscript ordering `(x, y)` on
  module structure maps `ϕ_{x,y}`, `ψ_{x,y}` and factor sets `σ_{x,y}`.
- **Formalization notes**: Five mathematical discrepancies in `arXiv:2401.14143v1` were identified during
  formalization; each is documented in `## Formalization Notes` with exact compiled source
  locations, sharp amended statements, and compiling counterexamples on non-degenerate symmetric
  quandles.

## Reusable Foundation Modules (`PaperLib`)

Symmetric rack and symmetric quandle basics from Section 2.1 live in paper-independent modules
under `PaperLib.Algebra.Quandle.Symmetric`:

- `PaperLib.Algebra.Quandle.Symmetric.Basic`: `Quandle.SymmetricRack`, `Quandle.SymmetricQuandle`,
  `Quandle.SymRackHom`, `Quandle.SymRackEquiv`, and core algebraic identities.
- `PaperLib.Algebra.Quandle.Symmetric.Constructions`: trivial, conjugation, core, Alexander,
  and product symmetric racks and quandles.
- `PaperLib.Algebra.Quandle.Symmetric.Category`: categories `Quandle.SymRackCat` and
  `Quandle.SymQuandleCat` and forgetful functors.
- `PaperLib.Algebra.Quandle.Symmetric.Limits`: products, equalizers, pullbacks, terminal
  objects, and cartesian monoidal structures on `SymRackCat` and `SymQuandleCat`.
- `PaperLib.Algebra.Quandle.Symmetric.AssociatedGroup`: associated group `G_{(X, ρ_X)}`,
  universal property, right action on `X`, and functoriality.

## Paper Module Map (`Papers/arxiv_2401_14143/`)

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Trunks.lean` | §2.2 | Trunks, trunk maps, `Trunk.ofCategory`, `abTrunk`, `TrunkNatTrans`, category structure |
| `Modules.lean` | §3 | Associated trunk `SymRack.trunk`, `SymRackModule`, `SymQuandleModule`, trunk-map equivalence, `IsHomogeneous`, `SymRackModuleHom` |
| `ModuleCategory.lean` | §3 | Abelian categories `SymRackModuleCat` and `SymQuandleModuleCat`; equivalences with trunk-map subcategories |
| `ModuleExamples.lean` | §3 Ex. 3.3 | Trivial, product-of-automorphisms, exponent-dividing-4, and orbit modules; symmetric quandle specializations and Note #2 counterexamples |
| `BeckModules.lean` | §4 Props. 4.1–4.3 | Semidirect product `M.SemidirectProd`, internal abelian group object structure, `toBeckFunctor`, `ofBeckFunctor` |
| `BeckEquivalence.lean` | §4 Thms. 4.4–4.5 | `beckEquivalence` (`SymRackModuleCat X ≌ CommGrp (Over (SymRackCat.of X))`) and `quandleBeckEquivalence` |
| `Extensions.lean` | §5 Defs. 5.1–5.3, Thm. 5.4 | Abelian extensions, equivariant sections, fixed-point-free section existence, factor sets, and model extensions |
| `ExtensionCohomology.lean` | §5 Prop. 5.5, Cor. 5.6, Thms. 5.8–5.9 | Model equivalence, split extension criteria, `ExtCohomology₂`, `QuandleExtCohomology₂`, classification bijections, Note #3 counterexamples |
| `Algebra.lean` | §6 Defs. 6.1–6.2, Rem. 6.9 | `SymRackAlgebra` (`ℤ(X, ρ_X)`), `SymQuandleAlgebra`, universal properties, augmentations, `TrivialMod`, generator non-degeneracy |
| `BracketCombinatorics.lean` | §6 | Iterated brackets `[x_1 ⋯ x_n]`, omission/action/flip faces, simplicial and consecutive-duplicate identities |
| `ChainComplex.lean` | §6 Lem. 6.4 | Free chain complex `FreeRackChain`, boundary `∂_n`, `∂_n ∘ ∂_{n+1} = 0`, degenerate submodules `U_n`, `V_n`, `D_n^{SR}`, invariance on `U_n` |
| `DegenerateSubcomplex.lean` | §6 Lem. 6.5, Props. 6.6 & 6.8 | Invariance on `V_n`, `D_n^{SR}`, `D_n^{SQ}`; quotient chain complexes `SymRackQuotChain` and `SymQuandleQuotChain` |
| `Cohomology.lean` | §6 | `SymRackHomology`, `SymQuandleHomology` (via `TauCeti.BalancedTensorProduct`), `SymRackCohomology`, `SymQuandleCohomology` |
| `LowDegreeCohomology.lean` | §6 Rems. 6.9–6.10 | Explicit 1-cochains, 2-cocycles, 2-coboundaries, Kamada–Oshiro trivial-coefficient specialization (`∂_1 = 0`), non-vacuity benchmarks |
| `HomogeneousModules.lean` | §6 Rems. 6.3 & 6.7 | `constSymRackModuleEquivalence`, `constSymQuandleModuleEquivalence`, abelianity and enough projectives/injectives, Note #4 counterexample, `extCohomology₂EquivSymRackCohomology₂`, `quandleExtCohomology₂EquivSymQuandleCohomology₂` |
| `AssociatedGroupCohomology.lean` | §7 Thm. 7.1 | `symRackCohomology₂TrivialEquivGroupH1` (`H^2_{SR}((X, ρ_X), A) ≃+ H^1(G_{(X, ρ_X)}, InvolutionHom X A)`), Note #5 counterexample on `Conj (Equiv.Perm (Fin 3))` over `ZMod 3` |

Root entry point: `Papers/arxiv_2401_14143.lean` (`Papers.arxiv_2401_14143`).

## Formalization Notes

The notes below record mathematical discrepancies encountered in the compiled LaTeX source
`2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`,
Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh, *Generalized (co)homology of symmetric
quandles over homogeneous Beck modules*, DOI `10.1016/j.jpaa.2025.107956`) together with the
amended statements and compiling Lean 4 counterexamples in `Papers.arxiv_2401_14143`.

---

### 1. Section 3 — Fourth Preferred Square of the Associated Trunk (`lines 240–244`)

- **Compiled source**: In Section 3 (`lines 240–244`), the fourth preferred square of
  $\mathrm{T}(X, \rho_X)$ prints the left vertical arrow as $x \xrightarrow{\mathrm{id}_x} \rho_X(x)$,
  with top horizontal arrow $\beta_{x,y} : x \to x * y$ and bottom horizontal arrow
  $\beta_{\rho_X(x),y} : \rho_X(x) \to \rho_X(x) * y$.
- **Note**: In the definition of the generators of $\mathrm{T}(X, \rho_X)$,
  $\beta_{x,y}$ has domain $y$ (not $x$) and codomain $x * y$; likewise, $\mathrm{id}_x$ has
  codomain $x$ rather than $\rho_X(x)$. Under a trunk map to $\mathbf{Ab}$, the intended
  commutativity condition is relation (M5) on `line 270`,
  $\psi_{\rho_X(x), y} = \eta_{x * y} \circ \psi_{x, y} : A_y \to A_{\rho_X(x) * y}$, which
  requires the left vertical arrow to be $y \xrightarrow{\mathrm{id}_y} y$.
- **Formalization**: Formalized with left vertical arrow $\mathrm{id}_y : y \to y$ and horizontal arrows
  $\beta_{x,y} : y \to x * y$ and $\beta_{\rho_X(x),y} : y \to \rho_X(x) * y$ in
  `Papers.arxiv_2401_14143.SymRack.TrunkSquare.psiSymm` (`Modules.lean`), matching (M5).

---

### 2. Section 3 — Example 3.3, Parts (2) and (4) (`lines 297–320`)

- **Compiled source**: Example 3.3 (`lines 297–320`) states parts (1)–(4) simultaneously for a
  symmetric rack or symmetric quandle $(X, \rho_X)$. In part (2) (`lines 301–302`),
  $\phi_{x,y} = \prod_{i \in I} \alpha_i$ (for involutory automorphisms $\alpha_i \in \mathrm{Aut}(G_i)$)
  and $\psi_{x,y} = 0$. In part (4) (`lines 304–320`), fibers are assigned by
  $A_x = A_{\rho_X(x)} := A_{[x]}$ over $G_{(X,\rho_X)}$-orbits $[x]$, with $\phi_{x,y} = f_{[x]}$,
  $\psi_{x,y} = 0$, and $\eta_x = g_{[x]}$ ($f_{[x]}^2 = g_{[x]}^2 = \mathrm{id}$,
  $f_{[x]} g_{[x]} = g_{[x]} f_{[x]}$).
- **Discrepancies**:
  1. **Symmetric quandle axiom (M9)**: For a nonempty symmetric quandle with $\psi_{x,y} = 0$,
     axiom (M9) ($\phi_{x,x}(a) + \psi_{x,x}(a) = a$) forces $\phi_{x,x} = \mathrm{id}$. Thus
     parts (2) and (4) produce symmetric rack modules in general, but fail (M9) as symmetric
     quandle modules whenever $\alpha_i \neq \mathrm{id}$ (part (2)) or $f_{[x]} \neq \mathrm{id}$
     (part (4)).
  2. **Orbit invariance under $\rho_X$ in part (4)**: The identification
     $A_x = A_{\rho_X(x)} := A_{[x]}$ on `line 305` assumes $[\rho_X(x)] = [x]$, which need not
     hold for a general symmetric rack or quandle (since the right action of $G_{(X,\rho_X)}$
     preserves rack orbits while $\rho_X$ may interchange distinct rack orbits).
- **Counterexamples**:
  - `Papers.arxiv_2401_14143.SymRackModule.not_isQuandleModule_prodAuto_counterexample`
    (`ModuleExamples.lean`): on the symmetric quandle `SymQuandle.TrivialSwapBool` with fiber
    $\mathbb{Z}$ and $\alpha = -\mathrm{id}$, `SymRackModule.prodAuto` fails (M9).
  - `Papers.arxiv_2401_14143.SymRackModule.orbit_symm_ne_orbit_trivialSwapBool`
    (`ModuleExamples.lean`): on `SymQuandle.TrivialSwapBool`,
    $[\rho_X(\mathrm{false})] \neq [\mathrm{false}]$ in `OrbitQuot`.
  - `Papers.arxiv_2401_14143.SymRackModule.not_isQuandleModule_ofOrbits_counterexample`
    (`ModuleExamples.lean`): on `SymQuandle.TrivialSwapBool` with fiber $\mathbb{Z}$ and
    $f = -\mathrm{id}$, `SymRackModule.ofOrbits` fails (M9).
- **Repairs**:
  - For symmetric racks, `SymRackModule.prodAuto` holds for all commuting involutory
    automorphisms; for symmetric quandles, `SymQuandleModule.prodAuto` requires $\alpha_i = \mathrm{id}$.
  - For part (4), `SymRackModule.ofOrbits` includes an explicit involutive family of fiber
    isomorphisms $e_{[x]} : A_{[x]} \simeq_+ A_{[\rho_X(x)]}$ intertwining $f$ and $g$, and
    `SymQuandleModule.ofOrbits` requires $f_{[x]} = \mathrm{id}$.

---

### 3. Section 5 — Split Extensions and Classification of Abelian Extensions (`lines 723–757`)

- **Compiled source**: Corollary 5.6 (`lines 723–733`) asserts the equivalence of
  (1) existence of a splitting symmetric rack homomorphism $s$ with $f s = \mathrm{id}_X$ and
  $s \rho_X = \rho_E s$, (2) existence of a section with trivial factor set, and (3) every
  section's factor set is a coboundary. Theorem 5.8 (`lines 742–744`) and Theorem 5.9
  (`lines 755–757`) assert that
  $\mathcal{H}^2_{\mathrm{SR}}(X, \mathscr{F})$ and $\mathcal{H}^2_{\mathrm{SQ}}(X, \mathscr{F})$
  are in bijection with equivalence classes of all abelian extensions of $(X, \rho_X)$ by
  $\mathscr{F}$.
- **Note**: In Section 5, a section $s : X \to E$ is required to be involution-equivariant
  ($s \circ \rho_X = \rho_E \circ s$). When $\rho_X$ has a fixed point $x_0 = \rho_X(x_0)$, an
  extension satisfying (E1)–(E3) (and (F4) in the quandle case) need not admit any equivariant
  section. On the one-element trivial symmetric quandle `Unit` with trivial module
  `SymQuandleModule.trivial Unit ℤ`, the extension $E = \mathbb{Z}$ with trivial rack operation
  and good involution $\rho_E(n) = 1 - n$ has no fixed points in $E$ and hence no equivariant
  section:
  1. In Corollary 5.6, condition (3) holds vacuously (there are no equivariant
     sections), while conditions (1) and (2) fail.
  2. In Theorems 5.8 and 5.9, both
     cohomology groups $\mathcal{H}^2_{\mathrm{SR}}(\mathrm{Unit}, \mathbb{Z})$ and
     $\mathcal{H}^2_{\mathrm{SQ}}(\mathrm{Unit}, \mathbb{Z})$ are subsingletons, whereas the
     unsectioned extension and the zero model extension represent two distinct equivalence classes.
- **Counterexamples**:
  - `Papers.arxiv_2401_14143.unsectionedIntExt` and
    `Papers.arxiv_2401_14143.not_split_of_vacuous_section_counterexample`
    (`ExtensionCohomology.lean`).
  - `Papers.arxiv_2401_14143.nonEquivalent_unsectioned_extensions_counterexample`
    (`ExtensionCohomology.lean`).
- **Repairs**:
  - Corollary 5.6 holds under the explicit hypothesis `E.HasEquivariantSection`
    (`SymRackExtension.isSplit_iff_exists_section_factorSet_zero`,
    `SymRackExtension.isSplit_iff_forall_section_coboundary`).
  - Theorems 5.8 and 5.9 classify
    equivalence classes of extensions admitting an equivariant section
    (`extCohomology₂EquivSectionedClasses`, `quandleExtCohomology₂EquivSectionedClasses`).
  - Whenever $\rho_X$ is fixed-point-free ($\forall x, \rho_X(x) \neq x$), every abelian extension
    automatically admits an equivariant section (`SymRackExtension.hasEquivariantSection_of_symm_ne`),
    yielding unconditional bijections over all extensions (`extCohomology₂EquivClassesOfSymmNe`,
    `quandleExtCohomology₂EquivClassesOfSymmNe`).

---

### 4. Section 6 — Remark 6.3 on Homogeneous Modules (`lines 792–794`)

- **Compiled source**: Section 3 (`lines 291–293`, `323–333`) defines a module
  $\mathscr{F} = (A, \phi, \psi, \eta)$ to be *homogeneous* if $A_x \cong A_y$ for all $x, y \in X$,
  and defines morphisms as arbitrary families $f = \{f_x : A_x \to A'_x \mid x \in X\}$ commuting
  with $\phi, \psi, \eta$. Section 6, Remark 6.3 (`lines 792–794`) asserts
  that the category of homogeneous $(X, \rho_X)$-modules is equivalent to the category of modules
  over $\mathbb{Z}(X, \rho_X)$ (and hence abelian with enough projectives and injectives).
- **Note**: In the full subcategory of $\mathbf{SRMod}_{(X,\rho_X)}$ (or
  $\mathbf{SQMod}_{(X,\rho_X)}$) spanned by modules satisfying `IsHomogeneous`
  ($\forall x\,y,\, A_x \simeq_+ A_y$), basepoint-dependent morphisms $(f_x)_{x \in X}$ allow
  idempotents whose images have non-isomorphic fibers across distinct orbits of $X$. Specifically,
  on the conjugation symmetric quandle $X = \mathrm{Conj}(S_3)$ with trivial module fiber
  $\mathbb{Z}/2\mathbb{Z}$, the endomorphism $e$ equal to $\mathrm{id}$ on the orbit $\{1\}$ and
  $0$ on all other elements is an idempotent in the full subcategory on `IsHomogeneous` that has
  no kernel/image splitting inside that full subcategory. Consequently, the literal full
  subcategory on `IsHomogeneous` is neither idempotent-complete, abelian, nor equivalent to
  $\mathbf{Mod}_R$ for any ring $R$.
- **Counterexamples**:
  - `Papers.arxiv_2401_14143.conjPermFin3Idempotent`,
    `Papers.arxiv_2401_14143.isEmpty_abelian_homogeneousQuandleFullSubcat`, and
    `Papers.arxiv_2401_14143.isEmpty_equiv_moduleCat_homogeneousQuandleFullSubcat`
    (`HomogeneousModules.lean`).
- **Formalization**: Using constant-fiber homogeneous modules $\mathscr{F} = (A, \phi, \psi, \eta)$ with
  basepoint-independent morphisms $f : A \to A'$ (matching the notation in `line 1005`), the
  categories `ConstSymRackModuleCat X` and `ConstSymQuandleModuleCat X` are equivalent to
  `ModuleCat (SymRackAlgebra X)` and `ModuleCat (SymQuandleAlgebra X)`
  (`constSymRackModuleEquivalence`, `constSymQuandleModuleEquivalence`), and hence abelian with
  enough projectives and injectives (`HomogeneousModules.lean`).

---

### 5. Section 7 — Theorem 7.1 Coefficient Group `Hom(X, A)` (`lines 1090–1093`, `line 1140`)

- **Compiled source**: Theorem 7.1 (`lines 1090–1093`) views an abelian group $A$ as a symmetric
  rack with trivial rack operation and involution $a \mapsto -a$, defines $\mathrm{Hom}(X, A)$ as
  the abelian group of *symmetric rack homomorphisms* $(X, \rho_X) \to (A, -)$, and asserts
  $H^2_{SR}((X, \rho_X), A) \cong H^1(G_{(X, \rho_X)}, \mathrm{Hom}(X, A))$ under
  $(e_x \cdot f)(z) = f(z * x)$.
- **Note**:
  1. A symmetric rack homomorphism $f : (X, \rho_X) \to (A, -)$ into a trivial rack satisfies
     $f(x * y) = f(x) * f(y) = f(x)$, which forces the left $G_{(X,\rho_X)}$-action to be trivial
     and fails to contain the maps $\sigma'(x)(y) = \sigma(y, x)$ constructed in the proof
     (`line 1140`). In fact, the proof (`lines 1096–1097, 1117, 1140, 1191`) uses only
     involution-equivariant set maps $f : X \to A$ satisfying $f(\rho_X(x)) = -f(x)$.
     On $X = \mathrm{Conj}(S_3)$ with $A = \mathbb{Z}/3\mathbb{Z}$, the group of literal symmetric
     rack homomorphisms `LiteralSymRackHomCoeff X A` and its $H^1$ are subsingletons, while
     $H^2_{SR}(X, A)$ is nontrivial, so no group isomorphism exists with literal symmetric rack
     homomorphisms as coefficients.
  2. In the proof (`line 1140`), $\sigma'(x)(\rho_X(y)) = \sigma(\rho_X(y), x) = -\sigma(x, y)$
     is a minor argument-order typo for $-\sigma(y, x)$.
- **Counterexamples**:
  - `Papers.arxiv_2401_14143.subsingleton_literalSymRackHom_groupH1_conjPermFin3_zmod3`,
    `Papers.arxiv_2401_14143.nontrivial_symRackCohomology₂_conjPermFin3_zmod3`, and
    `Papers.arxiv_2401_14143.not_nonempty_literalSymRackHom_addEquiv`
    (`AssociatedGroupCohomology.lean`).
- **Formalization**: Using involution-equivariant maps `InvolutionHom X A` ($f(\rho_X(x)) = -f(x)$) with
  left action $(e_x \cdot f)(z) = f(z * x)$, the isomorphism
  $H^2_{SR}((X, \rho_X), A) \cong H^1(G_{(X, \rho_X)}, \mathrm{InvolutionHom}(X, A))$ holds for
  every symmetric rack $(X, \rho_X)$ and abelian group $A$
  (`symRackCohomology₂TrivialEquivGroupH1`, with non-abelian nontriviality benchmark
  `nontrivial_involutionHom_groupH1_conjPermFin3_zmod3` in `AssociatedGroupCohomology.lean`).

## Source & Attribution

- **Title**: *Generalized (co)homology of symmetric quandles over homogeneous Beck modules*
- **Author(s)**: Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh
- **Copyright**: Copyright © 2024–2025 Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh (2024 arXiv:2401.14143v1 preprint; 2025 JPAA publication; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14143 (`arXiv:2401.14143v1`); DOI: https://doi.org/10.1016/j.jpaa.2025.107956; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
