module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v1), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Papers.arxiv_2404_19710.RankDecomposition
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# Quotient Representations, Relative Singular Homology, and Classifying Spaces

This module formalizes Section 2.2 and Appendix Section 6.3 of Beshkov and Einevoll
(arXiv:2404.19710v1) under standard Lean axioms. Given $\mathcal{M} \subseteq \mathbb{R}^m$
and a ReLU network $\Phi^K : \mathbb{R}^m \to \mathbb{R}^{n_K}$ with rank regions $\Omega_n^K$:

1. **Fiber quotient equivalence**: `ReluNetwork.neuralQuotientHomeomorph` ($\mathcal{M} /
   {\sim_{\Phi}} \simeq_t \Phi^K(\mathcal{M})$ for compact $\mathcal{M}$) and
   `ReluNetwork.neuralRepresentationHomologyIso` ($H_i(\mathcal{M} / {\sim_{\Phi}}; R) \cong
   H_i(\Phi^K(\mathcal{M}); R)$).
2. **Intermediate rank-0 quotient**: `ReluNetwork.rankZeroSubspace`, `ReluNetwork.rankZeroSetoid`,
   `ReluNetwork.psiZero`, and `ReluNetwork.liftRankZeroQuotient`.
3. **Long exact sequence of $(\mathcal{M}, \Omega_0^K)$**: `ReluNetwork.rankZeroTopPair`, exactness
   theorems, and `ReluNetwork.rankZeroTopPairHomologyIso` when $\Omega_0^K$ is contractible.
4. **Sequential low-rank triples**: `cumulativeLowRankSubspace`, `lowRankStepTriple`, and
   `lowRankStepHomologyIso`.
5. **Pair-homotopy invariance and representation classifying space conjecture**:
   `PairHomotopyEquiv`, `PairHomotopyClasses`, `GeneratedByPairHomotopyClasses`,
   `ReluNetwork.destructiveSubspace`, `AdmissibleLowRankSubsets`,
   `IsCompactConnectedSubmanifold`, `SubmanifoldMapImages`, `SubmanifoldMapImageClasses`, and
   `RepresentationClassifyingSpaceConjecture`.

Concrete relative homology computations and classifying space calculations for $S^1$ and $T^2$
(Appendix Section 6.4) reside in `Papers.arxiv_2404_19710.ClassifyingSpaces`.

## Main declarations

* `Papers.arxiv_2404_19710.quotientKerHomeomorphRange`,
  `Papers.arxiv_2404_19710.ReluNetwork.neuralQuotientHomeomorph`,
  `Papers.arxiv_2404_19710.ReluNetwork.neuralRepresentationHomologyIso`
* `Papers.arxiv_2404_19710.ReluNetwork.rankZeroSubspace`,
  `Papers.arxiv_2404_19710.ReluNetwork.psiZero`,
  `Papers.arxiv_2404_19710.ReluNetwork.liftRankZeroQuotient`,
  `Papers.arxiv_2404_19710.ReluNetwork.rankZeroTopPair`,
  `Papers.arxiv_2404_19710.ReluNetwork.rankZeroTopPairHomologyIso`
* `Papers.arxiv_2404_19710.cumulativeLowRankSubspace`,
  `Papers.arxiv_2404_19710.lowRankStepTriple`,
  `Papers.arxiv_2404_19710.lowRankStepHomologyIso`
* `Papers.arxiv_2404_19710.singularHomologyIsoOfPairHomotopyEquiv`,
  `Papers.arxiv_2404_19710.PairHomotopyEquiv`,
  `Papers.arxiv_2404_19710.PairHomotopyClasses`,
  `Papers.arxiv_2404_19710.GeneratedByPairHomotopyClasses`,
  `Papers.arxiv_2404_19710.ReluNetwork.destructiveSubspace`,
  `Papers.arxiv_2404_19710.AdmissibleLowRankSubsets`,
  `Papers.arxiv_2404_19710.IsCompactConnectedSubmanifold`,
  `Papers.arxiv_2404_19710.SubmanifoldMapImages`,
  `Papers.arxiv_2404_19710.SubmanifoldMapImageClasses`,
  `Papers.arxiv_2404_19710.RepresentationClassifyingSpaceConjecture`

## Source correspondence

* Section 2.2, line 140: `quotientKerHomeomorphRange`, `ReluNetwork.neuralQuotientHomeomorph`,
  `ReluNetwork.neuralRepresentationHomologyIso`.
* Section 2.2, Eq. (5) (lines 142–153): `ReluNetwork.rankZeroSubspace`, `ReluNetwork.psiZero`,
  `ReluNetwork.liftRankZeroQuotient`.
* Section 2.2, Eqs. (6)–(8) (lines 154–178): `ReluNetwork.rankZeroTopPair`,
  `ReluNetwork.rankZeroTopPair_exact_*`, `ReluNetwork.rankZeroTopPairHomologyIso`.
* Section 2.2, Eq. (9) (lines 179–190): `cumulativeLowRankSubspace`, `lowRankStepTriple`,
  `lowRankStepTriple_exact_*`, `lowRankStepHomologyIso`.
* Appendix Section 6.3, Eq. (11) & Conjecture (lines 191, 374–389):
  `singularHomologyIsoOfPairHomotopyEquiv`, `representationClassifyingSpace`, `PairHomotopyEquiv`,
  `PairHomotopyClasses`, `GeneratedByPairHomotopyClasses`,
  `relativeHomologyRankProfile_eq_of_pairHomotopyEquiv`, `ReluNetwork.destructiveSubspace`,
  `AdmissibleLowRankSubsets`, `IsCompactConnectedSubmanifold`, `SubmanifoldMapImages`,
  `SubmanifoldMapImageClasses`, `RepresentationClassifyingSpaceConjecture`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology

/-! ### 1. Compact-to-Hausdorff Quotient Equivalence and Singular Homology Isomorphism -/

/-- The canonical bijection `Setoid.quotientKerEquivRange f : Quotient (Setoid.ker f) ≃ Set.range f`
associated to a continuous map `f : X → Y` is continuous with respect to the quotient topology on
`Quotient (Setoid.ker f)` and the subspace topology on `Set.range f`. -/
theorem continuous_quotientKerEquivRange {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Continuous (Setoid.quotientKerEquivRange f) := by
  refine Continuous.subtype_mk (continuous_quot_lift _ hf) _

/-- When `X` is compact and `Y` is Hausdorff (`T2Space`), any continuous map `f : X → Y` induces a
homeomorphism `Quotient (Setoid.ker f) ≃ₜ Set.range f` between the quotient space $X / {\sim_f}$
(where $x \sim_f y \iff f(x) = f(y)$) and the image $f(X)$. -/
noncomputable def quotientKerHomeomorphRange {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    Quotient (Setoid.ker f) ≃ₜ Set.range f :=
  Continuous.homeoOfEquivCompactToT2 (continuous_quotientKerEquivRange hf)

@[simp]
theorem quotientKerHomeomorphRange_mk_coe {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) (x : X) :
    ((quotientKerHomeomorphRange hf ⟦x⟧ : Set.range f) : Y) = f x := by rfl

namespace ReluNetwork

variable {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ))

/-- The equivalence relation $\sim_{\Phi}$ on an input space $\mathcal{M} \subseteq \mathbb{R}^m$
induced by a ReLU network $\Phi^K$, defined by $x \sim_{\Phi} y \iff \Phi^K(x) = \Phi^K(y)$. -/
abbrev evalKerSetoid : Setoid M := Setoid.ker (M.domRestrict net.eval)

theorem evalKerSetoid_rel (x y : M) :
    (net.evalKerSetoid M) x y ↔ net.eval x.1 = net.eval y.1 := by exact Iff.rfl

/-- The quotient space $\mathcal{M} / {\sim_{\Phi}}$ of an input manifold $\mathcal{M}$ by the
fibers of $\Phi^K$. -/
abbrev NeuralQuotient : Type := Quotient (net.evalKerSetoid M)

/-- Canonical homeomorphism between `Set.range (M.domRestrict net.eval)` and
`net.neuralRepresentation M = net.eval '' M`. -/
def rangeDomRestrictHomeomorph :
    Set.range (M.domRestrict net.eval) ≃ₜ net.neuralRepresentation M where
  toFun y := ⟨y.1, (net.mem_neuralRepresentation_iff M y.1).mpr <| by
    rcases y.2 with ⟨x, hx⟩
    exact ⟨x.1, x.2, hx⟩⟩
  invFun y := ⟨y.1, by
    rcases (net.mem_neuralRepresentation_iff M y.1).mp y.2 with ⟨x, hxM, hx⟩
    exact ⟨⟨x, hxM⟩, hx⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk continuous_subtype_val fun y ↦
      (net.mem_neuralRepresentation_iff M y.1).mpr <| by
        rcases y.2 with ⟨x, hx⟩
        exact ⟨x.1, x.2, hx⟩
  continuous_invFun :=
    Continuous.subtype_mk continuous_subtype_val fun y ↦ by
      rcases (net.mem_neuralRepresentation_iff M y.1).mp y.2 with ⟨x, hxM, hx⟩
      exact ⟨⟨x, hxM⟩, hx⟩

/-- The canonical bijection between the fiber quotient $\mathcal{M} / {\sim_{\Phi}}$ and the neural
representation $\Phi^K(\mathcal{M}) = \mathrm{range}(\Phi^K|_{\mathcal{M}})$. -/
noncomputable def neuralQuotientEquiv :
    net.NeuralQuotient M ≃ net.neuralRepresentation M :=
  (Setoid.quotientKerEquivRange (M.domRestrict net.eval)).trans
    (net.rangeDomRestrictHomeomorph M).toEquiv

@[simp]
theorem neuralQuotientEquiv_mk_coe (x : M) :
    ((net.neuralQuotientEquiv M ⟦x⟧ : net.neuralRepresentation M) : Fin nK → ℝ) =
      net.eval x.1 := by rfl

theorem continuous_neuralQuotientEquiv :
    Continuous (net.neuralQuotientEquiv M) := by
  have hrestrict : Continuous (M.domRestrict net.eval) :=
    net.continuous_eval.comp continuous_subtype_val
  exact (net.rangeDomRestrictHomeomorph M).continuous.comp
    (continuous_quotientKerEquivRange hrestrict)

/-- For a compact input space $\mathcal{M} \subseteq \mathbb{R}^m$, the quotient space
$\mathcal{M} / {\sim_{\Phi}}$ is canonically homeomorphic to the neural representation
$\Phi^K(\mathcal{M}) \subseteq \mathbb{R}^{n_K}$. -/
noncomputable def neuralQuotientHomeomorph [CompactSpace M] :
    net.NeuralQuotient M ≃ₜ net.neuralRepresentation M :=
  Continuous.homeoOfEquivCompactToT2 (net.continuous_neuralQuotientEquiv M)

@[simp]
theorem neuralQuotientHomeomorph_toEquiv [CompactSpace M] :
    (net.neuralQuotientHomeomorph M).toEquiv = net.neuralQuotientEquiv M := by rfl

@[simp]
theorem neuralQuotientHomeomorph_mk_coe [CompactSpace M] (x : M) :
    ((net.neuralQuotientHomeomorph M ⟦x⟧ : net.neuralRepresentation M) : Fin nK → ℝ) =
      net.eval x.1 :=
  net.neuralQuotientEquiv_mk_coe M x

/-- In `TopCat`, the quotient space $\mathcal{M} / {\sim_{\Phi}}$ is isomorphic to the neural
representation $\Phi^K(\mathcal{M})$ whenever $\mathcal{M}$ is compact. -/
noncomputable def neuralQuotientTopIso [CompactSpace M] :
    TopCat.of (net.NeuralQuotient M) ≅ TopCat.of (net.neuralRepresentation M) :=
  TopCat.isoOfHomeo (net.neuralQuotientHomeomorph M)

/-- The singular homology groups $H_i(\mathcal{M} / {\sim_{\Phi}}; R)$ and
$H_i(\Phi^K(\mathcal{M}); R)$ are canonically isomorphic in every degree $i \in \mathbb{N}$ whenever
$\mathcal{M} \subseteq \mathbb{R}^m$ is compact. -/
noncomputable def neuralRepresentationHomologyIso [CompactSpace M]
    {C : Type*} [Category C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (i : ℕ) :
    ((singularHomologyFunctor C i).obj R).obj (TopCat.of (net.NeuralQuotient M)) ≅
      ((singularHomologyFunctor C i).obj R).obj (TopCat.of (net.neuralRepresentation M)) :=
  ((singularHomologyFunctor C i).obj R).mapIso (net.neuralQuotientTopIso M)

@[simp]
theorem neuralRepresentationHomologyIso_hom [CompactSpace M]
    {C : Type*} [Category C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (i : ℕ) :
    (net.neuralRepresentationHomologyIso M R i).hom =
      ((singularHomologyFunctor C i).obj R).map (net.neuralQuotientTopIso M).hom := by rfl

@[simp]
theorem neuralRepresentationHomologyIso_inv [CompactSpace M]
    {C : Type*} [Category C] [HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (i : ℕ) :
    (net.neuralRepresentationHomologyIso M R i).inv =
      ((singularHomologyFunctor C i).obj R).map (net.neuralQuotientTopIso M).inv := by rfl

/-! ### 2. Intermediate Rank-0 Quotient Map $\Psi_0^K : \mathcal{M} \to \mathcal{M} / \Omega_0^K$ -/

/-- The rank-0 subspace $\Omega_0^K \subseteq \mathcal{M}$, viewed as a subset of the subtype
$\mathcal{M}$. -/
def rankZeroSubspace : Set M :=
  {x : M | (x : Fin m → ℝ) ∈ net.rankRegion M 0}

theorem rankZeroSubspace_def :
    net.rankZeroSubspace M = {x : M | (x : Fin m → ℝ) ∈ net.rankRegion M 0} := by rfl

@[simp]
theorem mem_rankZeroSubspace_iff (x : M) :
    x ∈ net.rankZeroSubspace M ↔ net.localRank x.1 = 0 := by
  simp [rankZeroSubspace, mem_rankRegion_iff]

/-- The binary relation on $\mathcal{M}$ that identifies all points of the rank-0 subspace
$\Omega_0^K$ into a single equivalence class and acts as equality outside $\Omega_0^K$. -/
def rankZeroRel (x y : M) : Prop :=
  x = y ∨ (x ∈ net.rankZeroSubspace M ∧ y ∈ net.rankZeroSubspace M)

theorem rankZeroRel_refl (x : M) : net.rankZeroRel M x x := Or.inl rfl

theorem rankZeroRel_symm {x y : M} (h : net.rankZeroRel M x y) :
    net.rankZeroRel M y x := by
  rcases h with rfl | ⟨hx, hy⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hy, hx⟩

theorem rankZeroRel_trans {x y z : M} (hxy : net.rankZeroRel M x y)
    (hyz : net.rankZeroRel M y z) : net.rankZeroRel M x z := by
  rcases hxy with rfl | ⟨hx, hy⟩
  · exact hyz
  · rcases hyz with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-- The setoid on $\mathcal{M}$ collapsing $\Omega_0^K$ to a single equivalence class. -/
def rankZeroSetoid : Setoid M where
  r := net.rankZeroRel M
  iseqv := ⟨net.rankZeroRel_refl M, net.rankZeroRel_symm M, net.rankZeroRel_trans M⟩

@[simp]
theorem rankZeroSetoid_rel (x y : M) :
    (net.rankZeroSetoid M) x y ↔
      x = y ∨ (x ∈ net.rankZeroSubspace M ∧ y ∈ net.rankZeroSubspace M) := by exact Iff.rfl

/-- The quotient space $\mathcal{M} / \Omega_0^K$ obtained by gluing all points of the rank-0 region
$\Omega_0^K$ into one equivalence class $[p]$. -/
abbrev RankZeroQuotient : Type := Quotient (net.rankZeroSetoid M)

/-- The intermediate continuous quotient map
$\Psi_0^K : C(\mathcal{M}, \mathcal{M} / \Omega_0^K)$ sending every $x \in \Omega_0^K$ to the
common rank-0 class $[p]$ and acting injectively on $\mathcal{M} \setminus \Omega_0^K$. -/
def psiZero : C(M, net.RankZeroQuotient M) :=
  ⟨Quotient.mk (net.rankZeroSetoid M), continuous_quotient_mk'⟩

theorem psiZero_def :
    net.psiZero M = ⟨Quotient.mk (net.rankZeroSetoid M), continuous_quotient_mk'⟩ := by rfl

@[simp]
theorem psiZero_apply (x : M) :
    net.psiZero M x = Quotient.mk (net.rankZeroSetoid M) x := by rfl

theorem psiZero_surjective : Function.Surjective (net.psiZero M) :=
  Quotient.mk''_surjective

theorem psiZero_eq_iff (x y : M) :
    net.psiZero M x = net.psiZero M y ↔
      x = y ∨ (x ∈ net.rankZeroSubspace M ∧ y ∈ net.rankZeroSubspace M) :=
  Quotient.eq

/-- All points $x, y \in \Omega_0^K$ are mapped by $\Psi_0^K$ to the same equivalence class $[p]$ in
$\mathcal{M} / \Omega_0^K$. -/
theorem psiZero_eq_of_mem_rankZero {x y : M}
    (hx : x ∈ net.rankZeroSubspace M) (hy : y ∈ net.rankZeroSubspace M) :
    net.psiZero M x = net.psiZero M y :=
  (net.psiZero_eq_iff M x y).mpr (Or.inr ⟨hx, hy⟩)

/-- Outside $\Omega_0^K$, the intermediate map $\Psi_0^K$ separates points (acts as the identity on
equivalence classes). -/
theorem psiZero_eq_iff_of_not_mem_rankZero {x y : M}
    (hx : x ∉ net.rankZeroSubspace M) :
    net.psiZero M x = net.psiZero M y ↔ x = y := by
  rw [psiZero_eq_iff]
  exact ⟨fun h ↦ h.elim id fun hxy ↦ False.elim (hx hxy.1), Or.inl⟩

/-- When $\Phi^K$ maps the entire rank-0 subspace $\Omega_0^K$ to a single point $p_0 \in
\mathbb{R}^{n_K}$, $\Phi^K|_{\mathcal{M}}$ descends to a unique continuous map on the quotient
$\mathcal{M} / \Omega_0^K$. -/
def liftRankZeroQuotient (p₀ : Fin nK → ℝ)
    (hp₀ : ∀ x ∈ net.rankZeroSubspace M, net.eval x.1 = p₀) :
    C(net.RankZeroQuotient M, Fin nK → ℝ) where
  toFun := Quotient.lift (M.domRestrict net.eval) fun x y hxy ↦ by
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · exact (hp₀ x hx).trans (hp₀ y hy).symm
  continuous_toFun := continuous_quot_lift _ (net.continuous_eval.comp continuous_subtype_val)

theorem liftRankZeroQuotient_comp_psiZero (p₀ : Fin nK → ℝ)
    (hp₀ : ∀ x ∈ net.rankZeroSubspace M, net.eval x.1 = p₀) (x : M) :
    net.liftRankZeroQuotient M p₀ hp₀ (net.psiZero M x) = net.eval x.1 := by rfl

/-! ### 3. Relative Homology of $(\mathcal{M}, \Omega_0^K)$ and Contractible $\Omega_0^K$ -/

/-- The topological pair $(\mathcal{M}, \Omega_0^K)$ as an object of `TopPair.{0}`. -/
@[expose] def rankZeroTopPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of M) (net.rankZeroSubspace M)

@[simp]
theorem rankZeroTopPair_fst :
    (net.rankZeroTopPair M).fst = TopCat.of M := by rfl

@[simp]
theorem rankZeroTopPair_snd :
    (net.rankZeroTopPair M).snd = TopCat.of (net.rankZeroSubspace M) := by rfl

section LongExactSequence

variable {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (R : A)

/-- Exactness of the relative singular homology sequence of $(\mathcal{M}, \Omega_0^K)$ at
$H_i(\Omega_0^K; R)$:
$$H_{i+1}(\mathcal{M}, \Omega_0^K; R) \xrightarrow{\partial^*} H_i(\Omega_0^K; R)
  \xrightarrow{\iota^*} H_i(\mathcal{M}; R).$$ -/
theorem rankZeroTopPair_exact_subspace (i : ℕ) :
    (ShortComplex.mk _ _
      ((net.rankZeroTopPair M).singularHomologyδ_comp R (i + 1) i)).Exact :=
  (net.rankZeroTopPair M).singularHomology_exact_subspace R (i + 1) i

/-- Exactness of the relative singular homology sequence of $(\mathcal{M}, \Omega_0^K)$ at
$H_i(\mathcal{M}; R)$:
$$H_i(\Omega_0^K; R) \xrightarrow{\iota^*} H_i(\mathcal{M}; R) \xrightarrow{j^*}
  H_i(\mathcal{M}, \Omega_0^K; R).$$ -/
theorem rankZeroTopPair_exact_space (i : ℕ) :
    (ShortComplex.mk _ _
      ((net.rankZeroTopPair M).homologyMap_comp_singularHomologyπ R i)).Exact :=
  (net.rankZeroTopPair M).singularHomology_exact_space R i

/-- Exactness of the relative singular homology sequence of $(\mathcal{M}, \Omega_0^K)$ at
$H_{i+1}(\mathcal{M}, \Omega_0^K; R)$:
$$H_{i+1}(\mathcal{M}; R) \xrightarrow{j^*} H_{i+1}(\mathcal{M}, \Omega_0^K; R)
  \xrightarrow{\partial^*} H_i(\Omega_0^K; R).$$ -/
theorem rankZeroTopPair_exact_relative (i : ℕ) :
    (ShortComplex.mk _ _
      ((net.rankZeroTopPair M).singularHomologyπ_comp_singularHomologyδ R (i + 1) i)).Exact :=
  (net.rankZeroTopPair M).singularHomology_exact_relative R (i + 1) i

/-- When the rank-0 subspace $\Omega_0^K$ is contractible, its singular homology
$H_i(\Omega_0^K; R)$ vanishes in every positive degree $i \ne 0$. -/
theorem isZero_singularHomology_rankZeroSubspace
    [h : ContractibleSpace (net.rankZeroSubspace M)] {i : ℕ} (hi : i ≠ 0) :
    IsZero (((singularHomologyFunctor A i).obj R).obj (net.rankZeroTopPair M).snd) := by
  have : ContractibleSpace (net.rankZeroTopPair M).snd := h
  exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (C := A) (R := R)
    (X := (net.rankZeroTopPair M).snd) hi

/-- When the rank-0 subspace $\Omega_0^K$ is contractible, its reduced singular homology
$\tilde{H}_i(\Omega_0^K; R)$ vanishes in every degree $i \in \mathbb{N}$. -/
theorem isZero_reducedSingularHomology_rankZeroSubspace
    [h : ContractibleSpace (net.rankZeroSubspace M)] (i : ℕ) :
    IsZero ((TauCeti.reducedSingularHomologyFunctor R i).obj (net.rankZeroTopPair M).snd) := by
  have : ContractibleSpace (net.rankZeroTopPair M).snd := h
  exact TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace (C := A) (R := R)
    (X := (net.rankZeroTopPair M).snd) i

/-- When the rank-0 subspace $\Omega_0^K$ is contractible, the natural map
$j^* : H_{k+1}(\mathcal{M}; R) \to H_{k+1}(\mathcal{M}, \Omega_0^K; R)$ is an isomorphism for every
$k \in \mathbb{N}$ (i.e. in all positive degrees $i = k + 1 \ge 1$). -/
theorem isIso_singularHomologyπ_rankZeroTopPair
    [h : ContractibleSpace (net.rankZeroSubspace M)] (k : ℕ) :
    IsIso ((net.rankZeroTopPair M).singularHomologyπ R (k + 1)) := by
  have : ContractibleSpace (net.rankZeroTopPair M).snd := h
  exact TopPair.isIso_singularHomologyπ_of_contractibleSpace (P := net.rankZeroTopPair M) R k

/-- The canonical isomorphism $H_{k+1}(\mathcal{M}; R) \cong H_{k+1}(\mathcal{M}, \Omega_0^K; R)$
induced by $j^*$ whenever the rank-0 subspace $\Omega_0^K$ is contractible. -/
noncomputable def rankZeroTopPairHomologyIso
    [ContractibleSpace (net.rankZeroSubspace M)] (k : ℕ) :
    ((singularHomologyFunctor A (k + 1)).obj R).obj (TopCat.of M) ≅
      (net.rankZeroTopPair M).singularHomology R (k + 1) :=
  @asIso _ _ _ _ ((net.rankZeroTopPair M).singularHomologyπ R (k + 1))
    (net.isIso_singularHomologyπ_rankZeroTopPair M R k)

theorem rankZeroTopPairHomologyIso_hom
    [ContractibleSpace (net.rankZeroSubspace M)] (k : ℕ) :
    (net.rankZeroTopPairHomologyIso M R k).hom =
      (net.rankZeroTopPair M).singularHomologyπ R (k + 1) := by rfl

end LongExactSequence

end ReluNetwork

/-! ### 4. Sequential Low-Rank Inclusions and Triples -/

section SequentialLowRank

universe u

variable {M : Type u} (Ω₀ : Set M) (V : ℕ → Set M)

/-- The cumulative low-rank subspace filtration
$$A_0 = \Omega_0^K, \qquad A_{r+1} = A_r \cup \Omega_{(1, r)}^K =
  \Omega_0^K \cup \Omega_{(1, 0)}^K \cup \dots \cup \Omega_{(1, r)}^K$$
obtained by sequentially adjoining disjoint rank-1 components $V_r = \Omega_{(1, r)}^K$. -/
def cumulativeLowRankSubspace : ℕ → Set M
  | 0 => Ω₀
  | r + 1 => cumulativeLowRankSubspace r ∪ V r

@[simp]
theorem cumulativeLowRankSubspace_zero :
    cumulativeLowRankSubspace Ω₀ V 0 = Ω₀ := by rfl

@[simp]
theorem cumulativeLowRankSubspace_succ (r : ℕ) :
    cumulativeLowRankSubspace Ω₀ V (r + 1) = cumulativeLowRankSubspace Ω₀ V r ∪ V r := by rfl

/-- Stage-by-stage inclusion $A_r \subseteq A_{r+1}$ in the cumulative low-rank filtration. -/
theorem cumulativeLowRankSubspace_mono (r : ℕ) :
    cumulativeLowRankSubspace Ω₀ V r ⊆ cumulativeLowRankSubspace Ω₀ V (r + 1) :=
  Set.subset_union_left

theorem subset_cumulativeLowRankSubspace_zero (r : ℕ) :
    Ω₀ ⊆ cumulativeLowRankSubspace Ω₀ V r := by
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih => exact ih.trans (cumulativeLowRankSubspace_mono Ω₀ V r)

variable [TopologicalSpace M]

/-- The topological pair $(\mathcal{M}, A_r)$ at step $r$ of the low-rank filtration. -/
def lowRankStagePair (r : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of M) (cumulativeLowRankSubspace Ω₀ V r)

/-- The topological triple $(\mathcal{M}, A_{r+1}, A_r)$ comparing consecutive stages of the
cumulative low-rank filtration $A_r \subseteq A_{r+1} \subseteq \mathcal{M}$. -/
def lowRankStepTriple (r : ℕ) : TauCeti.TopTriple.{u} :=
  TauCeti.TopTriple.ofSubset (X := TopCat.of M) (cumulativeLowRankSubspace_mono Ω₀ V r)

@[simp]
theorem lowRankStepTriple_totalPair (r : ℕ) :
    TauCeti.TopTriple.totalPair.obj (lowRankStepTriple Ω₀ V r) = lowRankStagePair Ω₀ V r := by
  rfl

@[simp]
theorem lowRankStepTriple_outerPair (r : ℕ) :
    TauCeti.TopTriple.outerPair.obj (lowRankStepTriple Ω₀ V r) =
      lowRankStagePair Ω₀ V (r + 1) := by rfl

section TripleExactSequence

variable {A : Type*} [Category A] [HasCoproducts.{u} A] [Abelian A] (R : A)

/-- Exactness at $H_i(A_{r+1}, A_r; R)$ in the long exact sequence of the low-rank step triple
$(\mathcal{M}, A_{r+1}, A_r)$:
$$H_{i+1}(\mathcal{M}, A_{r+1}; R) \xrightarrow{\partial^*} H_i(A_{r+1}, A_r; R) \to
  H_i(\mathcal{M}, A_r; R).$$ -/
theorem lowRankStepTriple_exact_inner (r i : ℕ) :
    (ShortComplex.mk _ _
      ((lowRankStepTriple Ω₀ V r).singularHomologyδ_comp R (i + 1) i)).Exact :=
  (lowRankStepTriple Ω₀ V r).singularHomology_exact_inner R (i + 1) i

/-- Exactness at $H_i(\mathcal{M}, A_r; R)$ in the long exact sequence of the low-rank step triple
$(\mathcal{M}, A_{r+1}, A_r)$:
$$H_i(A_{r+1}, A_r; R) \to H_i(\mathcal{M}, A_r; R) \to H_i(\mathcal{M}, A_{r+1}; R).$$ -/
theorem lowRankStepTriple_exact_total (r i : ℕ) :
    (ShortComplex.mk _ _
      ((lowRankStepTriple Ω₀ V r).singularHomologyMap_innerToTotal_comp_totalToOuter R i)).Exact :=
  (lowRankStepTriple Ω₀ V r).singularHomology_exact_total R i

/-- Exactness at $H_{i+1}(\mathcal{M}, A_{r+1}; R)$ in the long exact sequence of the low-rank step
triple $(\mathcal{M}, A_{r+1}, A_r)$:
$$H_{i+1}(\mathcal{M}, A_r; R) \to H_{i+1}(\mathcal{M}, A_{r+1}; R) \xrightarrow{\partial^*}
  H_i(A_{r+1}, A_r; R).$$ -/
theorem lowRankStepTriple_exact_outer (r i : ℕ) :
    (ShortComplex.mk _ _
      ((lowRankStepTriple Ω₀ V r).comp_singularHomologyδ R (i + 1) i)).Exact :=
  (lowRankStepTriple Ω₀ V r).singularHomology_exact_outer R (i + 1) i

/-- Whenever the incremental step pair $(A_{r+1}, A_r)$ is acyclic in degree $i$ and degree
$i - 1$, the inclusion map $(\mathcal{M}, A_r) \to (\mathcal{M}, A_{r+1})$ induces an isomorphism
$H_i(\mathcal{M}, A_r; R) \xrightarrow{\sim} H_i(\mathcal{M}, A_{r+1}; R)$. -/
theorem isIso_lowRankStep_singularHomologyMap (r i : ℕ)
    (hi : IsZero ((TauCeti.TopTriple.innerPair.obj
      (lowRankStepTriple Ω₀ V r)).singularHomology R i))
    (hm : ∀ m, m + 1 = i → IsZero ((TauCeti.TopTriple.innerPair.obj
      (lowRankStepTriple Ω₀ V r)).singularHomology R m)) :
    IsIso (TopPair.singularHomologyMap
      (TauCeti.TopTriple.totalToOuter.app (lowRankStepTriple Ω₀ V r)) R i) :=
  (lowRankStepTriple Ω₀ V r).isIso_singularHomologyMap_totalToOuter_of_isZero R i hi hm

/-- The step isomorphism $H_i(\mathcal{M}, A_r; R) \cong H_i(\mathcal{M}, A_{r+1}; R)$ along the
red arrows of the sequential low-rank diagram when $(A_{r+1}, A_r)$ is acyclic in degrees $i$ and
$i - 1$. -/
noncomputable def lowRankStepHomologyIso (r i : ℕ)
    (hi : IsZero ((TauCeti.TopTriple.innerPair.obj
      (lowRankStepTriple Ω₀ V r)).singularHomology R i))
    (hm : ∀ m, m + 1 = i → IsZero ((TauCeti.TopTriple.innerPair.obj
      (lowRankStepTriple Ω₀ V r)).singularHomology R m)) :
    (lowRankStagePair Ω₀ V r).singularHomology R i ≅
      (lowRankStagePair Ω₀ V (r + 1)).singularHomology R i :=
  @asIso _ _ _ _
    (TopPair.singularHomologyMap
      (TauCeti.TopTriple.totalToOuter.app (lowRankStepTriple Ω₀ V r)) R i)
    (isIso_lowRankStep_singularHomologyMap Ω₀ V R r i hi hm)

end TripleExactSequence

end SequentialLowRank

/-! ### 5. Pair-Homotopy Invariance and Representation Classifying Spaces $[W]_{\mathcal{M}}$ -/

section PairHomotopy

universe u

/-- **Pair-homotopy invariance of relative singular homology**: if $f : (X, \Omega) \to (X',
\Omega')$ and $f' : (X', \Omega') \to (X, \Omega)$ are mutually inverse up to pair homotopy, then
$f$ induces an isomorphism $H_i(X, \Omega; R) \cong H_i(X', \Omega'; R)$ in every degree $i$. -/
noncomputable def singularHomologyIsoOfPairHomotopyEquiv
    {P P' : TopPair.{u}} (f : P ⟶ P') (f' : P' ⟶ P)
    (H : TopPair.Homotopy (f ≫ f') (𝟙 P)) (H' : TopPair.Homotopy (f' ≫ f) (𝟙 P'))
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (i : ℕ) :
    P.singularHomology R i ≅ P'.singularHomology R i :=
  @asIso _ _ _ _ (P.singularHomologyMap f R i)
    (TopPair.isIso_singularHomologyMap f f' H H' R i)

@[simp]
theorem singularHomologyIsoOfPairHomotopyEquiv_hom
    {P P' : TopPair.{u}} (f : P ⟶ P') (f' : P' ⟶ P)
    (H : TopPair.Homotopy (f ≫ f') (𝟙 P)) (H' : TopPair.Homotopy (f' ≫ f) (𝟙 P'))
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (i : ℕ) :
    (singularHomologyIsoOfPairHomotopyEquiv f f' H H' R i).hom =
      P.singularHomologyMap f R i := by rfl

/-- **Five-lemma invariance of relative singular homology**: a morphism of pairs
$f : (X, \Omega) \to (X', \Omega')$ whose ambient and subspace maps induce singular homology
isomorphisms in degrees $i$ and $i - 1$ induces an isomorphism
$H_i(X, \Omega; R) \cong H_i(X', \Omega'; R)$. -/
noncomputable def singularHomologyIsoOfComponentHomologyIso
    {A : Type*} [Category A] [HasCoproducts.{u} A] [Abelian A] (R : A)
    {P P' : TopPair.{u}} (f : P ⟶ P') (i : ℕ)
    (hfst : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R i))
    (hsnd : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R i))
    (hfst' : ∀ m, m + 1 = i →
      IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) R m))
    (hsnd' : ∀ m, m + 1 = i →
      IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) R m)) :
    P.singularHomology R i ≅ P'.singularHomology R i :=
  @asIso _ _ _ _ (TopPair.singularHomologyMap f R i)
    (TopPair.isIso_singularHomologyMap_of_isIso R f i hfst hsnd hfst' hsnd')

/-- When the subspace equals the entire ambient space ($\Omega_0 = X$), the relative singular
homology $H_i(X, X; R)$ vanishes in every degree $i \in \mathbb{N}$. -/
theorem isZero_singularHomology_selfPair (X : TopCat.{u})
    {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (i : ℕ) :
    IsZero ((TopPair.ofSubset (Set.univ : Set X)).singularHomology R i) := by
  let P : TopPair.{u} := TopPair.ofSubset (Set.univ : Set X)
  let g : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, by fun_prop⟩
  exact TopPair.isZero_singularHomology_of_homotopy (TopPair.Homotopy.refl (𝟙 P)) g rfl R i

/-- A homology rank profile $(b_0, b_1, b_2, \dots) : \mathbb{N} \to \mathbb{N}$ recording the
Betti ranks $b_i = \mathrm{rank}(H_i(\mathcal{M}, z))$ across degrees $i \in \mathbb{N}$. -/
abbrev HomologyRankProfile : Type := ℕ → ℕ

/-- The relative singular homology rank profile of a pair $(X, z)$ over a commutative ring $k$,
assigning to each degree $i \in \mathbb{N}$ the $k$-rank of $H_i(X, z; k)$. -/
noncomputable def relativeHomologyRankProfile (k : Type u) [CommRing k]
    (X : TopCat.{u}) (z : Set X) : HomologyRankProfile :=
  fun i ↦ Module.finrank k
    (((TopPair.ofSubset z).singularHomology (C := ModuleCat.{u} k)
      (ModuleCat.of k k) i : ModuleCat.{u} k))

@[simp]
theorem relativeHomologyRankProfile_apply (k : Type u) [CommRing k]
    (X : TopCat.{u}) (z : Set X) (i : ℕ) :
    relativeHomologyRankProfile k X z i = Module.finrank k
      (((TopPair.ofSubset z).singularHomology (C := ModuleCat.{u} k)
        (ModuleCat.of k k) i : ModuleCat.{u} k)) := by rfl

/-- The representation classifying space
$$[W]_{\mathcal{M}} = \{(b_0, b_1, b_2, \dots) \mid z \in Z_{\mathcal{M}}\}$$
associated to a family $Z_{\mathcal{M}}$ of admissible subspaces of $\mathcal{M}$. -/
noncomputable def representationClassifyingSpace (k : Type u) [CommRing k]
    (X : TopCat.{u}) (Z : Set (Set X)) : Set HomologyRankProfile :=
  relativeHomologyRankProfile k X '' Z

@[simp]
theorem mem_representationClassifyingSpace_iff (k : Type u) [CommRing k]
    (X : TopCat.{u}) (Z : Set (Set X)) (p : HomologyRankProfile) :
    p ∈ representationClassifyingSpace k X Z ↔
      ∃ z ∈ Z, relativeHomologyRankProfile k X z = p := by exact Iff.rfl

/-- Two subsets $A, B \subseteq X$ are pair-homotopy equivalent (`(X, A) ≃ (X, B)`) if there exist
morphisms of topological pairs $f : (X, A) \to (X, B)$ and $f' : (X, B) \to (X, A)$ whose
compositions are homotopic as pair morphisms to the respective identity maps. -/
def PairHomotopyEquiv (X : TopCat.{u}) (A B : Set X) : Prop :=
  ∃ (f : TopPair.ofSubset A ⟶ TopPair.ofSubset B)
    (f' : TopPair.ofSubset B ⟶ TopPair.ofSubset A),
    Nonempty (TopPair.Homotopy (f ≫ f') (𝟙 (TopPair.ofSubset A))) ∧
      Nonempty (TopPair.Homotopy (f' ≫ f) (𝟙 (TopPair.ofSubset B)))

theorem pairHomotopyEquiv_refl (X : TopCat.{u}) (A : Set X) :
    PairHomotopyEquiv X A A :=
  ⟨𝟙 _, 𝟙 _, ⟨by simpa using TopPair.Homotopy.refl (𝟙 (TopPair.ofSubset A))⟩,
    ⟨by simpa using TopPair.Homotopy.refl (𝟙 (TopPair.ofSubset A))⟩⟩

theorem pairHomotopyEquiv_symm {X : TopCat.{u}} {A B : Set X}
    (h : PairHomotopyEquiv X A B) : PairHomotopyEquiv X B A := by
  rcases h with ⟨f, f', h1, h2⟩
  exact ⟨f', f, h2, h1⟩

private theorem topPair_homotopic_congr {P Q : TopPair.{u}} {a a' b b' : P ⟶ Q}
    (ha : a = a') (hb : b = b') (h : TopPair.Homotopic a b) : TopPair.Homotopic a' b' := by
  subst ha; subst hb; exact h

theorem pairHomotopyEquiv_trans {X : TopCat.{u}} {A B C : Set X}
    (hAB : PairHomotopyEquiv X A B) (hBC : PairHomotopyEquiv X B C) :
    PairHomotopyEquiv X A C := by
  rcases hAB with ⟨f, f', ⟨H1⟩, ⟨H2⟩⟩
  rcases hBC with ⟨g, g', ⟨K1⟩, ⟨K2⟩⟩
  refine ⟨f ≫ g, g' ≫ f', ?_, ?_⟩
  · have hstep : TopPair.Homotopic ((f ≫ g) ≫ (g' ≫ f')) (f ≫ f') :=
      topPair_homotopic_congr (by simp [Category.assoc]) (by simp)
        ⟨(TopPair.Homotopy.refl f').comp (K1.comp (TopPair.Homotopy.refl f))⟩
    exact TopPair.Homotopic.equivalence.trans hstep ⟨H1⟩
  · have hstep : TopPair.Homotopic ((g' ≫ f') ≫ (f ≫ g)) (g' ≫ g) :=
      topPair_homotopic_congr (by simp [Category.assoc]) (by simp)
        ⟨(TopPair.Homotopy.refl g).comp (H2.comp (TopPair.Homotopy.refl g'))⟩
    exact TopPair.Homotopic.equivalence.trans hstep ⟨K2⟩

/-- Pair-homotopy equivalence is an equivalence relation on `Set X`. -/
theorem pairHomotopyEquiv_equivalence (X : TopCat.{u}) :
    Equivalence (PairHomotopyEquiv X) where
  refl := pairHomotopyEquiv_refl X
  symm h := pairHomotopyEquiv_symm h
  trans h1 h2 := pairHomotopyEquiv_trans h1 h2

/-- The setoid on `Set X` given by pair-homotopy equivalence `(X, A) ≃ (X, B)`. -/
def pairHomotopyEquivSetoid (X : TopCat.{u}) : Setoid (Set X) where
  r := PairHomotopyEquiv X
  iseqv := pairHomotopyEquiv_equivalence X

@[simp]
theorem pairHomotopyEquivSetoid_rel (X : TopCat.{u}) (A B : Set X) :
    (pairHomotopyEquivSetoid X) A B ↔ PairHomotopyEquiv X A B := by exact Iff.rfl

/-- Pair-homotopy equivalent subsets $(X, A) \simeq (X, B)$ have identical relative singular
homology rank profiles in every degree $i \in \mathbb{N}$. -/
theorem relativeHomologyRankProfile_eq_of_pairHomotopyEquiv (k : Type u) [CommRing k]
    {X : TopCat.{u}} {A B : Set X} (h : PairHomotopyEquiv X A B) :
    relativeHomologyRankProfile k X A = relativeHomologyRankProfile k X B := by
  rcases h with ⟨f, f', ⟨H⟩, ⟨H'⟩⟩
  ext i
  exact (singularHomologyIsoOfPairHomotopyEquiv f f' H H'
    (ModuleCat.of k k) i).toLinearEquiv.finrank_eq

/-- Pair-homotopy equivalence classes $\mathcal{Q}_X$ of a family of generator subsets
`Q : Set (Set X)` inside $X$. -/
abbrev PairHomotopyClasses (X : TopCat.{u}) (Q : Set (Set X)) : Type u :=
  Quotient ((pairHomotopyEquivSetoid X).comap (Subtype.val : Q → Set X))

namespace PairHomotopyClasses

/-- The pair-homotopy equivalence class in `PairHomotopyClasses X Q` of a generator `q : Q`. -/
def mk {X : TopCat.{u}} {Q : Set (Set X)} (q : Q) : PairHomotopyClasses X Q :=
  Quotient.mk _ q

/-- Membership of a subset `S : Set X` in a pair-homotopy equivalence class
`c : PairHomotopyClasses X Q`, defined up to pair-homotopy equivalence of representatives. -/
def MemClass {X : TopCat.{u}} {Q : Set (Set X)} (S : Set X)
    (c : PairHomotopyClasses X Q) : Prop :=
  Quotient.liftOn c (fun q ↦ PairHomotopyEquiv X S q.1) fun _ _ hab ↦
    propext ⟨fun h ↦ pairHomotopyEquiv_trans h hab,
      fun h ↦ pairHomotopyEquiv_trans h (pairHomotopyEquiv_symm hab)⟩

@[simp]
theorem memPairEquiv {X : TopCat.{u}} {Q : Set (Set X)} (S : Set X) (q : Q) :
    MemClass S (mk q) ↔ PairHomotopyEquiv X S q.1 := by exact Iff.rfl

theorem exists_memClass_iff {X : TopCat.{u}} {Q : Set (Set X)} (S : Set X) :
    (∃ c : PairHomotopyClasses X Q, MemClass S c) ↔
      ∃ q ∈ Q, PairHomotopyEquiv X S q := by
  constructor
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with
    | h q => exact ⟨q.1, q.2, hc⟩
  · rintro ⟨q, hq, hSq⟩
    exact ⟨mk ⟨q, hq⟩, hSq⟩

theorem relativeHomologyRankProfile_eq_of_memClass (k : Type u) [CommRing k]
    {X : TopCat.{u}} {Q : Set (Set X)} {S₁ S₂ : Set X} {c : PairHomotopyClasses X Q}
    (h₁ : MemClass S₁ c) (h₂ : MemClass S₂ c) :
    relativeHomologyRankProfile k X S₁ = relativeHomologyRankProfile k X S₂ := by
  induction c using Quotient.inductionOn with
  | h q =>
    exact (relativeHomologyRankProfile_eq_of_pairHomotopyEquiv k h₁).trans
      (relativeHomologyRankProfile_eq_of_pairHomotopyEquiv k h₂).symm

end PairHomotopyClasses

/-- Subsets generated by finite unions of representatives (with repetitions allowed) of
pair-homotopy classes in `Q : Set (Set X)`, up to pair-homotopy equivalence. -/
def GeneratedByPairHomotopyClasses (X : TopCat.{u}) (Q : Set (Set X)) : Set (Set X) :=
  {z : Set X | ∃ (n : ℕ) (S : Fin n → Set X),
    (∀ j, ∃ q ∈ Q, PairHomotopyEquiv X (S j) q) ∧ PairHomotopyEquiv X z (⋃ j : Fin n, S j)}

theorem mem_generatedByPairHomotopyClasses_iff_classes (X : TopCat.{u}) (Q : Set (Set X))
    (z : Set X) :
    z ∈ GeneratedByPairHomotopyClasses X Q ↔
      ∃ (n : ℕ) (c : Fin n → PairHomotopyClasses X Q) (S : Fin n → Set X),
        (∀ j, PairHomotopyClasses.MemClass (S j) (c j)) ∧
          PairHomotopyEquiv X z (⋃ j : Fin n, S j) := by
  constructor
  · rintro ⟨n, S, hS, hz⟩
    choose c hc using fun j ↦ (PairHomotopyClasses.exists_memClass_iff (S j)).mpr (hS j)
    exact ⟨n, c, S, hc, hz⟩
  · rintro ⟨n, c, S, hc, hz⟩
    exact ⟨n, S, fun j ↦ (PairHomotopyClasses.exists_memClass_iff (S j)).mp ⟨c j, hc j⟩, hz⟩

theorem subset_generatedByPairHomotopyClasses {X : TopCat.{u}} {Q : Set (Set X)} {q : Set X}
    (hq : q ∈ Q) : q ∈ GeneratedByPairHomotopyClasses X Q := by
  refine ⟨1, fun _ ↦ q, fun _ ↦ ⟨q, hq, pairHomotopyEquiv_refl X q⟩, ?_⟩
  rw [Set.iUnion_const]
  exact pairHomotopyEquiv_refl X q

theorem mem_generatedByPairHomotopyClasses_of_pairHomotopyEquiv {X : TopCat.{u}}
    {Q : Set (Set X)} {z w : Set X} (hzw : PairHomotopyEquiv X z w)
    (hw : w ∈ GeneratedByPairHomotopyClasses X Q) :
    z ∈ GeneratedByPairHomotopyClasses X Q := by
  rcases hw with ⟨n, S, hS, hwS⟩
  exact ⟨n, S, hS, pairHomotopyEquiv_trans hzw hwS⟩

end PairHomotopy

namespace ReluNetwork

/-- The topologically destructive subspace $\bigcup_{n < m} \Omega_n^K \subseteq \mathcal{M}$
of all input points where the local rank of $\Phi^K$ is strictly less than the embedding
dimension $m$. -/
def destructiveSubspace {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ)) :
    Set (TopCat.of M) :=
  {x : TopCat.of M | net.localRank x.1 < m}

theorem destructiveSubspace_def {m nK : ℕ} (net : ReluNetwork m nK) (M : Set (Fin m → ℝ)) :
    net.destructiveSubspace M = {x : TopCat.of M | net.localRank x.1 < m} := by rfl

@[simp]
theorem mem_destructiveSubspace_iff {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) (x : TopCat.of M) :
    x ∈ net.destructiveSubspace M ↔ net.localRank x.1 < m := by exact Iff.rfl

theorem rankZeroSubspace_subset_destructiveSubspace {m nK : ℕ} (net : ReluNetwork m nK)
    (M : Set (Fin m → ℝ)) (hm : 0 < m) :
    (net.rankZeroSubspace M : Set (TopCat.of M)) ⊆ net.destructiveSubspace M := by
  intro x hx
  rw [mem_destructiveSubspace_iff]
  rw [mem_rankZeroSubspace_iff] at hx
  omega

end ReluNetwork

/-- The admissible low-rank subsets $Z_{\mathcal{M}}$ of $\mathcal{M} \subseteq \mathbb{R}^m$:
subsets $z = \{x \in \mathcal{M} \mid \mathrm{rank}(\Phi^K(x)) < m\}$ of ReLU networks $\Phi^K$
whose destructive image $\Phi^K(z)$ decomposes into finitely many pairwise disjoint contractible
sets (Section 2.2 / Appendix Section 6.3). -/
def AdmissibleLowRankSubsets {m : ℕ} (M : Set (Fin m → ℝ)) : Set (Set (TopCat.of M)) :=
  {z : Set (TopCat.of M) | ∃ (nK : ℕ) (net : ReluNetwork m nK) (r : ℕ)
    (C : Fin r → Set (Fin nK → ℝ)),
    z = net.destructiveSubspace M ∧
      net.eval '' ((Subtype.val : M → Fin m → ℝ) '' z) = (⋃ j : Fin r, C j) ∧
      Set.univ.PairwiseDisjoint C ∧ ∀ j, ContractibleSpace (C j)}

/-- Predicate characterizing compact connected topological submanifolds $S \subseteq \mathcal{M}$
(including $0$-dimensional points, closed $d$-manifolds without boundary, and compact
$d$-manifolds with boundary). -/
def IsCompactConnectedSubmanifold {m : ℕ} {M : Set (Fin m → ℝ)}
    (S : Set (TopCat.of M)) : Prop :=
  ConnectedSpace S ∧ CompactSpace S ∧
    ∃ d : ℕ, (d = 0 ∧ Subsingleton S) ∨
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) S) ∨
      ∃ (_ : NeZero d), Nonempty (ChartedSpace (EuclideanHalfSpace d) S)

/-- Generator family of images $\mathrm{Im}(f : S \to \mathcal{M})$ of continuous maps from
compact connected submanifolds $S \subseteq \mathcal{M}$ into $\mathcal{M}$. -/
def SubmanifoldMapImages {m : ℕ} (M : Set (Fin m → ℝ)) : Set (Set (TopCat.of M)) :=
  {A : Set (TopCat.of M) | ∃ (S : Set (TopCat.of M)) (f : C(S, TopCat.of M)),
    IsCompactConnectedSubmanifold S ∧ A = Set.range f}

/-- The pair-homotopy equivalence classes $\mathcal{Q}_{\mathcal{M}}$ of submanifold map
images in $\mathcal{M}$ (Appendix Section 6.3). -/
abbrev SubmanifoldMapImageClasses {m : ℕ} (M : Set (Fin m → ℝ)) : Type :=
  PairHomotopyClasses (TopCat.of M) (SubmanifoldMapImages M)

/-- **Higher-order region representation classifying space conjecture** (Appendix Section 6.3):
for an embedded manifold $\mathcal{M} \subseteq \mathbb{R}^m$, the representation classifying
space $[W]_{\mathcal{M}}$ of admissible low-rank ReLU network subsets coincides with the classifying
space generated by finite unions of repetitions of elements of $\mathcal{Q}_{\mathcal{M}}$. -/
def RepresentationClassifyingSpaceConjecture (k : Type) [CommRing k] {m : ℕ}
    (M : Set (Fin m → ℝ)) : Prop :=
  representationClassifyingSpace k (TopCat.of M) (AdmissibleLowRankSubsets M) =
    representationClassifyingSpace k (TopCat.of M)
      (GeneratedByPairHomotopyClasses (TopCat.of M) (SubmanifoldMapImages M))

theorem isCompactConnectedSubmanifold_singleton {m : ℕ} {M : Set (Fin m → ℝ)}
    (p : TopCat.of M) : IsCompactConnectedSubmanifold ({p} : Set (TopCat.of M)) := by
  refine ⟨Subtype.connectedSpace isConnected_singleton,
    isCompact_iff_compactSpace.mp isCompact_singleton, 0, Or.inl ⟨rfl, inferInstance⟩⟩

theorem singleton_mem_submanifoldMapImages {m : ℕ} {M : Set (Fin m → ℝ)} (p : TopCat.of M) :
    ({p} : Set (TopCat.of M)) ∈ SubmanifoldMapImages M := by
  refine ⟨{p}, ContinuousMap.subtypeVal _, isCompactConnectedSubmanifold_singleton p, ?_⟩
  exact Subtype.range_val.symm

theorem nonempty_submanifoldMapImageClasses {m : ℕ} {M : Set (Fin m → ℝ)} (hM : M.Nonempty) :
    Nonempty (SubmanifoldMapImageClasses M) := by
  rcases hM with ⟨p, hp⟩
  exact ⟨PairHomotopyClasses.mk ⟨{⟨p, hp⟩}, singleton_mem_submanifoldMapImages ⟨p, hp⟩⟩⟩

theorem univ_mem_admissibleLowRankSubsets {m : ℕ} {M : Set (Fin m → ℝ)}
    (hm : 0 < m) (hM : M.Nonempty) :
    (Set.univ : Set (TopCat.of M)) ∈ AdmissibleLowRankSubsets M := by
  let L : NeuralNetwork.AffineLayer m 1 := ⟨0, 0⟩
  let net : ReluNetwork m 1 := ReluNetwork.ofLayer L
  have hrank : ∀ x : Fin m → ℝ, net.localRank x = 0 := fun x ↦ by
    dsimp only [net]
    rw [ReluNetwork.localRank_def, ReluNetwork.localMatrix_def, ReluNetwork.ofLayer_def,
      ReluNetwork.globalCodewordOf_snoc, ReluNetwork.linearMatrixOfCodeword_snoc]
    have hW : L.weight = 0 := rfl
    simp [hW]
  have heval : ∀ x : Fin m → ℝ, net.eval x = 0 := fun x ↦ by
    ext i
    dsimp only [net]
    rw [ReluNetwork.eval_ofLayer, reluLayerEval_apply]
    have hW : L.weight = 0 := rfl
    have hb : L.bias = 0 := rfl
    simp [hW, hb]
  have hz : (Set.univ : Set (TopCat.of M)) = net.destructiveSubspace M := by
    ext x
    rw [ReluNetwork.mem_destructiveSubspace_iff]
    simp [hrank x.1, hm]
  let C : Fin 1 → Set (Fin 1 → ℝ) := fun _ ↦ {(0 : Fin 1 → ℝ)}
  refine ⟨1, net, 1, C, hz, ?_, ?_, fun j ↦ by dsimp [C]; infer_instance⟩
  · ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.iUnion_const, C,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨x', rfl⟩, rfl⟩
      exact heval x'.1
    · intro hy
      subst hy
      rcases hM with ⟨x, hx⟩
      exact ⟨x, ⟨⟨x, hx⟩, rfl⟩, heval x⟩
  · intro i _ j _ hij
    exact False.elim (hij (Subsingleton.elim i j))

end Papers.arxiv_2404_19710
