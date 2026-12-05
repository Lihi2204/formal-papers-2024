module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.CompactSneider
public import PaperLib.Topology.Cardinal.SplitInterval
public import PaperLib.Topology.Homeomorph.Homogeneous
public import PaperLib.Topology.Hyperspace.Ganea
public import PaperLib.Topology.Hyperspace.VietorisCloseds
public import PaperLib.Topology.Order.SorgenfreyLine

/-!
# Core Definitions for Hyperspaces of the Double Arrow (`arXiv:2404.13741v1`)

This module defines the topological spaces and hyperspaces studied in Sebastián Barría,
*Hyperspaces of the double arrow* (`arXiv:2404.13741v1`), built on the canonical carriers
`TopologicalSpace.SplitInterval`, `TopologicalSpace.SorgenfreyLine`,
`TopologicalSpace.NonemptyCloseds`, `TopologicalSpace.NonemptyCloseds.VietorisSubspace`,
`TopologicalSpace.FiniteSubsets`, and `TopologicalSpace.IsTopologicallyHomogeneous`:

- `Papers.«arxiv-2404.13741».IsNontrivialConvSeqTo`,
  `Papers.«arxiv-2404.13741».IsNontrivialConvSeq`,
  `Papers.«arxiv-2404.13741».nontrivialConvSeqs`,
  `Papers.«arxiv-2404.13741».NontrivialConvSeqHyperspace`: nontrivial convergent sequences in a
  Hausdorff space $X$ and the Vietoris hyperspace $\mathcal{S}_c(X) \subseteq \mathrm{Exp}(X)$
  (Section 1, p. 1).
- `Papers.«arxiv-2404.13741».IsClosedIntervalUnion`,
  `Papers.«arxiv-2404.13741».closedIntervalUnions`,
  `Papers.«arxiv-2404.13741».ClosedIntervalUnionHyperspace`: unions of at most $m$ non-empty
  closed intervals and the Vietoris hyperspace $\mathcal{C}_m(X) \subseteq \mathrm{Exp}(X)$
  (Sections 1, 3, and 4).
- `Papers.«arxiv-2404.13741».OrderedTuple`,
  `Papers.«arxiv-2404.13741».OrderedPair`,
  `Papers.«arxiv-2404.13741».OrderedTupleRangeQuotient`,
  `Papers.«arxiv-2404.13741».OrderedTupleIntervalQuotient`: the ordered simplex
  $\Delta_m(X) \subseteq X^m$, the maps $\rho \colon \Delta_m(X) \to \mathcal{F}_m(X)$ and
  $\varrho \colon \Delta_{2m}(X) \to \mathcal{C}_m(X)$, and the quotients $\Delta_m(X)/{\sim}$
  and $\Delta_{2m}(X)/{\approx}$ (Sections 3 and 4).
- `Papers.«arxiv-2404.13741».DoubleArrow`: the Alexandroff double arrow space
  $\mathbb{A} = ({]}0, 1] \times \{0\}) \cup ([0, 1{[} \times \{1\})$, realized as the clopen
  order interval $[\langle 0, 1 \rangle, \langle 1, 0 \rangle]$ inside
  `TopologicalSpace.SplitInterval` (Section 2, p. 2).
- `Papers.«arxiv-2404.13741».SorgenfreyUnitInterval`: the half-open unit interval
  $[0, 1[ \subseteq \mathbb{S}$ inside `TopologicalSpace.SorgenfreyLine` (Section 2, p. 3).
-/

public section

namespace Papers.arxiv_2404_13741

open Cardinal Filter Function Set Topology TopologicalSpace

/-! ### 1. Hyperspace of Nontrivial Convergent Sequences $\mathcal{S}_c(X)$ -/

section NontrivialConvSeq

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $S \subseteq X$ is a *nontrivial convergent sequence* with limit $x \in X$ if $S$ is
countably infinite, $x \in S$, and $S \setminus V$ is finite for every open neighborhood $V$ of $x$
(Section 1, p. 1). -/
def IsNontrivialConvSeqTo (S : Set X) (x : X) : Prop :=
  S.Countable ∧ S.Infinite ∧ x ∈ S ∧ ∀ V : Set X, IsOpen V → x ∈ V → (S \ V).Finite

lemma isNontrivialConvSeqTo_def (S : Set X) (x : X) :
    IsNontrivialConvSeqTo S x =
      (S.Countable ∧ S.Infinite ∧ x ∈ S ∧ ∀ V : Set X, IsOpen V → x ∈ V → (S \ V).Finite) := by
  rfl

@[simp]
lemma isNontrivialConvSeqTo_iff {S : Set X} {x : X} :
    IsNontrivialConvSeqTo S x ↔
      S.Countable ∧ S.Infinite ∧ x ∈ S ∧ ∀ V : Set X, IsOpen V → x ∈ V → (S \ V).Finite := by
  rfl

/-- A subset $S \subseteq X$ is a *nontrivial convergent sequence* in $X$ if it is countably
infinite and admits a limit $x \in S$ such that $S \setminus V$ is finite for every open
neighborhood $V$ of $x$ (Section 1, p. 1). -/
def IsNontrivialConvSeq (S : Set X) : Prop :=
  ∃ x : X, IsNontrivialConvSeqTo S x

lemma isNontrivialConvSeq_def (S : Set X) :
    IsNontrivialConvSeq S = ∃ x : X, IsNontrivialConvSeqTo S x := by
  rfl

@[simp]
lemma isNontrivialConvSeq_iff {S : Set X} :
    IsNontrivialConvSeq S ↔
      S.Countable ∧ S.Infinite ∧ ∃ x ∈ S, ∀ V : Set X, IsOpen V → x ∈ V → (S \ V).Finite := by
  unfold IsNontrivialConvSeq IsNontrivialConvSeqTo
  aesop

theorem IsNontrivialConvSeqTo.isNontrivialConvSeq {S : Set X} {x : X}
    (h : IsNontrivialConvSeqTo S x) : IsNontrivialConvSeq S :=
  ⟨x, h⟩

theorem IsNontrivialConvSeq.countable {S : Set X} (h : IsNontrivialConvSeq S) : S.Countable :=
  (isNontrivialConvSeq_iff.mp h).1

theorem IsNontrivialConvSeq.infinite {S : Set X} (h : IsNontrivialConvSeq S) : S.Infinite :=
  (isNontrivialConvSeq_iff.mp h).2.1

theorem IsNontrivialConvSeq.nonempty {S : Set X} (h : IsNontrivialConvSeq S) : S.Nonempty :=
  h.infinite.nonempty

/-- Every nontrivial convergent sequence in a topological space is compact. -/
theorem IsNontrivialConvSeqTo.isCompact {S : Set X} {x : X}
    (h : IsNontrivialConvSeqTo S x) : IsCompact S := by
  rcases h with ⟨-, -, hxS, hfin⟩
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hSU
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hSU hxS)
  have hdiff : (S \ U i₀).Finite := hfin (U i₀) (hUopen i₀) hi₀
  have hsub : S \ U i₀ ⊆ ⋃ i, U i := sdiff_subset.trans hSU
  obtain ⟨t, ht⟩ := hdiff.isCompact.elim_finite_subcover U hUopen hsub
  classical
  refine ⟨insert i₀ t, ?_⟩
  intro y hy
  by_cases hy0 : y ∈ U i₀
  · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hy0⟩
  · obtain ⟨i, hit, hyi⟩ := mem_iUnion₂.mp (ht ⟨hy, hy0⟩)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hyi⟩

theorem IsNontrivialConvSeq.isCompact {S : Set X} (h : IsNontrivialConvSeq S) : IsCompact S := by
  rcases h with ⟨x, hx⟩
  exact hx.isCompact

theorem IsNontrivialConvSeq.isClosed [T2Space X] {S : Set X} (h : IsNontrivialConvSeq S) :
    IsClosed S :=
  h.isCompact.isClosed

/-- In a Hausdorff space, the limit point $x \in S$ of a nontrivial convergent sequence $S$ is
unique. -/
theorem IsNontrivialConvSeqTo.unique [T2Space X] {S : Set X} {x y : X}
    (hx : IsNontrivialConvSeqTo S x) (hy : IsNontrivialConvSeqTo S y) : x = y := by
  by_contra hxy
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
  have hSU : (S \ U).Finite := hx.2.2.2 U hUo hxU
  have hSV : (S \ V).Finite := hy.2.2.2 V hVo hyV
  have hS : S ⊆ (S \ U) ∪ (S \ V) := by
    intro z hz
    by_cases hzU : z ∈ U
    · right
      exact ⟨hz, Disjoint.notMem_of_mem_left hUV hzU⟩
    · left
      exact ⟨hz, hzU⟩
  exact hx.2.1 ((hSU.union hSV).subset hS)

/-- A homeomorphism $h \colon X \simeq_t Y$ maps a nontrivial convergent sequence $S$ to $x$ to a
nontrivial convergent sequence $h '' S$ to $h(x)$. -/
theorem IsNontrivialConvSeqTo.image_homeomorph (h : X ≃ₜ Y) {S : Set X} {x : X}
    (hS : IsNontrivialConvSeqTo S x) : IsNontrivialConvSeqTo (h '' S) (h x) := by
  rcases hS with ⟨hcnt, hinf, hxS, hfin⟩
  refine ⟨hcnt.image h, hinf.image (h.injective.injOn), mem_image_of_mem h hxS, ?_⟩
  intro V hVo hhxV
  have hpre : h '' S \ V = h '' (S \ (h ⁻¹' V)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hzS, rfl⟩, hzV⟩
      exact ⟨z, ⟨hzS, hzV⟩, rfl⟩
    · rintro ⟨z, ⟨hzS, hzV⟩, rfl⟩
      exact ⟨⟨z, hzS, rfl⟩, hzV⟩
  rw [hpre]
  exact (hfin (h ⁻¹' V) (hVo.preimage h.continuous) hhxV).image h

theorem IsNontrivialConvSeq.image_homeomorph (h : X ≃ₜ Y) {S : Set X}
    (hS : IsNontrivialConvSeq S) : IsNontrivialConvSeq (h '' S) := by
  rcases hS with ⟨x, hx⟩
  exact ⟨h x, hx.image_homeomorph h⟩

/-- If $f \colon \mathbb{N} \to X$ converges to $x \in X$ and $f '' \mathbb{N}$ is infinite, then
$\{x\} \cup f '' \mathbb{N}$ is a nontrivial convergent sequence converging to $x$
(Section 1, p. 1). -/
theorem isNontrivialConvSeqTo_insert_range {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) (hinf : (Set.range f).Infinite) :
    IsNontrivialConvSeqTo (insert x (Set.range f)) x := by
  refine ⟨(countable_range f).insert x, hinf.mono (subset_insert x _), mem_insert x _, ?_⟩
  intro V hVo hxV
  have hV : ∀ᶠ n in atTop, f n ∈ V := hf.eventually (hVo.mem_nhds hxV)
  rw [eventually_atTop] at hV
  obtain ⟨m, hm⟩ := hV
  have hsub : insert x (Set.range f) \ V ⊆ f '' {n : ℕ | n < m} := by
    rintro y ⟨hy, hyV⟩
    rcases hy with rfl | ⟨n, rfl⟩
    · exact (hyV hxV).elim
    · refine ⟨n, ?_, rfl⟩
      by_contra hnm
      exact hyV (hm n (not_lt.mp hnm))
  exact ((finite_lt_nat m).image f).subset hsub

theorem isNontrivialConvSeq_insert_range {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) (hinf : (Set.range f).Infinite) :
    IsNontrivialConvSeq (insert x (Set.range f)) :=
  ⟨x, isNontrivialConvSeqTo_insert_range hf hinf⟩

variable (X) in
/-- The set of all nontrivial convergent sequences in $X$, viewed as a subset of
`TopologicalSpace.NonemptyCloseds X`. -/
def nontrivialConvSeqs : Set (NonemptyCloseds X) :=
  {S : NonemptyCloseds X | IsNontrivialConvSeq (S : Set X)}

variable (X) in
lemma nontrivialConvSeqs_def :
    nontrivialConvSeqs X = {S : NonemptyCloseds X | IsNontrivialConvSeq (S : Set X)} := by
  rfl

@[simp]
lemma mem_nontrivialConvSeqs_iff {S : NonemptyCloseds X} :
    S ∈ nontrivialConvSeqs X ↔ IsNontrivialConvSeq (S : Set X) := by
  rfl

variable (X) in
/-- The Vietoris hyperspace $\mathcal{S}_c(X) \subseteq \mathrm{Exp}(X)$ of all nontrivial
convergent sequences in $X$ (Section 1, p. 1). -/
abbrev NontrivialConvSeqHyperspace : Type _ :=
  NonemptyCloseds.VietorisSubspace (nontrivialConvSeqs X)

/-- Construct an element of $\mathcal{S}_c(X)$ in a Hausdorff space from a subset $S \subseteq X$
satisfying `IsNontrivialConvSeq S`. -/
def NontrivialConvSeqHyperspace.mkOfSet [T2Space X] (S : Set X) (hS : IsNontrivialConvSeq S) :
    NontrivialConvSeqHyperspace X :=
  ⟨⟨⟨S, hS.isClosed⟩, hS.nonempty⟩, hS⟩

@[simp]
lemma NontrivialConvSeqHyperspace.coe_mkOfSet [T2Space X] (S : Set X)
    (hS : IsNontrivialConvSeq S) :
    ((NontrivialConvSeqHyperspace.mkOfSet S hS : NontrivialConvSeqHyperspace X) : Set X) = S := by
  rfl

/-- If $f \colon \mathbb{N} \to X$ converges to $x \in X$ in a Hausdorff space $X$ and
$f '' \mathbb{N}$ is infinite, then $\{x\} \cup f '' \mathbb{N} \in \mathcal{S}_c(X)$
(Section 1, p. 1). -/
def NontrivialConvSeqHyperspace.ofTendsto [T2Space X] {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) (hinf : (Set.range f).Infinite) :
    NontrivialConvSeqHyperspace X :=
  NontrivialConvSeqHyperspace.mkOfSet (insert x (Set.range f))
    (isNontrivialConvSeq_insert_range hf hinf)

@[simp]
lemma NontrivialConvSeqHyperspace.coe_ofTendsto [T2Space X] {f : ℕ → X} {x : X}
    (hf : Tendsto f atTop (𝓝 x)) (hinf : (Set.range f).Infinite) :
    ((NontrivialConvSeqHyperspace.ofTendsto hf hinf :
      NontrivialConvSeqHyperspace X) : Set X) = insert x (Set.range f) := by
  rfl

/-- The pushforward map $\overline{h} \colon \mathcal{S}_c(X) \to \mathcal{S}_c(Y)$ induced by a
homeomorphism $h \colon X \simeq_t Y$, sending $S \mapsto h '' S$ (Section 2, p. 3). -/
def NontrivialConvSeqHyperspace.map (h : X ≃ₜ Y) (S : NontrivialConvSeqHyperspace X) :
    NontrivialConvSeqHyperspace Y :=
  ⟨⟨⟨h '' (S : Set X), h.isClosedMap _ S.isClosed⟩, S.nonempty.image h⟩,
    S.property.image_homeomorph h⟩

@[simp]
lemma NontrivialConvSeqHyperspace.coe_map (h : X ≃ₜ Y) (S : NontrivialConvSeqHyperspace X) :
    ((NontrivialConvSeqHyperspace.map h S : NontrivialConvSeqHyperspace Y) : Set Y) =
      h '' (S : Set X) := by
  rfl

@[simp]
lemma NontrivialConvSeqHyperspace.map_symm_map (h : X ≃ₜ Y) (S : NontrivialConvSeqHyperspace X) :
    NontrivialConvSeqHyperspace.map h.symm (NontrivialConvSeqHyperspace.map h S) = S := by
  apply NonemptyCloseds.VietorisSubspace.coe_injective
  simp [image_image]

theorem NontrivialConvSeqHyperspace.continuous_map (h : X ≃ₜ Y) :
    Continuous (NontrivialConvSeqHyperspace.map h) := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  have hpre : NontrivialConvSeqHyperspace.map h ⁻¹'
      NonemptyCloseds.VietorisSubspace.splitOpen U₀ U =
      NonemptyCloseds.VietorisSubspace.splitOpen (h ⁻¹' U₀) (fun i ↦ h ⁻¹' U i) := by
    ext S
    simp only [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_splitOpen_iff,
      NontrivialConvSeqHyperspace.coe_map, image_subset_iff]
    refine and_congr_right' (forall_congr' fun i ↦ ?_)
    rw [← image_inter_preimage, image_nonempty]
  rw [hpre]
  exact NonemptyCloseds.VietorisSubspace.isOpen_splitOpen (hU₀.preimage h.continuous)
    (fun i ↦ (hU i).preimage h.continuous)

/-- Any homeomorphism $h \colon X \simeq_t Y$ induces a Vietoris homeomorphism
$\overline{h} \colon \mathcal{S}_c(X) \simeq_t \mathcal{S}_c(Y)$ sending $S \mapsto h '' S$
(Section 2, proof of Theorem 1.4, p. 3). -/
def NontrivialConvSeqHyperspace.mapHomeomorph (h : X ≃ₜ Y) :
    NontrivialConvSeqHyperspace X ≃ₜ NontrivialConvSeqHyperspace Y where
  toFun := NontrivialConvSeqHyperspace.map h
  invFun := NontrivialConvSeqHyperspace.map h.symm
  left_inv := NontrivialConvSeqHyperspace.map_symm_map h
  right_inv := NontrivialConvSeqHyperspace.map_symm_map h.symm
  continuous_toFun := NontrivialConvSeqHyperspace.continuous_map h
  continuous_invFun := NontrivialConvSeqHyperspace.continuous_map h.symm

@[simp]
lemma NontrivialConvSeqHyperspace.coe_mapHomeomorph (h : X ≃ₜ Y)
    (S : NontrivialConvSeqHyperspace X) :
    ((NontrivialConvSeqHyperspace.mapHomeomorph h S :
      NontrivialConvSeqHyperspace Y) : Set Y) = h '' (S : Set X) := by
  rfl

/-- If for every pair of nontrivial convergent sequences $S, T \in \mathcal{S}_c(X)$ there exists a
self-homeomorphism $h \colon X \simeq_t X$ with $h '' S = T$, then $\mathcal{S}_c(X)$ is
topologically homogeneous (Section 2, proof of Theorem 1.4, p. 3). -/
theorem NontrivialConvSeqHyperspace.isTopologicallyHomogeneous_of_forall_exists_homeomorph
    (htrans : ∀ S T : NontrivialConvSeqHyperspace X,
      ∃ h : X ≃ₜ X, h '' (S : Set X) = (T : Set X)) :
    IsTopologicallyHomogeneous (NontrivialConvSeqHyperspace X) := by
  rw [isTopologicallyHomogeneous_iff]
  intro S T
  obtain ⟨h, hh⟩ := htrans S T
  refine ⟨NontrivialConvSeqHyperspace.mapHomeomorph h, ?_⟩
  exact NonemptyCloseds.VietorisSubspace.coe_injective hh

end NontrivialConvSeq

/-! ### 2. Hyperspace of Finite Unions of Closed Intervals $\mathcal{C}_m(X)$ -/

section ClosedIntervalUnions

variable {X : Type*} [Preorder X]

/-- A subset $A \subseteq X$ is a *union of at most $m$ non-empty closed intervals* if $A$ can be
written as $\bigcup_{i < k} [a_i, b_i]$ for some $1 \le k \le m$ and $a_i \le b_i$
(Section 1, p. 2; Section 3, p. 3; Section 4, p. 4). -/
def IsClosedIntervalUnion (m : ℕ) (A : Set X) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m) (a b : Fin k → X),
    (∀ i, a i ≤ b i) ∧ A = ⋃ i, Set.Icc (a i) (b i)

lemma isClosedIntervalUnion_def (m : ℕ) (A : Set X) :
    IsClosedIntervalUnion m A =
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m) (a b : Fin k → X),
        (∀ i, a i ≤ b i) ∧ A = ⋃ i, Set.Icc (a i) (b i) := by
  rfl

/-- For $m \ge 1$, a subset $A \subseteq X$ is a union of at most $m$ non-empty closed intervals
iff it is a union of $m$ non-empty closed intervals $\bigcup_{i < m} [a_i, b_i]$ with
$a_i \le b_i$. -/
theorem isClosedIntervalUnion_iff_fin {m : ℕ} (hm : 1 ≤ m) {A : Set X} :
    IsClosedIntervalUnion m A ↔
      ∃ (a b : Fin m → X), (∀ i, a i ≤ b i) ∧ A = ⋃ i, Set.Icc (a i) (b i) := by
  constructor
  · rintro ⟨k, hk1, hkm, a, b, hab, rfl⟩
    have i₀ : Fin k := ⟨0, hk1⟩
    let a' : Fin m → X := fun j ↦ if h : j.1 < k then a ⟨j.1, h⟩ else a i₀
    let b' : Fin m → X := fun j ↦ if h : j.1 < k then b ⟨j.1, h⟩ else b i₀
    refine ⟨a', b', fun j ↦ ?_, ?_⟩
    · dsimp [a', b']
      split_ifs with h
      · exact hab ⟨j.1, h⟩
      · exact hab i₀
    · ext x
      simp only [mem_iUnion, mem_Icc]
      constructor
      · rintro ⟨i, hai, hbi⟩
        refine ⟨⟨i.1, i.2.trans_le hkm⟩, ?_⟩
        have ha' : a' ⟨i.1, i.2.trans_le hkm⟩ = a i := by
          dsimp [a']
          split_ifs with h
          · rfl
          · exact (h i.2).elim
        have hb' : b' ⟨i.1, i.2.trans_le hkm⟩ = b i := by
          dsimp [b']
          split_ifs with h
          · rfl
          · exact (h i.2).elim
        rw [ha', hb']
        exact ⟨hai, hbi⟩
      · rintro ⟨j, haj, hbj⟩
        dsimp [a', b'] at haj hbj
        split_ifs at haj hbj with h
        · exact ⟨⟨j.1, h⟩, haj, hbj⟩
        · exact ⟨i₀, haj, hbj⟩
  · rintro ⟨a, b, hab, hA⟩
    exact ⟨m, hm, le_rfl, a, b, hab, hA⟩

/-- For $m = 1$, a subset $A \subseteq X$ is in $\mathcal{C}_1(X)$ iff $A = [a, b]$ for some
$a \le b$ in $X$. -/
theorem isClosedIntervalUnion_one_iff {A : Set X} :
    IsClosedIntervalUnion 1 A ↔ ∃ a b : X, a ≤ b ∧ A = Set.Icc a b := by
  rw [isClosedIntervalUnion_iff_fin le_rfl]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a 0, b 0, hab 0, ?_⟩
    ext x
    simp
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab, ?_⟩
    ext x
    simp

variable [TopologicalSpace X]

variable (X) in
/-- The set of non-empty closed subsets of $X$ that are unions of at most $m$ non-empty closed
intervals. -/
def closedIntervalUnions (m : ℕ) :
    Set (NonemptyCloseds X) :=
  {A : NonemptyCloseds X | IsClosedIntervalUnion m (A : Set X)}

variable (X) in
lemma closedIntervalUnions_def (m : ℕ) :
    closedIntervalUnions X m =
      {A : NonemptyCloseds X | IsClosedIntervalUnion m (A : Set X)} := by
  rfl

@[simp]
lemma mem_closedIntervalUnions_iff {m : ℕ} {A : NonemptyCloseds X} :
    A ∈ closedIntervalUnions X m ↔ IsClosedIntervalUnion m (A : Set X) := by
  rfl

variable (X) in
/-- The Vietoris hyperspace $\mathcal{C}_m(X) \subseteq \mathrm{Exp}(X)$ of all unions of at most
$m$ non-empty closed intervals in $X$ (Section 1, p. 2; Section 3, p. 3; Section 4, p. 4). -/
abbrev ClosedIntervalUnionHyperspace (m : ℕ) :
    Type _ :=
  NonemptyCloseds.VietorisSubspace (closedIntervalUnions X m)

end ClosedIntervalUnions

/-! ### 3. Ordered Simplices $\Delta_m(X)$ and Quotient Spaces -/

section OrderedTuples

variable {X : Type*}

/-- The subspace $\Delta_m(X) = \{x \in X^m : \forall i < m - 1,\, x(i) \le x(i + 1)\}$ of
non-decreasing $m$-tuples in $X^m$ (Section 4, p. 4). -/
abbrev OrderedTuple (X : Type*) [Preorder X] (m : ℕ) : Type _ :=
  {x : Fin m → X // Monotone x}

/-- The subspace $\Delta_2(X) = \{(a, b) \in X^2 : a \le b\}$ of ordered pairs in $X \times X$
(Section 3, p. 3). -/
abbrev OrderedPair (X : Type*) [Preorder X] : Type _ :=
  {p : X × X // p.1 ≤ p.2}

section Preorder

variable [Preorder X]

/-- For $m \ge 1$, the map $\rho \colon \Delta_m(X) \to \mathcal{F}_m(X)$ sending
$x \in \Delta_m(X)$ to $\{x(0), \dots, x(m-1)\}$ (Section 4, p. 4). -/
def OrderedTuple.toFiniteSubsets {m : ℕ} (hm : 1 ≤ m) (x : OrderedTuple X m) :
    FiniteSubsets X m :=
  FiniteSubsets.ofFn hm x.1

@[simp]
lemma OrderedTuple.coe_toFiniteSubsets {m : ℕ} (hm : 1 ≤ m) (x : OrderedTuple X m) :
    (OrderedTuple.toFiniteSubsets hm x : Set X) = Set.range x.1 := by
  rfl

variable (X) in
/-- The equivalence relation $\sim$ on $\Delta_m(X)$ defined by $x \sim y \iff \rho(x) = \rho(y)$,
i.e., `Set.range x.1 = Set.range y.1` (Section 4, p. 4). -/
def orderedTupleRangeSetoid (m : ℕ) : Setoid (OrderedTuple X m) where
  r x y := Set.range x.1 = Set.range y.1
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

@[simp]
lemma orderedTupleRangeSetoid_rel_iff {m : ℕ} {x y : OrderedTuple X m} :
    orderedTupleRangeSetoid X m x y ↔ Set.range x.1 = Set.range y.1 := by
  rfl

variable (X) in
/-- The quotient space $\Delta_m(X)/{\sim}$ of non-decreasing $m$-tuples modulo equality of
coordinate sets (Section 4, p. 4). -/
abbrev OrderedTupleRangeQuotient (m : ℕ) : Type _ :=
  Quotient (orderedTupleRangeSetoid X m)

/-- The canonical quotient projection $\Delta_m(X) \to \Delta_m(X)/{\sim}$. -/
def OrderedTupleRangeQuotient.mk {m : ℕ} (x : OrderedTuple X m) : OrderedTupleRangeQuotient X m :=
  Quotient.mk (orderedTupleRangeSetoid X m) x

@[simp]
lemma OrderedTupleRangeQuotient.mk_eq_mk_iff {m : ℕ} {x y : OrderedTuple X m} :
    OrderedTupleRangeQuotient.mk x = OrderedTupleRangeQuotient.mk y ↔
      Set.range x.1 = Set.range y.1 :=
  Quotient.eq

/-- For $m \ge 1$, the descended map $\tilde{\rho} \colon \Delta_m(X)/{\sim} \to \mathcal{F}_m(X)$
given by $\tilde{\rho}([x]) = \rho(x)$ (Section 4, Proposition 4.1, p. 4). -/
def OrderedTupleRangeQuotient.toFiniteSubsets {m : ℕ} (hm : 1 ≤ m) :
    OrderedTupleRangeQuotient X m → FiniteSubsets X m :=
  Quotient.lift (OrderedTuple.toFiniteSubsets hm)
    (fun _ _ h ↦ FiniteSubsets.coe_injective h)

@[simp]
lemma OrderedTupleRangeQuotient.toFiniteSubsets_mk {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedTuple X m) :
    OrderedTupleRangeQuotient.toFiniteSubsets hm (OrderedTupleRangeQuotient.mk x) =
      OrderedTuple.toFiniteSubsets hm x := by
  rfl

/-- Even index $2i \in \mathrm{Fin}(2m)$ for $i \in \mathrm{Fin}\,m$. -/
def finTwoMul {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.1, by omega⟩

/-- Odd index $2i + 1 \in \mathrm{Fin}(2m)$ for $i \in \mathrm{Fin}\,m$. -/
def finTwoMulAddOne {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.1 + 1, by omega⟩

lemma finTwoMul_le_finTwoMulAddOne {m : ℕ} (i : Fin m) :
    finTwoMul i ≤ finTwoMulAddOne i := by
  change 2 * i.1 ≤ 2 * i.1 + 1
  omega

/-- The union of closed intervals $\bigcup_{i < m} [x(2i), x(2i+1)] \subseteq X$ associated to
$x \in \Delta_{2m}(X)$ (Section 4, p. 4). -/
def OrderedTuple.intervalUnion {m : ℕ} (x : OrderedTuple X (2 * m)) : Set X :=
  ⋃ i : Fin m, Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i))

lemma OrderedTuple.intervalUnion_def {m : ℕ} (x : OrderedTuple X (2 * m)) :
    x.intervalUnion = ⋃ i : Fin m, Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) := by
  rfl

theorem OrderedTuple.intervalUnion_nonempty {m : ℕ} (hm : 1 ≤ m) (x : OrderedTuple X (2 * m)) :
    x.intervalUnion.Nonempty := by
  have i₀ : Fin m := ⟨0, hm⟩
  refine ⟨x.1 (finTwoMul i₀), mem_iUnion.mpr ⟨i₀, ?_⟩⟩
  exact ⟨le_rfl, x.2 (finTwoMul_le_finTwoMulAddOne i₀)⟩

theorem OrderedTuple.isClosedIntervalUnion_intervalUnion {m : ℕ} (hm : 1 ≤ m)
    (x : OrderedTuple X (2 * m)) :
    IsClosedIntervalUnion m x.intervalUnion := by
  rw [isClosedIntervalUnion_iff_fin hm]
  exact ⟨fun i ↦ x.1 (finTwoMul i), fun i ↦ x.1 (finTwoMulAddOne i),
    fun i ↦ x.2 (finTwoMul_le_finTwoMulAddOne i), rfl⟩

variable (X) in
/-- The equivalence relation $\approx$ on $\Delta_{2m}(X)$ defined by
$x \approx y \iff \bigcup_{i < m} [x(2i), x(2i+1)] = \bigcup_{i < m} [y(2i), y(2i+1)]$
(Section 4, p. 4). -/
def orderedTupleIntervalSetoid (m : ℕ) :
    Setoid (OrderedTuple X (2 * m)) where
  r x y := x.intervalUnion = y.intervalUnion
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

@[simp]
lemma orderedTupleIntervalSetoid_rel_iff {m : ℕ} {x y : OrderedTuple X (2 * m)} :
    orderedTupleIntervalSetoid X m x y ↔ x.intervalUnion = y.intervalUnion := by
  rfl

variable (X) in
/-- The quotient space $\Delta_{2m}(X)/{\approx}$ of non-decreasing $2m$-tuples modulo equality of
their interval unions $\bigcup_{i < m} [x(2i), x(2i+1)]$ (Section 4, p. 4). -/
abbrev OrderedTupleIntervalQuotient (m : ℕ) : Type _ :=
  Quotient (orderedTupleIntervalSetoid X m)

/-- The canonical quotient map $p \colon \Delta_{2m}(X) \to \Delta_{2m}(X)/{\approx}$
(Section 4, p. 4). -/
def OrderedTupleIntervalQuotient.mk {m : ℕ} (x : OrderedTuple X (2 * m)) :
    OrderedTupleIntervalQuotient X m :=
  Quotient.mk (orderedTupleIntervalSetoid X m) x

@[simp]
lemma OrderedTupleIntervalQuotient.mk_eq_mk_iff {m : ℕ} {x y : OrderedTuple X (2 * m)} :
    OrderedTupleIntervalQuotient.mk x = OrderedTupleIntervalQuotient.mk y ↔
      x.intervalUnion = y.intervalUnion :=
  Quotient.eq

/-- Constant tuple $\overline{a} \in \Delta_m(X)$ with all coordinates equal to $a \in X$
(Section 4, p. 5). -/
def OrderedTuple.const (m : ℕ) (a : X) : OrderedTuple X m :=
  ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩

@[simp]
lemma OrderedTuple.const_apply (m : ℕ) (a : X) (i : Fin m) :
    (OrderedTuple.const m a).1 i = a := by
  rfl

end Preorder

@[simp]
lemma OrderedTuple.intervalUnion_const [PartialOrder X] {m : ℕ} (hm : 1 ≤ m) (a : X) :
    (OrderedTuple.const (2 * m) a).intervalUnion = {a} := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  ext x
  simp [OrderedTuple.intervalUnion]

end OrderedTuples

/-! ### 4. The Double Arrow Space $\mathbb{A}$ (`DoubleArrow`) -/

section DoubleArrow

/-- The bottom point $\langle 0, 1 \rangle$ of the double arrow space inside
`TopologicalSpace.SplitInterval`. -/
def doubleArrowBot : SplitInterval :=
  SplitInterval.mk 0 true

lemma doubleArrowBot_def : doubleArrowBot = SplitInterval.mk 0 true := by
  rfl

/-- The top point $\langle 1, 0 \rangle$ of the double arrow space inside
`TopologicalSpace.SplitInterval`. -/
def doubleArrowTop : SplitInterval :=
  SplitInterval.mk 1 false

lemma doubleArrowTop_def : doubleArrowTop = SplitInterval.mk 1 false := by
  rfl

lemma doubleArrowBot_le_doubleArrowTop : doubleArrowBot ≤ doubleArrowTop := by
  rw [doubleArrowBot_def, doubleArrowTop_def, SplitInterval.le_iff]
  left
  exact zero_lt_one

/-- The Alexandroff *double arrow space*
$\mathbb{A} = \mathbb{A}_0 \cup \mathbb{A}_1 = ({]}0, 1] \times \{0\}) \cup ([0, 1{[} \times \{1\})$
with the lexicographical order topology (Section 2, p. 2), realized as the clopen interval
$[\langle 0, 1 \rangle, \langle 1, 0 \rangle]$ of `TopologicalSpace.SplitInterval`. -/
abbrev DoubleArrow : Type :=
  Set.Icc doubleArrowBot doubleArrowTop

namespace DoubleArrow

/-- Bounded order instance on the double arrow space $\mathbb{A}$ with minimum
$\langle 0, 1 \rangle$ and maximum $\langle 1, 0 \rangle$. -/
scoped instance instBoundedOrder : BoundedOrder DoubleArrow where
  bot := ⟨doubleArrowBot, le_rfl, doubleArrowBot_le_doubleArrowTop⟩
  bot_le p := p.2.1
  top := ⟨doubleArrowTop, doubleArrowBot_le_doubleArrowTop, le_rfl⟩
  le_top p := p.2.2

/-- First-factor projection $\pi \colon \mathbb{A} \to [0, 1]$, $\pi(\langle x, r \rangle) = x$
(Section 4, p. 5). -/
def coord (p : DoubleArrow) : Set.Icc (0 : ℝ) 1 :=
  p.1.coord

/-- Second-factor (sheet) projection $\mathbb{A} \to \mathrm{Bool}$, where `false` represents $0$
and `true` represents $1$ (Section 2, p. 2). -/
def side (p : DoubleArrow) : Bool :=
  p.1.side

@[scoped ext]
theorem ext {p q : DoubleArrow} (hc : p.coord = q.coord) (hs : p.side = q.side) : p = q :=
  Subtype.ext (SplitInterval.ext hc hs)

theorem le_iff {p q : DoubleArrow} :
    p ≤ q ↔ p.coord < q.coord ∨ p.coord = q.coord ∧ p.side ≤ q.side :=
  SplitInterval.le_iff

theorem lt_iff {p q : DoubleArrow} :
    p < q ↔ p.coord < q.coord ∨ p.coord = q.coord ∧ p.side < q.side :=
  SplitInterval.lt_iff

/-- The lower sheet $\mathbb{A}_0 = {]}0, 1] \times \{0\} \subseteq \mathbb{A}$
(Section 2, p. 2). -/
def A0 : Set DoubleArrow :=
  {p : DoubleArrow | p.side = false}

/-- The upper sheet $\mathbb{A}_1 = [0, 1{[} \times \{1\} \subseteq \mathbb{A}$
(Section 2, p. 2). -/
def A1 : Set DoubleArrow :=
  {p : DoubleArrow | p.side = true}

theorem A0_union_A1 : A0 ∪ A1 = (Set.univ : Set DoubleArrow) := by
  ext p
  simp only [A0, A1, mem_union, mem_univ, iff_true]
  change p.side = false ∨ p.side = true
  cases p.side <;> simp

theorem disjoint_A0_A1 : Disjoint A0 A1 := by
  rw [Set.disjoint_iff]
  rintro p ⟨h0, h1⟩
  change p.side = false at h0
  change p.side = true at h1
  rw [h0] at h1
  exact Bool.false_ne_true h1

/-- Construct the lower-sheet point $\langle t, 0 \rangle \in \mathbb{A}_0$ for $t \in {]}0, 1]$. -/
def lower (t : Set.Icc (0 : ℝ) 1) (ht : (0 : ℝ) < (t : ℝ)) : DoubleArrow :=
  ⟨SplitInterval.mk t false,
    ⟨by
      rw [doubleArrowBot_def, SplitInterval.le_iff]
      exact Or.inl ht,
     by
      rw [doubleArrowTop_def, SplitInterval.le_iff]
      rcases lt_or_eq_of_le t.2.2 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨Subtype.ext heq, le_rfl⟩⟩⟩

/-- Construct the upper-sheet point $\langle t, 1 \rangle \in \mathbb{A}_1$ for $t \in [0, 1{[}$. -/
def upper (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) < 1) : DoubleArrow :=
  ⟨SplitInterval.mk t true,
    ⟨by
      rw [doubleArrowBot_def, SplitInterval.le_iff]
      rcases lt_or_eq_of_le t.2.1 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨Subtype.ext heq, le_rfl⟩,
     by
      rw [doubleArrowTop_def, SplitInterval.le_iff]
      exact Or.inl ht⟩⟩

@[simp]
lemma coord_lower (t : Set.Icc (0 : ℝ) 1) (ht : (0 : ℝ) < (t : ℝ)) :
    (lower t ht).coord = t := by
  rfl

@[simp]
lemma side_lower (t : Set.Icc (0 : ℝ) 1) (ht : (0 : ℝ) < (t : ℝ)) :
    (lower t ht).side = false := by
  rfl

@[simp]
lemma coord_upper (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) < 1) :
    (upper t ht).coord = t := by
  rfl

@[simp]
lemma side_upper (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) < 1) :
    (upper t ht).side = true := by
  rfl

@[simp]
lemma coord_bot : (⊥ : DoubleArrow).coord = 0 := by
  rfl

@[simp]
lemma side_bot : (⊥ : DoubleArrow).side = true := by
  rfl

@[simp]
lemma coord_top : (⊤ : DoubleArrow).coord = 1 := by
  rfl

@[simp]
lemma side_top : (⊤ : DoubleArrow).side = false := by
  rfl

theorem coord_pos_of_side_eq_false (p : DoubleArrow) (hp : p.side = false) :
    (0 : ℝ) < (p.coord : ℝ) := by
  have hle : (⊥ : DoubleArrow) ≤ p := bot_le
  rw [le_iff, coord_bot, side_bot, hp] at hle
  rcases hle with hlt | ⟨_, hside⟩
  · exact hlt
  · exact (by decide : ¬ (true ≤ false)) hside |>.elim

theorem coord_lt_one_of_side_eq_true (p : DoubleArrow) (hp : p.side = true) :
    (p.coord : ℝ) < 1 := by
  have hle : p ≤ (⊤ : DoubleArrow) := le_top
  rw [le_iff, coord_top, side_top, hp] at hle
  rcases hle with hlt | ⟨_, hside⟩
  · exact hlt
  · exact (by decide : ¬ (true ≤ false)) hside |>.elim

lemma lower_lt_upper (t : Set.Icc (0 : ℝ) 1) (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    lower t ht0 < upper t ht1 := by
  rw [lt_iff, coord_lower, coord_upper, side_lower, side_upper]
  right
  exact ⟨rfl, Bool.false_lt_true⟩

/-- For any $t \in (0, 1)$, $\langle t, 1 \rangle$ is the immediate successor of
$\langle t, 0 \rangle$: there is no point of $\mathbb{A}$ strictly between them. -/
theorem Iic_lower_eq_Iio_upper (t : Set.Icc (0 : ℝ) 1)
    (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    Set.Iic (lower t ht0) = Set.Iio (upper t ht1) := by
  ext p
  simp only [mem_Iic, mem_Iio, le_iff, lt_iff, coord_lower, side_lower, coord_upper, side_upper]
  have hb : (p.side ≤ false) ↔ p.side < true := by cases p.side <;> decide
  rw [hb]

theorem Ici_upper_eq_Ioi_lower (t : Set.Icc (0 : ℝ) 1)
    (ht0 : (0 : ℝ) < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    Set.Ici (upper t ht1) = Set.Ioi (lower t ht0) := by
  ext p
  simp only [mem_Ici, mem_Ioi, le_iff, lt_iff, coord_lower, side_lower, coord_upper, side_upper]
  have hb : (true ≤ p.side) ↔ false < p.side := by cases p.side <;> decide
  rw [hb]

theorem isClopen_Iic_lower (t : Set.Icc (0 : ℝ) 1) (ht0 : (0 : ℝ) < (t : ℝ)) :
    IsClopen (Set.Iic (lower t ht0)) := by
  by_cases ht1 : (t : ℝ) < 1
  · refine ⟨isClosed_Iic, ?_⟩
    rw [Iic_lower_eq_Iio_upper t ht0 ht1]
    exact isOpen_Iio
  · have ht_eq : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht1))
    have htop : lower t ht0 = ⊤ := by
      apply ext
      · rw [coord_lower, coord_top, ht_eq]
      · rw [side_lower, side_top]
    rw [htop, Iic_top]
    exact isClopen_univ

theorem isClopen_Ici_upper (t : Set.Icc (0 : ℝ) 1) (ht1 : (t : ℝ) < 1) :
    IsClopen (Set.Ici (upper t ht1)) := by
  by_cases ht0 : (0 : ℝ) < (t : ℝ)
  · refine ⟨isClosed_Ici, ?_⟩
    rw [Ici_upper_eq_Ioi_lower t ht0 ht1]
    exact isOpen_Ioi
  · have ht_eq : t = 0 := Subtype.ext (le_antisymm (not_lt.mp ht0) t.2.1)
    have hbot : upper t ht1 = ⊥ := by
      apply ext
      · rw [coord_upper, coord_bot, ht_eq]
      · rw [side_upper, side_bot]
    rw [hbot, Ici_bot]
    exact isClopen_univ

theorem isClopen_Icc_upper_lower (a b : Set.Icc (0 : ℝ) 1)
    (ha : (a : ℝ) < 1) (hb : (0 : ℝ) < (b : ℝ)) :
    IsClopen (Set.Icc (upper a ha) (lower b hb)) :=
  (isClopen_Ici_upper a ha).inter (isClopen_Iic_lower b hb)

/-- The first-coordinate projection $\pi \colon \mathbb{A} \to [0, 1]$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_coord : Continuous coord := by
  rw [OrderTopology.continuous_iff]
  intro a
  refine ⟨?_, ?_⟩
  · by_cases ha1 : (a : ℝ) < 1
    · have hpre : coord ⁻¹' Set.Ioi a = Set.Ioi (upper a ha1) := by
        ext p
        simp only [mem_preimage, mem_Ioi, lt_iff, coord_upper, side_upper]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨_, h⟩)
          · exact h
          · exact (Bool.lt_irrefl _ (h.trans_le (Bool.le_true _))).elim
      rw [hpre]
      exact isOpen_Ioi
    · have ha_eq : a = 1 := Subtype.ext (le_antisymm a.2.2 (not_lt.mp ha1))
      have hpre : coord ⁻¹' Set.Ioi a = ∅ := by
        ext p
        simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt, ha_eq]
        exact p.coord.2.2
      rw [hpre]
      exact isOpen_empty
  · by_cases ha0 : (0 : ℝ) < (a : ℝ)
    · have hpre : coord ⁻¹' Set.Iio a = Set.Iio (lower a ha0) := by
        ext p
        simp only [mem_preimage, mem_Iio, lt_iff, coord_lower, side_lower]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨_, h⟩)
          · exact h
          · cases hps : p.side <;> rw [hps] at h <;> exact (by decide : ¬ (false < false)) h |>.elim
      rw [hpre]
      exact isOpen_Iio
    · have ha_eq : a = 0 := Subtype.ext (le_antisymm (not_lt.mp ha0) a.2.1)
      have hpre : coord ⁻¹' Set.Iio a = ∅ := by
        ext p
        simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt, ha_eq]
        exact p.coord.2.1
      rw [hpre]
      exact isOpen_empty

/-- The double arrow space $\mathbb{A}$ is a clopen subspace of `TopologicalSpace.SplitInterval`. -/
theorem isClopen_Icc_doubleArrow : IsClopen (Set.Icc doubleArrowBot doubleArrowTop) :=
  (SplitInterval.isClopen_Ici_true 0).inter (SplitInterval.isClopen_Iic_false 1)

/-- The double arrow space $\mathbb{A}$ is not metrizable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace DoubleArrow := by
  intro hmet
  have hsc : SecondCountableTopology DoubleArrow := inferInstance
  obtain ⟨ℬ, hℬcnt, -, hℬbasis⟩ := exists_countable_basis DoubleArrow
  let toIcc : Set.Ioo (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t ↦ ⟨t.1, t.2.1.le, t.2.2.le⟩
  have hex : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ B : ↥ℬ,
      upper (toIcc t) t.2.2 ∈ B.1 ∧ B.1 ⊆ Set.Ioi (lower (toIcc t) t.2.1) := fun t ↦ by
    have hmem : upper (toIcc t) t.2.2 ∈ Set.Ioi (lower (toIcc t) t.2.1) :=
      lower_lt_upper (toIcc t) t.2.1 t.2.2
    obtain ⟨B, hBmem, hpt, hBsub⟩ := hℬbasis.exists_subset_of_mem_open hmem isOpen_Ioi
    exact ⟨⟨B, hBmem⟩, hpt, hBsub⟩
  choose f hfmem hfsub using hex
  have hle_of_eq : ∀ {a b : Set.Ioo (0 : ℝ) 1}, f a = f b → (b : ℝ) ≤ (a : ℝ) := by
    intro a b hab
    have hlt' : lower (toIcc b) b.2.1 < upper (toIcc a) a.2.2 := hfsub b (hab ▸ hfmem a)
    rw [lt_iff, coord_lower, coord_upper] at hlt'
    rcases hlt' with h1 | ⟨h1, _⟩
    · exact (Subtype.coe_lt_coe.mp h1).le
    · exact (congrArg Subtype.val h1).le
  have hfinj : Function.Injective f := fun t₁ t₂ heq ↦
    Subtype.ext (le_antisymm (hle_of_eq heq.symm) (hle_of_eq heq))
  have hle : 𝔠 ≤ #ℬ := by
    rw [← Cardinal.mk_Ioo_real zero_lt_one]
    exact Cardinal.mk_le_of_injective hfinj
  exact not_le_of_gt Cardinal.aleph0_lt_continuum
    (hle.trans (Cardinal.le_aleph0_iff_set_countable.mpr hℬcnt))

end DoubleArrow

end DoubleArrow

/-! ### 5. The Sorgenfrey Unit Interval $\mathbb{S}_0 = [0, 1[$ (`SorgenfreyUnitInterval`) -/

section SorgenfreyUnitInterval

/-- The half-open unit interval $[0, 1[ \subseteq \mathbb{S}$ equipped with the Sorgenfrey subspace
topology (Section 2, p. 3). -/
abbrev SorgenfreyUnitInterval : Type :=
  Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1)

namespace SorgenfreyLine

/-- Every closed order interval $[a, b]$ in the Sorgenfrey line $\mathbb{S}$ is closed in the
Sorgenfrey topology. -/
theorem isClosed_Icc (a b : SorgenfreyLine) : IsClosed (Set.Icc a b) := by
  have hIic : IsClosed (Set.Iic b) := by
    rw [← isOpen_compl_iff, compl_Iic, SorgenfreyLine.isOpen_iff_forall_exists_Ico]
    intro x hx
    exact ⟨x + SorgenfreyLine.ofReal 1,
      by rw [← SorgenfreyLine.toReal_lt_toReal]; simp,
      fun y hy ↦ lt_of_lt_of_le hx hy.1⟩
  have heq : Set.Icc a b = Set.Ici a ∩ Set.Iic b := rfl
  rw [heq]
  exact (SorgenfreyLine.isClosed_Ici a).inter hIic

end SorgenfreyLine

namespace SorgenfreyUnitInterval

/-- Every closed order interval $[a, b]$ in $[0, 1[_{\mathrm{Sorgenfrey}}$ is closed. -/
theorem isClosed_Icc (a b : SorgenfreyUnitInterval) : IsClosed (Set.Icc a b) := by
  have hpre : Set.Icc a b = (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹'
      Set.Icc a.1 b.1 := rfl
  rw [hpre]
  exact (SorgenfreyLine.isClosed_Icc a.1 b.1).preimage continuous_subtype_val

/-- Every half-open interval $[a, b[$ in $[0, 1[_{\mathrm{Sorgenfrey}}$ is clopen. -/
theorem isClopen_Ico (a b : SorgenfreyUnitInterval) : IsClopen (Set.Ico a b) := by
  have hpre : Set.Ico a b = (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹'
      Set.Ico a.1 b.1 := rfl
  rw [hpre]
  exact (SorgenfreyLine.isClopen_Ico a.1 b.1).preimage continuous_subtype_val

theorem isOpen_Ico (a b : SorgenfreyUnitInterval) : IsOpen (Set.Ico a b) :=
  (isClopen_Ico a b).isOpen

theorem isOpen_Iio (a : SorgenfreyUnitInterval) : IsOpen (Set.Iio a) := by
  have hpre : Set.Iio a = (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹'
      Set.Iio a.1 := rfl
  rw [hpre]
  exact (SorgenfreyLine.isOpen_Iio a.1).preimage continuous_subtype_val

theorem isOpen_Ici (a : SorgenfreyUnitInterval) : IsOpen (Set.Ici a) := by
  have hpre : Set.Ici a = (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹'
      Set.Ici a.1 := rfl
  rw [hpre]
  exact (SorgenfreyLine.isOpen_Ici a.1).preimage continuous_subtype_val

end SorgenfreyUnitInterval

end SorgenfreyUnitInterval

end Papers.arxiv_2404_13741
