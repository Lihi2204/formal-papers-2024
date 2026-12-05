module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumi Basu, Bedanta Bose, "Zero-Set
   Intersection Graph On C+(X)", arXiv:2407.08235, https://arxiv.org/abs/2407.08235. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.ZeroSetGraph.Basic

/-!
# Preliminaries, Graph Invariants, and Maximal Cliques of $\Gamma(C_+(X))$

This module formalizes Sections 2, 3, and 3.1 of Soumi Basu and Bedanta Bose, *Zero-Set
Intersection Graph On $C_+(X)$* (`arXiv:2407.08235`), in Lean with standard axioms on top of
the `PaperLib` theory of `C(X, ℝ≥0)` and zero-set intersection graphs:

1. **Section 2 (Preliminaries)**: difference generation $C(X, \mathbb{R}) = C_+(X) - C_+(X)$,
   characterization of $C_+(X)$ as squares in $C(X, \mathbb{R})$, Vechtomov's bijection of prime
   and maximal ideals between $C(X, \mathbb{R})$ and $C_+(X)$, the Stone--Čech parametrization of
   maximal ideals of $C_+(X)$, the Gelfand property for $C_+(X)$, and Ray's homeomorphism
   criterion for realcompact spaces.
2. **Section 3 (Zero-set intersection graph $\Gamma(C_+(X))$)**: characterization of units as
   nowhere-vanishing functions, identification of $\Gamma(C_+(X))$ via
   `ContinuousMap.nnrealToRealGraphEmb` with the induced subgraph on nonunits of $C_+(X)$ inside
   $\Gamma(C(X))$, connectedness, triangulation, exact diameter $2$, and exact girth $3$.
3. **Section 3.1 (Maximal cliques in $\Gamma(C_+(X))$)**: proper ideal vertex sets
   `nnrealIdealVertices`, clique preservation under intersection and inclusion, non-maximality of
   any maximal clique of $\Gamma(C_+(X))$ inside $\Gamma(C(X))$, exact correspondence between
   maximal cliques of $\Gamma(C(X))$ and maximal cliques of $\Gamma(C_+(X))$, maximal ideals as
   maximal cliques, explicit non-ideal maximal cliques and non-unique maximal-clique extensions on
   $\beta \mathbb{N}$, proper/nonzero ideal containment in every maximal clique, and representation
   of every maximal clique as a union of intersections of maximal ideals.

## Main declarations

- `Papers.«arxiv-2407.08235».exists_nnrealToRealHom_sub_eq`,
  `Papers.«arxiv-2407.08235».mem_nonnegSubsemiring_iff_exists_sq`,
  `Papers.«arxiv-2407.08235».isPrime_comap_nnrealToRealHom`,
  `Papers.«arxiv-2407.08235».isPrime_nnreal_iff_exists_comap`,
  `Papers.«arxiv-2407.08235».isMaximal_comap_nnrealToRealHom`,
  `Papers.«arxiv-2407.08235».isMaximal_nnreal_iff_exists_comap`,
  `Papers.«arxiv-2407.08235».isMaximal_iff_exists_stoneCechNonnegMaximalIdeal`,
  `Papers.«arxiv-2407.08235».existsUnique_isMaximal_ge_of_isPrime_nnreal`,
  `Papers.«arxiv-2407.08235».nonempty_homeomorph_iff_nonempty_nnrealRingEquiv`.
- `Papers.«arxiv-2407.08235».not_isUnit_nnreal_iff_nnrealZeroSet_nonempty`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraphZero`,
  `Papers.«arxiv-2407.08235».isEmpty_nonunit_nnreal_iff`,
  `Papers.«arxiv-2407.08235».nonempty_nonunit_nnreal_iff`,
  `Papers.«arxiv-2407.08235».nontrivial_nonunit_nnreal_iff`,
  `Papers.«arxiv-2407.08235».range_nnrealToRealGraphEmb`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_eq_comap`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_connected`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_isTriangulated`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_ediam`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_diam`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_egirth`,
  `Papers.«arxiv-2407.08235».nnrealZeroSetGraph_girth`.
- `Papers.«arxiv-2407.08235».nnrealIdealVertices`,
  `Papers.«arxiv-2407.08235».isClique_nnrealIdealVertices`,
  `Papers.«arxiv-2407.08235».isClique_preimage_nnrealToRealGraphEmb`,
  `Papers.«arxiv-2407.08235».isClique_image_nnrealToRealGraphEmb`,
  `Papers.«arxiv-2407.08235».not_maximal_isClique_image_of_maximal_nnreal`,
  `Papers.«arxiv-2407.08235».maximal_isClique_preimage_nnrealToRealGraphEmb`,
  `Papers.«arxiv-2407.08235».exists_maximal_isClique_real_eq_preimage_nnreal`,
  `Papers.«arxiv-2407.08235».existsUnique_maximal_isClique_real_eq_preimage_nnreal`,
  `Papers.«arxiv-2407.08235».maximal_isClique_nnrealIdealVertices_of_isMaximal`,
  `Papers.«arxiv-2407.08235».stoneCechNatVanishPair`,
  `Papers.«arxiv-2407.08235».stoneCechNatPairChar`,
  `Papers.«arxiv-2407.08235».exm1_maximal_isClique_not_ideal`,
  `Papers.«arxiv-2407.08235».exm_nonunique_maximal_clique_superset`,
  `Papers.«arxiv-2407.08235».exists_ideal_subset_of_maximal_isClique_nnreal`,
  `Papers.«arxiv-2407.08235».exists_nonzero_ideal_subset_of_maximal_isClique_nnreal`,
  `Papers.«arxiv-2407.08235».eq_biUnion_biInter_stoneCechNonnegMaximalIdeal_of_maximal_isClique`,
  `Papers.«arxiv-2407.08235».eq_biUnion_biInter_isMaximal_of_maximal_isClique_nnreal`.

## Source correspondence

- Section 2, Remark (lines 116--119): `exists_nnrealToRealHom_sub_eq`,
  `mem_nonnegSubsemiring_iff_exists_sq`.
- `\label{maximal ideal in C+(X)}` (lines 123--126): `isPrime_comap_nnrealToRealHom`,
  `isPrime_nnreal_iff_exists_comap`, `existsUnique_isPrime_comap_nnreal`,
  `isMaximal_comap_nnrealToRealHom`, `isMaximal_nnreal_iff_exists_comap`,
  `existsUnique_isMaximal_comap_nnreal`.
- Section 2, Stone--Čech maximal ideal proposition (lines 131--134):
  `isMaximal_iff_exists_stoneCechNonnegMaximalIdeal`,
  `existsUnique_stoneCechNonnegMaximalIdeal_of_isMaximal`.
- Section 2, Gelfand proposition (lines 136--138):
  `existsUnique_isMaximal_ge_of_isPrime_nnreal`.
- `\label{ring iso iff semiring iso}` (lines 140--142):
  `nonempty_homeomorph_iff_nonempty_nnrealRingEquiv`.
- `\label{definition of units}` and `\label{definition of graph}` (lines 153--161):
  `isUnit_nnreal_iff_forall_ne_zero`, `not_isUnit_nnreal_iff_nnrealZeroSet_nonempty`,
  `nnrealZeroSetGraphZero`, `range_nnrealToRealGraphEmb`, `range_val_nnrealToRealGraphEmb`,
  `nnrealZeroSetGraph_eq_comap`.
- Section 3, items `(i)`--`(iv)` (lines 165--170): `nnrealZeroSetGraph_connected`,
  `nnrealZeroSetGraph_isTriangulated`, `nnrealZeroSetGraph_ediam`, `nnrealZeroSetGraph_diam`,
  `nnrealZeroSetGraph_egirth`, `nnrealZeroSetGraph_girth`.
- `\label{clique obs}` (lines 183--188): `isClique_nnrealIdealVertices`,
  `isClique_preimage_nnrealToRealGraphEmb`, `isClique_image_nnrealToRealGraphEmb`.
- Section 3.1, unnumbered theorem (lines 197--199):
  `not_maximal_isClique_image_of_maximal_nnreal`.
- `\label{max1}` (lines 208--210): `maximal_isClique_preimage_nnrealToRealGraphEmb`.
- `\label{max2}` (lines 219--221): `exists_maximal_isClique_real_eq_preimage_nnreal`,
  `existsUnique_maximal_isClique_real_eq_preimage_nnreal`.
- `\label{max3}` (lines 229--231): `maximal_isClique_nnrealIdealVertices_of_isMaximal`.
- `\label{exm1}` and unnumbered example (lines 238--249): `stoneCechNatVanishPair`,
  `stoneCechNatPairChar`, `exm1_maximal_isClique_not_ideal`,
  `exm_nonunique_maximal_clique_superset`.
- `\label{max5}` (lines 256--258): `exists_ideal_subset_of_maximal_isClique_nnreal`,
  `exists_nonzero_ideal_subset_of_maximal_isClique_nnreal`.
- `\label{max6}` (lines 265--267):
  `eq_biUnion_biInter_stoneCechNonnegMaximalIdeal_of_maximal_isClique`,
  `eq_biUnion_biInter_isMaximal_of_maximal_isClique_nnreal`.

## Formalization notes

- In Theorem 3.3 (1), the ideal $I$ of $C_+(X)$ must be assumed proper (`I ≠ ⊤`):
  the improper ideal contains the unit $1$, and `Set.univ` in $\Gamma(C_+(X))$ is not a clique
  whenever $X$ is a nontrivial Tychonoff space (see `not_isClique_univ_nnrealZeroSetGraph`).
- In Section 3, connectedness assumes `[Nonempty X]` and triangulation, `diam = 2`, `girth = 3`,
  and non-maximality of $\Gamma(C_+(X))$-maximal cliques inside $\Gamma(C(X))$ assume
  `[Nontrivial X]` (on a singleton space, $0$ is the unique nonunit in both semiring and ring,
  so `{0}` is a maximal clique in both graphs). In the proof of non-maximality, one must pick
  a nonzero element $u \in M$ since $-0 = 0 \in M$.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2407_08235

universe u v

/-! ### Section 2: Preliminaries on $C_+(X)$ -/

section Preliminaries

variable {X : Type u} [TopologicalSpace X]

/-- Every real-valued continuous function $h \in C(X, \mathbb{R})$ is a difference
$\iota(a) - \iota(b)$ of functions $a, b \in C(X, \mathbb{R}_{\ge 0})$. -/
theorem exists_nnrealToRealHom_sub_eq (h : C(X, ℝ)) :
    ∃ a b : C(X, ℝ≥0), ContinuousMap.nnrealToRealHom a - ContinuousMap.nnrealToRealHom b = h :=
  ⟨h.posPartNNReal, (-h).posPartNNReal, ContinuousMap.posPartNNReal_sub_neg h⟩

/-- A function $f \in C(X, \mathbb{R})$ lies in the nonnegative subsemiring $C_+(X)$ if and only
if it is a square $f = g^2$ for some $g \in C(X, \mathbb{R})$. -/
theorem mem_nonnegSubsemiring_iff_exists_sq (f : C(X, ℝ)) :
    f ∈ ContinuousMap.nonnegSubsemiring X ↔ ∃ g : C(X, ℝ), f = g ^ 2 := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ x ↦ ?_⟩
  · refine ⟨⟨fun x ↦ Real.sqrt (f x), f.continuous.sqrt⟩, ?_⟩
    ext x
    change f x = (Real.sqrt (f x)) ^ 2
    exact (Real.sq_sqrt (hf x)).symm
  · rw [hg, ContinuousMap.pow_apply]
    exact sq_nonneg (g x)

/-- A function $f \in C(X, \mathbb{R})$ lies in `nonnegSubsemiring X` if and only if it belongs
to the range of `ContinuousMap.nnrealToRealHom`. -/
theorem mem_nonnegSubsemiring_iff_exists_nnrealToRealHom (f : C(X, ℝ)) :
    f ∈ ContinuousMap.nonnegSubsemiring X ↔
      ∃ a : C(X, ℝ≥0), ContinuousMap.nnrealToRealHom a = f :=
  ⟨fun hf ↦ ⟨(ContinuousMap.nnrealRingEquivNonnegSubsemiring X).symm ⟨f, hf⟩, by ext x; rfl⟩,
    fun ⟨a, ha⟩ x ↦ ha ▸ (a x).2⟩

/-- Contraction of any prime ideal of $C(X, \mathbb{R})$ along `nnrealToRealHom` is a prime ideal
of $C(X, \mathbb{R}_{\ge 0})$. -/
theorem isPrime_comap_nnrealToRealHom {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    (P.comap ContinuousMap.nnrealToRealHom).IsPrime :=
  ContinuousMap.isPrime_comap_nnrealToRealHom hP

/-- Every prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$ is the contraction of a unique prime
ideal $P$ of $C(X, \mathbb{R})$ along `nnrealToRealHom`. -/
theorem existsUnique_isPrime_comap_nnreal {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    ∃! P : Ideal C(X, ℝ), P.IsPrime ∧ P.comap ContinuousMap.nnrealToRealHom = Q :=
  ContinuousMap.existsUnique_isPrime_comap_nnrealToRealHom hQ

/-- The prime ideals of $C(X, \mathbb{R}_{\ge 0})$ are precisely the contractions
`P.comap ContinuousMap.nnrealToRealHom` of prime ideals $P$ of $C(X, \mathbb{R})$. -/
theorem isPrime_nnreal_iff_exists_comap {Q : Ideal C(X, ℝ≥0)} :
    Q.IsPrime ↔ ∃ P : Ideal C(X, ℝ), P.IsPrime ∧ P.comap ContinuousMap.nnrealToRealHom = Q :=
  ⟨fun hQ ↦ let ⟨P, hP, _⟩ := existsUnique_isPrime_comap_nnreal hQ; ⟨P, hP⟩,
    fun ⟨_, hP, hPQ⟩ ↦ hPQ ▸ isPrime_comap_nnrealToRealHom hP⟩

/-- Contraction of any maximal ideal of $C(X, \mathbb{R})$ along `nnrealToRealHom` is a maximal
ideal of $C(X, \mathbb{R}_{\ge 0})$. -/
theorem isMaximal_comap_nnrealToRealHom {M : Ideal C(X, ℝ)} (hM : M.IsMaximal) :
    (M.comap ContinuousMap.nnrealToRealHom).IsMaximal :=
  ContinuousMap.isMaximal_comap_nnrealToRealHom hM

/-- Every maximal ideal $N$ of $C(X, \mathbb{R}_{\ge 0})$ is the contraction of a unique maximal
ideal $M$ of $C(X, \mathbb{R})$ along `nnrealToRealHom`. -/
theorem existsUnique_isMaximal_comap_nnreal {N : Ideal C(X, ℝ≥0)} (hN : N.IsMaximal) :
    ∃! M : Ideal C(X, ℝ), M.IsMaximal ∧ M.comap ContinuousMap.nnrealToRealHom = N :=
  ContinuousMap.existsUnique_isMaximal_comap_nnrealToRealHom hN

/-- The maximal ideals of $C(X, \mathbb{R}_{\ge 0})$ are precisely the contractions
`M.comap ContinuousMap.nnrealToRealHom` of maximal ideals $M$ of $C(X, \mathbb{R})$. -/
theorem isMaximal_nnreal_iff_exists_comap {N : Ideal C(X, ℝ≥0)} :
    N.IsMaximal ↔ ∃ M : Ideal C(X, ℝ), M.IsMaximal ∧ M.comap ContinuousMap.nnrealToRealHom = N :=
  ⟨fun hN ↦ let ⟨M, hM, _⟩ := existsUnique_isMaximal_comap_nnreal hN; ⟨M, hM⟩,
    fun ⟨_, hM, hMN⟩ ↦ hMN ▸ isMaximal_comap_nnrealToRealHom hM⟩

/-- Every maximal ideal of $C(X, \mathbb{R}_{\ge 0})$ equals `stoneCechNonnegMaximalIdeal p` for
a unique $p \in \beta X$. -/
theorem existsUnique_stoneCechNonnegMaximalIdeal_of_isMaximal {N : Ideal C(X, ℝ≥0)}
    (hN : N.IsMaximal) : ∃! p : StoneCech X, N = ContinuousMap.stoneCechNonnegMaximalIdeal p :=
  ContinuousMap.existsUnique_eq_stoneCechNonnegMaximalIdeal hN

/-- The maximal ideals of $C(X, \mathbb{R}_{\ge 0})$ coincide with the Stone--Čech ideals
`ContinuousMap.stoneCechNonnegMaximalIdeal p` for $p \in \beta X$. -/
theorem isMaximal_iff_exists_stoneCechNonnegMaximalIdeal {N : Ideal C(X, ℝ≥0)} :
    N.IsMaximal ↔ ∃ p : StoneCech X, N = ContinuousMap.stoneCechNonnegMaximalIdeal p :=
  ⟨fun hN ↦ let ⟨p, hp, _⟩ := existsUnique_stoneCechNonnegMaximalIdeal_of_isMaximal hN; ⟨p, hp⟩,
    fun ⟨p, hp⟩ ↦ hp ▸ ContinuousMap.isMaximal_stoneCechNonnegMaximalIdeal p⟩

/-- Every prime ideal of $C(X, \mathbb{R}_{\ge 0})$ is contained in a unique maximal ideal of
$C(X, \mathbb{R}_{\ge 0})$. -/
theorem existsUnique_isMaximal_ge_of_isPrime_nnreal {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    ∃! N : Ideal C(X, ℝ≥0), N.IsMaximal ∧ Q ≤ N :=
  ContinuousMap.existsUnique_isMaximal_ge_of_isPrime_nnreal hQ

/-- Realcompact spaces $X$ and $Y$ are homeomorphic if and only if $C(X, \mathbb{R}_{\ge 0})$ and
$C(Y, \mathbb{R}_{\ge 0})$ are isomorphic as semirings. -/
theorem nonempty_homeomorph_iff_nonempty_nnrealRingEquiv {Y : Type v} [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (X ≃ₜ Y) ↔ Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :=
  ContinuousMap.nonempty_homeomorph_iff_nonempty_nnrealRingEquiv hX hY

end Preliminaries

/-! ### Section 3: Units, graph identification, and basic invariants of $\Gamma(C_+(X))$ -/

section GraphBasics

variable {X : Type*} [TopologicalSpace X]

/-- An element $f \in C(X, \mathbb{R}_{\ge 0})$ is a unit if and only if it vanishes nowhere on
$X$. -/
theorem isUnit_nnreal_iff_forall_ne_zero (f : C(X, ℝ≥0)) : IsUnit f ↔ ∀ x : X, f x ≠ 0 :=
  ContinuousMap.isUnit_nnreal_iff_forall_ne_zero f

/-- An element $f \in C(X, \mathbb{R}_{\ge 0})$ is a nonunit if and only if its zero set is
nonempty. -/
theorem not_isUnit_nnreal_iff_nnrealZeroSet_nonempty (f : C(X, ℝ≥0)) :
    ¬ IsUnit f ↔ f.nnrealZeroSet.Nonempty := by
  rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty, Set.nonempty_iff_ne_empty]

variable (X) in
/-- The zero vertex $0$ in the nonnegative zero-set intersection graph $\Gamma(C_+(X))$ when $X$
is nonempty. -/
@[expose] def nnrealZeroSetGraphZero [Nonempty X] : {f : C(X, ℝ≥0) // ¬ IsUnit f} :=
  ⟨0, ContinuousMap.not_isUnit_zero_nnreal_of_nonempty⟩

/-- Definitional unfolding of `nnrealZeroSetGraphZero`. -/
lemma nnrealZeroSetGraphZero_def [Nonempty X] :
    nnrealZeroSetGraphZero X = ⟨0, ContinuousMap.not_isUnit_zero_nnreal_of_nonempty⟩ :=
  rfl

/-- The underlying function of `nnrealZeroSetGraphZero X` is `0`. -/
@[simp, grind =]
theorem val_nnrealZeroSetGraphZero [Nonempty X] : (nnrealZeroSetGraphZero X).1 = 0 :=
  rfl

/-- The nonunit vertex type of $C(X, \mathbb{R}_{\ge 0})$ is empty if and only if $X$ is empty. -/
theorem isEmpty_nonunit_nnreal_iff : IsEmpty {f : C(X, ℝ≥0) // ¬ IsUnit f} ↔ IsEmpty X := by
  refine ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ h.false (nnrealZeroSetGraphZero X),
    fun _ ↦ ⟨fun u ↦ ?_⟩⟩
  exact u.2 ((ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty u.1).mpr
    (Set.eq_empty_of_isEmpty _))

/-- The nonunit vertex type of $C(X, \mathbb{R}_{\ge 0})$ is nonempty if and only if $X$ is
nonempty. -/
theorem nonempty_nonunit_nnreal_iff : Nonempty {f : C(X, ℝ≥0) // ¬ IsUnit f} ↔ Nonempty X := by
  rw [← not_isEmpty_iff, ← not_isEmpty_iff, isEmpty_nonunit_nnreal_iff]

/-- If $X$ is a subsingleton space, then $\{f \in C(X, \mathbb{R}_{\ge 0}) \mid \neg
\mathrm{IsUnit}(f)\}$ is a subsingleton. -/
theorem subsingleton_nonunit_nnreal_of_subsingleton [Subsingleton X] :
    Subsingleton {f : C(X, ℝ≥0) // ¬ IsUnit f} := by
  refine ⟨fun u v ↦ Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  obtain ⟨xu, hxu⟩ := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty u.1).mp u.2
  obtain ⟨xv, hxv⟩ := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty v.1).mp v.2
  rw [Subsingleton.elim x xu, ContinuousMap.mem_nnrealZeroSet_iff.mp hxu,
    Subsingleton.elim xu xv, ContinuousMap.mem_nnrealZeroSet_iff.mp hxv]

/-- In a Tychonoff ($T_{3\frac{1}{2}}$) space, $\{f \in C(X, \mathbb{R}_{\ge 0}) \mid \neg
\mathrm{IsUnit}(f)\}$ is nontrivial if and only if $X$ is nontrivial. -/
theorem nontrivial_nonunit_nnreal_iff [T35Space X] :
    Nontrivial {f : C(X, ℝ≥0) // ¬ IsUnit f} ↔ Nontrivial X := by
  refine ⟨fun h ↦ not_subsingleton_iff_nontrivial.mp fun _ ↦
    not_nontrivial_iff_subsingleton.mpr subsingleton_nonunit_nnreal_of_subsingleton h, fun _ ↦ ?_⟩
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  obtain ⟨φ, hφc, hφ1, hφ2⟩ :=
    CompletelyRegularSpace.completely_regular x₁ {x₂} isClosed_singleton
      (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem))
  let f : C(X, ℝ≥0) :=
    ⟨fun x ↦ ⟨(φ x : ℝ), (φ x).2.1⟩,
      continuous_induced_rng.mpr (show Continuous fun x ↦ (φ x : ℝ) from
        continuous_subtype_val.comp hφc)⟩
  have hf1 : f x₁ = 0 :=
    NNReal.coe_injective (congrArg (fun t : unitInterval ↦ (t : ℝ)) hφ1)
  have hf2 : f x₂ = 1 :=
    NNReal.coe_injective (congrArg (fun t : unitInterval ↦ (t : ℝ)) (hφ2 (Set.mem_singleton x₂)))
  have hf_nu : ¬ IsUnit f :=
    (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty f).mpr ⟨x₁, hf1⟩
  have hne0 : (⟨f, hf_nu⟩ : {g : C(X, ℝ≥0) // ¬ IsUnit g}) ≠ nnrealZeroSetGraphZero X :=
    fun heq ↦ by
      have := DFunLike.congr_fun (congrArg Subtype.val heq) x₂
      rw [hf2, val_nnrealZeroSetGraphZero, ContinuousMap.zero_apply] at this
      exact one_ne_zero this
  exact ⟨⟨⟨f, hf_nu⟩, nnrealZeroSetGraphZero X, hne0⟩⟩

/-- The image of `ContinuousMap.nnrealToRealGraphEmb X` in $\Gamma(C(X))$ is precisely the set of
nonunit vertices lying in `ContinuousMap.nonnegSubsemiring X`. -/
theorem range_nnrealToRealGraphEmb :
    Set.range (ContinuousMap.nnrealToRealGraphEmb X) =
      {u : {f : C(X, ℝ) // ¬ IsUnit f} | u.1 ∈ ContinuousMap.nonnegSubsemiring X} := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨v, rfl⟩ x
    exact (v.1 x).2
  · obtain ⟨a, ha⟩ := (mem_nonnegSubsemiring_iff_exists_nnrealToRealHom u.1).mp hu
    have ha_nu : ¬ IsUnit a := fun hunit ↦
      u.2 (ha ▸ (ContinuousMap.isUnit_nnrealToRealHom_iff a).mpr hunit)
    refine ⟨⟨a, ha_nu⟩, Subtype.ext ?_⟩
    simpa using ha

/-- At the level of underlying continuous functions, `ContinuousMap.nnrealToRealGraphEmb X`
identifies the vertices of $\Gamma(C_+(X))$ with $\mathcal{N}(X) \cap C_+(X)$. -/
theorem range_val_nnrealToRealGraphEmb :
    Set.range (fun u : {f : C(X, ℝ≥0) // ¬ IsUnit f} ↦
      (ContinuousMap.nnrealToRealGraphEmb X u).1) =
      {f : C(X, ℝ) | ¬ IsUnit f} ∩ (ContinuousMap.nonnegSubsemiring X : Set C(X, ℝ)) := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(ContinuousMap.nnrealToRealGraphEmb X u).2, fun x ↦ (u.1 x).2⟩
  · rintro ⟨hf_nu, hf_nonneg⟩
    obtain ⟨a, ha⟩ := (mem_nonnegSubsemiring_iff_exists_nnrealToRealHom f).mp hf_nonneg
    have ha_nu : ¬ IsUnit a := fun hu ↦
      hf_nu (ha ▸ (ContinuousMap.isUnit_nnrealToRealHom_iff a).mpr hu)
    exact ⟨⟨a, ha_nu⟩, ha⟩

/-- The graph $\Gamma(C_+(X))$ equals the induced subgraph of $\Gamma(C(X))$ pulled back along
`ContinuousMap.nnrealToRealGraphEmb X`. -/
theorem nnrealZeroSetGraph_eq_comap :
    ContinuousMap.nnrealZeroSetGraph X =
      (ContinuousMap.zeroSetGraph X).comap (ContinuousMap.nnrealToRealGraphEmb X) := by
  ext u v
  exact (ContinuousMap.nnrealToRealGraphEmb X).map_rel_iff.symm

end GraphBasics

section GraphInvariants

variable {X : Type*} [TopologicalSpace X]

/-- Every vertex of $\Gamma(C_+(X))$ has extended distance at most $1$ from $0$. -/
theorem nnrealZeroSetGraph_edist_zero_le_one [Nonempty X]
    (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealZeroSetGraph X).edist (nnrealZeroSetGraphZero X) u ≤ 1 := by
  by_cases hu : u = nnrealZeroSetGraphZero X
  · subst hu; simp
  · refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
    refine ⟨Ne.symm hu, ?_⟩
    have h0 : (nnrealZeroSetGraphZero X).1.nnrealZeroSet = Set.univ := by ext x; simp
    rw [h0, Set.univ_inter]
    exact (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty u.1).mp u.2

/-- Every pair of vertices in $\Gamma(C_+(X))$ has extended distance at most $2$. -/
theorem nnrealZeroSetGraph_edist_le_two [Nonempty X]
    (u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealZeroSetGraph X).edist u v ≤ 2 := by
  calc
    (ContinuousMap.nnrealZeroSetGraph X).edist u v
      ≤ (ContinuousMap.nnrealZeroSetGraph X).edist u (nnrealZeroSetGraphZero X) +
          (ContinuousMap.nnrealZeroSetGraph X).edist (nnrealZeroSetGraphZero X) v :=
        SimpleGraph.edist_triangle
    _ = (ContinuousMap.nnrealZeroSetGraph X).edist (nnrealZeroSetGraphZero X) u +
          (ContinuousMap.nnrealZeroSetGraph X).edist (nnrealZeroSetGraphZero X) v := by
        rw [SimpleGraph.edist_comm]
    _ ≤ 1 + 1 :=
        add_le_add (nnrealZeroSetGraph_edist_zero_le_one u) (nnrealZeroSetGraph_edist_zero_le_one v)
    _ = 2 := by norm_num

/-- For any nonempty topological space $X$, the graph $\Gamma(C_+(X))$ is connected. -/
theorem nnrealZeroSetGraph_connected [Nonempty X] :
    (ContinuousMap.nnrealZeroSetGraph X).Connected := by
  have : Nonempty {f : C(X, ℝ≥0) // ¬ IsUnit f} := ⟨nnrealZeroSetGraphZero X⟩
  exact ⟨fun u v ↦ SimpleGraph.edist_ne_top_iff_reachable.mp
    ((nnrealZeroSetGraph_edist_le_two u v).trans_lt (ENat.natCast_lt_top 2)).ne⟩

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, every vertex of $\Gamma(C_+(X))$
lies on a $3$-cycle (`SimpleGraph.IsTriangulated`). -/
theorem nnrealZeroSetGraph_isTriangulated [T35Space X] [Nontrivial X] :
    (ContinuousMap.nnrealZeroSetGraph X).IsTriangulated := by
  rw [SimpleGraph.isTriangulated_iff_exists_adj_adj]
  intro u
  by_cases hu0 : u = nnrealZeroSetGraphZero X
  · subst hu0
    obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
    obtain ⟨φ, hφc, hφ1, hφ2⟩ :=
      CompletelyRegularSpace.completely_regular x₁ {x₂} isClosed_singleton
        (fun h ↦ hne (Set.mem_singleton_iff.mp h))
    let f : C(X, ℝ≥0) :=
      ⟨fun x ↦ ⟨(φ x : ℝ), (φ x).2.1⟩,
        continuous_induced_rng.mpr (show Continuous fun x ↦ (φ x : ℝ) from
          continuous_subtype_val.comp hφc)⟩
    have hf1 : f x₁ = 0 :=
      NNReal.coe_injective (congrArg (fun t : unitInterval ↦ (t : ℝ)) hφ1)
    have hf2 : f x₂ = 1 :=
      NNReal.coe_injective (congrArg (fun t : unitInterval ↦ (t : ℝ)) (hφ2 (Set.mem_singleton x₂)))
    have hf_nu : ¬ IsUnit f := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty f).mpr ⟨x₁, hf1⟩
    have h2f_nu : ¬ IsUnit (2 * f) :=
      (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty (2 * f)).mpr ⟨x₁, by simp [hf1]⟩
    let v : {g : C(X, ℝ≥0) // ¬ IsUnit g} := ⟨f, hf_nu⟩
    let w : {g : C(X, ℝ≥0) // ¬ IsUnit g} := ⟨2 * f, h2f_nu⟩
    have huv : nnrealZeroSetGraphZero X ≠ v := fun h ↦ by
      have hval := congrArg (fun z : {g : C(X, ℝ≥0) // ¬ IsUnit g} ↦ z.1 x₂) h
      change (0 : ℝ≥0) = f x₂ at hval
      rw [hf2] at hval
      exact zero_ne_one hval
    have hvw : v ≠ w := fun h ↦ by
      have hval := congrArg (fun z : {g : C(X, ℝ≥0) // ¬ IsUnit g} ↦ (z.1 x₂ : ℝ)) h
      change (f x₂ : ℝ) = 2 * (f x₂ : ℝ) at hval
      rw [hf2, NNReal.coe_one] at hval
      norm_num at hval
    have hwu : w ≠ nnrealZeroSetGraphZero X := fun h ↦ by
      have hval := congrArg (fun z : {g : C(X, ℝ≥0) // ¬ IsUnit g} ↦ (z.1 x₂ : ℝ)) h
      change 2 * (f x₂ : ℝ) = 0 at hval
      rw [hf2, NNReal.coe_one] at hval
      norm_num at hval
    refine ⟨v, w, ⟨huv, ⟨x₁, by simp [v, hf1]⟩⟩,
      ⟨hvw, ⟨x₁, by simp [v, w, hf1]⟩⟩,
      ⟨hwu, ⟨x₁, by simp [w, hf1]⟩⟩⟩
  · have hu_ne0 : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    obtain ⟨x₀, hx₀⟩ := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty u.1).mp u.2
    have hx₁_ex : ∃ x₁ : X, u.1 x₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hu_ne0 (ContinuousMap.ext h)
    obtain ⟨x₁, hx₁⟩ := hx₁_ex
    have hx₀_eq : u.1 x₀ = 0 := hx₀
    have h2u_nu : ¬ IsUnit (2 * u.1) :=
      (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty (2 * u.1)).mpr ⟨x₀, by simp [hx₀_eq]⟩
    let v : {g : C(X, ℝ≥0) // ¬ IsUnit g} := nnrealZeroSetGraphZero X
    let w : {g : C(X, ℝ≥0) // ¬ IsUnit g} := ⟨2 * u.1, h2u_nu⟩
    have hvw : v ≠ w := fun h ↦ by
      have hval := congrArg (fun z : {g : C(X, ℝ≥0) // ¬ IsUnit g} ↦ (z.1 x₁ : ℝ)) h
      change (0 : ℝ) = 2 * (u.1 x₁ : ℝ) at hval
      have hpos : 0 < (u.1 x₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx₁)
      linarith
    have hwu : w ≠ u := fun h ↦ by
      have hval := congrArg (fun z : {g : C(X, ℝ≥0) // ¬ IsUnit g} ↦ (z.1 x₁ : ℝ)) h
      change 2 * (u.1 x₁ : ℝ) = (u.1 x₁ : ℝ) at hval
      have hpos : 0 < (u.1 x₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx₁)
      linarith
    refine ⟨v, w, ⟨hu0, ⟨x₀, by simp [v, hx₀_eq]⟩⟩,
      ⟨hvw, ⟨x₀, by simp [v, w, hx₀_eq]⟩⟩,
      ⟨hwu, ⟨x₀, by simp [w, hx₀_eq]⟩⟩⟩

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the extended diameter of
$\Gamma(C_+(X))$ equals $2$. -/
theorem nnrealZeroSetGraph_ediam [T35Space X] [Nontrivial X] :
    (ContinuousMap.nnrealZeroSetGraph X).ediam = 2 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le nnrealZeroSetGraph_edist_le_two) ?_
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  obtain ⟨φ, hφc, hφ1, hφ2⟩ :=
    CompletelyRegularSpace.completely_regular x₁ {x₂} isClosed_singleton
      (fun h ↦ hne (Set.mem_singleton_iff.mp h))
  let f : C(X, ℝ≥0) :=
    ⟨fun x ↦ ⟨(φ x : ℝ), (φ x).2.1⟩,
      continuous_induced_rng.mpr (show Continuous fun x ↦ (φ x : ℝ) from
        continuous_subtype_val.comp hφc)⟩
  let g : C(X, ℝ≥0) :=
    ⟨fun x ↦ ⟨1 - (φ x : ℝ), sub_nonneg.mpr (φ x).2.2⟩,
      continuous_induced_rng.mpr (show Continuous fun x ↦ 1 - (φ x : ℝ) from
        continuous_const.sub (continuous_subtype_val.comp hφc))⟩
  have hf1 : f x₁ = 0 :=
    NNReal.coe_injective (congrArg (fun t : unitInterval ↦ (t : ℝ)) hφ1)
  have hf2 : f x₂ = 1 :=
    NNReal.coe_injective (congrArg (fun t : unitInterval ↦ (t : ℝ)) (hφ2 (Set.mem_singleton x₂)))
  have hg1 : g x₁ = 1 := NNReal.coe_injective <| by
    change 1 - (φ x₁ : ℝ) = 1
    rw [congrArg (fun t : unitInterval ↦ (t : ℝ)) hφ1]
    norm_num
  have hg2 : g x₂ = 0 := NNReal.coe_injective <| by
    change 1 - (φ x₂ : ℝ) = 0
    rw [congrArg (fun t : unitInterval ↦ (t : ℝ)) (hφ2 (Set.mem_singleton x₂))]
    norm_num
  have hf_nu : ¬ IsUnit f := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty f).mpr ⟨x₁, hf1⟩
  have hg_nu : ¬ IsUnit g := (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty g).mpr ⟨x₂, hg2⟩
  let u : {h : C(X, ℝ≥0) // ¬ IsUnit h} := ⟨f, hf_nu⟩
  let v : {h : C(X, ℝ≥0) // ¬ IsUnit h} := ⟨g, hg_nu⟩
  have huv_ne : u ≠ v := fun h ↦ by
    have := congrArg (fun z : {h : C(X, ℝ≥0) // ¬ IsUnit h} ↦ z.1 x₁) h
    change f x₁ = g x₁ at this
    rw [hf1, hg1] at this
    exact zero_ne_one this
  have huv_nadj : ¬ (ContinuousMap.nnrealZeroSetGraph X).Adj u v := fun h ↦ by
    obtain ⟨x, hx1, hx2⟩ := h.2
    have hfx : (f x : ℝ) = 0 := NNReal.coe_eq_zero.mpr hx1
    have hgx : (g x : ℝ) = 0 := NNReal.coe_eq_zero.mpr hx2
    change (φ x : ℝ) = 0 at hfx
    change 1 - (φ x : ℝ) = 0 at hgx
    linarith
  have h2 : (2 : ℕ∞) ≤ (ContinuousMap.nnrealZeroSetGraph X).edist u v := by
    by_contra hlt
    rw [not_le] at hlt
    have hle1 : (ContinuousMap.nnrealZeroSetGraph X).edist u v ≤ 1 := Order.le_of_lt_succ hlt
    rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact huv_nadj hadj
    · exact huv_ne heq
  exact h2.trans SimpleGraph.edist_le_ediam

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the diameter of $\Gamma(C_+(X))$
equals $2$. -/
theorem nnrealZeroSetGraph_diam [T35Space X] [Nontrivial X] :
    (ContinuousMap.nnrealZeroSetGraph X).diam = 2 := by
  simp [SimpleGraph.diam, nnrealZeroSetGraph_ediam]

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the extended girth of
$\Gamma(C_+(X))$ equals $3$. -/
theorem nnrealZeroSetGraph_egirth [T35Space X] [Nontrivial X] :
    (ContinuousMap.nnrealZeroSetGraph X).egirth = 3 := by
  refine le_antisymm ?_ SimpleGraph.three_le_egirth
  obtain ⟨w, hw, hlen⟩ := nnrealZeroSetGraph_isTriangulated (nnrealZeroSetGraphZero X)
  simpa [hlen] using hw.egirth_le_length

/-- For any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the girth of $\Gamma(C_+(X))$
equals $3$. -/
theorem nnrealZeroSetGraph_girth [T35Space X] [Nontrivial X] :
    (ContinuousMap.nnrealZeroSetGraph X).girth = 3 := by
  simp [SimpleGraph.girth, nnrealZeroSetGraph_egirth]

end GraphInvariants

/-! ### Section 3.1: Maximal cliques in $\Gamma(C_+(X))$ -/

section MaximalCliques

variable {X : Type*} [TopologicalSpace X]

/-- Every element of a proper ideal $I \neq \top$ of $C(X, \mathbb{R}_{\ge 0})$ is a nonunit. -/
theorem mem_nnrealIdeal_not_isUnit {I : Ideal C(X, ℝ≥0)} (hI : I ≠ ⊤) {f : C(X, ℝ≥0)}
    (hf : f ∈ I) : ¬ IsUnit f :=
  fun hunit ↦ hI (I.eq_top_of_isUnit_mem hf hunit)

/-- The set of nonunit vertices of $\Gamma(C_+(X))$ belonging to a proper ideal $I$ of
$C(X, \mathbb{R}_{\ge 0})$. -/
@[expose] def nnrealIdealVertices (I : Ideal C(X, ℝ≥0)) (_hI : I ≠ ⊤) :
    Set {f : C(X, ℝ≥0) // ¬ IsUnit f} :=
  {u | u.1 ∈ I}

/-- Definitional unfolding of `nnrealIdealVertices`. -/
lemma nnrealIdealVertices_def (I : Ideal C(X, ℝ≥0)) (hI : I ≠ ⊤) :
    nnrealIdealVertices I hI = {u : {f : C(X, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ I} :=
  rfl

/-- Membership characterization for `nnrealIdealVertices`. -/
@[simp, grind =]
theorem mem_nnrealIdealVertices_iff (I : Ideal C(X, ℝ≥0)) (hI : I ≠ ⊤)
    {u : {f : C(X, ℝ≥0) // ¬ IsUnit f}} :
    u ∈ nnrealIdealVertices I hI ↔ u.1 ∈ I :=
  Iff.rfl

/-- Every proper ideal $I \neq \top$ of $C(X, \mathbb{R}_{\ge 0})$ induces a clique in
$\Gamma(C_+(X))$. -/
theorem isClique_nnrealIdealVertices (I : Ideal C(X, ℝ≥0)) (hI : I ≠ ⊤) :
    (ContinuousMap.nnrealZeroSetGraph X).IsClique (nnrealIdealVertices I hI) := by
  intro u hu v hv huv
  refine ⟨huv, ?_⟩
  have hmem : u.1 + v.1 ∈ I := I.add_mem hu hv
  have hnu : ¬ IsUnit (u.1 + v.1) := mem_nnrealIdeal_not_isUnit hI hmem
  rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty, ContinuousMap.nnrealZeroSet_add]
    at hnu
  exact Set.nonempty_iff_ne_empty.mpr hnu

/-- Properness ($I \neq \top$) is necessary for an ideal to form a clique in $\Gamma(C_+(X))$: for
any nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, `Set.univ` (the nonunit part of $\top$) is
not a clique. -/
theorem not_isClique_univ_nnrealZeroSetGraph [T35Space X] [Nontrivial X] :
    ¬ (ContinuousMap.nnrealZeroSetGraph X).IsClique Set.univ := by
  intro hcl
  have hle : (ContinuousMap.nnrealZeroSetGraph X).ediam ≤ 1 := by
    refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (hcl trivial trivial huv)).le
  rw [nnrealZeroSetGraph_ediam] at hle
  exact absurd hle (by decide)

/-- If $A$ is a clique in $\Gamma(C(X))$, then its preimage in $\Gamma(C_+(X))$ under
`ContinuousMap.nnrealToRealGraphEmb X` is a clique in $\Gamma(C_+(X))$. -/
theorem isClique_preimage_nnrealToRealGraphEmb {A : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hA : (ContinuousMap.zeroSetGraph X).IsClique A) :
    (ContinuousMap.nnrealZeroSetGraph X).IsClique (ContinuousMap.nnrealToRealGraphEmb X ⁻¹' A) :=
  fun _ hu _ hv huv ↦ (ContinuousMap.nnrealToRealGraphEmb X).map_rel_iff.mp
    (hA hu hv ((ContinuousMap.nnrealToRealGraphEmb X).injective.ne huv))

/-- If $A$ is a clique in $\Gamma(C_+(X))$, then its image in $\Gamma(C(X))$ under
`ContinuousMap.nnrealToRealGraphEmb X` is a clique in $\Gamma(C(X))$. -/
theorem isClique_image_nnrealToRealGraphEmb {A : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hA : (ContinuousMap.nnrealZeroSetGraph X).IsClique A) :
    (ContinuousMap.zeroSetGraph X).IsClique (ContinuousMap.nnrealToRealGraphEmb X '' A) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  exact (ContinuousMap.nnrealToRealGraphEmb X).map_rel_iff.mpr
    (hA hu hv (ne_of_apply_ne (ContinuousMap.nnrealToRealGraphEmb X) huv))

/-- Every maximal clique in $\Gamma(C_+(X))$ on a nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space
contains a nonzero vertex. -/
theorem exists_ne_zero_mem_of_maximal_isClique_nnreal [T35Space X] [Nontrivial X]
    {M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M) :
    ∃ u ∈ M, u ≠ nnrealZeroSetGraphZero X := by
  by_contra h
  push Not at h
  have : Nontrivial {f : C(X, ℝ≥0) // ¬ IsUnit f} := nontrivial_nonunit_nnreal_iff.mpr inferInstance
  obtain ⟨v, hvn0⟩ := exists_ne (nnrealZeroSetGraphZero X)
  have hclique : (ContinuousMap.nnrealZeroSetGraph X).IsClique (insert v M) := by
    refine hM.1.insert fun w hw hvw ↦ ⟨hvw, ?_⟩
    rw [h w hw, val_nnrealZeroSetGraphZero]
    have h0z : (0 : C(X, ℝ≥0)).nnrealZeroSet = Set.univ := by ext x; simp
    rw [h0z, Set.inter_univ]
    exact (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty v.1).mp v.2
  exact hvn0 (h v (hM.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _)))

/-- On a nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space $X$, the image of a maximal clique of
$\Gamma(C_+(X))$ in $\Gamma(C(X))$ is never a maximal clique in $\Gamma(C(X))$. -/
theorem not_maximal_isClique_image_of_maximal_nnreal [T35Space X] [Nontrivial X]
    {M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M) :
    ¬ Maximal (ContinuousMap.zeroSetGraph X).IsClique
      (ContinuousMap.nnrealToRealGraphEmb X '' M) := by
  intro hmax
  obtain ⟨u, huM, hu0⟩ := exists_ne_zero_mem_of_maximal_isClique_nnreal hM
  have hu_ne0 : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have hx₀_ex : ∃ x₀ : X, u.1 x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hu_ne0 (ContinuousMap.ext h)
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  let negFun : C(X, ℝ) := -(ContinuousMap.nnrealToRealHom u.1)
  have hneg_zero : negFun.zeroSet = u.1.nnrealZeroSet := by
    ext x
    simp [negFun, NNReal.coe_eq_zero]
  have hneg_nu : ¬ IsUnit negFun := by
    rw [ContinuousMap.isUnit_iff_zeroSet_eq_empty, hneg_zero,
      ← ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty]
    exact u.2
  let negU : {f : C(X, ℝ) // ¬ IsUnit f} := ⟨negFun, hneg_nu⟩
  have hneg_not_mem : negU ∉ ContinuousMap.nnrealToRealGraphEmb X '' M := by
    rintro ⟨w, _, hw⟩
    have hval := congrArg (fun z : {f : C(X, ℝ) // ¬ IsUnit f} ↦ z.1 x₀) hw
    simp only [ContinuousMap.nnrealToRealGraphEmb_apply, ContinuousMap.nnrealToRealHom_apply,
      negU, negFun, ContinuousMap.neg_apply] at hval
    have hpos : 0 < (u.1 x₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx₀)
    linarith [NNReal.coe_nonneg (w.1 x₀)]
  have hclique : (ContinuousMap.zeroSetGraph X).IsClique
      (insert negU (ContinuousMap.nnrealToRealGraphEmb X '' M)) := by
    refine (isClique_image_nnrealToRealGraphEmb hM.1).insert ?_
    rintro _ ⟨w, hwM, rfl⟩ hne
    refine ⟨hne, ?_⟩
    rw [show negU.1.zeroSet = u.1.nnrealZeroSet from hneg_zero,
      ContinuousMap.nnrealToRealGraphEmb_apply, ContinuousMap.zeroSet_nnrealToRealHom]
    by_cases hwu : w = u
    · subst hwu
      rw [Set.inter_self]
      exact (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty w.1).mp w.2
    · exact (hM.1 huM hwM (Ne.symm hwu)).2
  exact hneg_not_mem (hmax.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _))

private def nnrealSqVertex (h : {f : C(X, ℝ) // ¬ IsUnit f}) :
    {f : C(X, ℝ≥0) // ¬ IsUnit f} :=
  ⟨h.1.absToNNReal ^ 2, by
    rw [← ContinuousMap.isUnit_nnrealToRealHom_iff, map_pow,
      ContinuousMap.isUnit_iff_zeroSet_eq_empty]
    have hz : (ContinuousMap.nnrealToRealHom h.1.absToNNReal ^ 2).zeroSet = h.1.zeroSet := by
      rw [ContinuousMap.nnrealToRealHom_absToNNReal_sq]
      ext x
      simp
    rw [hz, ← ContinuousMap.isUnit_iff_zeroSet_eq_empty]
    exact h.2⟩

private lemma zeroSet_nnrealToRealGraphEmb_nnrealSqVertex (h : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealToRealGraphEmb X (nnrealSqVertex h)).1.zeroSet = h.1.zeroSet := by
  change (ContinuousMap.nnrealToRealHom (h.1.absToNNReal ^ 2)).zeroSet = h.1.zeroSet
  rw [map_pow, ContinuousMap.nnrealToRealHom_absToNNReal_sq]
  ext x
  simp

/-- If $M$ is a maximal clique in $\Gamma(C(X))$, then its preimage in $\Gamma(C_+(X))$ under
`ContinuousMap.nnrealToRealGraphEmb X` is a maximal clique in $\Gamma(C_+(X))$. -/
theorem maximal_isClique_preimage_nnrealToRealGraphEmb
    {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.zeroSetGraph X).IsClique M) :
    Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique
      (ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M) := by
  refine ⟨isClique_preimage_nnrealToRealGraphEmb hM.1, fun T hT hsub u huT ↦ ?_⟩
  change ContinuousMap.nnrealToRealGraphEmb X u ∈ M
  have hclique : (ContinuousMap.zeroSetGraph X).IsClique
      (insert (ContinuousMap.nnrealToRealGraphEmb X u) M) := by
    refine hM.1.insert fun h hhM hne ↦ ⟨hne, ?_⟩
    let g : {f : C(X, ℝ≥0) // ¬ IsUnit f} := nnrealSqVertex h
    have hg_zero : (ContinuousMap.nnrealToRealGraphEmb X g).1.zeroSet = h.1.zeroSet :=
      zeroSet_nnrealToRealGraphEmb_nnrealSqVertex h
    have hgM : ContinuousMap.nnrealToRealGraphEmb X g ∈ M :=
      ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM hhM hg_zero.symm.subset
    have hgT : g ∈ T := hsub hgM
    rw [← hg_zero]
    by_cases hgu : g = u
    · subst hgu
      rw [Set.inter_self]
      rw [ContinuousMap.nnrealToRealGraphEmb_apply, ContinuousMap.zeroSet_nnrealToRealHom]
      exact (not_isUnit_nnreal_iff_nnrealZeroSet_nonempty g.1).mp g.2
    · have hadj := (ContinuousMap.nnrealToRealGraphEmb X).map_rel_iff.mpr (hT huT hgT (Ne.symm hgu))
      exact hadj.2
  exact hM.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _)

private lemma exists_maximal_isClique_superset {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hA : G.IsClique A) : ∃ M : Set V, Maximal G.IsClique M ∧ A ⊆ M := by
  obtain ⟨M, hAM, hM⟩ :=
    zorn_subset_nonempty {C : Set V | G.IsClique C} (fun c hc_sub hc_chain _ ↦
      ⟨⋃₀ c, (SimpleGraph.isClique_sUnion hc_chain.directedOn).mpr hc_sub,
        fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩) A hA
  exact ⟨M, hM, hAM⟩

/-- Preimage under `ContinuousMap.nnrealToRealGraphEmb X` is injective on maximal cliques of
$\Gamma(C(X))$. -/
theorem preimage_nnrealToRealGraphEmb_injOn_maximal :
    Set.InjOn (fun M : Set {f : C(X, ℝ) // ¬ IsUnit f} ↦
        ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M)
      {M | Maximal (ContinuousMap.zeroSetGraph X).IsClique M} := by
  intro M₁ hM₁ M₂ hM₂ heq
  dsimp only at heq
  ext h
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · have hsq1 : ContinuousMap.nnrealToRealGraphEmb X (nnrealSqVertex h) ∈ M₁ :=
      ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM₁ hh
        (zeroSet_nnrealToRealGraphEmb_nnrealSqVertex h).symm.subset
    have hsq2 : ContinuousMap.nnrealToRealGraphEmb X (nnrealSqVertex h) ∈ M₂ := by
      have : nnrealSqVertex h ∈ ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M₁ := hsq1
      rwa [heq] at this
    exact ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM₂ hsq2
      (zeroSet_nnrealToRealGraphEmb_nnrealSqVertex h).subset
  · have hsq2 : ContinuousMap.nnrealToRealGraphEmb X (nnrealSqVertex h) ∈ M₂ :=
      ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM₂ hh
        (zeroSet_nnrealToRealGraphEmb_nnrealSqVertex h).symm.subset
    have hsq1 : ContinuousMap.nnrealToRealGraphEmb X (nnrealSqVertex h) ∈ M₁ := by
      have : nnrealSqVertex h ∈ ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M₂ := hsq2
      rwa [← heq] at this
    exact ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM₁ hsq1
      (zeroSet_nnrealToRealGraphEmb_nnrealSqVertex h).subset

/-- Every maximal clique $N$ in $\Gamma(C_+(X))$ equals the preimage
`ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M` of some maximal clique $M$ in $\Gamma(C(X))$. -/
theorem exists_maximal_isClique_real_eq_preimage_nnreal
    {N : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hN : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique N) :
    ∃ M : Set {f : C(X, ℝ) // ¬ IsUnit f},
      Maximal (ContinuousMap.zeroSetGraph X).IsClique M ∧
        N = ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M := by
  obtain ⟨M, hM, hsub⟩ :=
    exists_maximal_isClique_superset (isClique_image_nnrealToRealGraphEmb hN.1)
  have hN_sub : N ⊆ ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M :=
    fun u hu ↦ hsub ⟨u, hu, rfl⟩
  have hpre_clique : (ContinuousMap.nnrealZeroSetGraph X).IsClique
      (ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M) :=
    isClique_preimage_nnrealToRealGraphEmb hM.1
  exact ⟨M, hM, Set.Subset.antisymm hN_sub (hN.2 hpre_clique hN_sub)⟩

/-- Every maximal clique $N$ in $\Gamma(C_+(X))$ equals the preimage
`ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M` of a unique maximal clique $M$ in $\Gamma(C(X))$. -/
theorem existsUnique_maximal_isClique_real_eq_preimage_nnreal
    {N : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hN : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique N) :
    ∃! M : Set {f : C(X, ℝ) // ¬ IsUnit f},
      Maximal (ContinuousMap.zeroSetGraph X).IsClique M ∧
        N = ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M := by
  obtain ⟨M, hM, hNM⟩ := exists_maximal_isClique_real_eq_preimage_nnreal hN
  refine ⟨M, ⟨hM, hNM⟩, fun M' ⟨hM', hNM'⟩ ↦ ?_⟩
  exact preimage_nnrealToRealGraphEmb_injOn_maximal hM' hM (hNM'.symm.trans hNM)

/-- Every maximal ideal $N$ of $C(X, \mathbb{R}_{\ge 0})$ induces a maximal clique in
$\Gamma(C_+(X))$. -/
theorem maximal_isClique_nnrealIdealVertices_of_isMaximal {N : Ideal C(X, ℝ≥0)}
    (hN : N.IsMaximal) :
    Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique (nnrealIdealVertices N hN.ne_top) := by
  obtain ⟨M, ⟨hM, hMN⟩, _⟩ := existsUnique_isMaximal_comap_nnreal hN
  have hmax := maximal_isClique_preimage_nnrealToRealGraphEmb
    (ContinuousMap.maximal_isClique_realIdealVertices_of_isMaximal hM)
  have heq : ContinuousMap.nnrealToRealGraphEmb X ⁻¹'
      ContinuousMap.realIdealVertices M hM.ne_top = nnrealIdealVertices N hN.ne_top := by
    ext u
    simp [← hMN]
  rwa [heq] at hmax

section StoneCechNatExamples

/-- The set of nonunit vertices in $\Gamma(C_+(\beta\mathbb{N}))$ vanishing at both
`stoneCechUnit i` and `stoneCechUnit j`. -/
@[expose] def stoneCechNatVanishPair (i j : ℕ) :
    Set {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} :=
  {u | u.1 (stoneCechUnit i) = 0 ∧ u.1 (stoneCechUnit j) = 0}

/-- Definitional unfolding of `stoneCechNatVanishPair`. -/
lemma stoneCechNatVanishPair_def (i j : ℕ) :
    stoneCechNatVanishPair i j =
      {u : {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} |
        u.1 (stoneCechUnit i) = 0 ∧ u.1 (stoneCechUnit j) = 0} :=
  rfl

/-- Membership characterization for `stoneCechNatVanishPair`. -/
@[simp, grind =]
theorem mem_stoneCechNatVanishPair_iff (i j : ℕ)
    {u : {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f}} :
    u ∈ stoneCechNatVanishPair i j ↔ u.1 (stoneCechUnit i) = 0 ∧ u.1 (stoneCechUnit j) = 0 :=
  Iff.rfl

private def pairIndicator (i j : ℕ) : ℕ → unitInterval :=
  fun n ↦ if n = i ∨ n = j then 0 else 1

private noncomputable def stoneCechNatPairUnit (i j : ℕ) : StoneCech ℕ → unitInterval :=
  stoneCechExtend (continuous_of_discreteTopology : Continuous (pairIndicator i j))

/-- The clopen characteristic function on $\beta\mathbb{N}$ taking value $0$ on
$\{\eta(i), \eta(j)\}$ and $1$ elsewhere, constructed via `stoneCechExtend`. -/
noncomputable def stoneCechNatPairChar (i j : ℕ) : C(StoneCech ℕ, ℝ≥0) :=
  ⟨fun p ↦ ⟨(stoneCechNatPairUnit i j p).1, (stoneCechNatPairUnit i j p).2.1⟩,
    continuous_induced_rng.mpr (show Continuous fun p ↦ (stoneCechNatPairUnit i j p : ℝ) from
      continuous_subtype_val.comp (continuous_stoneCechExtend continuous_of_discreteTopology))⟩

/-- Evaluation of `stoneCechNatPairChar` on embedded points `stoneCechUnit n`. -/
@[simp, grind =]
theorem stoneCechNatPairChar_apply_stoneCechUnit (i j n : ℕ) :
    stoneCechNatPairChar i j (stoneCechUnit n) = if n = i ∨ n = j then 0 else 1 := by
  apply NNReal.coe_injective
  change (stoneCechNatPairUnit i j (stoneCechUnit n) : ℝ) =
    ((if n = i ∨ n = j then (0 : ℝ≥0) else 1 : ℝ≥0) : ℝ)
  rw [stoneCechNatPairUnit, stoneCechExtend_stoneCechUnit]
  dsimp only [pairIndicator]
  split_ifs <;> simp

private lemma stoneCechUnit_nat_injective :
    Function.Injective (stoneCechUnit : ℕ → StoneCech ℕ) := by
  intro i j hij
  have heq := eq_if_stoneCechUnit_eq
    (continuous_of_discreteTopology : Continuous (pairIndicator i i)) hij
  simp only [pairIndicator, true_or, ↓reduceIte] at heq
  split_ifs at heq with hj
  · exact hj.elim Eq.symm Eq.symm
  · exact False.elim (zero_ne_one (congrArg (fun t : unitInterval ↦ (t : ℝ)) heq))

/-- Outside $\{\eta(i), \eta(j)\}$, `stoneCechNatPairChar i j` evaluates to $1$. -/
theorem stoneCechNatPairChar_apply_of_notMem (i j : ℕ) {p : StoneCech ℕ}
    (hi : p ≠ stoneCechUnit i) (hj : p ≠ stoneCechUnit j) :
    stoneCechNatPairChar i j p = 1 := by
  let U : Set (StoneCech ℕ) := ({stoneCechUnit i, stoneCechUnit j} : Set (StoneCech ℕ))ᶜ
  have hU_open : IsOpen U := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hpU : p ∈ U := fun h ↦ by
    rcases h with rfl | rfl
    · exact hi rfl
    · exact hj rfl
  have hp_cl : p ∈ closure (U ∩ Set.range stoneCechUnit) :=
    denseRange_stoneCechUnit.open_subset_closure_inter hU_open hpU
  have hsub : closure (U ∩ Set.range stoneCechUnit) ⊆
      (stoneCechNatPairChar i j) ⁻¹' {1} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage (stoneCechNatPairChar i j).continuous)
    rintro _ ⟨hqU, ⟨n, rfl⟩⟩
    have hni : n ≠ i := fun h ↦ hqU (Or.inl (congrArg stoneCechUnit h))
    have hnj : n ≠ j := fun h ↦ hqU (Or.inr (congrArg stoneCechUnit h))
    change stoneCechNatPairChar i j (stoneCechUnit n) = 1
    rw [stoneCechNatPairChar_apply_stoneCechUnit]
    simp [hni, hnj]
  exact hsub hp_cl

/-- Exact zero-set characterization of `stoneCechNatPairChar i j`. -/
@[simp, grind =]
theorem nnrealZeroSet_stoneCechNatPairChar (i j : ℕ) :
    (stoneCechNatPairChar i j).nnrealZeroSet = {stoneCechUnit i, stoneCechUnit j} := by
  ext p
  simp only [ContinuousMap.mem_nnrealZeroSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    rw [stoneCechNatPairChar_apply_of_notMem i j hnot.1 hnot.2] at hp
    exact one_ne_zero hp
  · rcases hp with rfl | rfl
    · rw [stoneCechNatPairChar_apply_stoneCechUnit]
      simp
    · rw [stoneCechNatPairChar_apply_stoneCechUnit]
      simp

/-- Every function `stoneCechNatPairChar i j` is a nonunit in $C_+(\beta\mathbb{N})$. -/
theorem not_isUnit_stoneCechNatPairChar (i j : ℕ) :
    ¬ IsUnit (stoneCechNatPairChar i j) := by
  rw [not_isUnit_nnreal_iff_nnrealZeroSet_nonempty, nnrealZeroSet_stoneCechNatPairChar]
  exact ⟨stoneCechUnit i, Set.mem_insert _ _⟩

/-- The vertex in $\Gamma(C_+(\beta\mathbb{N}))$ represented by `stoneCechNatPairChar i j`. -/
@[expose] noncomputable def stoneCechNatPairCharVertex (i j : ℕ) :
    {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} :=
  ⟨stoneCechNatPairChar i j, not_isUnit_stoneCechNatPairChar i j⟩

/-- `stoneCechNatVanishPair i j` is a clique in $\Gamma(C_+(\beta\mathbb{N}))$. -/
theorem isClique_stoneCechNatVanishPair (i j : ℕ) :
    (ContinuousMap.nnrealZeroSetGraph (StoneCech ℕ)).IsClique (stoneCechNatVanishPair i j) :=
  fun _ hu _ hv huv ↦ ⟨huv, ⟨stoneCechUnit i, hu.1, hv.1⟩⟩

private theorem maximal_isClique_stoneCechNatTriple (i j k : ℕ) :
    Maximal (ContinuousMap.nnrealZeroSetGraph (StoneCech ℕ)).IsClique
      (stoneCechNatVanishPair i j ∪ stoneCechNatVanishPair j k ∪
        stoneCechNatVanishPair i k) := by
  refine ⟨fun u hu v hv huv ↦ ⟨huv, ?_⟩, fun T hT hsub u huT ↦ ?_⟩
  · rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
    · exact ⟨stoneCechUnit i, hu.1, hv.1⟩
    · exact ⟨stoneCechUnit j, hu.2, hv.1⟩
    · exact ⟨stoneCechUnit i, hu.1, hv.1⟩
    · exact ⟨stoneCechUnit j, hu.1, hv.2⟩
    · exact ⟨stoneCechUnit j, hu.1, hv.1⟩
    · exact ⟨stoneCechUnit k, hu.2, hv.2⟩
    · exact ⟨stoneCechUnit i, hu.1, hv.1⟩
    · exact ⟨stoneCechUnit k, hu.2, hv.2⟩
    · exact ⟨stoneCechUnit i, hu.1, hv.1⟩
  · have hχij : stoneCechNatPairCharVertex i j ∈ T := hsub <| Or.inl <| Or.inl <| by
      simp [stoneCechNatPairCharVertex]
    have hχjk : stoneCechNatPairCharVertex j k ∈ T := hsub <| Or.inl <| Or.inr <| by
      simp [stoneCechNatPairCharVertex]
    have hχik : stoneCechNatPairCharVertex i k ∈ T := hsub <| Or.inr <| by
      simp [stoneCechNatPairCharVertex]
    have h12 : u.1 (stoneCechUnit i) = 0 ∨ u.1 (stoneCechUnit j) = 0 := by
      by_cases hne : u = stoneCechNatPairCharVertex i j
      · subst hne; left; simp [stoneCechNatPairCharVertex]
      · obtain ⟨p, hpu, hpχ⟩ := (hT huT hχij hne).2
        have hp_zero : p ∈ (stoneCechNatPairChar i j).nnrealZeroSet := hpχ
        rw [nnrealZeroSet_stoneCechNatPairChar] at hp_zero
        rcases hp_zero with rfl | rfl
        · exact Or.inl hpu
        · exact Or.inr hpu
    have h23 : u.1 (stoneCechUnit j) = 0 ∨ u.1 (stoneCechUnit k) = 0 := by
      by_cases hne : u = stoneCechNatPairCharVertex j k
      · subst hne; left; simp [stoneCechNatPairCharVertex]
      · obtain ⟨p, hpu, hpχ⟩ := (hT huT hχjk hne).2
        have hp_zero : p ∈ (stoneCechNatPairChar j k).nnrealZeroSet := hpχ
        rw [nnrealZeroSet_stoneCechNatPairChar] at hp_zero
        rcases hp_zero with rfl | rfl
        · exact Or.inl hpu
        · exact Or.inr hpu
    have h13 : u.1 (stoneCechUnit i) = 0 ∨ u.1 (stoneCechUnit k) = 0 := by
      by_cases hne : u = stoneCechNatPairCharVertex i k
      · subst hne; left; simp [stoneCechNatPairCharVertex]
      · obtain ⟨p, hpu, hpχ⟩ := (hT huT hχik hne).2
        have hp_zero : p ∈ (stoneCechNatPairChar i k).nnrealZeroSet := hpχ
        rw [nnrealZeroSet_stoneCechNatPairChar] at hp_zero
        rcases hp_zero with rfl | rfl
        · exact Or.inl hpu
        · exact Or.inr hpu
    rcases h12 with hi | hj
    · rcases h23 with hj | hk
      · exact Or.inl (Or.inl ⟨hi, hj⟩)
      · exact Or.inr ⟨hi, hk⟩
    · rcases h13 with hi | hk
      · exact Or.inl (Or.inl ⟨hi, hj⟩)
      · exact Or.inl (Or.inr ⟨hj, hk⟩)

/-- In $\Gamma(C_+(\beta\mathbb{N}))$, the set $M^+ := M^+_{1,2} \cup M^+_{2,3} \cup M^+_{1,3}$
is a maximal clique that does not coincide with `nnrealIdealVertices I hI` for any proper ideal
$I$ of $C(\beta\mathbb{N}, \mathbb{R}_{\ge 0})$ (and in particular is not a maximal ideal). -/
theorem exm1_maximal_isClique_not_ideal :
    let Mplus : Set {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} :=
      stoneCechNatVanishPair 1 2 ∪ stoneCechNatVanishPair 2 3 ∪ stoneCechNatVanishPair 1 3
    Maximal (ContinuousMap.nnrealZeroSetGraph (StoneCech ℕ)).IsClique Mplus ∧
      ∀ (I : Ideal C(StoneCech ℕ, ℝ≥0)) (hI : I ≠ ⊤), Mplus ≠ nnrealIdealVertices I hI := by
  intro Mplus
  refine ⟨maximal_isClique_stoneCechNatTriple 1 2 3, fun I hI hMeq ↦ ?_⟩
  have h12_mem : (stoneCechNatPairChar 1 2) ∈ I := by
    have hv : stoneCechNatPairCharVertex 1 2 ∈ Mplus := Or.inl <| Or.inl <| by
      simp [stoneCechNatPairCharVertex]
    rw [hMeq] at hv
    exact hv
  have h23_mem : (stoneCechNatPairChar 2 3) ∈ I := by
    have hv : stoneCechNatPairCharVertex 2 3 ∈ Mplus := Or.inl <| Or.inr <| by
      simp [stoneCechNatPairCharVertex]
    rw [hMeq] at hv
    exact hv
  let sFun : C(StoneCech ℕ, ℝ≥0) := stoneCechNatPairChar 1 2 + stoneCechNatPairChar 2 3
  have hs_mem : sFun ∈ I := I.add_mem h12_mem h23_mem
  have hs_nu : ¬ IsUnit sFun := mem_nnrealIdeal_not_isUnit hI hs_mem
  let s : {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} := ⟨sFun, hs_nu⟩
  have hs_in_M : s ∈ Mplus := by
    rw [hMeq]
    exact hs_mem
  have h12 : stoneCechNatPairChar 2 3 (stoneCechUnit 1) = 1 :=
    stoneCechNatPairChar_apply_of_notMem 2 3 (stoneCechUnit_nat_injective.ne (by decide))
      (stoneCechUnit_nat_injective.ne (by decide))
  have h31 : stoneCechNatPairChar 1 2 (stoneCechUnit 3) = 1 :=
    stoneCechNatPairChar_apply_of_notMem 1 2 (stoneCechUnit_nat_injective.ne (by decide))
      (stoneCechUnit_nat_injective.ne (by decide))
  have hs1 : sFun (stoneCechUnit 1) ≠ 0 := by
    simp [sFun, h12]
  have hs3 : sFun (stoneCechUnit 3) ≠ 0 := by
    simp [sFun, h31]
  rcases hs_in_M with (h | h) | h
  · exact hs1 h.1
  · exact hs3 h.2
  · exact hs1 h.1

/-- In $\Gamma(C_+(\beta\mathbb{N}))$, the clique $M^+_{1,2}$ is contained in two distinct
maximal cliques, namely $M^+_{1,2} \cup M^+_{2,3} \cup M^+_{1,3}$ and
$M^+_{1,2} \cup M^+_{2,4} \cup M^+_{1,4}$. -/
theorem exm_nonunique_maximal_clique_superset :
    let M12 : Set {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} := stoneCechNatVanishPair 1 2
    let M1 : Set {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} :=
      stoneCechNatVanishPair 1 2 ∪ stoneCechNatVanishPair 2 3 ∪ stoneCechNatVanishPair 1 3
    let M2 : Set {f : C(StoneCech ℕ, ℝ≥0) // ¬ IsUnit f} :=
      stoneCechNatVanishPair 1 2 ∪ stoneCechNatVanishPair 2 4 ∪ stoneCechNatVanishPair 1 4
    (ContinuousMap.nnrealZeroSetGraph (StoneCech ℕ)).IsClique M12 ∧
      Maximal (ContinuousMap.nnrealZeroSetGraph (StoneCech ℕ)).IsClique M1 ∧
      Maximal (ContinuousMap.nnrealZeroSetGraph (StoneCech ℕ)).IsClique M2 ∧
      M12 ⊆ M1 ∧ M12 ⊆ M2 ∧ M1 ≠ M2 := by
  intro M12 M1 M2
  refine ⟨isClique_stoneCechNatVanishPair 1 2, maximal_isClique_stoneCechNatTriple 1 2 3,
    maximal_isClique_stoneCechNatTriple 1 2 4, fun _ h ↦ Or.inl (Or.inl h),
    fun _ h ↦ Or.inl (Or.inl h), fun heq ↦ ?_⟩
  have hmem1 : stoneCechNatPairCharVertex 2 3 ∈ M1 := Or.inl <| Or.inr <| by
    simp [stoneCechNatPairCharVertex]
  rw [heq] at hmem1
  have h1 : stoneCechNatPairChar 2 3 (stoneCechUnit 1) = 1 :=
    stoneCechNatPairChar_apply_of_notMem 2 3 (stoneCechUnit_nat_injective.ne (by decide))
      (stoneCechUnit_nat_injective.ne (by decide))
  have h4 : stoneCechNatPairChar 2 3 (stoneCechUnit 4) = 1 :=
    stoneCechNatPairChar_apply_of_notMem 2 3 (stoneCechUnit_nat_injective.ne (by decide))
      (stoneCechUnit_nat_injective.ne (by decide))
  rcases hmem1 with (h | h) | h
  · have := h.1; change stoneCechNatPairChar 2 3 (stoneCechUnit 1) = 0 at this
    rw [h1] at this; exact one_ne_zero this
  · have := h.2; change stoneCechNatPairChar 2 3 (stoneCechUnit 4) = 0 at this
    rw [h4] at this; exact one_ne_zero this
  · have := h.1; change stoneCechNatPairChar 2 3 (stoneCechUnit 1) = 0 at this
    rw [h1] at this; exact one_ne_zero this

end StoneCechNatExamples

/-- When $X$ is nonempty, every maximal clique $M$ in $\Gamma(C_+(X))$ contains `nnrealIdealVertices
I hI` for some proper ideal $I \neq \top$ of $C(X, \mathbb{R}_{\ge 0})$. -/
theorem exists_ideal_subset_of_maximal_isClique_nnreal [Nonempty X]
    {M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M) :
    ∃ (I : Ideal C(X, ℝ≥0)) (hI : I ≠ ⊤), nnrealIdealVertices I hI ⊆ M := by
  obtain ⟨N, hN, rfl⟩ := exists_maximal_isClique_real_eq_preimage_nnreal hM
  refine ⟨⊥, bot_ne_top, fun u hu ↦ ?_⟩
  have hu0 : u = nnrealZeroSetGraphZero X := Subtype.ext (Ideal.mem_bot.mp hu)
  rw [hu0]
  exact ContinuousMap.zeroSetGraphZero_mem_of_maximal_isClique hN

/-- When $X$ is a nontrivial Tychonoff ($T_{3\frac{1}{2}}$) space, every maximal clique $M$ in
$\Gamma(C_+(X))$ contains `nnrealIdealVertices I hI` for some nonzero proper ideal $I$ of
$C(X, \mathbb{R}_{\ge 0})$. -/
theorem exists_nonzero_ideal_subset_of_maximal_isClique_nnreal [T35Space X] [Nontrivial X]
    {M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M) :
    ∃ (I : Ideal C(X, ℝ≥0)) (hI : I ≠ ⊤), I ≠ ⊥ ∧ nnrealIdealVertices I hI ⊆ M := by
  obtain ⟨N, hN, rfl⟩ := exists_maximal_isClique_real_eq_preimage_nnreal hM
  obtain ⟨u, huM, hu0⟩ := exists_ne_zero_mem_of_maximal_isClique_nnreal hM
  let I : Ideal C(X, ℝ≥0) := Ideal.span {u.1}
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
      (htop ▸ (Submodule.mem_top : (1 : C(X, ℝ≥0)) ∈ (⊤ : Ideal C(X, ℝ≥0))))
    exact u.2 (isUnit_iff_exists_inv.mpr ⟨r, hr.symm⟩)
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ hu0 <| Subtype.ext <| by
    have : u.1 ∈ (⊥ : Ideal C(X, ℝ≥0)) := hbot ▸ Ideal.subset_span rfl
    exact Ideal.mem_bot.mp this
  refine ⟨I, hI_ne_top, hI_ne_bot, fun v hv ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hv
  have hsub : (ContinuousMap.nnrealToRealGraphEmb X u).1.zeroSet ⊆
      (ContinuousMap.nnrealToRealGraphEmb X v).1.zeroSet := fun x hx ↦ by
    change (v.1 x : ℝ) = 0
    have hux : u.1 x = 0 :=
      (ContinuousMap.zeroSet_nnrealToRealHom u.1).subset hx
    have hvx : v.1 x = 0 := by
      rw [hr, ContinuousMap.mul_apply, hux, zero_mul]
    exact NNReal.coe_eq_zero.mpr hvx
  exact ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hN huM hsub

/-- Every maximal clique $M$ in $\Gamma(C_+(X))$ equals the union over $u \in M$ of the
intersections of Stone--Čech maximal ideals $M_+^p$ containing $u$. -/
theorem eq_biUnion_biInter_stoneCechNonnegMaximalIdeal_of_maximal_isClique
    {M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M) :
    M = ⋃ u ∈ M, {v | ∀ p : StoneCech X,
      u.1 ∈ ContinuousMap.stoneCechNonnegMaximalIdeal p →
      v.1 ∈ ContinuousMap.stoneCechNonnegMaximalIdeal p} := by
  refine Set.Subset.antisymm (fun u hu ↦ Set.mem_biUnion hu fun _ h ↦ h) ?_
  obtain ⟨N, hN, rfl⟩ := exists_maximal_isClique_real_eq_preimage_nnreal hM
  rintro v ⟨_, ⟨u, rfl⟩, hv⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hv
  obtain ⟨huN, hv⟩ := hv
  have hN_eq := ContinuousMap.eq_biUnion_biInter_stoneCechMaximalIdeal_of_maximal_isClique hN
  change ContinuousMap.nnrealToRealGraphEmb X v ∈ N
  rw [hN_eq]
  refine Set.mem_biUnion huN fun p hp ↦ ?_
  exact hv p hp

/-- Every maximal clique $M$ in $\Gamma(C_+(X))$ equals the union over $u \in M$ of the
intersections of all maximal ideals of $C(X, \mathbb{R}_{\ge 0})$ containing $u$. -/
theorem eq_biUnion_biInter_isMaximal_of_maximal_isClique_nnreal
    {M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M) :
    M = ⋃ u ∈ M, ⋂ (N : Ideal C(X, ℝ≥0)) (hN : N.IsMaximal) (_ : u.1 ∈ N),
      nnrealIdealVertices N hN.ne_top := by
  refine Eq.trans (eq_biUnion_biInter_stoneCechNonnegMaximalIdeal_of_maximal_isClique hM) ?_
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_iInter, mem_nnrealIdealVertices_iff,
    exists_prop]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ⟨fun h N hN huN ↦ ?_, fun h p hup ↦ ?_⟩
  · obtain ⟨p, rfl, _⟩ := existsUnique_stoneCechNonnegMaximalIdeal_of_isMaximal hN
    exact h p huN
  · exact h (ContinuousMap.stoneCechNonnegMaximalIdeal p)
      (ContinuousMap.isMaximal_stoneCechNonnegMaximalIdeal p) hup

end MaximalCliques

end Papers.arxiv_2407_08235
