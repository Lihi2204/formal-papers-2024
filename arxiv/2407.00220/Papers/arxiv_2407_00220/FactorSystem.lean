module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Cofinal
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Potential Infinite Filters, Factor Systems, and Homomorphisms

This module formalizes the foundational notions of potential infinite stage filters and
(pre)factor systems from Sections 1.2 and 2.1 of Matthias Eberl,
*A Reflection Principle for Potential Infinite Models of Type Theory* (`arXiv:2407.00220v1`).

## Main declarations

- `PotentialFilter`: a filter on a directed preorder consisting of cofinal sets and containing
  all nonempty upward-closed sets (Equation `(Filter)`).
- `System`, `System.Consistent`, `System.IsStandard`, `System.IsStable`: stage-indexed families
  equipped with reflexive predecessor relations `pmap`, consistency `≍`, standard partial-function
  condition `(Fun)`, and stability `(Stab)`.
- `PrefactorSystem`, `PrefactorWithEmb`, `PrefactorWithProj`, `FactorSystem`, `IsDirect`,
  `IsInverse`: prefactor systems satisfying `(Factor)`, coherent `≍`-embeddings `(Emb)`, coherent
  `≍`-projections `(Proj)`, embedding-projection pairs, and direct/inverse factor systems
  `(Dir)` and `(Inv)`.
- `PrefactorSystem.pmap_emb_of_isDirect` and `PrefactorSystem.pmap_proj_of_isInverse`: Lemma
  `\label{dirinvlem}` relating predecessor chains to embeddings and projections.
- `SystemHom` and `FactorSystemIso`: homomorphisms, strong homomorphisms, and isomorphisms of
  systems and factor systems (Definition `\label{homdef}`).

## Source correspondence

- Equation `(\ref{filtereq})` (`\tag{Filter}`, Section 1.2): `PotentialFilter`.
- Section 2.1: `System`, `System.Consistent`,
  `System.IsStandard` (`\ref{idmapeq}`), `PrefactorSystem` (`\ref{pmapeq}`),
  `System.IsStable` (`\ref{stabeq}`), `CompEmb`, `CompProj`, `CompEmbProjPair`,
  `IsCoherentEmb` (`\ref{embcond}`), `IsCoherentProj` (`\ref{projcond}`),
  `PrefactorWithEmb`, `PrefactorWithProj`, `FactorSystem`, `IsDirect` (`\ref{dircond}`),
  `IsInverse` (`\ref{invcond}`).
- Lemma `\label{dirinvlem}`: `PrefactorSystem.pmap_emb_of_isDirect`,
  `PrefactorSystem.pmap_proj_of_isInverse`.
- Definition `\label{homdef}`: `SystemHom`, `SystemHom.IsStrong`, `SystemHom.IsEmbeddingsHom`,
  `SystemHom.IsProjectionsHom`, `SystemHom.IsFactorHom`, `FactorSystemIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

/-! ### Stage Filters (`\ref{filtereq}`) -/

/-- A filter `filter` on a preorder `I` satisfying condition `(Filter)` of Section 1.2:
every member of `filter` is cofinal in `I` (`IsCofinal`), and `filter` contains every nonempty
upward-closed subset (`IsUpperSet`). -/
structure PotentialFilter (I : Type*) [Preorder I] where
  /-- The underlying Mathlib filter on `I`. -/
  filter : Filter I
  /-- Every set in the filter is cofinal in `I`. -/
  cofinal_of_mem : ∀ {H : Set I}, H ∈ filter → IsCofinal H
  /-- Every nonempty upward-closed subset belongs to the filter. -/
  mem_of_nonempty_isUpperSet : ∀ {S : Set I}, S.Nonempty → IsUpperSet S → S ∈ filter

namespace PotentialFilter

variable {I : Type*} [Preorder I] (D : PotentialFilter I)

/-- Membership in a `PotentialFilter` delegates to its underlying `Filter`. -/
instance instMembership : Membership (Set I) (PotentialFilter I) where
  mem D H := H ∈ D.filter

@[simp]
theorem mem_def {H : Set I} : H ∈ D ↔ H ∈ D.filter :=
  Iff.rfl

/-- Every principal up-set `Set.Ici i` belongs to `D`. -/
theorem ici_mem (i : I) : Set.Ici i ∈ D :=
  D.mem_of_nonempty_isUpperSet Set.nonempty_Ici (IsUpperSet.Ici i)

/-- Binary intersection preserves membership in `D`. -/
theorem inter_mem {H₁ H₂ : Set I} (h₁ : H₁ ∈ D) (h₂ : H₂ ∈ D) : H₁ ∩ H₂ ∈ D :=
  Filter.inter_mem h₁ h₂

/-- Upward closure under set inclusion in `D`. -/
theorem mem_of_superset {H₁ H₂ : Set I} (h₁ : H₁ ∈ D) (hsub : H₁ ⊆ H₂) : H₂ ∈ D :=
  Filter.mem_of_superset h₁ hsub

/-- Every set in `D` is nonempty when `I` is nonempty. -/
theorem nonempty_of_mem [Nonempty I] {H : Set I} (hH : H ∈ D) : H.Nonempty :=
  (D.cofinal_of_mem hH).nonempty

/-- Every `PotentialFilter` on a nonempty preorder is a proper (`NeBot`) filter. -/
theorem neBot [Nonempty I] : D.filter.NeBot :=
  ⟨fun hempty => by
    obtain ⟨x, hx⟩ := D.nonempty_of_mem (hempty ▸ Filter.empty_mem_iff_bot.mpr rfl)
    exact hx⟩

/-- For any `H ∈ D` and any stage `i : I`, there exists `j ∈ H` with `i ≤ j`. -/
theorem exists_mem_ge [Nonempty I] {H : Set I} (hH : H ∈ D) (i : I) :
    ∃ j ∈ H, i ≤ j := by
  obtain ⟨j, hjH, hji⟩ := D.nonempty_of_mem (D.inter_mem hH (D.ici_mem i))
  exact ⟨j, hjH, hji⟩

/-- Any two stages in a preorder admitting a `PotentialFilter` have a common upper bound. -/
theorem exists_ge_ge (D : PotentialFilter I) (i j : I) : ∃ k : I, i ≤ k ∧ j ≤ k := by
  obtain ⟨k, ⟨hi, hj⟩, _⟩ := D.cofinal_of_mem (D.inter_mem (D.ici_mem i) (D.ici_mem j)) i
  exact ⟨k, hi, hj⟩

end PotentialFilter

/-! ### Systems, Consistency, Standardness, and Stability -/

/-- A system `(M_I, ↦)` over a preorder `I` consists of a stage-indexed family of carrier types
`carrier i` and a family of reflexive predecessor relations `pmap h a' a` for `h : i ≤ i'`,
expressing that `a : carrier i` is a predecessor of `a' : carrier i'`. -/
structure System (I : Type*) [Preorder I] where
  /-- The carrier type at each stage `i : I`. -/
  carrier : I → Type*
  /-- Predecessor relation `a' ↦ a` between stage `i'` and stage `i` for `i ≤ i'`. -/
  pmap : ∀ {i' i : I}, i ≤ i' → carrier i' → carrier i → Prop
  /-- Reflexivity of `pmap` at equal stages (`i' = i`). -/
  pmap_refl : ∀ (i : I) (a : carrier i), pmap (le_refl i) a a

namespace System

variable {I : Type*} [Preorder I] (M : System I)

/-- Two stage elements `a : M.carrier i` and `b : M.carrier j` are *consistent* (`a ≍ b`) iff
there exist an upper stage `i'` with `i ≤ i'` and `j ≤ i'` and an element `a' : M.carrier i'`
such that `a' ↦ a` and `a' ↦ b`. -/
def Consistent {i j : I} (a : M.carrier i) (b : M.carrier j) : Prop :=
  ∃ (i' : I) (hi : i ≤ i') (hj : j ≤ i') (a' : M.carrier i'),
    M.pmap hi a' a ∧ M.pmap hj a' b

theorem consistent_def {i j : I} (a : M.carrier i) (b : M.carrier j) :
    M.Consistent a b ↔
      ∃ (i' : I) (hi : i ≤ i') (hj : j ≤ i') (a' : M.carrier i'),
        M.pmap hi a' a ∧ M.pmap hj a' b :=
  Iff.rfl

/-- Consistency is reflexive on every stage element. -/
theorem consistent_refl {i : I} (a : M.carrier i) : M.Consistent a a :=
  ⟨i, le_refl i, le_refl i, a, M.pmap_refl i a, M.pmap_refl i a⟩

/-- Consistency is symmetric. -/
theorem consistent_symm {i j : I} {a : M.carrier i} {b : M.carrier j}
    (h : M.Consistent a b) : M.Consistent b a := by
  obtain ⟨i', hi, hj, a', ha, hb⟩ := h
  exact ⟨i', hj, hi, a', hb, ha⟩

/-- If `a' ↦ a` for `h : i ≤ i'`, then `a'` and `a` are consistent. -/
theorem consistent_of_pmap {i' i : I} {h : i ≤ i'} {a' : M.carrier i'} {a : M.carrier i}
    (hp : M.pmap h a' a) : M.Consistent a' a :=
  ⟨i', le_refl i', h, a', M.pmap_refl i' a', hp⟩

/-- Standardness condition `(Fun)` (`\ref{idmapeq}`): at each stage `i`, consistency,
same-stage predecessor, and equality coincide. -/
def IsStandard : Prop :=
  ∀ (i : I) (a b : M.carrier i),
    (M.Consistent a b ↔ M.pmap (le_refl i) a b) ∧ (M.pmap (le_refl i) a b ↔ a = b)

theorem isStandard_def :
    M.IsStandard ↔
      ∀ (i : I) (a b : M.carrier i),
        (M.Consistent a b ↔ M.pmap (le_refl i) a b) ∧ (M.pmap (le_refl i) a b ↔ a = b) :=
  Iff.rfl

/-- In a standard system, consistency at the same stage is equality. -/
theorem IsStandard.consistent_iff_eq (hstd : M.IsStandard) {i : I} {a b : M.carrier i} :
    M.Consistent a b ↔ a = b :=
  (hstd i a b).1.trans (hstd i a b).2

/-- In a standard system, `pmap` is a partial function: two predecessors of `a'` at the same stage
must be equal. -/
theorem IsStandard.pmap_unique (hstd : M.IsStandard) {i' i : I} {h : i ≤ i'}
    {a' : M.carrier i'} {a b : M.carrier i} (ha : M.pmap h a' a) (hb : M.pmap h a' b) :
    a = b :=
  (hstd.consistent_iff_eq).mp ⟨i', h, h, a', ha, hb⟩

/-- Equivalence of standardness `(Fun)` (`\ref{idmapeq}`) with `pmap` being a family of partial
functions (Section 2.1). -/
theorem isStandard_iff_pmap_unique :
    M.IsStandard ↔
      ∀ {i' i : I} (h : i ≤ i') (a' : M.carrier i') (a b : M.carrier i),
        M.pmap h a' a → M.pmap h a' b → a = b := by
  refine ⟨fun hstd _ _ _ _ _ _ ha hb ↦ IsStandard.pmap_unique M hstd ha hb, fun huniq i a b ↦ ?_⟩
  have hp_iff : M.pmap (le_refl i) a b ↔ a = b :=
    ⟨fun hp ↦ huniq (le_refl i) a a b (M.pmap_refl i a) hp, fun heq ↦ heq ▸ M.pmap_refl i a⟩
  refine ⟨⟨fun ⟨_, h, _, a', ha, hb⟩ ↦ hp_iff.mpr (huniq h a' a b ha hb),
    fun hp ↦ M.consistent_of_pmap hp⟩, hp_iff⟩

/-- Stability condition `(Stab)` (Definition 1, `\ref{stabeq}`): if `a' ↦ a` and `a ≍ b`
at stage `i`, then `a' ↦ b`. -/
def IsStable : Prop :=
  ∀ {i' i : I} (h : i ≤ i') (a' : M.carrier i') (a b : M.carrier i),
    M.pmap h a' a → M.Consistent a b → M.pmap h a' b

theorem isStable_def :
    M.IsStable ↔
      ∀ {i' i : I} (h : i ≤ i') (a' : M.carrier i') (a b : M.carrier i),
        M.pmap h a' a → M.Consistent a b → M.pmap h a' b :=
  Iff.rfl

/-- Every standard system is automatically stable (Section 2.1). -/
theorem IsStandard.isStable (hstd : M.IsStandard) : M.IsStable := by
  intro i' i h a' a b ha hab
  rw [hstd.consistent_iff_eq] at hab
  exact hab ▸ ha

end System

/-! ### Prefactor Systems, Embeddings, Projections, and Factor Systems -/

/-- A *prefactor system* is a system satisfying `(Factor)` (`\ref{pmapeq}`): for `i ≤ i'`,
`a' ≍ a` iff `a' ↦ a`. -/
structure PrefactorSystem (I : Type*) [Preorder I] extends System I where
  /-- Condition `(Factor)`: consistency from a higher stage `i'` to `i` is equivalent to `pmap`. -/
  consistent_iff_pmap : ∀ {i' i : I} (h : i ≤ i') (a' : carrier i') (a : carrier i),
    toSystem.Consistent a' a ↔ pmap h a' a

namespace PrefactorSystem

variable {I : Type*} [Preorder I] (M : PrefactorSystem I)

/-- Within a single stage `i`, `a ≍ b` iff `a ↦ b`. -/
theorem consistent_self_iff_pmap {i : I} (a b : M.carrier i) :
    M.Consistent a b ↔ M.pmap (le_refl i) a b :=
  M.consistent_iff_pmap (le_refl i) a b

/-- Within a single stage `i`, `a ≍ b` iff `b ↦ a`. -/
theorem consistent_self_iff_pmap_symm {i : I} (a b : M.carrier i) :
    M.Consistent a b ↔ M.pmap (le_refl i) b a :=
  ⟨fun h => (M.consistent_iff_pmap (le_refl i) b a).mp (M.consistent_symm h),
   fun h => M.consistent_symm ((M.consistent_iff_pmap (le_refl i) b a).mpr h)⟩

/-- Consistency is transitive on each individual stage `M.carrier i`. -/
theorem consistent_trans_self {i : I} {a b c : M.carrier i}
    (hab : M.Consistent a b) (hbc : M.Consistent b c) : M.Consistent a c := by
  have hba : M.pmap (le_refl i) b a := (M.consistent_self_iff_pmap_symm a b).mp hab
  have hbc' : M.pmap (le_refl i) b c := (M.consistent_self_iff_pmap b c).mp hbc
  exact ⟨i, le_refl i, le_refl i, b, hba, hbc'⟩

/-- In any prefactor system, `b' ≍ a'` and `a' ↦ a` imply `b' ↦ a` (Section 2.1). -/
theorem pmap_of_consistent_left {i' i : I} {h : i ≤ i'} {b' a' : M.carrier i'} {a : M.carrier i}
    (hba : M.Consistent b' a') (ha : M.pmap h a' a) : M.pmap h b' a := by
  have ha'b' : M.pmap (le_refl i') a' b' := (M.consistent_self_iff_pmap_symm b' a').mp hba
  exact (M.consistent_iff_pmap h b' a).mp ⟨i', le_refl i', h, a', ha'b', ha⟩

/-- Stage consistency `≍` forms an equivalence relation on each single stage `M.carrier i`. -/
def stageSetoid (i : I) : Setoid (M.carrier i) where
  r a b := M.Consistent a b
  iseqv :=
    { refl := M.consistent_refl
      symm := M.consistent_symm
      trans := M.consistent_trans_self }

end PrefactorSystem

/-- A family of `≍`-embeddings `emb : i ≤ i' → M.carrier i → M.carrier i'` on a system `M`,
preserving consistency and satisfying identity and composition laws up to `≍`. -/
structure CompEmb {I : Type*} [Preorder I] (M : System I) where
  /-- Embedding map from stage `i` to stage `i'` for `i ≤ i'`. -/
  emb : ∀ {i i' : I}, i ≤ i' → M.carrier i → M.carrier i'
  /-- Embeddings preserve consistency `≍`. -/
  map_consistent : ∀ {i i' : I} (h : i ≤ i') {a b : M.carrier i},
    M.Consistent a b → M.Consistent (emb h a) (emb h b)
  /-- Identity embedding is consistent with the identity map. -/
  emb_refl : ∀ (i : I) (a : M.carrier i), M.Consistent (emb (le_refl i) a) a
  /-- Composition of embeddings is consistent with the composite embedding. -/
  emb_trans : ∀ {i i' i'' : I} (h₁ : i ≤ i') (h₂ : i' ≤ i'') (a : M.carrier i),
    M.Consistent (emb h₂ (emb h₁ a)) (emb (le_trans h₁ h₂) a)

/-- A family of `≍`-projections `proj : i ≤ i' → M.carrier i' → M.carrier i` on a system `M`,
preserving consistency and satisfying identity and composition laws up to `≍`. -/
structure CompProj {I : Type*} [Preorder I] (M : System I) where
  /-- Projection map from stage `i'` to stage `i` for `i ≤ i'`. -/
  proj : ∀ {i i' : I}, i ≤ i' → M.carrier i' → M.carrier i
  /-- Projections preserve consistency `≍`. -/
  map_consistent : ∀ {i i' : I} (h : i ≤ i') {a' b' : M.carrier i'},
    M.Consistent a' b' → M.Consistent (proj h a') (proj h b')
  /-- Identity projection is consistent with the identity map. -/
  proj_refl : ∀ (i : I) (a : M.carrier i), M.Consistent (proj (le_refl i) a) a
  /-- Composition of projections is consistent with the composite projection. -/
  proj_trans : ∀ {i i' i'' : I} (h₁ : i ≤ i') (h₂ : i' ≤ i'') (a'' : M.carrier i''),
    M.Consistent (proj h₁ (proj h₂ a'')) (proj (le_trans h₁ h₂) a'')

/-- A `≍`-embedding-projection pair `(emb, proj)` satisfies `proj h (emb h a) ≍ a`. -/
def CompEmbProjPair {I : Type*} [Preorder I] {M : System I}
    (emb : CompEmb M) (proj : CompProj M) : Prop :=
  ∀ {i i' : I} (h : i ≤ i') (a : M.carrier i), M.Consistent (proj.proj h (emb.emb h a)) a

/-- Coherence condition `(Emb)` (`\ref{embcond}`): `a' ↦ a` implies `emb h₂ a' ↦ a`. -/
def IsCoherentEmb {I : Type*} [Preorder I] {M : System I} (emb : CompEmb M) : Prop :=
  ∀ {i i' i'' : I} (h₁ : i ≤ i') (h₂ : i' ≤ i'') (a' : M.carrier i') (a : M.carrier i),
    M.pmap h₁ a' a → M.pmap (le_trans h₁ h₂) (emb.emb h₂ a') a

/-- Every coherent embedding satisfies `emb h a ↦ a` (Section 2.1). -/
theorem IsCoherentEmb.pmap_emb_self {I : Type*} [Preorder I] {M : System I}
    {emb : CompEmb M} (hcoh : IsCoherentEmb emb) {i i' : I} (h : i ≤ i') (a : M.carrier i) :
    M.pmap h (emb.emb h a) a :=
  hcoh (le_refl i) h a a (M.pmap_refl i a)

/-- When `M` is standard and admits coherent embeddings, `pmap h` is a partial surjection from
`M.carrier i'` onto `M.carrier i` (Section 2.1). -/
theorem IsCoherentEmb.pmap_partial_surjection {I : Type*} [Preorder I] {M : System I}
    {emb : CompEmb M} (hcoh : IsCoherentEmb emb) (hstd : M.IsStandard)
    {i i' : I} (h : i ≤ i') (a : M.carrier i) :
    ∃ a' : M.carrier i', M.pmap h a' a ∧ ∀ b : M.carrier i, M.pmap h a' b → b = a :=
  ⟨emb.emb h a, hcoh.pmap_emb_self h a, fun _ hb =>
    (System.IsStandard.pmap_unique M hstd (hcoh.pmap_emb_self h a) hb).symm⟩

/-- Coherence condition `(Proj)` (`\ref{projcond}`): `a'' ↦ a` implies `proj h₂ a'' ↦ a`. -/
def IsCoherentProj {I : Type*} [Preorder I] {M : System I} (proj : CompProj M) : Prop :=
  ∀ {i i' i'' : I} (h₁ : i ≤ i') (h₂ : i' ≤ i'') (a'' : M.carrier i'') (a : M.carrier i),
    M.pmap (le_trans h₁ h₂) a'' a → M.pmap h₁ (proj.proj h₂ a'') a

/-- A prefactor system equipped with coherent `≍`-embeddings (Definition 2). -/
structure PrefactorWithEmb (I : Type*) [Preorder I] extends PrefactorSystem I where
  /-- Coherent `≍`-embeddings. -/
  emb : CompEmb toSystem
  /-- Coherence property `(Emb)`. -/
  coherent_emb : IsCoherentEmb emb

/-- A prefactor system equipped with coherent `≍`-projections (Definition 2). -/
structure PrefactorWithProj (I : Type*) [Preorder I] extends PrefactorSystem I where
  /-- Coherent `≍`-projections. -/
  proj : CompProj toSystem
  /-- Coherence property `(Proj)`. -/
  coherent_proj : IsCoherentProj proj

/-- A *factor system* is a prefactor system equipped with a coherent `≍`-embedding-projection
pair `(emb, proj)` (Definition 2). -/
structure FactorSystem (I : Type*) [Preorder I] extends PrefactorSystem I where
  /-- Coherent `≍`-embeddings. -/
  emb : CompEmb toSystem
  /-- Coherent `≍`-projections. -/
  proj : CompProj toSystem
  /-- Coherence of `emb`. -/
  coherent_emb : IsCoherentEmb emb
  /-- Coherence of `proj`. -/
  coherent_proj : IsCoherentProj proj
  /-- Embedding-projection pair property `proj (emb a) ≍ a`. -/
  emb_proj_pair : CompEmbProjPair emb proj

namespace FactorSystem

variable {I : Type*} [Preorder I] (M : FactorSystem I)

/-- Forget projections to obtain a `PrefactorWithEmb`. -/
def toPrefactorWithEmb : PrefactorWithEmb I where
  toPrefactorSystem := M.toPrefactorSystem
  emb := M.emb
  coherent_emb := M.coherent_emb

/-- Forget embeddings to obtain a `PrefactorWithProj`. -/
def toPrefactorWithProj : PrefactorWithProj I where
  toPrefactorSystem := M.toPrefactorSystem
  proj := M.proj
  coherent_proj := M.coherent_proj

end FactorSystem

/-- Directness condition `(Dir)` (Definition 2, `\ref{dircond}`): for `h : i ≤ i'`,
`a' ↦ a` iff `a' ≍ emb h a`. -/
def IsDirect {I : Type*} [Preorder I] (M : PrefactorWithEmb I) : Prop :=
  ∀ {i i' : I} (h : i ≤ i') (a' : M.carrier i') (a : M.carrier i),
    M.pmap h a' a ↔ M.Consistent a' (M.emb.emb h a)

/-- Inverseness condition `(Inv)` (Definition 2, `\ref{invcond}`): for `h : i ≤ i'`,
`a' ↦ a` iff `proj h a' ≍ a`. -/
def IsInverse {I : Type*} [Preorder I] (M : PrefactorWithProj I) : Prop :=
  ∀ {i i' : I} (h : i ≤ i') (a' : M.carrier i') (a : M.carrier i),
    M.pmap h a' a ↔ M.Consistent (M.proj.proj h a') a

/-- Lemma `\label{dirinvlem}` (1): In a direct prefactor system with embeddings, if `i ≤ i' ≤ i''`
and `a'' ↦ a`, then `a'' ↦ emb h₁ a`. -/
theorem pmap_emb_of_isDirect {I : Type*} [Preorder I] {M : PrefactorWithEmb I}
    (hdir : IsDirect M) {i i' i'' : I} (h₁ : i ≤ i') (h₂ : i' ≤ i'')
    {a'' : M.carrier i''} {a : M.carrier i} (hp : M.pmap (le_trans h₁ h₂) a'' a) :
    M.pmap h₂ a'' (M.emb.emb h₁ a) := by
  have hc1 : M.Consistent a'' (M.emb.emb (le_trans h₁ h₂) a) :=
    (hdir (le_trans h₁ h₂) a'' a).mp hp
  have hc2 : M.Consistent (M.emb.emb h₂ (M.emb.emb h₁ a)) (M.emb.emb (le_trans h₁ h₂) a) :=
    M.emb.emb_trans h₁ h₂ a
  have hc3 : M.Consistent (M.emb.emb h₂ (M.emb.emb h₁ a)) a'' :=
    M.consistent_trans_self hc2 (M.consistent_symm hc1)
  have hp3 : M.pmap (le_refl i'') (M.emb.emb h₂ (M.emb.emb h₁ a)) a'' :=
    (M.consistent_self_iff_pmap _ _).mp hc3
  have hp4 : M.pmap h₂ (M.emb.emb h₂ (M.emb.emb h₁ a)) (M.emb.emb h₁ a) :=
    IsCoherentEmb.pmap_emb_self M.coherent_emb h₂ (M.emb.emb h₁ a)
  exact (M.consistent_iff_pmap h₂ a'' (M.emb.emb h₁ a)).mp
    ⟨i'', le_refl i'', h₂, M.emb.emb h₂ (M.emb.emb h₁ a), hp3, hp4⟩

/-- Lemma `\label{dirinvlem}` (2): In an inverse prefactor system with projections, if
`i ≤ i' ≤ i''` and `a'' ↦ a'`, then `a'' ↦ proj h₁ a'`. -/
theorem pmap_proj_of_isInverse {I : Type*} [Preorder I] {M : PrefactorWithProj I}
    (hinv : IsInverse M) {i i' i'' : I} (h₁ : i ≤ i') (h₂ : i' ≤ i'')
    {a'' : M.carrier i''} {a' : M.carrier i'} (hp : M.pmap h₂ a'' a') :
    M.pmap (le_trans h₁ h₂) a'' (M.proj.proj h₁ a') := by
  have hc1 : M.Consistent (M.proj.proj h₂ a'') a' := (hinv h₂ a'' a').mp hp
  have hc2 : M.Consistent (M.proj.proj h₁ (M.proj.proj h₂ a'')) (M.proj.proj h₁ a') :=
    M.proj.map_consistent h₁ hc1
  have hc3 : M.Consistent (M.proj.proj (le_trans h₁ h₂) a'')
      (M.proj.proj h₁ (M.proj.proj h₂ a'')) :=
    M.consistent_symm (M.proj.proj_trans h₁ h₂ a'')
  exact (hinv (le_trans h₁ h₂) a'' (M.proj.proj h₁ a')).mpr (M.consistent_trans_self hc3 hc2)

/-! ### Homomorphisms and Isomorphisms (`\ref{homdef}`) -/

/-- A homomorphism `Φ = (idxMap, stageMap)` between two systems `(M, ↦)` and `(N, ↦)`
consists of a monotone index map `idxMap : I → J` and stage maps
`stageMap i : M.carrier i → N.carrier (idxMap i)` preserving `pmap`
(Definition `\label{homdef}`). -/
structure SystemHom {I J : Type*} [Preorder I] [Preorder J] (M : System I) (N : System J) where
  /-- Monotone map between index preorders. -/
  idxMap : I → J
  /-- Monotonicity of `idxMap`. -/
  monotone_idxMap : Monotone idxMap
  /-- Component map at each stage `i : I`. -/
  stageMap : ∀ (i : I), M.carrier i → N.carrier (idxMap i)
  /-- Preservation of the predecessor relation `pmap`. -/
  map_pmap : ∀ {i' i : I} (h : i ≤ i') (a' : M.carrier i') (a : M.carrier i),
    M.pmap h a' a → N.pmap (monotone_idxMap h) (stageMap i' a') (stageMap i a)

namespace SystemHom

variable {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

/-- The identity homomorphism on a system `M`. -/
def id (M : System I) : SystemHom M M where
  idxMap := _root_.id
  monotone_idxMap := monotone_id
  stageMap _ := _root_.id
  map_pmap _ _ _ hp := hp

/-- Composition of system homomorphisms. -/
def comp {M : System I} {N : System J} {P : System K}
    (Ψ : SystemHom N P) (Φ : SystemHom M N) : SystemHom M P where
  idxMap := Ψ.idxMap ∘ Φ.idxMap
  monotone_idxMap := Ψ.monotone_idxMap.comp Φ.monotone_idxMap
  stageMap i a := Ψ.stageMap (Φ.idxMap i) (Φ.stageMap i a)
  map_pmap h a' a hp := Ψ.map_pmap (Φ.monotone_idxMap h) _ _ (Φ.map_pmap h a' a hp)

/-- A system homomorphism is *strong* iff `pmap` is both preserved and reflected. -/
def IsStrong {M : System I} {N : System J} (Φ : SystemHom M N) : Prop :=
  ∀ {i' i : I} (h : i ≤ i') (a' : M.carrier i') (a : M.carrier i),
    M.pmap h a' a ↔ N.pmap (Φ.monotone_idxMap h) (Φ.stageMap i' a') (Φ.stageMap i a)

/-- Commutation with `≍`-embeddings for prefactor systems with embeddings. -/
def IsEmbeddingsHom {M : PrefactorWithEmb I} {N : PrefactorWithEmb J}
    (Φ : SystemHom M.toSystem N.toSystem) : Prop :=
  ∀ {i i' : I} (h : i ≤ i') (a : M.carrier i),
    Φ.stageMap i' (M.emb.emb h a) = N.emb.emb (Φ.monotone_idxMap h) (Φ.stageMap i a)

/-- Commutation with `≍`-projections for prefactor systems with projections. -/
def IsProjectionsHom {M : PrefactorWithProj I} {N : PrefactorWithProj J}
    (Φ : SystemHom M.toSystem N.toSystem) : Prop :=
  ∀ {i i' : I} (h : i ≤ i') (a' : M.carrier i'),
    Φ.stageMap i (M.proj.proj h a') = N.proj.proj (Φ.monotone_idxMap h) (Φ.stageMap i' a')

/-- A factor system homomorphism commutes with both embeddings and projections. -/
def IsFactorHom {M : FactorSystem I} {N : FactorSystem J}
    (Φ : SystemHom M.toSystem N.toSystem) : Prop :=
  @IsEmbeddingsHom _ _ _ _ M.toPrefactorWithEmb N.toPrefactorWithEmb Φ ∧
    @IsProjectionsHom _ _ _ _ M.toPrefactorWithProj N.toPrefactorWithProj Φ

/-- Injectivity of a system homomorphism (both on indices and on every stage carrier). -/
def IsInjective {M : System I} {N : System J} (Φ : SystemHom M N) : Prop :=
  Function.Injective Φ.idxMap ∧ ∀ i : I, Function.Injective (Φ.stageMap i)

/-- Surjectivity of a system homomorphism (both on indices and on every stage carrier). -/
def IsSurjective {M : System I} {N : System J} (Φ : SystemHom M N) : Prop :=
  Function.Surjective Φ.idxMap ∧ ∀ i : I, Function.Surjective (Φ.stageMap i)

end SystemHom

/-- An isomorphism between two factor systems `M` and `N` consists of mutually inverse
factor system homomorphisms `toHom` and `invHom` (Definition `\label{homdef}`). -/
structure FactorSystemIso {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) where
  /-- Forward homomorphism from `M` to `N`. -/
  toHom : SystemHom M.toSystem N.toSystem
  /-- Inverse homomorphism from `N` to `M`. -/
  invHom : SystemHom N.toSystem M.toSystem
  /-- `toHom` is a factor system homomorphism. -/
  toHom_isFactorHom : toHom.IsFactorHom
  /-- `invHom` is a factor system homomorphism. -/
  invHom_isFactorHom : invHom.IsFactorHom
  /-- Left inverse on indices. -/
  left_inv_idx : ∀ i : I, invHom.idxMap (toHom.idxMap i) = i
  /-- Right inverse on indices. -/
  right_inv_idx : ∀ j : J, toHom.idxMap (invHom.idxMap j) = j
  /-- Left inverse on stage elements. -/
  left_inv_stage : ∀ (i : I) (a : M.carrier i),
    left_inv_idx i ▸ invHom.stageMap (toHom.idxMap i) (toHom.stageMap i a) = a
  /-- Right inverse on stage elements. -/
  right_inv_stage : ∀ (j : J) (b : N.carrier j),
    right_inv_idx j ▸ toHom.stageMap (invHom.idxMap j) (invHom.stageMap j b) = b

private theorem pmap_of_eq_rec {I : Type*} [Preorder I] (M : System I)
    {j' i' j i : I} (ej' : j' = i') (ej : j = i) {h : j ≤ j'} {h' : i ≤ i'}
    {b' : M.carrier j'} {b : M.carrier j} {a' : M.carrier i'} {a : M.carrier i}
    (hb' : ej' ▸ b' = a') (hb : ej ▸ b = a) (hp : M.pmap h b' b) : M.pmap h' a' a := by
  subst ej' ej hb' hb
  exact hp

/-- Every factor system isomorphism is automatically strong (Definition `\label{homdef}`). -/
theorem FactorSystemIso.toHom_isStrong {I J : Type*} [Preorder I] [Preorder J]
    {M : FactorSystem I} {N : FactorSystem J} (iso : FactorSystemIso M N) :
    iso.toHom.IsStrong := by
  intro i' i h a' a
  refine ⟨iso.toHom.map_pmap h a' a, fun hp => ?_⟩
  exact pmap_of_eq_rec M.toSystem (iso.left_inv_idx i') (iso.left_inv_idx i)
    (iso.left_inv_stage i' a') (iso.left_inv_stage i a)
    (iso.invHom.map_pmap (iso.toHom.monotone_idxMap h) _ _ hp)

/-- An isomorphism between two systems `M` and `N` consists of mutually inverse system
homomorphisms `toHom` and `invHom` (Definition `\label{homdef}`). -/
structure SystemIso {I J : Type*} [Preorder I] [Preorder J] (M : System I) (N : System J) where
  /-- Forward homomorphism from `M` to `N`. -/
  toHom : SystemHom M N
  /-- Inverse homomorphism from `N` to `M`. -/
  invHom : SystemHom N M
  /-- Left inverse on indices. -/
  left_inv_idx : ∀ i : I, invHom.idxMap (toHom.idxMap i) = i
  /-- Right inverse on indices. -/
  right_inv_idx : ∀ j : J, toHom.idxMap (invHom.idxMap j) = j
  /-- Left inverse on stage elements. -/
  left_inv_stage : ∀ (i : I) (a : M.carrier i),
    left_inv_idx i ▸ invHom.stageMap (toHom.idxMap i) (toHom.stageMap i a) = a
  /-- Right inverse on stage elements. -/
  right_inv_stage : ∀ (j : J) (b : N.carrier j),
    right_inv_idx j ▸ toHom.stageMap (invHom.idxMap j) (invHom.stageMap j b) = b

/-- Every system isomorphism is automatically strong (Definition `\label{homdef}`). -/
theorem SystemIso.toHom_isStrong {I J : Type*} [Preorder I] [Preorder J]
    {M : System I} {N : System J} (iso : SystemIso M N) :
    iso.toHom.IsStrong := by
  intro i' i h a' a
  refine ⟨iso.toHom.map_pmap h a' a, fun hp => ?_⟩
  exact pmap_of_eq_rec M (iso.left_inv_idx i') (iso.left_inv_idx i)
    (iso.left_inv_stage i' a') (iso.left_inv_stage i a)
    (iso.invHom.map_pmap (iso.toHom.monotone_idxMap h) _ _ hp)

/-- An isomorphism between two prefactor systems with embeddings `M` and `N` (Definition
`\label{homdef}`). -/
structure PrefactorWithEmbIso {I J : Type*} [Preorder I] [Preorder J]
    (M : PrefactorWithEmb I) (N : PrefactorWithEmb J)
    extends SystemIso M.toSystem N.toSystem where
  /-- Forward homomorphism commutes with embeddings. -/
  toHom_isEmbeddingsHom : @SystemHom.IsEmbeddingsHom _ _ _ _ M N toHom
  /-- Inverse homomorphism commutes with embeddings. -/
  invHom_isEmbeddingsHom : @SystemHom.IsEmbeddingsHom _ _ _ _ N M invHom

/-- An isomorphism between two prefactor systems with projections `M` and `N` (Definition
`\label{homdef}`). -/
structure PrefactorWithProjIso {I J : Type*} [Preorder I] [Preorder J]
    (M : PrefactorWithProj I) (N : PrefactorWithProj J)
    extends SystemIso M.toSystem N.toSystem where
  /-- Forward homomorphism commutes with projections. -/
  toHom_isProjectionsHom : @SystemHom.IsProjectionsHom _ _ _ _ M N toHom
  /-- Inverse homomorphism commutes with projections. -/
  invHom_isProjectionsHom : @SystemHom.IsProjectionsHom _ _ _ _ N M invHom

end Papers.arxiv_2407_00220
