module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v1),
   https://arxiv.org/abs/2402.15074v1, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15074.Universes
public import PaperLib.SetTheory.CumulativeHierarchy.GrothendieckUniverse
public import PaperLib.SetTheory.InnerModel.HereditarilyCard
public import PaperLib.SetTheory.Combinatorics.SquarePrinciple.Mahlo

import PaperLib.Data.W.Basic

/-!
# Set-Theoretic Grothendieck and Mahlo Models of `TarskiUniverse` and `MahloUniverse`

This module constructs the canonical set-theoretic models of `TarskiUniverse` and Setzer's
`MahloUniverse` (`Papers.arxiv_2402_15074.Universes`) on von Neumann cumulative stages
`↥(V_ κ.ord)` in `ZFSet.{u}`:

1. **Ambient `ZFSet.{u}` type-code constructors and decoding equivalences**:
   stage-independent `ZFSet.{u}` codes `zfNatSet`, `zfFinSet`, `zfSigmaSet`, `zfPiSet`,
   `zfSumSet`, `zfIdSet`, and `zfWSet` (via injective tree encoding `encodeW` and signature
   shrinking `WType.mapEquiv`), equipped with canonical equivalences under `El a := ↥a`.
2. **Grothendieck-universe closure and `inaccessibleTarskiUniverse`**:
   closure of `V_ μ.ord` under all seven type constructors for any strongly inaccessible
   cardinal `μ`, yielding `inaccessibleTarskiUniverse : TarskiUniverse ↥(V_ μ.ord)` and an
   unconditional realization in `ZFSet.{u + 1}` via `V_ Ordinal.univ` under standard Lean axioms.
3. **Stationary inaccessible reflection and `mahloUniverseOfIsMahlo`**:
   club diagonalization `IsClub.diag` with `Cardinal.IsMahlo.isStationary_isInaccessible`
   producing for each first-order operator `f` on `↥(V_ κ.ord)` a reflected strongly
   inaccessible cardinal `mahloSubCard hκ f < κ` whose stage `V_ (mahloSubCard hκ f).ord` is
   closed under `f`, instantiating `mahloUniverseOfIsMahlo : MahloUniverse ↥(V_ κ.ord)`.
4. **Reflected Grothendieck subuniverses and higher-order operator properties**:
   verification that every reflected subuniverse `(uCode f).1` (including `(uMahlo zv xy).1`
   and `superUniverseOp`) is an uncountable Grothendieck universe strictly inside `V_ κ.ord`
   with injective decoding `decodeSub f`.

## Main declarations
* `Papers.arxiv_2402_15074.zfNatSet`, `Papers.arxiv_2402_15074.zfFinSet`,
  `Papers.arxiv_2402_15074.zfSigmaSet`, `Papers.arxiv_2402_15074.zfPiSet`,
  `Papers.arxiv_2402_15074.zfSumSet`, `Papers.arxiv_2402_15074.zfIdSet`,
  `Papers.arxiv_2402_15074.encodeW`, `Papers.arxiv_2402_15074.zfWSet`
* `Papers.arxiv_2402_15074.inaccessibleTarskiUniverse`
* `Papers.arxiv_2402_15074.exists_inaccessible_vonNeumann_tarskiUniverse`
* `Papers.arxiv_2402_15074.mahloSubCard`, `Papers.arxiv_2402_15074.mahloUniverseOfIsMahlo`
* `Papers.arxiv_2402_15074.mahloUniverseOfIsMahlo_uCode_isGrothendieckUniverse`
* `Papers.arxiv_2402_15074.mahloUniverseOfIsMahlo_uMahlo_isGrothendieckUniverse`
* `Papers.arxiv_2402_15074.mahloUniverseOfIsMahlo_superUniverse_strict_chain`

## Source correspondence
* `mahlo_czf_final.tex`:
  - Section 1 (`\label{sec:intro}`, lines 171–179) and Section 2.1 (`\label{sec:mlm}`,
    lines 296–418): set-theoretic Mahlo-cardinal semantics of Setzer's Mahlo universe `(𝕄, T_𝕄)`,
    recursive subuniverses `(U_f, T̂_f)`, and `\label{exa:uni}` / `\label{exa:suni}`.
  - Section 2.2 (`\label{sec:high}`, lines 426–476): set-theoretic action of
    the higher-order universe operator `u^𝕄` on `↥(V_ κ.ord)`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

open scoped Cardinal Ordinal ZFSet
open Order PaperLib

universe u

/-! ### 1. Ambient `ZFSet.{u}` Type-Code Constructors and Decoding Equivalences -/

private noncomputable def equivOfMemIff {α : Type*} {s : ZFSet.{u}} (e : α → ZFSet.{u})
    (he : Function.Injective e) (hs : ∀ z, z ∈ s ↔ ∃ x : α, e x = z) : ↥s ≃ α where
  toFun z := ((hs z.1).1 z.2).choose
  invFun x := ⟨e x, (hs (e x)).2 ⟨x, rfl⟩⟩
  left_inv z := Subtype.ext ((hs z.1).1 z.2).choose_spec
  right_inv x := he (((hs (e x)).1 ((hs (e x)).2 ⟨x, rfl⟩)).choose_spec)

private lemma pair_mem_iUnion_singleton_iff {s : ZFSet.{u}} (g : ↥s → ZFSet.{u}) (i : ↥s)
    (y : ZFSet.{u}) :
    ZFSet.pair i.1 y ∈ (⋃ j : ↥s, ({ZFSet.pair j.1 (g j)} : ZFSet.{u})) ↔ g i = y := by
  rw [ZFSet.mem_iUnion]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ⟨i, ZFSet.mem_singleton.2 (congrArg (ZFSet.pair i.1) h.symm)⟩⟩
  obtain ⟨hij, hg⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.1 hj)
  rw [Subtype.ext hij.symm] at hg
  exact hg.symm

/-- standard Lean axioms code `ZFSet.omega` for the natural numbers `ℕ`. -/
def zfNatSet : ZFSet.{u} := ZFSet.omega.{u}

/-- Canonical decoding equivalence `↥zfNatSet ≃ ℕ` via `(n : Ordinal).toZFSet`. -/
noncomputable def zfNatEquiv : ↥zfNatSet.{u} ≃ ℕ :=
  equivOfMemIff (fun n : ℕ ↦ (n : Ordinal.{u}).toZFSet)
    (fun _ _ h ↦ Nat.cast_injective (Ordinal.toZFSet_injective h))
    fun _ ↦ ZFSet.mem_omega_iff

/-- standard Lean axioms code `(n : Ordinal.{u}).toZFSet` for the finite type `Fin n`. -/
noncomputable def zfFinSet (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

private lemma mem_zfFinSet_iff {n : ℕ} (z : ZFSet.{u}) :
    z ∈ zfFinSet.{u} n ↔ ∃ k : Fin n, (k.1 : Ordinal.{u}).toZFSet = z := by
  rw [zfFinSet, Ordinal.mem_toZFSet_iff]
  refine ⟨fun ⟨a, ha, hz⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k.1, Nat.cast_lt.2 k.2, hk⟩⟩
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.lt_omega0.2 ⟨n, rfl⟩))
  exact ⟨⟨m, Nat.cast_lt.1 ha⟩, hz⟩

/-- Canonical decoding equivalence `↥(zfFinSet n) ≃ Fin n`. -/
noncomputable def zfFinEquiv (n : ℕ) : ↥(zfFinSet.{u} n) ≃ Fin n :=
  equivOfMemIff (fun k : Fin n ↦ (k.1 : Ordinal.{u}).toZFSet)
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective (Ordinal.toZFSet_injective h)))
    mem_zfFinSet_iff

/-- standard Lean axioms code `⋃ x : ↥a, ZFSet.prod {x.1} (b x)` for `Σ x : ↥a, ↥(b x)`. -/
noncomputable def zfSigmaSet (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) : ZFSet.{u} :=
  ⋃ x : ↥a, ZFSet.prod {x.1} (b x)

private lemma mem_zfSigmaSet_iff {a : ZFSet.{u}} {b : ↥a → ZFSet.{u}} (z : ZFSet.{u}) :
    z ∈ zfSigmaSet a b ↔ ∃ p : Σ x : ↥a, ↥(b x), ZFSet.pair p.1.1 p.2.1 = z := by
  rw [zfSigmaSet, ZFSet.mem_iUnion]
  refine ⟨fun ⟨x, hz⟩ ↦ ?_, fun ⟨⟨x, y⟩, hz⟩ ↦
    ⟨x, hz ▸ ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, y.2⟩⟩⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.1 hz
  rw [ZFSet.mem_singleton] at hu
  subst hu
  exact ⟨⟨x, ⟨v, hv⟩⟩, rfl⟩

private lemma zfSigmaPair_injective {a : ZFSet.{u}} {b : ↥a → ZFSet.{u}} :
    Function.Injective (fun p : Σ x : ↥a, ↥(b x) ↦ ZFSet.pair p.1.1 p.2.1) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
  obtain ⟨hx, hy⟩ := ZFSet.pair_injective hEq
  have hx' : x₁ = x₂ := Subtype.ext hx
  subst hx'
  exact congrArg (Sigma.mk x₁) (Subtype.ext hy)

/-- Canonical decoding equivalence `↥(zfSigmaSet a b) ≃ Σ x : ↥a, ↥(b x)`. -/
noncomputable def zfSigmaEquiv (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) :
    ↥(zfSigmaSet a b) ≃ Σ x : ↥a, ↥(b x) :=
  equivOfMemIff _ zfSigmaPair_injective mem_zfSigmaSet_iff

/-- standard Lean axioms code for the dependent product `∀ x : ↥a, ↥(b x)` as functional graphs in
`zfSigmaSet a b`. -/
noncomputable def zfPiSet (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) : ZFSet.{u} :=
  (zfSigmaSet a b).powerset.sep fun g ↦
    ∀ x : ↥a, ∃! y : ZFSet.{u}, y ∈ b x ∧ ZFSet.pair x.1 y ∈ g

private noncomputable def zfPiGraph (a : ZFSet.{u}) (b : ↥a → ZFSet.{u})
    (f : ∀ x : ↥a, ↥(b x)) : ZFSet.{u} :=
  ⋃ x : ↥a, ({ZFSet.pair x.1 (f x).1} : ZFSet.{u})

private lemma zfPiGraph_mem (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) (f : ∀ x : ↥a, ↥(b x)) :
    zfPiGraph a b f ∈ zfPiSet a b := by
  rw [zfPiSet, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨fun z hz ↦ ?_, fun x ↦ ⟨(f x).1,
    ⟨(f x).2, (pair_mem_iUnion_singleton_iff _ x (f x).1).2 rfl⟩,
    fun y ⟨_, hy⟩ ↦ ((pair_mem_iUnion_singleton_iff _ x y).1 hy).symm⟩⟩
  obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.1 hz
  exact (mem_zfSigmaSet_iff z).2 ⟨⟨x, f x⟩, (ZFSet.mem_singleton.1 hx).symm⟩

/-- Canonical decoding equivalence `↥(zfPiSet a b) ≃ ∀ x : ↥a, ↥(b x)`. -/
noncomputable def zfPiEquiv (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) :
    ↥(zfPiSet a b) ≃ ∀ x : ↥a, ↥(b x) where
  toFun g x :=
    ⟨((ZFSet.mem_sep.1 g.2).2 x).choose, ((ZFSet.mem_sep.1 g.2).2 x).choose_spec.1.1⟩
  invFun f := ⟨zfPiGraph a b f, zfPiGraph_mem a b f⟩
  left_inv g := by
    obtain ⟨hsub, huniq⟩ := ZFSet.mem_sep.1 g.2
    rw [ZFSet.mem_powerset] at hsub
    refine Subtype.ext (ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
    · obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.1 hz
      exact (ZFSet.mem_singleton.1 hx) ▸ (huniq x).choose_spec.1.2
    · obtain ⟨⟨x, y⟩, rfl⟩ := (mem_zfSigmaSet_iff z).1 (hsub hz)
      exact (pair_mem_iUnion_singleton_iff _ x y.1).2
        ((huniq x).choose_spec.2 y.1 ⟨y.2, hz⟩).symm
  right_inv f := funext fun x ↦ Subtype.ext <|
    (((ZFSet.mem_sep.1 (zfPiGraph_mem a b f)).2 x).choose_spec.2 (f x).1
      ⟨(f x).2, (pair_mem_iUnion_singleton_iff _ x (f x).1).2 rfl⟩).symm

/-- standard Lean axioms code `(ZFSet.prod {∅} a) ∪ (ZFSet.prod {{∅}} b)` for `↥a ⊕ ↥b`. -/
def zfSumSet (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.prod {∅} a ∪ ZFSet.prod {{∅}} b

private def zfSumEmbed (a b : ZFSet.{u}) : ↥a ⊕ ↥b → ZFSet.{u}
  | .inl x => ZFSet.pair ∅ x.1
  | .inr y => ZFSet.pair {∅} y.1

private lemma empty_ne_singleton_empty : (∅ : ZFSet.{u}) ≠ {∅} := by
  intro h
  have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  rw [← h] at hmem
  exact ZFSet.notMem_empty ∅ hmem

private lemma mem_zfSumSet_iff {a b : ZFSet.{u}} (z : ZFSet.{u}) :
    z ∈ zfSumSet a b ↔ ∃ s : ↥a ⊕ ↥b, zfSumEmbed a b s = z := by
  rw [zfSumSet, ZFSet.mem_union]
  refine ⟨?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · rintro (h₁ | h₂) <;> obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.1 ‹_›
    · exact ⟨.inl ⟨v, hv⟩, congrArg (fun t ↦ ZFSet.pair t v) (ZFSet.mem_singleton.1 hu).symm⟩
    · exact ⟨.inr ⟨v, hv⟩, congrArg (fun t ↦ ZFSet.pair t v) (ZFSet.mem_singleton.1 hu).symm⟩
  · rcases s with x | y <;> subst hs
    · exact Or.inl (ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, x.2⟩)
    · exact Or.inr (ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, y.2⟩)

private lemma zfSumEmbed_injective (a b : ZFSet.{u}) :
    Function.Injective (zfSumEmbed a b) := by
  rintro (x₁ | y₁) (x₂ | y₂) hEq
  · exact congrArg Sum.inl (Subtype.ext (ZFSet.pair_injective hEq).2)
  · exact (empty_ne_singleton_empty (ZFSet.pair_injective hEq).1).elim
  · exact (empty_ne_singleton_empty (ZFSet.pair_injective hEq).1.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (ZFSet.pair_injective hEq).2)

/-- Canonical decoding equivalence `↥(zfSumSet a b) ≃ ↥a ⊕ ↥b`. -/
noncomputable def zfSumEquiv (a b : ZFSet.{u}) : ↥(zfSumSet a b) ≃ ↥a ⊕ ↥b :=
  equivOfMemIff (zfSumEmbed a b) (zfSumEmbed_injective a b) mem_zfSumSet_iff

/-- standard Lean axioms code `({∅} : ZFSet).sep (fun _ ↦ x = y)` for propositional identity on
  `↥a`. -/
def zfIdSet (a : ZFSet.{u}) (x y : ↥a) : ZFSet.{u} :=
  ({∅} : ZFSet.{u}).sep fun _ ↦ x = y

/-- Canonical decoding equivalence `↥(zfIdSet a x y) ≃ ULift.{u + 1} (PLift (x = y))`. -/
def zfIdEquiv (a : ZFSet.{u}) (x y : ↥a) :
    ↥(zfIdSet a x y) ≃ ULift.{u + 1} (PLift (x = y)) where
  toFun z := ULift.up (PLift.up (ZFSet.mem_sep.1 z.2).2)
  invFun h := ⟨∅, ZFSet.mem_sep.2 ⟨ZFSet.mem_singleton.2 rfl, h.down.down⟩⟩
  left_inv z := Subtype.ext (ZFSet.mem_singleton.1 (ZFSet.mem_sep.1 z.2).1).symm
  right_inv _ := rfl

private noncomputable def shrinkFiberEquiv (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) (x : ↥a) :
    ↥(b x) ≃ Shrink.{u} ↥(b ((equivShrink.{u} ↥a).symm (equivShrink.{u} ↥a x))) :=
  (Equiv.cast (congrArg (fun z : ↥a ↦ ↥(b z))
    ((equivShrink.{u} ↥a).symm_apply_apply x).symm)).trans
    (equivShrink.{u} ↥(b ((equivShrink.{u} ↥a).symm (equivShrink.{u} ↥a x))))

local instance instSmallWTypeZFSet (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) :
    Small.{u} (WType (fun x : ↥a ↦ ↥(b x))) :=
  ⟨WType (fun x' : Shrink.{u} ↥a ↦ Shrink.{u} ↥(b ((equivShrink.{u} ↥a).symm x'))),
    ⟨WType.mapEquiv (equivShrink.{u} ↥a) (shrinkFiberEquiv a b)⟩⟩

/-- Recursive ZFC tree encoding mapping each `WType (fun x : ↥a ↦ ↥(b x))` node `⟨x, f⟩` to the
ordered pair of `x.1` and the graph of its encoded immediate subtrees. -/
noncomputable def encodeW (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) :
    WType (fun x : ↥a ↦ ↥(b x)) → ZFSet.{u}
  | ⟨x, f⟩ => ZFSet.pair x.1 (⋃ i : ↥(b x), ({ZFSet.pair i.1 (encodeW a b (f i))} : ZFSet.{u}))

@[simp]
lemma encodeW_mk (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) (x : ↥a)
    (f : ↥(b x) → WType (fun x : ↥a ↦ ↥(b x))) :
    encodeW a b ⟨x, f⟩ =
      ZFSet.pair x.1 (⋃ i : ↥(b x), ({ZFSet.pair i.1 (encodeW a b (f i))} : ZFSet.{u})) := by
  rfl

/-- The tree encoding `encodeW a b` is injective. -/
theorem encodeW_injective (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) :
    Function.Injective (encodeW a b) := by
  intro t₁
  induction t₁ with
  | mk x₁ f₁ ih =>
    rintro ⟨x₂, f₂⟩ hEq
    obtain ⟨hx, hsub⟩ := ZFSet.pair_injective hEq
    have hx' : x₁ = x₂ := Subtype.ext hx
    subst hx'
    congr
    funext i
    refine ih i ((pair_mem_iUnion_singleton_iff (fun j ↦ encodeW a b (f₂ j)) i _).1 ?_).symm
    exact hsub ▸ (pair_mem_iUnion_singleton_iff (fun j ↦ encodeW a b (f₁ j)) i _).2 rfl

/-- standard Lean axioms code `ZFSet.range (encodeW a b)` for `WType (fun x : ↥a ↦ ↥(b x))`. -/
noncomputable def zfWSet (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (encodeW a b)

/-- Canonical decoding equivalence `↥(zfWSet a b) ≃ WType (fun x : ↥a ↦ ↥(b x))`. -/
noncomputable def zfWEquiv (a : ZFSet.{u}) (b : ↥a → ZFSet.{u}) :
    ↥(zfWSet a b) ≃ WType (fun x : ↥a ↦ ↥(b x)) :=
  equivOfMemIff (encodeW a b) (encodeW_injective a b) fun _ ↦ ZFSet.mem_range

/-! ### 2. Grothendieck-Universe Closure and `inaccessibleTarskiUniverse` -/

private lemma kuratowskiPair_mem_vonNeumann_of_isSuccLimit {R : Ordinal.{u}}
    (hlim : Order.IsSuccLimit R) {x y : ZFSet.{u}} (hx : x ∈ V_ R) (hy : y ∈ V_ R) :
    ZFSet.pair x y ∈ V_ R := by
  have upair : ∀ {u v : ZFSet.{u}}, u ∈ V_ R → v ∈ V_ R → ({u, v} : ZFSet.{u}) ∈ V_ R :=
    fun hu hv ↦ ZFSet.mem_vonNeumann.2 <| (ZFSet.rank_pair _ _).trans_lt <|
      max_lt (hlim.succ_lt (ZFSet.mem_vonNeumann.1 hu))
        (hlim.succ_lt (ZFSet.mem_vonNeumann.1 hv))
  exact upair (ZFSet.pair_eq_singleton x ▸ upair hx hx) (upair hx hy)

private lemma iUnion_singleton_mem_vonNeumann_of_card_lt_cof {R : Ordinal.{u}}
    (hlim : Order.IsSuccLimit R) {s : ZFSet.{u}} (g : ↥s → ZFSet.{u}) (hcard : s.card < R.cof)
    (hg : ∀ i : ↥s, g i ∈ V_ R) : (⋃ i : ↥s, ({g i} : ZFSet.{u})) ∈ V_ R := by
  rw [ZFSet.mem_vonNeumann]
  let r : Shrink.{u} ↥s → Ordinal.{u} :=
    fun k ↦ Order.succ (g ((equivShrink.{u} ↥s).symm k)).rank
  have hle : (⋃ i : ↥s, ({g i} : ZFSet.{u})).rank ≤ ⨆ k, r k := by
    refine ZFSet.rank_le_iff.2 fun z hz ↦ ?_
    obtain ⟨i, hi⟩ := ZFSet.mem_iUnion.1 hz
    rw [ZFSet.mem_singleton.1 hi]
    have hlt : (g i).rank < r (equivShrink.{u} ↥s i) := by simp [r]
    exact hlt.trans_le (Ordinal.le_iSup r (equivShrink.{u} ↥s i))
  exact hle.trans_lt (Ordinal.iSup_lt_of_lt_cof hcard fun k ↦
    hlim.succ_lt (ZFSet.mem_vonNeumann.1 (hg ((equivShrink.{u} ↥s).symm k))))

private lemma encodeW_mem_vonNeumann_of_regular {ν : Cardinal.{u}} (hν : ν.IsRegular)
    {a : ZFSet.{u}} {b : ↥a → ZFSet.{u}} (ha : a ∈ V_ ν.ord) (hb : ∀ x : ↥a, b x ∈ V_ ν.ord)
    (hcard : ∀ x : ↥a, (b x).card < ν) (t : WType (fun x : ↥a ↦ ↥(b x))) :
    encodeW a b t ∈ V_ ν.ord := by
  have hlim : Order.IsSuccLimit ν.ord := Cardinal.isSuccLimit_ord hν.aleph0_le
  have htr := ZFSet.isTransitive_vonNeumann ν.ord
  induction t with
  | mk x f ih =>
    rw [encodeW_mk]
    refine kuratowskiPair_mem_vonNeumann_of_isSuccLimit hlim (htr.mem_trans x.2 ha) ?_
    refine iUnion_singleton_mem_vonNeumann_of_card_lt_cof hlim _ (hν.cof_ord.symm ▸ hcard x)
      fun i ↦ ?_
    exact kuratowskiPair_mem_vonNeumann_of_isSuccLimit hlim (htr.mem_trans i.2 (hb x)) (ih i)

section InaccessibleClosure

open ZFSet.IsGrothendieckUniverse

variable {μ : Cardinal.{u}}

/-- `zfNatSet` belongs to `V_ μ.ord` for every strongly inaccessible cardinal `μ`. -/
theorem zfNatSet_mem_vonNeumann (hμ : μ.IsInaccessible) : zfNatSet.{u} ∈ V_ μ.ord := by
  exact hμ.omega_mem_vonNeumann_ord

/-- `zfFinSet n` belongs to `V_ μ.ord` for every strongly inaccessible cardinal `μ`. -/
theorem zfFinSet_mem_vonNeumann (hμ : μ.IsInaccessible) (n : ℕ) :
    zfFinSet.{u} n ∈ V_ μ.ord := by
  exact (ZFSet.isTransitive_vonNeumann μ.ord).mem_trans
    (ZFSet.mem_omega_iff.2 ⟨n, rfl⟩) hμ.omega_mem_vonNeumann_ord

/-- `V_ μ.ord` is closed under `zfSigmaSet` for strongly inaccessible `μ`. -/
theorem zfSigmaSet_mem_vonNeumann (hμ : μ.IsInaccessible) {a : ZFSet.{u}} {b : ↥a → ZFSet.{u}}
    (ha : a ∈ V_ μ.ord) (hb : ∀ x : ↥a, b x ∈ V_ μ.ord) : zfSigmaSet a b ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  exact iUnion_subtype_mem ha _ fun x ↦
    prod_mem (singleton_mem (isTransitive.mem_trans x.2 ha)) (hb x)

/-- `V_ μ.ord` is closed under `zfPiSet` for strongly inaccessible `μ`. -/
theorem zfPiSet_mem_vonNeumann (hμ : μ.IsInaccessible) {a : ZFSet.{u}} {b : ↥a → ZFSet.{u}}
    (ha : a ∈ V_ μ.ord) (hb : ∀ x : ↥a, b x ∈ V_ μ.ord) : zfPiSet a b ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  exact sep_mem _ (powerset_mem (zfSigmaSet_mem_vonNeumann hμ ha hb))

/-- `V_ μ.ord` is closed under `zfSumSet` for strongly inaccessible `μ`. -/
theorem zfSumSet_mem_vonNeumann (hμ : μ.IsInaccessible) {a b : ZFSet.{u}}
    (ha : a ∈ V_ μ.ord) (hb : b ∈ V_ μ.ord) : zfSumSet a b ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  have he : (∅ : ZFSet.{u}) ∈ V_ μ.ord :=
    empty_mem_of_nonempty ⟨_, hμ.omega_mem_vonNeumann_ord⟩
  exact union_mem (prod_mem (singleton_mem he) ha)
    (prod_mem (singleton_mem (singleton_mem he)) hb)

/-- `V_ μ.ord` is closed under `zfIdSet` for strongly inaccessible `μ`. -/
theorem zfIdSet_mem_vonNeumann (hμ : μ.IsInaccessible) {a : ZFSet.{u}} (x y : ↥a) :
    zfIdSet a x y ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  exact sep_mem _ (singleton_mem (empty_mem_of_nonempty ⟨_, hμ.omega_mem_vonNeumann_ord⟩))

/-- `V_ μ.ord` is closed under `zfWSet` for strongly inaccessible `μ`. -/
theorem zfWSet_mem_vonNeumann (hμ : μ.IsInaccessible) {a : ZFSet.{u}} {b : ↥a → ZFSet.{u}}
    (ha : a ∈ V_ μ.ord) (hb : ∀ x : ↥a, b x ∈ V_ μ.ord) : zfWSet a b ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  let S : ZFSet.{u} := insert a (⋃ x : ↥a, ({b x} : ZFSet.{u}))
  let T : ZFSet.{u} := S.transitiveClosure
  have hT_mem : T ∈ V_ μ.ord := transitiveClosure_mem <|
    insert_mem ha (iUnion_subtype_mem ha _ fun x ↦ singleton_mem (hb x))
  have hT_hered : T ∈ ZFSet.hereditarilyLT μ := by
    rwa [ZFSet.hereditarilyLT_of_isInaccessible hμ]
  let c₀ : Cardinal.{u} := max ℵ₀ (max T.rank.card T.card)
  have hc₀_lt : c₀ < μ := max_lt hμ.aleph0_lt <|
    max_lt (Cardinal.lt_ord.1 (ZFSet.mem_vonNeumann.1 hT_mem))
      (ZFSet.mem_hereditarilyLT_iff.1 hT_hered).2.card_lt
  let ν : Cardinal.{u} := Order.succ c₀
  have hν_lt : ν < μ := hμ.isStrongLimit.isSuccLimit.succ_lt hc₀_lt
  have hν_reg : ν.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hT_ν : T ∈ V_ ν.ord := ZFSet.mem_vonNeumann.2 <| Cardinal.lt_ord.2 <|
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (Order.lt_succ c₀)
  have hsub_S : S ⊆ T := ZFSet.subset_transitiveClosure S
  have hbx_T : ∀ x : ↥a, b x ∈ T := fun x ↦
    hsub_S (ZFSet.mem_insert_of_mem a (ZFSet.mem_iUnion.2 ⟨x, ZFSet.mem_singleton.2 rfl⟩))
  have htr_ν := ZFSet.isTransitive_vonNeumann ν.ord
  have hcard_ν : ∀ x : ↥a, (b x).card < ν := fun x ↦
    ((ZFSet.card_mono ((ZFSet.isTransitive_transitiveClosure S).subset_of_mem (hbx_T x))).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (Order.lt_succ c₀)
  have hsub_W : zfWSet a b ⊆ V_ ν.ord := fun z hz ↦ by
    obtain ⟨t, ht⟩ := ZFSet.mem_range.1 hz
    exact ht ▸ encodeW_mem_vonNeumann_of_regular hν_reg
      (htr_ν.mem_trans (hsub_S (ZFSet.mem_insert a _)) hT_ν)
      (fun x ↦ htr_ν.mem_trans (hbx_T x) hT_ν) hcard_ν t
  exact ZFSet.mem_vonNeumann.2 <|
    ((ZFSet.rank_mono hsub_W).trans_eq (ZFSet.rank_vonNeumann ν.ord)).trans_lt
      (Cardinal.ord_lt_ord.2 hν_lt)

/-- Canonical set-theoretic `TarskiUniverse` structure on `↥(V_ μ.ord)` for any strongly
inaccessible cardinal `μ`. -/
@[expose, instance_reducible]
noncomputable def inaccessibleTarskiUniverse (hμ : μ.IsInaccessible) :
    TarskiUniverse.{u + 1, u + 1} ↥(V_ μ.ord) where
  El a := ↥a.1
  natCode := ⟨zfNatSet, zfNatSet_mem_vonNeumann hμ⟩
  natEquiv := zfNatEquiv
  finCode n := ⟨zfFinSet n, zfFinSet_mem_vonNeumann hμ n⟩
  finEquiv := zfFinEquiv
  piCode a b := ⟨zfPiSet a.1 fun x ↦ (b x).1, zfPiSet_mem_vonNeumann hμ a.2 fun x ↦ (b x).2⟩
  piEquiv a b := zfPiEquiv a.1 fun x ↦ (b x).1
  sigmaCode a b := ⟨zfSigmaSet a.1 fun x ↦ (b x).1,
    zfSigmaSet_mem_vonNeumann hμ a.2 fun x ↦ (b x).2⟩
  sigmaEquiv a b := zfSigmaEquiv a.1 fun x ↦ (b x).1
  sumCode a b := ⟨zfSumSet a.1 b.1, zfSumSet_mem_vonNeumann hμ a.2 b.2⟩
  sumEquiv a b := zfSumEquiv a.1 b.1
  wCode a b := ⟨zfWSet a.1 fun x ↦ (b x).1, zfWSet_mem_vonNeumann hμ a.2 fun x ↦ (b x).2⟩
  wEquiv a b := zfWEquiv a.1 fun x ↦ (b x).1
  idCode a x y := ⟨zfIdSet a.1 x y, zfIdSet_mem_vonNeumann hμ x y⟩
  idRefl a x := (zfIdEquiv a.1 x x).symm (ULift.up (PLift.up rfl))
  idElim a C c {x y} d := by
    have hx : x = y := ((zfIdEquiv a.1 x y d).down).down
    subst hx
    have hd : d = (zfIdEquiv a.1 x x).symm (ULift.up (PLift.up rfl)) :=
      (zfIdEquiv a.1 x x).injective (Subsingleton.elim _ _)
    exact hd ▸ c x
  idElim_refl a C c v := rfl

/-- Canonical extensional identity structure on `inaccessibleTarskiUniverse hμ`. -/
@[expose, instance_reducible]
def inaccessibleHasExtensionalId (hμ : μ.IsInaccessible) :
    @HasExtensionalId.{u + 1, u + 1} ↥(V_ μ.ord) (inaccessibleTarskiUniverse hμ) :=
  @HasExtensionalId.mk ↥(V_ μ.ord) (inaccessibleTarskiUniverse hμ) fun a x y ↦ zfIdEquiv a.1 x y

@[simp]
lemma inaccessibleTarskiUniverse_el (hμ : μ.IsInaccessible) (a : ↥(V_ μ.ord)) :
    TarskiUniverse.El (self := inaccessibleTarskiUniverse hμ) a = ↥a.1 := by rfl

@[simp]
lemma inaccessibleTarskiUniverse_natCode_coe (hμ : μ.IsInaccessible) :
    (TarskiUniverse.natCode (self := inaccessibleTarskiUniverse hμ)).1 = zfNatSet := by rfl

@[simp]
lemma inaccessibleTarskiUniverse_finCode_coe (hμ : μ.IsInaccessible) (n : ℕ) :
    (TarskiUniverse.finCode (self := inaccessibleTarskiUniverse hμ) n).1 = zfFinSet n := by rfl

end InaccessibleClosure

/-- Unconditional realization of `inaccessibleTarskiUniverse` in `ZFSet.{u + 1}` via
`V_ Ordinal.univ` under standard Lean axioms. -/
theorem exists_inaccessible_vonNeumann_tarskiUniverse :
    ∃ μ : Cardinal.{u + 1}, ∃ _ : μ.IsInaccessible,
      Nonempty (TarskiUniverse.{u + 2, u + 2} ↥(V_ μ.ord)) := by
  let U : ZFSet.{u + 1} := V_ (Ordinal.univ.{u, u + 1})
  have hμ : U.card.IsInaccessible :=
    ZFSet.IsGrothendieckUniverse.isInaccessible_card_of_omega_mem
      ZFSet.omega_mem_vonNeumann_univ
  exact ⟨U.card, hμ, ⟨inaccessibleTarskiUniverse hμ⟩⟩

/-! ### 3. Stationary Inaccessible Reflection and `mahloUniverseOfIsMahlo` -/

/-- Small families `Fam ↥(V_ μ.ord)` with respect to `inaccessibleTarskiUniverse hμ`. -/
abbrev InaccFam {μ : Cardinal.{u}} (hμ : μ.IsInaccessible) : Type (u + 1) :=
  @Fam.{u + 1, u + 1} ↥(V_ μ.ord) (inaccessibleTarskiUniverse hμ)

/-- First-order universe operators `Fam ↥(V_ μ.ord) → Fam ↥(V_ μ.ord)` with respect to
`inaccessibleTarskiUniverse hμ`. -/
abbrev InaccFirstOrderOp {μ : Cardinal.{u}} (hμ : μ.IsInaccessible) : Type (u + 1) :=
  @FirstOrderOp.{u + 1, u + 1} ↥(V_ μ.ord) (inaccessibleTarskiUniverse hμ)

section Reflection

open ZFSet.IsGrothendieckUniverse

private lemma mem_of_kuratowskiPair_mem_of_isTransitive {V u v : ZFSet.{u}}
    (hV : V.IsTransitive) (hp : ZFSet.pair u v ∈ V) : u ∈ V ∧ v ∈ V := by
  have huv : ({u, v} : ZFSet.{u}) ∈ V := hV.mem_trans (by simp [ZFSet.pair]) hp
  exact ⟨hV.mem_trans (by simp) huv, hV.mem_trans (by simp) huv⟩

private noncomputable def encodeInaccFam {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (w : InaccFam hμ) : ZFSet.{u} :=
  ZFSet.pair w.1.1 (⋃ x : ↥w.1.1, ({ZFSet.pair x.1 (w.2 x).1} : ZFSet.{u}))

private lemma encodeInaccFam_injective {μ : Cardinal.{u}} (hμ : μ.IsInaccessible) :
    Function.Injective (encodeInaccFam hμ) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
  obtain ⟨ha, hsub⟩ := ZFSet.pair_injective hEq
  have ha' : a₁ = a₂ := Subtype.ext ha
  subst ha'
  congr
  funext x
  refine Subtype.ext ((pair_mem_iUnion_singleton_iff (fun y ↦ (b₂ y).1) x _).1 ?_).symm
  exact hsub ▸ (pair_mem_iUnion_singleton_iff (fun y ↦ (b₁ y).1) x _).2 rfl

private noncomputable def stageCodeSet (ξ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.prod (V_ ξ) ((ZFSet.prod (V_ ξ) (V_ ξ)).powerset)

private lemma stageCodeSet_mem_vonNeumann {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    {ξ : Ordinal.{u}} (hξ : ξ < μ.ord) : stageCodeSet ξ ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  have hv : V_ ξ ∈ V_ μ.ord := ZFSet.vonNeumann_mem_of_lt hξ
  exact prod_mem hv (powerset_mem (prod_mem hv hv))

private lemma encodeInaccFam_mem_stageCodeSet {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    {ξ : Ordinal.{u}} (w : InaccFam hμ) (ha : w.1.1 ∈ V_ ξ)
    (hb : ∀ x : ↥w.1.1, (w.2 x).1 ∈ V_ ξ) : encodeInaccFam hμ w ∈ stageCodeSet ξ := by
  refine ZFSet.pair_mem_prod.2 ⟨ha, ZFSet.mem_powerset.2 fun z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ := ZFSet.mem_iUnion.1 hz
  rw [ZFSet.mem_singleton.1 hx]
  exact ZFSet.pair_mem_prod.2 ⟨(ZFSet.isTransitive_vonNeumann ξ).mem_trans x.2 ha, hb x⟩

private noncomputable def encodeFamOut {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (v : InaccFam hμ) : ZFSet.{u} :=
  ZFSet.pair v.1.1 (⋃ c : ↥v.1.1, ({(v.2 c).1} : ZFSet.{u}))

private noncomputable def evalOpCode {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (f : InaccFirstOrderOp hμ) (z : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if hz : ∃ w : InaccFam hμ, encodeInaccFam hμ w = z then
    encodeFamOut hμ (f hz.choose)
  else ∅

private lemma evalOpCode_encodeInaccFam {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (f : InaccFirstOrderOp hμ) (w : InaccFam hμ) :
    evalOpCode hμ f (encodeInaccFam hμ w) = encodeFamOut hμ (f w) := by
  classical
  dsimp only [evalOpCode]
  split_ifs with hex
  · exact congrArg (fun w' ↦ encodeFamOut hμ (f w'))
      (encodeInaccFam_injective hμ hex.choose_spec)
  · exact (hex ⟨w, rfl⟩).elim

private lemma evalOpCode_mem_vonNeumann {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (f : InaccFirstOrderOp hμ) (z : ZFSet.{u}) : evalOpCode hμ f z ∈ V_ μ.ord := by
  classical
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  dsimp only [evalOpCode, encodeFamOut]
  split_ifs with hz
  · exact kuratowskiPair_mem (f hz.choose).1.2
      (iUnion_subtype_mem (f hz.choose).1.2 _ fun c ↦ singleton_mem ((f hz.choose).2 c).2)
  · exact empty_mem_of_nonempty ⟨_, hμ.omega_mem_vonNeumann_ord⟩

private noncomputable def opStageImage {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (f : InaccFirstOrderOp hμ) (ξ : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ z : ↥(stageCodeSet ξ), ({evalOpCode hμ f z.1} : ZFSet.{u})

private lemma opStageImage_mem_vonNeumann {μ : Cardinal.{u}} (hμ : μ.IsInaccessible)
    (f : InaccFirstOrderOp hμ) {ξ : Ordinal.{u}} (hξ : ξ < μ.ord) :
    opStageImage hμ f ξ ∈ V_ μ.ord := by
  let _ := hμ.isGrothendieckUniverse_vonNeumann_ord
  exact iUnion_subtype_mem (stageCodeSet_mem_vonNeumann hμ hξ) _ fun z ↦
    singleton_mem (evalOpCode_mem_vonNeumann hμ f z.1)

private lemma isClub_Ici_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    IsClub (Set.Ici a) :=
  ⟨dirSupClosed_iff_of_linearOrder.mpr fun _ hd ⟨_, hb⟩ _ hx ↦ (hd hb).trans (hx.1 hb),
    fun x ↦ ⟨max x a, Set.mem_Ici.mpr (le_max_right x a), le_max_left x a⟩⟩

private theorem exists_inaccessible_closed_under_op {κ : Cardinal.{u}}
    (hκ : Cardinal.IsMahlo κ) (f : InaccFirstOrderOp hκ.isInaccessible) :
    ∃ μ : Cardinal.{u}, μ < κ ∧ μ.IsInaccessible ∧
      ∀ w : InaccFam hκ.isInaccessible,
        w.1.1 ∈ V_ μ.ord → (∀ x : ↥w.1.1, (w.2 x).1 ∈ V_ μ.ord) →
          (f w).1.1 ∈ V_ μ.ord ∧ ∀ c : ↥(f w).1.1, ((f w).2 c).1 ∈ V_ μ.ord := by
  have hcof_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hκ.isRegular.cof_ord]
    exact hκ.aleph0_lt.ne'
  have : IsRegularCardinalOrder κ.ord.ToType :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.isRegular.cof_ord]⟩
  have hlim_κ : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  let step : κ.ord.ToType → κ.ord.ToType := fun y ↦
    let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm y).1
    have hξ : ξ < κ.ord := Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm y).2
    have himg := opStageImage_mem_vonNeumann hκ.isInaccessible f hξ
    have h1 : (opStageImage hκ.isInaccessible f ξ).rank + 1 < κ.ord :=
      hlim_κ.add_one_lt (ZFSet.mem_vonNeumann.1 himg)
    Ordinal.ToType.mk ⟨(opStageImage hκ.isInaccessible f ξ).rank + 1, Set.mem_Iio.mpr h1⟩
  have hDiag : IsClub {x : κ.ord.ToType | ∀ y < x, x ∈ Set.Ici (step y)} :=
    IsClub.diag hcof_ne fun y ↦ isClub_Ici_of_linearOrder (step y)
  obtain ⟨x, ⟨hθInit, hμInacc⟩, hxDiag⟩ := hκ.isStationary_isInaccessible hDiag
  set θ : Ordinal.{u} := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
  have hθ_lt : θ < κ.ord := Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm x).2
  let μ : Cardinal.{u} := θ.card
  refine ⟨μ, Cardinal.ord_lt_ord.mp (hθInit ▸ hθ_lt), hμInacc, fun w ha hb ↦ ?_⟩
  let _ := hμInacc.isGrothendieckUniverse_vonNeumann_ord
  have hlim_μ : Order.IsSuccLimit μ.ord := Cardinal.isSuccLimit_ord hμInacc.aleph0_lt.le
  let B : ZFSet.{u} := ⋃ i : ↥w.1.1, ({(w.2 i).1} : ZFSet.{u})
  have hB_mem : B ∈ V_ μ.ord := iUnion_subtype_mem ha _ fun i ↦ singleton_mem (hb i)
  let ξ : Ordinal.{u} := max (w.1.1.rank + 1) (B.rank + 1)
  have hξ_lt_θ : ξ < θ := hθInit ▸ max_lt
    (hlim_μ.add_one_lt (ZFSet.mem_vonNeumann.1 ha))
    (hlim_μ.add_one_lt (ZFSet.mem_vonNeumann.1 hB_mem))
  have ha_ξ : w.1.1 ∈ V_ ξ :=
    ZFSet.mem_vonNeumann.2 ((Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_left _ _))
  have hb_ξ : ∀ i : ↥w.1.1, (w.2 i).1 ∈ V_ ξ := fun i ↦
    ZFSet.mem_vonNeumann.2 <|
      (ZFSet.rank_lt_of_mem (ZFSet.mem_iUnion.2 ⟨i, ZFSet.mem_singleton.2 rfl⟩)).trans
        ((Order.lt_add_one_iff.2 le_rfl).trans_le (le_max_right _ _))
  let y : κ.ord.ToType := Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ_lt_θ.trans hθ_lt)⟩
  have hyx : y < x := by
    rw [← (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt, ← Subtype.coe_lt_coe]
    simpa [y, θ] using hξ_lt_θ
  have hrank_le : (opStageImage hκ.isInaccessible f ξ).rank + 1 ≤ θ := by
    have hle := Subtype.coe_le_coe.mpr
      ((Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le.mpr (hxDiag y hyx))
    simpa [step, y, θ] using hle
  have himg_mem : opStageImage hκ.isInaccessible f ξ ∈ V_ μ.ord :=
    ZFSet.mem_vonNeumann.2 (hθInit ▸ (Order.lt_add_one_iff.2 le_rfl).trans_le hrank_le)
  have htr_μ := ZFSet.isTransitive_vonNeumann μ.ord
  have hcode_mem : encodeInaccFam hκ.isInaccessible w ∈ stageCodeSet ξ :=
    encodeInaccFam_mem_stageCodeSet hκ.isInaccessible w ha_ξ hb_ξ
  have heval_in_img : evalOpCode hκ.isInaccessible f (encodeInaccFam hκ.isInaccessible w) ∈
      opStageImage hκ.isInaccessible f ξ :=
    ZFSet.mem_iUnion.2 ⟨⟨_, hcode_mem⟩, ZFSet.mem_singleton.2 rfl⟩
  have heval_mem : evalOpCode hκ.isInaccessible f (encodeInaccFam hκ.isInaccessible w) ∈
      V_ μ.ord := htr_μ.mem_trans heval_in_img himg_mem
  rw [evalOpCode_encodeInaccFam, encodeFamOut] at heval_mem
  obtain ⟨hfst, hsnd_union⟩ := mem_of_kuratowskiPair_mem_of_isTransitive htr_μ heval_mem
  exact ⟨hfst, fun c ↦ htr_μ.mem_trans (ZFSet.mem_iUnion.2 ⟨c, ZFSet.mem_singleton.2 rfl⟩)
    hsnd_union⟩

end Reflection

/-- Reflected strongly inaccessible cardinal `μ_f < κ` associated to a first-order universe
operator `f` on `↥(V_ κ.ord)` when `κ` is Mahlo. -/
noncomputable def mahloSubCard {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) : Cardinal.{u} :=
  (exists_inaccessible_closed_under_op hκ f).choose

/-- `mahloSubCard hκ f` is strictly less than `κ`. -/
theorem mahloSubCard_lt {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) : mahloSubCard hκ f < κ := by
  exact (exists_inaccessible_closed_under_op hκ f).choose_spec.1

/-- `mahloSubCard hκ f` is strongly inaccessible. -/
theorem mahloSubCard_isInaccessible {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) : (mahloSubCard hκ f).IsInaccessible := by
  exact (exists_inaccessible_closed_under_op hκ f).choose_spec.2.1

/-- First closure property of `V_ (mahloSubCard hκ f).ord` under `f`. -/
theorem mahloSubCard_closed_fst {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) (w : InaccFam hκ.isInaccessible)
    (ha : w.1.1 ∈ V_ (mahloSubCard hκ f).ord)
    (hb : ∀ x : ↥w.1.1, (w.2 x).1 ∈ V_ (mahloSubCard hκ f).ord) :
    (f w).1.1 ∈ V_ (mahloSubCard hκ f).ord := by
  exact ((exists_inaccessible_closed_under_op hκ f).choose_spec.2.2 w ha hb).1

/-- Second closure property of `V_ (mahloSubCard hκ f).ord` under `f`. -/
theorem mahloSubCard_closed_snd {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) (w : InaccFam hκ.isInaccessible)
    (ha : w.1.1 ∈ V_ (mahloSubCard hκ f).ord)
    (hb : ∀ x : ↥w.1.1, (w.2 x).1 ∈ V_ (mahloSubCard hκ f).ord) (c : ↥(f w).1.1) :
    ((f w).2 c).1 ∈ V_ (mahloSubCard hκ f).ord := by
  exact ((exists_inaccessible_closed_under_op hκ f).choose_spec.2.2 w ha hb).2 c

/-- Every element of the reflected stage `V_ (mahloSubCard hκ f).ord` belongs to `V_ κ.ord`. -/
theorem mem_vonNeumann_of_mem_mahloSubCard {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) {z : ZFSet.{u}}
    (hz : z ∈ V_ (mahloSubCard hκ f).ord) : z ∈ V_ κ.ord := by
  exact ZFSet.mem_vonNeumann.2
    ((ZFSet.mem_vonNeumann.1 hz).trans (Cardinal.ord_lt_ord.2 (mahloSubCard_lt hκ f)))

/-- Embeds a small family on `V_ (mahloSubCard hκ f).ord` into `InaccFam hκ.isInaccessible`. -/
@[expose]
def liftMahloSubFam {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) (a : ↥(V_ (mahloSubCard hκ f).ord))
    (b : ↥a.1 → ↥(V_ (mahloSubCard hκ f).ord)) : InaccFam hκ.isInaccessible :=
  ⟨⟨a.1, mem_vonNeumann_of_mem_mahloSubCard hκ f a.2⟩,
    fun x ↦ ⟨(b x).1, mem_vonNeumann_of_mem_mahloSubCard hκ f (b x).2⟩⟩

/-- Canonical set-theoretic model of Setzer's `MahloUniverse` on the cumulative stage
`↥(V_ κ.ord)` induced by any Mahlo cardinal `κ` (`Cardinal.IsMahlo κ`). -/
@[expose, instance_reducible]
noncomputable def mahloUniverseOfIsMahlo {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ) :
    MahloUniverse.{u + 1, u + 1} ↥(V_ κ.ord) where
  toTarskiUniverse := inaccessibleTarskiUniverse hκ.isInaccessible
  SubU f := ↥(V_ (mahloSubCard hκ f).ord)
  uCode f := ⟨V_ (mahloSubCard hκ f).ord,
    ZFSet.vonNeumann_mem_of_lt (Cardinal.ord_lt_ord.2 (mahloSubCard_lt hκ f))⟩
  uEquiv _ := Equiv.refl _
  decodeSub f z := ⟨z.1, mem_vonNeumann_of_mem_mahloSubCard hκ f z.2⟩
  subNat f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).natCode
  decodeSub_subNat _ := Subtype.ext rfl
  subFin f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).finCode
  decodeSub_subFin _ _ := Subtype.ext rfl
  subPi f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).piCode
  decodeSub_subPi _ _ _ := Subtype.ext rfl
  subSigma f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).sigmaCode
  decodeSub_subSigma _ _ _ := Subtype.ext rfl
  subSum f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).sumCode
  decodeSub_subSum _ _ _ := Subtype.ext rfl
  subW f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).wCode
  decodeSub_subW _ _ _ := Subtype.ext rfl
  subId f := (inaccessibleTarskiUniverse (mahloSubCard_isInaccessible hκ f)).idCode
  decodeSub_subId _ _ _ _ := Subtype.ext rfl
  res0 f a b :=
    ⟨(f (liftMahloSubFam hκ f a b)).1.1,
      mahloSubCard_closed_fst hκ f (liftMahloSubFam hκ f a b) a.2 fun x ↦ (b x).2⟩
  decodeSub_res0 _ _ _ := Subtype.ext rfl
  res1 f a b c :=
    ⟨((f (liftMahloSubFam hκ f a b)).2 c).1,
      mahloSubCard_closed_snd hκ f (liftMahloSubFam hκ f a b) a.2 (fun x ↦ (b x).2) c⟩
  decodeSub_res1 f a b c := by
    let w := liftMahloSubFam hκ f a b
    let h0 := mahloSubCard_closed_fst hκ f w a.2 fun x ↦ (b x).2
    have hres0 :
        (⟨(f w).1.1, mem_vonNeumann_of_mem_mahloSubCard hκ f h0⟩ : ↥(V_ κ.ord)) = (f w).1 :=
      Subtype.ext rfl
    have hp : congrArg (fun z : ↥(V_ κ.ord) ↦ ↥z.1) hres0 = rfl := Subsingleton.elim _ rfl
    change (⟨((f w).2 c).1, _⟩ : ↥(V_ κ.ord)) =
      (f w).2 (Equiv.cast (congrArg (fun z : ↥(V_ κ.ord) ↦ ↥z.1) hres0) c)
    rw [hp]
    exact Subtype.ext rfl

/-- Typeclass instance of `MahloUniverse` on `↥(V_ κ.ord)` when `Fact (Cardinal.IsMahlo κ)`
is available. -/
noncomputable instance instMahloUniverseVonNeumann (κ : Cardinal.{u})
    [hκ : Fact (Cardinal.IsMahlo κ)] :
    MahloUniverse.{u + 1, u + 1} ↥(V_ κ.ord) :=
  mahloUniverseOfIsMahlo hκ.out

/-- Typeclass instance of `HasExtensionalId` on `↥(V_ κ.ord)` when `Fact (Cardinal.IsMahlo κ)`
is available. -/
noncomputable instance instHasExtensionalIdVonNeumann (κ : Cardinal.{u})
    [hκ : Fact (Cardinal.IsMahlo κ)] :
    HasExtensionalId.{u + 1, u + 1} ↥(V_ κ.ord) :=
  inaccessibleHasExtensionalId hκ.out.isInaccessible

/-! ### 4. Set-Theoretic Properties of Reflected Subuniverses and `uMahlo` -/

section MahloModelProperties

variable {κ : Cardinal.{u}}

@[simp]
lemma mahloUniverseOfIsMahlo_uCode_coe (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) :
    (MahloUniverse.uCode (self := mahloUniverseOfIsMahlo hκ) f).1 =
      V_ (mahloSubCard hκ f).ord := by rfl

@[simp]
lemma mahloUniverseOfIsMahlo_decodeSub_coe (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) (z : ↥(V_ (mahloSubCard hκ f).ord)) :
    (MahloUniverse.decodeSub (self := mahloUniverseOfIsMahlo hκ) f z).1 = z.1 := by rfl

/-- In `mahloUniverseOfIsMahlo hκ`, the subuniverse decoding map `decodeSub f` is injective for
every first-order operator `f`. -/
theorem mahloUniverseOfIsMahlo_decodeSub_injective (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) :
    Function.Injective (MahloUniverse.decodeSub (self := mahloUniverseOfIsMahlo hκ) f) := by
  intro x y hEq
  exact Subtype.ext (congrArg (fun z : ↥(V_ κ.ord) ↦ z.1) hEq)

/-- Every reflected subuniverse code `(uCode f).1` in `mahloUniverseOfIsMahlo hκ` is an
uncountable Grothendieck universe strictly belonging to `V_ κ.ord`. -/
theorem mahloUniverseOfIsMahlo_uCode_isGrothendieckUniverse (hκ : Cardinal.IsMahlo κ)
    (f : InaccFirstOrderOp hκ.isInaccessible) :
    ZFSet.IsGrothendieckUniverse
        (MahloUniverse.uCode (self := mahloUniverseOfIsMahlo hκ) f).1 ∧
      ZFSet.omega.{u} ∈ (MahloUniverse.uCode (self := mahloUniverseOfIsMahlo hκ) f).1 := by
  rw [mahloUniverseOfIsMahlo_uCode_coe]
  exact ⟨(mahloSubCard_isInaccessible hκ f).isGrothendieckUniverse_vonNeumann_ord,
    (mahloSubCard_isInaccessible hκ f).omega_mem_vonNeumann_ord⟩

/-- Evaluated in `mahloUniverseOfIsMahlo hκ`, the higher-order universe operator `uMahlo zv xy`
returns a genuine uncountable Grothendieck universe `V_ μ.ord ∈ V_ κ.ord` containing the base
set `xy.1.1` and every fiber set `(xy.2 c).1`. -/
theorem mahloUniverseOfIsMahlo_uMahlo_isGrothendieckUniverse (hκ : Cardinal.IsMahlo κ)
    (zv : @FamOp.{u + 1, u + 1} ↥(V_ κ.ord) (inaccessibleTarskiUniverse hκ.isInaccessible))
    (xy : InaccFam hκ.isInaccessible) :
    let u := @uMahlo.{u + 1, u + 1} ↥(V_ κ.ord) (mahloUniverseOfIsMahlo hκ) zv xy
    ZFSet.IsGrothendieckUniverse u.1.1 ∧
      ZFSet.omega.{u} ∈ u.1.1 ∧
      xy.1.1 ∈ u.1.1 ∧
      ∀ c : ↥xy.1.1, (xy.2 c).1 ∈ u.1.1 := by
  let _ : MahloUniverse.{u + 1, u + 1} ↥(V_ κ.ord) := mahloUniverseOfIsMahlo hκ
  let f := fMahlo zv.1 zv.2 xy.1 xy.2
  obtain ⟨hGroth, hOmega⟩ := mahloUniverseOfIsMahlo_uCode_isGrothendieckUniverse hκ f
  let d := MahloUniverse.emptySubFamily f
  let w : InaccFam hκ.isInaccessible :=
    ⟨MahloUniverse.decodeSub f d.1, fun x ↦ MahloUniverse.decodeSub f (d.2 x)⟩
  have hBranch : ∀ q : HMahloDom zv.1 zv.2 xy.1 w,
      (hMahlo zv.1 zv.2 xy.1 xy.2 w q).1 ∈ (uMahlo zv xy).1.1 := fun q ↦ by
    let idx := (fMahloDomEquiv zv.1 zv.2 xy.1 w).symm q
    let code : MahloUniverse.SubU f := MahloUniverse.res1Of f d.1 d.2 idx
    have hEq : MahloUniverse.decodeSub f code = hMahlo zv.1 zv.2 xy.1 xy.2 w q :=
      (MahloUniverse.decodeSub_res1Of f d.1 d.2 idx).trans
        (fMahlo_snd_symm zv.1 zv.2 xy.1 xy.2 w q)
    have hval : code.1 = (hMahlo zv.1 zv.2 xy.1 xy.2 w q).1 :=
      congrArg (fun z : ↥(V_ κ.ord) ↦ z.1) hEq
    exact hval ▸ code.2
  exact ⟨hGroth, hOmega, hBranch (.inl (.inl (.inl 0))),
    fun c ↦ hBranch (.inl (.inl (.inr c)))⟩

/-- Evaluated in `mahloUniverseOfIsMahlo hκ`, `superUniverseOp` produces a strictly nested pair
of strongly inaccessible cumulative stages `V_ μ₁.ord ∈ V_ μ₂.ord ∈ V_ κ.ord` (`μ₁ < μ₂ < κ`). -/
theorem mahloUniverseOfIsMahlo_superUniverse_strict_chain (hκ : Cardinal.IsMahlo κ) :
    ∃ μ₁ μ₂ : Cardinal.{u},
      μ₁ < μ₂ ∧ μ₂ < κ ∧ μ₁.IsInaccessible ∧ μ₂.IsInaccessible ∧
        V_ μ₁.ord ∈ V_ μ₂.ord ∧ V_ μ₂.ord ∈ V_ κ.ord := by
  let _ : MahloUniverse.{u + 1, u + 1} ↥(V_ κ.ord) := mahloUniverseOfIsMahlo hκ
  let g : InaccFirstOrderOp hκ.isInaccessible := superUniverseOp (M := ↥(V_ κ.ord))
  let μ₂ := mahloSubCard hκ g
  let d := MahloUniverse.emptySubFamily g
  let w : InaccFam hκ.isInaccessible :=
    ⟨MahloUniverse.decodeSub g d.1, fun v ↦ MahloUniverse.decodeSub g (d.2 v)⟩
  let f₁ : InaccFirstOrderOp hκ.isInaccessible := fun _ ↦ w
  let μ₁ := mahloSubCard hκ f₁
  have hcode : MahloUniverse.decodeSub g (MahloUniverse.res0 g d.1 d.2) =
      MahloUniverse.uCode f₁ := decodeSub_superUniverse_res0 d.1 d.2
  have hval : (MahloUniverse.res0 g d.1 d.2).1 = V_ μ₁.ord :=
    congrArg (fun z : ↥(V_ κ.ord) ↦ z.1) hcode
  have hmem₁₂ : V_ μ₁.ord ∈ V_ μ₂.ord := hval ▸ (MahloUniverse.res0 g d.1 d.2).2
  have hord_lt : μ₁.ord < μ₂.ord := by
    simpa [ZFSet.rank_vonNeumann] using ZFSet.mem_vonNeumann.1 hmem₁₂
  exact ⟨μ₁, μ₂, Cardinal.ord_lt_ord.1 hord_lt, mahloSubCard_lt hκ g,
    mahloSubCard_isInaccessible hκ f₁, mahloSubCard_isInaccessible hκ g,
    hmem₁₂, ZFSet.vonNeumann_mem_of_lt (Cardinal.ord_lt_ord.2 (mahloSubCard_lt hκ g))⟩

end MahloModelProperties

end Papers.arxiv_2402_15074
