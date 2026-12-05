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

public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.DirectedInverseSystem
public import Papers.arxiv_2407_00220.FactorSystem

/-!
# Direct and Inverse Factor Systems and Natural-Number Stage Systems

This module formalizes Examples `\label{dirinvex}` and `\label{natex}` from Section 2.1 of
Matthias Eberl, *A Reflection Principle for Potential Infinite Models of Type Theory*
(`arXiv:2407.00220v1`), stated directly on Mathlib's `DirectedSystem`, `InverseSystem`, and
positive natural numbers `ℕ+` (`PNat`).

## Main declarations

- `directToSystem`, `directToPrefactorSystem`, `directToCompEmb`,
  `directFactorSystemOfDirectedSystem`:
  every Mathlib `DirectedSystem F emb` over a directed preorder induces a direct prefactor system
  with coherent `≍`-embeddings, and induces a direct factor system when paired with `≍`-projections
  forming an embedding-projection pair (Example `\label{dirinvex}`).
- `inverseToSystem`, `inverseToPrefactorSystem`, `inverseToCompProj`,
  `inverseFactorSystemOfInverseSystem`: every Mathlib `InverseSystem proj` satisfies `(Fun)` and
  induces a standard inverse factor system when paired with `≍`-embeddings forming an
  embedding-projection pair (Example `\label{dirinvex}`).
- `finStage`, `natEmb`, `natProj`, `instDirectedSystemFinStage`, `instInverseSystemFinStage`,
  `natDirectFactorSystem`, `natInverseFactorSystem`, and `natBothFactorSystem`: the three factor
  systems on `(Fin i.1)_{i ∈ ℕ+}` and their directness, inverseness, standardness, and stability
  properties (Example `\label{natex}`).

## Source correspondence

- Example `\label{dirinvex}` (Section 2.1): `directToSystem`, `directSystem_consistent_iff`,
  `directToPrefactorSystem`, `directToCompEmb`, `directSystem_isCoherentEmb`,
  `directToPrefactorWithEmb`, `directSystem_isDirect`, `directSystem_isCoherentProj_of_pair`,
  `directFactorSystemOfDirectedSystem`, `directFactorSystemOfDirectedSystem_isDirect`,
  `inverseToSystem`, `inverseSystem_isStandard`, `inverseToPrefactorSystem`, `inverseToCompProj`,
  `inverseSystem_isCoherentProj`, `inverseToPrefactorWithProj`, `inverseSystem_isInverse`,
  `inverseSystem_isCoherentEmb_of_pair`, `inverseFactorSystemOfInverseSystem`,
  `inverseFactorSystemOfInverseSystem_isInverse`,
  `inverseFactorSystemOfInverseSystem_isStandard`.
- Example `\label{natex}` (Section 2.1): `finStage`, `natEmb`, `natProj`,
  `instDirectedSystemFinStage`, `instInverseSystemFinStage`, `natDirectFactorSystem`,
  `natDirectFactorSystem_isDirect`, `natDirectFactorSystem_isStandard`,
  `natDirectFactorSystem_isStable`, `natInverseFactorSystem`, `natInverseFactorSystem_isInverse`,
  `natInverseFactorSystem_isStandard`, `natInverseFactorSystem_isStable`,
  `natBothFactorSystem`, `natBothFactorSystem_isDirect`, `natBothFactorSystem_isInverse`,
  `natBothFactorSystem_isStable`, `natBothFactorSystem_not_isStandard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

/-! ### Direct and Inverse Systems as Factor Systems -/

section DirectedSystem

variable {I : Type*} [Preorder I] (F : I → Type*) (emb : ∀ ⦃i i' : I⦄, i ≤ i' → F i → F i')

/-- The system induced by transition embeddings `emb`, where `a' ↦ a` iff
`emb_{i,i''}(a) = emb_{i',i''}(a')` for some upper stage `i'' ≥ i, i'`. -/
@[reducible]
def directToSystem : System I where
  carrier := F
  pmap {i' i} _ a' a :=
    ∃ (i'' : I) (hi : i ≤ i'') (hi' : i' ≤ i''), emb hi a = emb hi' a'
  pmap_refl i _ := ⟨i, le_refl i, le_refl i, rfl⟩

section IsDirected

variable [_root_.DirectedSystem F emb] [IsDirectedOrder I]

/-- In a Mathlib `DirectedSystem` over a directed preorder, `a ≍ b` iff `a` and `b` have a common
image under transition embeddings at some upper stage `i'' ≥ i, j`. -/
theorem directSystem_consistent_iff {i j : I} (a : F i) (b : F j) :
    (directToSystem F emb).Consistent a b ↔
      ∃ (i'' : I) (hi : i ≤ i'') (hj : j ≤ i''), emb hi a = emb hj b := by
  constructor
  · rintro ⟨i', _, _, a', ⟨k₁, hik₁, hi'k₁, h₁⟩, ⟨k₂, hjk₂, hi'k₂, h₂⟩⟩
    obtain ⟨i'', hk₁, hk₂⟩ := exists_ge_ge k₁ k₂
    refine ⟨i'', le_trans hik₁ hk₁, le_trans hjk₂ hk₂, ?_⟩
    calc
      emb (le_trans hik₁ hk₁) a = emb hk₁ (emb hik₁ a) :=
        (_root_.DirectedSystem.map_map (f := emb) hik₁ hk₁ a).symm
      _ = emb hk₁ (emb hi'k₁ a') := by rw [h₁]
      _ = emb (le_trans hi'k₁ hk₁) a' := _root_.DirectedSystem.map_map (f := emb) hi'k₁ hk₁ a'
      _ = emb (le_trans hi'k₂ hk₂) a' := rfl
      _ = emb hk₂ (emb hi'k₂ a') := (_root_.DirectedSystem.map_map (f := emb) hi'k₂ hk₂ a').symm
      _ = emb hk₂ (emb hjk₂ b) := by rw [h₂]
      _ = emb (le_trans hjk₂ hk₂) b := _root_.DirectedSystem.map_map (f := emb) hjk₂ hk₂ b
  · rintro ⟨i'', hi, hj, hab⟩
    refine ⟨i'', hi, hj, emb hj b, ?_, ?_⟩
    · exact ⟨i'', hi, le_refl i'', by rw [_root_.DirectedSystem.map_self (f := emb), hab]⟩
    · exact ⟨i'', hj, le_refl i'', by rw [_root_.DirectedSystem.map_self (f := emb)]⟩

/-- Consistency `≍` across arbitrary stages in a `DirectedSystem` over a directed preorder is
transitive. -/
theorem directSystem_consistent_trans {i j k : I} {a : F i} {b : F j} {c : F k}
    (hab : (directToSystem F emb).Consistent a b)
    (hbc : (directToSystem F emb).Consistent b c) :
    (directToSystem F emb).Consistent a c := by
  rw [directSystem_consistent_iff F emb] at hab hbc ⊢
  obtain ⟨u₁, hiu₁, hju₁, e₁⟩ := hab
  obtain ⟨u₂, hju₂, hku₂, e₂⟩ := hbc
  obtain ⟨u, hu₁u, hu₂u⟩ := exists_ge_ge u₁ u₂
  refine ⟨u, le_trans hiu₁ hu₁u, le_trans hku₂ hu₂u, ?_⟩
  calc
    emb (le_trans hiu₁ hu₁u) a = emb hu₁u (emb hiu₁ a) :=
      (_root_.DirectedSystem.map_map (f := emb) hiu₁ hu₁u a).symm
    _ = emb hu₁u (emb hju₁ b) := by rw [e₁]
    _ = emb (le_trans hju₁ hu₁u) b := _root_.DirectedSystem.map_map (f := emb) hju₁ hu₁u b
    _ = emb (le_trans hju₂ hu₂u) b := rfl
    _ = emb hu₂u (emb hju₂ b) := (_root_.DirectedSystem.map_map (f := emb) hju₂ hu₂u b).symm
    _ = emb hu₂u (emb hku₂ c) := by rw [e₂]
    _ = emb (le_trans hku₂ hu₂u) c := _root_.DirectedSystem.map_map (f := emb) hku₂ hu₂u c

/-- Every `DirectedSystem` over a directed preorder yields a prefactor system `(M_I, ↦)`. -/
@[reducible]
def directToPrefactorSystem : PrefactorSystem I where
  toSystem := directToSystem F emb
  consistent_iff_pmap {_ _} _ a' a := by
    rw [directSystem_consistent_iff F emb]
    exact ⟨fun ⟨i'', hi', hi, h⟩ ↦ ⟨i'', hi, hi', h.symm⟩,
      fun ⟨i'', hi, hi', h⟩ ↦ ⟨i'', hi', hi, h.symm⟩⟩

/-- The transition embeddings of a `DirectedSystem` form `≍`-embeddings (`CompEmb`). -/
def directToCompEmb : CompEmb (directToSystem F emb) where
  emb h a := emb h a
  map_consistent {_ i'} h {a b} hab := by
    rw [directSystem_consistent_iff F emb] at hab ⊢
    obtain ⟨i'', hi, hj, heq⟩ := hab
    obtain ⟨k, hi''k, hi'k⟩ := exists_ge_ge i'' i'
    refine ⟨k, hi'k, hi'k, ?_⟩
    calc
      emb hi'k (emb h a) = emb (le_trans h hi'k) a :=
        _root_.DirectedSystem.map_map (f := emb) h hi'k a
      _ = emb (le_trans hi hi''k) a := rfl
      _ = emb hi''k (emb hi a) := (_root_.DirectedSystem.map_map (f := emb) hi hi''k a).symm
      _ = emb hi''k (emb hj b) := by rw [heq]
      _ = emb (le_trans hj hi''k) b := _root_.DirectedSystem.map_map (f := emb) hj hi''k b
      _ = emb (le_trans h hi'k) b := rfl
      _ = emb hi'k (emb h b) := (_root_.DirectedSystem.map_map (f := emb) h hi'k b).symm
  emb_refl i a := by
    rw [_root_.DirectedSystem.map_self (f := emb)]
    exact (directToSystem F emb).consistent_refl a
  emb_trans h₁ h₂ a := by
    rw [_root_.DirectedSystem.map_map (f := emb)]
    exact (directToSystem F emb).consistent_refl _

@[simp]
theorem directToCompEmb_emb {i i' : I} (h : i ≤ i') (a : F i) :
    (directToCompEmb F emb).emb h a = emb h a :=
  rfl

/-- The transition embeddings of a `DirectedSystem` satisfy coherence `(Emb)`. -/
theorem directSystem_isCoherentEmb : IsCoherentEmb (directToCompEmb F emb) := by
  intro i i' i'' _ h₂ a' a ⟨k, hik, hi'k, heq⟩
  obtain ⟨m, hkm, hi''m⟩ := exists_ge_ge k i''
  refine ⟨m, le_trans hik hkm, hi''m, ?_⟩
  calc
    emb (le_trans hik hkm) a = emb hkm (emb hik a) :=
      (_root_.DirectedSystem.map_map (f := emb) hik hkm a).symm
    _ = emb hkm (emb hi'k a') := by rw [heq]
    _ = emb (le_trans hi'k hkm) a' := _root_.DirectedSystem.map_map (f := emb) hi'k hkm a'
    _ = emb (le_trans h₂ hi''m) a' := rfl
    _ = emb hi''m (emb h₂ a') := (_root_.DirectedSystem.map_map (f := emb) h₂ hi''m a').symm

/-- View a `DirectedSystem` over a directed preorder as a prefactor system with embeddings. -/
@[reducible]
def directToPrefactorWithEmb : PrefactorWithEmb I where
  toPrefactorSystem := directToPrefactorSystem F emb
  emb := directToCompEmb F emb
  coherent_emb := directSystem_isCoherentEmb F emb

/-- Every `DirectedSystem` satisfies directness `(Dir)`. -/
theorem directSystem_isDirect : IsDirect (directToPrefactorWithEmb F emb) := by
  intro i i' h a' a
  constructor
  · intro hp
    have h1 : (directToSystem F emb).Consistent a' a :=
      ((directToPrefactorSystem F emb).consistent_iff_pmap h a' a).mpr hp
    have h2 : (directToSystem F emb).Consistent a (emb h a) :=
      (directToSystem F emb).consistent_symm
        ((directToSystem F emb).consistent_of_pmap
          (IsCoherentEmb.pmap_emb_self (directSystem_isCoherentEmb F emb) h a))
    exact directSystem_consistent_trans F emb h1 h2
  · intro hc
    have h2 : (directToSystem F emb).Consistent (emb h a) a :=
      (directToSystem F emb).consistent_of_pmap
        (IsCoherentEmb.pmap_emb_self (directSystem_isCoherentEmb F emb) h a)
    exact ((directToPrefactorSystem F emb).consistent_iff_pmap h a' a).mp
      (directSystem_consistent_trans F emb hc h2)

/-- Any `≍`-projections forming an embedding-projection pair with `directToCompEmb F emb` are
automatically coherent `(Proj)`. -/
theorem directSystem_isCoherentProj_of_pair (proj : CompProj (directToSystem F emb))
    (hpair : CompEmbProjPair (directToCompEmb F emb) proj) : IsCoherentProj proj := by
  intro i i' i'' h₁ h₂ a'' a hp
  have h1 : (directToSystem F emb).Consistent a'' (emb (le_trans h₁ h₂) a) :=
    (directSystem_isDirect F emb (le_trans h₁ h₂) a'' a).mp hp
  have h2 : (directToSystem F emb).Consistent (emb h₂ (emb h₁ a)) (emb (le_trans h₁ h₂) a) :=
    (directToCompEmb F emb).emb_trans h₁ h₂ a
  have h3 : (directToSystem F emb).Consistent a'' (emb h₂ (emb h₁ a)) :=
    directSystem_consistent_trans F emb h1 ((directToSystem F emb).consistent_symm h2)
  have h4 : (directToSystem F emb).Consistent
      (proj.proj h₂ a'') (proj.proj h₂ (emb h₂ (emb h₁ a))) :=
    proj.map_consistent h₂ h3
  have h5 : (directToSystem F emb).Consistent (proj.proj h₂ (emb h₂ (emb h₁ a))) (emb h₁ a) :=
    hpair h₂ (emb h₁ a)
  have h6 : (directToSystem F emb).Consistent (emb h₁ a) a :=
    (directToSystem F emb).consistent_of_pmap
      (IsCoherentEmb.pmap_emb_self (directSystem_isCoherentEmb F emb) h₁ a)
  exact ((directToPrefactorSystem F emb).consistent_iff_pmap h₁ _ a).mp
    (directSystem_consistent_trans F emb (directSystem_consistent_trans F emb h4 h5) h6)

/-- Construct a direct factor system from a Mathlib `DirectedSystem F emb` and `≍`-projections
`proj` forming a `≍`-embedding-projection pair (Example `\label{dirinvex}`). -/
@[reducible]
noncomputable def directFactorSystemOfDirectedSystem (proj : CompProj (directToSystem F emb))
    (hpair : CompEmbProjPair (directToCompEmb F emb) proj) : FactorSystem I where
  toPrefactorSystem := directToPrefactorSystem F emb
  emb := directToCompEmb F emb
  proj := proj
  coherent_emb := directSystem_isCoherentEmb F emb
  coherent_proj := directSystem_isCoherentProj_of_pair F emb proj hpair
  emb_proj_pair := hpair

/-- The factor system induced by a `DirectedSystem` is direct. -/
theorem directFactorSystemOfDirectedSystem_isDirect (proj : CompProj (directToSystem F emb))
    (hpair : CompEmbProjPair (directToCompEmb F emb) proj) :
    IsDirect (directFactorSystemOfDirectedSystem F emb proj hpair).toPrefactorWithEmb :=
  directSystem_isDirect F emb

end IsDirected

end DirectedSystem

section InverseSystem

variable {I : Type*} [Preorder I] (F : I → Type*) (proj : ∀ ⦃i i' : I⦄, i ≤ i' → F i' → F i)
  [_root_.InverseSystem proj]

/-- The system induced by an `InverseSystem` `proj`, where `a' ↦ a` iff `proj_{i',i}(a') = a`. -/
@[reducible]
def inverseToSystem : System I where
  carrier := F
  pmap h a' a := proj h a' = a
  pmap_refl _ a := _root_.InverseSystem.map_self (f := proj) a

/-- Every `InverseSystem` satisfies standardness `(Fun)` (Example `\label{dirinvex}`). -/
theorem inverseSystem_isStandard : (inverseToSystem F proj).IsStandard := by
  intro i a b
  refine ⟨⟨?_, fun hp ↦ (inverseToSystem F proj).consistent_of_pmap hp⟩, ?_⟩
  · rintro ⟨_, hi₁, hi₂, a', ha, hb⟩
    change proj hi₁ a' = a at ha
    change proj hi₂ a' = b at hb
    change proj (le_refl i) a = b
    rw [_root_.InverseSystem.map_self (f := proj), ← ha, ← hb]
  · change proj (le_refl i) a = b ↔ a = b
    rw [_root_.InverseSystem.map_self (f := proj)]

/-- Every `InverseSystem` induces a prefactor system `(M_I, ↦)`. -/
@[reducible]
def inverseToPrefactorSystem : PrefactorSystem I where
  toSystem := inverseToSystem F proj
  consistent_iff_pmap {_ _} h a' a := by
    constructor
    · rintro ⟨_, hi', hi, a'', ha', ha⟩
      change proj hi' a'' = a' at ha'
      change proj hi a'' = a at ha
      change proj h a' = a
      rw [← ha', _root_.InverseSystem.map_map (f := proj), ← ha]
    · exact fun hp ↦ (inverseToSystem F proj).consistent_of_pmap hp

/-- The transition projections of an `InverseSystem` form `≍`-projections (`CompProj`). -/
def inverseToCompProj : CompProj (inverseToSystem F proj) where
  proj h a' := proj h a'
  map_consistent {_ _} h {_ _} hab := by
    rw [(inverseSystem_isStandard F proj).consistent_iff_eq] at hab ⊢
    exact congrArg (proj h) hab
  proj_refl _ a := by
    rw [_root_.InverseSystem.map_self (f := proj)]
    exact (inverseToSystem F proj).consistent_refl a
  proj_trans h₁ h₂ a'' := by
    rw [_root_.InverseSystem.map_map (f := proj)]
    exact (inverseToSystem F proj).consistent_refl _

@[simp]
theorem inverseToCompProj_proj {i i' : I} (h : i ≤ i') (a' : F i') :
    (inverseToCompProj F proj).proj h a' = proj h a' :=
  rfl

/-- The transition projections of an `InverseSystem` satisfy coherence `(Proj)`. -/
theorem inverseSystem_isCoherentProj : IsCoherentProj (inverseToCompProj F proj) := by
  intro _ _ _ h₁ h₂ a'' a hp
  change proj (le_trans h₁ h₂) a'' = a at hp
  change proj h₁ (proj h₂ a'') = a
  rw [_root_.InverseSystem.map_map (f := proj), hp]

/-- View an `InverseSystem` as a prefactor system with projections. -/
@[reducible]
def inverseToPrefactorWithProj : PrefactorWithProj I where
  toPrefactorSystem := inverseToPrefactorSystem F proj
  proj := inverseToCompProj F proj
  coherent_proj := inverseSystem_isCoherentProj F proj

/-- Every `InverseSystem` satisfies inverseness `(Inv)`. -/
theorem inverseSystem_isInverse : IsInverse (inverseToPrefactorWithProj F proj) := by
  intro _ _ _ _ _
  exact (inverseSystem_isStandard F proj).consistent_iff_eq.symm

/-- Any `≍`-embeddings forming an embedding-projection pair with `inverseToCompProj F proj` are
automatically coherent `(Emb)`. -/
theorem inverseSystem_isCoherentEmb_of_pair (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj)) : IsCoherentEmb emb := by
  intro _ _ _ h₁ h₂ a' a hp
  change proj h₁ a' = a at hp
  change proj (le_trans h₁ h₂) (emb.emb h₂ a') = a
  have hsec : proj h₂ (emb.emb h₂ a') = a' :=
    (inverseSystem_isStandard F proj).consistent_iff_eq.mp (hpair h₂ a')
  rw [← _root_.InverseSystem.map_map (f := proj) h₁ h₂, hsec, hp]

/-- Construct an inverse factor system from a Mathlib `InverseSystem proj` and `≍`-embeddings `emb`
forming a `≍`-embedding-projection pair (Example `\label{dirinvex}`). -/
@[reducible]
noncomputable def inverseFactorSystemOfInverseSystem (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj)) : FactorSystem I where
  toPrefactorSystem := inverseToPrefactorSystem F proj
  emb := emb
  proj := inverseToCompProj F proj
  coherent_emb := inverseSystem_isCoherentEmb_of_pair F proj emb hpair
  coherent_proj := inverseSystem_isCoherentProj F proj
  emb_proj_pair := hpair

/-- The factor system induced by an `InverseSystem` is inverse. -/
theorem inverseFactorSystemOfInverseSystem_isInverse (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj)) :
    IsInverse (inverseFactorSystemOfInverseSystem F proj emb hpair).toPrefactorWithProj :=
  inverseSystem_isInverse F proj

/-- The factor system induced by an `InverseSystem` is standard. -/
theorem inverseFactorSystemOfInverseSystem_isStandard (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj)) :
    (inverseFactorSystemOfInverseSystem F proj emb hpair).toSystem.IsStandard :=
  inverseSystem_isStandard F proj

end InverseSystem

/-! ### Three Factor Systems on Finite Initial Segments of `ℕ` -/

/-- Stage carrier `ℕ_i = Fin i.1 = {0, ..., i - 1}` for `i ∈ ℕ+`. -/
abbrev finStage (i : ℕ+) : Type := Fin i.1

/-- Canonical inclusion `emb_{i,i'} : Fin i.1 → Fin i'.1`, `n ↦ n` for `i ≤ i'` in `ℕ+`. -/
def natEmb ⦃i i' : ℕ+⦄ (h : i ≤ i') (n : Fin i.1) : Fin i'.1 :=
  ⟨n.1, lt_of_lt_of_le n.2 h⟩

/-- Canonical truncation projection `proj_{i',i} : Fin i'.1 → Fin i.1`, `n ↦ min(n, i - 1)`
for `i ≤ i'` in `ℕ+`. -/
def natProj ⦃i i' : ℕ+⦄ (_ : i ≤ i') (n : Fin i'.1) : Fin i.1 :=
  ⟨min n.1 (i.1 - 1), by have hi := i.2; omega⟩

/-- Value of `natEmb h n` is `n.1`. -/
@[simp]
theorem natEmb_val {i i' : ℕ+} (h : i ≤ i') (n : Fin i.1) :
    (natEmb h n).1 = n.1 :=
  rfl

/-- Value of `natProj h n` is `min n.1 (i.1 - 1)`. -/
@[simp]
theorem natProj_val {i i' : ℕ+} (h : i ≤ i') (n : Fin i'.1) :
    (natProj h n).1 = min n.1 (i.1 - 1) :=
  rfl

/-- Truncation `natProj h` is a left inverse to inclusion `natEmb h`. -/
theorem natProj_natEmb {i i' : ℕ+} (h : i ≤ i') (n : Fin i.1) :
    natProj h (natEmb h n) = n := by
  ext
  have hn := n.2
  simp only [natProj_val, natEmb_val]
  omega

/-- `(finStage, natEmb)` forms a Mathlib `DirectedSystem` over `ℕ+`. -/
instance instDirectedSystemFinStage : _root_.DirectedSystem finStage natEmb where
  map_self := fun _ _ ↦ Fin.ext rfl
  map_map := fun _ _ _ _ _ _ ↦ Fin.ext rfl

/-- `(finStage, natProj)` forms a Mathlib `InverseSystem` over `ℕ+`. -/
instance instInverseSystemFinStage : _root_.InverseSystem (F := finStage) natProj where
  map_self := fun _ a ↦ by
    ext
    have ha := a.2
    simp only [natProj_val]
    omega
  map_map := fun ⦃i i' _⦄ h₁ _ _ ↦ by
    ext
    have hi : i.1 ≤ i'.1 := h₁
    have hi0 := i.2
    rw [natProj_val, natProj_val, natProj_val]
    omega

/-- Characterization of `pmap` in `directToSystem finStage natEmb`: `n' ↦ n ↔ n'.1 = n.1`. -/
theorem natDirectSystem_pmap_iff {i' i : ℕ+} (h : i ≤ i')
    (n' : Fin i'.1) (n : Fin i.1) :
    (directToSystem finStage natEmb).pmap h n' n ↔ n'.1 = n.1 := by
  constructor
  · rintro ⟨_, _, _, heq⟩
    exact (congrArg Fin.val heq).symm
  · intro hv
    exact ⟨i', h, le_refl i', Fin.ext hv.symm⟩

/-- Truncation projections `natProj` form `≍`-projections on `directToSystem finStage natEmb`. -/
def natDirectCompProj : CompProj (directToSystem finStage natEmb) where
  proj h := natProj h
  map_consistent {i _} _ {a' b'} hab := by
    rw [directSystem_consistent_iff finStage natEmb] at hab ⊢
    obtain ⟨_, _, _, heq⟩ := hab
    have hval : a'.1 = b'.1 := by simpa using congrArg Fin.val heq
    have hab' : a' = b' := Fin.ext hval
    subst hab'
    exact ⟨i, le_refl i, le_refl i, rfl⟩
  proj_refl i a := by
    rw [_root_.InverseSystem.map_self (f := natProj)]
    exact (directToSystem finStage natEmb).consistent_refl a
  proj_trans h₁ h₂ a'' := by
    rw [_root_.InverseSystem.map_map (f := natProj)]
    exact (directToSystem finStage natEmb).consistent_refl _

@[simp]
theorem natDirectCompProj_proj {i i' : ℕ+} (h : i ≤ i') (n : Fin i'.1) :
    natDirectCompProj.proj h n = natProj h n :=
  rfl

/-- `(natEmb, natProj)` forms an embedding-projection pair on `directToSystem finStage natEmb`. -/
theorem natDirect_emb_proj_pair :
    CompEmbProjPair (directToCompEmb finStage natEmb) natDirectCompProj := by
  intro _ _ h a
  dsimp only [directToCompEmb, natDirectCompProj]
  rw [natProj_natEmb]
  exact (directToSystem finStage natEmb).consistent_refl a

/-- The standard direct factor system of natural numbers on `(Fin i.1)_{i ∈ ℕ+}` with
`n' ↦ n ↔ n'.1 = n.1`. -/
@[reducible]
noncomputable def natDirectFactorSystem : FactorSystem ℕ+ :=
  directFactorSystemOfDirectedSystem finStage natEmb natDirectCompProj natDirect_emb_proj_pair

/-- Predecessor relation of `natDirectFactorSystem`: `n' ↦ n ↔ n'.1 = n.1`. -/
theorem natDirectFactorSystem_pmap_iff {i' i : ℕ+} (h : i ≤ i')
    (n' : Fin i'.1) (n : Fin i.1) :
    natDirectFactorSystem.pmap h n' n ↔ n'.1 = n.1 :=
  natDirectSystem_pmap_iff h n' n

/-- `natDirectFactorSystem` is direct. -/
theorem natDirectFactorSystem_isDirect :
    IsDirect natDirectFactorSystem.toPrefactorWithEmb :=
  directFactorSystemOfDirectedSystem_isDirect finStage natEmb _ _

/-- `natDirectFactorSystem` is standard. -/
theorem natDirectFactorSystem_isStandard :
    natDirectFactorSystem.toSystem.IsStandard := by
  intro i a b
  dsimp only [natDirectFactorSystem, directFactorSystemOfDirectedSystem, directToPrefactorSystem]
  refine ⟨⟨?_, fun hp ↦ ⟨i, le_refl i, le_refl i, a,
    (directToSystem finStage natEmb).pmap_refl i a, hp⟩⟩, ?_⟩
  · intro hab
    obtain ⟨i'', hi, hj, heq⟩ := (directSystem_consistent_iff finStage natEmb a b).mp hab
    exact ⟨i'', hj, hi, heq.symm⟩
  · exact ⟨fun ⟨_, _, _, heq⟩ ↦ Fin.ext (congrArg Fin.val heq).symm,
      fun heq ↦ ⟨i, le_refl i, le_refl i, congrArg (natEmb (le_refl i)) heq.symm⟩⟩

/-- `natDirectFactorSystem` is stable. -/
theorem natDirectFactorSystem_isStable :
    natDirectFactorSystem.toSystem.IsStable :=
  natDirectFactorSystem_isStandard.isStable

/-- Inclusions `natEmb` form `≍`-embeddings on `inverseToSystem finStage natProj`. -/
def natInverseCompEmb : CompEmb (inverseToSystem finStage natProj) where
  emb h := natEmb h
  map_consistent h _ _ hab := by
    have heq := (inverseSystem_isStandard finStage natProj).consistent_iff_eq.mp hab
    exact (inverseSystem_isStandard finStage natProj).consistent_iff_eq.mpr
      (congrArg (natEmb h) heq)
  emb_refl _ a := by
    rw [_root_.DirectedSystem.map_self (f := natEmb)]
    exact (inverseToSystem finStage natProj).consistent_refl a
  emb_trans h₁ h₂ a := by
    rw [_root_.DirectedSystem.map_map (f := natEmb)]
    exact (inverseToSystem finStage natProj).consistent_refl _

@[simp]
theorem natInverseCompEmb_emb {i i' : ℕ+} (h : i ≤ i') (n : Fin i.1) :
    natInverseCompEmb.emb h n = natEmb h n :=
  rfl

/-- `(natEmb, natProj)` forms an embedding-projection pair on
`inverseToSystem finStage natProj`. -/
theorem natInverse_emb_proj_pair :
    CompEmbProjPair natInverseCompEmb (inverseToCompProj finStage natProj) := by
  intro _ _ h a
  dsimp only [natInverseCompEmb, inverseToCompProj]
  rw [natProj_natEmb]
  exact (inverseToSystem finStage natProj).consistent_refl a

/-- The inverse factor system on `(Fin i.1)_{i ∈ ℕ+}` with `n' ↦ n ↔ min n'.1 (i.1 - 1) = n.1`. -/
@[reducible]
noncomputable def natInverseFactorSystem : FactorSystem ℕ+ :=
  inverseFactorSystemOfInverseSystem finStage natProj natInverseCompEmb natInverse_emb_proj_pair

/-- Predecessor relation of `natInverseFactorSystem`: `n' ↦ n ↔ min n'.1 (i.1 - 1) = n.1`. -/
theorem natInverseFactorSystem_pmap_iff {i' i : ℕ+} (h : i ≤ i')
    (n' : Fin i'.1) (n : Fin i.1) :
    natInverseFactorSystem.pmap h n' n ↔ min n'.1 (i.1 - 1) = n.1 :=
  ⟨fun heq ↦ congrArg Fin.val heq, fun hv ↦ Fin.ext hv⟩

/-- `natInverseFactorSystem` is inverse. -/
theorem natInverseFactorSystem_isInverse :
    IsInverse natInverseFactorSystem.toPrefactorWithProj :=
  inverseFactorSystemOfInverseSystem_isInverse finStage natProj _ _

/-- `natInverseFactorSystem` is standard. -/
theorem natInverseFactorSystem_isStandard :
    natInverseFactorSystem.toSystem.IsStandard :=
  inverseFactorSystemOfInverseSystem_isStandard finStage natProj _ _

/-- `natInverseFactorSystem` is stable. -/
theorem natInverseFactorSystem_isStable :
    natInverseFactorSystem.toSystem.IsStable :=
  natInverseFactorSystem_isStandard.isStable

/-- The total factor system on `(Fin i.1)_{i ∈ ℕ+}` where `n' ↦ n` holds for all `n' : Fin i'.1`
and `n : Fin i.1`. -/
@[reducible]
noncomputable def natBothFactorSystem : FactorSystem ℕ+ where
  carrier := finStage
  pmap _ _ _ := True
  pmap_refl _ _ := trivial
  consistent_iff_pmap {i' _} h a' _ :=
    ⟨fun _ ↦ trivial, fun _ ↦ ⟨i', le_refl i', h, a', trivial, trivial⟩⟩
  emb :=
    { emb := fun h ↦ natEmb h
      map_consistent := fun h a _ _ ↦
        ⟨_, le_refl _, le_refl _, natEmb h a, trivial, trivial⟩
      emb_refl := fun i a ↦ ⟨i, le_refl i, le_refl i, a, trivial, trivial⟩
      emb_trans := fun h₁ h₂ a ↦
        ⟨_, le_refl _, le_refl _, natEmb (le_trans h₁ h₂) a, trivial, trivial⟩ }
  proj :=
    { proj := fun h ↦ natProj h
      map_consistent := fun h a' _ _ ↦
        ⟨_, le_refl _, le_refl _, natProj h a', trivial, trivial⟩
      proj_refl := fun i a ↦ ⟨i, le_refl i, le_refl i, a, trivial, trivial⟩
      proj_trans := fun h₁ h₂ a'' ↦
        ⟨_, le_refl _, le_refl _, natProj (le_trans h₁ h₂) a'', trivial, trivial⟩ }
  coherent_emb _ _ _ _ _ := trivial
  coherent_proj _ _ _ _ _ := trivial
  emb_proj_pair _ a := ⟨_, le_refl _, le_refl _, a, trivial, trivial⟩

/-- `natBothFactorSystem` is direct. -/
theorem natBothFactorSystem_isDirect :
    IsDirect natBothFactorSystem.toPrefactorWithEmb :=
  fun {_ i'} _ a' _ ↦ ⟨fun _ ↦ ⟨i', le_refl i', le_refl i', a', trivial, trivial⟩, fun _ ↦ trivial⟩

/-- `natBothFactorSystem` is inverse. -/
theorem natBothFactorSystem_isInverse :
    IsInverse natBothFactorSystem.toPrefactorWithProj :=
  fun {i _} _ _ a ↦ ⟨fun _ ↦ ⟨i, le_refl i, le_refl i, a, trivial, trivial⟩, fun _ ↦ trivial⟩

/-- `natBothFactorSystem` is stable. -/
theorem natBothFactorSystem_isStable :
    natBothFactorSystem.toSystem.IsStable :=
  fun _ _ _ _ _ _ ↦ trivial

/-- `natBothFactorSystem` is not standard (`0 ≍ 1` at stage `i = 2`). -/
theorem natBothFactorSystem_not_isStandard :
    ¬ natBothFactorSystem.toSystem.IsStandard := by
  intro hstd
  let i : ℕ+ := ⟨2, Nat.zero_lt_succ 1⟩
  have h01 : natBothFactorSystem.toSystem.Consistent
      (⟨0, Nat.zero_lt_succ 1⟩ : Fin i.1) (⟨1, Nat.one_lt_succ_succ 0⟩ : Fin i.1) :=
    ⟨i, le_refl i, le_refl i, ⟨0, Nat.zero_lt_succ 1⟩, trivial, trivial⟩
  exact absurd (congrArg Fin.val ((hstd.consistent_iff_eq).mp h01)) (by decide)

end Papers.arxiv_2407_00220
