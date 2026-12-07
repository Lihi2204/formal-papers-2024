module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adittya Chaudhuri, Ralf Köhl, Olaf
   Wolkenhauer, "A mathematical framework to study organising principles in graphical
   representations of biochemical processes", arXiv:2410.18024 (v2),
   https://arxiv.org/abs/2410.18024v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18024.ProcessNetwork

/-!
# Macroscope of a Process Network

This module formalizes the core definitions and general theory of Subsection 4.3 ("Macroscope of
a process network") of Chaudhuri, Köhl, and Wolkenhauer, *A mathematical framework to study
organising principles in graphical representations of biochemical processes* (`arXiv:2410.18024v2`),
under standard Lean axioms. Concrete examples (Examples 4.30, 4.31, 5.1, and 5.2) live in
`Papers.arxiv_2410_18024.SbgnExamples`.

## Main declarations

* `Papers.arxiv_2410_18024.ProcessSubnetwork`: A process subnetwork
  $\mathcal{B}' = (E', B', \{l'_i\}_n)$ of an $n$-legged process network
  $\mathcal{B} = (E, B, \{l_i\}_n)$, together with its underlying process network
  `ProcessSubnetwork.toProcessNetwork`, canonical inclusion morphism `ProcessSubnetwork.incl`,
  full subnetwork `ProcessSubnetwork.top`, and empty subnetwork `ProcessSubnetwork.bot`.
* `Papers.arxiv_2410_18024.ProcessSubnetwork.environment`: The environment $B \setminus B'$ of a
  process subnetwork $\mathcal{B}'$ with respect to $\mathcal{B}$.
* `Papers.arxiv_2410_18024.ProcessSubnetwork.IsMSelected`,
  `Papers.arxiv_2410_18024.ProcessSubnetwork.mFunction`,
  `Papers.arxiv_2410_18024.ProcessSubnetwork.mFunctionExt`: The selection predicate, the
  $M^{\mathcal{B}, \mathcal{B}'}_i$-function $E' \to \mathbb{B}[E']$, its linear extension
  $\overline{M^{\mathcal{B}, \mathcal{B}'}_i} : \mathbb{B}[E'] \to+ \mathbb{B}[E']$, and the
  $4$-legged SBGN-PD specializations for substrates, activators, inhibitors, and metabolites.
* `Papers.arxiv_2410_18024.ProcessNetwork.sigmaFunction`: The $\Sigma_{\mathcal{B}}$-function
  collecting entities performing the same role $l_i \mapsto \sum_{b \in B} l_i(b)$ across a
  process network.
* `Papers.arxiv_2410_18024.ProcessSubnetwork.macroscopeCoord`,
  `Papers.arxiv_2410_18024.ProcessSubnetwork.macroscope`,
  `Papers.arxiv_2410_18024.ProcessSubnetwork.envInfluence`,
  `Papers.arxiv_2410_18024.ProcessSubnetwork.subnetworkInfluence`,
  `Papers.arxiv_2410_18024.ProcessSubnetwork.macroscopeInAmbient`: The macroscope
  $M(\mathcal{B}, \mathcal{B}') = (L^{\mathcal{B}, \mathcal{B}'}_1, \dots,
  L^{\mathcal{B}, \mathcal{B}'}_n) \in \mathbb{B}[E']^n$ of a process subnetwork, its exact
  support characterizations, and vanishing of the macroscope on the full subnetwork
  $M(\mathcal{B}, \mathcal{B}) = (0, \dots, 0)$.

## Source correspondence

* Definition 4.20 ↔
  `ProcessSubnetwork`, `ProcessSubnetwork.toProcessNetwork`, `ProcessSubnetwork.incl`,
  `ProcessSubnetwork.top`, `ProcessSubnetwork.bot`
* Definition 4.21 ↔
  `ProcessSubnetwork.environment`, `ProcessSubnetwork.mem_environment_iff`,
  `ProcessSubnetwork.environment_top`
* Definition 4.23 & linear extension ↔
  `ProcessSubnetwork.IsMSelected`, `ProcessSubnetwork.mFunction`,
  `ProcessSubnetwork.mFunctionExt`
* Remark 4.24 (4-legged SBGN-PD specialization of the $M$-function) ↔
  `ProcessSubnetwork.isMSelected_fin4_l1_iff`, `ProcessSubnetwork.isMSelected_fin4_l2_iff`,
  `ProcessSubnetwork.isMSelected_fin4_l3_iff`, `ProcessSubnetwork.isMSelected_fin4_l4_iff`
* Definition 4.25 ↔
  `ProcessNetwork.sigmaFunction`, `ProcessNetwork.support_sigmaFunction`,
  `ProcessNetwork.mem_support_sigmaFunction_iff`
* Definition 4.27, Remark 4.28,
  & Remark 4.29 ↔
  `ProcessSubnetwork.macroscopeCoord`, `ProcessSubnetwork.macroscope`,
  `ProcessSubnetwork.envInfluence`, `ProcessSubnetwork.subnetworkInfluence`,
  `ProcessSubnetwork.macroscopeInAmbient`, `ProcessSubnetwork.mem_support_macroscope_of_lt`,
  `ProcessSubnetwork.mem_support_macroscope_of_last`, `ProcessSubnetwork.macroscope_top`
-/

@[expose] public section

namespace Papers.arxiv_2410_18024

open CategoryTheory

universe u

/-! ### 1. Process Subnetworks and Their Environments (Definitions 4.20 and 4.21) -/

/-- A process subnetwork `ℬ' = (E', B', {l'_i}_n)` of an `n`-legged process network
`P = (E, B, {l_i}_n)` consists of a subset `entities : Set P.E` (`E' ⊆ E`) and a subset
`species : Set P.B` (`B' ⊆ B`) such that for every `b ∈ B'` and every leg `i : Fin n`, all
relevant entities of `l_i(b)` lie in `E'`, so that `l'_i(b) = l_i(b) ∈ 𝔹[E']`. -/
@[ext]
structure ProcessSubnetwork {n : ℕ} (P : ProcessNetwork.{u} n) where
  /-- The subset `E' ⊆ P.E` of entities in the subnetwork. -/
  entities : Set P.E
  /-- The subset `B' ⊆ P.B` of process species in the subnetwork. -/
  species : Set P.B
  /-- Every relevant entity on leg `i` of a process species `b ∈ B'` lies in `E'`. -/
  leg_subset : ∀ (i : Fin n) {b : P.B}, b ∈ species → ↑(P.relevantEntities i b) ⊆ entities

namespace ProcessSubnetwork

variable {n : ℕ} {P : ProcessNetwork.{u} n}

/-- The restriction of the `i`-th leg `l_i(b)` of `b ∈ S.species` to `𝔹[S.entities]`. -/
noncomputable def subnetworkLeg (S : ProcessSubnetwork P) (i : Fin n) (b : S.species) :
    BoolFreeMonoid S.entities :=
  Finsupp.comapDomain Subtype.val (P.leg i b.val) Subtype.val_injective.injOn

@[simp] theorem subnetworkLeg_apply (S : ProcessSubnetwork P) (i : Fin n) (b : S.species)
    (e : S.entities) :
    S.subnetworkLeg i b e = P.leg i b.val e.val :=
  Finsupp.comapDomain_apply Subtype.val (P.leg i b.val) Subtype.val_injective.injOn e

/-- The underlying `n`-legged process network `ℬ' = (E', B', {l'_i}_n)` of a process subnetwork
`S : ProcessSubnetwork P`. -/
noncomputable abbrev toProcessNetwork (S : ProcessSubnetwork P) : ProcessNetwork.{u} n where
  E := S.entities
  B := S.species
  leg := S.subnetworkLeg

@[simp] theorem toProcessNetwork_E (S : ProcessSubnetwork P) :
    S.toProcessNetwork.E = S.entities := rfl

@[simp] theorem toProcessNetwork_B (S : ProcessSubnetwork P) :
    S.toProcessNetwork.B = S.species := rfl

@[simp] theorem toProcessNetwork_leg (S : ProcessSubnetwork P) (i : Fin n) (b : S.species) :
    S.toProcessNetwork.leg i b = S.subnetworkLeg i b := rfl

theorem toProcessNetwork_leg_apply (S : ProcessSubnetwork P) (i : Fin n) (b : S.species)
    (e : S.entities) :
    S.toProcessNetwork.leg i b e = P.leg i b.val e.val :=
  S.subnetworkLeg_apply i b e

/-- An entity `e : S.entities` belongs to the relevant entities of `b : S.species` on leg `i` in
`S.toProcessNetwork` if and only if `e.val` belongs to `P.relevantEntities i b.val`. -/
theorem mem_toProcessNetwork_relevantEntities_iff (S : ProcessSubnetwork P) (i : Fin n)
    (b : S.species) (e : S.entities) :
    e ∈ S.toProcessNetwork.relevantEntities i b ↔ e.val ∈ P.relevantEntities i b.val := by
  rw [ProcessNetwork.mem_relevantEntities_iff, ProcessNetwork.mem_relevantEntities_iff]
  exact Iff.of_eq (congr_arg (· = 1) (S.toProcessNetwork_leg_apply i b e))

/-- Under the canonical subtype inclusion `Subtype.val : S.entities → P.E`, the relevant entities
of `b : S.species` on leg `i` map bijectively onto `P.relevantEntities i b.val`. -/
theorem map_toProcessNetwork_relevantEntities (S : ProcessSubnetwork P) (i : Fin n)
    (b : S.species) :
    (S.toProcessNetwork.relevantEntities i b).map ⟨Subtype.val, Subtype.val_injective⟩ =
      P.relevantEntities i b.val := by
  ext e
  rw [Finset.mem_map]
  refine ⟨fun ⟨e', he', hval⟩ ↦ hval ▸
      (S.mem_toProcessNetwork_relevantEntities_iff i b e').mp he',
    fun he ↦ ⟨⟨e, S.leg_subset i b.property he⟩,
      (S.mem_toProcessNetwork_relevantEntities_iff i b ⟨e, S.leg_subset i b.property he⟩).mpr he,
      rfl⟩⟩

/-- Pushing forward `S.toProcessNetwork.leg i b` along the entity inclusion `Subtype.val` recovers
`P.leg i b.val` (`l'_i(b) = l_i(b)`). -/
@[simp] theorem incl_leg (S : ProcessSubnetwork P) (i : Fin n) (b : S.species) :
    BoolFreeMonoid.map Subtype.val (S.toProcessNetwork.leg i b) = P.leg i b.val := by
  classical
  rw [BoolFreeMonoid.ext_support, BoolFreeMonoid.support_map]
  change (S.toProcessNetwork.relevantEntities i b).image Subtype.val = P.relevantEntities i b.val
  rw [← S.map_toProcessNetwork_relevantEntities i b]
  ext e
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]

/-- The canonical inclusion morphism `S.toProcessNetwork ⟶ P` of process networks given by the
subtype inclusions `E' ↪ E` and `B' ↪ B`. -/
noncomputable def incl (S : ProcessSubnetwork P) : S.toProcessNetwork ⟶ P where
  entityMap := Subtype.val
  speciesMap := Subtype.val
  comm i b := (S.incl_leg i b).symm

@[simp] theorem incl_entityMap (S : ProcessSubnetwork P) :
    S.incl.entityMap = Subtype.val := rfl

@[simp] theorem incl_speciesMap (S : ProcessSubnetwork P) :
    S.incl.speciesMap = Subtype.val := rfl

/-- The full process subnetwork `ℬ' = ℬ` with `E' = E` and `B' = B`. -/
def top (P : ProcessNetwork.{u} n) : ProcessSubnetwork P where
  entities := Set.univ
  species := Set.univ
  leg_subset _ _ _ _ _ := Set.mem_univ _

@[simp] theorem top_entities (P : ProcessNetwork.{u} n) :
    (top P).entities = Set.univ := rfl

@[simp] theorem top_species (P : ProcessNetwork.{u} n) :
    (top P).species = Set.univ := rfl

instance instFintypeTopEntities (P : ProcessNetwork.{u} n) [Fintype P.E] :
    Fintype (top P).entities :=
  Fintype.ofEquiv P.E (Equiv.Set.univ P.E).symm

instance instFintypeTopSpecies (P : ProcessNetwork.{u} n) [Fintype P.B] :
    Fintype (top P).species :=
  Fintype.ofEquiv P.B (Equiv.Set.univ P.B).symm

/-- The empty process subnetwork with `E' = ∅` and `B' = ∅`. -/
def bot (P : ProcessNetwork.{u} n) : ProcessSubnetwork P where
  entities := ∅
  species := ∅
  leg_subset _ _ hb := False.elim hb

@[simp] theorem bot_entities (P : ProcessNetwork.{u} n) :
    (bot P).entities = ∅ := rfl

@[simp] theorem bot_species (P : ProcessNetwork.{u} n) :
    (bot P).species = ∅ := rfl

/-- The environment `B \ B'` of a process subnetwork `S` with respect to the ambient process
network `P`. -/
def environment (S : ProcessSubnetwork P) : Set P.B :=
  Set.univ \ S.species

theorem environment_def (S : ProcessSubnetwork P) :
    S.environment = Set.univ \ S.species := rfl

theorem environment_eq_diff (S : ProcessSubnetwork P) :
    S.environment = (Set.univ : Set P.B) \ S.species := rfl

theorem environment_eq_compl (S : ProcessSubnetwork P) :
    S.environment = S.speciesᶜ := by
  ext b
  simp [environment]

@[simp] theorem mem_environment_iff (S : ProcessSubnetwork P) {b : P.B} :
    b ∈ S.environment ↔ b ∉ S.species := by
  simp [environment]

@[simp] theorem environment_top (P : ProcessNetwork.{u} n) :
    (top P).environment = ∅ := by
  simp [environment, top]

@[simp] theorem environment_bot (P : ProcessNetwork.{u} n) :
    (bot P).environment = Set.univ := by
  simp [environment, bot]

/-! ### 2. The `M^{ℬ, ℬ'}_i`-Function and Its Linear Extension (Definition 4.23 & Remark 4.24) -/

/-- Predicate characterizing when an entity `e ∈ E'` is selected (mapped to `e` rather than `0`)
by the function `M^{ℬ, ℬ'}_i : E' → 𝔹[E']`:
* for a non-production leg `i` (`i.val + 1 < n`, corresponding to `i ∈ {1, ..., n - 1}`), `e` is
  produced on the last leg `n` by some process species `b ∈ B \ B'` in the environment and occurs
  on the `i`-th leg of some process species `b' ∈ B'` in the subnetwork;
* for the production leg `i` (`i.val + 1 = n`, corresponding to `i = n`), `e` is produced on the
  last leg `n` by some process species `b' ∈ B'` in the subnetwork and occurs on some
  non-production leg `k` (`k.val + 1 < n`) of some process species `b ∈ B \ B'` in the
  environment. -/
def IsMSelected (S : ProcessSubnetwork P) (i : Fin n) (e : S.entities) : Prop :=
  if i.val + 1 < n then
    ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ hn : 0 < n,
      e.val ∈ P.relevantEntities ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ b ∧
        e.val ∈ P.relevantEntities i b'
  else
    ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ k : Fin n,
      k.val + 1 < n ∧ e.val ∈ P.relevantEntities k b ∧ e.val ∈ P.relevantEntities i b'

theorem isMSelected_of_lt (S : ProcessSubnetwork P) {i : Fin n} (hi : i.val + 1 < n)
    (e : S.entities) :
    S.IsMSelected i e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ hn : 0 < n,
        e.val ∈ P.relevantEntities ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ b ∧
          e.val ∈ P.relevantEntities i b' := by
  dsimp [IsMSelected]
  split_ifs
  rfl

theorem isMSelected_of_last (S : ProcessSubnetwork P) {i : Fin n} (hi : i.val + 1 = n)
    (e : S.entities) :
    S.IsMSelected i e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ k : Fin n,
        k.val + 1 < n ∧ e.val ∈ P.relevantEntities k b ∧ e.val ∈ P.relevantEntities i b' := by
  dsimp [IsMSelected]
  have hnot : ¬(i.val + 1 < n) := by omega
  split_ifs
  rfl

theorem isMSelected_castSucc {m : ℕ} {P : ProcessNetwork.{u} (m + 1)}
    (S : ProcessSubnetwork P) (i : Fin m) (e : S.entities) :
    S.IsMSelected (Fin.castSucc i) e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species,
        e.val ∈ P.relevantEntities (Fin.last m) b ∧
          e.val ∈ P.relevantEntities (Fin.castSucc i) b' := by
  have hi : (Fin.castSucc i).val + 1 < m + 1 := by
    rw [Fin.val_castSucc]
    omega
  rw [S.isMSelected_of_lt hi]
  refine ⟨fun ⟨b, hb, b', hb', _, h1, h2⟩ ↦ ⟨b, hb, b', hb', h1, h2⟩,
    fun ⟨b, hb, b', hb', h1, h2⟩ ↦ ⟨b, hb, b', hb', Nat.succ_pos m, h1, h2⟩⟩

theorem isMSelected_last {m : ℕ} {P : ProcessNetwork.{u} (m + 1)}
    (S : ProcessSubnetwork P) (e : S.entities) :
    S.IsMSelected (Fin.last m) e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ k : Fin m,
        e.val ∈ P.relevantEntities (Fin.castSucc k) b ∧
          e.val ∈ P.relevantEntities (Fin.last m) b' := by
  have hi : (Fin.last m).val + 1 = m + 1 := by simp
  rw [S.isMSelected_of_last hi]
  refine ⟨fun ⟨b, hb, b', hb', k, hk, h1, h2⟩ ↦
    ⟨b, hb, b', hb', ⟨k.val, by omega⟩, h1, h2⟩,
    fun ⟨b, hb, b', hb', k, h1, h2⟩ ↦
    ⟨b, hb, b', hb', Fin.castSucc k, by rw [Fin.val_castSucc]; omega, h1, h2⟩⟩

@[simp] theorem not_isMSelected_top (P : ProcessNetwork.{u} n) (i : Fin n)
    (e : (top P).entities) :
    ¬(top P).IsMSelected i e := by
  dsimp [IsMSelected]
  split_ifs <;>
    simp only [mem_environment_iff, top_species, Set.mem_univ, not_true_eq_false, false_and,
      exists_false, not_false_eq_true]

/-- The `M^{ℬ, ℬ'}_i`-function `E' → 𝔹[E']` of a process subnetwork `S`, mapping `e ∈ E'` to
`BoolFreeMonoid.of e` when `S.IsMSelected i e` holds and to `0` otherwise. -/
noncomputable def mFunction (S : ProcessSubnetwork P) (i : Fin n) (e : S.entities) :
    BoolFreeMonoid S.entities := by
  classical exact if S.IsMSelected i e then BoolFreeMonoid.of e else 0

theorem mFunction_def (S : ProcessSubnetwork P) (i : Fin n) [DecidablePred (S.IsMSelected i)]
    (e : S.entities) :
    S.mFunction i e = if S.IsMSelected i e then BoolFreeMonoid.of e else 0 := by
  dsimp [mFunction]
  split_ifs <;> rfl

@[simp] theorem mFunction_of_isMSelected (S : ProcessSubnetwork P) {i : Fin n} {e : S.entities}
    (h : S.IsMSelected i e) :
    S.mFunction i e = BoolFreeMonoid.of e := by
  dsimp [mFunction]
  split_ifs
  rfl

@[simp] theorem mFunction_of_not_isMSelected (S : ProcessSubnetwork P) {i : Fin n}
    {e : S.entities} (h : ¬S.IsMSelected i e) :
    S.mFunction i e = 0 := by
  dsimp [mFunction]
  split_ifs
  rfl

theorem mem_support_mFunction_iff (S : ProcessSubnetwork P) (i : Fin n)
    (e e' : S.entities) :
    e' ∈ (S.mFunction i e).support ↔ e' = e ∧ S.IsMSelected i e := by
  classical
  dsimp [mFunction]
  split_ifs with h <;> simp [h]

theorem mFunction_top (P : ProcessNetwork.{u} n) (i : Fin n) (e : (top P).entities) :
    (top P).mFunction i e = 0 :=
  mFunction_of_not_isMSelected (top P) (not_isMSelected_top P i e)

/-- Auxiliary additive monoid homomorphism `AdditiveBool →+ BoolFreeMonoid E` sending `1` to `y`
and `0` to `0`. -/
def scaleAddHom {E : Type u} (y : BoolFreeMonoid E) :
    AdditiveBool →+ BoolFreeMonoid E where
  toFun a := if a.toBool then y else 0
  map_zero' := rfl
  map_add' a b := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp [BoolFreeMonoid.add_self]

@[simp] theorem scaleAddHom_one {E : Type u} (y : BoolFreeMonoid E) :
    scaleAddHom y 1 = y := rfl

/-- The linear extension `M̄^{ℬ, ℬ'}_i : 𝔹[E'] →+ 𝔹[E']` of `M^{ℬ, ℬ'}_i : E' → 𝔹[E']` sending
`∑ α_k e_k` to `∑ α_k M^{ℬ, ℬ'}_i(e_k)`. -/
noncomputable def mFunctionExt (S : ProcessSubnetwork P) (i : Fin n) :
    BoolFreeMonoid S.entities →+ BoolFreeMonoid S.entities :=
  Finsupp.liftAddHom (fun e ↦ scaleAddHom (S.mFunction i e))

@[simp] theorem mFunctionExt_of (S : ProcessSubnetwork P) (i : Fin n) (e : S.entities) :
    S.mFunctionExt i (BoolFreeMonoid.of e) = S.mFunction i e := by
  rw [BoolFreeMonoid.of_def]
  simp [mFunctionExt]

theorem mFunctionExt_eq_sum_support (S : ProcessSubnetwork P) (i : Fin n)
    (x : BoolFreeMonoid S.entities) :
    S.mFunctionExt i x = ∑ e ∈ x.support, S.mFunction i e := by
  conv_lhs => rw [BoolFreeMonoid.eq_sum_support x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ S.mFunctionExt_of i e

theorem mem_support_mFunctionExt_iff (S : ProcessSubnetwork P) (i : Fin n)
    (x : BoolFreeMonoid S.entities) (e : S.entities) :
    e ∈ (S.mFunctionExt i x).support ↔ e ∈ x.support ∧ S.IsMSelected i e := by
  classical
  rw [S.mFunctionExt_eq_sum_support i x, BoolFreeMonoid.support_sum]
  simp only [Finset.mem_biUnion, mem_support_mFunction_iff]
  exact ⟨fun ⟨a, ha, he, hsel⟩ ↦ he ▸ ⟨ha, hsel⟩, fun ⟨he, hsel⟩ ↦ ⟨e, he, rfl, hsel⟩⟩

theorem mFunctionExt_top (P : ProcessNetwork.{u} n) (i : Fin n)
    (x : BoolFreeMonoid (top P).entities) :
    (top P).mFunctionExt i x = 0 := by
  rw [mFunctionExt_eq_sum_support]
  simp only [mFunction_top, Finset.sum_const_zero]

/-! #### Specializations to `4`-Legged SBGN-PD Process Networks (Remark 4.24) -/

/-- In a `4`-legged process network where `l_1` (`0`) is the input/substrate leg and `l_4` (`3`) is
the production leg, `M^{ℬ, ℬ'}_1` selects `e ∈ E'` if and only if `e` is produced on `l_4` by some
reaction `b ∈ B \ B'` in the environment and acts as a substrate on `l_1` for some reaction
`b' ∈ B'`. -/
theorem isMSelected_fin4_l1_iff {P : ProcessNetwork.{u} 4} (S : ProcessSubnetwork P)
    (e : S.entities) :
    S.IsMSelected 0 e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species,
        e.val ∈ P.relevantEntities 3 b ∧ e.val ∈ P.relevantEntities 0 b' :=
  S.isMSelected_castSucc (0 : Fin 3) e

/-- In a `4`-legged process network where `l_2` (`1`) is the activation leg and `l_4` (`3`) is the
production leg, `M^{ℬ, ℬ'}_2` selects `e ∈ E'` if and only if `e` is produced on `l_4` by some
reaction `b ∈ B \ B'` in the environment and acts as an activator on `l_2` for some reaction
`b' ∈ B'`. -/
theorem isMSelected_fin4_l2_iff {P : ProcessNetwork.{u} 4} (S : ProcessSubnetwork P)
    (e : S.entities) :
    S.IsMSelected 1 e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species,
        e.val ∈ P.relevantEntities 3 b ∧ e.val ∈ P.relevantEntities 1 b' :=
  S.isMSelected_castSucc (1 : Fin 3) e

/-- In a `4`-legged process network where `l_3` (`2`) is the inhibition leg and `l_4` (`3`) is the
production leg, `M^{ℬ, ℬ'}_3` selects `e ∈ E'` if and only if `e` is produced on `l_4` by some
reaction `b ∈ B \ B'` in the environment and acts as an inhibitor on `l_3` for some reaction
`b' ∈ B'`. -/
theorem isMSelected_fin4_l3_iff {P : ProcessNetwork.{u} 4} (S : ProcessSubnetwork P)
    (e : S.entities) :
    S.IsMSelected 2 e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species,
        e.val ∈ P.relevantEntities 3 b ∧ e.val ∈ P.relevantEntities 2 b' :=
  S.isMSelected_castSucc (2 : Fin 3) e

/-- In a `4`-legged process network where `l_1, l_2, l_3` (`0, 1, 2`) are the substrate,
activation, and inhibition legs and `l_4` (`3`) is the production leg, `M^{ℬ, ℬ'}_4` selects
`e ∈ E'` if and only if `e` is produced on `l_4` by some reaction `b' ∈ B'` and acts as a
substrate (`l_1`), activator (`l_2`), or inhibitor (`l_3`) on some reaction `b ∈ B \ B'` in the
environment. -/
theorem isMSelected_fin4_l4_iff {P : ProcessNetwork.{u} 4} (S : ProcessSubnetwork P)
    (e : S.entities) :
    S.IsMSelected 3 e ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species,
        (e.val ∈ P.relevantEntities 0 b ∨
          e.val ∈ P.relevantEntities 1 b ∨
          e.val ∈ P.relevantEntities 2 b) ∧
          e.val ∈ P.relevantEntities 3 b' := by
  change S.IsMSelected (Fin.last 3) e ↔ _
  rw [S.isMSelected_last (m := 3) e]
  refine ⟨fun ⟨b, hb, b', hb', k, hk, h3⟩ ↦ ⟨b, hb, b', hb', ?_, h3⟩,
    fun ⟨b, hb, b', hb', h, h3⟩ ↦ ⟨b, hb, b', hb', ?_⟩⟩
  · fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  · rcases h with h0 | h1 | h2
    · exact ⟨0, h0, h3⟩
    · exact ⟨1, h1, h3⟩
    · exact ⟨2, h2, h3⟩

end ProcessSubnetwork

/-! ### 3. The `Σ_ℬ`-Function of a Process Network (Definition 4.25 & Remark 4.26) -/

namespace ProcessNetwork

variable {n : ℕ}

/-- The `Σ_ℬ`-function `l_i ↦ ∑_{b ∈ B} l_i(b) ∈ 𝔹[E]` of a process network `P` with finite
process species set `P.B`, collecting all entities performing role `l_i` across the process
network. -/
noncomputable def sigmaFunction (P : ProcessNetwork.{u} n) [Fintype P.B] (i : Fin n) :
    BoolFreeMonoid P.E :=
  ∑ b : P.B, P.leg i b

theorem sigmaFunction_def (P : ProcessNetwork.{u} n) [Fintype P.B] (i : Fin n) :
    P.sigmaFunction i = ∑ b : P.B, P.leg i b := rfl

/-- The support of `Σ_ℬ(l_i)` is the union of the relevant entity sets `ē_{i, b}` over all process
species `b ∈ P.B`. -/
@[simp] theorem support_sigmaFunction (P : ProcessNetwork.{u} n) [Fintype P.B] [DecidableEq P.E]
    (i : Fin n) :
    (P.sigmaFunction i).support = Finset.univ.biUnion (fun b ↦ P.relevantEntities i b) :=
  BoolFreeMonoid.support_sum Finset.univ (fun b ↦ P.leg i b)

/-- An entity `e ∈ P.E` belongs to the support of `Σ_ℬ(l_i)` if and only if `e` is a relevant
entity on leg `i` for at least one process species `b ∈ P.B`. -/
theorem mem_support_sigmaFunction_iff (P : ProcessNetwork.{u} n) [Fintype P.B]
    (i : Fin n) (e : P.E) :
    e ∈ (P.sigmaFunction i).support ↔ ∃ b : P.B, e ∈ P.relevantEntities i b := by
  classical
  rw [support_sigmaFunction, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and]

end ProcessNetwork

/-! ### 4. Macroscope of a Process Subnetwork (Definition 4.27, Remark 4.28, & Remark 4.29) -/

namespace ProcessSubnetwork

variable {n : ℕ} {P : ProcessNetwork.{u} n}

/-- The `i`-th coordinate `L^{ℬ, ℬ'}_i := M̄^{ℬ, ℬ'}_i(Σ_{ℬ'}(l'_i)) ∈ 𝔹[E']` of the macroscope
of a process subnetwork `S` with respect to `P`. -/
noncomputable def macroscopeCoord (S : ProcessSubnetwork P) [Fintype S.species] (i : Fin n) :
    BoolFreeMonoid S.entities :=
  S.mFunctionExt i (S.toProcessNetwork.sigmaFunction i)

theorem macroscopeCoord_def (S : ProcessSubnetwork P) [Fintype S.species] (i : Fin n) :
    S.macroscopeCoord i = S.mFunctionExt i (S.toProcessNetwork.sigmaFunction i) := rfl

/-- The macroscope `M(ℬ, ℬ') = (L^{ℬ, ℬ'}_1, ..., L^{ℬ, ℬ'}_n) ∈ 𝔹[E']^n` of a process
subnetwork `S` with respect to `P`. -/
noncomputable def macroscope (S : ProcessSubnetwork P) [Fintype S.species] :
    Fin n → BoolFreeMonoid S.entities :=
  S.macroscopeCoord

@[simp] theorem macroscope_apply (S : ProcessSubnetwork P) [Fintype S.species] (i : Fin n) :
    S.macroscope i = S.macroscopeCoord i := rfl

/-- For `i ∈ {1, ..., n - 1}` (`Fin.castSucc i` with `n = m + 1`), the `i`-th coordinate
`L^{ℬ, ℬ'}_i` of the macroscope is the `l_i`-influence of the environment on `ℬ'`. -/
noncomputable def envInfluence {m : ℕ} {P : ProcessNetwork.{u} (m + 1)}
    (S : ProcessSubnetwork P) [Fintype S.species] (i : Fin m) :
    BoolFreeMonoid S.entities :=
  S.macroscope (Fin.castSucc i)

@[simp] theorem envInfluence_def {m : ℕ} {P : ProcessNetwork.{u} (m + 1)}
    (S : ProcessSubnetwork P) [Fintype S.species] (i : Fin m) :
    S.envInfluence i = S.macroscope (Fin.castSucc i) := rfl

/-- For `n = m + 1`, the last coordinate `L^{ℬ, ℬ'}_n` of the macroscope is the influence of `ℬ'`
on its environment. -/
noncomputable def subnetworkInfluence {m : ℕ} {P : ProcessNetwork.{u} (m + 1)}
    (S : ProcessSubnetwork P) [Fintype S.species] :
    BoolFreeMonoid S.entities :=
  S.macroscope (Fin.last m)

@[simp] theorem subnetworkInfluence_def {m : ℕ} {P : ProcessNetwork.{u} (m + 1)}
    (S : ProcessSubnetwork P) [Fintype S.species] :
    S.subnetworkInfluence = S.macroscope (Fin.last m) := rfl

/-- The pushforward of the `i`-th coordinate of the macroscope `M(ℬ, ℬ')` into the ambient free
commutative monoid `𝔹[P.E]` via `Subtype.val : S.entities → P.E`. -/
noncomputable def macroscopeInAmbient (S : ProcessSubnetwork P) [Fintype S.species]
    (i : Fin n) : BoolFreeMonoid P.E :=
  BoolFreeMonoid.map Subtype.val (S.macroscope i)

theorem macroscopeInAmbient_def (S : ProcessSubnetwork P) [Fintype S.species] (i : Fin n) :
    S.macroscopeInAmbient i = BoolFreeMonoid.map Subtype.val (S.macroscope i) := rfl

/-- An entity `e ∈ E'` lies in the support of the `i`-th macroscope coordinate `L^{ℬ, ℬ'}_i` if
and only if `S.IsMSelected i e` holds. -/
theorem mem_support_macroscope_iff (S : ProcessSubnetwork P) [Fintype S.species]
    (i : Fin n) (e : S.entities) :
    e ∈ (S.macroscope i).support ↔ S.IsMSelected i e := by
  rw [macroscope_apply, macroscopeCoord_def, mem_support_mFunctionExt_iff,
    ProcessNetwork.mem_support_sigmaFunction_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  dsimp [IsMSelected] at h
  split_ifs at h with hi
  · rcases h with ⟨_, _, b', hb', _, _, he⟩
    exact ⟨⟨b', hb'⟩, (S.mem_toProcessNetwork_relevantEntities_iff i ⟨b', hb'⟩ e).mpr he⟩
  · rcases h with ⟨_, _, b', hb', _, _, _, he⟩
    exact ⟨⟨b', hb'⟩, (S.mem_toProcessNetwork_relevantEntities_iff i ⟨b', hb'⟩ e).mpr he⟩

/-- Support characterization of the `i`-th macroscope coordinate for a non-production leg
`i.val + 1 < n` (`l_i`-influence of the environment on `ℬ'`). -/
theorem mem_support_macroscope_of_lt (S : ProcessSubnetwork P) [Fintype S.species] {i : Fin n}
    (hi : i.val + 1 < n) (e : S.entities) :
    e ∈ (S.macroscope i).support ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ hn : 0 < n,
        e.val ∈ P.relevantEntities ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ b ∧
          e.val ∈ P.relevantEntities i b' := by
  rw [mem_support_macroscope_iff, S.isMSelected_of_lt hi]

/-- Support characterization of the `n`-th macroscope coordinate (`i.val + 1 = n`, influence of
`ℬ'` on its environment). -/
theorem mem_support_macroscope_of_last (S : ProcessSubnetwork P) [Fintype S.species] {i : Fin n}
    (hi : i.val + 1 = n) (e : S.entities) :
    e ∈ (S.macroscope i).support ↔
      ∃ b ∈ S.environment, ∃ b' ∈ S.species, ∃ k : Fin n,
        k.val + 1 < n ∧ e.val ∈ P.relevantEntities k b ∧ e.val ∈ P.relevantEntities i b' := by
  rw [mem_support_macroscope_iff, S.isMSelected_of_last hi]

/-- Support characterization of `macroscopeInAmbient`: an ambient entity `e : P.E` lies in the
support of `S.macroscopeInAmbient i` if and only if `e` satisfies the `M^{ℬ, ℬ'}_i` selection
condition. -/
theorem mem_support_macroscopeInAmbient_iff (S : ProcessSubnetwork P) [Fintype S.species]
    (i : Fin n) (e : P.E) :
    e ∈ (S.macroscopeInAmbient i).support ↔
      ∃ he : e ∈ S.entities, S.IsMSelected i ⟨e, he⟩ := by
  classical
  rw [macroscopeInAmbient_def, BoolFreeMonoid.support_map, Finset.mem_image]
  simp only [mem_support_macroscope_iff, Subtype.exists, exists_and_right, exists_eq_right]

/-- When `ℬ' = ℬ` (`S = ProcessSubnetwork.top P`), every coordinate of the macroscope vanishes:
`L^{ℬ, ℬ}_i = 0`. -/
@[simp] theorem macroscopeCoord_top (P : ProcessNetwork.{u} n) [Fintype P.B] (i : Fin n) :
    (top P).macroscopeCoord i = 0 := by
  rw [macroscopeCoord_def, mFunctionExt_top]

/-- When `ℬ' = ℬ` (`S = ProcessSubnetwork.top P`), the macroscope is the zero `n`-tuple:
`M(ℬ, ℬ) = (0, ..., 0)`. -/
@[simp] theorem macroscope_top (P : ProcessNetwork.{u} n) [Fintype P.B] :
    (top P).macroscope = 0 := by
  funext i
  exact macroscopeCoord_top P i

end ProcessSubnetwork


end Papers.arxiv_2410_18024
