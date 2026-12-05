module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "A lower bound on the size
   of maximal abelian subgroups", arXiv:2402.12221, https://arxiv.org/abs/2402.12221. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Minimal
public import Papers.arxiv_2402_12221.CentersOfCentralizers

import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Maximal Abelian Subgroups

This file formalizes Section 3 through Theorem `\label{threeg5}` (and the observation on
$\mathcal{Z}(G \mid A)$ from Section 1) of Mark L. Lewis, "A lower bound on the size of
maximal abelian subgroups" (`arXiv:2402.12221`).

## Main definitions and results

* `orderedSetProd`: ordered pointwise set product $\prod_{i=1}^n H_i$ of subgroups of $G$,
  together with `orderedSetProd_zero`, `orderedSetProd_succ`, `one_mem_orderedSetProd`,
  `coe_subset_orderedSetProd`, `orderedSetProd_subset_iSup`,
  `orderedSetProd_eq_iSup_of_pairwise_comm`, and `iSup_eq_of_eq_orderedSetProd`.
* `centerCentralizer_le_of_maximal_abelian` and `center_le_of_maximal_abelian` (Lemma
  `\label{threeha}`): a maximal abelian subgroup $A$ satisfies $Z(a) \le A$ for every $a \in A$,
  and hence $Z(G) \le A$.
* `centerCentralizerSetWithin_eq_image`: for maximal abelian $A$,
  $\mathcal{Z}(G \mid A) = \{ Z(a) \mid a \in A \setminus Z(G) \}$.
* `maximal_abelian_centralizer_of_isMulCommutative`: if $C_G(g)$ is abelian then $C_G(g)$ is
  maximal abelian.
* `eq_centralizer_of_quotient_center_eq_zpowers` and `exists_eq_centralizer_of_prime_relIndex`
  (Lemma `\label{cyclic}`): cyclic quotient $A/Z(G)$ or prime index $|A : Z(G)|$ forces
  $A = C_G(a)$ for some $a \in A$.
* `orderedSetProd_centerCentralizer_subset_center_iInf` and
  `iSup_centerCentralizer_le_center_iInf` (Lemma `\label{threeg1}`):
  $\prod_i Z(a_i) \le Z(\bigcap_i C_G(a_i))$ when $a_1, \dots, a_n \in \bigcap_i C_G(a_i)$.
* `isMulCommutative_iff_le_iInf_of_eq_orderedSetProd` (Lemma `\label{threeg2}`): characterization
  of when $\prod_i Z(a_i)$ (assumed a subgroup) is abelian.
* `maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd` (Lemma `\label{threeg3}`): characterization
  of when $\prod_i Z(a_i)$ (assumed a subgroup) is maximal abelian.
* `maximal_abelian_tfae` (Theorem `\label{threeg5}`): TFAE characterization of maximal abelian
  subgroups in finite groups that are either nonabelian or trivial, plus unconditional `(2) ↔ (3)`
  and `(2) → (1)` (`biSup_eq_biInf_iff_exists_orderedSetProd_eq_iInf`,
  `maximal_abelian_of_biSup_eq_biInf`) and the nontrivial-abelian counterexample
  `counterexample_threeg5_abelian`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_12221

public section

open scoped Pointwise

/-! ### 1. Ordered Pointwise Product of Subgroups -/

/-- The ordered pointwise set product $\prod_{i=0}^{n-1} H_i \subseteq G$ of an indexed family
of subgroups `H : Fin n → Subgroup G`. -/
def orderedSetProd {G : Type*} [Group G] : {n : ℕ} → (Fin n → Subgroup G) → Set G
  | 0, _ => {1}
  | _ + 1, H => (H 0 : Set G) * orderedSetProd (fun i ↦ H i.succ)

/-- Base case for `orderedSetProd` on an empty family `Fin 0 → Subgroup G`. -/
@[simp, grind =]
theorem orderedSetProd_zero {G : Type*} [Group G] (H : Fin 0 → Subgroup G) :
    orderedSetProd H = {1} :=
  by rfl

/-- Recursive step for `orderedSetProd` on `Fin (n + 1) → Subgroup G`. -/
@[simp, grind =]
theorem orderedSetProd_succ {G : Type*} [Group G] {n : ℕ} (H : Fin (n + 1) → Subgroup G) :
    orderedSetProd H = (H 0 : Set G) * orderedSetProd (fun i ↦ H i.succ) :=
  by rfl

/-- The identity `1 : G` always belongs to `orderedSetProd H`. -/
@[simp]
theorem one_mem_orderedSetProd {G : Type*} [Group G] {n : ℕ} (H : Fin n → Subgroup G) :
    (1 : G) ∈ orderedSetProd H := by
  induction n with
  | zero => simp [orderedSetProd_zero]
  | succ n ih =>
    rw [orderedSetProd_succ]
    exact ⟨1, (H 0).one_mem, 1, ih (fun i ↦ H i.succ), mul_one 1⟩

/-- Each factor `(H i : Set G)` is contained in `orderedSetProd H`. -/
theorem coe_subset_orderedSetProd {G : Type*} [Group G] {n : ℕ} (H : Fin n → Subgroup G)
    (i : Fin n) : (H i : Set G) ⊆ orderedSetProd H := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [orderedSetProd_succ]
    refine Fin.cases ?_ ?_ i
    · intro x hx
      exact ⟨x, hx, 1, one_mem_orderedSetProd _, mul_one x⟩
    · intro j x hx
      exact ⟨1, (H 0).one_mem, x, ih (fun k ↦ H k.succ) j hx, one_mul x⟩

/-- `orderedSetProd H` is contained in the subgroup supremum `⨆ i, H i`. -/
theorem orderedSetProd_subset_iSup {G : Type*} [Group G] {n : ℕ} (H : Fin n → Subgroup G) :
    orderedSetProd H ⊆ (⨆ i, H i : Subgroup G) := by
  induction n with
  | zero =>
    rw [orderedSetProd_zero]
    rintro x rfl
    exact Subgroup.one_mem _
  | succ n ih =>
    rw [orderedSetProd_succ]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine Subgroup.mul_mem _ (le_iSup H 0 hx) ?_
    have hy_sup : y ∈ ⨆ i : Fin n, H i.succ := ih (fun i ↦ H i.succ) hy
    have hle : (⨆ i : Fin n, H i.succ) ≤ ⨆ i : Fin (n + 1), H i :=
      iSup_le fun i ↦ le_iSup H i.succ
    exact hle hy_sup

/-- If distinct factors of `H : Fin n → Subgroup G` centralize each other, then
`orderedSetProd H` equals the underlying set of `⨆ i, H i`. -/
theorem orderedSetProd_eq_iSup_of_pairwise_comm {G : Type*} [Group G] {n : ℕ}
    (H : Fin n → Subgroup G)
    (hcomm : ∀ i j : Fin n, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, x * y = y * x) :
    orderedSetProd H = (⨆ i, H i : Subgroup G) := by
  induction n with
  | zero =>
    have hbot : (⨆ i : Fin 0, H i) = ⊥ := eq_bot_iff.mpr (iSup_le fun i ↦ i.elim0)
    rw [orderedSetProd_zero, hbot, Subgroup.coe_bot]
  | succ n ih =>
    let K : Subgroup G := ⨆ i : Fin n, H i.succ
    have hsup : (⨆ i : Fin (n + 1), H i) = H 0 ⊔ K := by
      refine le_antisymm ?_ ?_
      · refine iSup_le (Fin.cases le_sup_left fun i ↦ ?_)
        exact le_sup_of_le_right (le_iSup (fun j ↦ H j.succ) i)
      · exact sup_le (le_iSup H 0) (iSup_le fun i ↦ le_iSup H i.succ)
    have hK_prod : orderedSetProd (fun i ↦ H i.succ) = (K : Set G) :=
      ih (fun i ↦ H i.succ) fun i j hij x hx y hy ↦
        hcomm i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h)) x hx y hy
    have hle_cent : H 0 ≤ Subgroup.centralizer (K : Set G) := by
      intro x hx y hy
      refine (Subgroup.iSup_induction (fun i : Fin n ↦ H i.succ)
        (C := fun z ↦ z * x = x * z) hy ?_ (by simp) ?_)
      · intro i z hz
        exact (hcomm 0 i.succ (Fin.succ_ne_zero i).symm x hx z hz).symm
      · intro y₁ y₂ h₁ h₂
        rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
    have hle_norm : H 0 ≤ Subgroup.normalizer (K : Set G) :=
      hle_cent.trans (Subgroup.centralizer_le_normalizer (K : Set G))
    rw [orderedSetProd_succ, hsup, Subgroup.coe_mul_of_left_le_normalizer_right (H 0) K hle_norm,
      hK_prod]

/-- If a subgroup `P` equals `orderedSetProd H` as a set, then `⨆ i, H i = P`. -/
theorem iSup_eq_of_eq_orderedSetProd {G : Type*} [Group G] {n : ℕ}
    {P : Subgroup G} {H : Fin n → Subgroup G} (hP : (P : Set G) = orderedSetProd H) :
    (⨆ i, H i) = P := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i x hx ↦ ?_
    change x ∈ (P : Set G)
    rw [hP]
    exact coe_subset_orderedSetProd H i hx
  · intro x hx
    change x ∈ (P : Set G) at hx
    rw [hP] at hx
    exact orderedSetProd_subset_iSup H hx

/-! ### 2. Maximal Abelian Subgroups and Centers of Centralizers -/

private lemma isMulCommutative_sup_zpowers {G : Type*} [Group G] {A : Subgroup G}
    (hA : IsMulCommutative ↥A) {b : G} (hb : A ≤ Subgroup.centralizer ({b} : Set G)) :
    IsMulCommutative ↥(A ⊔ Subgroup.zpowers b) := by
  rw [← Subgroup.closure_eq A, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
  refine Subgroup.isMulCommutative_closure ?_
  intro x hx y hy _
  rcases hx with hxA | rfl <;> rcases hy with hyA | rfl
  · exact setLike_mul_comm hxA hyA
  · exact Subgroup.mem_centralizer_singleton_iff.mp (hb hxA)
  · exact (Subgroup.mem_centralizer_singleton_iff.mp (hb hyA)).symm
  · rfl

private lemma mem_of_le_centralizer_of_maximal_abelian {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {b : G}
    (hb : A ≤ Subgroup.centralizer ({b} : Set G)) : b ∈ A := by
  have hle := hA.2 (isMulCommutative_sup_zpowers hA.1 hb) le_sup_left
  exact hle (Subgroup.mem_sup_right (Subgroup.mem_zpowers b))

/-- Lemma (`\label{threeha}`): if `A` is maximal abelian in `G` and `a ∈ A`, then
`centerCentralizer G a ≤ A`. -/
theorem centerCentralizer_le_of_maximal_abelian {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {a : G} (ha : a ∈ A) :
    centerCentralizer G a ≤ A := by
  have hcommA : IsMulCommutative ↥A := hA.1
  have hAC : A ≤ Subgroup.centralizer ({a} : Set G) := fun x hx ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx ha)
  have hsup_comm : IsMulCommutative ↥(A ⊔ centerCentralizer G a) := by
    rw [← Subgroup.closure_eq A, ← Subgroup.closure_eq (centerCentralizer G a),
      ← Subgroup.closure_union]
    refine Subgroup.isMulCommutative_closure ?_
    intro x hx y hy _
    rcases hx with hxA | hxZ <;> rcases hy with hyA | hyZ
    · exact setLike_mul_comm hxA hyA
    · exact (mem_centerCentralizer_iff.mp hyZ).2 x (hAC hxA)
    · exact ((mem_centerCentralizer_iff.mp hxZ).2 y (hAC hyA)).symm
    · exact setLike_mul_comm hxZ hyZ
  exact le_sup_right.trans (hA.2 hsup_comm le_sup_left)

/-- Second part of Lemma (`\label{threeha}`): every maximal abelian subgroup contains the center
`Subgroup.center G`. -/
theorem center_le_of_maximal_abelian {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    Subgroup.center G ≤ A :=
  (center_le_centerCentralizer 1).trans (centerCentralizer_le_of_maximal_abelian hA A.one_mem)

/-- Section 1 observation: for maximal abelian `A`,
`𝒵(G | A) = { Z(a) | a ∈ A \ Z(G) }`. -/
theorem centerCentralizerSetWithin_eq_image {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    centerCentralizerSetWithin G A =
      {Z | ∃ a ∈ A, a ∉ Subgroup.center G ∧ Z = centerCentralizer G a} := by
  ext Z
  rw [mem_centerCentralizerSetWithin_iff, mem_centerCentralizerSet_iff]
  constructor
  · rintro ⟨⟨a, haZ, rfl⟩, hle⟩
    exact ⟨a, hle (self_mem_centerCentralizer a), haZ, rfl⟩
  · rintro ⟨a, haA, haZ, rfl⟩
    exact ⟨⟨a, haZ, rfl⟩, centerCentralizer_le_of_maximal_abelian hA haA⟩

/-- Unnamed Lemma (Section 3): if `C_G({g})` is abelian, then `C_G({g})` is maximal
abelian. -/
theorem maximal_abelian_centralizer_of_isMulCommutative {G : Type*} [Group G] (g : G)
    (hg : IsMulCommutative ↥(Subgroup.centralizer ({g} : Set G))) :
    Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) (Subgroup.centralizer ({g} : Set G)) := by
  refine ⟨hg, fun A hA hle x hx ↦ ?_⟩
  have hgA : g ∈ A := hle (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx hgA)

/-- When `Z(G) ≤ A`, the quotient condition `A / Z(G) = ⟨ā⟩` is equivalent to
`A = ⟨a⟩ ⊔ Z(G)`. -/
theorem map_quotient_center_eq_zpowers_iff_eq_zpowers_sup_center {G : Type*} [Group G]
    {A : Subgroup G} (hZA : Subgroup.center G ≤ A) (a : G) :
    A.map (QuotientGroup.mk' (Subgroup.center G)) =
        Subgroup.zpowers (a : G ⧸ Subgroup.center G) ↔
      A = Subgroup.zpowers a ⊔ Subgroup.center G := by
  constructor
  · intro h
    have h1 := congrArg (Subgroup.comap (QuotientGroup.mk' (Subgroup.center G))) h
    rw [QuotientGroup.comap_map_mk', sup_of_le_right hZA] at h1
    change A = Subgroup.comap (QuotientGroup.mk' (Subgroup.center G))
      (Subgroup.zpowers ((QuotientGroup.mk' (Subgroup.center G)) a)) at h1
    rw [← MonoidHom.map_zpowers, QuotientGroup.comap_map_mk', sup_comm] at h1
    exact h1
  · intro h
    rw [h, Subgroup.map_sup, MonoidHom.map_zpowers, QuotientGroup.map_mk'_self, sup_bot_eq]
    rfl

/-- Helper form of Lemma (`\label{cyclic}`, part 1): if `A` is maximal abelian and
`A = Subgroup.zpowers a ⊔ Subgroup.center G`, then `A = C_G({a})`. -/
theorem eq_centralizer_of_eq_zpowers_sup_center {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {a : G}
    (hsup : A = Subgroup.zpowers a ⊔ Subgroup.center G) :
    A = Subgroup.centralizer ({a} : Set G) := by
  have hcommA : IsMulCommutative ↥A := hA.prop
  have haA : a ∈ A := hsup ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers a)
  refine le_antisymm ?_ ?_
  · intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx haA)
  · intro b hb
    have hAb : A ≤ Subgroup.centralizer ({b} : Set G) := by
      rw [hsup]
      refine sup_le ?_ (Subgroup.center_le_centralizer {b})
      rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
      exact (Subgroup.mem_centralizer_singleton_iff.mp hb).symm
    exact mem_of_le_centralizer_of_maximal_abelian hA hAb

/-- Lemma (`\label{cyclic}`, part 1): if `A` is maximal abelian and
`A / Z(G) = ⟨(a : G ⧸ Z(G))⟩` with `a ∈ A`, then `A = C_G({a})`. -/
theorem eq_centralizer_of_quotient_center_eq_zpowers {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) {a : G} (ha : a ∈ A)
    (hmap : A.map (QuotientGroup.mk' (Subgroup.center G)) =
      Subgroup.zpowers (a : G ⧸ Subgroup.center G)) :
    A = Subgroup.centralizer ({a} : Set G) := by
  have hcommA : IsMulCommutative ↥A := hA.1
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx ha)
  · have hsup := (map_quotient_center_eq_zpowers_iff_eq_zpowers_sup_center
      (center_le_of_maximal_abelian hA) a).mp hmap
    exact (eq_centralizer_of_eq_zpowers_sup_center hA hsup).ge

/-- Lemma (`\label{cyclic}`, part 2): if `A` is maximal abelian and `|A : Z(G)|` is prime, then
`A = C_G({a})` for some `a ∈ A`. -/
theorem exists_eq_centralizer_of_prime_relIndex {G : Type*} [Group G] {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A)
    (hp : ((Subgroup.center G).relIndex A).Prime) :
    ∃ a ∈ A, A = Subgroup.centralizer ({a} : Set G) := by
  let Z := Subgroup.center G
  have hcard : Nat.card (A.map (QuotientGroup.mk' Z)) = Z.relIndex A := by
    rw [← Subgroup.relIndex_ker (K := A) (QuotientGroup.mk' Z), QuotientGroup.ker_mk']
  have hcyc : IsCyclic (A.map (QuotientGroup.mk' Z)) :=
    @isCyclic_of_prime_card _ _ (Z.relIndex A) ⟨hp⟩ hcard
  obtain ⟨q, hq⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp hcyc
  obtain ⟨a, haA, rfl⟩ := Subgroup.mem_map.mp (hq ▸ Subgroup.mem_zpowers q)
  exact ⟨a, haA, eq_centralizer_of_quotient_center_eq_zpowers hA haA hq.symm⟩

/-! ### 3. Products of Centers of Centralizers -/

/-- Lemma (`\label{threeg1}`, supremum form): if `a_1, ..., a_n ∈ ⋂_j C_G(a_j)`, then
`⨆ i, Z(a_i) ≤ Z(⋂_j C_G(a_j))`. -/
theorem iSup_centerCentralizer_le_center_iInf {G : Type*} [Group G] {n : ℕ}
    {a : Fin n → G} (ha_mem : ∀ i, a i ∈ ⨅ j, Subgroup.centralizer ({a j} : Set G)) :
    (⨆ i, centerCentralizer G (a i)) ≤
      (Subgroup.center ↥(⨅ j, Subgroup.centralizer ({a j} : Set G))).map
        (⨅ j, Subgroup.centralizer ({a j} : Set G)).subtype := by
  let C : Subgroup G := ⨅ j, Subgroup.centralizer ({a j} : Set G)
  refine iSup_le fun j x hx ↦ ?_
  have hxC : x ∈ C := by
    rw [Subgroup.mem_iInf]
    intro i
    have hj_i : a j ∈ Subgroup.centralizer ({a i} : Set G) := Subgroup.mem_iInf.mp (ha_mem j) i
    exact mem_centralizer_iff_centerCentralizer_le.mp hj_i hx
  refine Subgroup.mem_map.mpr ⟨⟨x, hxC⟩, ?_, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro b
  ext
  exact (mem_centerCentralizer_iff.mp hx).2 (b : G) (Subgroup.mem_iInf.mp b.2 j)

/-- Lemma (`\label{threeg1}`, ordered pointwise product form): if
`a_1, ..., a_n ∈ ⋂_j C_G(a_j)`, then `∏_i Z(a_i) ⊆ Z(⋂_j C_G(a_j))`. -/
theorem orderedSetProd_centerCentralizer_subset_center_iInf {G : Type*} [Group G] {n : ℕ}
    {a : Fin n → G} (ha_mem : ∀ i, a i ∈ ⨅ j, Subgroup.centralizer ({a j} : Set G)) :
    orderedSetProd (fun i ↦ centerCentralizer G (a i)) ⊆
      ((Subgroup.center ↥(⨅ j, Subgroup.centralizer ({a j} : Set G))).map
        (⨅ j, Subgroup.centralizer ({a j} : Set G)).subtype : Set G) :=
  (orderedSetProd_subset_iSup _).trans (iSup_centerCentralizer_le_center_iInf ha_mem)

/-- Lemma (`\label{threeg2}`): assuming `P` is a subgroup whose carrier equals
`∏_i Z(a_i)`, `P` is abelian iff `P ≤ ⋂_i C_G(a_i)`. -/
theorem isMulCommutative_iff_le_iInf_of_eq_orderedSetProd {G : Type*} [Group G] {n : ℕ}
    {P : Subgroup G} {a : Fin n → G}
    (hP : (P : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (a i))) :
    IsMulCommutative ↥P ↔ P ≤ ⨅ i, Subgroup.centralizer ({a i} : Set G) := by
  have ha_mem_P : ∀ i, a i ∈ P := fun i ↦ by
    change a i ∈ (P : Set G)
    rw [hP]
    exact coe_subset_orderedSetProd _ i (self_mem_centerCentralizer (a i))
  constructor
  · intro hcomm
    refine le_iInf fun i x hx ↦ ?_
    exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx (ha_mem_P i))
  · intro hle
    have ha_mem : ∀ i, a i ∈ ⨅ j, Subgroup.centralizer ({a j} : Set G) := fun i ↦ hle (ha_mem_P i)
    have hP_sup : P = ⨆ i, centerCentralizer G (a i) := (iSup_eq_of_eq_orderedSetProd hP).symm
    have hle_center : P ≤
        (Subgroup.center ↥(⨅ j, Subgroup.centralizer ({a j} : Set G))).map
          (⨅ j, Subgroup.centralizer ({a j} : Set G)).subtype :=
      hP_sup ▸ iSup_centerCentralizer_le_center_iInf ha_mem
    exact IsMulCommutative.of_setLike_mul_comm fun _ hx _ hy ↦
      setLike_mul_comm (hle_center hx) (hle_center hy)

/-- Lemma (`\label{threeg3}`): assuming `P` is a subgroup whose carrier equals
`∏_i Z(a_i)`, `P` is maximal abelian iff `P = ⋂_i C_G(a_i)`. -/
theorem maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd {G : Type*} [Group G] {n : ℕ}
    {P : Subgroup G} {a : Fin n → G}
    (hP : (P : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (a i))) :
    Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) P ↔
      P = ⨅ i, Subgroup.centralizer ({a i} : Set G) := by
  have ha_mem_P : ∀ i, a i ∈ P := fun i ↦ by
    change a i ∈ (P : Set G)
    rw [hP]
    exact coe_subset_orderedSetProd _ i (self_mem_centerCentralizer (a i))
  constructor
  · intro hPmax
    have hle : P ≤ ⨅ i, Subgroup.centralizer ({a i} : Set G) :=
      (isMulCommutative_iff_le_iInf_of_eq_orderedSetProd hP).mp hPmax.1
    refine le_antisymm hle fun b hb ↦ ?_
    have ha_mem : ∀ i, a i ∈ ⨅ j, Subgroup.centralizer ({a j} : Set G) := fun i ↦ hle (ha_mem_P i)
    have hP_sup : P = ⨆ i, centerCentralizer G (a i) := (iSup_eq_of_eq_orderedSetProd hP).symm
    have hPb : P ≤ Subgroup.centralizer ({b} : Set G) := by
      have hle_center := hP_sup ▸ iSup_centerCentralizer_le_center_iInf ha_mem
      intro x hx
      obtain ⟨⟨y, hyC⟩, hyZ, rfl⟩ := Subgroup.mem_map.mp (hle_center hx)
      have hcomm : (⟨b, hb⟩ : ↥(⨅ j, Subgroup.centralizer ({a j} : Set G))) * ⟨y, hyC⟩ =
          ⟨y, hyC⟩ * ⟨b, hb⟩ := Subgroup.mem_center_iff.mp hyZ ⟨b, hb⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hcomm).symm
    exact mem_of_le_centralizer_of_maximal_abelian hPmax hPb
  · intro hPeq
    have hcommP : IsMulCommutative ↥P :=
      (isMulCommutative_iff_le_iInf_of_eq_orderedSetProd hP).mpr hPeq.le
    refine ⟨hcommP, fun A hA hPA ↦ ?_⟩
    rw [hPeq]
    refine le_iInf fun i x hx ↦ ?_
    exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx (hPA (ha_mem_P i)))

/-! ### 4. Equivalent Characterizations of Maximal Abelian Subgroups -/

/-- Unconditional `(2) → (3)` direction of Theorem (`\label{threeg5}`) for finite groups. -/
theorem exists_orderedSetProd_eq_iInf_of_biSup_eq_biInf {G : Type*} [Group G] [Finite G]
    {A : Subgroup G}
    (h_sup : A = ⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a)
    (h_inf : A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
      Subgroup.centralizer ({a} : Set G)) :
    ∃ (n : ℕ) (a : Fin n → G),
      (∀ i, a i ∈ A ∧ a i ∉ Subgroup.center G) ∧
        (A : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (a i)) ∧
          A = ⨅ i, Subgroup.centralizer ({a i} : Set G) := by
  classical
  let S : Set G := (A : Set G) \ (Subgroup.center G : Set G)
  have : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let a : Fin (Fintype.card S) → G := fun i ↦ (e.symm i : G)
  have ha_mem : ∀ i, a i ∈ A ∧ a i ∉ Subgroup.center G := fun i ↦ (e.symm i).2
  have hA_inf : A = ⨅ i, Subgroup.centralizer ({a i} : Set G) := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun i x hx ↦ ?_
      exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (h_inf.le hx) (a i)) (ha_mem i)
    · rw [h_inf]
      refine le_iInf₂ fun x hx ↦ iInf_le_of_le (e ⟨x, hx⟩) ?_
      simp [a]
  have hA_sup : A = ⨆ i, centerCentralizer G (a i) := by
    refine le_antisymm ?_ ?_
    · rw [h_sup]
      refine iSup₂_le fun x hx ↦ le_iSup_of_le (e ⟨x, hx⟩) ?_
      simp [a]
    · refine le_trans ?_ h_sup.ge
      exact iSup_le fun i x hx ↦
        Subgroup.mem_iSup_of_mem (a i) (Subgroup.mem_iSup_of_mem (ha_mem i) hx)
  have hcomm : ∀ i j : Fin (Fintype.card S), i ≠ j →
      ∀ x ∈ centerCentralizer G (a i), ∀ y ∈ centerCentralizer G (a j), x * y = y * x := by
    intro i j _ x hx y hy
    have hyA : y ∈ A := hA_sup ▸ Subgroup.mem_iSup_of_mem j hy
    have hyC : y ∈ Subgroup.centralizer ({a i} : Set G) :=
      Subgroup.mem_iInf.mp (hA_inf ▸ hyA) i
    exact ((mem_centerCentralizer_iff.mp hx).2 y hyC).symm
  refine ⟨Fintype.card S, a, ha_mem, ?_, hA_inf⟩
  rw [orderedSetProd_eq_iSup_of_pairwise_comm _ hcomm, ← hA_sup]

/-- Unconditional `(3) → (2)` direction of Theorem (`\label{threeg5}`). -/
theorem biSup_eq_biInf_of_exists_orderedSetProd_eq_iInf {G : Type*} [Group G] {A : Subgroup G}
    (h : ∃ (n : ℕ) (a : Fin n → G),
      (∀ i, a i ∈ A ∧ a i ∉ Subgroup.center G) ∧
        (A : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (a i)) ∧
          A = ⨅ i, Subgroup.centralizer ({a i} : Set G)) :
    A = (⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a) ∧
      A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
        Subgroup.centralizer ({a} : Set G) := by
  obtain ⟨n, a, ha_mem, h_prod, h_inf⟩ := h
  have hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A :=
    (maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd h_prod).mpr h_inf
  have hcommA : IsMulCommutative ↥A := hA.1
  have hA_sup : A = ⨆ i, centerCentralizer G (a i) := (iSup_eq_of_eq_orderedSetProd h_prod).symm
  constructor
  · refine le_antisymm ?_ ?_
    · refine le_trans hA_sup.le (iSup_le fun i x hx ↦ ?_)
      exact Subgroup.mem_iSup_of_mem (a i) (Subgroup.mem_iSup_of_mem (ha_mem i) hx)
    · exact iSup₂_le fun x hx ↦ centerCentralizer_le_of_maximal_abelian hA hx.1
  · refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun x hx y hy ↦ ?_
      exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hy hx.1)
    · refine le_trans (le_iInf fun i x hx ↦ ?_) h_inf.ge
      exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx (a i)) (ha_mem i)

/-- Unconditional `(2) ↔ (3)` equivalence of Theorem (`\label{threeg5}`) for finite groups. -/
theorem biSup_eq_biInf_iff_exists_orderedSetProd_eq_iInf {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) :
    (A = (⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a) ∧
      A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
        Subgroup.centralizer ({a} : Set G)) ↔
      ∃ (n : ℕ) (a : Fin n → G),
        (∀ i, a i ∈ A ∧ a i ∉ Subgroup.center G) ∧
          (A : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (a i)) ∧
            A = ⨅ i, Subgroup.centralizer ({a i} : Set G) :=
  ⟨fun h ↦ exists_orderedSetProd_eq_iInf_of_biSup_eq_biInf h.1 h.2,
    biSup_eq_biInf_of_exists_orderedSetProd_eq_iInf⟩

/-- Unconditional `(2) → (1)` direction of Theorem (`\label{threeg5}`) for finite groups. -/
theorem maximal_abelian_of_biSup_eq_biInf {G : Type*} [Group G] [Finite G] {A : Subgroup G}
    (h_sup : A = ⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a)
    (h_inf : A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
      Subgroup.centralizer ({a} : Set G)) :
    Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A := by
  obtain ⟨n, a, -, h_prod, h_inf'⟩ :=
    exists_orderedSetProd_eq_iInf_of_biSup_eq_biInf h_sup h_inf
  exact (maximal_abelian_iff_eq_iInf_of_eq_orderedSetProd h_prod).mpr h_inf'

private theorem biSup_eq_biInf_of_maximal_abelian {G : Type*} [Group G]
    (hnc : ¬ IsMulCommutative G ∨ Subsingleton G) {A : Subgroup G}
    (hA : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A) :
    A = (⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a) ∧
      A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
        Subgroup.centralizer ({a} : Set G) := by
  rcases hnc with hnot | hsub
  · have h_nonempty : ∃ a₀ : G, a₀ ∈ A ∧ a₀ ∉ Subgroup.center G := by
      by_contra! hsubZ
      have hAZ : A = Subgroup.center G :=
        le_antisymm hsubZ (center_le_of_maximal_abelian hA)
      have hZ_ne_top : Subgroup.center G ≠ ⊤ := by
        intro htop
        exact hnot (Subgroup.center_eq_top_iff.mp htop)
      obtain ⟨g, hgZ⟩ : ∃ g : G, g ∉ Subgroup.center G := by
        by_contra! hall
        exact hZ_ne_top ((Subgroup.eq_top_iff' (H := Subgroup.center G)).mpr hall)
      have hgA : g ∈ A := mem_of_le_centralizer_of_maximal_abelian hA fun x hx ↦
        Subgroup.center_le_centralizer {g} (hAZ ▸ hx)
      exact hgZ (hAZ ▸ hgA)
    obtain ⟨a₀, ha₀A, ha₀Z⟩ := h_nonempty
    have h_sup : A = ⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
        centerCentralizer G a := by
      refine le_antisymm ?_ ?_
      · intro x hx
        by_cases hxZ : x ∈ Subgroup.center G
        · exact Subgroup.mem_iSup_of_mem a₀
            (Subgroup.mem_iSup_of_mem ⟨ha₀A, ha₀Z⟩ (center_le_centerCentralizer a₀ hxZ))
        · exact Subgroup.mem_iSup_of_mem x
            (Subgroup.mem_iSup_of_mem ⟨hx, hxZ⟩ (self_mem_centerCentralizer x))
      · exact iSup₂_le fun a ha ↦ centerCentralizer_le_of_maximal_abelian hA ha.1
    have h_inf : A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
        Subgroup.centralizer ({a} : Set G) := by
      have hcommA : IsMulCommutative ↥A := hA.1
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun a ha x hx ↦ ?_
        exact Subgroup.mem_centralizer_singleton_iff.mpr (setLike_mul_comm hx ha.1)
      · intro b hb
        have hb' : ∀ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
            b ∈ Subgroup.centralizer ({a} : Set G) := by
          intro a ha
          exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hb a) ha
        have hAb : A ≤ Subgroup.centralizer ({b} : Set G) := by
          rw [h_sup]
          refine iSup₂_le fun a ha ↦ ?_
          rw [← mem_centralizer_iff_centerCentralizer_le, Subgroup.mem_centralizer_singleton_iff]
          exact (Subgroup.mem_centralizer_singleton_iff.mp (hb' a ha)).symm
        exact mem_of_le_centralizer_of_maximal_abelian hA hAb
    exact ⟨h_sup, h_inf⟩
  · have : Subsingleton (Subgroup G) := Subgroup.subsingleton_iff.mpr hsub
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Theorem (`\label{threeg5}`): in a finite group `G` that is either nonabelian or trivial,
the following are equivalent for a subgroup `A ≤ G`:
1. `A` is maximal abelian;
2. `A = ⨆ a ∈ A \ Z(G), Z(a)` and `A = ⋂_{a ∈ A \ Z(G)} C_G(a)`;
3. there exist `a_1, ..., a_n ∈ A \ Z(G)` with `(A : Set G) = ∏_i Z(a_i)` and
   `A = ⋂_i C_G(a_i)`. -/
theorem maximal_abelian_tfae {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G ∨ Subsingleton G) (A : Subgroup G) :
    [ Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A,
      A = (⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a) ∧
        A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
          Subgroup.centralizer ({a} : Set G),
      ∃ (n : ℕ) (a : Fin n → G),
        (∀ i, a i ∈ A ∧ a i ∉ Subgroup.center G) ∧
          (A : Set G) = orderedSetProd (fun i ↦ centerCentralizer G (a i)) ∧
            A = ⨅ i, Subgroup.centralizer ({a i} : Set G)
    ].TFAE := by
  have h12 : Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A →
      (A = (⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a) ∧
        A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
          Subgroup.centralizer ({a} : Set G)) :=
    biSup_eq_biInf_of_maximal_abelian hnc
  have h23 := (biSup_eq_biInf_iff_exists_orderedSetProd_eq_iInf A).mp
  have h32 := (biSup_eq_biInf_iff_exists_orderedSetProd_eq_iInf A).mpr
  have h21 : (A = (⨆ a ∈ (A : Set G) \ (Subgroup.center G : Set G), centerCentralizer G a) ∧
        A = ⨅ a ∈ (A : Set G) \ (Subgroup.center G : Set G),
          Subgroup.centralizer ({a} : Set G)) →
      Maximal (fun H : Subgroup G ↦ IsMulCommutative ↥H) A :=
    fun h ↦ maximal_abelian_of_biSup_eq_biInf h.1 h.2
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl)
  · exact Iff.rfl
  · exact ⟨h12, h21⟩
  · exact ⟨fun h ↦ h23 (h12 h), fun h ↦ h21 (h32 h)⟩
  · exact ⟨h21, h12⟩
  · exact Iff.rfl
  · exact ⟨h23, h32⟩
  · exact ⟨fun h ↦ h21 (h32 h), fun h ↦ h23 (h12 h)⟩
  · exact ⟨h32, h23⟩
  · exact Iff.rfl

/-- Concrete counterexample to the unqualified statement of Theorem (`\label{threeg5}`) on a
nontrivial abelian group: for `G = Multiplicative (ZMod 2)` and `A = ⊤`, `A` is maximal abelian,
whereas both characterizations `(2)` and `(3)` fail because `A \ Z(G) = ∅`. -/
theorem counterexample_threeg5_abelian :
    Maximal (fun H : Subgroup (Multiplicative (ZMod 2)) ↦ IsMulCommutative ↥H) ⊤ ∧
      ¬ ((⊤ : Subgroup (Multiplicative (ZMod 2))) =
          (⨆ a ∈ ((⊤ : Subgroup (Multiplicative (ZMod 2))) :
              Set (Multiplicative (ZMod 2))) \
            (Subgroup.center (Multiplicative (ZMod 2)) : Set (Multiplicative (ZMod 2))),
            centerCentralizer (Multiplicative (ZMod 2)) a) ∧
          (⊤ : Subgroup (Multiplicative (ZMod 2))) =
            ⨅ a ∈ ((⊤ : Subgroup (Multiplicative (ZMod 2))) :
                Set (Multiplicative (ZMod 2))) \
              (Subgroup.center (Multiplicative (ZMod 2)) : Set (Multiplicative (ZMod 2))),
              Subgroup.centralizer ({a} : Set (Multiplicative (ZMod 2)))) ∧
      ¬ ∃ (n : ℕ) (a : Fin n → Multiplicative (ZMod 2)),
          (∀ i, a i ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))) ∧
            a i ∉ Subgroup.center (Multiplicative (ZMod 2))) ∧
          ((⊤ : Subgroup (Multiplicative (ZMod 2))) : Set (Multiplicative (ZMod 2))) =
            orderedSetProd (fun i ↦ centerCentralizer (Multiplicative (ZMod 2)) (a i)) ∧
          (⊤ : Subgroup (Multiplicative (ZMod 2))) =
            ⨅ i, Subgroup.centralizer ({a i} : Set (Multiplicative (ZMod 2))) := by
  have hZ : Subgroup.center (Multiplicative (ZMod 2)) = ⊤ := Subgroup.center_eq_top
  have h1ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  refine ⟨⟨inferInstance, fun _ _ _ ↦ le_top⟩, ?_, ?_⟩
  · rintro ⟨h_sup, _⟩
    have hdiff : ((⊤ : Subgroup (Multiplicative (ZMod 2))) : Set (Multiplicative (ZMod 2))) \
        (Subgroup.center (Multiplicative (ZMod 2)) : Set (Multiplicative (ZMod 2))) = ∅ := by
      simp [hZ]
    rw [hdiff, iSup_emptyset] at h_sup
    have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
      h_sup ▸ Subgroup.mem_top _
    exact h1ne (Subgroup.mem_bot.mp hmem)
  · rintro ⟨n, a, ha, h_prod, _⟩
    cases n with
    | zero =>
      rw [orderedSetProd_zero] at h_prod
      have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈ ({1} : Set (Multiplicative (ZMod 2))) :=
        h_prod ▸ Subgroup.mem_top _
      exact h1ne hmem
    | succ k =>
      exact (ha 0).2 (hZ ▸ Subgroup.mem_top _)

end

end Papers.arxiv_2402_12221
