module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2408_16242.Abelian
public import Papers.arxiv_2408_16242.CentralQuotient

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 4.4 (First Half): Finite $p$-Groups with Abelian Central Quotient and Modular $p$-Groups

This module formalizes the first half of Section 4.4 of Toshiyuki Abe, *Harada's conjecture II and
Gramian determinants* (`arXiv:2408.16242v1`): Proposition 4.4 (`\label{prop3-23}`,
`\label{eqn3-24}`), the nilpotency-class remark, Remarks 4.4.1 and 4.4.2, and Proposition 4.5
(`\label{prop-Mp}`).

For a finite $p$-group $G$ possessing a central subgroup $Z \le Z(G)$ of prime order $p$ with
abelian quotient $G / Z$, the group $G$ has nilpotency class at most $2$, every conjugacy class
is either a central singleton $\{g\}$ with stabilizer $\mathrm{Ann}_Z(\{g\}) = 1$ or a full coset
$Z g$ with stabilizer $\mathrm{Ann}_Z(Z g) = Z$, and for every nontrivial character
$\phi \in \mathrm{Irr}(Z)$ we obtain $\gamma_\phi(G) = |Z(G)/Z|^{|Z(G)/Z|}$,
$c_\phi(G) = |G/Z|^{|Z(G)/Z|}$, and $\mu_\phi(G) = |G/Z(G)|^{-|Z(G)/Z|}$. Combining with
Corollary 3.9 yields the exact closed formula for $h(G)$, its integrality (using extraspecial
$2$-group structure when $p = 2$ and $Z = Z(G) = G'$), divisibility $|G'| \mid h(G)$, and the
specialization $h(M(p^{k+3})) = p^{p^{k+1}(p - 1)}$ to the modular maximal-cyclic $p$-groups.

## Main declarations

* `Papers.«arxiv-2408.16242».commutator_le_of_quot_abelian`,
  `Papers.«arxiv-2408.16242».nilpotencyClass_le_two_of_quot_abelian`:
  $G' \le Z$ and nilpotency class $\le 2$ when $G / Z$ is abelian.
* `Papers.«arxiv-2408.16242».conjClasses_carrier_of_mem_center`,
  `Papers.«arxiv-2408.16242».conjClasses_carrier_of_not_mem_center`,
  `Papers.«arxiv-2408.16242».annZ_mk_of_mem_center`,
  `Papers.«arxiv-2408.16242».annZ_mk_of_not_mem_center`:
  the conjugacy-class and stabilizer dichotomy for $g \in Z(G)$ versus $g \notin Z(G)$.
* `Papers.«arxiv-2408.16242».orbitIndexCard_bot_of_quot_abelian`,
  `Papers.«arxiv-2408.16242».orbitIndexCard_top_of_quot_abelian`:
  $|I(G : Z)_{\{1\}}| = |Z(G)/Z|$ and $|I(G : Z)_Z| = (p^s - 1)|Z(G)/Z|$.
* `Papers.«arxiv-2408.16242».gammaPhi_of_quot_abelian`,
  `Papers.«arxiv-2408.16242».cPhi_of_quot_abelian`,
  `Papers.«arxiv-2408.16242».muPhi_of_quot_abelian`:
  evaluation of $\gamma_\phi(G)$, $c_\phi(G)$, and $\mu_\phi(G)$ for nontrivial $\phi$.
* `Papers.«arxiv-2408.16242».haradaNumber_sq_of_quot_abelian`,
  `Papers.«arxiv-2408.16242».haradaNumber_of_quot_abelian_rpow`:
  Proposition 4.4 (`\label{prop3-23}`, `\label{eqn3-24}`).
* `Papers.«arxiv-2408.16242».isExtraspecialPGroup_two_of_quot_abelian_center_eq`,
  `Papers.«arxiv-2408.16242».even_exponent_of_quot_abelian`,
  `Papers.«arxiv-2408.16242».haradaNumber_of_quot_abelian_nat_pow`,
  `Papers.«arxiv-2408.16242».haradaNumber_of_quot_abelian_two`,
  `Papers.«arxiv-2408.16242».haradaNumber_of_quot_abelian_odd`,
  `Papers.«arxiv-2408.16242».haradaNumber_int_of_quot_abelian`:
  Remark 4.4.1 (parity of the exponent, $p = 2$ extraspecial reduction, and $h(G) \in \mathbb{Z}$).
* `Papers.«arxiv-2408.16242».card_commutator_dvd_haradaNumber_of_quot_abelian`:
  Remark 4.4.2 ($|G'| \mid h(G)$).
* `Papers.«arxiv-2408.16242».haradaNumber_modularMaximalCyclicGroup`,
  `Papers.«arxiv-2408.16242».card_commutator_dvd_haradaNumber_modularMaximalCyclicGroup`:
  Proposition 4.5 (`\label{prop-Mp}`) for $M(p^{k+3})$.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 4.4 (lines 1645–1761):
  * Proposition 4.4 (`\label{prop3-23}`, `\label{eqn3-24}`, lines 1650–1716):
    `conjClasses_carrier_of_mem_center`, `conjClasses_carrier_of_not_mem_center`,
    `annZ_mk_of_mem_center`, `annZ_mk_of_not_mem_center`, `orbitIndexCard_bot_of_quot_abelian`,
    `orbitIndexCard_top_of_quot_abelian`, `gammaPhi_of_quot_abelian`, `cPhi_of_quot_abelian`,
    `muPhi_of_quot_abelian`, `haradaNumber_sq_of_quot_abelian`,
    `haradaNumber_of_quot_abelian_rpow`.
  * Nilpotency-class remark (lines 1659–1662): `nilpotencyClass_le_two_of_quot_abelian`.
  * Remark 4.4.1 (lines 1719–1735): `isExtraspecialPGroup_two_of_quot_abelian_center_eq`,
    `even_exponent_of_quot_abelian`, `haradaNumber_of_quot_abelian_nat_pow`,
    `haradaNumber_of_quot_abelian_two`, `haradaNumber_of_quot_abelian_odd`,
    `haradaNumber_int_of_quot_abelian`.
  * Remark 4.4.2 (lines 1737–1743): `commutator_le_of_quot_abelian`,
    `card_commutator_dvd_haradaNumber_of_quot_abelian`.
  * Proposition 4.5 (`\label{prop-Mp}`, lines 1747–1760):
    `haradaNumber_modularMaximalCyclicGroup`,
    `card_commutator_dvd_haradaNumber_modularMaximalCyclicGroup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix commutatorElement

universe u

/-! ### 1. Commutator bound, nilpotency class, and conjugacy-class dichotomy -/

section Dichotomy

variable {G : Type u} [Group G] {Z : Subgroup G}

/-- If `G ⧸ Z` is commutative, then the commutator subgroup `commutator G` lies in `Z`. -/
theorem commutator_le_of_quot_abelian [Z.Normal] (hq : IsMulCommutative (G ⧸ Z)) :
    commutator G ≤ Z := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' Z (x * y * x⁻¹ * y⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq.is_comm.comm (QuotientGroup.mk' Z x)]
  group

/-- If `Z ≤ Z(G)` and `G ⧸ Z` is commutative, then `G` has nilpotency class at most `2`. -/
theorem nilpotencyClass_le_two_of_quot_abelian [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (hq : IsMulCommutative (G ⧸ Z)) :
    Group.nilpotencyClass G ≤ 2 :=
  Group.nilpotencyClass_le_two_of_commutator_le_center ((commutator_le_of_quot_abelian hq).trans hZ)

/-- The conjugacy class of a central element `g ∈ Z(G)` is the singleton `{g}`. -/
theorem conjClasses_carrier_of_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    (ConjClasses.mk g).carrier = {g} := by
  ext x
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h1 : c * x = g * c := by rw [← hc]; group
    rw [← Subgroup.mem_center_iff.mp hg c] at h1
    exact mul_left_cancel h1
  · rintro rfl
    exact ⟨1, by simp⟩

/-- A central element `g ∈ Z(G)` has trivial `Z`-stabilizer `Ann_Z([g]) = ⊥`. -/
theorem annZ_mk_of_mem_center (hZ : Z ≤ Subgroup.center G) {g : G}
    (hg : g ∈ Subgroup.center G) :
    annZ hZ (ConjClasses.mk g) = ⊥ := by
  ext z
  rw [mem_annZ_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨hz, hmk⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hzg : z * g ∈ Subgroup.center G := Subgroup.mul_mem _ (hZ hz) hg
    rw [Subgroup.mem_center_iff.mp hzg c, mul_assoc, mul_inv_cancel, mul_one] at hc
    exact mul_right_cancel (hc.trans (one_mul g).symm)
  · rintro rfl
    exact ⟨Z.one_mem, by simp⟩

/-- When `Z ≤ Z(G)` has prime order `p` and `G ⧸ Z` is abelian, every non-central element
`g ∉ Z(G)` has full `Z`-stabilizer `Ann_Z([g]) = Z`. -/
theorem annZ_mk_of_not_mem_center [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    {g : G} (hg : g ∉ Subgroup.center G) :
    annZ hZ (ConjClasses.mk g) = Z := by
  have hle : annZ hZ (ConjClasses.mk g) ≤ Z := annZ_le hZ _
  rw [Subgroup.mem_center_iff] at hg
  push Not at hg
  obtain ⟨x, hx⟩ := hg
  set z : G := x * g * x⁻¹ * g⁻¹
  have hz_mem : z ∈ Z := commutator_le_of_quot_abelian hq (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top x) (Subgroup.mem_top g))
  have hz_ne : z ≠ 1 := by
    intro h1
    apply hx
    have h2 : x * g * x⁻¹ = g := mul_inv_eq_one.mp h1
    calc
      x * g = x * g * x⁻¹ * x := by group
      _ = g * x := by rw [h2]
  have hz_ann : z ∈ annZ hZ (ConjClasses.mk g) := by
    rw [mem_annZ_iff]
    refine ⟨hz_mem, ?_⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]
    refine (isConj_iff.mpr ⟨x, ?_⟩).symm
    change x * g * x⁻¹ = x * g * x⁻¹ * g⁻¹ * g
    group
  have hcard_ne_one : Nat.card (annZ hZ (ConjClasses.mk g)) ≠ 1 := by
    intro h1
    have hbot : annZ hZ (ConjClasses.mk g) = ⊥ :=
      (Subgroup.card_eq_one (H := annZ hZ (ConjClasses.mk g))).mp h1
    exact hz_ne (Subgroup.mem_bot.mp (hbot ▸ hz_ann))
  have hdvd : Nat.card (annZ hZ (ConjClasses.mk g)) ∣ p :=
    hZcard ▸ Subgroup.card_dvd_of_le hle
  have hcard_eq : Nat.card (annZ hZ (ConjClasses.mk g)) = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hcard_ne_one
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_eq, hZcard])

/-- When `Z ≤ Z(G)` has prime order `p` and `G ⧸ Z` is abelian, the conjugacy class of any
non-central element `g ∉ Z(G)` is the coset `{z * g | z ∈ Z}`. -/
theorem conjClasses_carrier_of_not_mem_center [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {g : G} (hg : g ∉ Subgroup.center G) :
    (ConjClasses.mk g).carrier = {x : G | ∃ z ∈ Z, z * g = x} := by
  ext x
  rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_ofPred_eq]
  constructor
  · intro hx
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨x * g⁻¹, ?_, by group⟩
    have hx_eq : x = c⁻¹ * g * c := by rw [← hc]; group
    have hcomm_eq : x * g⁻¹ = ⁅c⁻¹, g⁆ := by
      rw [hx_eq, commutatorElement_def]
      group
    rw [hcomm_eq]
    exact commutator_le_of_quot_abelian hq (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top c⁻¹) (Subgroup.mem_top g))
  · rintro ⟨z, hz, rfl⟩
    have hann : z ∈ annZ hZ (ConjClasses.mk g) := by
      rw [annZ_mk_of_not_mem_center hZ hp hZcard hq hg]
      exact hz
    have hmk := ((mem_annZ_iff hZ _).mp hann).2
    simpa [zMulClass_mk] using hmk

end Dichotomy

/-! ### 2. Orbit counts and generalized Harada invariants -/

section OrbitInvariants

variable {G : Type u} [Group G] {Z : Subgroup G}

private theorem quot_isConj_iff_eq [Z.Normal] (hq : IsMulCommutative (G ⧸ Z)) (u v : G ⧸ Z) :
    IsConj u v ↔ u = v := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, hc⟩
    rw [hq.is_comm.comm c u, mul_assoc, mul_inv_cancel, mul_one] at hc
    exact hc
  · rintro rfl
    exact ⟨1, by simp⟩

private noncomputable def quotEquivConjClassesOfAbelian [Z.Normal]
    (hq : IsMulCommutative (G ⧸ Z)) : (G ⧸ Z) ≃ ConjClasses (G ⧸ Z) :=
  Equiv.ofBijective ConjClasses.mk
    ⟨fun u v h ↦ (quot_isConj_iff_eq hq u v).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h),
      ConjClasses.exists_rep⟩

@[simp]
private theorem quotEquivConjClassesOfAbelian_apply [Z.Normal]
    (hq : IsMulCommutative (G ⧸ Z)) (u : G ⧸ Z) :
    quotEquivConjClassesOfAbelian hq u = ConjClasses.mk u :=
  (rfl)

private def centerQuotSubgroup (Z : Subgroup G) [Z.Normal] : Subgroup (G ⧸ Z) :=
  (Subgroup.center G).map (QuotientGroup.mk' Z)

private theorem mk'_mem_centerQuotSubgroup_iff [Z.Normal] (hZ : Z ≤ Subgroup.center G) (g : G) :
    QuotientGroup.mk' Z g ∈ centerQuotSubgroup Z ↔ g ∈ Subgroup.center G := by
  simp only [centerQuotSubgroup, Subgroup.mem_map]
  constructor
  · rintro ⟨c, hc, hcg⟩
    have hmem : g * c⁻¹ ∈ Z := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' Z (g * c⁻¹) = 1
      rw [map_mul, map_inv, hcg, mul_inv_cancel]
    have hmul : (g * c⁻¹) * c ∈ Subgroup.center G := Subgroup.mul_mem _ (hZ hmem) hc
    simpa [mul_assoc] using hmul
  · intro hg
    exact ⟨g, hg, rfl⟩

private theorem natCard_centerQuotSubgroup_mul [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    Nat.card (centerQuotSubgroup Z) * Nat.card Z = Nat.card (Subgroup.center G) := by
  let f : Subgroup.center G →* G ⧸ Z := (QuotientGroup.mk' Z).comp (Subgroup.center G).subtype
  have hrange : f.range = centerQuotSubgroup Z := by
    ext u
    simp only [MonoidHom.mem_range, centerQuotSubgroup, Subgroup.mem_map, f,
      MonoidHom.comp_apply, Subgroup.coe_subtype, Subtype.exists, exists_prop]
  have hker : f.ker = Z.subgroupOf (Subgroup.center G) := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, f, MonoidHom.comp_apply,
      Subgroup.coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hcard_range : Nat.card (Subgroup.center G ⧸ f.ker) = Nat.card (centerQuotSubgroup Z) := by
    rw [← hrange]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hcard_ker : Nat.card f.ker = Nat.card Z := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ).toEquiv
  rw [← hcard_range, ← hcard_ker]
  exact Subgroup.index_mul_card f.ker

private theorem natCard_centerQuotSubgroup [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hZcard : Nat.card Z = p) :
    Nat.card (centerQuotSubgroup Z) = Nat.card (Subgroup.center G) / p := by
  have hmul : Nat.card (centerQuotSubgroup Z) * p = Nat.card (Subgroup.center G) :=
    hZcard ▸ natCard_centerQuotSubgroup_mul hZ
  have hp_pos : 0 < p := hZcard ▸ Nat.card_pos
  exact Nat.eq_div_of_mul_eq_left hp_pos.ne' hmul

private theorem orbitAnnZ_mk_eq_bot_iff [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    (u : G ⧸ Z) :
    orbitAnnZ hZ (ConjClasses.mk u) = ⊥ ↔ u ∈ centerQuotSubgroup Z := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  rw [← ConjClasses.map_mk, orbitAnnZ_map_mk, mk'_mem_centerQuotSubgroup_iff hZ]
  by_cases hg : g ∈ Subgroup.center G
  · simp [hg, annZ_mk_of_mem_center hZ hg]
  · simp only [hg, iff_false]
    rw [annZ_mk_of_not_mem_center hZ hp hZcard hq hg]
    intro hbot
    have h1 : p = 1 := by rw [← hZcard, hbot, Subgroup.card_bot]
    exact hp.ne_one h1

private theorem orbitAnnZ_mk_eq_self_iff [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    (u : G ⧸ Z) :
    orbitAnnZ hZ (ConjClasses.mk u) = Z ↔ u ∉ centerQuotSubgroup Z := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  rw [← ConjClasses.map_mk, orbitAnnZ_map_mk, mk'_mem_centerQuotSubgroup_iff hZ]
  by_cases hg : g ∈ Subgroup.center G
  · simp only [hg, not_true_eq_false, iff_false]
    rw [annZ_mk_of_mem_center hZ hg]
    intro hbot
    have h1 : p = 1 := by rw [← hZcard, ← hbot, Subgroup.card_bot]
    exact hp.ne_one h1
  · simp [hg, annZ_mk_of_not_mem_center hZ hp hZcard hq hg]

private theorem centralKer_eq_bot_of_ne_one [Finite Z] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) {φ : Z →* ℂˣ} (hφ : φ ≠ 1) :
    centralKer hZ φ = ⊥ := by
  have hdvd : Nat.card (centralKer hZ φ) ∣ p :=
    hZcard ▸ Subgroup.card_dvd_of_le (centralKer_le hZ φ)
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact (Subgroup.card_eq_one (H := centralKer hZ φ)).mp h1
  · exfalso
    have heq : centralKer hZ φ = Z :=
      Subgroup.eq_of_le_of_card_ge (centralKer_le hZ φ) (by rw [hp', hZcard])
    apply hφ
    apply MonoidHom.ext
    intro z
    have hz : (z : G) ∈ centralKer hZ φ := by rw [heq]; exact z.2
    obtain ⟨_, hval⟩ := (mem_centralKer_iff hZ φ).mp hz
    exact hval

/-- When `Z ≤ Z(G)` has prime order `p` and `G ⧸ Z` is abelian,
`|I(G : Z)_{1}| = |Z(G)| / p`. -/
theorem orbitIndexCard_bot_of_quot_abelian [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) :
    orbitIndexCard hZ ⊥ = Nat.card (Subgroup.center G) / p := by
  rw [orbitIndexCard_def, ← natCard_centerQuotSubgroup hZ hZcard]
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨(quotEquivConjClassesOfAbelian hq).symm q.1, by
        have h1 : orbitAnnZ hZ (ConjClasses.mk ((quotEquivConjClassesOfAbelian hq).symm q.1)) =
            ⊥ := by
          rw [← quotEquivConjClassesOfAbelian_apply hq,
            (quotEquivConjClassesOfAbelian hq).apply_symm_apply]
          exact q.2
        exact (orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq _).mp h1⟩
      invFun := fun u ↦ ⟨quotEquivConjClassesOfAbelian hq u.1,
        (orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq u.1).mpr u.2⟩
      left_inv := fun q ↦ Subtype.ext ((quotEquivConjClassesOfAbelian hq).apply_symm_apply q.1)
      right_inv := fun u ↦ Subtype.ext ((quotEquivConjClassesOfAbelian hq).symm_apply_apply u.1) }

/-- When `Z ≤ Z(G)` has prime order `p`, `G ⧸ Z` is abelian, and `|G / Z(G)| = p ^ s`,
`|I(G : Z)_Z| = (p ^ s - 1) * (|Z(G)| / p)`. -/
theorem orbitIndexCard_top_of_quot_abelian [Finite G] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    orbitIndexCard hZ Z = (p ^ s - 1) * (Nat.card (Subgroup.center G) / p) := by
  classical
  let _ : Fintype (G ⧸ Z) := Fintype.ofFinite (G ⧸ Z)
  have hbij : orbitIndexCard hZ Z =
      Nat.card {u : G ⧸ Z // u ∉ centerQuotSubgroup Z} := by
    rw [orbitIndexCard_def]
    refine Nat.card_congr
      { toFun := fun q ↦ ⟨(quotEquivConjClassesOfAbelian hq).symm q.1, by
          have h1 : orbitAnnZ hZ (ConjClasses.mk ((quotEquivConjClassesOfAbelian hq).symm q.1)) =
              Z := by
            rw [← quotEquivConjClassesOfAbelian_apply hq,
              (quotEquivConjClassesOfAbelian hq).apply_symm_apply]
            exact q.2
          exact (orbitAnnZ_mk_eq_self_iff hZ hp hZcard hq _).mp h1⟩
        invFun := fun u ↦ ⟨quotEquivConjClassesOfAbelian hq u.1,
          (orbitAnnZ_mk_eq_self_iff hZ hp hZcard hq u.1).mpr u.2⟩
        left_inv := fun q ↦ Subtype.ext ((quotEquivConjClassesOfAbelian hq).apply_symm_apply q.1)
        right_inv := fun u ↦
          Subtype.ext ((quotEquivConjClassesOfAbelian hq).symm_apply_apply u.1) }
  have hsum : Nat.card (centerQuotSubgroup Z) +
      Nat.card {u : G ⧸ Z // u ∉ centerQuotSubgroup Z} = Nat.card (G ⧸ Z) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
  have hqcard : Nat.card (G ⧸ Z) = p ^ s * Nat.card (centerQuotSubgroup Z) := by
    have h1 : Nat.card (G ⧸ Z) * p = Nat.card G := by
      rw [← hZcard, ← Subgroup.index_eq_card]
      exact Subgroup.index_mul_card Z
    have h2 : Nat.card G = p ^ s * Nat.card (Subgroup.center G) := by
      rw [← hs, ← Subgroup.index_eq_card]
      exact (Subgroup.index_mul_card (Subgroup.center G)).symm
    have h3 : Nat.card (centerQuotSubgroup Z) * p = Nat.card (Subgroup.center G) :=
      hZcard ▸ natCard_centerQuotSubgroup_mul hZ
    have h4 : Nat.card (G ⧸ Z) * p = (p ^ s * Nat.card (centerQuotSubgroup Z)) * p := by
      rw [h1, h2, ← h3, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hp.pos h4
  have hpow_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
  have hsub : Nat.card {u : G ⧸ Z // u ∉ centerQuotSubgroup Z} =
      (p ^ s - 1) * Nat.card (centerQuotSubgroup Z) := by
    rw [Nat.sub_mul, one_mul]
    omega
  rw [hbij, hsub, natCard_centerQuotSubgroup hZ hZcard]

private theorem classSumCenter_mk_of_mem_center [Fintype G] [DecidableEq G] {g : G}
    (hg : g ∈ Subgroup.center G) :
    (TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk g) : MonoidAlgebra ℂ G) =
      MonoidAlgebra.of ℂ G g := by
  ext x
  rw [TauCeti.classSumCenter_coe, TauCeti.classSum_coeff, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : ConjClasses.mk x = ConjClasses.mk g ↔ g = x := by
    rw [← ConjClasses.mem_carrier_iff_mk_eq, conjClasses_carrier_of_mem_center hg,
      Set.mem_singleton_iff, eq_comm]
  simp only [hiff]

private theorem classSumCenter_mk_mul_of_mem_center [Fintype G] [DecidableEq G] {a b : G}
    (ha : a ∈ Subgroup.center G) (hb : b ∈ Subgroup.center G) :
    TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk a) *
        TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk b) =
      TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (a * b)) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, classSumCenter_mk_of_mem_center ha,
    classSumCenter_mk_of_mem_center hb,
    classSumCenter_mk_of_mem_center (Subgroup.mul_mem _ ha hb), map_mul]

/-- For a finite group `G` with central subgroup `Z` of prime order `p`, abelian quotient `G ⧸ Z`,
and any nontrivial character `φ : Z →* ℂˣ`, `γ_φ(G) = (|Z(G)| / p) ^ (|Z(G)| / p)`. -/
theorem gammaPhi_of_quot_abelian [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    {φ : Z →* ℂˣ} (hφ : φ ≠ 1) :
    gammaPhi hZ φ =
      (Nat.card (Subgroup.center G) / p : ℝ) ^ (Nat.card (Subgroup.center G) / p) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let C := centerQuotSubgroup Z
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  have hker : centralKer hZ φ = ⊥ := centralKer_eq_bot_of_ne_one hZ hp hZcard hφ
  have hsurj : ∀ u : C, ∃ a : Subgroup.center G, QuotientGroup.mk' Z a.1 = u.1 := fun u ↦ by
    obtain ⟨a, ha, hau⟩ := u.2
    exact ⟨⟨a, ha⟩, hau⟩
  let s : C → Subgroup.center G := fun u ↦ if u = 1 then 1 else (hsurj u).choose
  have hs_mk : ∀ u : C, QuotientGroup.mk' Z (s u).1 = u.1 := fun u ↦ by
    dsimp only [s]
    split_ifs with hu
    · subst hu; exact map_one _
    · exact (hsurj u).choose_spec
  have hs_one : s 1 = 1 := by simp [s]
  have hα_mem : ∀ u w : C, (s u).1 * (s w).1 * ((s (u * w)).1)⁻¹ ∈ Z := fun u w ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' Z ((s u).1 * (s w).1 * ((s (u * w)).1)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs_mk, hs_mk, hs_mk, Subgroup.coe_mul, mul_inv_cancel]
  let α : C → C → Z := fun u w ↦ ⟨(s u).1 * (s w).1 * ((s (u * w)).1)⁻¹, hα_mem u w⟩
  let rep : ConjClasses (G ⧸ Z) → ConjClasses G := fun q ↦
    if hu : (quotEquivConjClassesOfAbelian hq).symm q ∈ C then
      ConjClasses.mk (s ⟨(quotEquivConjClassesOfAbelian hq).symm q, hu⟩).1
    else
      orbitRep hZ q
  have hrep : ∀ q : ConjClasses (G ⧸ Z), ConjClasses.map (QuotientGroup.mk' Z) (rep q) = q := by
    intro q
    dsimp only [rep]
    split_ifs with hu
    · rw [ConjClasses.map_mk, hs_mk, ← quotEquivConjClassesOfAbelian_apply hq,
        (quotEquivConjClassesOfAbelian hq).apply_symm_apply]
    · exact map_mk_orbitRep hZ q
  let eIdx : C ≃ {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    { toFun := fun u ↦ ⟨quotEquivConjClassesOfAbelian hq u.1, by
        rw [hker, quotEquivConjClassesOfAbelian_apply,
          (orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq u.1).mpr u.2]⟩
      invFun := fun q ↦ ⟨(quotEquivConjClassesOfAbelian hq).symm q.1, by
        have hbot : orbitAnnZ hZ (ConjClasses.mk ((quotEquivConjClassesOfAbelian hq).symm q.1)) =
            ⊥ := by
          rw [← quotEquivConjClassesOfAbelian_apply hq,
            (quotEquivConjClassesOfAbelian hq).apply_symm_apply]
          exact le_bot_iff.mp (hker ▸ q.2)
        exact (orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq _).mp hbot⟩
      left_inv := fun u ↦ Subtype.ext ((quotEquivConjClassesOfAbelian hq).symm_apply_apply u.1)
      right_inv := fun q ↦
        Subtype.ext ((quotEquivConjClassesOfAbelian hq).apply_symm_apply q.1) }
  let v : C → Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    fun u ↦ centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u).1)
  have hv_eq : ∀ u : C, phiBasisVec hZ φ rep (eIdx u) = v u := fun u ↦ by
    simp only [phiBasisVec_apply, rep, eIdx, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      u.2, ↓reduceDIte, Subtype.coe_eta, v]
  have hv_mul : ∀ u w : C, v u * v w = (φ (α u w) : ℂ) • v (u * w) := fun u w ↦ by
    have hsw : (s u).1 * (s w).1 = (α u w : G) * (s (u * w)).1 := by
      change (s u).1 * (s w).1 = ((s u).1 * (s w).1 * ((s (u * w)).1)⁻¹) * (s (u * w)).1
      group
    dsimp only [v]
    calc
      (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u).1)) *
          (centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s w).1))
          = (centralIdempotent hZ φ * centralIdempotent hZ φ) *
              (TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s u).1) *
                TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s w).1)) := by ring
      _ = centralIdempotent hZ φ *
            TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk ((s u).1 * (s w).1)) := by
          rw [centralIdempotent_mul_self, classSumCenter_mk_mul_of_mem_center (s u).2 (s w).2]
      _ = centralIdempotent hZ φ *
            TauCeti.classSumCenter (k := ℂ)
              (zMulClass hZ (α u w) (ConjClasses.mk (s (u * w)).1)) := by
          rw [zMulClass_mk, ← hsw]
      _ = (φ (α u w) : ℂ) •
            (centralIdempotent hZ φ *
              TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (s (u * w)).1)) :=
          centralIdempotent_mul_classSumCenter_zMulClass hZ φ (α u w) _
  have hv_mem : ∀ u : C, v u ∈ phiIdeal hZ φ := fun u ↦
    centralIdempotent_mul_mem_phiIdeal hZ φ _
  have hrep_z : ∀ q : ConjClasses (G ⧸ Z), ∃ z : Z, zMulClass hZ z (orbitRep hZ q) = rep q :=
    fun q ↦ (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ q) (rep q)).mp
      ((map_mk_orbitRep hZ q).trans (hrep q).symm)
  choose zf hzf using hrep_z
  let b : Module.Basis C ℂ (phiIdeal hZ φ) :=
    ((phiBasis hZ φ).reindex eIdx.symm).unitsSMul (fun u ↦ φ (zf (eIdx u).1))
  have hb_apply : ∀ u : C, (b u : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) = v u := fun u ↦ by
    simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Units.smul_def, SetLike.val_smul, phiBasis_apply]
    rw [← hv_eq u, phiBasisVec_apply, phiBasisVec_apply,
      ← centralIdempotent_mul_classSumCenter_zMulClass, hzf (eIdx u).1]
  have htr : ∀ u : C,
      LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) (Algebra.lmul ℂ _ (v u)) =
        if u = 1 then (Nat.card C : ℂ) else 0 := fun u ↦ by
    rw [trace_lmul_of_basis_phiIdeal hZ φ b (hv_mem u)]
    have hterm : ∀ w : C,
        b.repr ⟨v u * (b w).1, mul_mem_phiIdeal_left hZ φ (hv_mem u) (b w).1⟩ w =
          if u = 1 then 1 else 0 := fun w ↦ by
      have helem : (⟨v u * (b w).1, mul_mem_phiIdeal_left hZ φ (hv_mem u) (b w).1⟩ :
          phiIdeal hZ φ) = (φ (α u w) : ℂ) • b (u * w) := by
        apply Subtype.ext
        change v u * (b w).1 = (φ (α u w) : ℂ) • (b (u * w)).1
        rw [hb_apply, hb_apply, hv_mul]
      rw [helem, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul]
      by_cases hu : u = 1
      · subst hu
        have hα1 : α 1 w = 1 := by
          apply Subtype.ext
          change (s 1).1 * (s w).1 * ((s (1 * w)).1)⁻¹ = 1
          rw [hs_one, OneMemClass.coe_one, one_mul, one_mul, mul_inv_cancel]
        rw [one_mul, hα1, map_one, Units.val_one]
        simp
      · have hne : u * w ≠ w := fun h ↦ hu (mul_right_cancel (h.trans (one_mul w).symm))
        simp [hu, hne]
    simp_rw [hterm]
    split_ifs with hu
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_eq_nat_card]
    · simp
  have hconj : ∀ u : C,
      centerConj G (v u) = (((φ (α u⁻¹ u))⁻¹ : ℂˣ) : ℂ) • v u⁻¹ := fun u ↦ by
    have hinv : ((s u).1)⁻¹ = ((α u⁻¹ u)⁻¹ : Z).1 * (s u⁻¹).1 := by
      have h1 : (α u⁻¹ u : G) = (s u⁻¹).1 * (s u).1 := by
        change (s u⁻¹).1 * (s u).1 * ((s (u⁻¹ * u)).1)⁻¹ = (s u⁻¹).1 * (s u).1
        rw [inv_mul_cancel, hs_one, OneMemClass.coe_one, inv_one, mul_one]
      have h2 : ((α u⁻¹ u)⁻¹ : Z).1 = ((s u⁻¹).1 * (s u).1)⁻¹ := by
        change (α u⁻¹ u : G)⁻¹ = _; rw [h1]
      rw [h2, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    dsimp only [v]
    rw [centerConj_mul, centerConj_centralIdempotent, centerConj_classSumCenter,
      ConjClasses.inv_mk, hinv, ← zMulClass_mk hZ (α u⁻¹ u)⁻¹ (s u⁻¹).1,
      centralIdempotent_mul_classSumCenter_zMulClass, map_inv]
  have hinner : ∀ u w : C,
      traceForm (centerConj G) (v u) (v w) = if u = w then (Nat.card C : ℂ) else 0 := fun u w ↦ by
    rw [traceForm_def, hconj u, Algebra.smul_mul_assoc, hv_mul u⁻¹ w, smul_smul, map_smul,
      map_smul, htr (u⁻¹ * w), smul_eq_mul]
    by_cases huw : u = w
    · subst huw
      rw [inv_mul_cancel, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      simp
    · have hne : u⁻¹ * w ≠ 1 := fun h ↦ huw (by
        have h1 : w = u := by simpa using congrArg (u * ·) h
        exact h1.symm)
      simp [huw, hne]
  rw [gammaPhi_eq_gramDet_of_reps hZ φ rep hrep,
    ← gramDet_reindex (centerConj G) (phiBasisVec hZ φ rep) eIdx, gramDet_def]
  have hmat : gramMatrix (centerConj G) (phiBasisVec hZ φ rep ∘ eIdx) =
      Matrix.diagonal (fun _ : C ↦ (Nat.card C : ℂ)) := by
    ext u w
    rw [gramMatrix_apply, Function.comp_apply, Function.comp_apply, hv_eq, hv_eq, hinner,
      Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    norm_pow, Complex.norm_natCast, natCard_centerQuotSubgroup hZ hZcard,
    Nat.cast_div (hZcard ▸ Subgroup.card_dvd_of_le hZ) (Nat.cast_ne_zero.mpr hp.ne_zero)]

/-- For a finite group `G` with central subgroup `Z` of prime order `p`, abelian quotient `G ⧸ Z`,
and any nontrivial character `φ : Z →* ℂˣ`, `c_φ(G) = (|G| / p) ^ (|Z(G)| / p)`. -/
theorem cPhi_of_quot_abelian [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    {φ : Z →* ℂˣ} (hφ : φ ≠ 1) :
    cPhi hZ φ = (Nat.card G / p) ^ (Nat.card (Subgroup.center G) / p) := by
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  have hker : centralKer hZ φ = ⊥ := centralKer_eq_bot_of_ne_one hZ hp hZcard hφ
  let eIdx : centerQuotSubgroup Z ≃
      {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    { toFun := fun u ↦ ⟨quotEquivConjClassesOfAbelian hq u.1, by
        rw [hker, quotEquivConjClassesOfAbelian_apply,
          (orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq u.1).mpr u.2]⟩
      invFun := fun q ↦ ⟨(quotEquivConjClassesOfAbelian hq).symm q.1, by
        have hbot : orbitAnnZ hZ (ConjClasses.mk ((quotEquivConjClassesOfAbelian hq).symm q.1)) =
            ⊥ := by
          rw [← quotEquivConjClassesOfAbelian_apply hq,
            (quotEquivConjClassesOfAbelian hq).apply_symm_apply]
          exact le_bot_iff.mp (hker ▸ q.2)
        exact (orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq _).mp hbot⟩
      left_inv := fun u ↦ Subtype.ext ((quotEquivConjClassesOfAbelian hq).symm_apply_apply u.1)
      right_inv := fun q ↦
        Subtype.ext ((quotEquivConjClassesOfAbelian hq).apply_symm_apply q.1) }
  rw [cPhi_eq_prod]
  have hfactor : ∀ q : {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ},
      orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1)) =
        Nat.card G / p := fun q ↦ by
    have hbot : orbitAnnZ hZ q.1 = ⊥ := le_bot_iff.mp (hker ▸ q.2)
    rw [hbot, Subgroup.card_bot, Nat.div_one, hZcard]
    obtain ⟨u, hu⟩ := ConjClasses.exists_rep q.1
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
    have hmem_c : g ∈ Subgroup.center G := by
      rw [← mk'_mem_centerQuotSubgroup_iff hZ, ← orbitAnnZ_mk_eq_bot_iff hZ hp hZcard hq, hu]
      exact hbot
    rw [← hu, orbitCentralizerCard_mk]
    have hcent : Subgroup.centralizer ({g} : Set G) = ⊤ := by
      ext x
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, Subgroup.mem_top, iff_true]
      rintro m rfl
      exact (Subgroup.mem_center_iff.mp hmem_c x).symm
    rw [hcent, Subgroup.card_top]
  simp_rw [hfactor]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_congr eIdx.symm,
    natCard_centerQuotSubgroup hZ hZcard]

/-- For a finite group `G` with central subgroup `Z` of prime order `p`, abelian quotient `G ⧸ Z`,
`|G / Z(G)| = p ^ s`, and any nontrivial character `φ : Z →* ℂˣ`,
`μ_φ(G) = ((p : ℝ) ^ s)⁻¹ ^ (|Z(G)| / p)`. -/
theorem muPhi_of_quot_abelian [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    {s : ℕ} (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s)
    {φ : Z →* ℂˣ} (hφ : φ ≠ 1) :
    muPhi hZ φ = ((p : ℝ) ^ s)⁻¹ ^ (Nat.card (Subgroup.center G) / p) := by
  have hdvd : p ∣ Nat.card (Subgroup.center G) := hZcard ▸ Subgroup.card_dvd_of_le hZ
  have hGcard : Nat.card G / p = p ^ s * (Nat.card (Subgroup.center G) / p) := by
    have h1 : Nat.card G = p ^ s * Nat.card (Subgroup.center G) := by
      rw [← hs, ← Subgroup.index_eq_card]
      exact (Subgroup.index_mul_card (Subgroup.center G)).symm
    rw [h1, Nat.mul_div_assoc _ hdvd]
  have ht_pos : 0 < Nat.card (Subgroup.center G) / p :=
    Nat.div_pos (hZcard ▸ Subgroup.card_le_of_le hZ) hp.pos
  have ht_ne : ((Nat.card (Subgroup.center G) / p : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ht_pos.ne'
  rw [muPhi_def, gammaPhi_of_quot_abelian hZ hp hZcard hq hφ,
    cPhi_of_quot_abelian hZ hp hZcard hq hφ, hGcard, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    ← Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hp.ne_zero), ← div_pow]
  congr 1
  field_simp [ht_ne]

end OrbitInvariants

/-! ### 3. Closed formula for `h(G)`, parity of the exponent, and integrality -/

section HaradaFormula

variable {G : Type u} [Group G] {Z : Subgroup G}

private theorem pred_mul_geom_sum (p s : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range s, p ^ i) = p ^ s - 1 := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have hk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hsub : (p - 1) * p ^ k = p ^ k * p - p ^ k := by
      rw [Nat.sub_mul, one_mul, mul_comm]
    rw [hsub]
    have hle : p ^ k ≤ p ^ k * p := Nat.le_mul_of_pos_right _ hp
    omega

private theorem le_geom_sum (p s : ℕ) (hp : 1 ≤ p) :
    s ≤ ∑ i ∈ Finset.range s, p ^ i := by
  calc
    s = ∑ _i ∈ Finset.range s, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range s, p ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i p hp

private theorem muVal_eq_one_of_isMulCommutative {A : Type u} [Group A] [Finite A]
    [IsMulCommutative A] : muVal A = 1 := by
  rw [← muPhi_bot (G := A)]
  exact muPhi_of_isMulCommutative (A := A) (Z := ⊥)
    (bot_le : (⊥ : Subgroup A) ≤ Subgroup.center A) 1

private theorem exists_ne_one_char [Finite Z] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) :
    ∃ φ : Z →* ℂˣ, φ ≠ 1 := by
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1)⟩⟩
  have hcard_hom : 1 < Nat.card (Z →* ℂˣ) := by
    rw [natCard_monoidHom_units_eq Z, hZcard]
    exact hp.one_lt
  have _ : Nontrivial (Z →* ℂˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard_hom
  exact exists_ne (1 : Z →* ℂˣ)

private theorem char_pow_ne_one_of_mem_Ico [Finite Z] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) {φ : Z →* ℂˣ} (hφ : φ ≠ 1)
    {a : ℕ} (ha : a ∈ Finset.Ico 1 p) : φ ^ a ≠ 1 := by
  have _ : IsMulCommutative Z :=
    ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ y.2) x.1)⟩⟩
  have hcard_hom : Nat.card (Z →* ℂˣ) = p := by
    rw [natCard_monoidHom_units_eq Z, hZcard]
  have hdvd : orderOf φ ∣ p := hcard_hom ▸ orderOf_dvd_natCard φ
  have hord : orderOf φ = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦ hφ (orderOf_eq_one_iff.mp h1)
  intro h1
  have hpa : p ∣ a := hord ▸ orderOf_dvd_of_pow_eq_one h1
  obtain ⟨ha1, hap⟩ := Finset.mem_Ico.mp ha
  exact absurd (Nat.le_of_dvd (by omega) hpa) (by omega)

/-- Squared Harada-number formula for a finite group with a prime-order central subgroup and
abelian quotient:
`h(G)^2 = p ^ ((p - 1) * (2 * ∑_{i < s} p ^ i - s) * (|Z(G)| / p))`. -/
theorem haradaNumber_sq_of_quot_abelian [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    {s : ℕ} (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    (Group.haradaNumber G : ℝ) ^ 2 =
      (p : ℝ) ^ ((p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) *
        (Nat.card (Subgroup.center G) / p)) := by
  obtain ⟨φ, hφ⟩ := exists_ne_one_char hZ hp hZcard
  set t := Nat.card (Subgroup.center G) / p
  set S := ∑ i ∈ Finset.range s, p ^ i
  have hgeom : (p - 1) * S = p ^ s - 1 := pred_mul_geom_sum p s hp.pos
  have hs_le : s ≤ S := le_geom_sum p s hp.pos
  have hprod :
      ∏ a ∈ Finset.Ico 1 p, muPhi hZ (φ ^ a) = (((p : ℝ) ^ s)⁻¹ ^ t) ^ (p - 1) := by
    have hterm : ∀ a ∈ Finset.Ico 1 p, muPhi hZ (φ ^ a) = ((p : ℝ) ^ s)⁻¹ ^ t := fun a ha ↦
      muPhi_of_quot_abelian hZ hp hZcard hq hs (char_pow_ne_one_of_mem_Ico hZ hp hZcard hφ ha)
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Ico]
  have hexp :
      2 * ((p ^ s - 1) * t) =
        (p - 1) * (2 * S - s) * t + s * t * (p - 1) := by
    have h1 : 2 * (p ^ s - 1) = (p - 1) * (2 * S - s) + s * (p - 1) := by
      have hle : (p - 1) * s ≤ (p - 1) * (2 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [← hgeom, Nat.mul_sub_left_distrib, mul_comm s (p - 1), Nat.sub_add_cancel hle]
      ring
    calc
      2 * ((p ^ s - 1) * t) = (2 * (p ^ s - 1)) * t := by ring
      _ = ((p - 1) * (2 * S - s) + s * (p - 1)) * t := by rw [h1]
      _ = (p - 1) * (2 * S - s) * t + s * t * (p - 1) := by ring
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [← muVal_eq_haradaNumber_sq, muVal_eq_prime_pow_mul_prod_Ico hZ hp hZcard φ hφ,
    orbitIndexCard_top_of_quot_abelian hZ hp hZcard hq hs, muVal_eq_one_of_isMulCommutative,
    mul_one, hprod, hexp, pow_add]
  have hinv : (((p : ℝ) ^ s)⁻¹ ^ t) ^ (p - 1) = ((p : ℝ) ^ (s * t * (p - 1)))⁻¹ := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_assoc]
  rw [hinv, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp_ne), mul_one]

/-- Real-power formula for Harada's number of a finite group with a prime-order central subgroup
and abelian quotient. -/
theorem haradaNumber_of_quot_abelian_rpow [Finite G] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hZcard : Nat.card Z = p) (hq : IsMulCommutative (G ⧸ Z))
    {s : ℕ} (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    (Group.haradaNumber G : ℝ) =
      (p : ℝ) ^ ((((p : ℝ) - 1) * (2 * (∑ i ∈ Finset.range s, (p : ℝ) ^ i) - (s : ℝ)) / 2) *
        (Nat.card (Subgroup.center G) / p : ℝ)) := by
  set E : ℕ :=
    (p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) * (Nat.card (Subgroup.center G) / p)
  set r : ℝ :=
    (((p : ℝ) - 1) * (2 * (∑ i ∈ Finset.range s, (p : ℝ) ^ i) - (s : ℝ)) / 2) *
      (Nat.card (Subgroup.center G) / p : ℝ)
  have hE_cast : (E : ℝ) = r * 2 := by
    have hs_le : s ≤ 2 * ∑ i ∈ Finset.range s, p ^ i := by
      have := le_geom_sum p s hp.pos
      omega
    have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp.pos
    have h2 : ((2 * (∑ i ∈ Finset.range s, p ^ i) - s : ℕ) : ℝ) =
        2 * (∑ i ∈ Finset.range s, (p : ℝ) ^ i) - (s : ℝ) := by
      rw [Nat.cast_sub hs_le]
      push_cast
      rfl
    have h3 : ((Nat.card (Subgroup.center G) / p : ℕ) : ℝ) =
        (Nat.card (Subgroup.center G) / p : ℝ) := by
      rw [Nat.cast_div (hZcard ▸ Subgroup.card_dvd_of_le hZ) (Nat.cast_ne_zero.mpr hp.ne_zero)]
    dsimp only [E, r]
    rw [Nat.cast_mul, Nat.cast_mul, h1, h2, h3]
    ring
  have hsq : (Group.haradaNumber G : ℝ) ^ 2 = ((p : ℝ) ^ r) ^ 2 := by
    rw [haradaNumber_sq_of_quot_abelian hZ hp hZcard hq hs,
      ← Real.rpow_natCast ((p : ℝ) ^ r) 2, ← Real.rpow_mul (Nat.cast_nonneg p),
      Nat.cast_ofNat, ← hE_cast, Real.rpow_natCast]
  have hnn_lhs : (0 : ℝ) ≤ (Group.haradaNumber G : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos G).le
  have hnn_rhs : (0 : ℝ) ≤ (p : ℝ) ^ r := Real.rpow_nonneg (Nat.cast_nonneg p) r
  exact (sq_eq_sq₀ hnn_lhs hnn_rhs).mp hsq

/-- If `G` is a non-abelian finite `2`-group with `Z = Z(G)` of order `2` and `G ⧸ Z` abelian,
then `G` is an extraspecial `2`-group. -/
theorem isExtraspecialPGroup_two_of_quot_abelian_center_eq [Finite G] [Z.Normal]
    (hGp : IsPGroup 2 G) (hZeq : Z = Subgroup.center G) (hZcard : Nat.card Z = 2)
    (hq : IsMulCommutative (G ⧸ Z)) (hcomm : commutator G ≠ ⊥) :
    IsExtraspecialPGroup 2 G := by
  have hcomm_le : commutator G ≤ Z := commutator_le_of_quot_abelian hq
  have hcomm_eq : commutator G = Z := by
    have hdvd : Nat.card (commutator G) ∣ 2 := hZcard ▸ Subgroup.card_dvd_of_le hcomm_le
    rcases Nat.prime_two.eq_one_or_self_of_dvd _ hdvd with h1 | h2
    · exact absurd ((Subgroup.card_eq_one (H := commutator G)).mp h1) hcomm
    · exact Subgroup.eq_of_le_of_card_ge hcomm_le (by rw [h2, hZcard])
  have hcomm_le_center : commutator G ≤ Subgroup.center G := hZeq ▸ hcomm_le
  have hsq_mem : ∀ x : G, x ^ 2 ∈ Z := fun x ↦ by
    rw [hZeq, Subgroup.mem_center_iff]
    intro y
    have hxy : ⁅x, y⁆ ∈ Z := hcomm_le (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x) (Subgroup.mem_top y))
    have hxy_sq : ⁅x, y⁆ ^ 2 = 1 := by
      have h1 : (⟨⁅x, y⁆, hxy⟩ : Z) ^ 2 = 1 := hZcard ▸ pow_card_eq_one'
      exact congrArg Subtype.val h1
    have hcomm_sq : ⁅x ^ 2, y⁆ = 1 := by
      rw [commutatorElement_pow_left_of_commutator_le_center hcomm_le_center, hxy_sq]
    have hdef : x ^ 2 * y * (x ^ 2)⁻¹ * y⁻¹ = 1 := hcomm_sq
    calc
      y * x ^ 2 = (x ^ 2 * y * (x ^ 2)⁻¹ * y⁻¹)⁻¹ * (x ^ 2 * y) := by group
      _ = x ^ 2 * y := by rw [hdef, inv_one, one_mul]
  have hfrattini_le : frattini G ≤ Z := by
    rw [hGp.frattini_le_iff]
    refine ⟨hq, fun q ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (x ^ 2)).mpr (hsq_mem x)
  have hfrattini_eq : frattini G = commutator G :=
    le_antisymm (hcomm_eq.symm ▸ hfrattini_le) hGp.commutator_le_frattini
  rw [isExtraspecialPGroup_iff]
  exact ⟨hGp, hfrattini_eq, hcomm_eq.trans hZeq, hZeq ▸ hZcard⟩

/-- For a finite `p`-group `G` with a central subgroup `Z` of order `p` and abelian quotient
`G ⧸ Z`, the integer exponent `(p - 1) * (2 * ∑_{i < s} p ^ i - s) * (|Z(G)| / p)` is even. -/
theorem even_exponent_of_quot_abelian [Finite G] [Z.Normal] {p : ℕ} (hp : p.Prime)
    (hGp : IsPGroup p G) (hZ : Z ≤ Subgroup.center G) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    Even ((p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) *
      (Nat.card (Subgroup.center G) / p)) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · by_cases hZeq : Z = Subgroup.center G
    · by_cases hcomm : commutator G = ⊥
      · have hcent_top : Subgroup.center G = ⊤ := by
          ext x
          simp only [Subgroup.mem_center_iff, Subgroup.mem_top, iff_true]
          intro y
          have hc_mem : ⁅y, x⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
          rw [hcomm, Subgroup.mem_bot] at hc_mem
          have hdef : y * x * y⁻¹ * x⁻¹ = 1 := hc_mem
          calc
            y * x = (y * x * y⁻¹ * x⁻¹) * (x * y) := by group
            _ = x * y := by rw [hdef, one_mul]
        have hs0 : s = 0 := by
          have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 := by
            rw [hcent_top, Nat.card_eq_one_iff_unique]
            exact ⟨⟨fun u v ↦ by
              obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective ⊤ u
              obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective ⊤ v
              rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
              exact Subgroup.mem_top _⟩, ⟨1⟩⟩
          have hpow : 2 ^ s = 2 ^ 0 := hs.symm.trans h1
          exact Nat.pow_right_injective (by decide : 1 < 2) hpow
        subst hs0
        simp
      · have hextra : IsExtraspecialPGroup 2 G :=
          isExtraspecialPGroup_two_of_quot_abelian_center_eq hGp hZeq hZcard hq hcomm
        have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        obtain ⟨m, _, _, hqcard, _⟩ := hextra.exists_rank_and_natCard
        have hs_eq : s = 2 * m :=
          Nat.pow_right_injective (by decide : 1 < 2) (hs.symm.trans hqcard)
        have heven_mid : Even (2 * (∑ i ∈ Finset.range s, 2 ^ i) - s) := by
          rw [hs_eq]
          refine ⟨∑ i ∈ Finset.range (2 * m), 2 ^ i - m, ?_⟩
          have hle : m ≤ ∑ i ∈ Finset.range (2 * m), 2 ^ i := by
            have := le_geom_sum 2 (2 * m) (by decide)
            omega
          omega
        exact (heven_mid.mul_left _).mul_right _
    · have hcenter_pgroup : IsPGroup 2 (Subgroup.center G) := hGp.to_subgroup _
      obtain ⟨c, hc⟩ := hcenter_pgroup.exists_card_eq
      have hle_card : Nat.card Z ≤ Nat.card (Subgroup.center G) := Subgroup.card_le_of_le hZ
      have hne_card : Nat.card Z ≠ Nat.card (Subgroup.center G) := fun heq ↦
        hZeq (Subgroup.eq_of_le_of_card_ge hZ heq.symm.le)
      have hlt : 2 < 2 ^ c := by omega
      have hc2 : 2 ≤ c := by
        by_contra h
        have hc_le : c ≤ 1 := by omega
        have : 2 ^ c ≤ 2 := by
          calc
            2 ^ c ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hc_le
            _ = 2 := pow_one 2
        omega
      have heven_t : Even (Nat.card (Subgroup.center G) / 2) := by
        rw [hc, show c = (c - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2),
          show c - 1 = (c - 2) + 1 by omega, pow_succ]
        exact ⟨2 ^ (c - 2), by ring⟩
      exact heven_t.mul_left _
  · have heven_pred : Even (p - 1) := by
      refine ⟨(p - 1) / 2, ?_⟩
      omega
    exact (heven_pred.mul_right _).mul_right _

/-- Exact natural-power formula for Harada's number in `ℚ` when `G` is a finite `p`-group with a
central subgroup `Z` of order `p` and abelian quotient `G ⧸ Z`. -/
theorem haradaNumber_of_quot_abelian_nat_pow [Finite G] [Z.Normal] {p : ℕ} (hp : p.Prime)
    (hGp : IsPGroup p G) (hZ : Z ≤ Subgroup.center G) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    Group.haradaNumber G =
      (p : ℚ) ^ (((p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) *
        (Nat.card (Subgroup.center G) / p)) / 2) := by
  set E := (p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) *
    (Nat.card (Subgroup.center G) / p)
  have hEven : Even E := even_exponent_of_quot_abelian hp hGp hZ hZcard hq hs
  have hE2 : E = (E / 2) * 2 := by
    obtain ⟨k, hk⟩ := hEven
    omega
  have hsq : (Group.haradaNumber G : ℝ) ^ 2 = ((p : ℝ) ^ (E / 2)) ^ 2 := by
    rw [haradaNumber_sq_of_quot_abelian hZ hp hZcard hq hs, ← pow_mul, ← hE2]
  have hnn_lhs : (0 : ℝ) ≤ (Group.haradaNumber G : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos G).le
  have hnn_rhs : (0 : ℝ) ≤ (p : ℝ) ^ (E / 2) := pow_nonneg (Nat.cast_nonneg p) _
  have hreal : (Group.haradaNumber G : ℝ) = ((p : ℚ) ^ (E / 2) : ℚ) := by
    rw [Rat.cast_pow, Rat.cast_natCast]
    exact (sq_eq_sq₀ hnn_lhs hnn_rhs).mp hsq
  exact Rat.cast_injective hreal

/-- Explicit formula for Harada's number when `p = 2`. -/
theorem haradaNumber_of_quot_abelian_two [Finite G] [Z.Normal]
    (hGp : IsPGroup 2 G) (hZ : Z ≤ Subgroup.center G) (hZcard : Nat.card Z = 2)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = 2 ^ s) :
    Group.haradaNumber G =
      (2 : ℚ) ^ (((2 * (2 ^ s - 1) - s) * (Nat.card (Subgroup.center G) / 2)) / 2) := by
  rw [haradaNumber_of_quot_abelian_nat_pow Nat.prime_two hGp hZ hZcard hq hs]
  have hgeom : ∑ i ∈ Finset.range s, 2 ^ i = 2 ^ s - 1 := by
    simpa using pred_mul_geom_sum 2 s (by decide)
  rw [hgeom, show 2 - 1 = 1 by decide, one_mul, Nat.cast_ofNat]

/-- Explicit formula for Harada's number when `p` is an odd prime. -/
theorem haradaNumber_of_quot_abelian_odd [Finite G] [Z.Normal] {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hZ : Z ≤ Subgroup.center G) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    Group.haradaNumber G =
      (p : ℚ) ^ (((p ^ s - 1) - s * ((p - 1) / 2)) * (Nat.card (Subgroup.center G) / p)) := by
  set t := Nat.card (Subgroup.center G) / p
  set S := ∑ i ∈ Finset.range s, p ^ i
  obtain ⟨m, rfl⟩ := hodd
  have hpred : (2 * m + 1 - 1) = 2 * m := by omega
  have hhalf : (2 * m + 1 - 1) / 2 = m := by omega
  have hgeom : 2 * m * S = (2 * m + 1) ^ s - 1 := by
    simpa [hpred] using pred_mul_geom_sum (2 * m + 1) s (by omega)
  have hs_le : s ≤ S := le_geom_sum (2 * m + 1) s (by omega)
  have hexp :
      (2 * m + 1 - 1) * (2 * S - s) * t =
        (((2 * m + 1) ^ s - 1 - s * ((2 * m + 1 - 1) / 2)) * t) * 2 := by
    rw [hhalf, hpred, ← hgeom]
    have h1 : 2 * m * (2 * S - s) = (2 * m * S - s * m) * 2 := by
      have hsub1 : s * m ≤ 2 * m * S := by
        calc
          s * m ≤ S * m := Nat.mul_le_mul_right m hs_le
          _ ≤ 2 * (S * m) := Nat.le_mul_of_pos_left _ (by decide)
          _ = 2 * m * S := by ring
      have hsub2 : s ≤ 2 * S := by omega
      zify [hsub1, hsub2]
      ring
    calc
      2 * m * (2 * S - s) * t = (2 * m * S - s * m) * 2 * t := by rw [h1]
      _ = (2 * m * S - s * m) * t * 2 := by ring
  have hsq :
      (Group.haradaNumber G : ℝ) ^ 2 =
        (((2 * m + 1 : ℕ) : ℝ) ^ (((2 * m + 1) ^ s - 1 - s * ((2 * m + 1 - 1) / 2)) * t)) ^ 2 := by
    rw [haradaNumber_sq_of_quot_abelian hZ hp hZcard hq hs, ← pow_mul, ← hexp]
  have hnn_lhs : (0 : ℝ) ≤ (Group.haradaNumber G : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos G).le
  have hnn_rhs :
      (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (((2 * m + 1) ^ s - 1 - s * ((2 * m + 1 - 1) / 2)) * t) :=
    pow_nonneg (Nat.cast_nonneg _) _
  have hreal :
      (Group.haradaNumber G : ℝ) =
        (((2 * m + 1 : ℕ) : ℚ) ^ (((2 * m + 1) ^ s - 1 - s * ((2 * m + 1 - 1) / 2)) * t) : ℚ) := by
    rw [Rat.cast_pow, Rat.cast_natCast]
    exact (sq_eq_sq₀ hnn_lhs hnn_rhs).mp hsq
  exact Rat.cast_injective hreal

/-- Harada's number `h(G)` is an integer for every finite `p`-group `G` with a central subgroup
`Z` of order `p` and abelian quotient `G ⧸ Z`. -/
theorem haradaNumber_int_of_quot_abelian [Finite G] [Z.Normal] {p : ℕ} (hp : p.Prime)
    (hGp : IsPGroup p G) (hZ : Z ≤ Subgroup.center G) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    ∃ n : ℤ, Group.haradaNumber G = n := by
  refine ⟨(p : ℤ) ^ (((p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) *
    (Nat.card (Subgroup.center G) / p)) / 2), ?_⟩
  rw [haradaNumber_of_quot_abelian_nat_pow hp hGp hZ hZcard hq hs]
  norm_cast

/-- The commutator order `|G'|` divides `h(G)` in `ℤ` for every finite `p`-group `G` with a
central subgroup `Z` of order `p` and abelian quotient `G ⧸ Z`. -/
theorem card_commutator_dvd_haradaNumber_of_quot_abelian [Finite G] [Z.Normal] {p : ℕ}
    (hp : p.Prime) (hGp : IsPGroup p G) (hZ : Z ≤ Subgroup.center G) (hZcard : Nat.card Z = p)
    (hq : IsMulCommutative (G ⧸ Z)) {s : ℕ}
    (hs : Nat.card (G ⧸ Subgroup.center G) = p ^ s) :
    ∃ n : ℤ, Group.haradaNumber G = (Nat.card (commutator G) : ℚ) * n := by
  by_cases hcomm : commutator G = ⊥
  · obtain ⟨n, hn⟩ := haradaNumber_int_of_quot_abelian hp hGp hZ hZcard hq hs
    exact ⟨n, by rw [hcomm, Subgroup.card_bot, Nat.cast_one, one_mul, hn]⟩
  · have hcomm_le : commutator G ≤ Z := commutator_le_of_quot_abelian hq
    have hdvd : Nat.card (commutator G) ∣ p := hZcard ▸ Subgroup.card_dvd_of_le hcomm_le
    have hcard_comm : Nat.card (commutator G) = p :=
      (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
        hcomm ((Subgroup.card_eq_one (H := commutator G)).mp h1)
    have hs_pos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have hcard_q : Nat.card (G ⧸ Subgroup.center G) = 1 := by rw [hs, hs0, pow_zero]
      have hmul : Nat.card (G ⧸ Subgroup.center G) * Nat.card (Subgroup.center G) = Nat.card G :=
        Subgroup.index_mul_card (Subgroup.center G)
      rw [hcard_q, one_mul] at hmul
      have hcent_top : Subgroup.center G = ⊤ :=
        Subgroup.eq_top_of_card_eq _ hmul
      apply hcomm
      rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _ y _
      have hy : y ∈ Subgroup.center G := hcent_top ▸ Subgroup.mem_top y
      exact (Subgroup.mem_center_iff.mp hy x).symm
    set E := (p - 1) * (2 * (∑ i ∈ Finset.range s, p ^ i) - s) *
      (Nat.card (Subgroup.center G) / p)
    have hEven : Even E := even_exponent_of_quot_abelian hp hGp hZ hZcard hq hs
    have hS_ge : s ≤ ∑ i ∈ Finset.range s, p ^ i := le_geom_sum p s hp.pos
    have hmid_pos : 1 ≤ 2 * (∑ i ∈ Finset.range s, p ^ i) - s := by omega
    have ht_pos : 1 ≤ Nat.card (Subgroup.center G) / p :=
      Nat.div_pos (hZcard ▸ Subgroup.card_le_of_le hZ) hp.pos
    have hp_sub : 1 ≤ p - 1 := by
      have := hp.two_le
      omega
    have hE_pos : 1 ≤ E := Nat.mul_pos (Nat.mul_pos hp_sub hmid_pos) ht_pos
    have hE2_pos : 1 ≤ E / 2 := by
      obtain ⟨k, hk⟩ := hEven
      omega
    refine ⟨(p : ℤ) ^ (E / 2 - 1), ?_⟩
    rw [haradaNumber_of_quot_abelian_nat_pow hp hGp hZ hZcard hq hs, hcard_comm]
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hE2_pos]

end HaradaFormula

/-! ### 4. Application to the modular maximal-cyclic $p$-groups $M(p^{k+3})$ -/

section ModularPGroup

private theorem isMulCommutative_quot_commutator (G : Type u) [Group G] :
    IsMulCommutative (G ⧸ commutator G) :=
  ⟨⟨fun u v ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) v
    have h1 : QuotientGroup.mk' (commutator G) (x * y * x⁻¹ * y⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    calc
      QuotientGroup.mk' (commutator G) x * QuotientGroup.mk' (commutator G) y
          = (QuotientGroup.mk' (commutator G) x * QuotientGroup.mk' (commutator G) y *
              (QuotientGroup.mk' (commutator G) x)⁻¹ * (QuotientGroup.mk' (commutator G) y)⁻¹) *
            (QuotientGroup.mk' (commutator G) y * QuotientGroup.mk' (commutator G) x) := by group
      _ = QuotientGroup.mk' (commutator G) y * QuotientGroup.mk' (commutator G) x := by
          rw [h1, one_mul]⟩⟩

private theorem modularMaximalCyclicGroup_commutator_le_center {p : ℕ} (hp : p.Prime) (k : ℕ) :
    commutator (ModularMaximalCyclicGroup p k) ≤
      Subgroup.center (ModularMaximalCyclicGroup p k) := by
  rw [ModularMaximalCyclicGroup.commutator_eq_zpowers,
    ModularMaximalCyclicGroup.center_eq_zpowers hp k, Subgroup.zpowers_le,
    SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  refine ⟨(p : ZMod (p ^ (k + 2))) ^ k, ?_⟩
  rw [← pow_succ']

private theorem modularMaximalCyclicGroup_natCard_quot_center {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card (ModularMaximalCyclicGroup p k ⧸ Subgroup.center (ModularMaximalCyclicGroup p k)) =
      p ^ 2 := by
  have hmul :
      Nat.card (ModularMaximalCyclicGroup p k ⧸ Subgroup.center (ModularMaximalCyclicGroup p k)) *
        Nat.card (Subgroup.center (ModularMaximalCyclicGroup p k)) =
      Nat.card (ModularMaximalCyclicGroup p k) :=
    Subgroup.index_mul_card (Subgroup.center (ModularMaximalCyclicGroup p k))
  rw [ModularMaximalCyclicGroup.natCard_center hp k, ModularMaximalCyclicGroup.nat_card] at hmul
  have hpow : p ^ (k + 3) = p ^ 2 * p ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul

/-- Harada's number of the modular maximal-cyclic $p$-group `ModularMaximalCyclicGroup p k`
of order `p ^ (k + 3)`: `h(M(p ^ (k + 3))) = p ^ (p ^ (k + 1) * (p - 1))`. -/
theorem haradaNumber_modularMaximalCyclicGroup {p : ℕ} (hp : p.Prime) (k : ℕ)
    [Finite (ModularMaximalCyclicGroup p k)] :
    Group.haradaNumber (ModularMaximalCyclicGroup p k) =
      (p : ℚ) ^ (p ^ (k + 1) * (p - 1)) := by
  have hZ := modularMaximalCyclicGroup_commutator_le_center hp k
  have hZcard := ModularMaximalCyclicGroup.natCard_commutator hp k
  have hGp := ModularMaximalCyclicGroup.isPGroup p k
  have hq := isMulCommutative_quot_commutator (ModularMaximalCyclicGroup p k)
  have hs := modularMaximalCyclicGroup_natCard_quot_center hp k
  rw [haradaNumber_of_quot_abelian_nat_pow hp hGp hZ hZcard hq hs,
    ModularMaximalCyclicGroup.natCard_center hp k]
  congr 1
  have hsum : ∑ i ∈ Finset.range 2, p ^ i = 1 + p := by
    simp [Finset.sum_range_succ]
  have hdiv : p ^ (k + 1) / p = p ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [hsum, hdiv]
  have hnum : (p - 1) * (2 * (1 + p) - 2) * p ^ k = 2 * (p ^ (k + 1) * (p - 1)) := by
    rw [show 2 * (1 + p) - 2 = 2 * p by omega, pow_succ]
    ring
  rw [hnum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- The commutator order divides Harada's number for every modular maximal-cyclic $p$-group. -/
theorem card_commutator_dvd_haradaNumber_modularMaximalCyclicGroup {p : ℕ} (hp : p.Prime)
    (k : ℕ) [Finite (ModularMaximalCyclicGroup p k)] :
    ∃ n : ℤ,
      Group.haradaNumber (ModularMaximalCyclicGroup p k) =
        (Nat.card (commutator (ModularMaximalCyclicGroup p k)) : ℚ) * n :=
  card_commutator_dvd_haradaNumber_of_quot_abelian hp
    (ModularMaximalCyclicGroup.isPGroup p k)
    (modularMaximalCyclicGroup_commutator_le_center hp k)
    (ModularMaximalCyclicGroup.natCard_commutator hp k)
    (isMulCommutative_quot_commutator (ModularMaximalCyclicGroup p k))
    (modularMaximalCyclicGroup_natCard_quot_center hp k)

end ModularPGroup

end Papers.arxiv_2408_16242
