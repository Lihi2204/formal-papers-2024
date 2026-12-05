module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Element orders in
   extraspecial groups", arXiv:2405.04141, https://arxiv.org/abs/2405.04141. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.FrobeniusCount
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.PGroup.ExtraspecialStructure
public import PaperLib.GroupTheory.PGroup.RegularPowerful
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import TauCeti.GroupTheory.PGroup

/-!
# Element Orders in Extraspecial Groups: Core Definitions and Preliminary Lemmas

This module formalizes the foundational definitions and Section 1–2 preliminary results of
Mihai-Silviu Lazorec, *Element orders in extraspecial groups* (`arXiv:2405.04141`,
`main.tex`), under standard Lean axioms.

## Main declarations

* **Element-order sums, exact-order counts, and omega/agemo subgroups**:
  * `sumElementOrders`, `sumElementOrders_def`, `sumElementOrders_eq_sum`,
    `sumElementOrders_eq_sum_of_finite`, `sumElementOrders_of_infinite`, `sumElementOrders_congr`:
    the sum of element orders $\psi(G) = \sum_{x \in G} o(x)$ (equal to `0` on infinite groups).
  * `exactOrderCount`, `exactOrderCount_def`, `exactOrderCount_one`, `exactOrderCount_zero`,
    `exactOrderCount_congr`, `natCard_powSolSet_prime_eq`, `exactOrderCount_prime_pow_eq_sub`:
    the count $n_d(G) = |\{x \in G \mid o(x) = d\}|$ of elements of exact order $d$.
  * `omegaSet`, `omegaSet_def`, `mem_omegaSet_iff`, `omegaSubgroup`, `omegaSubgroup_def`,
    `agemoSubgroup`, `agemoSubgroup_def`: the $p^k$-torsion locus $\Omega_{\{k\}}(G)$, the omega
    subgroup $\Omega_k(G)$, and the agemo subgroup $\mho^k(G)$.
* **Almost extraspecial and generalized extraspecial finite $p$-groups**:
  * `IsAlmostExtraspecialPGroup`, `isAlmostExtraspecialPGroup_def`,
    `isAlmostExtraspecialPGroup_iff`, `IsAlmostExtraspecialPGroup.of_mulEquiv`,
    `isAlmostExtraspecialPGroup_congr`: finite $p$-groups with $G' = \Phi(G)$, $|G'| = p$, and
    $Z(G) \cong C_{p^2}$.
  * `IsGeneralizedExtraspecialPGroup`, `isGeneralizedExtraspecialPGroup_def`,
    `isGeneralizedExtraspecialPGroup_iff`, `IsGeneralizedExtraspecialPGroup.of_mulEquiv`,
    `isGeneralizedExtraspecialPGroup_congr`: finite $p$-groups with $G' = \Phi(G)$, $|G'| = p$, and
    $G' \le Z(G)$.
  * `IsExtraspecialPGroup.isGeneralizedExtraspecialPGroup`,
    `IsAlmostExtraspecialPGroup.isGeneralizedExtraspecialPGroup`,
    `IsGeneralizedExtraspecialPGroup.exponent_dvd_sq`,
    `IsGeneralizedExtraspecialPGroup.exponent_eq_prime_or_sq`: structural inclusions and the
    exponent dichotomy $\exp(G) \in \{p, p^2\}$.
* **Direct-product counting and omega-index formulas**:
  * `proposition_2_3_prod`, `proposition_2_3_pi`, `proposition_2_3`: prime-order element count in
    finite direct products $n_p(\prod_{i=1}^l G_i) = \prod_{i=1}^l (n_p(G_i) + 1) - 1$.
  * `lemma_2_6`, `exactOrderCount_and_sumElementOrders_of_exponent_eq_prime`,
    `exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq`,
    `IsGeneralizedExtraspecialPGroup.exactOrderCount_of_odd_of_exponent_eq_sq`: omega-index
    cardinality and explicit formulas for $n_p(G)$, $n_{p^2}(G)$, and $\psi(G)$.

## Source correspondence

* `main.tex`:
  * Section 1 ($\psi(G)$, almost/generalized extraspecial $p$-groups): `sumElementOrders`,
    `IsAlmostExtraspecialPGroup`, `IsGeneralizedExtraspecialPGroup`,
    `IsExtraspecialPGroup.isGeneralizedExtraspecialPGroup`,
    `IsAlmostExtraspecialPGroup.isGeneralizedExtraspecialPGroup`.
  * Section 2 ($n_{p^k}(G)$, $\Omega_{\{k\}}(G)$, $\Omega_k(G)$, $\mho^k(G)$, $\exp(G) \in
    \{p, p^2\}$): `exactOrderCount`, `omegaSet`, `omegaSubgroup`, `agemoSubgroup`,
    `IsGeneralizedExtraspecialPGroup.exponent_dvd_sq`,
    `IsGeneralizedExtraspecialPGroup.exponent_eq_prime_or_sq`.
  * Section 2, `Proposition 2.3`: `proposition_2_3_prod`, `proposition_2_3_pi`, `proposition_2_3`.
  * Section 2, `Lemma 2.6` and subsequent element-order formulas: `lemma_2_6`,
    `exactOrderCount_prime_pow_eq_sub`,
    `exactOrderCount_and_sumElementOrders_of_exponent_eq_prime`,
    `exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq`,
    `IsGeneralizedExtraspecialPGroup.exactOrderCount_of_odd_of_exponent_eq_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2405_04141

open scoped commutatorElement

/-! ### 1. Element-Order Sums, Exact-Order Counts, and Omega / Agemo Subgroups -/

section ElementOrders

/-- The sum of element orders $\psi(G) = \sum_{x \in G} o(x)$ of a group `G` (equal to `0` on
infinite groups). -/
noncomputable def sumElementOrders (G : Type*) [Group G] : ℕ :=
  @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
    (fun _ ↦ let _ := Fintype.ofFinite G; ∑ x : G, orderOf x)
    (fun _ ↦ 0)

/-- Definitional unfolding of `sumElementOrders`. -/
theorem sumElementOrders_def (G : Type*) [Group G] :
    sumElementOrders G =
      @dite ℕ (Finite G) (Classical.propDecidable (Finite G))
        (fun _ ↦ let _ := Fintype.ofFinite G; ∑ x : G, orderOf x)
        (fun _ ↦ 0) :=
  rfl

/-- On a `Fintype` group `G`, `sumElementOrders G` equals `∑ x : G, orderOf x`. -/
theorem sumElementOrders_eq_sum (G : Type*) [Group G] [Fintype G] :
    sumElementOrders G = ∑ x : G, orderOf x := by
  rw [sumElementOrders_def]
  split_ifs with hfin
  · convert rfl
  · exact absurd (inferInstance : Finite G) hfin

/-- On a `Finite` group `G`, `sumElementOrders G` equals the finite sum of `orderOf x`. -/
theorem sumElementOrders_eq_sum_of_finite (G : Type*) [Group G] [Finite G] :
    sumElementOrders G = let _ := Fintype.ofFinite G; ∑ x : G, orderOf x := by
  rw [sumElementOrders_def]
  split_ifs
  rfl

/-- On an infinite group `G`, `sumElementOrders G = 0`. -/
theorem sumElementOrders_of_infinite (G : Type*) [Group G] [Infinite G] :
    sumElementOrders G = 0 := by
  rw [sumElementOrders_def]
  split_ifs with hfin
  · exact absurd hfin (not_finite_iff_infinite.mpr ‹Infinite G›)
  · rfl

/-- Group isomorphisms preserve `sumElementOrders`. -/
theorem sumElementOrders_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    sumElementOrders G = sumElementOrders H := by
  by_cases hG : Finite G
  · have hH : Finite H := Finite.of_equiv G e.toEquiv
    rw [sumElementOrders_eq_sum_of_finite G, sumElementOrders_eq_sum_of_finite H]
    let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite H
    exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ (e.orderOf_eq x).symm
  · have hH : ¬ Finite H := fun h ↦ hG (Finite.of_equiv H e.symm.toEquiv)
    rw [sumElementOrders_def, sumElementOrders_def]
    split_ifs
    rfl

/-- The number $n_d(G) = |\{x \in G \mid o(x) = d\}|$ of elements of exact order `d` in `G`. -/
noncomputable def exactOrderCount (d : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card (Monoid.orderSlice d G)

/-- Definitional unfolding of `exactOrderCount`. -/
theorem exactOrderCount_def (d : ℕ) (G : Type*) [Group G] :
    exactOrderCount d G = Nat.card (Monoid.orderSlice d G) :=
  rfl

/-- Every group has a unique element of order `1`, namely the identity. -/
@[simp]
theorem exactOrderCount_one (G : Type*) [Group G] :
    exactOrderCount 1 G = 1 := by
  rw [exactOrderCount_def, Monoid.orderSlice_one, Nat.card_unique]

/-- A finite group has no elements of order `0`. -/
@[simp]
theorem exactOrderCount_zero (G : Type*) [Group G] [Finite G] :
    exactOrderCount 0 G = 0 := by
  have hemp : Monoid.orderSlice 0 G = ∅ := by
    ext x
    simp [(orderOf_pos x).ne']
  rw [exactOrderCount_def, hemp, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]

/-- Group isomorphisms preserve `exactOrderCount d`. -/
theorem exactOrderCount_congr (d : ℕ) {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    exactOrderCount d G = exactOrderCount d H :=
  e.natCard_orderSlice_eq d

/-- The $p^k$-torsion locus $\Omega_{\{k\}}(G) = \{x \in G \mid x^{p^k} = 1\}$. -/
def omegaSet (p k : ℕ) (G : Type*) [Group G] : Set G :=
  Monoid.powSolSet (p ^ k) G

/-- Definitional unfolding of `omegaSet`. -/
theorem omegaSet_def (p k : ℕ) (G : Type*) [Group G] :
    omegaSet p k G = Monoid.powSolSet (p ^ k) G :=
  rfl

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =]
theorem mem_omegaSet_iff {p k : ℕ} {G : Type*} [Group G] {x : G} :
    x ∈ omegaSet p k G ↔ x ^ (p ^ k) = 1 :=
  Iff.rfl

/-- The `k`-th omega subgroup $\Omega_k(G) = \langle \Omega_{\{k\}}(G) \rangle$. -/
def omegaSubgroup (p k : ℕ) (G : Type*) [Group G] : Subgroup G :=
  (⊤ : Subgroup G).ohm p k

/-- Definitional unfolding of `omegaSubgroup`. -/
theorem omegaSubgroup_def (p k : ℕ) (G : Type*) [Group G] :
    omegaSubgroup p k G = (⊤ : Subgroup G).ohm p k :=
  rfl

/-- The `k`-th agemo subgroup $\mho^k(G) = \langle \{g^{p^k} \mid g \in G\} \rangle$. -/
def agemoSubgroup (p k : ℕ) (G : Type*) [Group G] : Subgroup G :=
  (⊤ : Subgroup G).agemo p k

/-- Definitional unfolding of `agemoSubgroup`. -/
theorem agemoSubgroup_def (p k : ℕ) (G : Type*) [Group G] :
    agemoSubgroup p k G = (⊤ : Subgroup G).agemo p k :=
  rfl

end ElementOrders

/-! ### 2. Almost Extraspecial and Generalized Extraspecial Finite $p$-Groups -/

section ExtraspecialVariants

/-- A finite $p$-group $G$ is *almost extraspecial* if $G' = \Phi(G)$, $|G'| = p$, and
$Z(G) \cong C_{p^2}$. -/
def IsAlmostExtraspecialPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ IsPGroup p G ∧ commutator G = frattini G ∧ Nat.card ↥(commutator G) = p ∧
    Nonempty (↥(Subgroup.center G) ≃* Multiplicative (ZMod (p ^ 2)))

/-- Definitional unfolding of `IsAlmostExtraspecialPGroup`. -/
theorem isAlmostExtraspecialPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsAlmostExtraspecialPGroup p G =
      (Finite G ∧ IsPGroup p G ∧ commutator G = frattini G ∧ Nat.card ↥(commutator G) = p ∧
        Nonempty (↥(Subgroup.center G) ≃* Multiplicative (ZMod (p ^ 2)))) :=
  rfl

/-- Characterization of `IsAlmostExtraspecialPGroup p G`. -/
@[simp, grind =]
theorem isAlmostExtraspecialPGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsAlmostExtraspecialPGroup p G ↔
      Finite G ∧ IsPGroup p G ∧ commutator G = frattini G ∧ Nat.card ↥(commutator G) = p ∧
        Nonempty (↥(Subgroup.center G) ≃* Multiplicative (ZMod (p ^ 2))) :=
  Iff.rfl

/-- A finite $p$-group $G$ is *generalized extraspecial* if $G' = \Phi(G)$, $|G'| = p$, and
$G' \le Z(G)$. -/
def IsGeneralizedExtraspecialPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ IsPGroup p G ∧ commutator G = frattini G ∧ Nat.card ↥(commutator G) = p ∧
    commutator G ≤ Subgroup.center G

/-- Definitional unfolding of `IsGeneralizedExtraspecialPGroup`. -/
theorem isGeneralizedExtraspecialPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsGeneralizedExtraspecialPGroup p G =
      (Finite G ∧ IsPGroup p G ∧ commutator G = frattini G ∧ Nat.card ↥(commutator G) = p ∧
        commutator G ≤ Subgroup.center G) :=
  rfl

/-- Characterization of `IsGeneralizedExtraspecialPGroup p G`. -/
@[simp, grind =]
theorem isGeneralizedExtraspecialPGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsGeneralizedExtraspecialPGroup p G ↔
      Finite G ∧ IsPGroup p G ∧ commutator G = frattini G ∧ Nat.card ↥(commutator G) = p ∧
        commutator G ≤ Subgroup.center G :=
  Iff.rfl

private lemma map_frattini_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (frattini G).map (e : G →* H) = frattini H :=
  (Subgroup.map_equiv_eq_comap_symm e _).trans e.symm.comapSubgroup.map_radical

private lemma map_commutator_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).map (e : G →* H) = commutator H := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ e.surjective]

private lemma map_center_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Subgroup.center G).map (e : G →* H) = Subgroup.center H := by
  ext y
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦
    e.injective (by simpa using Subgroup.mem_center_iff.mp hy (e a)), e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
  calc b * e x = e (e.symm b * x) := by simp
    _ = e (x * e.symm b) := by rw [Subgroup.mem_center_iff.mp hx]
    _ = e x * b := by simp

/-- `IsAlmostExtraspecialPGroup` transfers along multiplicative equivalences. -/
theorem IsAlmostExtraspecialPGroup.of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsAlmostExtraspecialPGroup p G) (e : G ≃* H) :
    IsAlmostExtraspecialPGroup p H := by
  obtain ⟨hfin, hP, hΦ, hcard, ⟨eZ⟩⟩ := hG
  refine ⟨Finite.of_equiv G e.toEquiv, hP.of_equiv e, ?_, ?_, ⟨?_⟩⟩
  · rw [← map_commutator_mulEquiv e, ← map_frattini_mulEquiv e, hΦ]
  · rw [← map_commutator_mulEquiv e,
      ← Nat.card_congr (Subgroup.equivMapOfInjective _ _ e.injective).toEquiv, hcard]
  · have hmap : ↥((Subgroup.center G).map (e : G →* H)) ≃* ↥(Subgroup.center H) :=
      MulEquiv.subgroupCongr (map_center_mulEquiv e)
    exact hmap.symm.trans
      ((Subgroup.equivMapOfInjective (Subgroup.center G) (e : G →* H) e.injective).symm.trans eZ)

/-- Multiplicative equivalences preserve `IsAlmostExtraspecialPGroup`. -/
theorem isAlmostExtraspecialPGroup_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsAlmostExtraspecialPGroup p G ↔ IsAlmostExtraspecialPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- `IsGeneralizedExtraspecialPGroup` transfers along multiplicative equivalences. -/
theorem IsGeneralizedExtraspecialPGroup.of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsGeneralizedExtraspecialPGroup p G) (e : G ≃* H) :
    IsGeneralizedExtraspecialPGroup p H := by
  obtain ⟨hfin, hP, hΦ, hcard, hZ⟩ := hG
  refine ⟨Finite.of_equiv G e.toEquiv, hP.of_equiv e, ?_, ?_, ?_⟩
  · rw [← map_commutator_mulEquiv e, ← map_frattini_mulEquiv e, hΦ]
  · rw [← map_commutator_mulEquiv e,
      ← Nat.card_congr (Subgroup.equivMapOfInjective _ _ e.injective).toEquiv, hcard]
  · rw [← map_commutator_mulEquiv e, ← map_center_mulEquiv e]
    exact Subgroup.map_mono hZ

/-- Multiplicative equivalences preserve `IsGeneralizedExtraspecialPGroup`. -/
theorem isGeneralizedExtraspecialPGroup_congr {p : ℕ} {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    IsGeneralizedExtraspecialPGroup p G ↔ IsGeneralizedExtraspecialPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every finite extraspecial $p$-group is a generalized extraspecial $p$-group. -/
theorem IsExtraspecialPGroup.isGeneralizedExtraspecialPGroup {p : ℕ} {G : Type*} [Group G]
    [Finite G] (hG : IsExtraspecialPGroup p G) :
    IsGeneralizedExtraspecialPGroup p G := by
  obtain ⟨hP, hΦ, hZ, hcard⟩ := isExtraspecialPGroup_iff.mp hG
  exact ⟨‹Finite G›, hP, hΦ.symm, by rw [hZ]; exact hcard, hZ.le⟩

/-- Every almost extraspecial $p$-group ($p$ prime) is a generalized extraspecial $p$-group. -/
theorem IsAlmostExtraspecialPGroup.isGeneralizedExtraspecialPGroup {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsAlmostExtraspecialPGroup p G) :
    IsGeneralizedExtraspecialPGroup p G := by
  obtain ⟨hfin, hP, hΦ, hcard, _⟩ := hG
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hP.isNilpotent
  have hne : commutator G ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hcard
    exact hp.ne_one hcard.symm
  have hinf_ne : commutator G ⊓ Subgroup.center G ≠ ⊥ :=
    Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  have hdvd : Nat.card ↥(commutator G ⊓ Subgroup.center G) ∣ p := by
    simpa only [hcard] using Subgroup.card_dvd_of_le (inf_le_left : commutator G ⊓ _ ≤ commutator G)
  have hcard_inf : Nat.card ↥(commutator G ⊓ Subgroup.center G) = p :=
    (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
      hinf_ne (Subgroup.eq_bot_of_card_eq _ h1)
  have heq : commutator G ⊓ Subgroup.center G = commutator G :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (hcard.trans hcard_inf.symm).le
  exact ⟨hfin, hP, hΦ, hcard, inf_eq_left.mp heq⟩

/-- The exponent of any generalized extraspecial $p$-group ($p$ prime) divides $p^2$. -/
theorem IsGeneralizedExtraspecialPGroup.exponent_dvd_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsGeneralizedExtraspecialPGroup p G) :
    Monoid.exponent G ∣ p ^ 2 := by
  obtain ⟨hfin, hP, hΦ, hcard, _⟩ := hG
  have hag_le : (⊤ : Subgroup G).agemo p 1 ≤ commutator G :=
    hΦ ▸ hP.top_agemo_one_le_frattini
  have hpow_mem : ∀ x : G, x ^ p ∈ commutator G := by
    intro x
    have hq := (Subgroup.top_agemo_le_iff_forall_quotient_pow_eq_one.mp hag_le)
      (QuotientGroup.mk' (commutator G) x)
    rw [pow_one, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
    exact hq
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
  have hxp : (⟨x ^ p, hpow_mem x⟩ : commutator G) ^ p = 1 := by
    simpa only [hcard] using (pow_card_eq_one' (x := (⟨x ^ p, hpow_mem x⟩ : commutator G)))
  rw [sq, pow_mul]
  exact congrArg Subtype.val hxp

/-- Every generalized extraspecial $p$-group ($p$ prime) has exponent $p$ or $p^2$. -/
theorem IsGeneralizedExtraspecialPGroup.exponent_eq_prime_or_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsGeneralizedExtraspecialPGroup p G) :
    Monoid.exponent G = p ∨ Monoid.exponent G = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hfin, _, _, hcard, _⟩ := isGeneralizedExtraspecialPGroup_iff.mp hG
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp (exponent_dvd_sq hG)
  interval_cases k
  · exfalso
    have hexp1 : Monoid.exponent G = 1 := by simpa using hk_eq
    have htriv : ∀ x : G, x = 1 := fun x ↦ by
      rw [← pow_one x, ← hexp1, Monoid.pow_exponent_eq_one]
    have hbot : commutator G = ⊥ := le_bot_iff.mp fun x _ ↦ Subgroup.mem_bot.mpr (htriv x)
    rw [hbot, Subgroup.card_bot] at hcard
    exact hp.ne_one hcard.symm
  · left; simpa using hk_eq
  · right; exact hk_eq

end ExtraspecialVariants

/-! ### 3. Prime-Order Element Count in Direct Products -/

section DirectProductCount

/-- For a prime `p` and a finite group `H`, $|S_p(H)| = n_p(H) + 1$. -/
theorem natCard_powSolSet_prime_eq (p : ℕ) [Fact p.Prime] (H : Type*) [Group H] [Finite H] :
    Nat.card (Monoid.powSolSet p H) = exactOrderCount p H + 1 := by
  have hp : p.Prime := Fact.out
  rw [Monoid.natCard_powSolSet_eq_sum_divisors hp.ne_zero, Nat.Prime.divisors hp,
    Finset.sum_pair hp.ne_one.symm, ← exactOrderCount_def, ← exactOrderCount_def,
    exactOrderCount_one, Nat.add_comm]

/-- For a prime `p` and finite groups $G_1, G_2$,
$n_p(G_1 \times G_2) = (n_p(G_1) + 1)(n_p(G_2) + 1) - 1$. -/
theorem proposition_2_3_prod {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] :
    exactOrderCount p (G₁ × G₂) =
      (exactOrderCount p G₁ + 1) * (exactOrderCount p G₂ + 1) - 1 := by
  have h := Monoid.natCard_powSolSet_prod p G₁ G₂
  rw [natCard_powSolSet_prime_eq p (G₁ × G₂), natCard_powSolSet_prime_eq p G₁,
    natCard_powSolSet_prime_eq p G₂] at h
  exact Nat.eq_sub_of_add_eq h

private def powSolSetPiEquiv (p : ℕ) {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] :
    Monoid.powSolSet p (∀ i, G i) ≃ ∀ i, Monoid.powSolSet p (G i) where
  toFun x i := ⟨x.1 i, by
    have hx := Monoid.mem_powSolSet_iff.mp x.2
    exact Monoid.mem_powSolSet_iff.mpr (congr_fun hx i)⟩
  invFun y := ⟨fun i ↦ (y i).1, by
    rw [Monoid.mem_powSolSet_iff]
    funext i
    exact Monoid.mem_powSolSet_iff.mp (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def piFinTwoMulEquiv (G : Fin 2 → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* G 0 × G 1 where
  toFun f := (f 0, f 1)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv _ := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def piFinSuccZeroMulEquiv {m : ℕ} (G : Fin (m + 1) → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* G 0 × ∀ i : Fin m, G i.succ where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p i := Fin.cases p.1 p.2 i
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- For a prime `p` and any finite family `(G i)_{i : ι}` of finite groups,
$n_p(\prod_{i} G_i) = \prod_i (n_p(G_i) + 1) - 1$. -/
theorem proposition_2_3_pi {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)] :
    exactOrderCount p (∀ i, G i) = (∏ i, (exactOrderCount p (G i) + 1)) - 1 := by
  have hcard : Nat.card (Monoid.powSolSet p (∀ i, G i)) =
      ∏ i, Nat.card (Monoid.powSolSet p (G i)) := by
    rw [Nat.card_congr (powSolSetPiEquiv p G), Nat.card_pi]
  rw [natCard_powSolSet_prime_eq p (∀ i, G i)] at hcard
  simp_rw [natCard_powSolSet_prime_eq p (G _)] at hcard
  exact Nat.eq_sub_of_add_eq hcard

/-- For a prime `p`, an integer $l \ge 2$, and finite groups $G_0, \dots, G_{l-1}$,
$n_p(\prod_{i=0}^{l-1} G_i) = \prod_{i=0}^{l-1} (n_p(G_i) + 1) - 1$. -/
theorem proposition_2_3 {p l : ℕ} [Fact p.Prime] (hl : 2 ≤ l)
    {G : Fin l → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)] :
    exactOrderCount p (∀ i, G i) = (∏ i, (exactOrderCount p (G i) + 1)) - 1 := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [exactOrderCount_congr p (piFinTwoMulEquiv G), proposition_2_3_prod, Fin.prod_univ_two]
  | succ m _ ih =>
    have hprod : ∏ i : Fin (m + 1), (exactOrderCount p (G i) + 1) =
        (exactOrderCount p (G 0) + 1) * ∏ i : Fin m, (exactOrderCount p (G i.succ) + 1) :=
      Fin.prod_univ_succ _
    have hpos : 1 ≤ ∏ i : Fin m, (exactOrderCount p (G i.succ) + 1) :=
      Finset.one_le_prod fun _ _ ↦ Nat.le_add_left 1 _
    rw [exactOrderCount_congr p (piFinSuccZeroMulEquiv G), proposition_2_3_prod, ih,
      Nat.sub_add_cancel hpos, hprod]

end DirectProductCount

/-! ### 4. Omega-Index Counting and Element-Order Formulas for Exponent $p$ and $p^2$ -/

section OmegaAndExponentFormulas

/-- If $|G| = p^n$ ($p$ prime, $n \ge 3$), $k, j \le n$, $\Omega_k(G) = \Omega_{\{k\}}(G)$, and
$[G : \Omega_k(G)] = p^j$, then $|\Omega_{\{k\}}(G)| = p^{n-j}$. -/
theorem lemma_2_6 {p n k j : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ n) (hn : 3 ≤ n) (hk : k ≤ n) (hj : j ≤ n)
    (hohm : (⊤ : Subgroup G).ohm p k = Subgroup.closure (Monoid.powSolSet (p ^ k) G))
    (hset : ((⊤ : Subgroup G).ohm p k : Set G) = Monoid.powSolSet (p ^ k) G)
    (hidx : ((⊤ : Subgroup G).ohm p k).index = p ^ j) :
    Nat.card (Monoid.powSolSet (p ^ k) G) = p ^ (n - j) := by
  have hkn_dvd : p ^ k ∣ p ^ n := pow_dvd_pow p hk
  have hn_pos : 0 < n := by omega
  have hcard_cl : Nat.card (Monoid.powSolSet (p ^ k) G) =
      Nat.card ↥(Subgroup.closure (Monoid.powSolSet (p ^ k) G)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp (hohm ▸ hset).symm x)
  rw [hcard_cl, ← hohm]
  have hmul := ((⊤ : Subgroup G).ohm p k).card_mul_index
  have hpow : p ^ n = p ^ (n - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
  rw [hidx, hcard, hpow] at hmul
  exact Nat.mul_right_cancel (pow_pos (Fact.out : p.Prime).pos j) hmul

/-- For a prime `p`, $k \ge 1$, and a finite group `G`,
$n_{p^k}(G) = |\Omega_{\{k\}}(G)| - |\Omega_{\{k-1\}}(G)|$. -/
theorem exactOrderCount_prime_pow_eq_sub {p k : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hk : 1 ≤ k) :
    exactOrderCount (p ^ k) G =
      Nat.card (Monoid.powSolSet (p ^ k) G) - Nat.card (Monoid.powSolSet (p ^ (k - 1)) G) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h1 := Monoid.natCard_powSolSet_eq_sum_divisors (M := G) (pow_ne_zero (m + 1) hp.ne_zero)
  have h2 := Monoid.natCard_powSolSet_eq_sum_divisors (M := G) (pow_ne_zero m hp.ne_zero)
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ] at h1
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h2
  simp only [Function.Embedding.coeFn_mk] at h1 h2
  rw [Nat.add_sub_cancel, h1, ← h2, ← exactOrderCount_def, Nat.add_sub_cancel_left]

/-- When a finite group `G` has prime exponent `p`, $n_p(G) = |G| - 1$ and
$\psi(G) = 1 + p \cdot n_p(G)$. -/
theorem exactOrderCount_and_sumElementOrders_of_exponent_eq_prime
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = p) :
    exactOrderCount p G = Nat.card G - 1 ∧
      sumElementOrders G = 1 + p * exactOrderCount p G := by
  classical
  have hp : p.Prime := Fact.out
  have hpow : Monoid.powSolSet p G = Set.univ := by
    ext x
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true, ← hexp]
    exact Monoid.pow_exponent_eq_one x
  have hcard_sol : Nat.card (Monoid.powSolSet p G) = Nat.card G := by
    rw [hpow, Nat.card_coe_set_eq, Set.ncard_univ]
  rw [natCard_powSolSet_prime_eq p G] at hcard_sol
  have hnp : exactOrderCount p G = Nat.card G - 1 := by omega
  refine ⟨hnp, ?_⟩
  rw [sumElementOrders_eq_sum_of_finite]
  dsimp only
  let _ := Fintype.ofFinite G
  have hord : ∀ x : G, orderOf x = if x = 1 then 1 else p := by
    intro x
    split_ifs with hx1
    · rw [hx1, orderOf_one]
    · have hdvd : orderOf x ∣ p :=
        hexp ▸ orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
        fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
  have hsum : (∑ x : G, orderOf x) = 1 + (Fintype.card G - 1) * p := by
    calc (∑ x : G, orderOf x)
        = ∑ x : G, (if x = 1 then 1 else p) := Finset.sum_congr rfl fun x _ ↦ hord x
      _ = 1 + ∑ x ∈ Finset.univ.erase (1 : G), p := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G))]
          split_ifs with h11
          · congr 1
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            split_ifs with hx1
            · exact absurd hx1 (Finset.mem_erase.mp hx).1
            · rfl
          · exact absurd rfl h11
      _ = 1 + (Fintype.card G - 1) * p := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (1 : G)),
            Finset.card_univ, smul_eq_mul]
  rw [hsum, ← Nat.card_eq_fintype_card, ← hnp, Nat.mul_comm]

/-- When a finite group `G` has exponent $p^2$ ($p$ prime), $n_{p^2}(G) = |G| - 1 - n_p(G)$ and
$\psi(G) = 1 + p \cdot n_p(G) + p^2 \cdot n_{p^2}(G)$. -/
theorem exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G = p ^ 2) :
    exactOrderCount (p ^ 2) G = Nat.card G - 1 - exactOrderCount p G ∧
      sumElementOrders G = 1 + p * exactOrderCount p G + p ^ 2 * exactOrderCount (p ^ 2) G := by
  classical
  have hp : p.Prime := Fact.out
  have hpow : Monoid.powSolSet (p ^ 2) G = Set.univ := by
    ext x
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true, ← hexp]
    exact Monoid.pow_exponent_eq_one x
  have hcard_sol2 : Nat.card (Monoid.powSolSet (p ^ 2) G) = Nat.card G := by
    rw [hpow, Nat.card_coe_set_eq, Set.ncard_univ]
  have hsub := exactOrderCount_prime_pow_eq_sub (p := p) (k := 2) (G := G) (by decide)
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, hcard_sol2, natCard_powSolSet_prime_eq p G] at hsub
  have hnp2 : exactOrderCount (p ^ 2) G = Nat.card G - 1 - exactOrderCount p G := by omega
  refine ⟨hnp2, ?_⟩
  rw [sumElementOrders_eq_sum_of_finite]
  dsimp only
  let _ := Fintype.ofFinite G
  have hsum_d : ∀ d : ℕ, (∑ x : G, if orderOf x = d then d else 0) = d * exactOrderCount d G := by
    intro d
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm, exactOrderCount_def,
      Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice d G)]
    congr 2
    ext x
    simp
  have hpoint : ∀ x : G, orderOf x =
      (if orderOf x = 1 then 1 else 0) + (if orderOf x = p then p else 0) +
        (if orderOf x = p ^ 2 then p ^ 2 else 0) := by
    intro x
    have hdvd : orderOf x ∣ p ^ 2 :=
      hexp ▸ orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hp1 : p ≠ 1 := hp.ne_one
    have hp2 : p ^ 2 ≠ 1 := by nlinarith [hp.two_le]
    have hp12 : p ^ 2 ≠ p := by nlinarith [hp.two_le]
    interval_cases k
    · have h1 : orderOf x = 1 := by simpa using hk_eq
      simp [h1, hp1.symm, hp2.symm]
    · have hp' : orderOf x = p := by simpa using hk_eq
      simp [hp', hp1, hp12.symm]
    · simp [hk_eq, hp1, hp12]
  calc (∑ x : G, orderOf x)
      = ∑ x : G, ((if orderOf x = 1 then 1 else 0) + (if orderOf x = p then p else 0) +
          (if orderOf x = p ^ 2 then p ^ 2 else 0)) :=
        Finset.sum_congr rfl fun x _ ↦ hpoint x
    _ = (∑ x : G, if orderOf x = 1 then 1 else 0) + (∑ x : G, if orderOf x = p then p else 0) +
          (∑ x : G, if orderOf x = p ^ 2 then p ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = 1 + p * exactOrderCount p G + p ^ 2 * exactOrderCount (p ^ 2) G := by
        rw [hsum_d 1, hsum_d p, hsum_d (p ^ 2), exactOrderCount_one, Nat.mul_one]

/-- For an odd generalized extraspecial $p$-group $G$ of order $p^m$ ($m \ge 3$) and exponent $p^2$,
$n_p(G) = p^{m-1} - 1$ and $n_{p^2}(G) = (p - 1) p^{m-1}$. -/
theorem IsGeneralizedExtraspecialPGroup.exactOrderCount_of_odd_of_exponent_eq_sq
    {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    (hG : IsGeneralizedExtraspecialPGroup p G) (hcard : Nat.card G = p ^ m) (hm : 3 ≤ m)
    (hexp : Monoid.exponent G = p ^ 2) :
    exactOrderCount p G = p ^ (m - 1) - 1 ∧
      exactOrderCount (p ^ 2) G = (p - 1) * p ^ (m - 1) := by
  obtain ⟨hfin, hP, hΦ, hcomm_card, hZ⟩ := hG
  have hp : p.Prime := Fact.out
  have hcp : ∀ c ∈ commutator G, c ^ p = 1 := by
    intro c hc
    have hpow : (⟨c, hc⟩ : commutator G) ^ p = 1 := by
      simpa only [hcomm_card] using (pow_card_eq_one' (x := (⟨c, hc⟩ : commutator G)))
    exact congrArg Subtype.val hpow
  have hset : ((⊤ : Subgroup G).ohm p 1 : Set G) = Monoid.powSolSet p G := by
    simpa [pow_one] using
      Group.coe_top_ohm_one_eq_powSolSet_of_commutator_le_center_of_odd hp2 hZ hcp
  have hex : ∃ g : G, g ^ p ≠ 1 := by
    by_contra hall
    push Not at hall
    have hdvd : p ^ 2 ∣ p := hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  have hag_eq : commutator G = (⊤ : Subgroup G).agemo p 1 :=
    hP.commutator_eq_top_agemo_one_of_frattini_eq_commutator hΦ.symm hcomm_card hex
  have hidx : ((⊤ : Subgroup G).ohm p 1).index = p ^ 1 := by
    rw [pow_one, Group.index_top_ohm_one_eq_natCard_top_agemo_of_commutator_le_center_of_odd
      hp2 hZ hcp, ← hag_eq, hcomm_card]
  have hohm : (⊤ : Subgroup G).ohm p 1 = Subgroup.closure (Monoid.powSolSet (p ^ 1) G) := by
    rw [Subgroup.ohm_def]
    congr 1
    ext x
    simp
  have hsol : Nat.card (Monoid.powSolSet (p ^ 1) G) = p ^ (m - 1) :=
    lemma_2_6 hcard hm (by omega) (by omega) hohm (by simpa [pow_one] using hset) hidx
  rw [pow_one, natCard_powSolSet_prime_eq p G] at hsol
  have hnp : exactOrderCount p G = p ^ (m - 1) - 1 := by omega
  have hnp2 := (exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq hexp).1
  rw [hcard, hnp] at hnp2
  have hpos : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.pos
  have hsplit : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hnp2' : exactOrderCount (p ^ 2) G = (p - 1) * p ^ (m - 1) := by
    rw [hnp2, hsplit, Nat.sub_mul, Nat.one_mul]
    omega
  exact ⟨hnp, hnp2'⟩

end OmegaAndExponentFormulas

end Papers.arxiv_2405_04141
