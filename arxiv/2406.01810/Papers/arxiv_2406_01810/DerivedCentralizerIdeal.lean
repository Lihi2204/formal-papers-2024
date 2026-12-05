module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v1), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.AbelianRigidity
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Papers.arxiv_2406_01810.ModularInvariants

import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NoncommRing

/-!
# Derived-Frattini Centralizer Ideal and Lemma 7

We formalize Lemma 7 (`\label{lem:baginski-caranti}`) of Bagiński and Zabielski on top of
`Papers.«arxiv-2406.01810».ModularInvariants`, proved under standard Lean axioms: for a finite
$p$-group $G$ over a characteristic-$p$ field $F$, the Bagiński–Caranti subalgebra
$I(N) + I(G') F[G]$ ($N = C_G(G' / \Phi(G'))$) coincides with
$\{x \in \Delta_F(G) \mid \forall y \in I(G') F[G],\; xy - yx \in (I(G') F[G])^2\}$, hence is
preserved by any $F[G] \simeq_F F[H]$, along with $[G : N]$, $I(N) F[G]$, and the
Brauer–Jennings–Zassenhaus factor orders $|\mathcal{M}_i(N) / \mathcal{M}_{i+1}(N)|$.

## Main declarations

* `Papers.«arxiv-2406.01810».baginskiCarantiSubspace`, `baginskiCarantiSubalgebra`,
  `baginskiCarantiSubring`: $I(N) + I(G') F[G]$ as a subspace, non-unital subalgebra, and
  non-unital subring of $F[G]$.
* `Papers.«arxiv-2406.01810».leftSubgroupAugIdeal_derivedFrattini_le_sq`,
  `finrank_leftSubgroupAugIdeal_pow`, `mem_baginskiCarantiSubspace_iff`,
  `span_baginskiCarantiSubspace_eq_leftSubgroupAugIdeal`: intrinsic characterization and ideal span.
* `Papers.«arxiv-2406.01810».map_baginskiCarantiSubspace_of_algEquiv`,
  `map_baginskiCarantiSubalgebra_of_algEquiv`, `map_baginskiCarantiSubring_of_algEquiv`,
  `map_leftSubgroupAugIdeal_derivedFrattiniCentralizer_of_algEquiv`,
  `index_derivedFrattiniCentralizer_eq_of_algEquiv`,
  `restrictedLowerPCentralSeries_derivedFrattiniCentralizer_card_eq`,
  `commutator_derivedFrattiniCentralizer_le_of_algEquiv`,
  `baginski_caranti_ideal_and_factors`: Lemma 7 (`\label{lem:baginski-caranti}`).

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`), lines 339–363:
  * `\label{lem:baginski-caranti}` (lines 341–346): `baginskiCarantiSubspace`,
    `baginskiCarantiSubalgebra`, `baginskiCarantiSubring`, `mem_baginskiCarantiSubspace_iff`,
    `baginski_caranti_ideal_and_factors`.

-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

/-! ### Lemma 7: Bagiński–Caranti Subring Characterization and Factor Invariance -/

noncomputable section BaginskiCaranti

/-- The $F$-subspace $I(N) + I(G') F[G] \subseteq \Delta_F(G)$ for $N = C_G(G' / \Phi(G'))$. -/
def baginskiCarantiSubspace (F : Type*) [CommRing F] (G : Type*) [Group G] :
    Submodule F (MonoidAlgebra F G) :=
  ((RingHom.ker (MonoidAlgebra.augmentation F
      ↥(derivedFrattiniCentralizer G))).restrictScalars F).map
    (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype).toLinearMap ⊔
  (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)).restrictScalars F

/-- Unfolding equation for `baginskiCarantiSubspace`. -/
theorem baginskiCarantiSubspace_def (F : Type*) [CommRing F] (G : Type*) [Group G] :
    baginskiCarantiSubspace F G =
      ((RingHom.ker (MonoidAlgebra.augmentation F
          ↥(derivedFrattiniCentralizer G))).restrictScalars F).map
        (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype).toLinearMap ⊔
      (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)).restrictScalars F := by rfl

/-- `baginskiCarantiSubspace F G` is closed under multiplication inside $F[G]$. -/
theorem mul_mem_baginskiCarantiSubspace {F G : Type*} [CommRing F] [Group G]
    {x y : MonoidAlgebra F G} (hx : x ∈ baginskiCarantiSubspace F G)
    (hy : y ∈ baginskiCarantiSubspace F G) : x * y ∈ baginskiCarantiSubspace F G := by
  rw [baginskiCarantiSubspace_def] at hx hy ⊢
  obtain ⟨_, ⟨u₁, hu₁, rfl⟩, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hy
  let φ := MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype
  change (φ u₁ + j₁) * (φ u₂ + j₂) ∈ _; rw [add_mul, mul_add, mul_add, add_assoc]
  exact add_mem (Submodule.mem_sup_left ⟨u₁ * u₂, Ideal.mul_mem_right u₂ _ hu₁, map_mul φ u₁ u₂⟩)
    (Submodule.mem_sup_right (add_mem (Ideal.mul_mem_left _ _ hj₂)
      (add_mem (Ideal.mul_mem_right _ _ hj₁) (Ideal.mul_mem_left _ _ hj₂))))

/-- The non-unital $F$-subalgebra $I(N) + I(G') F[G]$ of $F[G]$. -/
def baginskiCarantiSubalgebra (F : Type*) [CommRing F] (G : Type*) [Group G] :
    NonUnitalSubalgebra F (MonoidAlgebra F G) :=
  (baginskiCarantiSubspace F G).toNonUnitalSubalgebra fun _ _ ↦ mul_mem_baginskiCarantiSubspace

/-- Membership in `baginskiCarantiSubalgebra F G` agrees with `baginskiCarantiSubspace F G`. -/
@[simp] theorem mem_baginskiCarantiSubalgebra_iff {F G : Type*} [CommRing F] [Group G]
    {x : MonoidAlgebra F G} :
    x ∈ baginskiCarantiSubalgebra F G ↔ x ∈ baginskiCarantiSubspace F G := Iff.rfl

/-- The non-unital subring $I(N) + I(G') F[G]$ of $F[G]$. -/
def baginskiCarantiSubring (F : Type*) [CommRing F] (G : Type*) [Group G] :
    NonUnitalSubring (MonoidAlgebra F G) :=
  (baginskiCarantiSubalgebra F G).toNonUnitalSubring

/-- Membership in `baginskiCarantiSubring F G` agrees with `baginskiCarantiSubspace F G`. -/
@[simp] theorem mem_baginskiCarantiSubring_iff {F G : Type*} [CommRing F] [Group G]
    {x : MonoidAlgebra F G} :
    x ∈ baginskiCarantiSubring F G ↔ x ∈ baginskiCarantiSubspace F G := Iff.rfl

private lemma single_sub_one_mem_baginskiCarantiSubspace {F G : Type*} [CommRing F] [Group G]
    (m : ↥(derivedFrattiniCentralizer G)) :
    MonoidAlgebra.single m.1 (1 : F) - 1 ∈ baginskiCarantiSubspace F G := by
  rw [baginskiCarantiSubspace_def]
  refine Submodule.mem_sup_left ⟨MonoidAlgebra.single m 1 - 1, ?_, ?_⟩
  · change MonoidAlgebra.single m (1 : F) - 1 ∈ RingHom.ker _
    rw [RingHom.mem_ker, map_sub, MonoidAlgebra.augmentation_single, map_one, sub_self]
  · change MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype _ = _
    rw [map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]; rfl

private lemma ideal_pow_isTwoSided {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    ∀ (i : ℕ) {u : R}, u ∈ I ^ i → ∀ z : R, u * z ∈ I ^ i
  | 0, _, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, u, hu, z => by
    rw [Ideal.IsTwoSided.pow_succ] at hu ⊢
    exact Submodule.mul_induction_on hu
      (fun _ ha _ hb ↦ mul_assoc _ _ z ▸ Ideal.mul_mem_mul ha (ideal_pow_isTwoSided I k hb z))
      (fun _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)

private lemma ideal_mul_mem_sq {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided] {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a * b ∈ I ^ 2 := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one]; exact Ideal.mul_mem_mul ha hb

private lemma commutator_quotient_eq_map {G Q : Type*} [Group G] [Group Q] {π : G →* Q}
    (hπ : Function.Surjective π) : commutator Q = (commutator G).map π := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ hπ]

private lemma single_commutator_sub_one_eq {R G : Type*} [CommRing R] [Group G] (u v : G) :
    MonoidAlgebra.single ⁅u, v⁆ (1 : R) - 1 = MonoidAlgebra.single (u * v) (1 : R) *
      ((MonoidAlgebra.single u⁻¹ 1 - 1) * (MonoidAlgebra.single v⁻¹ 1 - 1) -
        (MonoidAlgebra.single v⁻¹ 1 - 1) * (MonoidAlgebra.single u⁻¹ 1 - 1)) := by
  have hsub : (MonoidAlgebra.single u⁻¹ (1 : R) - 1) * (MonoidAlgebra.single v⁻¹ 1 - 1) -
      (MonoidAlgebra.single v⁻¹ 1 - 1) * (MonoidAlgebra.single u⁻¹ 1 - 1) =
      MonoidAlgebra.single u⁻¹ 1 * MonoidAlgebra.single v⁻¹ 1 -
        MonoidAlgebra.single v⁻¹ 1 * MonoidAlgebra.single u⁻¹ 1 := by noncomm_ring
  rw [hsub]; simp only [mul_sub, MonoidAlgebra.single_mul_single, mul_one, commutatorElement_def,
    MonoidAlgebra.one_def]; congr 2 <;> group

/-- $I(\Phi(G')) F[G] \le (I(G') F[G])^2$ for a finite $p$-group $G$ over characteristic $p$. -/
theorem leftSubgroupAugIdeal_derivedFrattini_le_sq {F G : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Finite G] (hG : IsPGroup p G) :
    MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattini G) ≤
      (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) ^ 2 := by
  have : CharP (MonoidAlgebra F G) p := charP_monoidAlgebra
  let JG2 := (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) ^ 2
  let L : Subgroup G :=
    { carrier := { w : G | MonoidAlgebra.single w (1 : F) - 1 ∈ JG2 }
      one_mem' := by simp [JG2, MonoidAlgebra.one_def]
      mul_mem' := fun {a b} ha hb ↦ by
        change MonoidAlgebra.single (a * b) (1 : F) - 1 ∈ JG2
        rw [show MonoidAlgebra.single (a * b) (1 : F) - 1 = MonoidAlgebra.single a 1 *
          (MonoidAlgebra.single b 1 - 1) + (MonoidAlgebra.single a 1 - 1) by
            simp [mul_sub, MonoidAlgebra.single_mul_single]]
        exact add_mem (Ideal.mul_mem_left _ _ hb) ha
      inv_mem' := fun {a} ha ↦ by
        change MonoidAlgebra.single a⁻¹ (1 : F) - 1 ∈ JG2
        rw [show MonoidAlgebra.single a⁻¹ (1 : F) - 1 =
          -(MonoidAlgebra.single a⁻¹ 1 * (MonoidAlgebra.single a 1 - 1)) by
            simp [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]]
        exact neg_mem (Ideal.mul_mem_left _ _ ha) }
  have hfrat_le : derivedFrattini G ≤ L := by
    rw [derivedFrattini_def, (hG.to_subgroup (commutator G)).frattini_eq_top_agemo_sup_commutator,
      Subgroup.map_sup, sup_le_iff]; refine ⟨?_, ?_⟩
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]; intro u _
      rw [pow_one, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_pow]
      change MonoidAlgebra.single (u.1 ^ p) (1 : F) - 1 ∈ JG2
      have h1 : ((MonoidAlgebra.single u.1 (1 : F) - 1) + 1) ^ p =
          (MonoidAlgebra.single u.1 (1 : F) - 1) ^ p + 1 ^ p :=
        add_pow_char_of_commute p (Commute.one_right _)
      rw [sub_add_cancel, one_pow, ← MonoidAlgebra.of_apply, ← map_pow,
        MonoidAlgebra.of_apply] at h1
      rw [sub_eq_of_eq_add h1]; exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le
        (Ideal.pow_mem_pow (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal u.2) p)
    · rw [Subgroup.map_le_iff_le_comap, _root_.commutator_eq_closure ↥(commutator G),
        Subgroup.closure_le]
      rintro _ ⟨u, v, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_comap]
      change MonoidAlgebra.single ⁅u.1, v.1⁆ (1 : F) - 1 ∈ JG2
      have hu' := MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (R := F) (inv_mem u.2)
      have hv' := MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (R := F) (inv_mem v.2)
      rw [single_commutator_sub_one_eq u.1 v.1]
      exact Ideal.mul_mem_left _ _ (sub_mem (ideal_mul_mem_sq hu' hv') (ideal_mul_mem_sq hv' hu'))
  rw [MonoidAlgebra.leftSubgroupAugIdeal_def, Ideal.span_le]
  rintro _ ⟨w, hw, rfl⟩; exact hfrat_le hw

private def subgroupRestrictionLinearMap (R : Type*) [CommRing R] {G : Type*} [Group G]
    (H : Subgroup G) : MonoidAlgebra R G →ₗ[R] MonoidAlgebra R ↥H :=
  (Finsupp.linearCombination R fun g : G ↦ by
      classical exact if hg : g ∈ H then MonoidAlgebra.single ⟨g, hg⟩ (1 : R) else 0) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R : MonoidAlgebra R G ≃ₗ[R] (G →₀ R)).toLinearMap

private lemma subgroupRestrictionLinearMap_single (R : Type*) [CommRing R] {G : Type*} [Group G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) (r : R) :
    subgroupRestrictionLinearMap R H (MonoidAlgebra.single g r) =
      if hg : g ∈ H then MonoidAlgebra.single ⟨g, hg⟩ r else 0 := by
  rw [subgroupRestrictionLinearMap, LinearMap.comp_apply]
  change (Finsupp.linearCombination R _) (Finsupp.single g r) = _
  rw [Finsupp.linearCombination_single]; split_ifs with hg <;> simp [MonoidAlgebra.smul_single]

private lemma subgroupRestriction_mapDomain_mul {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) (α : MonoidAlgebra R ↥H) (z : MonoidAlgebra R G) :
    subgroupRestrictionLinearMap R H (MonoidAlgebra.mapDomainAlgHom R R H.subtype α * z) =
      α * subgroupRestrictionLinearMap R H z := by
  classical
  induction α using MonoidAlgebra.induction_on with
  | of h =>
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, MonoidAlgebra.single_mul_single,
        subgroupRestrictionLinearMap_single]
      split_ifs with h1 h2 h2
      · rw [MonoidAlgebra.single_mul_single]; rfl
      · exact absurd (by simpa using H.mul_mem (inv_mem h.2) h1) h2
      · exact absurd (H.mul_mem h.2 h2) h1
      · rw [mul_zero]
    | add _ _ hu hv => rw [mul_add, map_add, map_add, hu, hv, mul_add]
    | smul _ _ hu => rw [Algebra.mul_smul_comm, map_smul, map_smul, hu, Algebra.mul_smul_comm]
  | add _ _ hu hv => rw [map_add, add_mul, map_add, hu, hv, add_mul]
  | smul _ _ hu => rw [map_smul, Algebra.smul_mul_assoc, map_smul, hu, Algebra.smul_mul_assoc]

private lemma subgroupRestriction_mul_mapDomain {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) (z : MonoidAlgebra R G) (β : MonoidAlgebra R ↥H) :
    subgroupRestrictionLinearMap R H (z * MonoidAlgebra.mapDomainAlgHom R R H.subtype β) =
      subgroupRestrictionLinearMap R H z * β := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    induction β using MonoidAlgebra.induction_on with
    | of h =>
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
        MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, MonoidAlgebra.single_mul_single,
        subgroupRestrictionLinearMap_single]
      split_ifs with h1 h2 h2
      · rw [MonoidAlgebra.single_mul_single]; rfl
      · exact absurd (by simpa using H.mul_mem h1 (inv_mem h.2)) h2
      · exact absurd (H.mul_mem h2 h.2) h1
      · rw [zero_mul]
    | add _ _ hu hv => rw [map_add, mul_add, map_add, hu, hv, mul_add]
    | smul _ _ hu => rw [map_smul, Algebra.mul_smul_comm, map_smul, hu, Algebra.mul_smul_comm]
  | add _ _ hu hv => rw [add_mul, map_add, map_add, hu, hv, add_mul]
  | smul _ _ hu => rw [Algebra.smul_mul_assoc, map_smul, map_smul, hu, Algebra.smul_mul_assoc]

private lemma subgroupRestriction_mem_ker_pow {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) [H.Normal] : ∀ (i : ℕ) {x : MonoidAlgebra R G},
    x ∈ (MonoidAlgebra.leftSubgroupAugIdeal R H) ^ i → ∀ t : G,
    subgroupRestrictionLinearMap R H (MonoidAlgebra.single t 1 * x) ∈
      (RingHom.ker (MonoidAlgebra.augmentation R ↥H)) ^ i
  | 0, _, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, x, hx, t => by
    rw [Ideal.IsTwoSided.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_)
      (fun _ _ ha hb ↦ by rw [mul_add, map_add]; exact add_mem ha hb)
    rw [MonoidAlgebra.leftSubgroupAugIdeal_def] at hu; revert t
    refine Submodule.span_induction (fun w ⟨h, hh, hw⟩ t ↦ ?_) (fun _ ↦ by simp)
      (fun _ _ _ _ ha hb t ↦ by rw [add_mul, mul_add, map_add]; exact add_mem (ha t) (hb t))
      (fun z _ _ hw t ↦ ?_) hu
    · subst hw; let h' : ↥H := ⟨t * h * t⁻¹, (inferInstance : H.Normal).conj_mem h hh t⟩
      have hcomm : MonoidAlgebra.single t (1 : R) * (MonoidAlgebra.single h 1 - 1) =
          MonoidAlgebra.mapDomainAlgHom R R H.subtype (MonoidAlgebra.single h' 1 - 1) *
            MonoidAlgebra.single t 1 := by
        rw [map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
        simp only [h', Subgroup.coe_subtype, mul_sub, sub_mul, MonoidAlgebra.single_mul_single,
          mul_one, one_mul]; congr 2; group
      rw [← mul_assoc, hcomm, mul_assoc, subgroupRestriction_mapDomain_mul,
        Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul (by
        rw [RingHom.mem_ker, map_sub, MonoidAlgebra.augmentation_single, map_one, sub_self])
        (subgroupRestriction_mem_ker_pow H k hv t)
    · rw [smul_eq_mul]; induction z using MonoidAlgebra.induction_on generalizing t with
      | of g =>
        rw [MonoidAlgebra.of_apply, mul_assoc (MonoidAlgebra.single g 1),
          ← mul_assoc (MonoidAlgebra.single t 1), MonoidAlgebra.single_mul_single, one_mul]
        exact hw (t * g)
      | add _ _ hz₁ hz₂ => rw [add_mul, add_mul, mul_add, map_add]; exact add_mem (hz₁ t) (hz₂ t)
      | smul _ _ hz₁ =>
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul,
          Algebra.smul_def]; exact Ideal.mul_mem_left _ _ (hz₁ t)

private lemma mapDomainAlgHom_mem_leftSubgroupAugIdeal {R G Q : Type*} [CommRing R] [Group G]
    [Group Q] (π : G →* Q) (H : Subgroup G) {w : MonoidAlgebra R G}
    (hw : w ∈ MonoidAlgebra.leftSubgroupAugIdeal R H) :
    MonoidAlgebra.mapDomainAlgHom R R π w ∈ MonoidAlgebra.leftSubgroupAugIdeal R (H.map π) := by
  rw [MonoidAlgebra.leftSubgroupAugIdeal_def] at hw
  refine Submodule.span_induction (fun v ⟨u, hu, h⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun _ _ _ hb ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) hw
  subst h; change MonoidAlgebra.mapDomainAlgHom R R π (MonoidAlgebra.single u 1 - 1) ∈ _
  rw [map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  exact MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal ⟨u, hu, rfl⟩

private lemma mapDomain_ker_augmentation_le_leftSubgroupAugIdeal {R G : Type*} [CommRing R]
    [Group G] (H : Subgroup G) {γ : MonoidAlgebra R ↥H}
    (hγ : γ ∈ RingHom.ker (MonoidAlgebra.augmentation R ↥H)) :
    MonoidAlgebra.mapDomainAlgHom R R H.subtype γ ∈ MonoidAlgebra.leftSubgroupAugIdeal R H := by
  rw [← MonoidAlgebra.leftSubgroupAugIdeal_top] at hγ
  simpa [Subgroup.map_top, H.range_subtype] using
    mapDomainAlgHom_mem_leftSubgroupAugIdeal H.subtype (⊤ : Subgroup ↥H) hγ

private lemma mapDomainAlgHom_mem_leftSubgroupAugIdeal_pow {R G Q : Type*} [CommRing R]
    [Group G] [Group Q] (π : G →* Q) (H : Subgroup G) [H.Normal] [Normal (H.map π)] (i : ℕ)
    {z : MonoidAlgebra R G} (hz : z ∈ (MonoidAlgebra.leftSubgroupAugIdeal R H) ^ i) :
    MonoidAlgebra.mapDomainAlgHom R R π z ∈
      (MonoidAlgebra.leftSubgroupAugIdeal R (H.map π)) ^ i :=
  map_mem_ideal_pow_algHom (MonoidAlgebra.mapDomainAlgHom R R π)
    (fun _ ha ↦ mapDomainAlgHom_mem_leftSubgroupAugIdeal π H ha) i hz

private lemma mapDomain_mem_leftSubgroupAugIdeal_pow {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) [H.Normal] (i : ℕ) {β : MonoidAlgebra R ↥H}
    (hβ : β ∈ (RingHom.ker (MonoidAlgebra.augmentation R ↥H)) ^ i) :
    MonoidAlgebra.mapDomainAlgHom R R H.subtype β ∈
      (MonoidAlgebra.leftSubgroupAugIdeal R H) ^ i :=
  map_mem_ideal_pow_algHom (MonoidAlgebra.mapDomainAlgHom R R H.subtype)
    (fun _ hu ↦ mapDomain_ker_augmentation_le_leftSubgroupAugIdeal H hu) i hβ

private lemma leftCoset_sum_eq {R G : Type*} [CommRing R] [Group G] (H : Subgroup G)
    [H.Normal] [Fintype (G ⧸ H)] (x : MonoidAlgebra R G) :
    (∑ c : G ⧸ H, MonoidAlgebra.single (Quotient.out c) (1 : R) *
        MonoidAlgebra.mapDomainAlgHom R R H.subtype
          (subgroupRestrictionLinearMap R H (MonoidAlgebra.single (Quotient.out c)⁻¹ 1 * x))) =
      x := by
  classical
  have hout (c : G ⧸ H) : ((Quotient.out c : G) : G ⧸ H) = c := Quotient.out_eq c
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have hterm : ∀ c : G ⧸ H, MonoidAlgebra.single (Quotient.out c) (1 : R) *
          MonoidAlgebra.mapDomainAlgHom R R H.subtype (subgroupRestrictionLinearMap R H
            (MonoidAlgebra.single (Quotient.out c)⁻¹ 1 * MonoidAlgebra.of R G g)) =
        if c = ((g : G) : G ⧸ H) then MonoidAlgebra.of R G g else 0 := fun c ↦ by
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
        subgroupRestrictionLinearMap_single]
      split_ifs with hmem hc hc
      · simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.single_mul_single]
      · have h1 : (((Quotient.out c)⁻¹ * g : G) : G ⧸ H) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hout c, inv_mul_eq_one] at h1
        exact absurd h1 hc
      · exfalso; refine hmem ?_
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          hout c, hc, inv_mul_cancel]
      · rw [map_zero, mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | add _ _ hu hv => simp_rw [mul_add, map_add, mul_add]; rw [Finset.sum_add_distrib, hu, hv]
  | smul _ _ hu =>
    simp_rw [Algebra.mul_smul_comm, map_smul, Algebra.mul_smul_comm, ← Finset.smul_sum, hu]

private lemma subgroupRestriction_leftCoset_sum {R G : Type*} [CommRing R] [Group G]
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (f : G ⧸ H → MonoidAlgebra R ↥H) (c₀ : G ⧸ H) :
    subgroupRestrictionLinearMap R H (MonoidAlgebra.single (Quotient.out c₀)⁻¹ (1 : R) *
      ∑ c : G ⧸ H, MonoidAlgebra.single (Quotient.out c) 1 *
        MonoidAlgebra.mapDomainAlgHom R R H.subtype (f c)) = f c₀ := by
  classical
  have hout (c : G ⧸ H) : ((Quotient.out c : G) : G ⧸ H) = c := Quotient.out_eq c
  rw [Finset.mul_sum, map_sum]
  have hterm : ∀ c : G ⧸ H, subgroupRestrictionLinearMap R H
        (MonoidAlgebra.single (Quotient.out c₀)⁻¹ (1 : R) * (MonoidAlgebra.single (Quotient.out c) 1
          * MonoidAlgebra.mapDomainAlgHom R R H.subtype (f c))) =
      if c = c₀ then f c₀ else 0 := fun c ↦ by
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, subgroupRestriction_mul_mapDomain,
      subgroupRestrictionLinearMap_single]
    split_ifs with hmem hc hc
    · subst hc
      rw [show (⟨(Quotient.out c)⁻¹ * Quotient.out c, hmem⟩ : ↥H) = 1 from
        Subtype.ext (inv_mul_cancel _), ← MonoidAlgebra.one_def, one_mul]
    · have h1 : (((Quotient.out c₀)⁻¹ * Quotient.out c : G) : G ⧸ H) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hout c₀, hout c, inv_mul_eq_one] at h1
      exact absurd h1.symm hc
    · subst hc; exact absurd (inv_mul_cancel (Quotient.out c) ▸ one_mem H) hmem
    · rw [zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Dimension formula: $\dim_F((I(H) F[G])^i) = [G : H] \cdot \dim_F(I(H)^i)$. -/
theorem finrank_leftSubgroupAugIdeal_pow {F G : Type*} [Field F] [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] (i : ℕ) :
    Module.finrank F (((MonoidAlgebra.leftSubgroupAugIdeal F H) ^ i).restrictScalars F) =
      H.index * Module.finrank F
        (((RingHom.ker (MonoidAlgebra.augmentation F ↥H)) ^ i).restrictScalars F) := by
  let _ := Fintype.ofFinite (G ⧸ H)
  let e : ↥(((MonoidAlgebra.leftSubgroupAugIdeal F H) ^ i).restrictScalars F) ≃ₗ[F] (G ⧸ H →
      ↥(((RingHom.ker (MonoidAlgebra.augmentation F ↥H)) ^ i).restrictScalars F)) :=
    { toFun := fun x c ↦ ⟨subgroupRestrictionLinearMap F H
          (MonoidAlgebra.single (Quotient.out c)⁻¹ 1 * x.1),
        subgroupRestriction_mem_ker_pow H i x.2 _⟩
      invFun := fun f ↦ ⟨∑ c : G ⧸ H, MonoidAlgebra.single (Quotient.out c) (1 : F) *
          MonoidAlgebra.mapDomainAlgHom F F H.subtype (f c).1,
        sum_mem fun c _ ↦
          Ideal.mul_mem_left _ _ (mapDomain_mem_leftSubgroupAugIdeal_pow H i (f c).2)⟩
      left_inv := fun x ↦ Subtype.ext (leftCoset_sum_eq H x.1)
      right_inv := fun f ↦ funext fun c ↦
        Subtype.ext (subgroupRestriction_leftCoset_sum H (fun d ↦ (f d).1) c)
      map_add' := fun x₁ x₂ ↦ funext fun c ↦ Subtype.ext (by
        change subgroupRestrictionLinearMap F H (_ * (x₁.1 + x₂.1)) = _; rw [mul_add, map_add]; rfl)
      map_smul' := fun r x ↦ funext fun c ↦ Subtype.ext (by
        change subgroupRestrictionLinearMap F H (_ * (r • x.1)) = _
        rw [Algebra.mul_smul_comm, map_smul]; rfl) }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]

private lemma single_sub_one_mem_ker_sq_quotient_derivedFrattini {F : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (k : ↥(commutator (G ⧸ derivedFrattini G)))
    (hk : MonoidAlgebra.single k (1 : F) - 1 ∈
      (RingHom.ker (MonoidAlgebra.augmentation F
        ↥(commutator (G ⧸ derivedFrattini G)))) ^ 2) : k = 1 := by
  let π : G →* G ⧸ derivedFrattini G := QuotientGroup.mk' (derivedFrattini G)
  have hK_eq := commutator_quotient_eq_map (QuotientGroup.mk'_surjective (derivedFrattini G))
  let ψ : ↥(commutator G) →* ↥(commutator (G ⧸ derivedFrattini G)) :=
    { toFun := fun u ↦ ⟨π u.1, hK_eq ▸ ⟨u.1, u.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun u v ↦ Subtype.ext (map_mul π u.1 v.1) }
  have hψ_surj : Function.Surjective ψ := fun ⟨q, hq⟩ ↦ by
    rw [hK_eq] at hq; obtain ⟨u, hu, rfl⟩ := hq; exact ⟨⟨u, hu⟩, rfl⟩
  have hψ_ker : ψ.ker = frattini ↥(commutator G) := by
    ext u; rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientGroup.mk' (derivedFrattini G) u.1 = 1 ↔ u ∈ frattini ↥(commutator G)
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_derivedFrattini_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨u.2, h⟩⟩
  let eK := (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hG' : IsPGroup p ↥(commutator G) := hG.to_subgroup (commutator G)
  have hKcomm : IsMulCommutative ↥(commutator (G ⧸ derivedFrattini G)) :=
    ⟨⟨fun a b ↦ eK.symm.injective (by
      rw [map_mul, map_mul]
      exact hG'.isMulCommutative_quotient_frattini.is_comm.comm (eK.symm a) (eK.symm b))⟩⟩
  have hKP : IsPGroup p ↥(commutator (G ⧸ derivedFrattini G)) :=
    (hG.of_surjective π (QuotientGroup.mk'_surjective _)).to_subgroup _
  have hdim : MonoidAlgebra.dimensionSubgroup F ↥(commutator (G ⧸ derivedFrattini G)) 2 = ⊥ := by
    rw [MonoidAlgebra.dimensionSubgroup_eq_restrictedLowerPCentralSeries F _ hKP 2,
      @Subgroup.restrictedLowerPCentralSeries_eq_agemo_of_isMulCommutative p Fact.out _ _ hKcomm
        2 1 (Or.inr ⟨by decide, by simp [Nat.Prime.one_lt Fact.out],
          by simp [Nat.Prime.two_le Fact.out]⟩), ← le_bot_iff, Subgroup.agemo_le_iff]
    intro x _; rw [pow_one, Subgroup.mem_bot]
    obtain ⟨q, rfl⟩ := eK.surjective x; rw [← map_pow, hG'.quotient_frattini_pow_eq_one q, map_one]
  have hmem : k ∈ MonoidAlgebra.dimensionSubgroup F ↥(commutator (G ⧸ derivedFrattini G)) 2 := by
    rw [← SetLike.mem_coe, MonoidAlgebra.dimensionSubgroup_def]; exact hk
  rwa [hdim, Subgroup.mem_bot] at hmem

private lemma mapDomainAlgHom_surjective {R G Q : Type*} [CommRing R] [Group G] [Group Q]
    {π : G →* Q} (hπ : Function.Surjective π) :
    Function.Surjective (MonoidAlgebra.mapDomainAlgHom R R π) := fun w ↦ by
  induction w using MonoidAlgebra.induction_on with
  | of q => obtain ⟨g, rfl⟩ := hπ q; exact ⟨MonoidAlgebra.of R G g, by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply]⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u, hu⟩ := ih₁; obtain ⟨v, hv⟩ := ih₂; exact ⟨u + v, by rw [map_add, hu, hv]⟩
  | smul r _ ih => obtain ⟨u, hu⟩ := ih; exact ⟨r • u, by rw [map_smul, hu]⟩

private lemma derivedFrattiniCentralizer_comm_mem_sq {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (v : MonoidAlgebra F ↥(derivedFrattiniCentralizer G)) {y : MonoidAlgebra F G}
    (hy : y ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) :
    (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype v) * y -
      y * (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype v) ∈
      (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) ^ 2 := by
  induction v using MonoidAlgebra.induction_on with
  | of n =>
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype]
    rw [MonoidAlgebra.leftSubgroupAugIdeal_def] at hy
    refine Submodule.span_induction (fun w ⟨g, hg, hw⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ hw₁ hw₂ ↦ by convert add_mem hw₁ hw₂ using 1; noncomm_ring)
      (fun z w _ hw ↦ ?_) hy
    · subst hw; rw [show MonoidAlgebra.single n.1 (1 : F) * (MonoidAlgebra.single g 1 - 1) -
          (MonoidAlgebra.single g 1 - 1) * MonoidAlgebra.single n.1 1 =
        (MonoidAlgebra.single ⁅n.1, g⁆ (1 : F) - 1) * MonoidAlgebra.single (g * n.1) 1 by
          simp only [mul_sub, sub_mul, MonoidAlgebra.single_mul_single, mul_one, one_mul,
            commutatorElement_def]
          rw [show n.1 * g * n.1⁻¹ * g⁻¹ * (g * n.1) = n.1 * g by group]; abel]
      exact ideal_pow_isTwoSided _ 2 (leftSubgroupAugIdeal_derivedFrattini_le_sq hG
        (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal
          ((mem_derivedFrattiniCentralizer_iff.mp n.2) g hg))) _
    · rw [smul_eq_mul]
      have hnz : MonoidAlgebra.single n.1 (1 : F) * z - z * MonoidAlgebra.single n.1 1 ∈
          MonoidAlgebra.leftSubgroupAugIdeal F (commutator G) := by
        rw [← span_commutatorSubmodule_eq_leftSubgroupAugIdeal]
        exact Ideal.subset_span (TauCeti.mul_sub_mul_mem_commutatorSubmodule F (MonoidAlgebra F G)
          (MonoidAlgebra.single n.1 (1 : F)) z)
      have hw_JG : w ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator G) := by
        rwa [MonoidAlgebra.leftSubgroupAugIdeal_def]
      convert add_mem (ideal_mul_mem_sq hnz hw_JG) (Ideal.mul_mem_left _ z hw) using 1
      noncomm_ring
  | add _ _ hv₁ hv₂ => rw [map_add]; convert add_mem hv₁ hv₂ using 1; noncomm_ring
  | smul r _ hv₁ =>
    rw [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hv₁

/-- **Intrinsic characterization of the Bagiński–Caranti subspace (Lemma 7)**: in any finite
$p$-group $G$ over a characteristic-$p$ field $F$, with $J_G = I(G') F[G]$,
$$I(N) + I(G') F[G] = \{x \in \Delta_F(G) \mid \forall y \in J_G,\; x y - y x \in J_G^2\}.$$ -/
theorem mem_baginskiCarantiSubspace_iff {F G : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    [Group G] [Finite G] (hG : IsPGroup p G) (x : MonoidAlgebra F G) :
    x ∈ baginskiCarantiSubspace F G ↔
      x ∈ RingHom.ker (MonoidAlgebra.augmentation F G) ∧
        ∀ y ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator G),
          x * y - y * x ∈ (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) ^ 2 := by
  constructor
  · intro hx; rw [baginskiCarantiSubspace_def] at hx
    obtain ⟨_, ⟨u, hu, rfl⟩, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
    have ha_ker : MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u ∈
        RingHom.ker (MonoidAlgebra.augmentation F G) := by
      rw [RingHom.mem_ker]; change (MonoidAlgebra.augmentation F G).comp
        (MonoidAlgebra.mapDomainRingHom F (derivedFrattiniCentralizer G).subtype) u = 0
      rw [MonoidAlgebra.augmentation_comp_mapDomainRingHom]; exact RingHom.mem_ker.mp hu
    have hj_ker : j ∈ RingHom.ker (MonoidAlgebra.augmentation F G) :=
      MonoidAlgebra.leftSubgroupAugIdeal_top (R := F) (G := G) ▸
        MonoidAlgebra.leftSubgroupAugIdeal_mono le_top hj
    refine ⟨add_mem ha_ker hj_ker, fun y hy ↦ ?_⟩
    change (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u + j) * y -
      y * (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u + j) ∈ _
    convert add_mem (derivedFrattiniCentralizer_comm_mem_sq hG u hy)
      (sub_mem (ideal_mul_mem_sq hj hy) (ideal_mul_mem_sq hy hj)) using 1; noncomm_ring
  · rintro ⟨hx_aug, hx_comm⟩; classical
    set Q := G ⧸ derivedFrattini G; let π : G →* Q := QuotientGroup.mk' (derivedFrattini G)
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective (derivedFrattini G)
    set K := commutator Q
    have hK_map : K = (commutator G).map π := commutator_quotient_eq_map hπ_surj
    have : Normal ((commutator G).map π) := hK_map ▸ inferInstance
    let _ := Fintype.ofFinite (Q ⧸ K)
    let Φ : MonoidAlgebra F G →ₐ[F] MonoidAlgebra F Q := MonoidAlgebra.mapDomainAlgHom F F π
    have hJQ_lift : ∀ w ∈ MonoidAlgebra.leftSubgroupAugIdeal F K,
        ∃ z ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator G), Φ z = w := fun w hw ↦ by
      rw [MonoidAlgebra.leftSubgroupAugIdeal_def] at hw
      refine Submodule.span_induction (fun _ ⟨k, hk, hv⟩ ↦ ?_) ⟨0, zero_mem _, map_zero Φ⟩
        (fun _ _ _ _ ⟨z₁, hz₁, he₁⟩ ⟨z₂, hz₂, he₂⟩ ↦
          ⟨z₁ + z₂, add_mem hz₁ hz₂, by rw [map_add, he₁, he₂]⟩)
        (fun q _ _ ⟨z, hz, he⟩ ↦ ?_) hw
      · subst hv; obtain ⟨u, hu, rfl⟩ := hK_map ▸ hk
        exact ⟨MonoidAlgebra.single u 1 - 1,
          MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal hu, by
            change Φ (MonoidAlgebra.single u 1 - 1) = _
            rw [map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply,
              MonoidAlgebra.mapDomain_single]⟩
      · obtain ⟨z₀, rfl⟩ := mapDomainAlgHom_surjective hπ_surj q
        exact ⟨z₀ * z, Ideal.mul_mem_left _ _ hz, by rw [smul_eq_mul, map_mul, he]⟩
    let a : Q ⧸ K → F := fun c ↦ MonoidAlgebra.augmentation F ↥K
      (subgroupRestrictionLinearMap F K (MonoidAlgebra.single (Quotient.out c)⁻¹ 1 * Φ x))
    let xbar0 : MonoidAlgebra F Q := ∑ c : Q ⧸ K, MonoidAlgebra.single (Quotient.out c) (a c)
    have hxbar_diff : Φ x - xbar0 ∈ MonoidAlgebra.leftSubgroupAugIdeal F K := by
      have hxbar0_eq : xbar0 = ∑ c : Q ⧸ K, MonoidAlgebra.single (Quotient.out c) (1 : F) *
          MonoidAlgebra.mapDomainAlgHom F F K.subtype (MonoidAlgebra.single 1 (a c)) :=
        Finset.sum_congr rfl fun c _ ↦ by
          change _ = MonoidAlgebra.single (Quotient.out c) (1 : F) * _
          simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.single_mul_single]
      change Φ x - xbar0 ∈ _; rw [← leftCoset_sum_eq K (Φ x), hxbar0_eq, ← Finset.sum_sub_distrib]
      refine sum_mem fun c _ ↦ ?_; rw [← mul_sub, ← map_sub]
      refine Ideal.mul_mem_left _ _ (mapDomain_ker_augmentation_le_leftSubgroupAugIdeal K ?_)
      rw [RingHom.mem_ker, map_sub, MonoidAlgebra.augmentation_single, sub_self]
    have hac_cent : ∀ c₀ : Q ⧸ K, a c₀ ≠ 0 →
        Quotient.out c₀ ∈ Subgroup.centralizer (K : Set Q) := by
      intro c₀ hac₀; rw [Subgroup.mem_centralizer_iff]; intro k hk; let k' : ↥K := ⟨k, hk⟩
      obtain ⟨u, hu, hπu⟩ := (hK_map ▸ hk : k ∈ (commutator G).map π)
      have hcomm_Φx : Φ x * (MonoidAlgebra.single k 1 - 1) -
          (MonoidAlgebra.single k 1 - 1) * Φ x ∈ (MonoidAlgebra.leftSubgroupAugIdeal F K) ^ 2 := by
        rw [show MonoidAlgebra.single k (1 : F) - 1 = Φ (MonoidAlgebra.single u 1 - 1) by
          change _ = MonoidAlgebra.mapDomainAlgHom F F π (MonoidAlgebra.single u 1 - 1)
          rw [map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply,
            MonoidAlgebra.mapDomain_single, hπu], ← map_mul, ← map_mul, ← map_sub, hK_map]
        exact mapDomainAlgHom_mem_leftSubgroupAugIdeal_pow π (commutator G) 2
          (hx_comm _ (MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal hu))
      have hk_JQ := MonoidAlgebra.single_sub_one_mem_leftSubgroupAugIdeal (R := F) hk
      have hxbar0_comm : xbar0 * (MonoidAlgebra.single k 1 - 1) -
          (MonoidAlgebra.single k 1 - 1) * xbar0 ∈
          (MonoidAlgebra.leftSubgroupAugIdeal F K) ^ 2 := by
        convert sub_mem hcomm_Φx
          (sub_mem (ideal_mul_mem_sq hxbar_diff hk_JQ) (ideal_mul_mem_sq hk_JQ hxbar_diff)) using 1
        noncomm_ring
      let kc : Q ⧸ K → ↥K := fun c ↦ ⟨(Quotient.out c)⁻¹ * k * Quotient.out c, by
        simpa using (inferInstance : K.Normal).conj_mem k hk (Quotient.out c)⁻¹⟩
      let f_k : Q ⧸ K → MonoidAlgebra F ↥K := fun c ↦
        (a c) • (MonoidAlgebra.single k' (1 : F) - MonoidAlgebra.single (kc c) 1)
      have hxbar0_decomp : xbar0 * (MonoidAlgebra.single k 1 - 1) -
            (MonoidAlgebra.single k 1 - 1) * xbar0 =
          ∑ c : Q ⧸ K, MonoidAlgebra.single (Quotient.out c) (1 : F) *
            MonoidAlgebra.mapDomainAlgHom F F K.subtype (f_k c) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [f_k, map_sub, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.mapDomain_single, Subgroup.coe_subtype, kc, mul_sub, sub_mul,
          MonoidAlgebra.single_mul_single, mul_one, one_mul, smul_sub, MonoidAlgebra.smul_single,
          smul_eq_mul]
        rw [show Quotient.out c * ((Quotient.out c)⁻¹ * k * Quotient.out c) =
          k * Quotient.out c by group]; abel
      have hproj_mem : f_k c₀ ∈ (RingHom.ker (MonoidAlgebra.augmentation F ↥K)) ^ 2 := by
        have hmem := subgroupRestriction_mem_ker_pow K 2 hxbar0_comm (Quotient.out c₀)⁻¹
        rwa [hxbar0_decomp, subgroupRestriction_leftCoset_sum K f_k c₀] at hmem
      have hscaled : MonoidAlgebra.single k' (1 : F) - MonoidAlgebra.single (kc c₀) 1 ∈
          (RingHom.ker (MonoidAlgebra.augmentation F ↥K)) ^ 2 := by
        have hsmul : (a c₀)⁻¹ • f_k c₀ ∈
            (RingHom.ker (MonoidAlgebra.augmentation F ↥K)) ^ 2 := by
          rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hproj_mem
        simpa [f_k, inv_smul_smul₀ hac₀] using hsmul
      have hmul_right : MonoidAlgebra.single (kc c₀ * k'⁻¹) (1 : F) - 1 ∈
          (RingHom.ker (MonoidAlgebra.augmentation F ↥K)) ^ 2 := by
        convert neg_mem (ideal_pow_isTwoSided
          (RingHom.ker (MonoidAlgebra.augmentation F ↥K))
          2 hscaled (MonoidAlgebra.single k'⁻¹ (1 : F))) using 1
        simp [sub_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
      have hval : (Quotient.out c₀)⁻¹ * k * Quotient.out c₀ = k := congrArg Subtype.val
        (mul_inv_eq_one.mp (single_sub_one_mem_ker_sq_quotient_derivedFrattini hG _ hmul_right))
      calc k * Quotient.out c₀ =
            Quotient.out c₀ * ((Quotient.out c₀)⁻¹ * k * Quotient.out c₀) := by group
        _ = Quotient.out c₀ * k := by rw [hval]
    let g_rep : Q ⧸ K → G := fun c ↦ Classical.choose (hπ_surj (Quotient.out c))
    have hg_rep : ∀ c, π (g_rep c) = Quotient.out c := fun c ↦
      Classical.choose_spec (hπ_surj (Quotient.out c))
    let u0 : MonoidAlgebra F ↥(derivedFrattiniCentralizer G) :=
      ∑ c : Q ⧸ K, if hN : g_rep c ∈ derivedFrattiniCentralizer G then
        MonoidAlgebra.single ⟨g_rep c, hN⟩ (a c) else 0
    have hmap_u0 : MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u0 =
        ∑ c : Q ⧸ K, MonoidAlgebra.single (g_rep c) (a c) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hN : g_rep c ∈ derivedFrattiniCentralizer G
      · simp [hN, MonoidAlgebra.mapDomainAlgHom_apply]
      · simp [hN, show a c = 0 from by_contra fun hac ↦ hN (by
          rw [mem_derivedFrattiniCentralizer_iff_quotient_centralizer]
          change π (g_rep c) ∈ Subgroup.centralizer ((commutator G).map π : Set Q)
          rw [hg_rep c, ← hK_map]; exact hac_cent c hac)]
    have hΦ_u0 : Φ (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u0) =
        xbar0 := by
      rw [hmap_u0, map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [Φ, MonoidAlgebra.mapDomainAlgHom_apply, hg_rep c]
    obtain ⟨j₀, hj₀, hΦj₀⟩ := hJQ_lift (Φ x - xbar0) hxbar_diff
    let j := x - MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u0
    have hj_mem : j ∈ MonoidAlgebra.leftSubgroupAugIdeal F (commutator G) := by
      have hmem_ker : j - j₀ ∈ RingHom.ker (MonoidAlgebra.mapDomainRingHom F π) := by
        rw [RingHom.mem_ker]; change Φ (j - j₀) = 0; rw [map_sub, map_sub, hΦ_u0, hΦj₀, sub_self]
      rw [← MonoidAlgebra.leftSubgroupAugIdeal_eq_ker_quotient (derivedFrattini G)] at hmem_ker
      simpa only [sub_add_cancel] using add_mem
        (MonoidAlgebra.leftSubgroupAugIdeal_mono (derivedFrattini_le_commutator G) hmem_ker) hj₀
    have hu0_ker : u0 ∈
        RingHom.ker (MonoidAlgebra.augmentation F ↥(derivedFrattiniCentralizer G)) := by
      rw [RingHom.mem_ker]
      have hj_aug : MonoidAlgebra.augmentation F G j = 0 :=
        RingHom.mem_ker.mp ((MonoidAlgebra.leftSubgroupAugIdeal_top (R := F) (G := G)) ▸
          MonoidAlgebra.leftSubgroupAugIdeal_mono le_top hj_mem)
      have hu0_aug : MonoidAlgebra.augmentation F G
            (MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u0) =
          MonoidAlgebra.augmentation F ↥(derivedFrattiniCentralizer G) u0 := by
        change (MonoidAlgebra.augmentation F G).comp
          (MonoidAlgebra.mapDomainRingHom F (derivedFrattiniCentralizer G).subtype) u0 = _
        rw [MonoidAlgebra.augmentation_comp_mapDomainRingHom]
      have hsub := show MonoidAlgebra.augmentation F G j =
          MonoidAlgebra.augmentation F G x -
            MonoidAlgebra.augmentation F ↥(derivedFrattiniCentralizer G) u0 by
        rw [map_sub, hu0_aug]
      rw [hj_aug, RingHom.mem_ker.mp hx_aug, zero_sub] at hsub; exact neg_eq_zero.mp hsub.symm
    rw [baginskiCarantiSubspace_def, show x =
      MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype u0 + j by simp [j]]
    exact add_mem (Submodule.mem_sup_left ⟨u0, hu0_ker, rfl⟩) (Submodule.mem_sup_right hj_mem)

/-- In a finite $p$-group $G$, the two-sided ideal of $F[G]$ generated by
`baginskiCarantiSubspace F G` equals $I(N) F[G]$ for $N = C_G(G' / \Phi(G'))$. -/
theorem span_baginskiCarantiSubspace_eq_leftSubgroupAugIdeal {F G : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [Group G] [Finite G] (hG : IsPGroup p G) :
    Ideal.span (baginskiCarantiSubspace F G : Set (MonoidAlgebra F G)) =
      MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer G) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · intro x hx; rw [SetLike.mem_coe, baginskiCarantiSubspace_def] at hx
    obtain ⟨_, ⟨u, hu, rfl⟩, j, hj, rfl⟩ := Submodule.mem_sup.mp hx
    exact add_mem (mapDomain_ker_augmentation_le_leftSubgroupAugIdeal _ hu)
      (MonoidAlgebra.leftSubgroupAugIdeal_mono (commutator_le_derivedFrattiniCentralizer hG) hj)
  · rw [MonoidAlgebra.leftSubgroupAugIdeal_def, Ideal.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact Ideal.subset_span (single_sub_one_mem_baginskiCarantiSubspace ⟨n, hn⟩)

/-- Any $F$-algebra isomorphism $F[G] \simeq_F F[H]$ between modular group algebras of finite
$p$-groups maps `baginskiCarantiSubspace F G` onto `baginskiCarantiSubspace F H`. -/
theorem map_baginskiCarantiSubspace_of_algEquiv {F G H : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (baginskiCarantiSubspace F G).map e.toLinearMap = baginskiCarantiSubspace F H := by
  ext w; rw [Submodule.mem_map]; refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_baginskiCarantiSubspace_iff hG] at hx; rw [mem_baginskiCarantiSubspace_iff hH]
    refine ⟨(mem_ker_augmentation_iff_of_algEquiv hG hH e x).mpr hx.1, fun y hy ↦ ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective y; change e x * e z - e z * e x ∈ _
    rw [← map_mul, ← map_mul, ← map_sub]
    exact map_mem_ideal_pow_algHom e.toAlgHom
      (fun a ha ↦ (mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e a).mpr ha) 2
      (hx.2 z ((mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e z).mp hy))
  · rw [mem_baginskiCarantiSubspace_iff hH] at hw; rw [mem_baginskiCarantiSubspace_iff hG]
    refine ⟨(mem_ker_augmentation_iff_of_algEquiv hH hG e.symm w).mpr hw.1, fun z hz ↦ ?_⟩
    obtain ⟨y, rfl⟩ := e.symm.surjective z; change e.symm w * e.symm y - e.symm y * e.symm w ∈ _
    rw [← map_mul, ← map_mul, ← map_sub]
    exact map_mem_ideal_pow_algHom e.symm.toAlgHom
      (fun b hb ↦ (mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e.symm b).mpr hb) 2
      (hw.2 y ((mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e.symm y).mp hz))

/-- Non-unital subalgebra form of Lemma 7: $e$ maps `baginskiCarantiSubalgebra F G` onto
`baginskiCarantiSubalgebra F H`. -/
theorem map_baginskiCarantiSubalgebra_of_algEquiv {F G H : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (baginskiCarantiSubalgebra F G).map (e : MonoidAlgebra F G →ₙₐ[F] MonoidAlgebra F H) =
      baginskiCarantiSubalgebra F H := by
  ext w; rw [NonUnitalSubalgebra.mem_map, mem_baginskiCarantiSubalgebra_iff,
    ← map_baginskiCarantiSubspace_of_algEquiv hG hH e, Submodule.mem_map]; exact Iff.rfl

/-- Non-unital subring form of Lemma 7: $e$ maps `baginskiCarantiSubring F G` onto
`baginskiCarantiSubring F H`. -/
theorem map_baginskiCarantiSubring_of_algEquiv {F G H : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (baginskiCarantiSubring F G).map (e.toRingHom : MonoidAlgebra F G →ₙ+* MonoidAlgebra F H) =
      baginskiCarantiSubring F H := by
  ext w; rw [NonUnitalSubring.mem_map, mem_baginskiCarantiSubring_iff,
    ← map_baginskiCarantiSubspace_of_algEquiv hG hH e, Submodule.mem_map]; exact Iff.rfl

/-- Any $F$-algebra isomorphism $F[G] \simeq_F F[H]$ maps $I(N) F[G]$ onto $I(M) F[H]$. -/
theorem map_leftSubgroupAugIdeal_derivedFrattiniCentralizer_of_algEquiv {F G H : Type*} [Field F]
    {p : ℕ} [CharP F p] [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Ideal.map e.toRingHom (MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer G)) =
      MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer H) := by
  rw [← span_baginskiCarantiSubspace_eq_leftSubgroupAugIdeal hG,
    ← span_baginskiCarantiSubspace_eq_leftSubgroupAugIdeal hH, Ideal.map_span]
  congr 1; ext w
  have hmap := SetLike.ext_iff.mp (map_baginskiCarantiSubspace_of_algEquiv hG hH e) w
  rwa [Submodule.mem_map] at hmap

private lemma mem_leftSubgroupAugIdeal_derivedFrattiniCentralizer_iff {F G H : Type*} [Field F]
    {p : ℕ} [CharP F p] [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H)
    (z : MonoidAlgebra F G) :
    e z ∈ MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer H) ↔
      z ∈ MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer G) :=
  ⟨fun hz ↦ by
      rw [← map_leftSubgroupAugIdeal_derivedFrattiniCentralizer_of_algEquiv hH hG e.symm]
      simpa using Ideal.mem_map_of_mem e.symm.toRingHom hz,
    fun hz ↦ by
      rw [← map_leftSubgroupAugIdeal_derivedFrattiniCentralizer_of_algEquiv hG hH e]
      exact Ideal.mem_map_of_mem e.toRingHom hz⟩

private lemma finrank_quotient_leftSubgroupAugIdeal (F : Type*) [Field F] {G : Type*} [Group G]
    [Finite G] (N : Subgroup G) :
    Module.finrank F
        (MonoidAlgebra F G ⧸ (MonoidAlgebra.leftSubgroupAugIdeal F N).restrictScalars F) =
      N.index := by
  let _ := Fintype.ofFinite (G ⧸ N)
  change Module.finrank F (MonoidAlgebra F G ⧸ MonoidAlgebra.leftSubgroupAugIdeal F N) = N.index
  rw [LinearEquiv.finrank_eq (MonoidAlgebra.quotientLeftSubgroupAugIdealEquiv F N),
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne (ι := G ⧸ N) (R := F)),
    ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]

/-- Modular group-algebra isomorphisms preserve $[G : C_G(G' / \Phi(G'))]$. -/
theorem index_derivedFrattiniCentralizer_eq_of_algEquiv {F G H : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (derivedFrattiniCentralizer G).index = (derivedFrattiniCentralizer H).index := by
  let N := derivedFrattiniCentralizer G; let M := derivedFrattiniCentralizer H
  have hmap : ((MonoidAlgebra.leftSubgroupAugIdeal F N).restrictScalars F).map e.toLinearMap =
      (MonoidAlgebra.leftSubgroupAugIdeal F M).restrictScalars F := by
    ext w; rw [Submodule.mem_map]; change (∃ x ∈ MonoidAlgebra.leftSubgroupAugIdeal F N, e x = w) ↔
      w ∈ MonoidAlgebra.leftSubgroupAugIdeal F M
    exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸
        (mem_leftSubgroupAugIdeal_derivedFrattiniCentralizer_iff hG hH e z).mpr hz,
      fun hw ↦ ⟨e.symm w,
        (mem_leftSubgroupAugIdeal_derivedFrattiniCentralizer_iff hH hG e.symm w).mpr hw,
        e.apply_symm_apply w⟩⟩
  rw [← finrank_quotient_leftSubgroupAugIdeal F N, ← finrank_quotient_leftSubgroupAugIdeal F M]
  exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ e.toLinearEquiv hmap)

/-- **Brauer–Jennings–Zassenhaus factor-order invariance for $C_G(G' / \Phi(G'))$ (Lemma 7)**:
$F[G] \simeq_F F[H]$ preserves $|\mathcal{M}_w(N) / \mathcal{M}_{w+1}(N)|$ for all $w \ge 1$. -/
theorem restrictedLowerPCentralSeries_derivedFrattiniCentralizer_card_eq {F G H : Type*} [Field F]
    {p : ℕ} [CharP F p] [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    ∀ w : ℕ, 1 ≤ w →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer G) w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer G)
          (w + 1)).subgroupOf _) =
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer H) w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer H)
          (w + 1)).subgroupOf _) := by
  let N := derivedFrattiniCentralizer G; let M := derivedFrattiniCentralizer H
  have hidx_eq : N.index = M.index := index_derivedFrattiniCentralizer_eq_of_algEquiv hG hH e
  have hidx_pos : 0 < N.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  refine MonoidAlgebra.restrictedLowerPCentralSeries_quotient_card_eq_of_finrank_pow_eq F
    (hG.to_subgroup N) (hH.to_subgroup M) fun i ↦ ?_
  have h := LinearEquiv.finrank_eq
    (idealPowLinearEquiv e _ _ (mem_leftSubgroupAugIdeal_derivedFrattiniCentralizer_iff hG hH e) i)
  rw [finrank_leftSubgroupAugIdeal_pow N i, finrank_leftSubgroupAugIdeal_pow M i, ← hidx_eq] at h
  exact Nat.eq_of_mul_eq_mul_left hidx_pos h

/-- If $N = C_G(G' / \Phi(G'))$ is commutative and $F[G] \simeq_F F[H]$, then
$[M, M] \le \Phi(H')$ for $M = C_H(H' / \Phi(H'))$. -/
theorem commutator_derivedFrattiniCentralizer_le_of_algEquiv {F G H : Type*} [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) [hNcomm : IsMulCommutative ↥(derivedFrattiniCentralizer G)]
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (commutator ↥(derivedFrattiniCentralizer H)).map (derivedFrattiniCentralizer H).subtype ≤
      derivedFrattini H := by
  have hSG_comm : ∀ x₁ ∈ baginskiCarantiSubspace F G, ∀ x₂ ∈ baginskiCarantiSubspace F G,
      x₁ * x₂ - x₂ * x₁ ∈ (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) ^ 2 := by
    intro x₁ hx₁ x₂ hx₂; rw [baginskiCarantiSubspace_def] at hx₁ hx₂
    obtain ⟨_, ⟨u₁, hu₁, rfl⟩, j₁, hj₁, rfl⟩ := Submodule.mem_sup.mp hx₁
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, j₂, hj₂, rfl⟩ := Submodule.mem_sup.mp hx₂
    let φN := MonoidAlgebra.mapDomainAlgHom F F (derivedFrattiniCentralizer G).subtype
    have ha_comm : φN u₁ * φN u₂ = φN u₂ * φN u₁ := by
      rw [← map_mul, ← map_mul]
      exact congrArg φN (monoidAlgebra_mul_comm_of_isMulCommutative hNcomm u₁ u₂)
    have ha₁ : φN u₁ ∈ baginskiCarantiSubspace F G := by
      rw [baginskiCarantiSubspace_def]; exact Submodule.mem_sup_left ⟨u₁, hu₁, rfl⟩
    have ha₂ : φN u₂ ∈ baginskiCarantiSubspace F G := by
      rw [baginskiCarantiSubspace_def]; exact Submodule.mem_sup_left ⟨u₂, hu₂, rfl⟩
    have h12 := ((mem_baginskiCarantiSubspace_iff hG _).mp ha₁).2 j₂ hj₂
    have h21 : j₁ * φN u₂ - φN u₂ * j₁ ∈
        (MonoidAlgebra.leftSubgroupAugIdeal F (commutator G)) ^ 2 := by
      convert neg_mem (((mem_baginskiCarantiSubspace_iff hG _).mp ha₂).2 j₁ hj₁) using 1
      noncomm_ring
    change (φN u₁ + j₁) * (φN u₂ + j₂) - (φN u₂ + j₂) * (φN u₁ + j₁) ∈ _
    rw [show (φN u₁ + j₁) * (φN u₂ + j₂) - (φN u₂ + j₂) * (φN u₁ + j₁) =
      (φN u₁ * φN u₂ - φN u₂ * φN u₁) +
        ((φN u₁ * j₂ - j₂ * φN u₁) + (j₁ * φN u₂ - φN u₂ * j₁) + (j₁ * j₂ - j₂ * j₁)) by
          noncomm_ring, ha_comm, sub_self, zero_add]
    exact add_mem (add_mem h12 h21) (sub_mem (ideal_mul_mem_sq hj₁ hj₂) (ideal_mul_mem_sq hj₂ hj₁))
  have hSH_comm : ∀ y₁ ∈ baginskiCarantiSubspace F H, ∀ y₂ ∈ baginskiCarantiSubspace F H,
      y₁ * y₂ - y₂ * y₁ ∈ (MonoidAlgebra.leftSubgroupAugIdeal F (commutator H)) ^ 2 := by
    intro y₁ hy₁ y₂ hy₂
    rw [← map_baginskiCarantiSubspace_of_algEquiv hG hH e, Submodule.mem_map] at hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁; obtain ⟨x₂, hx₂, rfl⟩ := hy₂
    change e x₁ * e x₂ - e x₂ * e x₁ ∈ _; rw [← map_mul, ← map_mul, ← map_sub]
    exact map_mem_ideal_pow_algHom e.toAlgHom
      (fun a ha ↦ (mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv e a).mpr ha) 2
      (hSG_comm x₁ hx₁ x₂ hx₂)
  rw [Subgroup.map_le_iff_le_comap, _root_.commutator_eq_closure ↥(derivedFrattiniCentralizer H),
    Subgroup.closure_le]
  rintro _ ⟨m₁, m₂, rfl⟩; rw [SetLike.mem_coe, Subgroup.mem_comap]
  let πH : H →* H ⧸ derivedFrattini H := QuotientGroup.mk' (derivedFrattini H)
  have hKH_map := commutator_quotient_eq_map (QuotientGroup.mk'_surjective (derivedFrattini H))
  have : Normal ((commutator H).map πH) := hKH_map ▸ inferInstance
  have hΦH_sq : MonoidAlgebra.mapDomainAlgHom F F πH
        (MonoidAlgebra.single ⁅m₁.1, m₂.1⁆ (1 : F) - 1) ∈
      (MonoidAlgebra.leftSubgroupAugIdeal F (commutator (H ⧸ derivedFrattini H))) ^ 2 := by
    rw [hKH_map]; refine mapDomainAlgHom_mem_leftSubgroupAugIdeal_pow πH (commutator H) 2 ?_
    rw [single_commutator_sub_one_eq m₁.1 m₂.1]
    exact Ideal.mul_mem_left _ _ (hSH_comm _ (single_sub_one_mem_baginskiCarantiSubspace m₁⁻¹) _
      (single_sub_one_mem_baginskiCarantiSubspace m₂⁻¹))
  have hπ_mem : πH ⁅m₁.1, m₂.1⁆ ∈ commutator (H ⧸ derivedFrattini H) :=
    hKH_map ▸ ⟨⁅m₁.1, m₂.1⁆, Subgroup.commutator_mem_commutator (mem_top m₁.1) (mem_top m₂.1), rfl⟩
  let k_m : ↥(commutator (H ⧸ derivedFrattini H)) := ⟨πH ⁅m₁.1, m₂.1⁆, hπ_mem⟩
  have hk_sq : MonoidAlgebra.single k_m (1 : F) - 1 ∈
      (RingHom.ker (MonoidAlgebra.augmentation F
        ↥(commutator (H ⧸ derivedFrattini H)))) ^ 2 := by
    classical
    have hproj := subgroupRestriction_mem_ker_pow _ 2 hΦH_sq 1
    rwa [show subgroupRestrictionLinearMap F (commutator (H ⧸ derivedFrattini H))
        (MonoidAlgebra.single 1 1 * MonoidAlgebra.mapDomainAlgHom F F πH
          (MonoidAlgebra.single ⁅m₁.1, m₂.1⁆ (1 : F) - 1)) =
      MonoidAlgebra.single k_m (1 : F) - 1 by
        rw [← MonoidAlgebra.one_def, one_mul, map_sub, map_one, MonoidAlgebra.mapDomainAlgHom_apply,
          MonoidAlgebra.mapDomain_single, MonoidAlgebra.one_def, map_sub,
          subgroupRestrictionLinearMap_single, subgroupRestrictionLinearMap_single,
          dite_eq_left_of_eq_true (eq_true hπ_mem),
          dite_eq_left_of_eq_true (eq_true (one_mem _))]; rfl] at hproj
  change ⁅m₁.1, m₂.1⁆ ∈ derivedFrattini H
  exact (QuotientGroup.eq_one_iff ⁅m₁.1, m₂.1⁆).mp
    (congrArg Subtype.val (single_sub_one_mem_ker_sq_quotient_derivedFrattini hH k_m hk_sq))

/-- **Lemma 7 (`\label{lem:baginski-caranti}`)**: if $N = C_G(G' / \Phi(G'))$ has index $p$ in a
finite $p$-group $G$ and $e : F[G] \simeq_F F[H]$ for a finite $p$-group $H$, then $[H : M] = p$
for $M = C_H(H' / \Phi(H'))$, $e$ maps $I(N) + I(G') F[G]$ onto $I(M) + I(H') F[H]$ and
$I(N) F[G]$ onto $I(M) F[H]$, and $|\mathcal{M}_i(N) / \mathcal{M}_{i+1}(N)| =
|\mathcal{M}_i(M) / \mathcal{M}_{i+1}(M)|$ for all $i \ge 1$. -/
theorem baginski_caranti_ideal_and_factors {F G H : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (hNidx : (derivedFrattiniCentralizer G).index = p)
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (derivedFrattiniCentralizer H).index = p ∧
      (baginskiCarantiSubalgebra F G).map (e : MonoidAlgebra F G →ₙₐ[F] MonoidAlgebra F H) =
        baginskiCarantiSubalgebra F H ∧
      Ideal.map e.toRingHom (MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer G)) =
        MonoidAlgebra.leftSubgroupAugIdeal F (derivedFrattiniCentralizer H) ∧
      ∀ i : ℕ, 1 ≤ i →
        Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer G) i) ⧸
          (Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer G)
            (i + 1)).subgroupOf _) =
        Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer H) i) ⧸
          (Subgroup.restrictedLowerPCentralSeries p ↥(derivedFrattiniCentralizer H)
            (i + 1)).subgroupOf _) :=
  ⟨(index_derivedFrattiniCentralizer_eq_of_algEquiv hG hH e).symm.trans hNidx,
    map_baginskiCarantiSubalgebra_of_algEquiv hG hH e,
    map_leftSubgroupAugIdeal_derivedFrattiniCentralizer_of_algEquiv hG hH e,
    restrictedLowerPCentralSeries_derivedFrattiniCentralizer_card_eq hG hH e⟩

end BaginskiCaranti

end Papers.arxiv_2406_01810

end
