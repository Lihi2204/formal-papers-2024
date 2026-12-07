module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v2), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.ClassTrace
public import PaperLib.Algebra.MonoidAlgebra.Jennings
public import PaperLib.Algebra.MonoidAlgebra.SubgroupAnnihilator
public import PaperLib.GroupTheory.PGroup.Frattini
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NoncommRing
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis

/-!
# Canonical Modular Group-Algebra Invariants and Class-Sum $p$-th Powers

We formalize the subgroup $N = C_G(G' / \Phi(G'))$ together with the canonical modular
group-algebra invariants of finite $p$-groups over a field $F$ of characteristic $p$ used in
Section 2 of Bagiński and Zabielski: group cardinality, augmentation preservation, generator rank,
commutator ideal invariance, conjugacy-class count, Ward–Sehgal center cardinality invariance,
Sehgal's class-sum $p$-th power centralizer theorem, and Parmenter–Polcino Milies's $p$-th power
central subspace invariance, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.01810».derivedFrattini`, `derivedFrattiniCentralizer`,
  `mem_derivedFrattiniCentralizer_iff`, `mem_derivedFrattiniCentralizer_iff_quotient_centralizer`,
  `mem_derivedFrattiniCentralizer_iff_conj_quotient_frattini`,
  `commutator_le_derivedFrattiniCentralizer`: $\Phi(G')$ and $C_G(G' / \Phi(G'))$.
* `Papers.«arxiv-2406.01810».natCard_eq_of_algEquiv`, `mem_ker_augmentation_iff_of_algEquiv`,
  `augmentation_algEquiv_apply`, `rank_eq_of_algEquiv`, `natCard_conjClasses_eq_of_algEquiv`,
  `span_commutatorSubmodule_eq_leftSubgroupAugIdeal`, `natCard_center_eq_of_algEquiv`,
  `mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv`, `classSum_pow_charP`,
  `centralizer_eq_centralizer_pow_of_classSum_pow_coeff_ne_zero`, `centralPthPowerSubspace`,
  `centralizer_eq_centralizer_pow_of_classSum_pow_eq`,
  `finrank_centralPthPowerSubspace_eq_of_algEquiv`: modular group-algebra invariants.

## Source correspondence

* `main.tex` (`arXiv:2406.01810v2`), lines 339–381:
  * Line 339: `derivedFrattini`, `derivedFrattiniCentralizer`.
  * Lines 356–381: `rank_eq_of_algEquiv`, `natCard_conjClasses_eq_of_algEquiv`,
    `natCard_center_eq_of_algEquiv`, `classSum_pow_charP`, `centralPthPowerSubspace`,
    `centralizer_eq_centralizer_pow_of_classSum_pow_coeff_ne_zero`,
    `finrank_centralPthPowerSubspace_eq_of_algEquiv`.

-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

/-! ### 1. The Subgroup $\Phi(G')$ and Centralizer $C_G(G' / \Phi(G'))$ -/

section DerivedFrattiniCentralizer

/-- The Frattini subgroup $\Phi(G')$ of $G' = [G, G]$, viewed as a subgroup of $G$. -/
def derivedFrattini (G : Type*) [Group G] : Subgroup G :=
  (frattini ↥(commutator G)).map (commutator G).subtype

/-- Unfolding equation for `derivedFrattini`. -/
theorem derivedFrattini_def (G : Type*) [Group G] :
    derivedFrattini G = (frattini ↥(commutator G)).map (commutator G).subtype := by rfl

/-- Membership in `derivedFrattini G`. -/
@[simp] theorem mem_derivedFrattini_iff {G : Type*} [Group G] {g : G} :
    g ∈ derivedFrattini G ↔
      ∃ h : g ∈ commutator G, (⟨g, h⟩ : ↥(commutator G)) ∈ frattini ↥(commutator G) := by
  simp [derivedFrattini_def]

/-- `derivedFrattini G` is contained in `commutator G`. -/
theorem derivedFrattini_le_commutator (G : Type*) [Group G] : derivedFrattini G ≤ commutator G := by
  rw [derivedFrattini_def]; exact (Subgroup.map_le_range _ _).trans_eq (commutator G).range_subtype

private lemma commutator_characteristic (G : Type*) [Group G] : (commutator G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]; intro ϕ
  rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ ϕ.surjective]

/-- `derivedFrattini G` is a characteristic subgroup of $G$. -/
instance instCharacteristicDerivedFrattini (G : Type*) [Group G] :
    (derivedFrattini G).Characteristic := by
  have := commutator_characteristic G; rw [derivedFrattini_def]; infer_instance

/-- `derivedFrattini G` is a normal subgroup of $G$. -/
instance instNormalDerivedFrattini (G : Type*) [Group G] : (derivedFrattini G).Normal :=
  inferInstance

/-- The centralizer subgroup $C_G(G' / \Phi(G'))$ of $G' / \Phi(G')$ under conjugation by $G$. -/
def derivedFrattiniCentralizer (G : Type*) [Group G] : Subgroup G :=
  (Subgroup.centralizer ((commutator G).map (QuotientGroup.mk' (derivedFrattini G)) :
    Set (G ⧸ derivedFrattini G))).comap (QuotientGroup.mk' (derivedFrattini G))

/-- Unfolding equation for `derivedFrattiniCentralizer`. -/
theorem derivedFrattiniCentralizer_def (G : Type*) [Group G] :
    derivedFrattiniCentralizer G =
      (Subgroup.centralizer ((commutator G).map (QuotientGroup.mk' (derivedFrattini G)) :
        Set (G ⧸ derivedFrattini G))).comap (QuotientGroup.mk' (derivedFrattini G)) := by rfl

/-- Characterization of `derivedFrattiniCentralizer G` via the centralizer in $G / \Phi(G')$. -/
theorem mem_derivedFrattiniCentralizer_iff_quotient_centralizer {G : Type*} [Group G] {g : G} :
    g ∈ derivedFrattiniCentralizer G ↔ QuotientGroup.mk' (derivedFrattini G) g ∈
      Subgroup.centralizer ((commutator G).map (QuotientGroup.mk' (derivedFrattini G)) :
        Set (G ⧸ derivedFrattini G)) := by
  rw [derivedFrattiniCentralizer_def, Subgroup.mem_comap]

/-- Commutator characterization: $g \in C_G(G' / \Phi(G')) \iff \forall u \in G',\;
[g, u] \in \Phi(G')$. -/
@[simp] theorem mem_derivedFrattiniCentralizer_iff {G : Type*} [Group G] {g : G} :
    g ∈ derivedFrattiniCentralizer G ↔ ∀ u ∈ commutator G, ⁅g, u⁆ ∈ derivedFrattini G := by
  rw [mem_derivedFrattiniCentralizer_iff_quotient_centralizer, Subgroup.mem_centralizer_iff]
  refine ⟨fun h u hu ↦ ?_, fun h _ ⟨u, hu, hqu⟩ ↦ ?_⟩
  · have hcomm := h (QuotientGroup.mk' (derivedFrattini G) u) ⟨u, hu, rfl⟩
    rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' (derivedFrattini G) ⁅g, u⁆ = 1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, ← hcomm]; group
  · subst hqu
    have h1 : (QuotientGroup.mk' (derivedFrattini G) g * QuotientGroup.mk' (derivedFrattini G) u *
        (QuotientGroup.mk' (derivedFrattini G) g)⁻¹) *
        (QuotientGroup.mk' (derivedFrattini G) u)⁻¹ = 1 := by
      simpa [commutatorElement_def] using (QuotientGroup.eq_one_iff ⁅g, u⁆).mpr (h u hu)
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)).symm

/-- Triviality of conjugation by $g \in C_G(G' / \Phi(G'))$ on $G' / \Phi(G')$. -/
theorem mem_derivedFrattiniCentralizer_iff_conj_quotient_frattini {G : Type*} [Group G] {g : G} :
    g ∈ derivedFrattiniCentralizer G ↔ ∀ u : ↥(commutator G),
      (QuotientGroup.mk (⟨g * u.1 * g⁻¹,
          (inferInstance : (commutator G).Normal).conj_mem u.1 u.2 g⟩ : ↥(commutator G)) :
        ↥(commutator G) ⧸ frattini ↥(commutator G)) = QuotientGroup.mk u := by
  rw [mem_derivedFrattiniCentralizer_iff]; refine ⟨fun h u ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    obtain ⟨_, hfrat⟩ := mem_derivedFrattini_iff.mp (h u.1 u.2); convert hfrat using 1
  · have heq := h ⟨u, hu⟩
    rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff] at heq
    exact mem_derivedFrattini_iff.mpr ⟨Subgroup.commutator_mem_commutator (mem_top g) (mem_top u),
      by convert heq using 1⟩

/-- `derivedFrattiniCentralizer G` is normal in $G$. -/
instance instNormalDerivedFrattiniCentralizer (G : Type*) [Group G] :
    (derivedFrattiniCentralizer G).Normal := by
  refine ⟨fun g hg x ↦ ?_⟩; rw [mem_derivedFrattiniCentralizer_iff] at hg ⊢; intro u hu
  convert (inferInstance : (derivedFrattini G).Normal).conj_mem _
    (hg _ (by simpa using (inferInstance : (commutator G).Normal).conj_mem u hu x⁻¹)) x using 1
  simp [commutatorElement_def]; group

/-- $\Phi(G') \le C_G(G' / \Phi(G'))$. -/
theorem derivedFrattini_le_derivedFrattiniCentralizer (G : Type*) [Group G] :
    derivedFrattini G ≤ derivedFrattiniCentralizer G := fun g hg ↦ by
  rw [mem_derivedFrattiniCentralizer_iff_quotient_centralizer, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff g).mpr hg]; exact one_mem _

/-- In a finite $p$-group $G$, $G' \le C_G(G' / \Phi(G'))$. -/
theorem commutator_le_derivedFrattiniCentralizer {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) : commutator G ≤ derivedFrattiniCentralizer G := fun g hg ↦
  mem_derivedFrattiniCentralizer_iff.mpr fun u hu ↦ mem_derivedFrattini_iff.mpr
    ⟨Subgroup.commutator_mem_commutator (mem_top g) (mem_top u), by
      have hmem : (⟨⁅g, u⁆, Subgroup.commutator_mem_commutator (mem_top g) (mem_top u)⟩ :
          ↥(commutator G)) = ⁅(⟨g, hg⟩ : ↥(commutator G)), ⟨u, hu⟩⁆ := rfl
      rw [hmem]
      exact (hG.to_subgroup (commutator G)).commutator_le_frattini
        (Subgroup.commutator_mem_commutator (mem_top _) (mem_top _))⟩

end DerivedFrattiniCentralizer

/-! ### 2. Canonical Modular Group-Algebra Invariants and Class-Sum $p$-th Powers -/

noncomputable section ModularInvariants

/-- Multiplication in the group algebra over a commutative group is commutative. -/
theorem monoidAlgebra_mul_comm_of_isMulCommutative {R M : Type*} [CommRing R] [Group M]
    (hM : IsMulCommutative M) (a b : MonoidAlgebra R M) : a * b = b * a := by
  induction a using MonoidAlgebra.induction_on with
  | of q =>
    induction b using MonoidAlgebra.induction_on with
    | of q' => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, hM.is_comm.comm q q']
    | add u v hu hv => rw [mul_add, add_mul, hu, hv]
    | smul r u hu => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hu]
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | smul r u hu => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu]

/-- Algebra homomorphisms carrying $I$ into $J$ carry $I^i$ into $J^i$. -/
theorem map_mem_ideal_pow_algHom {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {I : Ideal A} {J : Ideal B} [I.IsTwoSided]
    [J.IsTwoSided] (hIJ : ∀ x : A, x ∈ I → f x ∈ J) (i : ℕ) {z : A} (hz : z ∈ I ^ i) :
    f z ∈ J ^ i := by
  induction i generalizing z with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ k ih =>
    rw [Ideal.IsTwoSided.pow_succ] at hz ⊢
    exact Submodule.mul_induction_on hz
      (fun a ha b hb ↦ map_mul f a b ▸ Ideal.mul_mem_mul (hIJ a ha) (ih hb))
      (fun _ _ hx hy ↦ map_add f _ _ ▸ add_mem hx hy)

/-- $R$-linear equivalence between ideal powers induced by an $R$-algebra isomorphism. -/
def idealPowLinearEquiv {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (I : Ideal A) (J : Ideal B)
    [I.IsTwoSided] [J.IsTwoSided] (hIJ : ∀ x : A, e x ∈ J ↔ x ∈ I) (i : ℕ) :
    ↥((I ^ i).restrictScalars R) ≃ₗ[R] ↥((J ^ i).restrictScalars R) where
  toFun z := ⟨e z.1, map_mem_ideal_pow_algHom e.toAlgHom (fun a ha ↦ (hIJ a).mpr ha) i z.2⟩
  invFun w := ⟨e.symm w.1, map_mem_ideal_pow_algHom e.symm.toAlgHom
    (fun b hb ↦ (hIJ (e.symm b)).mp (by rwa [e.apply_symm_apply])) i w.2⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' z₁ z₂ := Subtype.ext (map_add e z₁.1 z₂.1)
  map_smul' c z := Subtype.ext (map_smul e c z.1)

private lemma finrank_monoidAlgebra (F G : Type*) [Field F] [Finite G] :
    Module.finrank F (MonoidAlgebra F G) = Nat.card G := by
  let _ := Fintype.ofFinite G
  rw [LinearEquiv.finrank_eq (MonoidAlgebra.coeffLinearEquiv F : MonoidAlgebra F G ≃ₗ[F] _),
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne (ι := G) (R := F)),
    Nat.card_eq_fintype_card]

/-- Any $F$-algebra isomorphism $F[G] \simeq_F F[H]$ preserves group cardinality $|G| = |H|$. -/
theorem natCard_eq_of_algEquiv {F G H : Type*} [Field F] [Group G] [Group H] [Finite G] [Finite H]
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) : Nat.card G = Nat.card H := by
  rw [← finrank_monoidAlgebra F G, ← finrank_monoidAlgebra F H]; exact e.toLinearEquiv.finrank_eq

/-- Modular group-algebra isomorphisms of finite $p$-groups preserve the augmentation ideal. -/
theorem mem_ker_augmentation_iff_of_algEquiv {F G H : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G)
    (hH : IsPGroup p H) (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) (x : MonoidAlgebra F G) :
    e x ∈ RingHom.ker (MonoidAlgebra.augmentation F H) ↔
      x ∈ RingHom.ker (MonoidAlgebra.augmentation F G) := by
  let M : TwoSidedIdeal (MonoidAlgebra F G) :=
    TwoSidedIdeal.ker ((MonoidAlgebra.augmentation F H).comp e.toRingHom)
  have hMmax : M.IsMaximal := by
    rw [TwoSidedIdeal.isMaximal_iff]; refine ⟨fun htop ↦ ?_, fun J hJ ↦ eq_top_iff.mpr fun z _ ↦ ?_⟩
    · have h1 : (1 : MonoidAlgebra F G) ∈ (⊤ : TwoSidedIdeal (MonoidAlgebra F G)) := by simp
      rw [← htop, TwoSidedIdeal.mem_ker, RingHom.comp_apply, map_one, map_one] at h1
      exact one_ne_zero h1
    · obtain ⟨u, huJ, huM⟩ := IsConcreteLE.exists_of_lt hJ
      rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply] at huM
      have heu := (MonoidAlgebra.isUnit_iff_augmentation_ne_zero hH (e u)).mpr (by simpa using huM)
      obtain ⟨v, hv⟩ := (MulEquiv.isUnit_map e.toMulEquiv).mp heu; rw [← hv] at huJ
      simpa using J.mul_mem_left z 1
        (by simpa [Units.mul_inv] using J.mul_mem_right (v : _) (v⁻¹ : _) huJ)
  simpa [M, TwoSidedIdeal.mem_ker, RingHom.mem_ker] using
    SetLike.ext_iff.mp (MonoidAlgebra.eq_ker_augmentation_of_isMaximal hG hMmax) x

/-- Modular group-algebra isomorphisms of finite $p$-groups preserve augmentation. -/
theorem augmentation_algEquiv_apply {F G H : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) (x : MonoidAlgebra F G) :
    MonoidAlgebra.augmentation F H (e x) = MonoidAlgebra.augmentation F G x := by
  let c : F := MonoidAlgebra.augmentation F G x
  have hker : x - algebraMap F (MonoidAlgebra F G) c ∈
      RingHom.ker (MonoidAlgebra.augmentation F G) := by
    rw [RingHom.mem_ker, map_sub]
    change c - MonoidAlgebra.augmentation F G (MonoidAlgebra.single 1 c) = 0
    rw [MonoidAlgebra.augmentation_single, sub_self]
  have hkerH := (mem_ker_augmentation_iff_of_algEquiv hG hH e _).mpr hker
  rw [map_sub, AlgEquiv.commutes, RingHom.mem_ker, map_sub] at hkerH
  change MonoidAlgebra.augmentation F H (e x) -
    MonoidAlgebra.augmentation F H (MonoidAlgebra.single 1 c) = 0 at hkerH
  rwa [MonoidAlgebra.augmentation_single, sub_eq_zero] at hkerH

/-- Modular group-algebra isomorphisms of finite $p$-groups preserve minimal generator rank. -/
theorem rank_eq_of_algEquiv {F G H : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) : Group.rank G = Group.rank H := by
  have hfin (i : ℕ) := LinearEquiv.finrank_eq
    (idealPowLinearEquiv e _ _ (mem_ker_augmentation_iff_of_algEquiv hG hH e) i)
  have hfin1 := hfin 1; rw [Submodule.pow_one, Submodule.pow_one] at hfin1
  rw [← MonoidAlgebra.finrank_ker_augmentation_sub_finrank_sq_eq_rank F G hG,
    ← MonoidAlgebra.finrank_ker_augmentation_sub_finrank_sq_eq_rank F H hH, hfin1, hfin 2]

/-- In any group algebra $R[G]$, the ideal generated by $[R[G], R[G]]_R$ equals $I(G') R[G]$. -/
theorem span_commutatorSubmodule_eq_leftSubgroupAugIdeal (R : Type*) [CommRing R]
    (G : Type*) [Group G] :
    Ideal.span (TauCeti.commutatorSubmodule R (MonoidAlgebra R G) : Set (MonoidAlgebra R G)) =
      MonoidAlgebra.leftSubgroupAugIdeal R (commutator G) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · let π : G →* G ⧸ commutator G := QuotientGroup.mk' (commutator G)
    have hcommQ : IsMulCommutative (G ⧸ commutator G) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
    have hle := (TauCeti.commutatorSubmodule_le_ker_iff
        (f := (MonoidAlgebra.mapDomainAlgHom R R π).toLinearMap)).mpr fun x y ↦ by
      change MonoidAlgebra.mapDomainAlgHom R R π (x * y) =
        MonoidAlgebra.mapDomainAlgHom R R π (y * x)
      rw [map_mul, map_mul]; exact monoidAlgebra_mul_comm_of_isMulCommutative hcommQ _ _
    intro z hz; have hker : z ∈ RingHom.ker (MonoidAlgebra.mapDomainRingHom R π) := hle hz
    rwa [← MonoidAlgebra.leftSubgroupAugIdeal_eq_ker_quotient (commutator G)] at hker
  · rw [MonoidAlgebra.leftSubgroupAugIdeal_eq_span_of_closure_eq (commutator_eq_closure G).symm,
      Ideal.span_le]
    rintro _ ⟨s, ⟨g, h, rfl⟩, rfl⟩
    have hid : MonoidAlgebra.single ⁅g, h⁆ (1 : R) - 1 = MonoidAlgebra.single (g * h) (1 : R) *
        (MonoidAlgebra.single g⁻¹ 1 * MonoidAlgebra.single h⁻¹ 1 -
          MonoidAlgebra.single h⁻¹ 1 * MonoidAlgebra.single g⁻¹ 1) := by
      simp only [mul_sub, MonoidAlgebra.single_mul_single, mul_one, commutatorElement_def,
        MonoidAlgebra.one_def]; congr 2 <;> group
    change MonoidAlgebra.single ⁅g, h⁆ (1 : R) - 1 ∈ _; rw [hid]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (TauCeti.mul_sub_mul_mem_commutatorSubmodule R
      (MonoidAlgebra R G) (MonoidAlgebra.single g⁻¹ (1 : R)) (MonoidAlgebra.single h⁻¹ 1)))

private lemma map_leftSubgroupAugIdeal_commutator_fwd {R G H : Type*} [CommRing R] [Group G]
    [Group H] (e : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) {z : MonoidAlgebra R G}
    (hz : z ∈ MonoidAlgebra.leftSubgroupAugIdeal R (commutator G)) :
    e z ∈ MonoidAlgebra.leftSubgroupAugIdeal R (commutator H) := by
  rw [← span_commutatorSubmodule_eq_leftSubgroupAugIdeal] at hz ⊢
  exact Submodule.span_induction
    (fun u hu ↦ Ideal.subset_span (TauCeti.map_mem_commutatorSubmodule e hu)) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun a u _ hu ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hu) hz

/-- Any $R$-algebra isomorphism $R[G] \simeq_R R[H]$ maps $I(G') R[G]$ onto $I(H') R[H]$. -/
theorem mem_leftSubgroupAugIdeal_commutator_iff_of_algEquiv {R G H : Type*} [CommRing R]
    [Group G] [Group H] (e : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) (x : MonoidAlgebra R G) :
    e x ∈ MonoidAlgebra.leftSubgroupAugIdeal R (commutator H) ↔
      x ∈ MonoidAlgebra.leftSubgroupAugIdeal R (commutator G) :=
  ⟨fun hx ↦ by simpa using map_leftSubgroupAugIdeal_commutator_fwd e.symm hx,
    map_leftSubgroupAugIdeal_commutator_fwd e⟩

private lemma map_mem_center_of_algEquiv {R G H : Type*} [CommRing R] [Group G] [Group H]
    (e : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) {z : MonoidAlgebra R G}
    (hz : z ∈ Subalgebra.center R (MonoidAlgebra R G)) :
    e z ∈ Subalgebra.center R (MonoidAlgebra R H) := by
  rw [Subalgebra.mem_center_iff]; intro y; obtain ⟨x, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz x]

private def centerLinearEquivOfAlgEquiv {R G H : Type*} [CommRing R] [Group G] [Group H]
    (e : MonoidAlgebra R G ≃ₐ[R] MonoidAlgebra R H) :
    Subalgebra.center R (MonoidAlgebra R G) ≃ₗ[R] Subalgebra.center R (MonoidAlgebra R H) where
  toFun z := ⟨e z.1, map_mem_center_of_algEquiv e z.2⟩
  invFun w := ⟨e.symm w.1, map_mem_center_of_algEquiv e.symm w.2⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_add' z₁ z₂ := Subtype.ext (map_add e z₁.1 z₂.1)
  map_smul' c z := Subtype.ext (map_smul e c z.1)

/-- Any $F$-algebra isomorphism $F[G] \simeq_F F[H]$ preserves
$|\mathrm{Cl}(G)| = |\mathrm{Cl}(H)|$. -/
theorem natCard_conjClasses_eq_of_algEquiv {F G H : Type*} [Field F] [Group G] [Group H]
    [Finite G] [Finite H] (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  rw [← TauCeti.finrank_center_monoidAlgebra (k := F) (G := G),
    ← TauCeti.finrank_center_monoidAlgebra (k := F) (G := H)]
  exact LinearEquiv.finrank_eq (centerLinearEquivOfAlgEquiv e)

private def centerRestrictionLinearMap (F : Type*) [CommRing F] (G : Type*) [Group G] :
    Subalgebra.center F (MonoidAlgebra F G) →ₗ[F] (↥(Subgroup.center G) → F) where
  toFun z g := z.1.coeff g.1
  map_add' _ _ := by ext g; simp
  map_smul' _ _ := by ext g; simp

private lemma centerRestrictionLinearMap_surjective (F : Type*) [CommRing F] (G : Type*)
    [Group G] [Finite G] : Function.Surjective (centerRestrictionLinearMap F G) := by
  classical
  let _ := Fintype.ofFinite ↥(Subgroup.center G); intro f
  let z0 : MonoidAlgebra F G := ∑ g : ↥(Subgroup.center G), MonoidAlgebra.single g.1 (f g)
  have hz0 : z0 ∈ Subalgebra.center F (MonoidAlgebra F G) :=
    sum_mem fun g _ ↦ Subalgebra.mem_center_iff.mpr fun x ↦ by
      induction x using MonoidAlgebra.induction_on with
      | of y => simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
          Subgroup.mem_center_iff.mp g.2 y, mul_comm (f g)]
      | add u v hu hv => rw [add_mul, mul_add, hu, hv]
      | smul r u hu => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hu]
  refine ⟨⟨z0, hz0⟩, funext fun g₀ ↦ ?_⟩; change z0.coeff g₀.1 = f g₀
  simp [z0, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma classTrace_classSum_eq {R G : Type*} [CommSemiring R] [Group G] [Fintype G]
    [DecidableEq G] (C : ConjClasses G) :
    MonoidAlgebra.classTraceLinearMap R G (TauCeti.classSum R C) =
      Finsupp.single C (Nat.card C.carrier : R) := by
  rw [TauCeti.classSum_eq_sum, map_sum]
  have hmk : ∀ x : C.carrier, ConjClasses.mk (x : G) = C := fun x ↦
    ConjClasses.mem_carrier_iff_mk_eq.mp x.2
  simp [hmk, ← Nat.card_eq_fintype_card]

private lemma center_eq_sum_classSum {F G : Type*} [Field F] [Group G] [Fintype G] [DecidableEq G]
    [Fintype (ConjClasses G)] (z : Subalgebra.center F (MonoidAlgebra F G)) :
    (z : MonoidAlgebra F G) =
      ∑ C : ConjClasses G, (TauCeti.centerToConjClasses z C) • TauCeti.classSum F C := by
  simpa [map_sum, map_smul, TauCeti.classSumBasis_repr_apply, TauCeti.classSumBasis_apply,
    TauCeti.classSumCenter_coe] using congrArg
      (Subalgebra.center F (MonoidAlgebra F G)).val.toLinearMap
      ((TauCeti.classSumBasis (k := F) (G := G)).sum_repr z).symm

private lemma ker_centerRestrictionLinearMap_eq {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    LinearMap.ker (centerRestrictionLinearMap F G) =
      (TauCeti.commutatorSubmodule F (MonoidAlgebra F G)).comap
        (Subalgebra.center F (MonoidAlgebra F G)).val.toLinearMap := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (ConjClasses G)
  ext z; rw [LinearMap.mem_ker, Submodule.mem_comap]
  change (centerRestrictionLinearMap F G z = 0) ↔
    z.1 ∈ TauCeti.commutatorSubmodule F (MonoidAlgebra F G)
  rw [MonoidAlgebra.mem_commutatorSubmodule_iff_classTraceLinearMap_eq_zero]
  have htr : ∀ C : ConjClasses G, MonoidAlgebra.classTraceLinearMap F G z.1 C =
      TauCeti.centerToConjClasses z C * (Nat.card C.carrier : F) := fun C₀ ↦ by
    conv_lhs => rw [center_eq_sum_classSum z]
    simp [map_sum, map_smul, classTrace_classSum_eq, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finsupp.ext_iff, funext_iff]; simp only [Finsupp.zero_apply, Pi.zero_apply, htr]
  refine ⟨fun h0 C ↦ ?_, fun h0 ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
    by_cases hg : g ∈ Subgroup.center G
    · rw [TauCeti.centerToConjClasses_mk,
        show z.1.coeff g = centerRestrictionLinearMap F G z ⟨g, hg⟩ from rfl, h0 ⟨g, hg⟩, zero_mul]
    · have horb : (ConjClasses.mk g).carrier = MulAction.orbit (ConjAct G) g := by
        ext y; rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
          isConj_iff, MulAction.mem_orbit_iff]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨ConjAct.ofConjAct x, hx⟩⟩
      obtain ⟨r, hr⟩ := (hG.of_equiv ConjAct.toConjAct).card_orbit g
      have hr0 : r ≠ 0 := fun hr0 ↦ hg (Subgroup.mem_center_iff.mpr fun x ↦ by
        rw [hr0, pow_zero] at hr
        have : Subsingleton ↥(MulAction.orbit (ConjAct G) g) :=
          Finite.card_le_one_iff_subsingleton.mp (by omega)
        exact mul_inv_eq_iff_eq_mul.mp (by
          simpa [ConjAct.smul_def] using congrArg Subtype.val
            (Subsingleton.elim (⟨ConjAct.toConjAct x • g, MulAction.mem_orbit _ _⟩ :
              ↥(MulAction.orbit (ConjAct G) g)) ⟨g, MulAction.mem_orbit_self g⟩)))
      rw [horb, hr, (CharP.cast_eq_zero_iff F p _).mpr (dvd_pow_self p hr0), mul_zero]
  · have hsub : (ConjClasses.mk g).carrier = {g} := by
      ext y; rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, Subgroup.mem_center_iff.mp hg x, mul_inv_cancel_right],
        fun hy ↦ ⟨1, by simp [hy]⟩⟩
    have hspec := h0 (ConjClasses.mk g)
    rwa [hsub, Nat.card_unique, Nat.cast_one, mul_one, TauCeti.centerToConjClasses_mk] at hspec

private lemma finrank_center_quotient_commutator {F G : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Finite G] (hG : IsPGroup p G) :
    Module.finrank F (Subalgebra.center F (MonoidAlgebra F G) ⧸
      (TauCeti.commutatorSubmodule F (MonoidAlgebra F G)).comap
        (Subalgebra.center F (MonoidAlgebra F G)).val.toLinearMap) =
      Nat.card ↥(Subgroup.center G) := by
  let _ := Fintype.ofFinite ↥(Subgroup.center G)
  rw [LinearEquiv.finrank_eq ((Submodule.quotEquivOfEq _ _
      (ker_centerRestrictionLinearMap_eq hG).symm).trans
    ((centerRestrictionLinearMap F G).quotKerEquivOfSurjective
      (centerRestrictionLinearMap_surjective F G))), Module.finrank_pi, Fintype.card_eq_nat_card]

/-- **Ward–Sehgal center cardinality invariance**: modular group-algebra isomorphisms of finite
$p$-groups preserve $|Z(G)| = |Z(H)|$. -/
theorem natCard_center_eq_of_algEquiv {F G H : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    [Group G] [Group H] [Finite G] [Finite H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Nat.card ↥(Subgroup.center G) = Nat.card ↥(Subgroup.center H) := by
  let eC := centerLinearEquivOfAlgEquiv e
  have hmapK : ((TauCeti.commutatorSubmodule F (MonoidAlgebra F G)).comap
        (Subalgebra.center F (MonoidAlgebra F G)).val.toLinearMap).map eC.toLinearMap =
      (TauCeti.commutatorSubmodule F (MonoidAlgebra F H)).comap
        (Subalgebra.center F (MonoidAlgebra F H)).val.toLinearMap := by
    ext w; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨_, hz, hw⟩ ↦ hw ▸ TauCeti.map_mem_commutatorSubmodule e hz,
      fun hw ↦ ⟨eC.symm w, TauCeti.map_mem_commutatorSubmodule e.symm hw, eC.apply_symm_apply w⟩⟩
  rw [← finrank_center_quotient_commutator (F := F) hG,
    ← finrank_center_quotient_commutator (F := F) hH]
  exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ eC hmapK)

private lemma finset_sum_pow_char_of_commute {A ι : Type*} [Ring A] {p : ℕ} [Fact p.Prime]
    [CharP A p] (s : Finset ι) (f : ι → A)
    (hc : (s : Set ι).Pairwise fun i j ↦ Commute (f i) (f j)) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih =>
    have hcomm : Commute (f a) (∑ b ∈ s, f b) :=
      Commute.sum_right s _ _ fun b hb ↦ hc (by simp) (by simp [hb]) (by rintro rfl; exact ha hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_of_commute p hcomm,
      ih (hc.mono (by simp))]

/-- Characteristic of a group algebra $R[G]$ over a characteristic-$p$ ring $R$. -/
theorem charP_monoidAlgebra {R G : Type*} [CommRing R] {p : ℕ} [CharP R p] [Group G] :
    CharP (MonoidAlgebra R G) p := ⟨fun n ↦ by
  rw [← map_natCast (algebraMap R (MonoidAlgebra R G)), ← CharP.cast_eq_zero_iff R p n]
  exact ⟨fun h ↦ by
      simpa [MonoidAlgebra.algebraMap_def] using congrArg (fun x : MonoidAlgebra R G ↦ x.coeff 1) h,
    fun h ↦ by rw [h, map_zero]⟩⟩

/-- **Sehgal's class-sum $p$-th power formula for commuting classes**: in characteristic $p$, if
elements of $C$ commute pairwise, then $(\widehat{C})^p = \sum_{x \in C} x^p$. -/
theorem classSum_pow_charP {F G : Type*} [CommRing F] {p : ℕ} [CharP F p] [Fact p.Prime]
    [Group G] [Fintype G] [DecidableEq G] (C : ConjClasses G) (hcomm : C.carrier.Pairwise Commute) :
    (TauCeti.classSum F C) ^ p = ∑ x : C.carrier, MonoidAlgebra.single ((x : G) ^ p) (1 : F) := by
  have : CharP (MonoidAlgebra F G) p := charP_monoidAlgebra
  rw [TauCeti.classSum_eq_sum]
  have hp : ((Finset.univ : Finset C.carrier) : Set C.carrier).Pairwise fun i j ↦
      Commute (MonoidAlgebra.of F G (i : G)) (MonoidAlgebra.of F G (j : G)) :=
    fun i _ j _ hij ↦ by
      change MonoidAlgebra.single (i : G) (1 : F) * MonoidAlgebra.single (j : G) 1 =
        MonoidAlgebra.single (j : G) 1 * MonoidAlgebra.single (i : G) 1
      simp [MonoidAlgebra.single_mul_single, show (i : G) * (j : G) = (j : G) * (i : G) from
        hcomm i.2 j.2 (Subtype.coe_ne_coe.mpr hij)]
  rw [finset_sum_pow_char_of_commute Finset.univ _ hp]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← map_pow, MonoidAlgebra.of_apply]

private lemma sum_single_pow_eq_pi {R G ι : Type*} [CommSemiring R] [Group G] [Fintype ι]
    (f : ι → G) (n : ℕ) :
    (∑ i : ι, MonoidAlgebra.single (f i) (1 : R)) ^ n =
      ∑ t : Fin n → ι, MonoidAlgebra.single ((List.ofFn fun j : Fin n ↦ f (t j)).prod) (1 : R) := by
  induction n with
  | zero => simp [Finset.univ_unique, MonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) ↦ ι) _ _ fun ⟨a, t⟩ ↦ ?_
    simp [Fin.consEquiv, List.ofFn_succ]

private lemma list_prod_conj {G : Type*} [Group G] (u : G) :
    ∀ l : List G, (l.map fun x ↦ u * x * u⁻¹).prod = u * l.prod * u⁻¹
  | [] => by simp
  | a :: t => by rw [List.map_cons, List.prod_cons, list_prod_conj u t, List.prod_cons]; group

/-- **Sehgal's centralizer theorem**: in a finite $p$-group $G$ over a characteristic-$p$ ring $F$,
if $((\widehat{C_y})^p)_{y^p} \ne 0$, then $C_G(y) = C_G(y^p)$ and
$[G : C_G(y)] = [G : C_G(y^p)]$. -/
theorem centralizer_eq_centralizer_pow_of_classSum_pow_coeff_ne_zero {F G : Type*} [CommRing F]
    {p : ℕ} [CharP F p] [Fact p.Prime] [Group G] [Fintype G] [DecidableEq G] (hG : IsPGroup p G)
    {y : G} (hne : ((TauCeti.classSum F (ConjClasses.mk y)) ^ p).coeff (y ^ p) ≠ 0) :
    Subgroup.centralizer ({y} : Set G) = Subgroup.centralizer ({y ^ p} : Set G) ∧
      (Subgroup.centralizer ({y} : Set G)).index =
        (Subgroup.centralizer ({y ^ p} : Set G)).index := by
  classical
  let C := ConjClasses.mk y; let P : Subgroup G := Subgroup.centralizer ({y ^ p} : Set G)
  let S := { t : Fin p → C.carrier // (List.ofFn fun j : Fin p ↦ (t j : G)).prod = y ^ p }
  have hcoeff : ((TauCeti.classSum F C) ^ p).coeff (y ^ p) = (Nat.card S : F) := by
    rw [TauCeti.classSum_eq_sum]; simp only [MonoidAlgebra.of_apply]
    rw [sum_single_pow_eq_pi (fun x : C.carrier ↦ (x : G)) p, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hndvd : ¬ p ∣ Nat.card S := fun hdvd ↦
    hne (hcoeff.trans ((CharP.cast_eq_zero_iff F p _).mpr hdvd))
  let smulP : ↥P → S → S := fun z t ↦ ⟨fun j ↦ TauCeti.conjugateCarrierEquiv z.1 C (t.1 j), by
    have heq : (List.ofFn fun j : Fin p ↦ (TauCeti.conjugateCarrierEquiv z.1 C (t.1 j) : G)) =
        (List.ofFn fun j : Fin p ↦ (t.1 j : G)).map (fun x ↦ z.1 * x * z.1⁻¹) := by
      ext j; simp [TauCeti.conjugateCarrierEquiv_apply]
    rw [heq, list_prod_conj, t.2, Subgroup.mem_centralizer_singleton_iff.mp z.2,
      mul_inv_cancel_right]⟩
  let _ : MulAction ↥P S :=
    { smul := smulP
      one_smul := fun _ ↦ by
        ext j; dsimp [HSMul.hSMul, smulP]; simp [TauCeti.conjugateCarrierEquiv_apply]
      mul_smul := fun _ _ _ ↦ by
        ext j; dsimp [HSMul.hSMul, smulP]; simp [TauCeti.conjugateCarrierEquiv_apply, mul_assoc] }
  have hmod := (hG.to_subgroup P).card_modEq_card_fixedPoints S
  obtain ⟨⟨t, ht_fix⟩⟩ := (Nat.card_pos_iff.mp
    (Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.modEq_zero_iff_dvd.mp (h0 ▸ hmod)))).1
  let j0 : Fin p := ⟨0, (Fact.out : p.Prime).pos⟩; let x : G := (t.1 j0 : G)
  have hPx : P ≤ Subgroup.centralizer ({x} : Set G) := fun z hz ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp
      ((TauCeti.conjugateCarrierEquiv_apply z C (t.1 j0)).symm.trans
        (congrArg (fun u : S ↦ (u.1 j0 : G)) (ht_fix (⟨z, hz⟩ : ↥P)))))
  have hx_conj : IsConj y x := by
    have hmem : x ∈ C.carrier := (t.1 j0).2
    rwa [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm] at hmem
  obtain ⟨u, hu⟩ := isConj_iff.mp hx_conj; rw [← hu] at hPx
  have hle_pow : Subgroup.centralizer ({y} : Set G) ≤ P := fun g hg ↦
    Subgroup.mem_centralizer_singleton_iff.mpr
      (Commute.pow_right (Subgroup.mem_centralizer_singleton_iff.mp hg) p)
  have hcard_ge : Nat.card ↥(Subgroup.centralizer ({y} : Set G)) ≥ Nat.card ↥P := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.centralizer ({y} : Set G))
      (MulAut.conj u).toMonoidHom (MulAut.conj u).injective).toEquiv]
    refine (Subgroup.card_le_of_le hPx).trans (Subgroup.card_le_of_le fun g hg ↦ ?_)
    refine ⟨u⁻¹ * g * u, ?_, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
    change u⁻¹ * g * u ∈ Subgroup.centralizer ({y} : Set G)
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    calc (u⁻¹ * g * u) * y = u⁻¹ * (g * (u * y * u⁻¹)) * u := by group
      _ = u⁻¹ * ((u * y * u⁻¹) * g) * u := by rw [hg]
      _ = y * (u⁻¹ * g * u) := by group
  have heq : Subgroup.centralizer ({y} : Set G) = P := Subgroup.eq_of_le_of_card_ge hle_pow hcard_ge
  exact ⟨heq, congrArg Subgroup.index heq⟩

/-- Corollary of Sehgal's centralizer theorem when $(\widehat{C_y})^p = \widehat{C_{y^p}}$. -/
theorem centralizer_eq_centralizer_pow_of_classSum_pow_eq {F G : Type*} [CommRing F] [Nontrivial F]
    {p : ℕ} [CharP F p] [Fact p.Prime] [Group G] [Fintype G] [DecidableEq G] (hG : IsPGroup p G)
    {y : G} (heq : (TauCeti.classSum F (ConjClasses.mk y)) ^ p =
      TauCeti.classSum F (ConjClasses.mk (y ^ p))) :
    Subgroup.centralizer ({y} : Set G) = Subgroup.centralizer ({y ^ p} : Set G) ∧
      (Subgroup.centralizer ({y} : Set G)).index =
        (Subgroup.centralizer ({y ^ p} : Set G)).index :=
  centralizer_eq_centralizer_pow_of_classSum_pow_coeff_ne_zero (F := F) hG
    (by rw [heq, TauCeti.classSum_coeff]; simp)

/-- The Parmenter–Polcino Milies $p$-th power central subspace $K_0^{(p)}(F[G])$. -/
def centralPthPowerSubspace (p : ℕ) (F : Type*) [CommRing F] (G : Type*) [Group G] :
    Submodule F (MonoidAlgebra F G) :=
  Submodule.span F
    (Set.range fun z : Subalgebra.center F (MonoidAlgebra F G) ↦ (z : MonoidAlgebra F G) ^ p)

/-- Unfolding equation for `centralPthPowerSubspace`. -/
theorem centralPthPowerSubspace_def (p : ℕ) (F : Type*) [CommRing F] (G : Type*) [Group G] :
    centralPthPowerSubspace p F G =
      Submodule.span F (Set.range fun z : Subalgebra.center F (MonoidAlgebra F G) ↦
        (z : MonoidAlgebra F G) ^ p) := by rfl

/-- Over a characteristic-$p$ field $F$, `centralPthPowerSubspace p F G` is spanned by
$\{(\widehat{C})^p \mid C \in \mathrm{Cl}(G)\}$. -/
theorem centralPthPowerSubspace_eq_span_classSum_pow {F G : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] [Group G] [Fintype G] [DecidableEq G] :
    centralPthPowerSubspace p F G =
      Submodule.span F (Set.range fun C : ConjClasses G ↦ (TauCeti.classSum F C) ^ p) := by
  let _ := Fintype.ofFinite (ConjClasses G); rw [centralPthPowerSubspace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨z, rfl⟩; dsimp only
    have : CharP (MonoidAlgebra F G) p := charP_monoidAlgebra
    have hcomm : ((Finset.univ : Finset (ConjClasses G)) : Set (ConjClasses G)).Pairwise
        fun C₁ C₂ ↦ Commute ((TauCeti.centerToConjClasses z C₁) • TauCeti.classSum F C₁)
          ((TauCeti.centerToConjClasses z C₂) • TauCeti.classSum F C₂) :=
      fun _ _ C₂ _ _ ↦ Subalgebra.mem_center_iff.mp
        (Subalgebra.smul_mem _ (TauCeti.classSum_mem_center F C₂) _) _
    rw [SetLike.mem_coe, center_eq_sum_classSum z,
      finset_sum_pow_char_of_commute Finset.univ _ hcomm]
    exact sum_mem fun C _ ↦ by
      rw [smul_pow]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  · rintro _ ⟨C, rfl⟩
    exact Submodule.subset_span ⟨⟨TauCeti.classSum F C, TauCeti.classSum_mem_center F C⟩, rfl⟩

/-- Any $F$-algebra isomorphism $F[G] \simeq_F F[H]$ maps `centralPthPowerSubspace p F G` onto
`centralPthPowerSubspace p F H`. -/
theorem map_centralPthPowerSubspace_of_algEquiv {p : ℕ} {F G H : Type*} [CommRing F]
    [Group G] [Group H] (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    (centralPthPowerSubspace p F G).map e.toLinearMap = centralPthPowerSubspace p F H := by
  rw [centralPthPowerSubspace_def, centralPthPowerSubspace_def, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_range, AlgEquiv.toLinearMap_apply]
  exact ⟨fun ⟨_, ⟨z, hz⟩, hy⟩ ↦ ⟨⟨e z.1, map_mem_center_of_algEquiv e z.2⟩,
      by rw [← hy, ← hz, map_pow]⟩,
    fun ⟨w, hw⟩ ↦ ⟨(e.symm w.1) ^ p, ⟨⟨e.symm w.1, map_mem_center_of_algEquiv e.symm w.2⟩, rfl⟩,
      by simp [← hw]⟩⟩

/-- **Parmenter–Polcino Milies invariance**: $F[G] \simeq_F F[H]$ preserves
$\dim_F K_0^{(p)}(F[G])$. -/
theorem finrank_centralPthPowerSubspace_eq_of_algEquiv {p : ℕ} {F G H : Type*} [Field F]
    [Group G] [Group H] (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) :
    Module.finrank F ↥(centralPthPowerSubspace p F G) =
      Module.finrank F ↥(centralPthPowerSubspace p F H) := by
  rw [← map_centralPthPowerSubspace_of_algEquiv (p := p) e]
  exact (e.toLinearEquiv.submoduleMap (centralPthPowerSubspace p F G)).finrank_eq

end ModularInvariants

end Papers.arxiv_2406_01810

end
