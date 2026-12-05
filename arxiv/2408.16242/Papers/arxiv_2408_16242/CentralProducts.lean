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
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2408_16242.CentralQuotient

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.Conj

/-!
# Central Products and Harada's Number (Section 4.5)

Formalization of Section 4.5 of Toshiyuki Abe, *Harada's conjecture II and Gramian determinants*
(`arXiv:2408.16242v1`): central products along isomorphic prime-order central subgroups,
factorization of $\gamma_\phi$, $c_\phi$, $\mu_\phi$, $\mu$, and Harada's number $h$
(Theorem 4.7, `(CP003)`), Remark 4.7.1, Example 4.8, and Corollary 4.9, together with an explicit
finite counterexample (`exists_prime_center_le_commutator_orbitIndexCard_eq_zero`) to the converse
claim $H \le [G, G] \implies I(G : H)_H \ne \emptyset$ in the source proof of Corollary 4.9.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix commutatorElement
open Group (CentralProduct)

universe u v

/-! ### 1. Amalgamated central subgroup and quotient isomorphism -/

section CentralProductQuotient

variable {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
  (hH₁ : H₁ ≤ Subgroup.center G₁) (hH₂ : H₂ ≤ Subgroup.center G₂) (θ : H₁ ≃* H₂)

/-- The amalgamated central subgroup `Z := ι₁(H₁) = ι₂(H₂)` inside `CentralProduct`. -/
def centralProductCenter : Subgroup (CentralProduct hH₁ hH₂ θ) :=
  H₁.map (CentralProduct.inl hH₁ hH₂ θ)
theorem centralProductCenter_def :
    centralProductCenter hH₁ hH₂ θ = H₁.map (CentralProduct.inl hH₁ hH₂ θ) := (rfl)
@[simp] theorem mem_centralProductCenter_iff {g : CentralProduct hH₁ hH₂ θ} :
    g ∈ centralProductCenter hH₁ hH₂ θ ↔ ∃ h₁ ∈ H₁, CentralProduct.inl hH₁ hH₂ θ h₁ = g :=
  Subgroup.mem_map
private theorem mkHom_eq_inl_mul_inr (g₁ : G₁) (g₂ : G₂) :
    CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂) =
      CentralProduct.inl hH₁ hH₂ θ g₁ * CentralProduct.inr hH₁ hH₂ θ g₂ := by
  rw [CentralProduct.inl_apply, CentralProduct.inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one,
    one_mul]

/-- The amalgamated central subgroup also equals `ι₂(H₂)`. -/
theorem centralProductCenter_eq_map_inr :
    centralProductCenter hH₁ hH₂ θ = H₂.map (CentralProduct.inr hH₁ hH₂ θ) := by
  ext g; rw [mem_centralProductCenter_iff, Subgroup.mem_map]
  refine ⟨fun ⟨h₁, hh₁, h⟩ ↦ ⟨(θ ⟨h₁, hh₁⟩ : G₂), (θ ⟨h₁, hh₁⟩).2,
      (CentralProduct.inl_coe_eq_inr_theta hH₁ hH₂ θ ⟨h₁, hh₁⟩).symm.trans h⟩,
    fun ⟨h₂, hh₂, h⟩ ↦ ⟨(θ.symm ⟨h₂, hh₂⟩ : G₁), (θ.symm ⟨h₂, hh₂⟩).2, ?_⟩⟩
  rw [← h]; simpa [MulEquiv.apply_symm_apply] using
    CentralProduct.inl_coe_eq_inr_theta hH₁ hH₂ θ (θ.symm ⟨h₂, hh₂⟩)

/-- The amalgamated subgroup `Z = ι₁(H₁)` lies in the center of `CentralProduct`. -/
theorem centralProduct_centerSubgroup_le_center :
    centralProductCenter hH₁ hH₂ θ ≤ Subgroup.center (CentralProduct hH₁ hH₂ θ) := by
  rintro _ ⟨h₁, hh₁, rfl⟩; rw [Subgroup.mem_center_iff]; intro x
  obtain ⟨⟨g₁, g₂⟩, rfl⟩ := CentralProduct.mkHom_surjective hH₁ hH₂ θ x
  rw [mkHom_eq_inl_mul_inr, mul_assoc, (CentralProduct.commute_inl_inr hH₁ hH₂ θ h₁ g₂).symm.eq,
    ← mul_assoc, ← map_mul, Subgroup.mem_center_iff.mp (hH₁ hh₁) g₁, map_mul, mul_assoc]
scoped instance centralProductCenter_normal : (centralProductCenter hH₁ hH₂ θ).Normal :=
  Subgroup.normal_of_le_center (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ)
/-- Cardinality of the amalgamated central subgroup equals `|H₁|`. -/
theorem natCard_centralProductCenter :
    Nat.card (centralProductCenter hH₁ hH₂ θ) = Nat.card H₁ :=
  Nat.card_congr (Subgroup.equivMapOfInjective H₁ (CentralProduct.inl hH₁ hH₂ θ)
    (CentralProduct.inl_injective hH₁ hH₂ θ)).toEquiv.symm
/-- Cardinality identity `|G| · |H₁| = |G₁| · |G₂|` for a central product. -/
theorem natCard_centralProduct :
    Nat.card (CentralProduct hH₁ hH₂ θ) * Nat.card H₁ = Nat.card G₁ * Nat.card G₂ :=
  CentralProduct.natCard_centralProduct_mul_natCard hH₁ hH₂ θ

private def centralProductQuotProj [H₁.Normal] [H₂.Normal] :
    CentralProduct hH₁ hH₂ θ →* (G₁ ⧸ H₁) × (G₂ ⧸ H₂) :=
  QuotientGroup.lift (Subgroup.centralProductDiag hH₁ hH₂ θ)
    (MonoidHom.prodMap (QuotientGroup.mk' H₁) (QuotientGroup.mk' H₂)) fun _ hx ↦ by
      obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hx
      exact Prod.ext ((QuotientGroup.eq_one_iff (z : G₁)).mpr z.2)
        ((QuotientGroup.eq_one_iff ((θ z : G₂)⁻¹)).mpr (H₂.inv_mem (θ z).2))

private theorem centralProductQuotProj_mkHom [H₁.Normal] [H₂.Normal] (g₁ : G₁) (g₂ : G₂) :
    centralProductQuotProj hH₁ hH₂ θ (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂)) =
      (QuotientGroup.mk' H₁ g₁, QuotientGroup.mk' H₂ g₂) := by rw [CentralProduct.mkHom_def]; rfl

private theorem ker_centralProductQuotProj [H₁.Normal] [H₂.Normal] :
    (centralProductQuotProj hH₁ hH₂ θ).ker = centralProductCenter hH₁ hH₂ θ := by
  ext x; obtain ⟨⟨g₁, g₂⟩, rfl⟩ := CentralProduct.mkHom_surjective hH₁ hH₂ θ x
  rw [MonoidHom.mem_ker, centralProductQuotProj_mkHom, Prod.ext_iff, Prod.fst_one, Prod.snd_one,
    QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    QuotientGroup.eq_one_iff, mem_centralProductCenter_iff]
  refine ⟨fun ⟨hg₁, hg₂⟩ ↦ ⟨g₁ * (θ.symm ⟨g₂, hg₂⟩ : G₁), H₁.mul_mem hg₁ (θ.symm ⟨g₂, hg₂⟩).2, ?_⟩,
    fun ⟨h₁, hh₁, heq⟩ ↦ ?_⟩
  · rw [map_mul, mkHom_eq_inl_mul_inr]; congr 1
    simpa [MulEquiv.apply_symm_apply] using
      CentralProduct.inl_coe_eq_inr_theta hH₁ hH₂ θ (θ.symm ⟨g₂, hg₂⟩)
  · have hker : (h₁ * g₁⁻¹, g₂⁻¹) ∈ Subgroup.centralProductDiag hH₁ hH₂ θ := by
      rw [← CentralProduct.ker_mkHom hH₁ hH₂ θ, MonoidHom.mem_ker,
        show CentralProduct.mkHom hH₁ hH₂ θ (h₁ * g₁⁻¹, g₂⁻¹) =
          CentralProduct.inl hH₁ hH₂ θ h₁ * (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂))⁻¹ by
            rw [CentralProduct.inl_apply, ← map_inv, ← map_mul]; simp, heq, mul_inv_cancel]
    obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hker
    obtain ⟨hz1, hz2⟩ := Prod.mk.inj hz
    exact ⟨(show g₁ = (z : G₁)⁻¹ * h₁ by rw [hz1]; group) ▸ H₁.mul_mem (H₁.inv_mem z.2) hh₁,
      (inv_injective hz2.symm) ▸ (θ z).2⟩

/-- Canonical quotient isomorphism `G ⧸ Z ≃* (G₁ ⧸ H₁) × (G₂ ⧸ H₂)`. -/
noncomputable def centralProduct_quotCenterMulEquiv [H₁.Normal] [H₂.Normal] :
    CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ ≃* (G₁ ⧸ H₁) × (G₂ ⧸ H₂) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_centralProductQuotProj hH₁ hH₂ θ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (centralProductQuotProj hH₁ hH₂ θ) fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective H₁ q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective H₂ q₂
      exact ⟨CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂), centralProductQuotProj_mkHom _ _ _ g₁ g₂⟩)

/-- Evaluation of `centralProduct_quotCenterMulEquiv` on images of pairs `(g₁, g₂)`. -/
theorem centralProduct_quotCenterMulEquiv_mkHom [H₁.Normal] [H₂.Normal] (g₁ : G₁) (g₂ : G₂) :
    centralProduct_quotCenterMulEquiv hH₁ hH₂ θ (QuotientGroup.mk' (centralProductCenter hH₁ hH₂ θ)
        (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂))) =
      (QuotientGroup.mk' H₁ g₁, QuotientGroup.mk' H₂ g₂) :=
  centralProductQuotProj_mkHom hH₁ hH₂ θ g₁ g₂

theorem centralProduct_quotCenterMulEquiv_symm_mk [H₁.Normal] [H₂.Normal] (g₁ : G₁) (g₂ : G₂) :
    (centralProduct_quotCenterMulEquiv hH₁ hH₂ θ).symm
        (QuotientGroup.mk' H₁ g₁, QuotientGroup.mk' H₂ g₂) =
      QuotientGroup.mk' (centralProductCenter hH₁ hH₂ θ)
        (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂)) :=
  (centralProduct_quotCenterMulEquiv hH₁ hH₂ θ).injective <| by
    rw [MulEquiv.apply_symm_apply, centralProduct_quotCenterMulEquiv_mkHom]

private noncomputable def centralProductQuotClassEquiv [H₁.Normal] [H₂.Normal] :
    ConjClasses (G₁ ⧸ H₁) × ConjClasses (G₂ ⧸ H₂) ≃
      ConjClasses (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ) :=
  (prodClassEquiv (G₁ ⧸ H₁) (G₂ ⧸ H₂)).trans
    (centralProduct_quotCenterMulEquiv hH₁ hH₂ θ).symm.conjClassesEquiv

private theorem centralProductQuotClassEquiv_apply [H₁.Normal] [H₂.Normal]
    (q₁ : ConjClasses (G₁ ⧸ H₁)) (q₂ : ConjClasses (G₂ ⧸ H₂)) :
    centralProductQuotClassEquiv hH₁ hH₂ θ (q₁, q₂) =
      (centralProduct_quotCenterMulEquiv hH₁ hH₂ θ).symm.conjClassesEquiv (prodClass q₁ q₂) := by
  dsimp only [centralProductQuotClassEquiv]; rw [Equiv.trans_apply, prodClassEquiv_apply]

/-! ### 2. Orbit stabilizers, prime-order orbit counts, and class/centralizer sizes -/

/-- Product of conjugacy classes `C₁ : ConjClasses G₁` and `C₂ : ConjClasses G₂` inside
`CentralProduct hH₁ hH₂ θ`. -/
def centralProductClass (C₁ : ConjClasses G₁) (C₂ : ConjClasses G₂) :
    ConjClasses (CentralProduct hH₁ hH₂ θ) :=
  Quotient.liftOn₂ C₁ C₂
    (fun g₁ g₂ ↦ ConjClasses.mk (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂)))
    fun _ _ _ _ hg₁ hg₂ ↦ by
      obtain ⟨u₁, hu₁⟩ := isConj_iff.mp hg₁; obtain ⟨u₂, hu₂⟩ := isConj_iff.mp hg₂
      refine ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr
        ⟨CentralProduct.mkHom hH₁ hH₂ θ (u₁, u₂), ?_⟩)
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg (CentralProduct.mkHom hH₁ hH₂ θ) (Prod.ext hu₁ hu₂)

@[simp] theorem centralProductClass_mk (g₁ : G₁) (g₂ : G₂) :
    centralProductClass hH₁ hH₂ θ (ConjClasses.mk g₁) (ConjClasses.mk g₂) =
      ConjClasses.mk (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂)) := (rfl)

/-- Stabilizer `Ann_Z([ι₁(g₁) ι₂(g₂)]) = ι₁(Ann_{H₁}([g₁])) ⊔ ι₂(Ann_{H₂}([g₂]))`. -/
theorem annZ_centralProduct_mk (g₁ : G₁) (g₂ : G₂) :
    annZ (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ)
        (ConjClasses.mk (CentralProduct.mkHom hH₁ hH₂ θ (g₁, g₂))) =
      (annZ hH₁ (ConjClasses.mk g₁)).map (CentralProduct.inl hH₁ hH₂ θ) ⊔
        (annZ hH₂ (ConjClasses.mk g₂)).map (CentralProduct.inr hH₁ hH₂ θ) := by
  let π := CentralProduct.mkHom hH₁ hH₂ θ
  let ι₁ := CentralProduct.inl hH₁ hH₂ θ; let ι₂ := CentralProduct.inr hH₁ hH₂ θ
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · obtain ⟨hxZ, hxC⟩ := (mem_annZ_iff _ _).mp hx
    obtain ⟨z, hzH, rfl⟩ := (mem_centralProductCenter_iff hH₁ hH₂ θ).mp hxZ
    rw [zMulClass_mk, show ι₁ z * π (g₁, g₂) = π (z * g₁, g₂) by
      rw [CentralProduct.inl_apply, ← map_mul, Prod.mk_mul_mk, one_mul]] at hxC
    obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxC)
    obtain ⟨⟨u₁, u₂⟩, rfl⟩ := CentralProduct.mkHom_surjective hH₁ hH₂ θ u
    have hker : ((u₁ * (z * g₁) * u₁⁻¹) * g₁⁻¹, (u₂ * g₂ * u₂⁻¹) * g₂⁻¹) ∈
        Subgroup.centralProductDiag hH₁ hH₂ θ := by
      rw [← CentralProduct.ker_mkHom hH₁ hH₂ θ, MonoidHom.mem_ker,
        show π ((u₁ * (z * g₁) * u₁⁻¹) * g₁⁻¹, (u₂ * g₂ * u₂⁻¹) * g₂⁻¹) =
          (π (u₁, u₂) * π (z * g₁, g₂) * (π (u₁, u₂))⁻¹) * (π (g₁, g₂))⁻¹ by
            rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]; simp, hu, mul_inv_cancel]
    obtain ⟨w, hw⟩ := Subgroup.mem_centralProductDiag_iff.mp hker
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hw
    have ha : (w : G₁)⁻¹ * z ∈ annZ hH₁ (ConjClasses.mk g₁) :=
      (mem_annZ_iff hH₁ _).mpr ⟨H₁.mul_mem (H₁.inv_mem w.2) hzH, by
        rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]; refine isConj_iff.mpr ⟨u₁, ?_⟩
        have h1 : (w : G₁) * g₁ = u₁ * (z * g₁) * u₁⁻¹ := by rw [hw1]; group
        rw [show u₁ * ((w : G₁)⁻¹ * z * g₁) * u₁⁻¹ = u₁ * (w : G₁)⁻¹ * (z * g₁) * u₁⁻¹ by group,
          Subgroup.mem_center_iff.mp (hH₁ (H₁.inv_mem w.2)) u₁,
          show (w : G₁)⁻¹ * u₁ * (z * g₁) * u₁⁻¹ = (w : G₁)⁻¹ * (u₁ * (z * g₁) * u₁⁻¹) by group,
          ← h1]; group⟩
    have hb : (θ w : G₂) ∈ annZ hH₂ (ConjClasses.mk g₂) :=
      (mem_annZ_iff hH₂ _).mpr ⟨(θ w).2, by
        rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]; refine isConj_iff.mpr ⟨u₂, ?_⟩
        have h2 : ((θ w : G₂))⁻¹ * g₂ = u₂ * g₂ * u₂⁻¹ := by rw [hw2]; group
        rw [show u₂ * ((θ w : G₂) * g₂) * u₂⁻¹ = u₂ * (θ w : G₂) * g₂ * u₂⁻¹ by group,
          Subgroup.mem_center_iff.mp (hH₂ (θ w).2) u₂,
          show (θ w : G₂) * u₂ * g₂ * u₂⁻¹ = (θ w : G₂) * (u₂ * g₂ * u₂⁻¹) by group, ← h2]; group⟩
    rw [show ι₁ z = ι₁ ((w : G₁)⁻¹ * z) * ι₂ (θ w : G₂) by
      rw [← CentralProduct.inl_coe_eq_inr_theta hH₁ hH₂ θ w, ← map_mul,
        show (w : G₁)⁻¹ * z * (w : G₁) = z by
          rw [mul_assoc, ← Subgroup.mem_center_iff.mp (hH₁ hzH) (w : G₁)]; group]]
    exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ ha) (Subgroup.mem_map_of_mem _ hb)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨haH, haC⟩ := (mem_annZ_iff hH₁ _).mp ha; rw [zMulClass_mk] at haC
    obtain ⟨u₁, hu₁⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp haC)
    refine (mem_annZ_iff _ _).mpr ⟨Subgroup.mem_map_of_mem _ haH, ?_⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]; refine isConj_iff.mpr ⟨π (u₁, 1), ?_⟩
    change π (u₁, 1) * (ι₁ a * π (g₁, g₂)) * (π (u₁, 1))⁻¹ = π (g₁, g₂)
    rw [CentralProduct.inl_apply, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg π (Prod.ext hu₁ (by simp))
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨hbH, hbC⟩ := (mem_annZ_iff hH₂ _).mp hb; rw [zMulClass_mk] at hbC
    obtain ⟨u₂, hu₂⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hbC)
    refine (mem_annZ_iff _ _).mpr
      ⟨by rw [centralProductCenter_eq_map_inr]; exact Subgroup.mem_map_of_mem _ hbH, ?_⟩
    rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]; refine isConj_iff.mpr ⟨π (1, u₂), ?_⟩
    change π (1, u₂) * (ι₂ b * π (g₁, g₂)) * (π (1, u₂))⁻¹ = π (g₁, g₂)
    rw [CentralProduct.inr_apply, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg π (Prod.ext (by simp) hu₂)

/-- Orbit stabilizer in `G ⧸ Z` under `centralProduct_quotCenterMulEquiv.symm`. -/
theorem orbitAnnZ_centralProduct [H₁.Normal] [H₂.Normal]
    (q₁ : ConjClasses (G₁ ⧸ H₁)) (q₂ : ConjClasses (G₂ ⧸ H₂)) :
    orbitAnnZ (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ)
        ((centralProduct_quotCenterMulEquiv hH₁ hH₂ θ).symm.conjClassesEquiv (prodClass q₁ q₂)) =
      (orbitAnnZ hH₁ q₁).map (CentralProduct.inl hH₁ hH₂ θ) ⊔
        (orbitAnnZ hH₂ q₂).map (CentralProduct.inr hH₁ hH₂ θ) := by
  obtain ⟨u₁, rfl⟩ := ConjClasses.exists_rep q₁; obtain ⟨u₂, rfl⟩ := ConjClasses.exists_rep q₂
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective H₁ u₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective H₂ u₂
  rw [prodClass_mk, MulEquiv.conjClassesEquiv_mk, centralProduct_quotCenterMulEquiv_symm_mk,
    ← ConjClasses.map_mk, orbitAnnZ_map_mk, ← ConjClasses.map_mk (QuotientGroup.mk' H₁) g₁,
    ← ConjClasses.map_mk (QuotientGroup.mk' H₂) g₂, orbitAnnZ_map_mk, orbitAnnZ_map_mk]
  exact annZ_centralProduct_mk hH₁ hH₂ θ g₁ g₂

/-- Triviality of the central-product orbit stabilizer:
`Ann_Z(q) = ⊥ ↔ Ann_{H₁}(q₁) = ⊥ ∧ Ann_{H₂}(q₂) = ⊥`. -/
theorem orbitAnnZ_centralProduct_eq_bot_iff [H₁.Normal] [H₂.Normal]
    (q₁ : ConjClasses (G₁ ⧸ H₁)) (q₂ : ConjClasses (G₂ ⧸ H₂)) :
    orbitAnnZ (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ)
        ((centralProduct_quotCenterMulEquiv hH₁ hH₂ θ).symm.conjClassesEquiv (prodClass q₁ q₂)) =
        ⊥ ↔ orbitAnnZ hH₁ q₁ = ⊥ ∧ orbitAnnZ hH₂ q₂ = ⊥ := by
  rw [orbitAnnZ_centralProduct, sup_eq_bot_iff,
    Subgroup.map_eq_bot_iff_of_injective _ (CentralProduct.inl_injective hH₁ hH₂ θ),
    Subgroup.map_eq_bot_iff_of_injective _ (CentralProduct.inr_injective hH₁ hH₂ θ)]

/-- For a central subgroup of prime order `p`,
`|Conj(G / H)| = |I(G : H)_{1}| + |I(G : H)_H|`. -/
theorem natCard_conjClasses_quot_eq_add_of_prime {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] (hH : H ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hpH : Nat.card H = p) :
    Nat.card (ConjClasses (G ⧸ H)) = orbitIndexCard hH ⊥ + orbitIndexCard hH H := by
  classical
  rw [orbitIndexCard_def, orbitIndexCard_def, ← Nat.card_sum]
  refine Nat.card_congr ⟨fun q ↦ if h : orbitAnnZ hH q = ⊥ then Sum.inl ⟨q, h⟩ else Sum.inr ⟨q, by
      rcases hp.eq_one_or_self_of_dvd _
          (hpH ▸ Subgroup.card_dvd_of_le (orbitAnnZ_le hH q)) with h1 | hp'
      · exact absurd (Subgroup.eq_bot_of_card_eq _ h1) h
      · exact Subgroup.eq_of_le_of_card_ge (orbitAnnZ_le hH q) (by rw [hp', hpH])⟩,
    Sum.elim Subtype.val Subtype.val, fun q ↦ by by_cases h : orbitAnnZ hH q = ⊥ <;> simp [h], by
      rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · simp [hq]
      · have hne : H ≠ ⊥ := fun hb ↦ hp.ne_one (by rw [← hpH, hb, Subgroup.card_bot])
        simp [hq, hne]⟩

/-- Orbit-index count identity `|I(G : Z)_{1}| = |I(G₁ : H₁)_{1}| · |I(G₂ : H₂)_{1}|`. -/
theorem orbitIndexCard_centralProduct_bot [H₁.Normal] [H₂.Normal] :
    orbitIndexCard (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) ⊥ =
      orbitIndexCard hH₁ ⊥ * orbitIndexCard hH₂ ⊥ := by
  rw [orbitIndexCard_def, orbitIndexCard_def, orbitIndexCard_def, ← Nat.card_prod]
  let eC := centralProductQuotClassEquiv hH₁ hH₂ θ
  let hZ := centralProduct_centerSubgroup_le_center hH₁ hH₂ θ
  refine (Nat.card_congr
    ⟨fun (p : {q₁ // orbitAnnZ hH₁ q₁ = ⊥} × {q₂ // orbitAnnZ hH₂ q₂ = ⊥}) ↦
        ⟨eC (p.1.1, p.2.1), by rw [centralProductQuotClassEquiv_apply]; exact
          (orbitAnnZ_centralProduct_eq_bot_iff hH₁ hH₂ θ p.1.1 p.2.1).mpr ⟨p.1.2, p.2.2⟩⟩,
      fun (q : {q // orbitAnnZ hZ q = ⊥}) ↦
        have hq := (orbitAnnZ_centralProduct_eq_bot_iff hH₁ hH₂ θ
            (eC.symm q.1).1 (eC.symm q.1).2).mp <| by
          rw [← centralProductQuotClassEquiv_apply, Prod.mk.eta, eC.apply_symm_apply]; exact q.2
        (⟨(eC.symm q.1).1, hq.1⟩, ⟨(eC.symm q.1).2, hq.2⟩),
      fun ⟨⟨q₁, _⟩, ⟨q₂, _⟩⟩ ↦ by
        have h := eC.symm_apply_apply (q₁, q₂)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)),
      fun ⟨q, _⟩ ↦ Subtype.ext (eC.apply_symm_apply q)⟩).symm

/-- Prime-order formula for `|I(G : Z)_Z|` in a central product. -/
theorem orbitIndexCard_centralProduct_center [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p) :
    orbitIndexCard (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ)
        (centralProductCenter hH₁ hH₂ θ) =
      orbitIndexCard hH₁ ⊥ * orbitIndexCard hH₂ H₂ +
        orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ ⊥ +
        orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂ := by
  have hcardQ :
      Nat.card (ConjClasses (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ)) =
        Nat.card (ConjClasses (G₁ ⧸ H₁)) * Nat.card (ConjClasses (G₂ ⧸ H₂)) := by
    rw [← Nat.card_prod]; exact Nat.card_congr (centralProductQuotClassEquiv hH₁ hH₂ θ).symm
  rw [natCard_conjClasses_quot_eq_add_of_prime
      (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) hp
      ((natCard_centralProductCenter hH₁ hH₂ θ).trans hp1),
    natCard_conjClasses_quot_eq_add_of_prime hH₁ hp hp1,
    natCard_conjClasses_quot_eq_add_of_prime hH₂ hp ((Nat.card_congr θ.toEquiv.symm).trans hp1),
    orbitIndexCard_centralProduct_bot hH₁ hH₂ θ] at hcardQ
  linarith

private noncomputable def centralProductClassCarrierEquiv {g₁ : G₁} {g₂ : G₂}
    (h1 : annZ hH₁ (ConjClasses.mk g₁) = ⊥) :
    (ConjClasses.mk g₁).carrier × (ConjClasses.mk g₂).carrier ≃
      (ConjClasses.mk
        (CentralProduct.inl hH₁ hH₂ θ g₁ * CentralProduct.inr hH₁ hH₂ θ g₂)).carrier :=
  let π := CentralProduct.mkHom hH₁ hH₂ θ
  let ι₁ := CentralProduct.inl hH₁ hH₂ θ; let ι₂ := CentralProduct.inr hH₁ hH₂ θ
  Equiv.ofBijective
    (fun p ↦ ⟨ι₁ p.1.1 * ι₂ p.2.1, by
      obtain ⟨u₁, hu₁⟩ := isConj_iff.mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp p.1.2))
      obtain ⟨u₂, hu₂⟩ := isConj_iff.mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp p.2.2))
      rw [ConjClasses.mem_carrier_iff_mk_eq, ← mkHom_eq_inl_mul_inr, ← mkHom_eq_inl_mul_inr,
        ConjClasses.mk_eq_mk_iff_isConj]; refine isConj_iff.mpr ⟨π (u₁, u₂), ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg π (Prod.ext hu₁ hu₂)⟩)
    ⟨fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ heq ↦ by
      have hval : π (x₁, x₂) = π (y₁, y₂) := by
        rw [mkHom_eq_inl_mul_inr, mkHom_eq_inl_mul_inr]; exact congrArg Subtype.val heq
      have hker : (x₁ * y₁⁻¹, x₂ * y₂⁻¹) ∈ Subgroup.centralProductDiag hH₁ hH₂ θ := by
        rw [← CentralProduct.ker_mkHom hH₁ hH₂ θ, MonoidHom.mem_ker]
        change π ((x₁, x₂) * (y₁, y₂)⁻¹) = 1; rw [map_mul, map_inv, hval, mul_inv_cancel]
      obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hker
      obtain ⟨hz1, hz2⟩ := Prod.mk.inj hz
      have hxz : (z : G₁) * y₁ = x₁ := by rw [hz1]; group
      have hz_ann : (z : G₁) ∈ annZ hH₁ (ConjClasses.mk g₁) := (mem_annZ_iff hH₁ _).mpr ⟨z.2, by
        rw [← ConjClasses.mem_carrier_iff_mk_eq.mp hy₁, zMulClass_mk, hxz,
          ConjClasses.mem_carrier_iff_mk_eq.mp hx₁, ← ConjClasses.mem_carrier_iff_mk_eq.mp hy₁]⟩
      rw [h1, Subgroup.mem_bot] at hz_ann
      rw [show z = 1 from Subtype.ext hz_ann, map_one, OneMemClass.coe_one, inv_one] at hz2
      have hxy1 : x₁ = y₁ := by rw [← hxz, hz_ann, one_mul]
      exact Prod.ext (Subtype.ext hxy1) (Subtype.ext (mul_inv_eq_one.mp hz2.symm)),
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨u, hu⟩ := isConj_iff.mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
      obtain ⟨⟨u₁, u₂⟩, rfl⟩ := CentralProduct.mkHom_surjective hH₁ hH₂ θ u
      refine ⟨(⟨u₁ * g₁ * u₁⁻¹, ConjClasses.mem_carrier_iff_mk_eq.mpr
          (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u₁, rfl⟩).symm)⟩,
        ⟨u₂ * g₂ * u₂⁻¹, ConjClasses.mem_carrier_iff_mk_eq.mpr
          (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u₂, rfl⟩).symm)⟩), Subtype.ext ?_⟩
      change ι₁ (u₁ * g₁ * u₁⁻¹) * ι₂ (u₂ * g₂ * u₂⁻¹) = y
      rw [← mkHom_eq_inl_mul_inr, ← hu, ← mkHom_eq_inl_mul_inr, ← map_inv, ← map_mul, ← map_mul]
      rfl⟩

/-- Conjugacy-class size formula: for `Ann_{H₁}([g₁]) = ⊥`,
`|(ι₁(g₁) ι₂(g₂))^G| = |g₁^{G₁}| · |g₂^{G₂}|`. -/
theorem natCard_conjClass_centralProduct_mul {g₁ : G₁} {g₂ : G₂}
    (h1 : annZ hH₁ (ConjClasses.mk g₁) = ⊥) :
    Nat.card (ConjClasses.mk
        (CentralProduct.inl hH₁ hH₂ θ g₁ * CentralProduct.inr hH₁ hH₂ θ g₂)).carrier =
      Nat.card (ConjClasses.mk g₁).carrier * Nat.card (ConjClasses.mk g₂).carrier := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (centralProductClassCarrierEquiv hH₁ hH₂ θ h1)).symm

private theorem card_centralizer_mul_conjClass {A : Type*} [Group A] (a : A) :
    Nat.card (Subgroup.centralizer ({a} : Set A)) * Nat.card (ConjClasses.mk a).carrier =
      Nat.card A := by
  rw [mul_comm, ConjClasses.card_carrier_mk a]; exact Subgroup.index_mul_card _

/-- Centralizer order formula: `|C_G(ι₁(g₁) ι₂(g₂))| · |H₁| = |C_{G₁}(g₁)| · |C_{G₂}(g₂)|`. -/
theorem natCard_centralizer_centralProduct_mul [Finite G₁] [Finite G₂] {g₁ : G₁} {g₂ : G₂}
    (h1 : annZ hH₁ (ConjClasses.mk g₁) = ⊥) :
    Nat.card (Subgroup.centralizer
        ({CentralProduct.inl hH₁ hH₂ θ g₁ * CentralProduct.inr hH₁ hH₂ θ g₂} :
          Set (CentralProduct hH₁ hH₂ θ))) * Nat.card H₁ =
      Nat.card (Subgroup.centralizer ({g₁} : Set G₁)) *
        Nat.card (Subgroup.centralizer ({g₂} : Set G₂)) := by
  set x := CentralProduct.inl hH₁ hH₂ θ g₁ * CentralProduct.inr hH₁ hH₂ θ g₂
  have _ : Nonempty (ConjClasses.mk x).carrier :=
    ⟨⟨x, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (ConjClasses.mk x).carrier))
  calc _ = (Nat.card (Subgroup.centralizer ({x} : Set _)) *
            Nat.card (ConjClasses.mk x).carrier) * Nat.card H₁ := by ring
    _ = (Nat.card (Subgroup.centralizer ({g₁} : Set G₁)) * Nat.card (ConjClasses.mk g₁).carrier) *
          (Nat.card (Subgroup.centralizer ({g₂} : Set G₂)) *
            Nat.card (ConjClasses.mk g₂).carrier) := by
        rw [card_centralizer_mul_conjClass x, natCard_centralProduct hH₁ hH₂ θ,
          card_centralizer_mul_conjClass g₁, card_centralizer_mul_conjClass g₂]
    _ = _ := by dsimp only [x]; rw [natCard_conjClass_centralProduct_mul hH₁ hH₂ θ h1]; ring

/-! ### 3. Commuting center embeddings and faithful character factorization -/

/-- Canonical isomorphism `H₁ ≃* Z` induced by `inl`. -/
noncomputable def inlCenterEquiv : H₁ ≃* centralProductCenter hH₁ hH₂ θ :=
  Subgroup.equivMapOfInjective H₁ (CentralProduct.inl hH₁ hH₂ θ)
    (CentralProduct.inl_injective hH₁ hH₂ θ)

/-- Canonical isomorphism `H₂ ≃* Z` sending `h₂ ↦ ι₂(h₂)`. -/
noncomputable def inrCenterEquiv : H₂ ≃* centralProductCenter hH₁ hH₂ θ :=
  θ.symm.trans (inlCenterEquiv hH₁ hH₂ θ)

@[simp] theorem inlCenterEquiv_coe (h₁ : H₁) :
    (inlCenterEquiv hH₁ hH₂ θ h₁ : CentralProduct hH₁ hH₂ θ) =
      CentralProduct.inl hH₁ hH₂ θ h₁.1 := (rfl)

@[simp] theorem inrCenterEquiv_coe (h₂ : H₂) :
    (inrCenterEquiv hH₁ hH₂ θ h₂ : CentralProduct hH₁ hH₂ θ) =
      CentralProduct.inr hH₁ hH₂ θ h₂.1 := by
  change CentralProduct.inl hH₁ hH₂ θ (θ.symm h₂).1 = CentralProduct.inr hH₁ hH₂ θ h₂.1
  simpa [MulEquiv.apply_symm_apply] using
    CentralProduct.inl_coe_eq_inr_theta hH₁ hH₂ θ (θ.symm h₂)

/-- Restriction `φ₁ : H₁ →* ℂˣ` of a central character `φ : Z →* ℂˣ` via `ι₁`. -/
noncomputable def centralProductInlChar (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) : H₁ →* ℂˣ :=
  φ.comp (inlCenterEquiv hH₁ hH₂ θ).toMonoidHom

/-- Restriction `φ₂ : H₂ →* ℂˣ` of a central character `φ : Z →* ℂˣ` via `ι₂`. -/
noncomputable def centralProductInrChar (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) : H₂ →* ℂˣ :=
  φ.comp (inrCenterEquiv hH₁ hH₂ θ).toMonoidHom

theorem centralProductInlChar_ne_one {φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ} (hφ : φ ≠ 1) :
    centralProductInlChar hH₁ hH₂ θ φ ≠ 1 := fun h1 ↦ hφ <| MonoidHom.ext fun z ↦ by
  simpa [centralProductInlChar] using
    congrArg (fun ψ : H₁ →* ℂˣ ↦ ψ ((inlCenterEquiv hH₁ hH₂ θ).symm z)) h1

theorem centralProductInrChar_ne_one {φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ} (hφ : φ ≠ 1) :
    centralProductInrChar hH₁ hH₂ θ φ ≠ 1 := fun h1 ↦ hφ <| MonoidHom.ext fun z ↦ by
  simpa [centralProductInrChar] using
    congrArg (fun ψ : H₂ →* ℂˣ ↦ ψ ((inrCenterEquiv hH₁ hH₂ θ).symm z)) h1

private theorem centralKer_eq_bot_of_prime {G : Type*} [Group G] [Finite G]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime)
    (hpZ : Nat.card Z = p) {φ : Z →* ℂˣ} (hφ : φ ≠ 1) : centralKer hZ φ = ⊥ := by
  rcases hp.eq_one_or_self_of_dvd _ (hpZ ▸ Subgroup.card_dvd_of_le (centralKer_le hZ φ)) with
    h1 | hp'
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have htop := Subgroup.eq_of_le_of_card_ge (centralKer_le hZ φ) (by rw [hp', hpZ])
    exact hφ <| MonoidHom.ext fun z ↦ ((mem_centralKer_iff hZ φ).mp (htop.symm ▸ z.2)).2

private theorem fintype_card_orbitLe_ker {G : Type*} [Group G] [Finite G]
    {Z : Subgroup G} [Z.Normal] (hZ : Z ≤ Subgroup.center G) {p : ℕ} (hp : p.Prime)
    (hpZ : Nat.card Z = p) {φ : Z →* ℂˣ} (hφ : φ ≠ 1)
    [Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ}] :
    Fintype.card {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} =
      orbitIndexCard hZ ⊥ := by
  rw [Fintype.card_eq_nat_card, orbitIndexCard_def]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
    rw [centralKer_eq_bot_of_prime hZ hp hpZ hφ, le_bot_iff])

private theorem mapDomainAlgHom_groupAlgConj_hom {A B : Type*} [Group A] [Group B] (f : A →* B)
    (x : MonoidAlgebra ℂ A) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ f (groupAlgConj A x) =
      groupAlgConj B (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single _ _ =>
    simp [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single, map_inv]

private noncomputable def centerHomOfFactor {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* C) (g : B →* C) (hcomm : ∀ a b, Commute (f a) (g b))
    (hsurj : ∀ c : C, ∃ a b, f a * g b = c) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ A) →ₐ[ℂ] Subalgebra.center ℂ (MonoidAlgebra ℂ C) where
  toFun z := ⟨MonoidAlgebra.mapDomainAlgHom ℂ ℂ f z.1, by
    rw [Subalgebra.mem_center_iff]; intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hb₁ hb₂ => rw [add_mul, mul_add, hb₁, hb₂]
    | single c r =>
      obtain ⟨a, d, rfl⟩ := hsurj c
      have hc1 : MonoidAlgebra.single (f a) r * MonoidAlgebra.mapDomainAlgHom ℂ ℂ f z.1 =
          MonoidAlgebra.mapDomainAlgHom ℂ ℂ f z.1 * MonoidAlgebra.single (f a) r := by
        rw [show MonoidAlgebra.single (f a) r =
            MonoidAlgebra.mapDomainAlgHom ℂ ℂ f (MonoidAlgebra.single a r) by
              simp [MonoidAlgebra.mapDomainAlgHom_apply],
          ← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.2]
      have hc2 : ∀ x : MonoidAlgebra ℂ A,
          MonoidAlgebra.single (g d) (1 : ℂ) * MonoidAlgebra.mapDomainAlgHom ℂ ℂ f x =
            MonoidAlgebra.mapDomainAlgHom ℂ ℂ f x * MonoidAlgebra.single (g d) 1 := fun x ↦ by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ hx₁ hx₂ => rw [map_add, mul_add, add_mul, hx₁, hx₂]
        | single a' _ =>
          simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, (hcomm a' d).symm.eq]
      rw [show MonoidAlgebra.single (f a * g d) r =
        MonoidAlgebra.single (f a) r * MonoidAlgebra.single (g d) 1 by
          rw [MonoidAlgebra.single_mul_single, mul_one],
        mul_assoc, hc2 z.1, ← mul_assoc, hc1, mul_assoc]⟩
  map_one' := Subtype.ext (map_one _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _); map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext ((MonoidAlgebra.mapDomainAlgHom ℂ ℂ f).commutes r)

/-- The `ℂ`-algebra embedding `Z(ℂ[G₁]) →ₐ[ℂ] Z(ℂ[G])` induced by `ι₁`. -/
noncomputable def inlCenterHom :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G₁) →ₐ[ℂ]
      Subalgebra.center ℂ (MonoidAlgebra ℂ (CentralProduct hH₁ hH₂ θ)) :=
  centerHomOfFactor (CentralProduct.inl hH₁ hH₂ θ) (CentralProduct.inr hH₁ hH₂ θ)
    (CentralProduct.commute_inl_inr hH₁ hH₂ θ) fun c ↦ by
      obtain ⟨⟨g₁, g₂⟩, rfl⟩ := CentralProduct.mkHom_surjective hH₁ hH₂ θ c
      exact ⟨g₁, g₂, (mkHom_eq_inl_mul_inr hH₁ hH₂ θ g₁ g₂).symm⟩

/-- The `ℂ`-algebra embedding `Z(ℂ[G₂]) →ₐ[ℂ] Z(ℂ[G])` induced by `ι₂`. -/
noncomputable def inrCenterHom :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G₂) →ₐ[ℂ]
      Subalgebra.center ℂ (MonoidAlgebra ℂ (CentralProduct hH₁ hH₂ θ)) :=
  centerHomOfFactor (CentralProduct.inr hH₁ hH₂ θ) (CentralProduct.inl hH₁ hH₂ θ)
    (fun g₂ g₁ ↦ (CentralProduct.commute_inl_inr hH₁ hH₂ θ g₁ g₂).symm) fun c ↦ by
      obtain ⟨⟨g₁, g₂⟩, rfl⟩ := CentralProduct.mkHom_surjective hH₁ hH₂ θ c
      exact ⟨g₂, g₁, (CentralProduct.commute_inl_inr hH₁ hH₂ θ g₁ g₂).symm.eq.trans
        (mkHom_eq_inl_mul_inr hH₁ hH₂ θ g₁ g₂).symm⟩

@[simp] theorem inlCenterHom_coe (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G₁)) :
    (inlCenterHom hH₁ hH₂ θ z : MonoidAlgebra ℂ (CentralProduct hH₁ hH₂ θ)) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (CentralProduct.inl hH₁ hH₂ θ) z.1 := (rfl)

@[simp] theorem inrCenterHom_coe (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G₂)) :
    (inrCenterHom hH₁ hH₂ θ z : MonoidAlgebra ℂ (CentralProduct hH₁ hH₂ θ)) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (CentralProduct.inr hH₁ hH₂ θ) z.1 := (rfl)

theorem inlCenterHom_conj (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G₁)) :
    inlCenterHom hH₁ hH₂ θ (centerConj G₁ z) =
      centerConj (CentralProduct hH₁ hH₂ θ) (inlCenterHom hH₁ hH₂ θ z) :=
  Subtype.ext (by
    rw [inlCenterHom_coe, centerConj_coe, centerConj_coe, inlCenterHom_coe]
    exact mapDomainAlgHom_groupAlgConj_hom (CentralProduct.inl hH₁ hH₂ θ) z.1)

theorem inrCenterHom_conj (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G₂)) :
    inrCenterHom hH₁ hH₂ θ (centerConj G₂ z) =
      centerConj (CentralProduct hH₁ hH₂ θ) (inrCenterHom hH₁ hH₂ θ z) :=
  Subtype.ext (by
    rw [inrCenterHom_coe, centerConj_coe, centerConj_coe, inrCenterHom_coe]
    exact mapDomainAlgHom_groupAlgConj_hom (CentralProduct.inr hH₁ hH₂ θ) z.1)

private theorem mapDomain_centralIdempotent_coe {A C : Type*} [Group A] [Group C]
    [Finite A] [Finite C] {HA : Subgroup A} {HC : Subgroup C}
    (hA : HA ≤ Subgroup.center A) (hC : HC ≤ Subgroup.center C)
    (ι : A →* C) (e : HA ≃* HC) (he : ∀ z : HA, (e z : C) = ι z.1) (φ : HC →* ℂˣ) :
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ ι
        (centralIdempotent hA (φ.comp e.toMonoidHom)).1 = (centralIdempotent hC φ).1 := by
  let _ := Fintype.ofFinite HA; let _ := Fintype.ofFinite HC
  rw [centralIdempotent_coe_eq_sum, centralIdempotent_coe_eq_sum,
    Nat.card_congr e.toEquiv.symm, map_smul, map_sum]
  congr 1; refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
  rw [map_smul, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single, MonoidAlgebra.of_apply]; congr 2; exact (he z).symm

@[simp] theorem inlCenterHom_centralIdempotent [Finite G₁] [Finite G₂]
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) :
    inlCenterHom hH₁ hH₂ θ (centralIdempotent hH₁ (centralProductInlChar hH₁ hH₂ θ φ)) =
      centralIdempotent (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ :=
  Subtype.ext (mapDomain_centralIdempotent_coe hH₁ _ _ (inlCenterEquiv hH₁ hH₂ θ)
    (inlCenterEquiv_coe hH₁ hH₂ θ) φ)

@[simp] theorem inrCenterHom_centralIdempotent [Finite G₁] [Finite G₂]
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) :
    inrCenterHom hH₁ hH₂ θ (centralIdempotent hH₂ (centralProductInrChar hH₁ hH₂ θ φ)) =
      centralIdempotent (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ :=
  Subtype.ext (mapDomain_centralIdempotent_coe hH₂ _ _ (inrCenterEquiv hH₁ hH₂ θ)
    (inrCenterEquiv_coe hH₁ hH₂ θ) φ)

private theorem classSum_eq_sum_carrier {A : Type*} [Group A] [Fintype A] [DecidableEq A]
    (C : ConjClasses A) [DecidablePred (· ∈ C.carrier)] :
    TauCeti.classSum ℂ C =
      ∑ a ∈ Finset.univ.filter (fun a : A ↦ a ∈ C.carrier), MonoidAlgebra.single a (1 : ℂ) := by
  ext a; rw [TauCeti.classSum_coeff, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq]

/-- For `Ann_{H₁}(C₁) = ⊥`, multiplying embedded class sums yields `[C₁ · C₂]`. -/
theorem inlCenterHom_mul_inrCenterHom_classSumCenter
    [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [DecidableEq G₂]
    [Fintype (CentralProduct hH₁ hH₂ θ)] [DecidableEq (CentralProduct hH₁ hH₂ θ)]
    (C₁ : ConjClasses G₁) (C₂ : ConjClasses G₂) (h1 : annZ hH₁ C₁ = ⊥) :
    inlCenterHom hH₁ hH₂ θ (TauCeti.classSumCenter (k := ℂ) C₁) *
        inrCenterHom hH₁ hH₂ θ (TauCeti.classSumCenter (k := ℂ) C₂) =
      TauCeti.classSumCenter (k := ℂ) (centralProductClass hH₁ hH₂ θ C₁ C₂) := by
  classical
  obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep C₁; obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep C₂
  apply Subtype.ext
  rw [MulMemClass.coe_mul, inlCenterHom_coe, inrCenterHom_coe, TauCeti.classSumCenter_coe,
    TauCeti.classSumCenter_coe, TauCeti.classSumCenter_coe, centralProductClass_mk,
    mkHom_eq_inl_mul_inr, classSum_eq_sum_carrier, classSum_eq_sum_carrier,
    classSum_eq_sum_carrier, map_sum, map_sum]
  simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  let e := centralProductClassCarrierEquiv hH₁ hH₂ θ (g₁ := g₁) (g₂ := g₂) h1
  have he_val : ∀ p, (e p).1 = CentralProduct.inl hH₁ hH₂ θ p.1.1 *
      CentralProduct.inr hH₁ hH₂ θ p.2.1 := fun _ ↦ rfl
  refine Finset.sum_bij (fun p _ ↦ CentralProduct.inl hH₁ hH₂ θ p.1 *
      CentralProduct.inr hH₁ hH₂ θ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨x₁, x₂⟩ hp; obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (he_val (⟨x₁, (Finset.mem_filter.mp hx₁).2⟩, ⟨x₂, (Finset.mem_filter.mp hx₂).2⟩)) ▸
        (e (⟨x₁, (Finset.mem_filter.mp hx₁).2⟩, ⟨x₂, (Finset.mem_filter.mp hx₂).2⟩)).2⟩
  · rintro ⟨x₁, x₂⟩ hp ⟨y₁, y₂⟩ hq heq
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hp; obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hq
    have hpq := e.injective (Subtype.ext (by rw [he_val, he_val]; exact heq) :
      e (⟨x₁, (Finset.mem_filter.mp hx₁).2⟩, ⟨x₂, (Finset.mem_filter.mp hx₂).2⟩) =
        e (⟨y₁, (Finset.mem_filter.mp hy₁).2⟩, ⟨y₂, (Finset.mem_filter.mp hy₂).2⟩))
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hpq))
      (congrArg Subtype.val (congrArg Prod.snd hpq))
  · intro y hy
    obtain ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, hxy⟩ := e.surjective ⟨y, (Finset.mem_filter.mp hy).2⟩
    exact ⟨(x₁, x₂), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂⟩⟩,
      (he_val _).symm.trans (congrArg Subtype.val hxy)⟩

theorem inlCenterHom_mul_inrCenterHom_mem_phiIdeal [Finite G₁] [Finite G₂]
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ)
    {u₁ : Subalgebra.center ℂ (MonoidAlgebra ℂ G₁)}
    (u₂ : Subalgebra.center ℂ (MonoidAlgebra ℂ G₂))
    (hu₁ : u₁ ∈ phiIdeal hH₁ (centralProductInlChar hH₁ hH₂ θ φ)) :
    inlCenterHom hH₁ hH₂ θ u₁ * inrCenterHom hH₁ hH₂ θ u₂ ∈
      phiIdeal (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ := by
  rw [mem_phiIdeal_iff] at hu₁ ⊢
  rw [← inlCenterHom_centralIdempotent hH₁ hH₂ θ φ, ← mul_assoc, ← map_mul, hu₁]

private noncomputable def centralProductOrbitIndexEquiv [Finite G₁] [Finite G₂]
    [H₁.Normal] [H₂.Normal] {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) (hφ : φ ≠ 1) :
    {q₁ : ConjClasses (G₁ ⧸ H₁) //
        orbitAnnZ hH₁ q₁ ≤ centralKer hH₁ (centralProductInlChar hH₁ hH₂ θ φ)} ×
      {q₂ : ConjClasses (G₂ ⧸ H₂) //
        orbitAnnZ hH₂ q₂ ≤ centralKer hH₂ (centralProductInrChar hH₁ hH₂ θ φ)} ≃
      {q : ConjClasses (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ) //
        orbitAnnZ (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) q ≤
          centralKer (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ} :=
  let hkZ := centralKer_eq_bot_of_prime (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) hp
    ((natCard_centralProductCenter hH₁ hH₂ θ).trans hp1) hφ
  let hk1 := centralKer_eq_bot_of_prime hH₁ hp hp1 (centralProductInlChar_ne_one hH₁ hH₂ θ hφ)
  let hk2 := centralKer_eq_bot_of_prime hH₂ hp ((Nat.card_congr θ.toEquiv.symm).trans hp1)
    (centralProductInrChar_ne_one hH₁ hH₂ θ hφ)
  let eC := centralProductQuotClassEquiv hH₁ hH₂ θ
  ⟨fun p ↦ ⟨eC (p.1.1, p.2.1), by
      rw [hkZ, le_bot_iff, centralProductQuotClassEquiv_apply]
      exact (orbitAnnZ_centralProduct_eq_bot_iff hH₁ hH₂ θ p.1.1 p.2.1).mpr
        ⟨le_bot_iff.mp (hk1 ▸ p.1.2), le_bot_iff.mp (hk2 ▸ p.2.2)⟩⟩,
    fun q ↦
      have hq := (orbitAnnZ_centralProduct_eq_bot_iff hH₁ hH₂ θ
          (eC.symm q.1).1 (eC.symm q.1).2).mp <| by
        rw [← centralProductQuotClassEquiv_apply, Prod.mk.eta, eC.apply_symm_apply]
        exact le_bot_iff.mp (hkZ ▸ q.2)
      (⟨(eC.symm q.1).1, by rw [hk1, hq.1]⟩, ⟨(eC.symm q.1).2, by rw [hk2, hq.2]⟩),
    fun ⟨⟨q₁, _⟩, ⟨q₂, _⟩⟩ ↦ by
      have h := eC.symm_apply_apply (q₁, q₂)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)),
    fun ⟨q, _⟩ ↦ Subtype.ext (eC.apply_symm_apply q)⟩

private noncomputable def centralProductOrbitRep [H₁.Normal] [H₂.Normal] :
    ConjClasses (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ) →
      ConjClasses (CentralProduct hH₁ hH₂ θ) := fun q ↦
  let p := (centralProductQuotClassEquiv hH₁ hH₂ θ).symm q
  centralProductClass hH₁ hH₂ θ (orbitRep hH₁ p.1) (orbitRep hH₂ p.2)

private theorem map_mk_centralProductOrbitRep [H₁.Normal] [H₂.Normal]
    (q : ConjClasses (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ)) :
    ConjClasses.map (QuotientGroup.mk' (centralProductCenter hH₁ hH₂ θ))
        (centralProductOrbitRep hH₁ hH₂ θ q) = q := by
  let p := (centralProductQuotClassEquiv hH₁ hH₂ θ).symm q
  obtain ⟨g₁, hg₁⟩ := ConjClasses.exists_rep (orbitRep hH₁ p.1)
  obtain ⟨g₂, hg₂⟩ := ConjClasses.exists_rep (orbitRep hH₂ p.2)
  change ConjClasses.map (QuotientGroup.mk' (centralProductCenter hH₁ hH₂ θ))
      (centralProductClass hH₁ hH₂ θ (orbitRep hH₁ p.1) (orbitRep hH₂ p.2)) = q
  rw [← hg₁, ← hg₂, centralProductClass_mk, ConjClasses.map_mk,
    ← centralProduct_quotCenterMulEquiv_symm_mk, ← MulEquiv.conjClassesEquiv_mk, ← prodClass_mk,
    ← ConjClasses.map_mk, hg₁, map_mk_orbitRep, ← ConjClasses.map_mk, hg₂, map_mk_orbitRep,
    ← centralProductQuotClassEquiv_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem inlCenterHom_mul_inrCenterHom_phiBasisVec
    [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [DecidableEq G₂]
    [Fintype (CentralProduct hH₁ hH₂ θ)] [DecidableEq (CentralProduct hH₁ hH₂ θ)]
    [H₁.Normal] [H₂.Normal] {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) (hφ : φ ≠ 1)
    (q₁ : {q₁ : ConjClasses (G₁ ⧸ H₁) //
      orbitAnnZ hH₁ q₁ ≤ centralKer hH₁ (centralProductInlChar hH₁ hH₂ θ φ)})
    (q₂ : {q₂ : ConjClasses (G₂ ⧸ H₂) //
      orbitAnnZ hH₂ q₂ ≤ centralKer hH₂ (centralProductInrChar hH₁ hH₂ θ φ)}) :
    inlCenterHom hH₁ hH₂ θ (phiBasisVec hH₁ (centralProductInlChar hH₁ hH₂ θ φ) (orbitRep hH₁) q₁) *
        inrCenterHom hH₁ hH₂ θ
          (phiBasisVec hH₂ (centralProductInrChar hH₁ hH₂ θ φ) (orbitRep hH₂) q₂) =
      phiBasisVec (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ
        (centralProductOrbitRep hH₁ hH₂ θ)
        (centralProductOrbitIndexEquiv hH₁ hH₂ θ hp hp1 φ hφ (q₁, q₂)) := by
  have hann1 : annZ hH₁ (orbitRep hH₁ q₁.1) = ⊥ := by
    rw [← orbitAnnZ_def]
    exact le_bot_iff.mp (centralKer_eq_bot_of_prime hH₁ hp hp1
      (centralProductInlChar_ne_one hH₁ hH₂ θ hφ) ▸ q₁.2)
  rw [phiBasisVec_apply, phiBasisVec_apply, phiBasisVec_apply, map_mul, map_mul,
    inlCenterHom_centralIdempotent, inrCenterHom_centralIdempotent]
  set eZ := centralIdempotent (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ
  rw [show (eZ * inlCenterHom hH₁ hH₂ θ (TauCeti.classSumCenter (k := ℂ) (orbitRep hH₁ q₁.1))) *
      (eZ * inrCenterHom hH₁ hH₂ θ (TauCeti.classSumCenter (k := ℂ) (orbitRep hH₂ q₂.1))) =
      (eZ * eZ) * (inlCenterHom hH₁ hH₂ θ (TauCeti.classSumCenter (k := ℂ) (orbitRep hH₁ q₁.1)) *
        inrCenterHom hH₁ hH₂ θ (TauCeti.classSumCenter (k := ℂ) (orbitRep hH₂ q₂.1))) by ring,
    centralIdempotent_mul_self, inlCenterHom_mul_inrCenterHom_classSumCenter hH₁ hH₂ θ _ _ hann1]
  congr 2; dsimp only [centralProductOrbitRep, centralProductOrbitIndexEquiv, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]

@[instance_reducible]
private noncomputable def orbitLeKerFintype {G : Type*} [Group G] [Finite G]
    {Z : Subgroup G} [Z.Normal] (hZ : Z ≤ Subgroup.center G) (φ : Z →* ℂˣ) :
    Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
  Fintype.ofFinite _

/-- Multiplicativity of `centerInner` on `phiIdeal` across a central product. -/
theorem centerInner_centralProduct_phiIdeal [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) (hφ : φ ≠ 1)
    {x₁ y₁ : Subalgebra.center ℂ (MonoidAlgebra ℂ G₁)}
    {x₂ y₂ : Subalgebra.center ℂ (MonoidAlgebra ℂ G₂)}
    (hx₁ : x₁ ∈ phiIdeal hH₁ (centralProductInlChar hH₁ hH₂ θ φ))
    (hx₂ : x₂ ∈ phiIdeal hH₂ (centralProductInrChar hH₁ hH₂ θ φ)) :
    centerInner (inlCenterHom hH₁ hH₂ θ x₁ * inrCenterHom hH₁ hH₂ θ x₂)
        (inlCenterHom hH₁ hH₂ θ y₁ * inrCenterHom hH₁ hH₂ θ y₂) =
      centerInner x₁ y₁ * centerInner x₂ y₂ := by
  classical
  let _ := Fintype.ofFinite G₁; let _ := Fintype.ofFinite G₂
  let _ := Fintype.ofFinite (CentralProduct hH₁ hH₂ θ)
  let f₁ := inlCenterHom hH₁ hH₂ θ; let f₂ := inrCenterHom hH₁ hH₂ θ
  let φ₁ := centralProductInlChar hH₁ hH₂ θ φ; let φ₂ := centralProductInrChar hH₁ hH₂ θ φ
  let hZ := centralProduct_centerSubgroup_le_center hH₁ hH₂ θ
  let b₁ := phiBasis hH₁ φ₁; let b₂ := phiBasis hH₂ φ₂; let bZ := phiBasis hZ φ
  let eI := centralProductOrbitIndexEquiv hH₁ hH₂ θ hp hp1 φ hφ
  let _ := orbitLeKerFintype hH₁ φ₁; let _ := orbitLeKerFintype hH₂ φ₂
  let _ := orbitLeKerFintype hZ φ
  choose zf hzf using fun q ↦ (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ q)
    (centralProductOrbitRep hH₁ hH₂ θ q)).mp
    ((map_mk_orbitRep hZ q).trans (map_mk_centralProductOrbitRep hH₁ hH₂ θ q).symm)
  let b := (bZ.reindex eI.symm).unitsSMul fun r ↦ φ (zf (eI r).1)
  have hb_val : ∀ r, (b r).1 = f₁ (b₁ r.1).1 * f₂ (b₂ r.2).1 := fun ⟨q₁, q₂⟩ ↦ by
    rw [show (b (q₁, q₂)).1 = (φ (zf (eI (q₁, q₂)).1) : ℂ) • (bZ (eI (q₁, q₂))).1 by
        simp [b, Module.Basis.unitsSMul_apply, Units.smul_def],
      phiBasis_apply, phiBasisVec_apply,
      ← centralIdempotent_mul_classSumCenter_zMulClass hZ φ (zf (eI (q₁, q₂)).1),
      hzf (eI (q₁, q₂)).1, ← phiBasisVec_apply,
      ← inlCenterHom_mul_inrCenterHom_phiBasisVec hH₁ hH₂ θ hp hp1 φ hφ q₁ q₂,
      phiBasis_apply, phiBasis_apply]
  have hmul_b : ∀ (u₁ : Subalgebra.center ℂ (MonoidAlgebra ℂ G₁))
      (u₂ : Subalgebra.center ℂ (MonoidAlgebra ℂ G₂))
      (hu₁ : u₁ ∈ phiIdeal hH₁ φ₁) (hu₂ : u₂ ∈ phiIdeal hH₂ φ₂) (r),
      b.repr ⟨(f₁ u₁ * f₂ u₂) * (b r).1, mul_mem_phiIdeal_left hZ φ
          (inlCenterHom_mul_inrCenterHom_mem_phiIdeal hH₁ hH₂ θ φ u₂ hu₁) (b r).1⟩ r =
        b₁.repr ⟨u₁ * (b₁ r.1).1, mul_mem_phiIdeal_left hH₁ φ₁ hu₁ (b₁ r.1).1⟩ r.1 *
          b₂.repr ⟨u₂ * (b₂ r.2).1, mul_mem_phiIdeal_left hH₂ φ₂ hu₂ (b₂ r.2).1⟩ r.2 := by
    intro u₁ u₂ hu₁ hu₂ ⟨q₁, q₂⟩
    set v₁ : phiIdeal hH₁ φ₁ := ⟨u₁ * (b₁ q₁).1, mul_mem_phiIdeal_left hH₁ φ₁ hu₁ (b₁ q₁).1⟩
    set v₂ : phiIdeal hH₂ φ₂ := ⟨u₂ * (b₂ q₂).1, mul_mem_phiIdeal_left hH₂ φ₂ hu₂ (b₂ q₂).1⟩
    have hv1 : v₁.1 = ∑ j₁, b₁.repr v₁ j₁ • (b₁ j₁).1 :=
      (congrArg Subtype.val (b₁.sum_repr v₁).symm).trans (by rw [Submodule.coe_sum]; rfl)
    have hv2 : v₂.1 = ∑ j₂, b₂.repr v₂ j₂ • (b₂ j₂).1 :=
      (congrArg Subtype.val (b₂.sum_repr v₂).symm).trans (by rw [Submodule.coe_sum]; rfl)
    have hexpand : (⟨(f₁ u₁ * f₂ u₂) * (b (q₁, q₂)).1, mul_mem_phiIdeal_left hZ φ
        (inlCenterHom_mul_inrCenterHom_mem_phiIdeal hH₁ hH₂ θ φ u₂ hu₁) (b (q₁, q₂)).1⟩ :
        phiIdeal hZ φ) = ∑ r, (b₁.repr v₁ r.1 * b₂.repr v₂ r.2) • b r := by
      apply Subtype.ext; change (f₁ u₁ * f₂ u₂) * (b (q₁, q₂)).1 =
        (∑ r, (b₁.repr v₁ r.1 * b₂.repr v₂ r.2) • b r : phiIdeal hZ φ).1
      rw [hb_val (q₁, q₂), Submodule.coe_sum, show (f₁ u₁ * f₂ u₂) * (f₁ (b₁ q₁).1 * f₂ (b₂ q₂).1) =
          f₁ v₁.1 * f₂ v₂.1 by change _ = f₁ (u₁ * (b₁ q₁).1) * f₂ (u₂ * (b₂ q₂).1); simp; ring,
        hv1, hv2, map_sum, map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        SetLike.val_smul, hb_val (j₁, j₂)]
    change (b.repr.toLinearMap _) (q₁, q₂) = _; rw [hexpand, map_sum, Finsupp.finsetSum_apply]
    simp only [LinearEquiv.coe_coe, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single (q₁, q₂) (fun _ _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [centerInner_eq_trace_phiIdeal hZ φ b
      (inlCenterHom_mul_inrCenterHom_mem_phiIdeal hH₁ hH₂ θ φ x₂ hx₁),
    centerInner_eq_trace_phiIdeal hH₁ φ₁ b₁ hx₁,
    centerInner_eq_trace_phiIdeal hH₂ φ₂ b₂ hx₂, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  have hconj_eq : centerConj (CentralProduct hH₁ hH₂ θ) (f₁ x₁ * f₂ x₂) * (f₁ y₁ * f₂ y₂) =
      f₁ (centerConj G₁ x₁ * y₁) * f₂ (centerConj G₂ x₂ * y₂) := by
    rw [centerConj_mul, ← inlCenterHom_conj, ← inrCenterHom_conj, map_mul, map_mul]; ring
  rw [← hmul_b (centerConj G₁ x₁ * y₁) (centerConj G₂ x₂ * y₂)
    (mul_mem_phiIdeal_left hH₁ φ₁ (centerConj_mem_phiIdeal hH₁ φ₁ hx₁) y₁)
    (mul_mem_phiIdeal_left hH₂ φ₂ (centerConj_mem_phiIdeal hH₂ φ₂ hx₂) y₂) (q₁, q₂)]
  exact congrArg (fun v : phiIdeal hZ φ ↦ b.repr v (q₁, q₂))
    (Subtype.ext (congrArg (· * (b (q₁, q₂)).1) hconj_eq))

/-- Factorization of `γ_φ` for a central product along prime-order central subgroups. -/
theorem gammaPhi_centralProduct [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) (hφ : φ ≠ 1) :
    gammaPhi (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ =
      gammaPhi hH₁ (centralProductInlChar hH₁ hH₂ θ φ) ^ orbitIndexCard hH₂ ⊥ *
        gammaPhi hH₂ (centralProductInrChar hH₁ hH₂ θ φ) ^ orbitIndexCard hH₁ ⊥ := by
  classical
  let _ := Fintype.ofFinite G₁; let _ := Fintype.ofFinite G₂
  let _ := Fintype.ofFinite (CentralProduct hH₁ hH₂ θ)
  let hZ := centralProduct_centerSubgroup_le_center hH₁ hH₂ θ
  let φ₁ := centralProductInlChar hH₁ hH₂ θ φ; let φ₂ := centralProductInrChar hH₁ hH₂ θ φ
  let _ := orbitLeKerFintype hH₁ φ₁; let _ := orbitLeKerFintype hH₂ φ₂
  let _ := orbitLeKerFintype hZ φ
  let eI := centralProductOrbitIndexEquiv hH₁ hH₂ θ hp hp1 φ hφ
  rw [gammaPhi_eq_gramDet_of_reps hZ φ (centralProductOrbitRep hH₁ hH₂ θ)
      (map_mk_centralProductOrbitRep hH₁ hH₂ θ),
    gammaPhi_eq_gramDet_of_reps hH₁ φ₁ (orbitRep hH₁) (map_mk_orbitRep hH₁),
    gammaPhi_eq_gramDet_of_reps hH₂ φ₂ (orbitRep hH₂) (map_mk_orbitRep hH₂),
    ← gramDet_reindex (centerConj (CentralProduct hH₁ hH₂ θ)) _ eI,
    ← fintype_card_orbitLe_ker hH₁ hp hp1 (centralProductInlChar_ne_one hH₁ hH₂ θ hφ),
    ← fintype_card_orbitLe_ker hH₂ hp ((Nat.card_congr θ.toEquiv.symm).trans hp1)
      (centralProductInrChar_ne_one hH₁ hH₂ θ hφ)]
  conv_rhs => rw [gramDet_def, gramDet_def]
  convert gramDet_kronecker (centerConj (CentralProduct hH₁ hH₂ θ))
    (phiBasisVec hZ φ (centralProductOrbitRep hH₁ hH₂ θ) ∘ eI)
    (gramMatrix (centerConj G₁) (phiBasisVec hH₁ φ₁ (orbitRep hH₁)))
    (gramMatrix (centerConj G₂) (phiBasisVec hH₂ φ₂ (orbitRep hH₂))) fun q₁ q₁' q₂ q₂' ↦ by
      rw [Function.comp_apply, Function.comp_apply, gramMatrix_apply, gramMatrix_apply,
        ← centerInner_def, ← centerInner_def, ← centerInner_def,
        ← inlCenterHom_mul_inrCenterHom_phiBasisVec hH₁ hH₂ θ hp hp1 φ hφ q₁ q₂,
        ← inlCenterHom_mul_inrCenterHom_phiBasisVec hH₁ hH₂ θ hp hp1 φ hφ q₁' q₂']
      exact centerInner_centralProduct_phiIdeal hH₁ hH₂ θ hp hp1 φ hφ
        (phiBasisVec_mem_phiIdeal hH₁ _ (orbitRep hH₁) q₁)
        (phiBasisVec_mem_phiIdeal hH₂ _ (orbitRep hH₂) q₂)

/-- Factorization of `c_φ` for a central product along prime-order central subgroups. -/
theorem cPhi_centralProduct [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) (hφ : φ ≠ 1) :
    cPhi (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ =
      cPhi hH₁ (centralProductInlChar hH₁ hH₂ θ φ) ^ orbitIndexCard hH₂ ⊥ *
        cPhi hH₂ (centralProductInrChar hH₁ hH₂ θ φ) ^ orbitIndexCard hH₁ ⊥ := by
  let hZ := centralProduct_centerSubgroup_le_center hH₁ hH₂ θ
  let φ₁ := centralProductInlChar hH₁ hH₂ θ φ; let φ₂ := centralProductInrChar hH₁ hH₂ θ φ
  let _ := orbitLeKerFintype hH₁ φ₁; let _ := orbitLeKerFintype hH₂ φ₂
  let _ := orbitLeKerFintype hZ φ
  let eI := centralProductOrbitIndexEquiv hH₁ hH₂ θ hp hp1 φ hφ
  have hp2 : Nat.card H₂ = p := (Nat.card_congr θ.toEquiv.symm).trans hp1
  have hpZ : Nat.card (centralProductCenter hH₁ hH₂ θ) = p :=
    (natCard_centralProductCenter hH₁ hH₂ θ).trans hp1
  have hkZ := centralKer_eq_bot_of_prime hZ hp hpZ hφ
  have hk1 := centralKer_eq_bot_of_prime hH₁ hp hp1 (centralProductInlChar_ne_one hH₁ hH₂ θ hφ)
  have hk2 := centralKer_eq_bot_of_prime hH₂ hp hp2 (centralProductInrChar_ne_one hH₁ hH₂ θ hφ)
  rw [cPhi_eq_prod, cPhi_eq_prod, cPhi_eq_prod, ← Equiv.prod_comp eI, Fintype.prod_prod_type]
  have hfactor : ∀ q₁ q₂,
      orbitCentralizerCard hZ (eI (q₁, q₂)).1 /
          (Nat.card (centralProductCenter hH₁ hH₂ θ) / Nat.card (orbitAnnZ hZ (eI (q₁, q₂)).1)) =
        (orbitCentralizerCard hH₁ q₁.1 / (Nat.card H₁ / Nat.card (orbitAnnZ hH₁ q₁.1))) *
          (orbitCentralizerCard hH₂ q₂.1 / (Nat.card H₂ / Nat.card (orbitAnnZ hH₂ q₂.1))) := by
    intro q₁ q₂
    have ha1 : orbitAnnZ hH₁ q₁.1 = ⊥ := le_bot_iff.mp (hk1 ▸ q₁.2)
    have ha2 : orbitAnnZ hH₂ q₂.1 = ⊥ := le_bot_iff.mp (hk2 ▸ q₂.2)
    have haZ : orbitAnnZ hZ (eI (q₁, q₂)).1 = ⊥ := le_bot_iff.mp (hkZ ▸ (eI (q₁, q₂)).2)
    simp_rw [ha1, ha2, haZ, Subgroup.card_bot, Nat.div_one, hp1, hp2, hpZ]
    obtain ⟨u₁, hu₁⟩ := ConjClasses.exists_rep q₁.1; obtain ⟨u₂, hu₂⟩ := ConjClasses.exists_rep q₂.1
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk'_surjective H₁ u₁
    obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk'_surjective H₂ u₂
    have hq1 : q₁.1 = ConjClasses.mk (QuotientGroup.mk' H₁ g₁) := by rw [← hu₁, ← hg₁]
    have hq2 : q₂.1 = ConjClasses.mk (QuotientGroup.mk' H₂ g₂) := by rw [← hu₂, ← hg₂]
    have hqZ : (eI (q₁, q₂)).1 = ConjClasses.mk (QuotientGroup.mk'
        (centralProductCenter hH₁ hH₂ θ)
        (CentralProduct.inl hH₁ hH₂ θ g₁ * CentralProduct.inr hH₁ hH₂ θ g₂)) := by
      change centralProductQuotClassEquiv hH₁ hH₂ θ (q₁.1, q₂.1) = _
      rw [centralProductQuotClassEquiv_apply, hq1, hq2, prodClass_mk, MulEquiv.conjClassesEquiv_mk,
        centralProduct_quotCenterMulEquiv_symm_mk, mkHom_eq_inl_mul_inr]
    have hd1 := natCard_div_orbitAnnZ_dvd_orbitCentralizerCard hH₁ q₁.1
    have hd2 := natCard_div_orbitAnnZ_dvd_orbitCentralizerCard hH₂ q₂.1
    have hdZ := natCard_div_orbitAnnZ_dvd_orbitCentralizerCard hZ (eI (q₁, q₂)).1
    rw [ha1, Subgroup.card_bot, Nat.div_one, hp1] at hd1
    rw [ha2, Subgroup.card_bot, Nat.div_one, hp2] at hd2
    rw [haZ, Subgroup.card_bot, Nat.div_one, hpZ] at hdZ
    have hcent : orbitCentralizerCard hZ (eI (q₁, q₂)).1 * p =
        orbitCentralizerCard hH₁ q₁.1 * orbitCentralizerCard hH₂ q₂.1 := by
      rw [hqZ, hq1, hq2, orbitCentralizerCard_mk, orbitCentralizerCard_mk, orbitCentralizerCard_mk,
        ← hp1]
      exact natCard_centralizer_centralProduct_mul hH₁ hH₂ θ
        (by rw [← orbitAnnZ_map_mk hH₁, ConjClasses.map_mk, ← hq1, ha1])
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
    calc _ = (orbitCentralizerCard hZ (eI (q₁, q₂)).1 / p * p) * p := by ring
      _ = (orbitCentralizerCard hH₁ q₁.1 / p * p) * (orbitCentralizerCard hH₂ q₂.1 / p * p) := by
            rw [Nat.div_mul_cancel hdZ, hcent, Nat.div_mul_cancel hd1, Nat.div_mul_cancel hd2]
      _ = _ := by ring
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow,
    fintype_card_orbitLe_ker hH₁ hp hp1 (centralProductInlChar_ne_one hH₁ hH₂ θ hφ),
    fintype_card_orbitLe_ker hH₂ hp hp2 (centralProductInrChar_ne_one hH₁ hH₂ θ hφ)]

/-- Factorization of `μ_φ` for a central product along prime-order central subgroups. -/
theorem muPhi_centralProduct [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (φ : centralProductCenter hH₁ hH₂ θ →* ℂˣ) (hφ : φ ≠ 1) :
    muPhi (centralProduct_centerSubgroup_le_center hH₁ hH₂ θ) φ =
      muPhi hH₁ (centralProductInlChar hH₁ hH₂ θ φ) ^ orbitIndexCard hH₂ ⊥ *
        muPhi hH₂ (centralProductInrChar hH₁ hH₂ θ φ) ^ orbitIndexCard hH₁ ⊥ := by
  rw [muPhi_def, muPhi_def, muPhi_def, gammaPhi_centralProduct hH₁ hH₂ θ hp hp1 φ hφ,
    cPhi_centralProduct hH₁ hH₂ θ hp hp1 φ hφ]; push_cast; rw [div_pow, div_pow, div_mul_div_comm]

/-! ### 4. Theorem 4.7 (`\label{propcross}`, `\label{CP003}`) -/

/-- Factorization of `μ(G)` for a central product along prime-order central subgroups. -/
theorem muVal_centralProduct [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p) :
    muVal (CentralProduct hH₁ hH₂ θ) =
      (p : ℝ) ^ (2 * (orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂)) *
        muVal G₁ ^ orbitIndexCard hH₂ ⊥ * muVal G₂ ^ orbitIndexCard hH₁ ⊥ *
        muVal (G₁ ⧸ H₁) ^ orbitIndexCard hH₂ H₂ * muVal (G₂ ⧸ H₂) ^ orbitIndexCard hH₁ H₁ := by
  let hZ := centralProduct_centerSubgroup_le_center hH₁ hH₂ θ
  set a₁ := orbitIndexCard hH₁ ⊥; set a₂ := orbitIndexCard hH₂ ⊥
  set b₁ := orbitIndexCard hH₁ H₁; set b₂ := orbitIndexCard hH₂ H₂
  have hp2 : Nat.card H₂ = p := (Nat.card_congr θ.toEquiv.symm).trans hp1
  have hpZ : Nat.card (centralProductCenter hH₁ hH₂ θ) = p :=
    (natCard_centralProductCenter hH₁ hH₂ θ).trans hp1
  have _ : IsMulCommutative (centralProductCenter hH₁ hH₂ θ) :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1)⟩⟩
  have hcard_hom : Nat.card (centralProductCenter hH₁ hH₂ θ →* ℂˣ) = p := by
    rw [natCard_monoidHom_units_eq, hpZ]
  have _ : Nontrivial (centralProductCenter hH₁ hH₂ θ →* ℂˣ) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard_hom.symm ▸ hp.one_lt)
  obtain ⟨φ, hφ⟩ := exists_ne (1 : centralProductCenter hH₁ hH₂ θ →* ℂˣ)
  let φ₁ := centralProductInlChar hH₁ hH₂ θ φ; let φ₂ := centralProductInrChar hH₁ hH₂ θ φ
  have hord : orderOf φ = p :=
    (hp.eq_one_or_self_of_dvd _ (hcard_hom ▸ orderOf_dvd_natCard φ)).resolve_left
      fun h1 ↦ hφ (orderOf_eq_one_iff.mp h1)
  have hprod_mu : ∏ a ∈ Finset.Ico 1 p, muPhi hZ (φ ^ a) =
      (∏ a ∈ Finset.Ico 1 p, muPhi hH₁ (φ₁ ^ a)) ^ a₂ *
        (∏ a ∈ Finset.Ico 1 p, muPhi hH₂ (φ₂ ^ a)) ^ a₁ := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp ha
    have hne : φ ^ a ≠ 1 := fun h1 ↦
      absurd (Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h1)) (by omega)
    rw [muPhi_centralProduct hH₁ hH₂ θ hp hp1 (φ ^ a) hne,
      show centralProductInlChar hH₁ hH₂ θ (φ ^ a) = φ₁ ^ a by
        ext; simp [centralProductInlChar, φ₁],
      show centralProductInrChar hH₁ hH₂ θ (φ ^ a) = φ₂ ^ a by
        ext; simp [centralProductInrChar, φ₂]]
  have hmuG := muVal_eq_prime_pow_mul_prod_Ico hZ hp hpZ φ hφ
  have hmu1 := muVal_eq_prime_pow_mul_prod_Ico hH₁ hp hp1 φ₁ (centralProductInlChar_ne_one _ _ _ hφ)
  have hmu2 := muVal_eq_prime_pow_mul_prod_Ico hH₂ hp hp2 φ₂ (centralProductInrChar_ne_one _ _ _ hφ)
  have hmuQ : muVal (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ) =
      muVal (G₁ ⧸ H₁) ^ (a₂ + b₂) * muVal (G₂ ⧸ H₂) ^ (a₁ + b₁) := by
    rw [muVal_congr (centralProduct_quotCenterMulEquiv hH₁ hH₂ θ), muVal_prod,
      natCard_conjClasses_quot_eq_add_of_prime hH₁ hp hp1,
      natCard_conjClasses_quot_eq_add_of_prime hH₂ hp hp2]
  set F : ℝ := ((p : ℝ) ^ (2 * b₁) * muVal (G₁ ⧸ H₁)) ^ a₂ *
    ((p : ℝ) ^ (2 * b₂) * muVal (G₂ ⧸ H₂)) ^ a₁
  have hF_pos : 0 < F := mul_pos
    (pow_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hp.pos) _) (muVal_pos (G₁ ⧸ H₁))) _)
    (pow_pos (mul_pos (pow_pos (Nat.cast_pos.mpr hp.pos) _) (muVal_pos (G₂ ⧸ H₂))) _)
  apply mul_right_cancel₀ hF_pos.ne'
  rw [hmuG, hmuQ, hprod_mu, orbitIndexCard_centralProduct_center hH₁ hH₂ θ hp hp1]
  have hp_exp : (p : ℝ) ^ (2 * (a₁ * b₂ + b₁ * a₂ + b₁ * b₂)) =
      (p : ℝ) ^ (2 * (b₁ * b₂)) * ((p : ℝ) ^ (2 * b₁)) ^ a₂ * ((p : ℝ) ^ (2 * b₂)) ^ a₁ := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  dsimp only [F]; rw [hp_exp, pow_add, pow_add, hmu1, hmu2, mul_pow, mul_pow, mul_pow, mul_pow]
  ring

/-- Harada's number of a central product along prime-order central subgroups in `ℝ`. -/
theorem haradaNumber_centralProduct [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p) :
    (Group.haradaNumber (CentralProduct hH₁ hH₂ θ) : ℝ) =
      (p : ℝ) ^ (orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂) *
        (Group.haradaNumber G₁ : ℝ) ^ orbitIndexCard hH₂ ⊥ *
        (Group.haradaNumber G₂ : ℝ) ^ orbitIndexCard hH₁ ⊥ *
        (Group.haradaNumber (G₁ ⧸ H₁) : ℝ) ^ orbitIndexCard hH₂ H₂ *
        (Group.haradaNumber (G₂ ⧸ H₂) : ℝ) ^ orbitIndexCard hH₁ H₁ := by
  have h0 : (0 : ℝ) ≤ Group.haradaNumber (CentralProduct hH₁ hH₂ θ) :=
    Rat.cast_nonneg.mpr (Group.haradaNumber_pos _).le
  have h1 : (0 : ℝ) ≤ Group.haradaNumber G₁ := Rat.cast_nonneg.mpr (Group.haradaNumber_pos G₁).le
  have h2 : (0 : ℝ) ≤ Group.haradaNumber G₂ := Rat.cast_nonneg.mpr (Group.haradaNumber_pos G₂).le
  have h3 : (0 : ℝ) ≤ Group.haradaNumber (G₁ ⧸ H₁) :=
    Rat.cast_nonneg.mpr (Group.haradaNumber_pos _).le
  have h4 : (0 : ℝ) ≤ Group.haradaNumber (G₂ ⧸ H₂) :=
    Rat.cast_nonneg.mpr (Group.haradaNumber_pos _).le
  refine (sq_eq_sq₀ h0 (by positivity)).mp ?_
  rw [← muVal_eq_haradaNumber_sq, muVal_centralProduct hH₁ hH₂ θ hp hp1,
    muVal_eq_haradaNumber_sq, muVal_eq_haradaNumber_sq, muVal_eq_haradaNumber_sq,
    muVal_eq_haradaNumber_sq,
    show (p : ℝ) ^ (2 * (orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂)) =
      ((p : ℝ) ^ (orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂)) ^ 2 by
        rw [← pow_mul, mul_comm 2]]; ring

/-- Harada's number of a central product along prime-order central subgroups in `ℚ`. -/
theorem haradaNumber_centralProduct_rat [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p) :
    Group.haradaNumber (CentralProduct hH₁ hH₂ θ) =
      (p : ℚ) ^ (orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂) *
        Group.haradaNumber G₁ ^ orbitIndexCard hH₂ ⊥ *
        Group.haradaNumber G₂ ^ orbitIndexCard hH₁ ⊥ *
        Group.haradaNumber (G₁ ⧸ H₁) ^ orbitIndexCard hH₂ H₂ *
        Group.haradaNumber (G₂ ⧸ H₂) ^ orbitIndexCard hH₁ H₁ := by
  exact_mod_cast haradaNumber_centralProduct hH₁ hH₂ θ hp hp1

/-- Integrality closure of Harada's number under prime-order central products. -/
theorem haradaNumber_int_centralProduct [Finite G₁] [Finite G₂] [H₁.Normal] [H₂.Normal]
    {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (h1 : ∃ n₁ : ℤ, Group.haradaNumber G₁ = n₁) (h2 : ∃ n₂ : ℤ, Group.haradaNumber G₂ = n₂)
    (hq1 : ∃ m₁ : ℤ, Group.haradaNumber (G₁ ⧸ H₁) = m₁)
    (hq2 : ∃ m₂ : ℤ, Group.haradaNumber (G₂ ⧸ H₂) = m₂) :
    ∃ n : ℤ, Group.haradaNumber (CentralProduct hH₁ hH₂ θ) = n := by
  obtain ⟨n₁, hn₁⟩ := h1; obtain ⟨n₂, hn₂⟩ := h2; obtain ⟨m₁, hm₁⟩ := hq1; obtain ⟨m₂, hm₂⟩ := hq2
  refine ⟨(p : ℤ) ^ (orbitIndexCard hH₁ H₁ * orbitIndexCard hH₂ H₂) * n₁ ^ orbitIndexCard hH₂ ⊥ *
      n₂ ^ orbitIndexCard hH₁ ⊥ * m₁ ^ orbitIndexCard hH₂ H₂ * m₂ ^ orbitIndexCard hH₁ H₁, ?_⟩
  rw [haradaNumber_centralProduct_rat hH₁ hH₂ θ hp hp1, hn₁, hn₂, hm₁, hm₂]; push_cast; rfl

/-! ### 5. Remark 4.7.1 and Example 4.8 -/

/-- When `H₁ = ⊥`, the central product is canonically isomorphic to `G₁ × G₂`. -/
noncomputable def centralProduct_bot_mulEquiv_prod (hbot : H₁ = ⊥) :
    CentralProduct hH₁ hH₂ θ ≃* G₁ × G₂ :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [eq_bot_iff]; intro x hx; obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hx
    rw [Subgroup.mem_bot, show z = 1 from Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ z.2)),
      OneMemClass.coe_one, map_one, OneMemClass.coe_one, inv_one]; rfl)).trans
    QuotientGroup.quotientBot

/-- For trivial amalgamation `H₁ = ⊥`, Harada's number agrees with `haradaNumber_prod`. -/
theorem haradaNumber_centralProduct_bot [Finite G₁] [Finite G₂] (hbot : H₁ = ⊥) :
    Group.haradaNumber (CentralProduct hH₁ hH₂ θ) =
      Group.haradaNumber G₁ ^ Nat.card (ConjClasses G₂) *
        Group.haradaNumber G₂ ^ Nat.card (ConjClasses G₁) := by
  rw [Group.haradaNumber_congr (centralProduct_bot_mulEquiv_prod hH₁ hH₂ θ hbot), haradaNumber_prod]

end CentralProductQuotient

/-- Left central subgroup `Z × {1}` inside `Z × T` when `Z` is commutative. -/
theorem prod_inl_range_le_center {Z T : Type*} [Group Z] [IsMulCommutative Z] [Group T] :
    (MonoidHom.inl Z T).range ≤ Subgroup.center (Z × T) := by
  rintro _ ⟨z, rfl⟩; rw [Subgroup.mem_center_iff]; rintro ⟨w, t⟩
  exact Prod.ext (mul_comm' w z) (by simp)

/-- For `Z` commutative and `Gᵢ = Z × Tᵢ`, any central product amalgamating the `Z`-factors is
isomorphic to `Z × (T₁ × T₂)`. -/
noncomputable def centralProduct_prod_self_mulEquiv {Z T₁ T₂ : Type*}
    [Group Z] [IsMulCommutative Z] [Group T₁] [Group T₂]
    (θ : (MonoidHom.inl Z T₁).range ≃* (MonoidHom.inl Z T₂).range) :
    CentralProduct (prod_inl_range_le_center (Z := Z) (T := T₁))
      (prod_inl_range_le_center (Z := Z) (T := T₂)) θ ≃* Z × (T₁ × T₂) :=
  let ψ : Z →* Z := (MonoidHom.fst Z T₂).comp
    (((MonoidHom.inl Z T₂).range.subtype.comp θ.toMonoidHom).comp
      (MonoidHom.inl Z T₁).rangeRestrict)
  have hθ_eq : ∀ z : Z, (θ ⟨(z, 1), ⟨z, rfl⟩⟩ : Z × T₂) = (ψ z, 1) := fun z ↦ by
    obtain ⟨_, hw⟩ := (θ ⟨(z, 1), ⟨z, rfl⟩⟩).2; exact Prod.ext rfl (congrArg Prod.snd hw).symm
  let f : (Z × T₁) × (Z × T₂) →* Z × (T₁ × T₂) :=
    ⟨⟨fun p ↦ (ψ p.1.1 * p.2.1, (p.1.2, p.2.2)), by simp⟩,
      fun ⟨⟨z₁, t₁⟩, ⟨z₂, t₂⟩⟩ ⟨⟨w₁, s₁⟩, ⟨w₂, s₂⟩⟩ ↦ Prod.ext (by
        simp only [Prod.mk_mul_mk, map_mul]
        calc ψ z₁ * ψ w₁ * (z₂ * w₂) = ψ z₁ * (ψ w₁ * z₂) * w₂ := by group
          _ = ψ z₁ * (z₂ * ψ w₁) * w₂ := by rw [mul_comm' (ψ w₁) z₂]
          _ = ψ z₁ * z₂ * (ψ w₁ * w₂) := by group) (Prod.ext rfl rfl)⟩
  have hker : f.ker = Subgroup.centralProductDiag (prod_inl_range_le_center (Z := Z) (T := T₁))
        (prod_inl_range_le_center (Z := Z) (T := T₂)) θ := by
    ext ⟨⟨z₁, t₁⟩, ⟨z₂, t₂⟩⟩; rw [MonoidHom.mem_ker, Subgroup.mem_centralProductDiag_iff]
    refine ⟨fun hf ↦ ⟨⟨(z₁, 1), ⟨z₁, rfl⟩⟩, ?_⟩, fun ⟨⟨⟨z, t⟩, ⟨z₀, hz₀⟩⟩, heq⟩ ↦ ?_⟩
    · rw [hθ_eq z₁, Prod.inv_mk, inv_one]
      exact Prod.ext (Prod.ext rfl (congrArg (Prod.fst ∘ Prod.snd) hf).symm)
        (Prod.ext (eq_inv_of_mul_eq_one_right (congrArg Prod.fst hf)).symm
          (congrArg (Prod.snd ∘ Prod.snd) hf).symm)
    · rw [show (⟨(z, t), ⟨z₀, hz₀⟩⟩ : (MonoidHom.inl Z T₁).range) =
          ⟨(z₀, 1), ⟨z₀, rfl⟩⟩ from Subtype.ext hz₀.symm, hθ_eq z₀, Prod.inv_mk, inv_one] at heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [← h1, ← h2]; simp [f]
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f
      fun ⟨z, t₁, t₂⟩ ↦ ⟨((1, t₁), (z, t₂)), by simp [f]⟩)

private theorem orbitAnnZ_prod_left_eq_bot {Z T : Type*} [Group Z] [IsMulCommutative Z] [Group T]
    [(MonoidHom.inl Z T).range.Normal] (q : ConjClasses ((Z × T) ⧸ (MonoidHom.inl Z T).range)) :
    orbitAnnZ (prod_inl_range_le_center (Z := Z) (T := T)) q = ⊥ := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q; obtain ⟨⟨z, t⟩, rfl⟩ :=
    QuotientGroup.mk'_surjective _ u
  rw [← ConjClasses.map_mk, orbitAnnZ_map_mk, eq_bot_iff]
  rintro ⟨z', t'⟩ hx; obtain ⟨⟨_, hw⟩, hC⟩ := (mem_annZ_iff _ _).mp hx; rw [zMulClass_mk] at hC
  obtain ⟨⟨u₁, _⟩, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hC)
  have hfst : u₁ * (z' * z) * u₁⁻¹ = z := congrArg Prod.fst hu
  rw [mul_comm' u₁ (z' * z), mul_inv_cancel_right] at hfst
  have ht' : t' = 1 := congrArg Prod.snd hw.symm
  exact Subgroup.mem_bot.mpr (Prod.ext (mul_right_cancel (hfst.trans (one_mul z).symm)) ht')

/-- For `Z` commutative, `|I(Z × T : Z)_{1}| = |Conj(T)|`. -/
theorem orbitIndexCard_prod_left_bot {Z T : Type*} [Group Z] [IsMulCommutative Z] [Group T]
    [(MonoidHom.inl Z T).range.Normal] :
    orbitIndexCard (prod_inl_range_le_center (Z := Z) (T := T)) ⊥ =
      Nat.card (ConjClasses T) := by
  have hker : (MonoidHom.snd Z T).ker = (MonoidHom.inl Z T).range := by
    ext ⟨z, t⟩; exact ⟨fun ht ↦ ⟨z, Prod.ext rfl ht.symm⟩, fun ⟨_,
      hw⟩ ↦ (congrArg Prod.snd hw).symm⟩
  let eQ : (Z × T) ⧸ (MonoidHom.inl Z T).range ≃* T :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd Z T) Prod.snd_surjective)
  rw [orbitIndexCard_def]
  exact Nat.card_congr ⟨fun q ↦ eQ.conjClassesEquiv q.1,
    fun C ↦ ⟨eQ.conjClassesEquiv.symm C, orbitAnnZ_prod_left_eq_bot _⟩,
    fun q ↦ Subtype.ext (eQ.conjClassesEquiv.symm_apply_apply q.1),
    fun C ↦ eQ.conjClassesEquiv.apply_symm_apply C⟩

/-- For `Z` nontrivial commutative, `|I(Z × T : Z)_Z| = 0`. -/
theorem orbitIndexCard_prod_left_self {Z T : Type*} [Group Z] [IsMulCommutative Z] [Group T]
    [Nontrivial Z] [(MonoidHom.inl Z T).range.Normal] :
    orbitIndexCard (prod_inl_range_le_center (Z := Z) (T := T)) (MonoidHom.inl Z T).range = 0 := by
  rw [orbitIndexCard_def, Nat.card_eq_zero]; left; refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_ne (1 : Z)
  exact hz (congrArg Prod.fst (Subgroup.mem_bot.mp
    ((orbitAnnZ_prod_left_eq_bot q ▸ hq).symm ▸ ⟨z, rfl⟩) : (z, (1 : T)) = 1))

/-- For `Z` of prime order `p` and `Gᵢ = Z × Tᵢ`,
`h(G) = h(T₁)^{p |Conj(T₂)|} · h(T₂)^{p |Conj(T₁)|}`. -/
theorem haradaNumber_centralProduct_prod_self {Z T₁ T₂ : Type*}
    [Group Z] [Finite Z] [Group T₁] [Finite T₁] [Group T₂] [Finite T₂]
    {p : ℕ} (hp : p.Prime) (hpZ : Nat.card Z = p) [IsMulCommutative Z]
    (θ : (MonoidHom.inl Z T₁).range ≃* (MonoidHom.inl Z T₂).range) :
    Group.haradaNumber
        (CentralProduct (prod_inl_range_le_center (Z := Z) (T := T₁))
          (prod_inl_range_le_center (Z := Z) (T := T₂)) θ) =
      Group.haradaNumber T₁ ^ (p * Nat.card (ConjClasses T₂)) *
        Group.haradaNumber T₂ ^ (p * Nat.card (ConjClasses T₁)) := by
  have hcardConjZ : Nat.card (ConjClasses Z) = p := by
    have hbij : Function.Bijective (ConjClasses.mk : Z → ConjClasses Z) :=
      ⟨fun a b hab ↦ by
        obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
        rw [mul_comm' u a, mul_inv_cancel_right] at hu; exact hu,
      fun C ↦ by obtain ⟨z, rfl⟩ := ConjClasses.exists_rep C; exact ⟨z, rfl⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), hpZ]
  let _ : (MonoidHom.inl Z T₁).range.Normal := Subgroup.normal_of_le_center prod_inl_range_le_center
  let _ : (MonoidHom.inl Z T₂).range.Normal := Subgroup.normal_of_le_center prod_inl_range_le_center
  have _ : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (hpZ.symm ▸ hp.one_lt)
  have hp1 : Nat.card (MonoidHom.inl Z T₁).range = p := by
    rw [← hpZ, MonoidHom.range_eq_map, ← Nat.card_congr (Subgroup.equivMapOfInjective ⊤ _
      (fun _ _ h ↦ congrArg Prod.fst h)).toEquiv, Subgroup.card_top]
  rw [haradaNumber_centralProduct_rat prod_inl_range_le_center prod_inl_range_le_center θ hp hp1,
    orbitIndexCard_prod_left_self, orbitIndexCard_prod_left_self,
    orbitIndexCard_prod_left_bot, orbitIndexCard_prod_left_bot, haradaNumber_prod,
    haradaNumber_prod, Group.haradaNumber_eq_one_of_isMulCommutative, hcardConjZ]
  simp [pow_mul]

/-! ### 6. Commutator subgroup orders, Corollary 4.9, and counterexample -/

private theorem map_commutator_le {A B : Type*} [Group A] [Group B] (f : A →* B) :
    (commutator A).map f ≤ commutator B := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
  exact Subgroup.commutator_mono le_top le_top

private theorem map_commutator_of_surjective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) : (commutator A).map f = commutator B := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ hf]

private theorem natCard_commutator_prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] :
    Nat.card (commutator (G₁ × G₂)) = Nat.card (commutator G₁) * Nat.card (commutator G₂) := by
  have heq : commutator (G₁ × G₂) = (commutator G₁).prod (commutator G₂) := by
    refine le_antisymm ?_ fun ⟨c₁, c₂⟩ ⟨hc₁, hc₂⟩ ↦ by
      rw [show (c₁, c₂) = (c₁, (1 : G₂)) * ((1 : G₁), c₂) by simp]
      exact mul_mem (map_commutator_le (MonoidHom.inl G₁ G₂) ⟨c₁, hc₁, rfl⟩)
        (map_commutator_le (MonoidHom.inr G₁ G₂) ⟨c₂, hc₂, rfl⟩)
    rw [_root_.commutator_def, Subgroup.commutator_le]; rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _
    exact ⟨_root_.commutator_def G₁ ▸ Subgroup.commutator_mem_commutator trivial trivial,
      _root_.commutator_def G₂ ▸ Subgroup.commutator_mem_commutator trivial trivial⟩
  rw [heq, ← Nat.card_prod]; exact Nat.card_congr ⟨fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩),
    fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem eq_commutator_of_mem_annZ {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ≤ Subgroup.center G) {g z : G} (hz : z ∈ annZ hH (ConjClasses.mk g)) :
    ∃ v : G, z = ⁅g, v⁆ := by
  obtain ⟨hzH, hC⟩ := (mem_annZ_iff hH _).mp hz; rw [zMulClass_mk] at hC
  obtain ⟨v, hv⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hC)
  have h1 : z * (v * g * v⁻¹) = g := by
    rw [show z * (v * g * v⁻¹) = z * v * g * v⁻¹ by group, ← Subgroup.mem_center_iff.mp (hH hzH) v,
      show v * z * g * v⁻¹ = v * (z * g) * v⁻¹ by group, hv]
  refine ⟨v, ?_⟩
  rw [commutatorElement_def]
  calc z = (z * (v * g * v⁻¹)) * (v * g⁻¹ * v⁻¹) := by group
    _ = g * v * g⁻¹ * v⁻¹ := by rw [h1]; group

/-- For a prime-order central subgroup `H ≤ Z(G)`, if `I(G : H)_H ≠ ∅` then `H ≤ [G, G]`. -/
theorem le_commutator_of_orbitIndexCard_ne_zero {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] (hH : H ≤ Subgroup.center G)
    {p : ℕ} (hp : p.Prime) (hpH : Nat.card H = p) (hne : orbitIndexCard hH H ≠ 0) :
    H ≤ commutator G := by
  have hne' : Nonempty {q : ConjClasses (G ⧸ H) // orbitAnnZ hH q = H} := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hne (by rw [orbitIndexCard_def, Nat.card_eq_zero]; exact Or.inl h)
  obtain ⟨⟨q, hq⟩⟩ := hne'; obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H u
  rw [← ConjClasses.map_mk, orbitAnnZ_map_mk] at hq
  have _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (hpH.symm ▸ hp.one_lt)
  obtain ⟨z, hz1⟩ := exists_ne (1 : H)
  obtain ⟨v, hz_comm⟩ := eq_commutator_of_mem_annZ hH (by rw [hq]; exact z.2)
  have hz_mem : (z : G) ∈ H ⊓ commutator G :=
    ⟨z.2, hz_comm ▸ _root_.commutator_def G ▸ Subgroup.commutator_mem_commutator trivial trivial⟩
  rcases hp.eq_one_or_self_of_dvd _ (hpH ▸ Subgroup.card_dvd_of_le (inf_le_left : H ⊓ _ ≤ H)) with
    h1 | hp'
  · exact absurd (Subgroup.eq_bot_of_card_eq _ h1) fun hb ↦
      hz1 (Subtype.ext (Subgroup.mem_bot.mp (hb ▸ hz_mem)))
  · exact (Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ commutator G ≤ H) (by rw [hp', hpH])) ▸
      inf_le_right

private theorem natCard_commutator_eq_quot_mul_inf {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    Nat.card (commutator G) = Nat.card (commutator (G ⧸ N)) * Nat.card ↥(N ⊓ commutator G) := by
  let f : commutator G →* commutator (G ⧸ N) :=
    ((QuotientGroup.mk' N).comp (commutator G).subtype).codRestrict (commutator (G ⧸ N))
      fun x ↦ map_commutator_le (QuotientGroup.mk' N) ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    rw [← map_commutator_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)] at hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  have hk : Nat.card f.ker = Nat.card ↥(N ⊓ commutator G) := Nat.card_congr
    ⟨fun x ↦ ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp
        (congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)), x.1.2⟩,
      fun y ↦ ⟨⟨y.1, y.2.2⟩, Subtype.ext ((QuotientGroup.eq_one_iff y.1).mpr y.2.1)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hq, ← hk]; exact (Subgroup.index_mul_card f.ker).symm

private theorem natCard_commutator_eq_prime_mul_quot {G : Type*} [Group G]
    {H : Subgroup G} [H.Normal] {p : ℕ} (hpH : Nat.card H = p) (hle : H ≤ commutator G) :
    Nat.card (commutator G) = p * Nat.card (commutator (G ⧸ H)) := by
  rw [natCard_commutator_eq_quot_mul_inf H, inf_eq_left.mpr hle, hpH, mul_comm]

private theorem natCard_commutator_eq_quot_of_not_le {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] {p : ℕ} (hp : p.Prime) (hpH : Nat.card H = p)
    (hnot : ¬ H ≤ commutator G) : Nat.card (commutator G) = Nat.card (commutator (G ⧸ H)) := by
  have hinf : H ⊓ commutator G = ⊥ := by
    rcases hp.eq_one_or_self_of_dvd _ (hpH ▸ Subgroup.card_dvd_of_le (inf_le_left : H ⊓ _ ≤ H)) with
      h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · exact absurd (Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ commutator G ≤ H)
        (by rw [hp', hpH]) ▸ inf_le_right) hnot
  rw [natCard_commutator_eq_quot_mul_inf H, hinf, Subgroup.card_bot, mul_one]

section CentralProductCommutator
variable {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
  (hH₁ : H₁ ≤ Subgroup.center G₁) (hH₂ : H₂ ≤ Subgroup.center G₂) (θ : H₁ ≃* H₂)

/-- For any central product `G = G₁ ∘_θ G₂`, `|[G, G]|` divides `|[G₁, G₁]| · |[G₂, G₂]|`. -/
theorem natCard_commutator_centralProduct_dvd :
    Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) ∣
      Nat.card (commutator G₁) * Nat.card (commutator G₂) := by
  let π := CentralProduct.mkHom hH₁ hH₂ θ
  let f : commutator (G₁ × G₂) →* commutator (CentralProduct hH₁ hH₂ θ) :=
    (π.comp (commutator (G₁ × G₂)).subtype).codRestrict _
      fun x ↦ map_commutator_le π ⟨x.1, x.2, rfl⟩
  have hsurj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    rw [← map_commutator_of_surjective π (CentralProduct.mkHom_surjective hH₁ hH₂ θ)] at hy
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv
  refine ⟨Nat.card f.ker, ?_⟩
  rw [← natCard_commutator_prod, ← hq]
  exact (Subgroup.index_mul_card _).symm

private theorem natCard_commutator_quotCenter [H₁.Normal] [H₂.Normal] :
    Nat.card (commutator (CentralProduct hH₁ hH₂ θ ⧸ centralProductCenter hH₁ hH₂ θ)) =
      Nat.card (commutator (G₁ ⧸ H₁)) * Nat.card (commutator (G₂ ⧸ H₂)) := by
  let e := centralProduct_quotCenterMulEquiv hH₁ hH₂ θ
  rw [← natCard_commutator_prod, ← map_commutator_of_surjective e.toMonoidHom e.surjective]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv

/-- If `H₁ ≤ [G₁, G₁]` has order `p`, then `|[G, G]| = |[G₁, G₁]| · |[G₂/H₂, G₂/H₂]|`. -/
theorem natCard_commutator_centralProduct_of_le_left
    [H₁.Normal] [H₂.Normal] {p : ℕ} (hp1 : Nat.card H₁ = p) (hle : H₁ ≤ commutator G₁) :
    Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) =
      Nat.card (commutator G₁) * Nat.card (commutator (G₂ ⧸ H₂)) := by
  have hZle : centralProductCenter hH₁ hH₂ θ ≤ commutator (CentralProduct hH₁ hH₂ θ) := by
    rintro _ ⟨h₁, hh₁, rfl⟩; exact map_commutator_le (CentralProduct.inl hH₁ hH₂ θ) ⟨h₁, hle hh₁,
      rfl⟩
  rw [natCard_commutator_eq_prime_mul_quot ((natCard_centralProductCenter hH₁ hH₂ θ).trans hp1)
      hZle, natCard_commutator_quotCenter, ← mul_assoc,
        ← natCard_commutator_eq_prime_mul_quot hp1 hle]

/-- If `H₂ ≤ [G₂, G₂]` has order `p`, then `|[G, G]| = |[G₁/H₁, G₁/H₁]| · |[G₂, G₂]|`. -/
theorem natCard_commutator_centralProduct_of_le_right
    [H₁.Normal] [H₂.Normal] {p : ℕ} (hp1 : Nat.card H₁ = p) (hle : H₂ ≤ commutator G₂) :
    Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) =
      Nat.card (commutator (G₁ ⧸ H₁)) * Nat.card (commutator G₂) := by
  have hZle : centralProductCenter hH₁ hH₂ θ ≤ commutator (CentralProduct hH₁ hH₂ θ) := by
    rw [centralProductCenter_eq_map_inr]; rintro _ ⟨h₂, hh₂, rfl⟩
    exact map_commutator_le (CentralProduct.inr hH₁ hH₂ θ) ⟨h₂, hle hh₂, rfl⟩
  rw [natCard_commutator_eq_prime_mul_quot ((natCard_centralProductCenter hH₁ hH₂ θ).trans hp1)
      hZle, natCard_commutator_quotCenter, mul_left_comm,
    ← natCard_commutator_eq_prime_mul_quot ((Nat.card_congr θ.toEquiv.symm).trans hp1) hle]

/-- If neither `H₁ ≤ [G₁, G₁]` nor `H₂ ≤ [G₂, G₂]`, then `|[G, G]| = |[G₁, G₁]| · |[G₂, G₂]|`. -/
theorem natCard_commutator_centralProduct_of_not_le [Finite G₁] [Finite G₂]
    [H₁.Normal] [H₂.Normal] {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (h1 : ¬ H₁ ≤ commutator G₁) (h2 : ¬ H₂ ≤ commutator G₂) :
    Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) =
      Nat.card (commutator G₁) * Nat.card (commutator G₂) := by
  have hp2 : Nat.card H₂ = p := (Nat.card_congr θ.toEquiv.symm).trans hp1
  have hZnot : ¬ centralProductCenter hH₁ hH₂ θ ≤ commutator (CentralProduct hH₁ hH₂ θ) := by
    intro hle
    have hGcard : Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) =
        p * (Nat.card (commutator G₁) * Nat.card (commutator G₂)) := by
      rw [natCard_commutator_eq_prime_mul_quot ((natCard_centralProductCenter hH₁ hH₂ θ).trans hp1)
          hle, natCard_commutator_quotCenter, natCard_commutator_eq_quot_of_not_le hp hp1 h1,
        natCard_commutator_eq_quot_of_not_le hp hp2 h2]
    have hdvd := natCard_commutator_centralProduct_dvd hH₁ hH₂ θ; rw [hGcard] at hdvd
    have hpos : 0 < Nat.card (commutator G₁) * Nat.card (commutator G₂) :=
      mul_pos Nat.card_pos Nat.card_pos
    exact absurd hp.one_lt (by have :=
      Nat.le_of_mul_le_mul_right (by simpa using Nat.le_of_dvd hpos hdvd) hpos; omega)
  rw [natCard_commutator_eq_quot_of_not_le hp ((natCard_centralProductCenter hH₁ hH₂ θ).trans hp1)
      hZnot, natCard_commutator_quotCenter, natCard_commutator_eq_quot_of_not_le hp hp1 h1,
    natCard_commutator_eq_quot_of_not_le hp hp2 h2]

/-- If `|[Gᵢ, Gᵢ]| ∣ h(Gᵢ)` and `|[Gᵢ/Hᵢ, Gᵢ/Hᵢ]| ∣ h(Gᵢ/Hᵢ)` (as integer multiples in `ℚ`) for
`i = 1, 2`, then `|[G, G]| ∣ h(G)`. -/
theorem card_commutator_dvd_haradaNumber_centralProduct [Finite G₁] [Finite G₂]
    [H₁.Normal] [H₂.Normal] {p : ℕ} (hp : p.Prime) (hp1 : Nat.card H₁ = p)
    (h1 : ∃ n₁ : ℤ, Group.haradaNumber G₁ = Nat.card (commutator G₁) * n₁)
    (h2 : ∃ n₂ : ℤ, Group.haradaNumber G₂ = Nat.card (commutator G₂) * n₂)
    (hq1 : ∃ m₁ : ℤ, Group.haradaNumber (G₁ ⧸ H₁) = Nat.card (commutator (G₁ ⧸ H₁)) * m₁)
    (hq2 : ∃ m₂ : ℤ, Group.haradaNumber (G₂ ⧸ H₂) = Nat.card (commutator (G₂ ⧸ H₂)) * m₂) :
    ∃ n : ℤ, Group.haradaNumber (CentralProduct hH₁ hH₂ θ) =
      Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) * n := by
  obtain ⟨n₁, hn₁⟩ := h1; obtain ⟨n₂, hn₂⟩ := h2; obtain ⟨m₁, hm₁⟩ := hq1; obtain ⟨m₂, hm₂⟩ := hq2
  obtain ⟨k, hk⟩ := natCard_commutator_centralProduct_dvd hH₁ hH₂ θ
  set a₁ := orbitIndexCard hH₁ ⊥; set a₂ := orbitIndexCard hH₂ ⊥
  set b₁ := orbitIndexCard hH₁ H₁; set b₂ := orbitIndexCard hH₂ H₂
  have ha₁ : 1 ≤ a₁ := orbitIndexCard_bot_pos hH₁; have ha₂ : 1 ≤ a₂ := orbitIndexCard_bot_pos hH₂
  set c₁ : ℤ := Nat.card (commutator G₁) * n₁; set c₂ : ℤ := Nat.card (commutator G₂) * n₂
  set d₁ : ℤ := Nat.card (commutator (G₁ ⧸ H₁)) * m₁; set d₂ : ℤ :=
    Nat.card (commutator (G₂ ⧸ H₂)) * m₂
  refine ⟨(k : ℤ) * (n₁ * n₂) * ((p : ℤ) ^ (b₁ * b₂) * c₁ ^ (a₂ - 1) * c₂ ^ (a₁ - 1) *
    d₁ ^ b₂ * d₂ ^ b₁), ?_⟩
  rw [haradaNumber_centralProduct_rat hH₁ hH₂ θ hp hp1, hn₁, hn₂, hm₁, hm₂]
  have hs1 : (c₁ : ℚ) ^ a₂ = c₁ * (c₁ : ℚ) ^ (a₂ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha₂, pow_succ']
  have hs2 : (c₂ : ℚ) ^ a₁ = c₂ * (c₂ : ℚ) ^ (a₁ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ha₁, pow_succ']
  have hk_rat : (Nat.card (commutator G₁) : ℚ) * Nat.card (commutator G₂) =
      Nat.card (commutator (CentralProduct hH₁ hH₂ θ)) * (k : ℚ) := by exact_mod_cast hk
  dsimp only [c₁, c₂, d₁, d₂] at hs1 hs2 ⊢; push_cast at hs1 hs2 ⊢; rw [hs1, hs2]
  linear_combination (n₁ : ℚ) * n₂ * ((p : ℚ) ^ (b₁ * b₂) *
    ((Nat.card (commutator G₁) : ℚ) * n₁) ^ (a₂ - 1) *
    ((Nat.card (commutator G₂) : ℚ) * n₂) ^ (a₁ - 1) *
    ((Nat.card (commutator (G₁ ⧸ H₁)) : ℚ) * m₁) ^ b₂ *
    ((Nat.card (commutator (G₂ ⧸ H₂)) : ℚ) * m₂) ^ b₁) * hk_rat
end CentralProductCommutator

/-! #### Counterexample to the converse of `I(G : H)_H ≠ ∅ → H ≤ [G, G]` -/
private structure PluckerGroup (p : ℕ) where
  v : Fin 4 → ZMod p
  w : Fin 6 → ZMod p
private def pluckerCocycle {p : ℕ} (u v : Fin 4 → ZMod p) : Fin 6 → ZMod p
  | 0 => u 0 * v 1 | 1 => u 0 * v 2 | 2 => u 0 * v 3
  | 3 => u 1 * v 2 | 4 => u 1 * v 3 | 5 => u 2 * v 3
private theorem pluckerCocycle_add {p : ℕ} (u₁ u₂ v : Fin 4 → ZMod p) :
    pluckerCocycle (u₁ + u₂) v = pluckerCocycle u₁ v + pluckerCocycle u₂ v ∧
      pluckerCocycle v (u₁ + u₂) = pluckerCocycle v u₁ + pluckerCocycle v u₂ :=
  ⟨funext fun i ↦ by fin_cases i <;> simp [pluckerCocycle, add_mul],
   funext fun i ↦ by fin_cases i <;> simp [pluckerCocycle, mul_add]⟩
private theorem pluckerCocycle_zero {p : ℕ} (u : Fin 4 → ZMod p) :
    pluckerCocycle 0 u = 0 ∧ pluckerCocycle u 0 = 0 :=
  ⟨funext fun i ↦ by fin_cases i <;> simp [pluckerCocycle],
   funext fun i ↦ by fin_cases i <;> simp [pluckerCocycle]⟩
private theorem pluckerCocycle_neg {p : ℕ} (u v : Fin 4 → ZMod p) :
    pluckerCocycle (-u) v = -pluckerCocycle u v ∧ pluckerCocycle u (-v) = -pluckerCocycle u v :=
  ⟨funext fun i ↦ by fin_cases i <;> simp [pluckerCocycle],
   funext fun i ↦ by fin_cases i <;> simp [pluckerCocycle]⟩
private local instance instGroupPluckerGroup (p : ℕ) : Group (PluckerGroup p) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.v + b.v, a.w + b.w + pluckerCocycle a.v b.v⟩
  inv a := ⟨-a.v, -a.w + pluckerCocycle a.v a.v⟩
  mul_assoc := fun ⟨av, aw⟩ ⟨bv, bw⟩ ⟨cv, cw⟩ ↦ by
    change PluckerGroup.mk (av + bv + cv)
        (aw + bw + pluckerCocycle av bv + cw + pluckerCocycle (av + bv) cv) =
      PluckerGroup.mk (av + (bv + cv))
        (aw + (bw + cw + pluckerCocycle bv cv) + pluckerCocycle av (bv + cv))
    rw [PluckerGroup.mk.injEq, (pluckerCocycle_add _ _ _).1, (pluckerCocycle_add _ _ _).2]
    exact ⟨add_assoc _ _ _, by abel⟩
  one_mul := fun ⟨av, aw⟩ ↦ by
    change PluckerGroup.mk (0 + av) (0 + aw + pluckerCocycle 0 av) = ⟨av, aw⟩
    rw [zero_add, zero_add, (pluckerCocycle_zero av).1, add_zero]
  mul_one := fun ⟨av, aw⟩ ↦ by
    change PluckerGroup.mk (av + 0) (aw + 0 + pluckerCocycle av 0) = ⟨av, aw⟩
    rw [add_zero, add_zero, (pluckerCocycle_zero av).2, add_zero]
  inv_mul_cancel := fun ⟨av, aw⟩ ↦ by
    change PluckerGroup.mk (-av + av)
      (-aw + pluckerCocycle av av + aw + pluckerCocycle (-av) av) = ⟨0, 0⟩
    rw [PluckerGroup.mk.injEq, (pluckerCocycle_neg av av).1]; exact ⟨neg_add_cancel _, by abel⟩
private local instance instFinitePluckerGroup (p : ℕ) [NeZero p] : Finite (PluckerGroup p) :=
  Finite.of_equiv ((Fin 4 → ZMod p) × (Fin 6 → ZMod p))
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun a ↦ (a.v, a.w), fun _ ↦ rfl, fun _ ↦ rfl⟩
private theorem plucker_commutator {p : ℕ} (a b : PluckerGroup p) :
    ⁅a, b⁆ = ⟨0, pluckerCocycle a.v b.v - pluckerCocycle b.v a.v⟩ := by
  cases a with | mk u w₁ => cases b with | mk v w₂ =>
  change PluckerGroup.mk (u + v + -u + -v) (w₁ + w₂ + pluckerCocycle u v +
    (-w₁ + pluckerCocycle u u) + pluckerCocycle (u + v) (-u) + (-w₂ + pluckerCocycle v v) +
    pluckerCocycle (u + v + -u) (-v)) = _
  rw [PluckerGroup.mk.injEq, (pluckerCocycle_add _ _ _).1, (pluckerCocycle_add _ _ _).1,
    (pluckerCocycle_add _ _ _).1, (pluckerCocycle_neg _ _).2, (pluckerCocycle_neg _ _).2,
    (pluckerCocycle_neg _ _).2, (pluckerCocycle_neg _ _).2, (pluckerCocycle_neg _ _).2,
    (pluckerCocycle_neg _ _).1]; exact ⟨by abel, by abel⟩

/-- Counterexample to the converse of `I(G : H)_H ≠ ∅ → H ≤ [G, G]`: for every prime `p`, there
exists a finite group `G` and a central subgroup `H ≤ Z(G)` of order `p` with `H ≤ [G, G]` yet
`|I(G : H)_H| = 0`. -/
theorem exists_prime_center_le_commutator_orbitIndexCard_eq_zero {p : ℕ} (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G) (_ : H.Normal)
      (hH : H ≤ Subgroup.center G),
      Nat.card H = p ∧ H ≤ commutator G ∧ orbitIndexCard hH H = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  let z₀ : PluckerGroup p := ⟨0, ![1, 0, 0, 0, 0, 1]⟩
  have hz₀_center : z₀ ∈ Subgroup.center (PluckerGroup p) :=
    Subgroup.mem_center_iff.mpr fun ⟨u, w⟩ ↦ (PluckerGroup.mk.injEq ..).mpr
      ⟨add_zero _ |>.trans (zero_add _).symm,
       by dsimp only; rw [(pluckerCocycle_zero u).1, (pluckerCocycle_zero u).2]; abel⟩
  let H : Subgroup (PluckerGroup p) := Subgroup.zpowers z₀
  have hH_le : H ≤ Subgroup.center (PluckerGroup p) := Subgroup.zpowers_le.mpr hz₀_center
  have _ : H.Normal := Subgroup.normal_of_le_center hH_le
  have hz₀_pow : ∀ n : ℕ, z₀ ^ n = ⟨0, (n : ZMod p) • ![1, 0, 0, 0, 0, 1]⟩ := fun n ↦ by
    induction n with
    | zero => change PluckerGroup.mk 0 0 = _; simp
    | succ k ih =>
      rw [pow_succ, ih]; change PluckerGroup.mk (0 + 0)
        ((k : ZMod p) • ![1, 0, 0, 0, 0, 1] + ![1, 0, 0, 0, 0, 1] + pluckerCocycle 0 0) = _
      rw [add_zero, (pluckerCocycle_zero 0).1, add_zero, Nat.cast_succ, add_smul, one_smul]
  have hz₀_comm : z₀ ∈ commutator (PluckerGroup p) := by
    let e0 : PluckerGroup p := ⟨![1, 0, 0, 0], 0⟩; let e1 : PluckerGroup p := ⟨![0, 1, 0, 0], 0⟩
    let e2 : PluckerGroup p := ⟨![0, 0, 1, 0], 0⟩; let e3 : PluckerGroup p := ⟨![0, 0, 0, 1], 0⟩
    rw [← show ⁅e0, e1⁆ * ⁅e2, e3⁆ = z₀ by
      rw [plucker_commutator, plucker_commutator]
      change PluckerGroup.mk (0 + 0) ((pluckerCocycle e0.v e1.v - pluckerCocycle e1.v e0.v) +
        (pluckerCocycle e2.v e3.v - pluckerCocycle e3.v e2.v) + pluckerCocycle 0 0) =
        PluckerGroup.mk 0 ![1, 0, 0, 0, 0, 1]
      rw [add_zero, (pluckerCocycle_zero 0).1, add_zero]
      congr 1; funext i; fin_cases i <;> simp [pluckerCocycle, e0, e1, e2, e3]]
    exact Subgroup.mul_mem _
      (_root_.commutator_def (PluckerGroup p) ▸ Subgroup.commutator_mem_commutator trivial trivial)
      (_root_.commutator_def (PluckerGroup p) ▸ Subgroup.commutator_mem_commutator trivial trivial)
  refine ⟨PluckerGroup p, inferInstance, inferInstance, H, Subgroup.normal_of_le_center hH_le,
    hH_le, ?_, Subgroup.zpowers_le.mpr hz₀_comm, ?_⟩
  · rw [Nat.card_zpowers]; exact orderOf_eq_prime
      (by rw [hz₀_pow, ZMod.natCast_self, zero_smul]; rfl)
      fun h1 ↦ one_ne_zero (congrFun (congrArg PluckerGroup.w h1) 0 : (1 : ZMod p) = 0)
  · rw [orbitIndexCard_def, Nat.card_eq_zero]; left; refine ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H u
    rw [← ConjClasses.map_mk, orbitAnnZ_map_mk] at hq
    obtain ⟨a, ha⟩ := eq_commutator_of_mem_annZ hH_le (by rw [hq]; exact Subgroup.mem_zpowers z₀)
    rw [plucker_commutator] at ha; have hw := congrArg PluckerGroup.w ha.symm
    have h0 : g.v 0 * a.v 1 - a.v 0 * g.v 1 = 1 := congrFun hw 0
    have h1 : g.v 0 * a.v 2 - a.v 0 * g.v 2 = 0 := congrFun hw 1
    have h2 : g.v 0 * a.v 3 - a.v 0 * g.v 3 = 0 := congrFun hw 2
    have h5 : g.v 2 * a.v 3 - a.v 2 * g.v 3 = 1 := congrFun hw 5
    exact one_ne_zero (show (1 : ZMod p) = 0 by
      linear_combination -h0 * (g.v 2 * a.v 3 - a.v 2 * g.v 3) - h5 +
        h1 * (g.v 1 * a.v 3 - a.v 1 * g.v 3) - h2 * (g.v 1 * a.v 2 - a.v 1 * g.v 2))

/-- Non-abelian central-product non-vacuity witness for `haradaNumber_centralProduct_rat` and
`card_commutator_dvd_haradaNumber_centralProduct` with `G₁ = G₂ = DihedralGroup 4`,
`H₁ = H₂ = Subgroup.center (DihedralGroup 4)` of order `p = 2`, and `θ = MulEquiv.refl _`. -/
theorem centralProduct_dihedralGroup_four_witness :
    let Z := Subgroup.center (DihedralGroup 4)
    let hZ : Z ≤ Subgroup.center (DihedralGroup 4) := le_refl Z
    let θ : Z ≃* Z := MulEquiv.refl Z
    let G := CentralProduct hZ hZ θ
    ¬ IsMulCommutative G ∧ Nat.Prime 2 ∧ Nat.card Z = 2 ∧
      Group.haradaNumber G =
        (2 : ℚ) ^ (orbitIndexCard hZ Z * orbitIndexCard hZ Z) *
          Group.haradaNumber (DihedralGroup 4) ^ orbitIndexCard hZ ⊥ *
          Group.haradaNumber (DihedralGroup 4) ^ orbitIndexCard hZ ⊥ *
          Group.haradaNumber (DihedralGroup 4 ⧸ Z) ^ orbitIndexCard hZ Z *
          Group.haradaNumber (DihedralGroup 4 ⧸ Z) ^ orbitIndexCard hZ Z ∧
      (∃ n : ℤ, Group.haradaNumber G = Nat.card (commutator G) * n) := by
  intro Z hZ θ G
  have hD4 : IsExtraspecialPGroup 2 (DihedralGroup 4) := isExtraspecialPGroup_two_dihedralGroup_four
  have hpZ : Nat.card Z = 2 := (isExtraspecialPGroup_iff.mp hD4).2.2.2
  have hcommD4 : Nat.card (commutator (DihedralGroup 4)) = 2 := by
    rw [(isExtraspecialPGroup_iff.mp hD4).2.2.1, hpZ]
  have _ : IsMulCommutative (DihedralGroup 4 ⧸ Z) := hD4.isMulCommutative_quotient_center
  have hq_bot : commutator (DihedralGroup 4 ⧸ Z) = ⊥ :=
    eq_bot_iff.mpr ((_root_.commutator_def (DihedralGroup 4 ⧸ Z)).symm ▸
      Subgroup.commutator_le.mpr fun a _ b _ ↦ Subgroup.mem_bot.mpr
        (by rw [commutatorElement_def, mul_comm' a b, mul_inv_cancel_right, mul_inv_cancel]))
  have h1 : ∃ n₁ : ℤ, Group.haradaNumber (DihedralGroup 4) =
      Nat.card (commutator (DihedralGroup 4)) * n₁ :=
    ⟨2, by rw [Group.haradaNumber_dihedralGroup_four, hcommD4]; norm_num⟩
  have hq1 : ∃ m₁ : ℤ, Group.haradaNumber (DihedralGroup 4 ⧸ Z) =
      Nat.card (commutator (DihedralGroup 4 ⧸ Z)) * m₁ :=
    ⟨1, by rw [Group.haradaNumber_eq_one_of_isMulCommutative, hq_bot, Subgroup.card_bot]; norm_num⟩
  exact ⟨(Group.CentralProduct.isExtraspecialPGroup hD4 hD4 θ).not_isMulCommutative,
    Nat.prime_two, hpZ, haradaNumber_centralProduct_rat hZ hZ θ Nat.prime_two hpZ,
    card_commutator_dvd_haradaNumber_centralProduct hZ hZ θ Nat.prime_two hpZ h1 h1 hq1 hq1⟩

end Papers.arxiv_2408_16242
