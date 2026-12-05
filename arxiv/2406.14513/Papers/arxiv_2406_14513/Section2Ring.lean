module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section2Ghost
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Section 2 (Part 1b): Mark Homomorphism, Ring Structure, and Characteristic-Zero Isomorphism

This module continues the formalization of Section 2 of Benjamín García and Alberto G.
Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`):

1. The $R$-linear mark homomorphism $\rho_G : B_R^A(G) \to \widetilde{B_R^A}(G)$ (`markLinearMap`,
   `markAlgHom`) and its upper-triangular diagonal evaluation `ghostCoeff_ghostBasis_of_le`.
2. Injectivity of $\rho_G$ when $R$ is additively torsion-free (`markLinearMap_injective`,
   `markAlgHom_injective`).
3. Full commutative ring and $R$-algebra structures (`instCommRingFiberedBurnsideAlgebra`,
   `instAlgebraFiberedBurnsideAlgebra`) on `FiberedBurnsideAlgebra R G A` for any finite group $G$,
   commutative group $A$, and commutative ring $R$.
4. Annihilation of $\mathrm{Coker}(\rho_{\mathbb{Z}})$ by $|G|$ and the characteristic-zero
   isomorphism $\rho_{\mathbb{K}} : B_{\mathbb{K}}^A(G) \xrightarrow{\sim}
   \widetilde{B_{\mathbb{K}}^A}(G)$ follow in `Papers.arxiv_2406_14513.Section2Iso`.

## Main declarations

- `markLinearMap`, `markLinearMap_mul`, `ghostCoeff_ghostBasis_of_le`, `markLinearMap_injective`:
  linearity, multiplicativity, diagonal evaluation, and torsion-free injectivity of $\rho_G$.
- `instCommRingFiberedBurnsideAlgebra`, `instAlgebraFiberedBurnsideAlgebra`: commutative ring and
  $R$-algebra structures on $B_R^A(G)$.
- `markAlgHom`, `markAlgHom_injective`: $R$-algebra mark homomorphism and torsion-free injectivity.

## Source correspondence

- `main.tex` (`\S 2`, lines 180–194):
  - `markLinearMap`, `markAlgHom`: $\rho_G : B_R^A(G) \to \widetilde{B_R^A}(G)$.
  - `instCommRingFiberedBurnsideAlgebra`, `instAlgebraFiberedBurnsideAlgebra`: commutative ring
    and $R$-algebra structure of $B_R^A(G)$ and $B^A(G)$.
  - `markAlgHom_injective`: injectivity of $\rho_G$ over additively torsion-free rings.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

section MarkHomRing

variable {R : Type*} {G : Type u} {A : Type v} [CommRing R] [Group G] [Finite G] [CommGroup A]

/-! ### 1. Linearity, Multiplicativity, and Torsion-Free Injectivity of $\rho_G$ -/

variable (R G A) in
/-- The $R$-linear mark map $\rho_G : B_R^A(G) \to_R \widetilde{B_R^A}(G)$ sending
$\sum_o c_o o \mapsto \sum_o c_o \rho_G(o)$. -/
noncomputable def markLinearMap :
    FiberedBurnsideAlgebra R G A →ₗ[R] GhostRing R G A where
  toFun a := ∑ o ∈ a.support, a.coeff o • ghostBasis R o
  map_add' a b := by
    classical
    have ha : ∑ o ∈ a.support ∪ b.support, a.coeff o • ghostBasis R o =
        ∑ o ∈ a.support, a.coeff o • ghostBasis R o := by
      refine (Finset.sum_subset Finset.subset_union_left fun o _ hnot ↦ ?_).symm
      rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_smul]
    have hb : ∑ o ∈ a.support ∪ b.support, b.coeff o • ghostBasis R o =
        ∑ o ∈ b.support, b.coeff o • ghostBasis R o := by
      refine (Finset.sum_subset Finset.subset_union_right fun o _ hnot ↦ ?_).symm
      rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_smul]
    have hab : ∑ o ∈ a.support ∪ b.support, (a + b).coeff o • ghostBasis R o =
        ∑ o ∈ (a + b).support, (a + b).coeff o • ghostBasis R o := by
      refine (Finset.sum_subset ?_ fun o _ hnot ↦ ?_).symm
      · intro o ho
        rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_add] at ho
        by_cases h1 : a.coeff o = 0
        · rw [h1, zero_add] at ho
          exact Finset.mem_union.mpr (Or.inr (FiberedBurnsideAlgebra.mem_support_iff.mpr ho))
        · exact Finset.mem_union.mpr (Or.inl (FiberedBurnsideAlgebra.mem_support_iff.mpr h1))
      · rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_smul]
    rw [← hab, ← ha, ← hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [FiberedBurnsideAlgebra.coeff_add, add_smul]
  map_smul' r a := by
    classical
    simp only [RingHom.id_apply]
    have hra : ∑ o ∈ a.support, (r • a).coeff o • ghostBasis R o =
        ∑ o ∈ (r • a).support, (r • a).coeff o • ghostBasis R o := by
      refine (Finset.sum_subset ?_ fun o _ hnot ↦ ?_).symm
      · intro o ho
        rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_smul] at ho
        exact FiberedBurnsideAlgebra.mem_support_iff.mpr (right_ne_zero_of_mul ho)
      · rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_smul]
    rw [← hra, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [FiberedBurnsideAlgebra.coeff_smul, mul_smul]

/-- Evaluating `markLinearMap` on a standard basis element `basis o`. -/
@[simp]
theorem markLinearMap_basis (o : SubcharacterOrbit G A) :
    markLinearMap R G A (FiberedBurnsideAlgebra.basis o) = ghostBasis R o := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · change ∑ o' ∈ (FiberedBurnsideAlgebra.basis (R := R) o).support,
        (FiberedBurnsideAlgebra.basis (R := R) o).coeff o' • ghostBasis R o' = ghostBasis R o
    rw [FiberedBurnsideAlgebra.support_basis, Finset.sum_singleton,
      FiberedBurnsideAlgebra.coeff_basis_self, one_smul]

/-- `markLinearMap` sends $1 = [G, 1]_G$ to $1 \in \widetilde{B_R^A}(G)$. -/
@[simp]
theorem markLinearMap_one : markLinearMap R G A 1 = 1 := by
  rw [FiberedBurnsideAlgebra.one_def, markLinearMap_basis, ghostBasis_top]

/-- `markLinearMap` preserves multiplication in $B_R^A(G)$. -/
theorem markLinearMap_mul (a b : FiberedBurnsideAlgebra R G A) :
    markLinearMap R G A (a * b) = markLinearMap R G A a * markLinearMap R G A b := by
  classical
  conv_lhs =>
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b]
  have h1 : ((∑ o ∈ a.support, a.coeff o • (FiberedBurnsideAlgebra.basis o :
      FiberedBurnsideAlgebra R G A)) *
      (∑ o' ∈ b.support, b.coeff o' • (FiberedBurnsideAlgebra.basis o' :
        FiberedBurnsideAlgebra R G A))) =
      ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support,
        (a.coeff o₁ * b.coeff o₂) • FiberedBurnsideAlgebra.basisMul o₁ o₂ := by
    rw [FiberedBurnsideAlgebra.mul_def]
    have hl : (∑ o ∈ a.support, a.coeff o • (FiberedBurnsideAlgebra.basis o :
        FiberedBurnsideAlgebra R G A)).toFinsupp = a.toFinsupp :=
      congrArg FiberedBurnsideAlgebra.toFinsupp
        (FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a)
    have hr : (∑ o' ∈ b.support, b.coeff o' • (FiberedBurnsideAlgebra.basis o' :
        FiberedBurnsideAlgebra R G A)).toFinsupp = b.toFinsupp :=
      congrArg FiberedBurnsideAlgebra.toFinsupp
        (FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b)
    rw [hl, hr]
    rfl
  rw [h1, map_sum]
  simp_rw [map_sum, map_smul]
  have hbasis : ∀ o₁ o₂ : SubcharacterOrbit G A,
      markLinearMap R G A (FiberedBurnsideAlgebra.basisMul o₁ o₂) =
        ghostBasis R o₁ * ghostBasis R o₂ := by
    intro o₁ o₂
    induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
    induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
    have hcoeff : ∀ o : SubcharacterOrbit G A,
        (FiberedBurnsideAlgebra.basisMul (R := R) (SubcharacterOrbit.mk p₁)
            (SubcharacterOrbit.mk p₂)).coeff o =
          ((FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
            (SubcharacterOrbit.mk p₂)).coeff o : R) := by
      intro o
      rw [FiberedBurnsideAlgebra.basisMul_mk, FiberedBurnsideAlgebra.basisMul_mk,
        FiberedBurnsideAlgebra.coeff_sum, FiberedBurnsideAlgebra.coeff_sum]
      simp [FiberedBurnsideAlgebra.coeff_basis]
    have hsupp : (FiberedBurnsideAlgebra.basisMul (R := R) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).support ⊆
        (FiberedBurnsideAlgebra.basisMul (R := ℤ) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).support := by
      intro o ho
      rw [FiberedBurnsideAlgebra.mem_support_iff, hcoeff] at ho
      rw [FiberedBurnsideAlgebra.mem_support_iff]
      intro h0; exact ho (by simp [h0])
    change ∑ o ∈ (FiberedBurnsideAlgebra.basisMul (R := R) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).support,
        (FiberedBurnsideAlgebra.basisMul (R := R) (SubcharacterOrbit.mk p₁)
          (SubcharacterOrbit.mk p₂)).coeff o • ghostBasis R o = _
    rw [Finset.sum_subset hsupp (fun o _ hnot ↦ by
      rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_smul])]
    rw [Finset.sum_congr rfl fun o _ ↦ by convert congrArg (· • ghostBasis R o) (hcoeff o)]
    simp_rw [Int.cast_smul_eq_zsmul]
    exact ghostBasis_basisMul (R := R) (SubcharacterOrbit.mk p₁) (SubcharacterOrbit.mk p₂)
  simp_rw [hbasis]
  conv_rhs =>
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, map_sum, map_sum]
  simp_rw [map_smul, markLinearMap_basis, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
  refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]

/-- Diagonal evaluation of `ghostBasis R o'` at a representative $p$ of $o$: zero when
$o'.\mathrm{subgroupCard} \le \lvert p.\mathrm{subgroup} \rvert$ and $o' \ne o$, and
$[N_G(p) : H]$ when $o' = o$. -/
theorem ghostCoeff_ghostBasis_of_le [DecidableEq (SubcharacterOrbit G A)]
    (p : Subcharacter G A) (o' : SubcharacterOrbit G A)
    (hle : o'.subgroupCard ≤ Nat.card p.subgroup) :
    ghostCoeff (ghostBasis R o') p =
      if o' = SubcharacterOrbit.mk p then (p.subgroup.relIndex p.stabilizer : R) else 0 := by
  classical
  induction o' using SubcharacterOrbit.ind with | h q =>
  rw [SubcharacterOrbit.subgroupCard_mk] at hle
  change (pairMark (R := R) q p.subgroup).coeff p.hom = _
  rw [coeff_pairMark]
  by_cases ho : SubcharacterOrbit.mk q = SubcharacterOrbit.mk p
  · split_ifs
    obtain ⟨g0, hg0⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp ho
    have hq : q = g0⁻¹ • p := eq_inv_smul_iff.mpr hg0
    let g : G := g0⁻¹
    change (markMultiplicity p q : R) = _
    rw [hq]
    have hmult : markMultiplicity p (g • p) = p.subgroup.relIndex p.stabilizer := by
      rw [markMultiplicity_def]
      have hcard : Nat.card {c : G ⧸ (g • p).subgroup //
          ∃ (x : G), QuotientGroup.mk x = c ∧
            ∃ (h : p.subgroup ≤ MulAut.conj x • (g • p).subgroup),
              (Subcharacter.conjHom x (g • p).hom).comp (Subgroup.inclusion h) = p.hom} =
          Nat.card (p.stabilizer ⧸ p.subgroup.subgroupOf p.stabilizer) := by
        refine Nat.card_congr
          { toFun := fun ⟨c, _⟩ ↦
              Quotient.liftOn' c
                (fun x : G ↦
                  if hx : x * g ∈ p.stabilizer then
                    (QuotientGroup.mk ⟨x * g, hx⟩ :
                      p.stabilizer ⧸ p.subgroup.subgroupOf p.stabilizer)
                  else 1)
                (fun x₁ x₂ hrel ↦ by
                  rw [QuotientGroup.leftRel_apply] at hrel
                  have hmem : (x₁ * g)⁻¹ * (x₂ * g) ∈ p.subgroup := by
                    change x₁⁻¹ * x₂ ∈ MulAut.conj g • p.subgroup at hrel
                    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hrel
                    simpa [mul_assoc] using hrel
                  have hiff : x₁ * g ∈ p.stabilizer ↔ x₂ * g ∈ p.stabilizer := by
                    have hsub_le : p.subgroup ≤ p.stabilizer :=
                      Subcharacter.subgroup_le_stabilizer p
                    have h12 : x₂ * g = (x₁ * g) * ((x₁ * g)⁻¹ * (x₂ * g)) := by group
                    rw [h12]
                    exact ⟨fun h1 ↦ p.stabilizer.mul_mem h1 (hsub_le hmem),
                      fun h2 ↦ by
                        have hmul := p.stabilizer.mul_mem h2 (p.stabilizer.inv_mem (hsub_le hmem))
                        have hback : (x₁ * g) * ((x₁ * g)⁻¹ * (x₂ * g)) *
                            ((x₁ * g)⁻¹ * (x₂ * g))⁻¹ = x₁ * g := by group
                        rwa [hback] at hmul⟩
                  by_cases hx1 : x₁ * g ∈ p.stabilizer
                  · have hx2 : x₂ * g ∈ p.stabilizer := hiff.mp hx1
                    split_ifs
                    rw [QuotientGroup.eq]
                    exact hmem
                  · have hx2 : x₂ * g ∉ p.stabilizer := mt hiff.mpr hx1
                    split_ifs
                    rfl)
            invFun := fun s ↦
              ⟨Quotient.liftOn' s
                (fun u : p.stabilizer ↦ (QuotientGroup.mk (u.1 * g⁻¹) : G ⧸ (g • p).subgroup))
                (fun u₁ u₂ hrel ↦ by
                  rw [QuotientGroup.leftRel_apply] at hrel
                  have hm : u₁.1⁻¹ * u₂.1 ∈ p.subgroup := Subgroup.mem_subgroupOf.mp hrel
                  rw [QuotientGroup.eq]
                  change (u₁.1 * g⁻¹)⁻¹ * (u₂.1 * g⁻¹) ∈ MulAut.conj g • p.subgroup
                  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
                  simpa [mul_assoc] using hm),
               by
                induction s using QuotientGroup.induction_on with | H u =>
                refine ⟨u.1 * g⁻¹, rfl, ?_, ?_⟩
                · rw [Subcharacter.smul_subgroup, ← mul_smul, ← map_mul, inv_mul_cancel_right]
                  exact ((Subcharacter.mem_stabilizer_iff'.mp u.2).1).symm.le
                · ext ⟨y, hy⟩
                  simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion,
                    Subcharacter.conjHom_apply, Subcharacter.smul_hom_apply]
                  have hu := Subcharacter.mem_stabilizer_iff'.mp u.2
                  have hy' : u.1⁻¹ * y * u.1 ∈ p.subgroup := by
                    have hconj : y ∈ MulAut.conj u.1 • p.subgroup := hu.1.symm ▸ hy
                    simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hconj
                  have heq : (⟨g⁻¹ * ((u.1 * g⁻¹)⁻¹ * y * (u.1 * g⁻¹)) * g, by
                      simpa [mul_assoc] using hy'⟩ : p.subgroup) = ⟨u.1⁻¹ * y * u.1, hy'⟩ :=
                    Subtype.ext (by group)
                  rw [heq]
                  exact hu.2 y hy hy'⟩
            left_inv := fun ⟨c, hc⟩ ↦ by
              induction c using QuotientGroup.induction_on with | H x =>
              rcases hc with ⟨x', hxx', hsub, hhom⟩
              have hrel := QuotientGroup.eq.mp hxx'
              have hxg : x * g ∈ p.stabilizer := by
                have hx'g : x' * g ∈ p.stabilizer := by
                  rw [Subcharacter.mem_stabilizer_iff]
                  have hsub' : MulAut.conj (x' * g) • p.subgroup = p.subgroup := by
                    have hle : p.subgroup ≤ MulAut.conj (x' * g) • p.subgroup := by
                      rw [map_mul, mul_smul]; exact hsub
                    have hcard_conj :
                        Nat.card (MulAut.conj (x' * g) • p.subgroup : Subgroup G) =
                          Nat.card p.subgroup :=
                      Subgroup.IsConjugate.card_eq
                        ⟨(x' * g)⁻¹,
                          by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
                    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_conj])).symm
                  refine Subcharacter.ext hsub' fun y hy1 hy2 ↦ ?_
                  have happ := DFunLike.congr_fun hhom ⟨y, hy2⟩
                  simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion,
                    Subcharacter.conjHom_apply, Subcharacter.smul_hom_apply] at happ
                  rw [Subcharacter.smul_hom_apply]
                  have heq : (⟨g⁻¹ * (x'⁻¹ * y * x') * g, by
                      simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy1⟩ :
                      p.subgroup) =
                      ⟨(x' * g)⁻¹ * y * (x' * g), by
                        simpa [mul_assoc] using
                          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy1⟩ :=
                    Subtype.ext (by group)
                  rw [heq] at happ
                  exact happ
                rw [Subcharacter.smul_subgroup,
                  Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hrel
                have heq : x * g = (x' * g) * (g⁻¹ * (x'⁻¹ * x) * g) := by group
                rw [heq]
                exact p.stabilizer.mul_mem hx'g (Subcharacter.subgroup_le_stabilizer p hrel)
              apply Subtype.ext
              dsimp only [Quotient.liftOn'_mk]
              split_ifs
              simp
            right_inv := fun s ↦ by
              induction s using QuotientGroup.induction_on with | H u =>
              dsimp only [Quotient.liftOn'_mk]
              have hu' : u.1 * g⁻¹ * g ∈ p.stabilizer := by simp
              split_ifs
              congr 1; ext; simp }
      rw [hcard]; rfl
    rw [hmult]
  · split_ifs
    suffices markMultiplicity p q = 0 by simp [this]
    rw [markMultiplicity_def, Nat.card_eq_zero]
    left; refine ⟨fun ⟨_, g, _, hsub, hhom⟩ ↦ ho ?_⟩
    rw [SubcharacterOrbit.mk_eq_mk_iff]
    refine ⟨g, ?_⟩
    have hcard_conj :
        Nat.card (MulAut.conj g • q.subgroup : Subgroup G) = Nat.card q.subgroup :=
      Subgroup.IsConjugate.card_eq
        ⟨g⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
    have hsub_eq : p.subgroup = MulAut.conj g • q.subgroup :=
      Subgroup.eq_of_le_of_card_ge hsub (by rw [hcard_conj]; exact hle)
    refine Subcharacter.ext hsub_eq.symm fun y hy1 hy2 ↦ ?_
    have happ := DFunLike.congr_fun hhom ⟨y, hy2⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply,
      Subcharacter.smul_hom_apply] at happ ⊢
    exact happ

/-- Injectivity of the mark map $\rho_G : B_R^A(G) \to \widetilde{B_R^A}(G)$ whenever $R$ is
additively torsion-free (`IsAddTorsionFree R`). -/
theorem markLinearMap_injective [IsAddTorsionFree R] :
    Function.Injective (markLinearMap R G A) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hsupp : a.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h ↦ hne (FiberedBurnsideAlgebra.ext_coeff fun o ↦
      not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr (h ▸ Finset.notMem_empty o))))
  obtain ⟨o₀, ho₀_mem, ho₀_max⟩ := Finset.exists_max_image a.support
    (fun o ↦ o.subgroupCard) hsupp
  let q₀ : Subcharacter G A := o₀.out
  let _ : Finite q₀.stabilizer := Subtype.finite
  have hcoeff := congrArg (fun x ↦ ghostCoeff x q₀) ha
  rw [ghostCoeff_zero] at hcoeff
  change ((∑ o ∈ a.support, a.coeff o • ghostBasis R o).1 q₀.subgroup).coeff q₀.hom = 0
    at hcoeff
  have hsum :
      ((∑ o ∈ a.support, a.coeff o • ghostBasis R o).1 q₀.subgroup).coeff q₀.hom =
        ∑ o ∈ a.support, a.coeff o * ghostCoeff (ghostBasis R o) q₀ := by
    have hcoe : ((∑ o ∈ a.support, a.coeff o • ghostBasis R o : GhostRing R G A) :
        ∀ H : Subgroup G, MonoidAlgebra R (H →* A)) =
        ∑ o ∈ a.support, a.coeff o • (ghostBasis R o).1 :=
      map_sum (GhostRing R G A).val _ _
    have hsum_eval : ∀ s : Finset (SubcharacterOrbit G A),
        ((∑ o ∈ s, a.coeff o • (ghostBasis R o).1) q₀.subgroup).coeff q₀.hom =
          ∑ o ∈ s, ((a.coeff o • (ghostBasis R o).1) q₀.subgroup).coeff q₀.hom :=
      fun s ↦ Finset.induction_on s (by simp) fun x s hx _ ↦ by simp [Finset.sum_insert hx]
    rw [hcoe]
    exact hsum_eval a.support
  rw [hsum, Finset.sum_eq_single o₀] at hcoeff
  · have hdiag := ghostCoeff_ghostBasis_of_le (R := R) q₀ o₀ (by
      rw [← SubcharacterOrbit.mk_out o₀]; rfl)
    split_ifs at hdiag with heq
    · rw [hdiag] at hcoeff
      have hrel_ne : (q₀.subgroup.relIndex q₀.stabilizer : ℕ) ≠ 0 := by
        have hpos : 0 < q₀.subgroup.relIndex q₀.stabilizer := by
          rw [Subgroup.relIndex, Subgroup.index, Nat.card_pos_iff]
          exact ⟨⟨1⟩, Quotient.finite _⟩
        exact hpos.ne'
      have ha0 : a.coeff o₀ = 0 := by
        have hnsmul : (q₀.subgroup.relIndex q₀.stabilizer) • a.coeff o₀ = 0 := by
          rw [nsmul_eq_mul, mul_comm]; exact hcoeff
        exact (nsmul_eq_zero_iff_right hrel_ne).mp hnsmul
      exact FiberedBurnsideAlgebra.mem_support_iff.mp ho₀_mem ha0
    · exact absurd (SubcharacterOrbit.mk_out o₀).symm heq
  · intro o ho hne_o
    have hle : o.subgroupCard ≤ Nat.card q₀.subgroup := by
      have h1 : o.subgroupCard ≤ (SubcharacterOrbit.mk q₀).subgroupCard := by
        rw [SubcharacterOrbit.mk_out]; exact ho₀_max o ho
      simpa using h1
    rw [ghostCoeff_ghostBasis_of_le (R := R) q₀ o hle]
    split_ifs with heq
    · exact absurd (heq.trans (SubcharacterOrbit.mk_out o₀)) hne_o
    · rw [mul_zero]
  · intro hnot; exact absurd ho₀_mem hnot

/-! ### 2. Commutative Ring and $R$-Algebra Structure on $B_R^A(G)$ -/

lemma basisMul_comm_int (o₁ o₂ : SubcharacterOrbit G A) :
    FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂ =
      FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₁ := by
  apply markLinearMap_injective
  rw [← FiberedBurnsideAlgebra.basis_mul_basis, ← FiberedBurnsideAlgebra.basis_mul_basis,
    markLinearMap_mul, markLinearMap_mul, mul_comm]

lemma basisMul_assoc_int (o₁ o₂ o₃ : SubcharacterOrbit G A) :
    (FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideRing G A) *
        FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃ =
      FiberedBurnsideAlgebra.basis o₁ *
        (FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃) := by
  apply markLinearMap_injective
  simp only [markLinearMap_mul, mul_assoc]

lemma coeff_basisMul_cast (o₁ o₂ o : SubcharacterOrbit G A) :
    (FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂).coeff o =
      ((FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).coeff o : R) := by
  classical
  induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
  induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
  rw [FiberedBurnsideAlgebra.basisMul_mk, FiberedBurnsideAlgebra.basisMul_mk,
    FiberedBurnsideAlgebra.coeff_sum, FiberedBurnsideAlgebra.coeff_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [FiberedBurnsideAlgebra.coeff_basis]
  split_ifs <;> simp

lemma basisMul_comm (o₁ o₂ : SubcharacterOrbit G A) :
    FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂ =
      FiberedBurnsideAlgebra.basisMul (R := R) o₂ o₁ := by
  refine FiberedBurnsideAlgebra.ext_coeff fun o ↦ ?_
  rw [coeff_basisMul_cast, coeff_basisMul_cast (o₁ := o₂) (o₂ := o₁), basisMul_comm_int]

lemma mul_zero_alg (a : FiberedBurnsideAlgebra R G A) : a * 0 = 0 := by
  simp [FiberedBurnsideAlgebra.mul_def]

lemma zero_mul_alg (a : FiberedBurnsideAlgebra R G A) : 0 * a = 0 := by
  simp [FiberedBurnsideAlgebra.mul_def]

lemma mul_add_alg (a b c : FiberedBurnsideAlgebra R G A) :
    a * (b + c) = a * b + a * c := by
  rw [FiberedBurnsideAlgebra.mul_def, FiberedBurnsideAlgebra.mul_def,
    FiberedBurnsideAlgebra.mul_def, FiberedBurnsideAlgebra.toFinsupp_add, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun o₁ r₁ ↦ ?_
  exact Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ _ _ ↦ by rw [mul_add, add_smul])

lemma add_mul_alg (a b c : FiberedBurnsideAlgebra R G A) :
    (a + b) * c = a * c + b * c := by
  rw [FiberedBurnsideAlgebra.mul_def, FiberedBurnsideAlgebra.mul_def,
    FiberedBurnsideAlgebra.mul_def, FiberedBurnsideAlgebra.toFinsupp_add]
  exact Finsupp.sum_add_index'
    (fun _ ↦ by simp)
    (fun _ _ _ ↦ by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, add_smul])

lemma smul_mul_alg (r : R) (a b : FiberedBurnsideAlgebra R G A) :
    (r • a) * b = r • (a * b) := by
  rw [FiberedBurnsideAlgebra.mul_def, FiberedBurnsideAlgebra.mul_def,
    FiberedBurnsideAlgebra.toFinsupp_smul]
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun o₁ r₁ ↦ ?_
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun o₂ _ ↦ by simp only [smul_eq_mul, mul_assoc, mul_smul]

lemma mul_smul_alg (r : R) (a b : FiberedBurnsideAlgebra R G A) :
    a * (r • b) = r • (a * b) := by
  rw [FiberedBurnsideAlgebra.mul_def, FiberedBurnsideAlgebra.mul_def,
    FiberedBurnsideAlgebra.toFinsupp_smul, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun o₁ r₁ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun o₂ _ ↦ by simp only [smul_eq_mul, mul_left_comm, mul_smul]

private lemma finset_sum_mul_alg {ι : Type*} (s : Finset ι)
    (f : ι → FiberedBurnsideAlgebra R G A) (b : FiberedBurnsideAlgebra R G A) :
    (∑ i ∈ s, f i) * b = ∑ i ∈ s, f i * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul_alg]
  | insert a s ha ih => simp [Finset.sum_insert ha, add_mul_alg, ih]

private lemma mul_finset_sum_alg {ι : Type*} (a : FiberedBurnsideAlgebra R G A)
    (s : Finset ι) (f : ι → FiberedBurnsideAlgebra R G A) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_alg]
  | insert x s hx ih => simp [Finset.sum_insert hx, mul_add_alg, ih]

lemma basisMul_assoc (o₁ o₂ o₃ : SubcharacterOrbit G A) :
    (FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
        FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃ =
      FiberedBurnsideAlgebra.basis o₁ *
        (FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃) := by
  classical
  refine FiberedBurnsideAlgebra.ext_coeff fun o ↦ ?_
  have hZ := congrArg (fun x : FiberedBurnsideRing G A ↦ (x.coeff o : R))
    (basisMul_assoc_int o₁ o₂ o₃)
  have hLR :
      ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
        FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃).coeff o =
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂).support,
        (FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := R) x o₃).coeff o := by
    have hsum := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis
      (FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂)
    conv_lhs => rw [FiberedBurnsideAlgebra.basis_mul_basis, ← hsum]
    rw [finset_sum_mul_alg, FiberedBurnsideAlgebra.coeff_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_mul_alg, FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.coeff_smul]
  have hLZ :
      ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideRing G A) *
        FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃).coeff o =
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).support,
        (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := ℤ) x o₃).coeff o := by
    have hsum := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis
      (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂)
    conv_lhs => rw [FiberedBurnsideAlgebra.basis_mul_basis, ← hsum]
    rw [finset_sum_mul_alg, FiberedBurnsideAlgebra.coeff_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_mul_alg, FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.coeff_smul]
  have hRR :
      ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
        (FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃)).coeff o =
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := R) o₂ o₃).support,
        (FiberedBurnsideAlgebra.basisMul (R := R) o₂ o₃).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := R) o₁ x).coeff o := by
    have hsum := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis
      (FiberedBurnsideAlgebra.basisMul (R := R) o₂ o₃)
    conv_lhs => rw [FiberedBurnsideAlgebra.basis_mul_basis, ← hsum]
    rw [mul_finset_sum_alg, FiberedBurnsideAlgebra.coeff_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_smul_alg, FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.coeff_smul]
  have hRZ :
      ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideRing G A) *
        (FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃)).coeff o =
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃).support,
        (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ x).coeff o := by
    have hsum := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis
      (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃)
    conv_lhs => rw [FiberedBurnsideAlgebra.basis_mul_basis, ← hsum]
    rw [mul_finset_sum_alg, FiberedBurnsideAlgebra.coeff_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_smul_alg, FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.coeff_smul]
  rw [hLR, hRR]
  rw [hLZ, hRZ, Int.cast_sum, Int.cast_sum] at hZ
  have hsupp1 : (FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂).support ⊆
      (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).support := by
    intro x hx
    rw [FiberedBurnsideAlgebra.mem_support_iff, coeff_basisMul_cast] at hx
    rw [FiberedBurnsideAlgebra.mem_support_iff]
    intro h0; exact hx (by simp [h0])
  have hsupp2 : (FiberedBurnsideAlgebra.basisMul (R := R) o₂ o₃).support ⊆
      (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃).support := by
    intro x hx
    rw [FiberedBurnsideAlgebra.mem_support_iff, coeff_basisMul_cast] at hx
    rw [FiberedBurnsideAlgebra.mem_support_iff]
    intro h0; exact hx (by simp [h0])
  rw [Finset.sum_subset hsupp1 (fun x _ hnot ↦ by
    rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_mul]),
    Finset.sum_subset hsupp2 (fun x _ hnot ↦ by
    rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_mul])]
  have hL_eq :
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).support,
        (FiberedBurnsideAlgebra.basisMul (R := R) o₁ o₂).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := R) x o₃).coeff o =
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).support,
        (((FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ o₂).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := ℤ) x o₃).coeff o : ℤ) : R) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Int.cast_mul]; congr 1 <;> exact coeff_basisMul_cast _ _ _
  have hR_eq :
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃).support,
        (FiberedBurnsideAlgebra.basisMul (R := R) o₂ o₃).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := R) o₁ x).coeff o =
      ∑ x ∈ (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃).support,
        (((FiberedBurnsideAlgebra.basisMul (R := ℤ) o₂ o₃).coeff x *
          (FiberedBurnsideAlgebra.basisMul (R := ℤ) o₁ x).coeff o : ℤ) : R) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Int.cast_mul]; congr 1 <;> exact coeff_basisMul_cast _ _ _
  rw [hL_eq, hR_eq]
  exact hZ

lemma mul_comm_alg (a b : FiberedBurnsideAlgebra R G A) : a * b = b * a := by
  classical
  have ha := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a
  have hb := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b
  calc a * b
    _ = (∑ o₁ ∈ a.support, a.coeff o₁ • FiberedBurnsideAlgebra.basis o₁) *
          (∑ o₂ ∈ b.support, b.coeff o₂ • FiberedBurnsideAlgebra.basis o₂) := by
        nth_rw 1 [← ha, ← hb]
    _ = ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support,
          (a.coeff o₁ * b.coeff o₂) • FiberedBurnsideAlgebra.basisMul o₁ o₂ := by
        rw [finset_sum_mul_alg]
        refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
        rw [mul_finset_sum_alg]
        refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
        rw [smul_mul_alg, mul_smul_alg, ← mul_smul, FiberedBurnsideAlgebra.basis_mul_basis]
    _ = ∑ o₂ ∈ b.support, ∑ o₁ ∈ a.support,
          (b.coeff o₂ * a.coeff o₁) • FiberedBurnsideAlgebra.basisMul o₂ o₁ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o₂ _ ↦ Finset.sum_congr rfl fun o₁ _ ↦ ?_
        rw [mul_comm (a.coeff o₁), basisMul_comm]
    _ = (∑ o₂ ∈ b.support, b.coeff o₂ • FiberedBurnsideAlgebra.basis o₂) *
          (∑ o₁ ∈ a.support, a.coeff o₁ • FiberedBurnsideAlgebra.basis o₁) := by
        rw [finset_sum_mul_alg]
        refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
        rw [mul_finset_sum_alg]
        refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
        rw [smul_mul_alg, mul_smul_alg, ← mul_smul, FiberedBurnsideAlgebra.basis_mul_basis]
    _ = b * a := by rw [ha, hb]

lemma mul_assoc_alg (a b c : FiberedBurnsideAlgebra R G A) :
    a * b * c = a * (b * c) := by
  classical
  have ha := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a
  have hb := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b
  have hc := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis c
  calc a * b * c
    _ = (∑ o₁ ∈ a.support, a.coeff o₁ • FiberedBurnsideAlgebra.basis o₁) *
          (∑ o₂ ∈ b.support, b.coeff o₂ • FiberedBurnsideAlgebra.basis o₂) *
          (∑ o₃ ∈ c.support, c.coeff o₃ • FiberedBurnsideAlgebra.basis o₃) := by
        nth_rw 1 [← ha, ← hb, ← hc]
    _ = ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support, ∑ o₃ ∈ c.support,
          (a.coeff o₁ * b.coeff o₂ * c.coeff o₃) •
            ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
              FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃) := by
        rw [finset_sum_mul_alg, finset_sum_mul_alg]
        refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
        conv_lhs => arg 1; rw [mul_finset_sum_alg]
        rw [finset_sum_mul_alg]
        refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
        rw [mul_finset_sum_alg]
        refine Finset.sum_congr rfl fun o₃ _ ↦ ?_
        calc ((a.coeff o₁ • FiberedBurnsideAlgebra.basis o₁) *
                (b.coeff o₂ • FiberedBurnsideAlgebra.basis o₂)) *
              (c.coeff o₃ • FiberedBurnsideAlgebra.basis o₃)
          _ = (a.coeff o₁ • (b.coeff o₂ •
                ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
                  FiberedBurnsideAlgebra.basis o₂))) *
                (c.coeff o₃ • FiberedBurnsideAlgebra.basis o₃) := by
              conv_lhs => arg 1; rw [smul_mul_alg, mul_smul_alg]
          _ = (a.coeff o₁ * b.coeff o₂ * c.coeff o₃) •
                ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
                  FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃) := by
              rw [smul_mul_alg, smul_mul_alg, mul_smul_alg, ← mul_smul, ← mul_smul]
    _ = ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support, ∑ o₃ ∈ c.support,
          (a.coeff o₁ * (b.coeff o₂ * c.coeff o₃)) •
            ((FiberedBurnsideAlgebra.basis o₁ : FiberedBurnsideAlgebra R G A) *
              (FiberedBurnsideAlgebra.basis o₂ * FiberedBurnsideAlgebra.basis o₃)) := by
        refine Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦
          Finset.sum_congr rfl fun o₃ _ ↦ ?_
        rw [mul_assoc, basisMul_assoc]
    _ = (∑ o₁ ∈ a.support, a.coeff o₁ • FiberedBurnsideAlgebra.basis o₁) *
          ((∑ o₂ ∈ b.support, b.coeff o₂ • FiberedBurnsideAlgebra.basis o₂) *
            (∑ o₃ ∈ c.support, c.coeff o₃ • FiberedBurnsideAlgebra.basis o₃)) := by
        have h23 :
            (∑ o₂ ∈ b.support, b.coeff o₂ • FiberedBurnsideAlgebra.basis o₂) *
              (∑ o₃ ∈ c.support, c.coeff o₃ • FiberedBurnsideAlgebra.basis o₃) =
            ∑ o₂ ∈ b.support, ∑ o₃ ∈ c.support,
              (b.coeff o₂ * c.coeff o₃) •
                ((FiberedBurnsideAlgebra.basis o₂ : FiberedBurnsideAlgebra R G A) *
                  FiberedBurnsideAlgebra.basis o₃) := by
          rw [finset_sum_mul_alg]
          refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
          rw [mul_finset_sum_alg]
          refine Finset.sum_congr rfl fun o₃ _ ↦ ?_
          rw [smul_mul_alg, mul_smul_alg, ← mul_smul]
        rw [h23, finset_sum_mul_alg]
        refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
        rw [mul_finset_sum_alg]
        refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
        rw [mul_finset_sum_alg]
        refine Finset.sum_congr rfl fun o₃ _ ↦ ?_
        rw [smul_mul_alg, mul_smul_alg, ← mul_smul]
    _ = a * (b * c) := by rw [ha, hb, hc]

lemma one_mul_alg (a : FiberedBurnsideAlgebra R G A) : 1 * a = a := by
  have ha := FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a
  calc 1 * a
    _ = (1 : FiberedBurnsideAlgebra R G A) *
          ∑ o ∈ a.support, a.coeff o • FiberedBurnsideAlgebra.basis o := by nth_rw 1 [← ha]
    _ = ∑ o ∈ a.support, a.coeff o • FiberedBurnsideAlgebra.basis o := by
        rw [mul_finset_sum_alg]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [mul_smul_alg, FiberedBurnsideAlgebra.one_mul_basis]
    _ = a := ha

lemma mul_one_alg (a : FiberedBurnsideAlgebra R G A) : a * 1 = a := by
  rw [mul_comm_alg, one_mul_alg]

/-- Commutative ring structure on `FiberedBurnsideAlgebra R G A` for any finite group $G$,
commutative group $A$, and commutative ring $R$. -/
noncomputable instance instCommRingFiberedBurnsideAlgebra :
    CommRing (FiberedBurnsideAlgebra R G A) where
  mul_assoc := mul_assoc_alg
  one_mul := one_mul_alg
  mul_one := mul_one_alg
  left_distrib := mul_add_alg
  right_distrib := add_mul_alg
  zero_mul := zero_mul_alg
  mul_zero := mul_zero_alg
  mul_comm := mul_comm_alg

/-- Commutative $R$-algebra structure on `FiberedBurnsideAlgebra R G A`. -/
noncomputable instance instAlgebraFiberedBurnsideAlgebra :
    Algebra R (FiberedBurnsideAlgebra R G A) :=
  Algebra.ofModule smul_mul_alg mul_smul_alg

variable (R G A) in
/-- The mark homomorphism $\rho_G : B_R^A(G) \to_{R\text{-alg}} \widetilde{B_R^A}(G)$ as an
$R$-algebra homomorphism. -/
noncomputable def markAlgHom :
    FiberedBurnsideAlgebra R G A →ₐ[R] GhostRing R G A :=
  AlgHom.ofLinearMap (markLinearMap R G A) markLinearMap_one markLinearMap_mul

/-- Evaluating `markAlgHom` on a standard basis element `basis o`. -/
@[simp]
theorem markAlgHom_basis (o : SubcharacterOrbit G A) :
    markAlgHom R G A (FiberedBurnsideAlgebra.basis o) = ghostBasis R o :=
  markLinearMap_basis o

/-- `markAlgHom` is injective whenever $R$ is additively torsion-free (`IsAddTorsionFree R`). -/
theorem markAlgHom_injective [IsAddTorsionFree R] :
    Function.Injective (markAlgHom R G A) :=
  markLinearMap_injective

/-! ### 3. Cokernel Annihilation by $|G|$ and Characteristic-Zero Isomorphism -/

/-- Finite set of subcharacter orbits supporting a ghost element $x \in \widetilde{B_R^A}(G)$. -/
noncomputable def ghostSupport (x : GhostRing R G A) : Finset (SubcharacterOrbit G A) :=
  let _ := Classical.decEq (SubcharacterOrbit G A)
  let _ := Fintype.ofFinite (Subgroup G)
  Finset.univ.biUnion fun H : Subgroup G ↦
    (x.1 H).coeff.support.image fun φ : H →* A ↦ SubcharacterOrbit.mk ⟨H, φ⟩

/-- Any subcharacter $p$ with `ghostCoeff x p ≠ 0` has orbit in `ghostSupport x`. -/
lemma mem_ghostSupport_of_ghostCoeff_ne_zero {x : GhostRing R G A} {p : Subcharacter G A}
    (hp : ghostCoeff x p ≠ 0) : SubcharacterOrbit.mk p ∈ ghostSupport x := by
  let _ := Classical.decEq (SubcharacterOrbit G A)
  let _ := Fintype.ofFinite (Subgroup G)
  rw [ghostSupport, Finset.mem_biUnion]
  refine ⟨p.subgroup, Finset.mem_univ _, Finset.mem_image.mpr ⟨p.hom, ?_, rfl⟩⟩
  exact Finsupp.mem_support_iff.mpr hp

lemma ghostCoeff_ghostBasis_eq_zero_of_lt (p : Subcharacter G A)
    (o' : SubcharacterOrbit G A) (hlt : o'.subgroupCard < Nat.card p.subgroup) :
    ghostCoeff (ghostBasis R o') p = 0 := by
  induction o' using SubcharacterOrbit.ind with | h q =>
  rw [SubcharacterOrbit.subgroupCard_mk] at hlt
  change (pairMark (R := R) q p.subgroup).coeff p.hom = 0
  rw [coeff_pairMark]
  suffices markMultiplicity p q = 0 by simp [this]
  rw [markMultiplicity_def, Nat.card_eq_zero]
  left; refine ⟨fun ⟨_, g, _, hsub, _⟩ ↦ ?_⟩
  have hcard_le : Nat.card p.subgroup ≤ Nat.card (MulAut.conj g • q.subgroup : Subgroup G) :=
    Subgroup.card_le_of_le hsub
  have hcard_eq :
      Nat.card (MulAut.conj g • q.subgroup : Subgroup G) = Nat.card q.subgroup :=
    Subgroup.IsConjugate.card_eq
      ⟨g⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
  omega

end MarkHomRing

end Papers.arxiv_2406_14513
