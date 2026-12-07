module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section2Ring

/-!
# Section 2 (Part 1c): Cokernel Torsion Bound and Characteristic-Zero Mark Isomorphism

This module completes the ring-theoretic properties of the mark homomorphism from Section 2 of
Benjamín García and Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
cyclic fiber groups* (`arXiv:2406.14513`):

1. **Cokernel torsion bound** (`card_group_smul_mem_range_markAlgHom`): $|G|$ annihilates
   $\mathrm{Coker}(\rho_G : B^A(G) \to \widetilde{B^A}(G))$ via Möbius inversion on the subgroup
   lattice of $G$.
2. **Characteristic-zero isomorphism** (`markAlgEquiv`): when $\mathbb{K}$ is a field of
   characteristic zero, $\rho_{\mathbb{K}} : B_{\mathbb{K}}^A(G) \xrightarrow{\sim}
   \widetilde{B_{\mathbb{K}}^A}(G)$ is a $\mathbb{K}$-algebra isomorphism.

## Main declarations

- `card_group_smul_mem_range_markAlgHom`: $|G| \cdot x \in \mathrm{range}(\rho_G)$ for every
  $x \in \widetilde{B^A}(G)$.
- `markAlgEquiv`: $\mathbb{K}$-algebra isomorphism
  `FiberedBurnsideAlgebra K G A ≃ₐ[K] GhostRing K G A` when `[CharZero K]`.

## Source correspondence

- `main.tex` (`\S 2`, lines 187–194):
  - `card_group_smul_mem_range_markAlgHom`: $\mathrm{Coker}(\rho)$ is a torsion group annihilated
    by $|G|$.
  - `markAlgEquiv`: when $R = \mathbb{K}$ is a field of characteristic zero,
    $\rho : B_{\mathbb{K}}^A(G) \xrightarrow{\sim} \widetilde{B_{\mathbb{K}}^A}(G)$ is an
    isomorphism.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2406_14513

open RepresentationTheory

universe u v

section MarkIso

variable {R : Type*} {G : Type u} {A : Type v}
  [CommRing R] [Group G] [Finite G] [CommGroup A]

private lemma relIndex_stabilizer_eq_of_mk_eq {p q : Subcharacter G A}
    (h : SubcharacterOrbit.mk p = SubcharacterOrbit.mk q) :
    p.subgroup.relIndex p.stabilizer = q.subgroup.relIndex q.stabilizer := by
  have hsub : Nat.card p.subgroup = Nat.card q.subgroup := by
    have := congrArg SubcharacterOrbit.subgroupCard h
    simpa [SubcharacterOrbit.subgroupCard_mk] using this
  have hstab : Nat.card p.stabilizer = Nat.card q.stabilizer := by
    have := congrArg SubcharacterOrbit.stabilizerCard h
    simpa [SubcharacterOrbit.stabilizerCard_mk] using this
  have hp := Subgroup.relIndex_mul_card p.subgroup p.stabilizer
  have hq := Subgroup.relIndex_mul_card q.subgroup q.stabilizer
  rw [inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer p), hsub] at hp
  rw [inf_eq_left.mpr (Subcharacter.subgroup_le_stabilizer q)] at hq
  exact Nat.mul_right_cancel Nat.card_pos (hp.trans (hstab.trans hq.symm))

/-- Inductive triangular lifting lemma for `markAlgHom`: when every orbit's stabilizer index
$[N_G(p) : H]$ is invertible in $R$, every element of `GhostRing R G A` lies in the range of
`markAlgHom R G A`. -/
lemma exists_lift_ghost_unit
    (hs : ∀ o : SubcharacterOrbit G A, ∃ c : R,
      c * (o.out.subgroup.relIndex o.out.stabilizer : R) = 1) :
    ∀ (m : ℕ) (x : GhostRing R G A),
      (∀ p : Subcharacter G A, ghostCoeff x p ≠ 0 → Nat.card p.subgroup ≤ m) →
      ∃ a : FiberedBurnsideAlgebra R G A, markAlgHom R G A a = x := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have hx0 : x = 0 := GhostRing.ext_coeff fun p ↦ by
      by_contra hp
      have hpos : 0 < Nat.card p.subgroup := Nat.card_pos
      have hle := hx p hp
      omega
    exact ⟨0, by simp [hx0]⟩
  | succ m ih =>
    intro x hx
    classical
    let S := (ghostSupport x).filter fun o : SubcharacterOrbit G A ↦ o.subgroupCard = m + 1
    let c : SubcharacterOrbit G A → R := fun o ↦
      ghostCoeff x o.out * Classical.choose (hs o)
    let a₀ : FiberedBurnsideAlgebra R G A := ∑ o ∈ S, c o • FiberedBurnsideAlgebra.basis o
    have hc_mul : ∀ o : SubcharacterOrbit G A,
        c o * (o.out.subgroup.relIndex o.out.stabilizer : R) = ghostCoeff x o.out := by
      intro o
      dsimp only [c]
      rw [mul_assoc, Classical.choose_spec (hs o), mul_one]
    let x' : GhostRing R G A := x - markAlgHom R G A a₀
    have hx' : ∀ p : Subcharacter G A, ghostCoeff x' p ≠ 0 → Nat.card p.subgroup ≤ m := by
      intro p hp
      by_contra hgt
      have hge : m + 1 ≤ Nat.card p.subgroup := by omega
      have hmark_p : ghostCoeff (markAlgHom R G A a₀) p =
          ∑ o ∈ S, c o * ghostCoeff (ghostBasis R o) p := by
        dsimp only [a₀]
        rw [map_sum]
        have hcoe : ((∑ o ∈ S, markAlgHom R G A (c o • FiberedBurnsideAlgebra.basis o) :
            GhostRing R G A) : ∀ H : Subgroup G, MonoidAlgebra R (H →* A)) =
            ∑ o ∈ S, (markAlgHom R G A (c o • FiberedBurnsideAlgebra.basis o)).1 :=
          map_sum (GhostRing R G A).val _ _
        change ((∑ o ∈ S, markAlgHom R G A (c o • FiberedBurnsideAlgebra.basis o)).1
          p.subgroup).coeff p.hom = _
        rw [hcoe, Finset.sum_apply]
        have hsum_eval : ∀ t : Finset (SubcharacterOrbit G A),
            ((∑ o ∈ t, (markAlgHom R G A (c o • FiberedBurnsideAlgebra.basis o)).1
              p.subgroup)).coeff p.hom =
              ∑ o ∈ t, ((markAlgHom R G A (c o • FiberedBurnsideAlgebra.basis o)).1
                p.subgroup).coeff p.hom :=
          fun t ↦ Finset.induction_on t (by simp) fun x t hx _ ↦ by simp [Finset.sum_insert hx]
        rw [hsum_eval]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [map_smul, markAlgHom_basis]; rfl
      by_cases heq : Nat.card p.subgroup = m + 1
      · have hdiag : ∀ o ∈ S, c o * ghostCoeff (ghostBasis R o) p =
            if o = SubcharacterOrbit.mk p then ghostCoeff x p else 0 := by
          intro o ho
          have ho_card : o.subgroupCard = m + 1 := (Finset.mem_filter.mp ho).2
          rw [ghostCoeff_ghostBasis_of_le (R := R) p o (by omega)]
          split_ifs with hop
          · subst hop
            have hrel_eq : p.subgroup.relIndex p.stabilizer =
                (SubcharacterOrbit.mk p).out.subgroup.relIndex
                  (SubcharacterOrbit.mk p).out.stabilizer :=
              relIndex_stabilizer_eq_of_mk_eq (SubcharacterOrbit.mk_out _).symm
            rw [hrel_eq, hc_mul (SubcharacterOrbit.mk p)]
            obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp
              (SubcharacterOrbit.mk_out (SubcharacterOrbit.mk p))
            conv_rhs => rw [← hg]
            exact (ghostCoeff_conj x g _).symm
          · simp
        dsimp only [x'] at hp
        rw [ghostCoeff_sub, hmark_p, Finset.sum_congr rfl hdiag] at hp
        by_cases hmemS : SubcharacterOrbit.mk p ∈ S
        · simp only [Finset.sum_ite_eq', hmemS, ↓reduceIte, sub_self, ne_eq, not_true_eq_false]
            at hp
        · simp only [Finset.sum_ite_eq', hmemS, ↓reduceIte, sub_zero] at hp
          apply hmemS
          exact Finset.mem_filter.mpr
            ⟨mem_ghostSupport_of_ghostCoeff_ne_zero hp, by simpa using heq⟩
      · have hgt2 : m + 1 < Nat.card p.subgroup := by omega
        have hxp0 : ghostCoeff x p = 0 := by
          by_contra hne0
          have := hx p hne0
          omega
        have hzero : ghostCoeff (markAlgHom R G A a₀) p = 0 := by
          rw [hmark_p]
          refine Finset.sum_eq_zero fun o ho ↦ ?_
          have ho_card : o.subgroupCard = m + 1 := (Finset.mem_filter.mp ho).2
          rw [ghostCoeff_ghostBasis_eq_zero_of_lt (R := R) p o (by omega), mul_zero]
        dsimp only [x'] at hp
        rw [ghostCoeff_sub, hxp0, hzero, sub_self] at hp
        exact hp rfl
    obtain ⟨a', ha'⟩ := ih x' hx'
    refine ⟨a₀ + a', ?_⟩
    rw [map_add, ha']
    dsimp only [x']
    exact add_sub_cancel _ _

private lemma card_subgroup_mul_markMultiplicity (q p : Subcharacter G A) :
    Nat.card p.subgroup * markMultiplicity q p =
      Nat.card {g : G // ∃ (h : q.subgroup ≤ MulAut.conj g • p.subgroup),
        (Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h) = q.hom} := by
  classical
  let _ := Fintype.ofFinite (G ⧸ p.subgroup)
  let _ := Fintype.ofFinite p.subgroup
  let _ := Fintype.ofFinite G
  let P : G → Prop := fun g ↦ ∃ (h : q.subgroup ≤ MulAut.conj g • p.subgroup),
    (Subcharacter.conjHom g p.hom).comp (Subgroup.inclusion h) = q.hom
  have hP_right : ∀ (g : G) (h : p.subgroup), P (g * h.1) ↔ P g := by
    intro g h
    have hconj : MulAut.conj (g * h.1) • p.subgroup = MulAut.conj g • p.subgroup := by
      rw [map_mul, mul_smul]
      congr 1
      ext y; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      refine ⟨fun hy ↦ ?_, fun hy ↦ by
        simpa [mul_assoc] using
          p.subgroup.mul_mem (p.subgroup.mul_mem (p.subgroup.inv_mem h.2) hy) h.2⟩
      have hy_eq : y = h.1 * (h.1⁻¹ * y * h.1) * h.1⁻¹ := by group
      rw [hy_eq]
      exact p.subgroup.mul_mem (p.subgroup.mul_mem h.2 (by simpa [mul_assoc] using hy))
        (p.subgroup.inv_mem h.2)
    refine ⟨fun ⟨hle, hhom⟩ ↦ ⟨hconj ▸ hle, ?_⟩, fun ⟨hle, hhom⟩ ↦ ⟨hconj.symm ▸ hle, ?_⟩⟩
    · ext ⟨x, hx⟩
      have hx_conj : g⁻¹ * x * g ∈ MulAut.conj h.1 • p.subgroup := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hx2 := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hle hx)
        simpa [mul_assoc, mul_inv_rev] using hx2
      have hx_in : g⁻¹ * x * g ∈ p.subgroup := by
        have hx1 : x ∈ MulAut.conj (g * h.1) • p.subgroup := hle hx
        rw [hconj] at hx1
        simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx1
      have htriv := Subcharacter.conjHom_triv_apply h.2 p.hom (g⁻¹ * x * g) hx_conj hx_in
      have happ := DFunLike.congr_fun hhom ⟨x, hx⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion,
        Subcharacter.conjHom_apply] at happ htriv ⊢
      refine htriv.symm.trans (happ.symm.trans ?_).symm
      exact congrArg p.hom (Subtype.ext (by group))
    · ext ⟨x, hx⟩
      have hx_conj : g⁻¹ * x * g ∈ MulAut.conj h.1 • p.subgroup := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hx2 := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hconj.symm ▸ hle hx)
        simpa [mul_assoc, mul_inv_rev] using hx2
      have hx_in : g⁻¹ * x * g ∈ p.subgroup := by
        simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hle hx)
      have htriv := Subcharacter.conjHom_triv_apply h.2 p.hom (g⁻¹ * x * g) hx_conj hx_in
      have happ := DFunLike.congr_fun hhom ⟨x, hx⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion,
        Subcharacter.conjHom_apply] at happ htriv ⊢
      refine (congrArg p.hom (Subtype.ext (by group))).trans (htriv.trans happ)
  let e : {c : G ⧸ p.subgroup // ∃ g : G, QuotientGroup.mk g = c ∧ P g} × p.subgroup ≃
      {g : G // P g} :=
    { toFun := fun ⟨⟨c, hc⟩, h⟩ ↦
        ⟨c.out * h.1, (hP_right c.out h).mpr (by
          rcases hc with ⟨g, hgc, hPg⟩
          have hrel : g⁻¹ * c.out ∈ p.subgroup :=
            QuotientGroup.eq.mp (hgc.trans c.out_eq'.symm)
          have heq : c.out = g * (g⁻¹ * c.out) := by group
          rw [heq]; exact (hP_right g ⟨g⁻¹ * c.out, hrel⟩).mpr hPg)⟩
      invFun := fun ⟨g, hg⟩ ↦
        ⟨⟨QuotientGroup.mk g, ⟨g, rfl, hg⟩⟩,
         ⟨(QuotientGroup.mk g : G ⧸ p.subgroup).out⁻¹ * g,
          QuotientGroup.eq.mp (QuotientGroup.mk g : G ⧸ p.subgroup).out_eq'⟩⟩
      left_inv := fun ⟨⟨c, _⟩, h⟩ ↦ by
        apply Prod.ext
        · apply Subtype.ext
          have h1 : (QuotientGroup.mk (c.out * h.1) : G ⧸ p.subgroup) =
              QuotientGroup.mk c.out := QuotientGroup.eq.mpr (by simp [h.2])
          exact h1.trans c.out_eq'
        · apply Subtype.ext
          have h1 : (QuotientGroup.mk (c.out * h.1) : G ⧸ p.subgroup) = c :=
            (QuotientGroup.eq.mpr (by simp [h.2])).trans c.out_eq'
          change (QuotientGroup.mk (c.out * h.1) : G ⧸ p.subgroup).out⁻¹ * (c.out * h.1) = h.1
          rw [h1]
          simp
      right_inv := fun ⟨g, _⟩ ↦ by
        apply Subtype.ext
        simp }
  rw [markMultiplicity_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, mul_comm, ← Fintype.card_prod]
  exact Fintype.card_congr e

/-- **Cokernel torsion bound**: $|G|$ annihilates
$\mathrm{Coker}(\rho_G : B^A(G) \to \widetilde{B^A}(G))$, i.e.
$|G| \cdot x \in \mathrm{range}(\rho_G)$ for every $x \in \widetilde{B^A}(G)$. -/
theorem card_group_smul_mem_range_markAlgHom (x : GhostRing ℤ G A) :
    (Nat.card G : ℤ) • x ∈ Set.range (markAlgHom ℤ G A) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ := Fintype.ofFinite G
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let a : FiberedBurnsideRing G A :=
    ∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
      if hLK : L ≤ K then
        (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ * (Nat.card L : ℤ)) •
          FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨L, ψ.comp (Subgroup.inclusion hLK)⟩)
      else 0
  let gHom (q : Subcharacter G A) : GhostRing ℤ G A →+ ℤ :=
    { toFun := fun y ↦ ghostCoeff y q, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  refine ⟨a, GhostRing.ext_coeff fun q ↦ ?_⟩
  have hmap : ghostCoeff (markAlgHom ℤ G A a) q =
      ∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
            ((Nat.card L *
              markMultiplicity q ⟨L, ψ.comp (Subgroup.inclusion hLK)⟩ : ℕ) : ℤ)
        else 0 := by
    change gHom q (markAlgHom ℤ G A a) = _
    dsimp only [a]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun ψ _ ↦
      Finset.sum_congr rfl fun L hL ↦ ?_
    have hLK0 : L ≤ K := Finset.mem_Iic.mp hL
    split_ifs
    change ghostCoeff (markAlgHom ℤ G A _) q = _
    rw [map_smul, markAlgHom_basis, ghostCoeff_smul]
    change (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ * (Nat.card L : ℤ)) *
      (pairMark (R := ℤ) ⟨L, ψ.comp (Subgroup.inclusion hLK0)⟩ q.subgroup).coeff q.hom = _
    rw [coeff_pairMark, Nat.cast_mul]
    ring
  rw [hmap]
  have hrewrite : ∀ (K : Subgroup G) (ψ : K →* A) (L : Subgroup G) (hLK : L ≤ K),
      ((Nat.card L *
        markMultiplicity q ⟨L, ψ.comp (Subgroup.inclusion hLK)⟩ : ℕ) : ℤ) =
        ∑ g : G, if (∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
          ψ.comp (Subgroup.inclusion (h.trans hLK)) =
            Subcharacter.conjHom g⁻¹ q.hom) then (1 : ℤ) else 0 := by
    intro K ψ L hLK
    rw [card_subgroup_mul_markMultiplicity (p := ⟨L, ψ.comp (Subgroup.inclusion hLK)⟩),
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    congr 2
    refine Finset.filter_congr fun g _ ↦ ?_
    constructor
    · rintro ⟨hle, hhom⟩
      have hle' : MulAut.conj g⁻¹ • q.subgroup ≤ L := by
        intro y hy
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv] at hy
        have hy2 := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hle hy)
        simpa [mul_assoc] using hy2
      refine ⟨hle', ?_⟩
      ext ⟨y, hy⟩
      have hy' : g * y * g⁻¹ ∈ q.subgroup := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv] at hy
        simpa [mul_assoc] using hy
      have happ := DFunLike.congr_fun hhom ⟨g * y * g⁻¹, hy'⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion,
        Subcharacter.conjHom_apply] at happ ⊢
      have harg : (Subgroup.inclusion (hle'.trans hLK)) ⟨y, hy⟩ =
          (Subgroup.inclusion hLK) ⟨g⁻¹ * (g * y * g⁻¹) * g,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hle hy')⟩ :=
        Subtype.ext (by simp only [Subgroup.coe_inclusion]; group)
      refine (congrArg ψ harg).trans (happ.trans ?_)
      exact congrArg q.hom (Subtype.ext (by group))
    · rintro ⟨hle', hhom'⟩
      have hle : q.subgroup ≤ MulAut.conj g • L := by
        intro z hz
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hz' : g⁻¹ * z * g ∈ MulAut.conj g⁻¹ • q.subgroup := by
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
          simpa [mul_assoc] using hz
        exact hle' hz'
      refine ⟨hle, ?_⟩
      ext ⟨z, hz⟩
      have hz' : g⁻¹ * z * g ∈ MulAut.conj g⁻¹ • q.subgroup := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
        simpa [mul_assoc] using hz
      have happ := DFunLike.congr_fun hhom' ⟨g⁻¹ * z * g, hz'⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion,
        Subcharacter.conjHom_apply] at happ ⊢
      refine (congrArg ψ (Subtype.ext rfl)).trans (happ.trans ?_)
      exact congrArg q.hom (Subtype.ext (by group))
  have hmap2 :
      (∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
            ((Nat.card L *
              markMultiplicity q ⟨L, ψ.comp (Subgroup.inclusion hLK)⟩ : ℕ) : ℤ)
        else 0) =
      ∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
            ∑ g : G, if (∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
              ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                Subcharacter.conjHom g⁻¹ q.hom) then (1 : ℤ) else 0
        else 0 := by
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun ψ _ ↦
      Finset.sum_congr rfl fun L hL ↦ ?_
    have hLK0 : L ≤ K := Finset.mem_Iic.mp hL
    rw [dite_eq_left_of_eq_true (eq_true hLK0), dite_eq_left_of_eq_true (eq_true hLK0),
      hrewrite K ψ L hLK0, Finset.mul_sum]
  rw [hmap2]
  have hpull_g : ∀ K : Subgroup G,
      (∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
            ∑ g : G, if (∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
              ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                Subcharacter.conjHom g⁻¹ q.hom) then (1 : ℤ) else 0
        else 0) =
      ∑ g : G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
            if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                  Subcharacter.conjHom g⁻¹ q.hom then (1 : ℤ) else 0
        else 0 := by
    intro K
    have h1 : ∀ ψ ∈ (x.1 K).coeff.support,
        (∑ L ∈ Finset.Iic K,
          if hLK : L ≤ K then
            (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
              ∑ g : G, if (∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                  Subcharacter.conjHom g⁻¹ q.hom) then (1 : ℤ) else 0
          else 0) =
        ∑ g : G, ∑ L ∈ Finset.Iic K,
          if hLK : L ≤ K then
            (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
              if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                  ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                    Subcharacter.conjHom g⁻¹ q.hom then (1 : ℤ) else 0
          else 0 := by
      intro ψ _
      have h2 :
          (∑ L ∈ Finset.Iic K,
            if hLK : L ≤ K then
              (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
                ∑ g : G, if (∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                  ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                    Subcharacter.conjHom g⁻¹ q.hom) then (1 : ℤ) else 0
            else 0) =
          ∑ L ∈ Finset.Iic K, ∑ g : G,
            if hLK : L ≤ K then
              (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
                if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                    ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                      Subcharacter.conjHom g⁻¹ q.hom then (1 : ℤ) else 0
            else 0 := by
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        split_ifs with hLK
        · exact Finset.mul_sum _ _ _
        · exact Finset.sum_const_zero.symm
      rw [h2]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun K _ ↦ hpull_g K]
  have hg_term : ∀ g : G,
      (∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
              ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                Subcharacter.conjHom g⁻¹ q.hom then
            IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ
          else 0
        else 0) = ghostCoeff x q := by
    intro g
    let U' : Subgroup G := MulAut.conj g⁻¹ • q.subgroup
    let η' : U' →* A := Subcharacter.conjHom g⁻¹ q.hom
    have hK : ∀ K : Subgroup G,
        (∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
          if hLK : L ≤ K then
            if ∃ (h : U' ≤ L),
                ψ.comp (Subgroup.inclusion (h.trans hLK)) = η' then
              IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ
            else 0
          else 0) =
          if U' = K then ghostCoeff x (g⁻¹ • q) else 0 := by
      intro K
      by_cases hUK : U' ≤ K
      · have hL_sum : ∀ ψ ∈ (x.1 K).coeff.support,
            (∑ L ∈ Finset.Iic K,
              if hLK : L ≤ K then
                if ∃ (h : U' ≤ L),
                    ψ.comp (Subgroup.inclusion (h.trans hLK)) = η' then
                  IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ
                else 0
              else 0) =
              (if ψ.comp (Subgroup.inclusion hUK) = η' then (x.1 K).coeff ψ else 0) *
                ∑ L ∈ Finset.Icc U' K, IncidenceAlgebra.mu ℤ L K := by
          intro ψ _
          by_cases hψ : ψ.comp (Subgroup.inclusion hUK) = η'
          · split_ifs
            have h1 : (∑ L ∈ Finset.Iic K,
                if hLK : L ≤ K then
                  if ∃ (h : U' ≤ L),
                      ψ.comp (Subgroup.inclusion (h.trans hLK)) = η' then
                    IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ
                  else 0
                else 0) =
                ∑ L ∈ Finset.Iic K,
                  if L ∈ Finset.Icc U' K then
                    IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ
                  else 0 := by
              refine Finset.sum_congr rfl fun L hL ↦ ?_
              have hLK0 : L ≤ K := Finset.mem_Iic.mp hL
              rw [dite_eq_left_of_eq_true (eq_true hLK0)]
              by_cases hcond : ∃ (h : U' ≤ L),
                  ψ.comp (Subgroup.inclusion (h.trans hLK0)) = η'
              · have hmemIcc : L ∈ Finset.Icc U' K := Finset.mem_Icc.mpr ⟨hcond.choose, hLK0⟩
                exact ite_congr (propext ⟨fun _ ↦ hmemIcc, fun _ ↦ hcond⟩)
                  (fun _ ↦ rfl) (fun _ ↦ rfl)
              · have hnotIcc : L ∉ Finset.Icc U' K := fun hm ↦
                  hcond ⟨(Finset.mem_Icc.mp hm).1, hψ⟩
                exact ite_congr (propext ⟨fun h ↦ absurd h hcond, fun h ↦ absurd h hnotIcc⟩)
                  (fun _ ↦ rfl) (fun _ ↦ rfl)
            rw [h1, ← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_bij (fun L _ ↦ L)
              (fun L hL ↦ (Finset.mem_filter.mp hL).2)
              (fun _ _ _ _ h ↦ h)
              (fun L hL ↦ ⟨L, Finset.mem_filter.mpr
                ⟨Finset.mem_Iic.mpr (Finset.mem_Icc.mp hL).2, hL⟩, rfl⟩)
              (fun _ _ ↦ mul_comm _ _)
          · split_ifs
            rw [zero_mul]
            refine Finset.sum_eq_zero fun L _ ↦ ?_
            split_ifs with hLK hcond
            · rcases hcond with ⟨_, hEq⟩; exact absurd hEq hψ
            · rfl
            · rfl
        have hmob : (∑ L ∈ Finset.Icc U' K, IncidenceAlgebra.mu ℤ L K) =
            if U' = K then 1 else 0 := by
          have hzm : ((IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ :
              IncidenceAlgebra ℤ (Subgroup G)) U' K) =
              (1 : IncidenceAlgebra ℤ (Subgroup G)) U' K := by
            rw [IncidenceAlgebra.zeta_mul_mu]
          rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hzm
          refine Eq.trans ?_ hzm
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          rw [IncidenceAlgebra.zeta_apply]
          split_ifs with hUL
          · exact (one_mul _).symm
          · exact absurd (Finset.mem_Icc.mp hL).1 hUL
        rw [Finset.sum_congr rfl hL_sum, ← Finset.sum_mul, hmob]
        split_ifs with hEq
        · subst hEq
          rw [mul_one]
          by_cases hmem : η' ∈ (x.1 U').coeff.support
          · rw [Finset.sum_eq_single η']
            · have hid : η'.comp (Subgroup.inclusion hUK) = η' := by ext y; rfl
              rw [ghostCoeff_def]
              simp [U', η', Subcharacter.smul_def, hid]
            · intro ψ _ hne; split_ifs with hψeq
              · exact absurd hψeq hne
              · rfl
            · intro hnot; exact absurd hmem hnot
          · have hzero : (x.1 U').coeff η' = 0 :=
              not_not.mp (mt Finsupp.mem_support_iff.mpr hmem)
            have hsum0 : (∑ ψ ∈ (x.1 U').coeff.support,
                if ψ.comp (Subgroup.inclusion hUK) = η' then (x.1 U').coeff ψ else 0) = 0 := by
              refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
              split_ifs with hψeq
              · have hψ_eq : ψ = η' := by
                  ext y
                  exact DFunLike.congr_fun hψeq y
                subst hψ_eq; exact absurd hψ hmem
              · rfl
            rw [hsum0, ghostCoeff_def]
            symm
            simpa [U', η', Subcharacter.smul_def] using hzero
        · rw [mul_zero]
      · have hne : U' ≠ K := fun h ↦ hUK h.le
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        refine Finset.sum_eq_zero fun ψ _ ↦ Finset.sum_eq_zero fun L _ ↦ ?_
        split_ifs with hLK hcond
        · rcases hcond with ⟨h1, _⟩
          exact absurd (h1.trans hLK) hUK
        · rfl
        · rfl
    rw [Finset.sum_congr rfl fun K _ ↦ hK K, Finset.sum_ite_eq Finset.univ U',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ U') h]
    exact ghostCoeff_conj x g⁻¹ q
  have hsum_g : (∑ g : G,
      ∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
        if hLK : L ≤ K then
          (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
            if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                  Subcharacter.conjHom g⁻¹ q.hom then (1 : ℤ) else 0
        else 0) =
      ∑ g : G, ghostCoeff x q := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hinner :
        (∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
          if hLK : L ≤ K then
            (IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ) *
              if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                  ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                    Subcharacter.conjHom g⁻¹ q.hom then (1 : ℤ) else 0
          else 0) =
        ∑ K : Subgroup G, ∑ ψ ∈ (x.1 K).coeff.support, ∑ L ∈ Finset.Iic K,
          if hLK : L ≤ K then
            if ∃ (h : MulAut.conj g⁻¹ • q.subgroup ≤ L),
                ψ.comp (Subgroup.inclusion (h.trans hLK)) =
                  Subcharacter.conjHom g⁻¹ q.hom then
              IncidenceAlgebra.mu ℤ L K * (x.1 K).coeff ψ
            else 0
          else 0 :=
      Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun ψ _ ↦
        Finset.sum_congr rfl fun L _ ↦ by split_ifs <;> ring
    rw [hinner, hg_term g]
  rw [Finset.sum_comm]
  rw [hsum_g, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, ghostCoeff_smul]

end MarkIso

/-- **Characteristic-zero isomorphism**: When $\mathbb{K}$ is a field of characteristic zero, the
extended mark homomorphism $\rho_{\mathbb{K}} : B_{\mathbb{K}}^A(G) \xrightarrow{\sim}
\widetilde{B_{\mathbb{K}}^A}(G)$ is a $\mathbb{K}$-algebra isomorphism. -/
noncomputable def markAlgEquiv (K : Type*) (G : Type u) (A : Type v)
    [Field K] [CharZero K] [Group G] [Finite G] [CommGroup A] :
    FiberedBurnsideAlgebra K G A ≃ₐ[K] GhostRing K G A := by
  refine AlgEquiv.ofBijective (markAlgHom K G A) ⟨markAlgHom_injective, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_lift_ghost_unit
    (fun o ↦
      have hdvd : o.out.subgroup.relIndex o.out.stabilizer ∣ Nat.card G :=
        (Subgroup.relIndex_dvd_card _ _).trans (Subgroup.card_subgroup_dvd_card _)
      ⟨(o.out.subgroup.relIndex o.out.stabilizer : K)⁻¹,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdvd Nat.card_pos).ne')⟩)
    (Nat.card G) x fun p _ ↦
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card p.subgroup)
  exact ⟨a, ha⟩

end Papers.arxiv_2406_14513
