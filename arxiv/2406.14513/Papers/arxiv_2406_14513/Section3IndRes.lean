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

public import Papers.arxiv_2406_14513.Section3Cyclic

import PaperLib.GroupTheory.Subgroup.MobiusIndex

/-!
# Section 3 (Part 3): Restriction and Induction on Cyclic Primitive Idempotents (Lemma 3.6)

This module formalizes Lemma 3.6 (`\thlabel{indresids}`, `main.tex`, lines 310–324) of
Benjamín García and Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
cyclic fiber groups* (`arXiv:2406.14513`):

1. `resAlgHom_cyclicPrimitiveIdempotent`:
   $\mathrm{res}^G_H(e^{G,n}_{H,h}) = \sum_{[H, u H^{[n]}]_G = [H, h H^{[n]}]_G} e^{H,n}_{H,u}$,
2. `indAlgMap_resAlgHom_cyclicPrimitiveIdempotent`:
   $\mathrm{ind}^G_H(\mathrm{res}^G_H(e^{G,n}_{H,h})) = [N_G(H) : H] \, e^{G,n}_{H,h}$,
3. `indAlgMap_cyclicPrimitiveIdempotent`:
   $\mathrm{ind}^G_H(e^{H,n}_{H,h}) = [N_G(H, h H^{[n]}) : H] \, e^{G,n}_{H,h}$.

## Main declarations

- `resAlgHom_cyclicPrimitiveIdempotent`
- `indAlgMap_resAlgHom_cyclicPrimitiveIdempotent`
- `indAlgMap_cyclicPrimitiveIdempotent`

## Source correspondence

- `main.tex` (`\S 3`, Lemma 3.6, `\thlabel{indresids}`,
  lines 310–324).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

section Lemma36

private lemma mapExponentResidual_mk' {G H : Type*} [Group G] [Group H]
    (f : G →* H) (n : ℕ) (g : G) :
    QuotientGroup.mapExponentResidual f n
        (QuotientGroup.mk' (Subgroup.exponentResidual G n) g) =
      QuotientGroup.mk' (Subgroup.exponentResidual H n) (f g) := rfl

private lemma mk'_out_eq {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (u : G ⧸ N) :
    QuotientGroup.mk' N (Quotient.out u) = u :=
  Quotient.out_eq' u

private lemma resGhostAlgHom_apply_val_coeff {R : Type*} {G : Type u} {A : Type v}
    [CommRing R] [Group G] [CommGroup A] (H : Subgroup G) (f : GhostRing R G A)
    (K : Subgroup H) :
    (resGhostAlgHom R H f).1 K =
      MonoidAlgebra.mapDomain (resGhostPrecompEquiv H K) (f.1 (K.map H.subtype)) := rfl

private lemma lift_mapDomain_resGhostPrecomp {R : Type*} {G : Type u} {A : Type v}
    [CommRing R] [Group G] [CommGroup A] (H : Subgroup G) (K : Subgroup H)
    (Φ : (K →* A) →* Rˣ) (f : MonoidAlgebra R (↥(K.map H.subtype) →* A)) :
    MonoidAlgebra.lift R R (K →* A) ((Units.coeHom R).comp Φ)
        (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H K) f) =
      MonoidAlgebra.lift R R (↥(K.map H.subtype) →* A)
        ((Units.coeHom R).comp (Φ.comp (resGhostPrecompEquiv H K).toMonoidHom)) f := by
  induction f using MonoidAlgebra.induction_on with
  | of ψ =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, one_smul, one_smul]
    rfl
  | add f₁ f₂ ih₁ ih₂ =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, ih₁, ih₂]
  | smul r f₁ ih =>
    rw [MonoidAlgebra.mapDomain_smul, map_smul, map_smul, ih]

lemma speciesAlgHom_resAlgHom (R : Type*) (G : Type u) (A : Type v)
    [CommRing R] [Group G] [Finite G] [CommGroup A]
    (H : Subgroup G) [Finite H] (q : DualSubcharacter H A R)
    (x : FiberedBurnsideAlgebra R G A) :
    speciesAlgHom R H A q (resAlgHom R H x) =
      speciesAlgHom R G A
        ⟨q.subgroup.map H.subtype,
          q.hom.comp (resGhostPrecompEquiv H q.subgroup).toMonoidHom⟩ x := by
  have hres : (resAlgHom (A := A) R H x : FiberedBurnsideAlgebra R H A) = resLinearMap R H x := rfl
  have hmark : ∀ {G' : Type u} [Group G'] [Finite G'] (y : FiberedBurnsideAlgebra R G' A),
      markAlgHom R G' A y = markLinearMap R G' A y := fun _ ↦ rfl
  rw [speciesAlgHom_apply, hres, hmark, markLinearMap_resLinearMap,
    ghostSpeciesAlgHom_apply, resGhostAlgHom_apply_val_coeff,
    speciesAlgHom_apply, ghostSpeciesAlgHom_apply, hmark]
  exact lift_mapDomain_resGhostPrecomp H q.subgroup q.hom
    ((markLinearMap R G A x).1 (q.subgroup.map H.subtype))

lemma cyclicSpeciesAlgHom_resAlgHom (K : Type*) (G : Type u)
    [Field K] [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) [Finite H] (L : Subgroup H) (l : L)
    (x : FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n)) :
    cyclicSpeciesAlgHom K H n L l (resAlgHom K H x) =
      cyclicSpeciesAlgHom K G n (L.map H.subtype)
        ⟨(l.1 : G), Subgroup.mem_map.mpr ⟨l.1, l.2, rfl⟩⟩ x := by
  rw [cyclicSpeciesAlgHom_def, cyclicSpeciesAlgHom_def, speciesAlgHom_resAlgHom]
  congr 1

private lemma ext_cyclicSpeciesAlgHom {K : Type*} {G : Type u} [Field K] [CharZero K]
    [Group G] [Finite G] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    {x y : FiberedBurnsideAlgebra K G ↥(Subgroup.nTorsion Kˣ n)}
    (h : ∀ (L : Subgroup G) (l : L),
      cyclicSpeciesAlgHom K G n L l x = cyclicSpeciesAlgHom K G n L l y) :
    x = y := by
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  apply (boltjeYilmaz_speciesAlgEquiv K G ↥(Subgroup.nTorsion Kˣ n)).injective
  ext o
  induction o using DualSubcharacterOrbit.ind with | h q =>
  rw [boltjeYilmaz_speciesAlgEquiv_apply_mk, boltjeYilmaz_speciesAlgEquiv_apply_mk]
  let p : CyclicDualPair G n := (cyclicDualPairEquivDualSubcharacter G K n).symm q
  have hp : cyclicDualPairEquivDualSubcharacter G K n p = q :=
    (cyclicDualPairEquivDualSubcharacter G K n).apply_symm_apply q
  rw [← hp]
  rcases p with ⟨L, c⟩
  induction c using QuotientGroup.induction_on with | H l =>
  have h1 := h L l
  rw [cyclicSpeciesAlgHom_def] at h1
  exact h1

private lemma top_cyclicDualPairOrbit_mk_eq_iff {H : Type*} [Group H] {n : ℕ}
    (c₁ c₂ : (⊤ : Subgroup H) ⧸ Subgroup.exponentResidual (⊤ : Subgroup H) n) :
    CyclicDualPairOrbit.mk (⟨(⊤ : Subgroup H), c₁⟩ : CyclicDualPair H n) =
      CyclicDualPairOrbit.mk ⟨(⊤ : Subgroup H), c₂⟩ ↔ c₁ = c₂ := by
  rw [CyclicDualPairOrbit.mk_eq_mk_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨1, by rw [h, one_smul]⟩⟩
  have hstab := CyclicDualPair.subgroup_le_stabilizer
    (⟨(⊤ : Subgroup H), c₁⟩ : CyclicDualPair H n) (Subgroup.mem_top k)
  rw [CyclicDualPair.mem_stabilizer_iff] at hstab
  exact eq_of_heq (CyclicDualPair.mk.inj (hstab.symm.trans hk)).2

private lemma cyclicDualPair_coset_eq {G : Type u} [Group G] {n : ℕ}
    {p q : CyclicDualPair G n} (hpq : p = q) (hsub : p.subgroup = q.subgroup) :
    QuotientGroup.mapExponentResidual (MulEquiv.subgroupCongr hsub).toMonoidHom n p.coset =
      q.coset := by
  subst hpq
  induction p.coset using QuotientGroup.induction_on with | H k =>
  exact QuotientGroup.mapExponentResidual_mk _ _ _

theorem resAlgHom_cyclicPrimitiveIdempotent (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let _ : Finite H := Subtype.finite
    let _ := Classical.decEq (CyclicDualPairOrbit G n)
    let _ := Fintype.ofFinite (H ⧸ Subgroup.exponentResidual H n)
    resAlgHom K H (cyclicPrimitiveIdempotent K G n H h) =
      ∑ u ∈ Finset.univ.filter (fun u : H ⧸ Subgroup.exponentResidual H n ↦
          CyclicDualPairOrbit.mk ⟨H, u⟩ =
            CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩),
        cyclicPrimitiveIdempotent K H n (⊤ : Subgroup H) ⟨Quotient.out u, Subgroup.mem_top _⟩ := by
  classical
  let _ : Finite H := Subtype.finite
  let _ := Classical.decEq (CyclicDualPairOrbit G n)
  let _ := Fintype.ofFinite (H ⧸ Subgroup.exponentResidual H n)
  refine ext_cyclicSpeciesAlgHom fun L l ↦ ?_
  rw [cyclicSpeciesAlgHom_resAlgHom, cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent, map_sum]
  simp_rw [cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent]
  by_cases hL : L = ⊤
  · subst hL
    have hmap_top : (⊤ : Subgroup H).map H.subtype = H := by
      ext x; simp [Subgroup.mem_map]
    have hLHS_orb :
        CyclicDualPairOrbit.mk
          ⟨(⊤ : Subgroup H).map H.subtype,
            QuotientGroup.mk' (Subgroup.exponentResidual ((⊤ : Subgroup H).map H.subtype) n)
              ⟨(l.1 : G), Subgroup.mem_map.mpr ⟨l.1, l.2, rfl⟩⟩⟩ =
        CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) l.1⟩ := by
      congr 1
      refine CyclicDualPair.ext hmap_top fun k₁ k₂ hk h1 ↦ ?_
      let e := (MulEquiv.subgroupCongr hmap_top).toMonoidHom
      have hmap := congrArg (QuotientGroup.mapExponentResidual e n) h1
      rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hmap
      have he1 : e k₁ = k₂ := Subtype.ext hk
      have he2 : e ⟨(l.1 : G), Subgroup.mem_map.mpr ⟨l.1, l.2, rfl⟩⟩ = l.1 := Subtype.ext rfl
      rw [he1, he2] at hmap
      exact hmap
    let u₀ : H ⧸ Subgroup.exponentResidual H n :=
      QuotientGroup.mk' (Subgroup.exponentResidual H n) l.1
    have hRHS_ite : ∀ u : H ⧸ Subgroup.exponentResidual H n,
        (if CyclicDualPairOrbit.mk
            ⟨(⊤ : Subgroup H), QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n) l⟩ =
          CyclicDualPairOrbit.mk
            ⟨(⊤ : Subgroup H), QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
              ⟨Quotient.out u, Subgroup.mem_top _⟩⟩ then (1 : K) else 0) =
        if u₀ = u then 1 else 0 := fun u ↦ by
      have hcond :
          (CyclicDualPairOrbit.mk
              ⟨(⊤ : Subgroup H),
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n) l⟩ =
            CyclicDualPairOrbit.mk
              ⟨(⊤ : Subgroup H), QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                ⟨Quotient.out u, Subgroup.mem_top _⟩⟩) ↔ u₀ = u := by
        rw [top_cyclicDualPairOrbit_mk_eq_iff]
        constructor
        · intro heq
          have h1 := congrArg
            (QuotientGroup.mapExponentResidual Subgroup.topEquiv.toMonoidHom n) heq
          rw [mapExponentResidual_mk', mapExponentResidual_mk'] at h1
          exact h1.trans (Quotient.out_eq' u)
        · intro heq
          have hu_eq : (l.1 : H ⧸ Subgroup.exponentResidual H n) =
              ((Quotient.out u : H) : H ⧸ Subgroup.exponentResidual H n) :=
            heq.trans (Quotient.out_eq' u).symm
          have h1 := congrArg
            (QuotientGroup.mapExponentResidual Subgroup.topEquiv.symm.toMonoidHom n) hu_eq
          rw [QuotientGroup.mapExponentResidual_mk, QuotientGroup.mapExponentResidual_mk] at h1
          exact h1
      by_cases h1 : u₀ = u
      · rw [ite_eq_left (hcond.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (mt hcond.mp h1), ite_eq_right h1]
    rw [hLHS_orb, Finset.sum_congr rfl fun u _ ↦ hRHS_ite u, Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have hcard_ne : Nat.card ↥(L.map H.subtype) ≠ Nat.card H := by
      have hcard_L : Nat.card ↥(L.map H.subtype) = Nat.card L :=
        Nat.card_congr (subgroupMapEquiv H.subtype H.subtype_injective L).symm.toEquiv
      rw [hcard_L]
      intro heq
      apply hL
      exact Subgroup.eq_top_of_card_eq L heq
    have hLHS0 : CyclicDualPairOrbit.mk
        ⟨L.map H.subtype,
          QuotientGroup.mk' (Subgroup.exponentResidual (L.map H.subtype) n)
            ⟨(l.1 : G), Subgroup.mem_map.mpr ⟨l.1, l.2, rfl⟩⟩⟩ ≠
        CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩ := by
      intro heq
      obtain ⟨g, hg⟩ := CyclicDualPairOrbit.mk_eq_mk_iff.mp heq
      have hsub : MulAut.conj g • (L.map H.subtype) = H := congrArg CyclicDualPair.subgroup hg
      have hcard : Nat.card ↥(L.map H.subtype) = Nat.card H := by
        have hc := Subgroup.IsConjugate.card_eq (H₁ := L.map H.subtype) (H₂ := H) ⟨g, hsub⟩
        exact hc
      exact hcard_ne hcard
    rw [ite_eq_right hLHS0]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hRHS0 : CyclicDualPairOrbit.mk
        ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩ ≠
        CyclicDualPairOrbit.mk
          ⟨(⊤ : Subgroup H), QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
            ⟨Quotient.out u, Subgroup.mem_top _⟩⟩ := by
      intro heq
      obtain ⟨k, hk⟩ := CyclicDualPairOrbit.mk_eq_mk_iff.mp heq
      have hsub : MulAut.conj k • L = (⊤ : Subgroup H) := congrArg CyclicDualPair.subgroup hk
      have hcard : Nat.card L = Nat.card H := by
        have hc := Subgroup.IsConjugate.card_eq (H₁ := L) (H₂ := (⊤ : Subgroup H)) ⟨k, hsub⟩
        exact hc.trans (Subgroup.card_top (G := H))
      exact hL (Subgroup.eq_top_of_card_eq L hcard)
    rw [ite_eq_right hRHS0]

theorem indAlgMap_resAlgHom_cyclicPrimitiveIdempotent (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let _ : Finite H := Subtype.finite
    indAlgMap K H (resAlgHom K H (cyclicPrimitiveIdempotent K G n H h)) =
      (H.relIndex (Subgroup.normalizer (H : Set G)) : K) •
        cyclicPrimitiveIdempotent K G n H h := by
  classical
  let _ : Finite H := Subtype.finite
  dsimp only
  rw [show indAlgMap K H (resAlgHom K H (cyclicPrimitiveIdempotent K G n H h)) =
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨H, 1⟩) *
        cyclicPrimitiveIdempotent K G n H h from by
    convert indAlgMap_resAlgHom_eq_mul K H (cyclicPrimitiveIdempotent K G n H h)]
  refine ext_cyclicSpeciesAlgHom fun L l ↦ ?_
  rw [map_mul, map_smul, smul_eq_mul, cyclicSpeciesAlgHom_cyclicPrimitiveIdempotent]
  by_cases ho : CyclicDualPairOrbit.mk ⟨L, QuotientGroup.mk' (Subgroup.exponentResidual L n) l⟩ =
      CyclicDualPairOrbit.mk ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  · simp only [ho, ↓reduceIte, mul_one]
    have hsp_eq : cyclicSpeciesAlgHom K G n L l
        (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨H, 1⟩)) =
        cyclicSpeciesAlgHom K G n H h
          (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨H, 1⟩)) :=
      congrArg (fun s ↦ s (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨H, 1⟩)))
        ((cyclicSpeciesAlgHom_eq_iff K G n L H l h).mpr ho)
    rw [hsp_eq, cyclicSpeciesAlgHom_def, speciesAlgHom_basis]
    let _ := Fintype.ofFinite (G ⧸ H)
    have hcard_eq : (∑ c : G ⧸ H,
        if _ : H ≤ MulAut.conj c.out • H then (1 : K) else 0) =
        (H.relIndex (Subgroup.normalizer (H : Set G)) : K) := by
      have hset : (Finset.univ.filter (fun c : G ⧸ H ↦ H ≤ MulAut.conj c.out • H)).card =
          H.relIndex (Subgroup.normalizer (H : Set G)) := by
        rw [Subgroup.relIndex, Subgroup.index_eq_card,
          ← Fintype.card_coe (Finset.univ.filter (fun c : G ⧸ H ↦ H ≤ MulAut.conj c.out • H)),
          ← Nat.card_eq_fintype_card]
        refine Nat.card_congr
          { toFun := fun ⟨c, hc⟩ ↦ QuotientGroup.mk ⟨c.out, by
              have hle : H ≤ MulAut.conj c.out • H := (Finset.mem_filter.mp hc).2
              have heq : MulAut.conj c.out • H = H :=
                (Subgroup.eq_of_le_of_card_ge hle
                  (Subgroup.IsConjugate.card_eq ⟨c.out, rfl⟩).ge).symm
              rw [Subgroup.mem_normalizer_iff]; intro x
              have hmem : c.out * x * c.out⁻¹ ∈ MulAut.conj c.out • H ↔ x ∈ H := by
                rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
                change (MulAut.conj c.out⁻¹) (c.out * x * c.out⁻¹) ∈ H ↔ _
                simp only [MulAut.conj_apply, inv_inv]; group
              rw [← hmem, heq]⟩
            invFun := fun q ↦
              let g : Subgroup.normalizer (H : Set G) := Quotient.out q
              ⟨QuotientGroup.mk g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hk_mem : g.1⁻¹ * (QuotientGroup.mk g.1 : G ⧸ H).out ∈ H :=
                  QuotientGroup.eq.mp (QuotientGroup.mk g.1 : G ⧸ H).out_eq'.symm
                let k : H := ⟨g.1⁻¹ * (QuotientGroup.mk g.1 : G ⧸ H).out, hk_mem⟩
                have hnorm : MulAut.conj g.1 • H = H := by
                  ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
                  have h1 := (Subgroup.mem_normalizer_iff.mp g.2) (g.1⁻¹ * x * g.1)
                  have h2 : g.1 * (g.1⁻¹ * x * g.1) * g.1⁻¹ = x := by group
                  rw [h2] at h1
                  exact h1
                have hconj : MulAut.conj (QuotientGroup.mk g.1 : G ⧸ H).out • H = H := by
                  have hout_eq : (QuotientGroup.mk g.1 : G ⧸ H).out = g.1 * (k : G) := by
                    change (QuotientGroup.mk g.1 : G ⧸ H).out = g.1 * (g.1⁻¹ * _)
                    group
                  rw [hout_eq, map_mul, mul_smul]
                  have hk_eq : MulAut.conj (k : G) • H = H := by
                    ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
                    refine ⟨fun hx ↦ ?_, fun hx ↦ by
                      simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem k.2) hx) k.2⟩
                    rw [show x = (k : G) * ((k : G)⁻¹ * x * (k : G)) * (k : G)⁻¹ by group]
                    exact H.mul_mem (H.mul_mem k.2 (by simpa [mul_assoc] using hx)) (H.inv_mem k.2)
                  rw [hk_eq, hnorm]
                exact hconj.ge⟩⟩
            left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (by
              dsimp only
              refine (QuotientGroup.eq.mpr ?_).trans c.out_eq'
              exact QuotientGroup.eq
                (s := H.subgroupOf (Subgroup.normalizer (H : Set G))).mp
                (Quotient.out_eq' _))
            right_inv := fun q ↦ by
              induction q using QuotientGroup.induction_on with | H g =>
              dsimp only
              let g₁ : Subgroup.normalizer (H : Set G) :=
                Quotient.out (QuotientGroup.mk g :
                  Subgroup.normalizer (H : Set G) ⧸
                    H.subgroupOf (Subgroup.normalizer (H : Set G)))
              have hrel₁ : (g₁ : G)⁻¹ * (g : G) ∈ H :=
                QuotientGroup.eq (s := H.subgroupOf (Subgroup.normalizer (H : Set G))).mp
                  (Quotient.out_eq' _)
              have hrel₂ : (QuotientGroup.mk (g₁ : G) : G ⧸ H).out⁻¹ * (g₁ : G) ∈ H :=
                QuotientGroup.eq (s := H).mp (Quotient.out_eq' _)
              refine QuotientGroup.eq.mpr ?_
              change ((QuotientGroup.mk (g₁ : G) : G ⧸ H).out)⁻¹ * (g : G) ∈ H
              rw [show ((QuotientGroup.mk (g₁ : G) : G ⧸ H).out)⁻¹ * (g : G) =
                  (((QuotientGroup.mk (g₁ : G) : G ⧸ H).out)⁻¹ * (g₁ : G)) *
                    ((g₁ : G)⁻¹ * (g : G)) by group]
              exact H.mul_mem hrel₂ hrel₁ }
      rw [← hset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> simp
    rw [← hcard_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let pH : DualSubcharacter G ↥(Subgroup.nTorsion Kˣ n) K :=
      ⟨H, QuotientGroup.evalNTorsionDualMulEquiv H K n
        (QuotientGroup.mk' (Subgroup.exponentResidual H n) h)⟩
    change cosetSpeciesTerm pH ⟨H, 1⟩ c = _
    induction c using QuotientGroup.induction_on with | H x =>
    rw [cosetSpeciesTerm_mk]
    dsimp only [pH]
    have hconj_out : MulAut.conj (QuotientGroup.mk x : G ⧸ H).out • H = MulAut.conj x • H := by
      have hrel : x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out ∈ H :=
        QuotientGroup.eq.mp (QuotientGroup.mk x : G ⧸ H).out_eq'.symm
      have hout : (QuotientGroup.mk x : G ⧸ H).out =
          x * (x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out) := by group
      rw [hout, map_mul, mul_smul]
      congr 1
      ext y
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      refine ⟨fun hy ↦ ?_, fun hy ↦ by
        simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hrel) hy) hrel⟩
      rw [show y = (x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out) *
          ((x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out)⁻¹ * y *
            (x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out)) *
          (x⁻¹ * (QuotientGroup.mk x : G ⧸ H).out)⁻¹ by group]
      exact H.mul_mem (H.mul_mem hrel (by simpa [mul_assoc] using hy)) (H.inv_mem hrel)
    rw [hconj_out]
    split_ifs with hle
    · have htriv : (Subcharacter.conjHom x (1 : H →* ↥(Subgroup.nTorsion Kˣ n))).comp
          (Subgroup.inclusion hle) = 1 := by
        ext ⟨y, hy⟩; rfl
      rw [htriv, map_one, Units.val_one]
    · rfl
  · simp only [ho, ↓reduceIte, mul_zero]

/-- **Lemma 3.6(3) (`\thlabel{indresids}`)**:
$$\mathrm{ind}^G_H(e^{H,n}_{H,h}) = [N_G(H, h H^{[n]}) : H] \, e^{G,n}_{H,h}.$$ -/
theorem indAlgMap_cyclicPrimitiveIdempotent (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    let _ : Finite H := Subtype.finite
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    indAlgMap K H (cyclicPrimitiveIdempotent K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top _⟩) =
      (H.relIndex p.stabilizer : K) • cyclicPrimitiveIdempotent K G n H h := by
  classical
  let _ : Finite H := Subtype.finite
  let _ := Classical.decEq (CyclicDualPairOrbit G n)
  let _ := Fintype.ofFinite (H ⧸ Subgroup.exponentResidual H n)
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let S : Finset (H ⧸ Subgroup.exponentResidual H n) :=
    Finset.univ.filter fun u ↦ CyclicDualPairOrbit.mk ⟨H, u⟩ = CyclicDualPairOrbit.mk p
  have hind_res := congrArg (indAlgMap K H) (resAlgHom_cyclicPrimitiveIdempotent K G n H h)
  rw [indAlgMap_resAlgHom_cyclicPrimitiveIdempotent, map_sum] at hind_res
  have hterm : ∀ u ∈ S,
      indAlgMap K H (cyclicPrimitiveIdempotent K H n (⊤ : Subgroup H)
        ⟨Quotient.out u, Subgroup.mem_top _⟩) =
      indAlgMap K H (cyclicPrimitiveIdempotent K H n (⊤ : Subgroup H)
        ⟨h, Subgroup.mem_top _⟩) := by
    intro u hu
    obtain ⟨g, hg⟩ := CyclicDualPairOrbit.mk_eq_mk_iff.mp (Finset.mem_filter.mp hu).2
    have hsub : MulAut.conj g • H = H := congrArg CyclicDualPair.subgroup hg
    have hgN : g ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff]; intro x
      have hmem : g * x * g⁻¹ ∈ MulAut.conj g • H ↔ x ∈ H := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
        change (MulAut.conj g⁻¹) (g * x * g⁻¹) ∈ H ↔ _
        simp only [MulAut.conj_apply, inv_inv]; group
      rw [← hmem, hsub]
    let α : H ≃* H :=
      { toFun := fun k ↦ ⟨g * (k : G) * g⁻¹, (Subgroup.mem_normalizer_iff.mp hgN (k : G)).mp k.2⟩
        invFun := fun k ↦ ⟨g⁻¹ * (k : G) * g, by
          have h1 := (Subgroup.mem_normalizer_iff.mp hgN) (g⁻¹ * (k : G) * g)
          have h2 : g * (g⁻¹ * (k : G) * g) * g⁻¹ = (k : G) := by group
          rw [h2] at h1; exact h1.mpr k.2⟩
        left_inv := fun k ↦ Subtype.ext (by group)
        right_inv := fun k ↦ Subtype.ext (by group)
        map_mul' := fun k₁ k₂ ↦ Subtype.ext (by simp [mul_assoc]) }
    let αTop : (⊤ : Subgroup H) ≃* (⊤ : Subgroup H) :=
      { toFun := fun x ↦ ⟨α x.1, trivial⟩
        invFun := fun x ↦ ⟨α.symm x.1, trivial⟩
        left_inv := fun x ↦ Subtype.ext (α.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (α.apply_symm_apply x.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul α x.1 y.1) }
    have hαu : QuotientGroup.mk' (Subgroup.exponentResidual H n) (α (Quotient.out u)) =
        QuotientGroup.mk' (Subgroup.exponentResidual H n) h := by
      have hconj_cos : QuotientGroup.mapExponentResidual (MulEquiv.subgroupCongr hsub).toMonoidHom n
            (conjExponentResidualMulEquiv g H n u) =
          QuotientGroup.mk' (Subgroup.exponentResidual H n) h :=
        cyclicDualPair_coset_eq hg hsub
      rw [← mk'_out_eq (Subgroup.exponentResidual H n) u, conjExponentResidualMulEquiv_mk,
        mapExponentResidual_mk'] at hconj_cos
      dsimp only [MulEquiv.coe_toMonoidHom] at hconj_cos
      have hα_eq : MulEquiv.subgroupCongr hsub (conjSubgroupMulEquiv H g (Quotient.out u)) =
          α (Quotient.out u) := Subtype.ext rfl
      rwa [hα_eq] at hconj_cos
    have hαTop_u : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
          (αTop ⟨Quotient.out u, trivial⟩) =
        QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n) ⟨h, trivial⟩ := by
      have hmap := congrArg
        (QuotientGroup.mapExponentResidual Subgroup.topEquiv.symm.toMonoidHom n) hαu
      rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hmap
      exact hmap
    let _ := Classical.decEq (Subgroup H)
    let _ := Fintype.ofFinite (Subgroup H)
    let _ : DecidableRel (α := Subgroup H) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
    let _ : DecidableLT (Subgroup H) := fun _ _ ↦ Classical.propDecidable _
    let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
      Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
    let _ : Finite ((⊤ : Subgroup H) →* ↥(Subgroup.nTorsion Kˣ n)) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ := Fintype.ofFinite ((⊤ : Subgroup H) →* ↥(Subgroup.nTorsion Kˣ n))
    let _ : LocallyFiniteOrder (Subgroup H) := Fintype.toLocallyFiniteOrder
    rw [cyclicPrimitiveIdempotent_eq_sum, cyclicPrimitiveIdempotent_eq_sum]
    dsimp only
    rw [map_smul, map_smul, map_sum, map_sum]
    congr 1
    · congr 2
      congr 1
      let pu : CyclicDualPair H n := ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual _ n)
        ⟨Quotient.out u, Subgroup.mem_top _⟩⟩
      let ph : CyclicDualPair H n := ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual _ n)
        ⟨h, Subgroup.mem_top _⟩⟩
      change Nat.card pu.stabilizer = Nat.card ph.stabilizer
      refine Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨α x, by
            rw [CyclicDualPair.mem_stabilizer_iff] at hx ⊢
            have hsub_ax : MulAut.conj (α x) • (⊤ : Subgroup H) = (⊤ : Subgroup H) := by simp
            refine CyclicDualPair.ext hsub_ax fun k₁ k₂ hk h1 ↦ ?_
            have hsub_x : MulAut.conj x • (⊤ : Subgroup H) = (⊤ : Subgroup H) :=
              congrArg CyclicDualPair.subgroup hx
            have hcos_hx0 : QuotientGroup.mapExponentResidual
                  (MulEquiv.subgroupCongr hsub_x).toMonoidHom n
                  (conjExponentResidualMulEquiv x (⊤ : Subgroup H) n
                    (QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                      ⟨Quotient.out u, Subgroup.mem_top _⟩)) =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨Quotient.out u, Subgroup.mem_top _⟩ :=
              cyclicDualPair_coset_eq hx hsub_x
            have hcos_hx := congrArg (QuotientGroup.mapExponentResidual αTop.toMonoidHom n)
              hcos_hx0
            rw [conjExponentResidualMulEquiv_mk, mapExponentResidual_mk', mapExponentResidual_mk',
              mapExponentResidual_mk'] at hcos_hx
            have h1' : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨α (conjSubgroupMulEquiv (⊤ : Subgroup H) x
                    ⟨Quotient.out u, Subgroup.mem_top _⟩).1, trivial⟩ =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  (αTop ⟨Quotient.out u, Subgroup.mem_top _⟩) := hcos_hx
            rw [hαTop_u] at h1'
            change QuotientGroup.mk'
                (Subgroup.exponentResidual ↥(MulAut.conj (α x) • (⊤ : Subgroup H)) n) k₁ =
              conjExponentResidualMulEquiv (α x) (⊤ : Subgroup H) n
                (QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨h, Subgroup.mem_top _⟩) at h1
            rw [conjExponentResidualMulEquiv_mk] at h1
            have h1_map := congrArg (QuotientGroup.mapExponentResidual
              (MulEquiv.subgroupCongr hsub_ax).toMonoidHom n) h1
            rw [mapExponentResidual_mk', mapExponentResidual_mk'] at h1_map
            dsimp only [MulEquiv.coe_toMonoidHom] at h1_map
            have h1_rhs : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  (MulEquiv.subgroupCongr hsub_ax
                    (conjSubgroupMulEquiv (⊤ : Subgroup H) (α x) ⟨h, Subgroup.mem_top _⟩)) =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨α (conjSubgroupMulEquiv (⊤ : Subgroup H) x
                    ⟨Quotient.out u, Subgroup.mem_top _⟩).1, trivial⟩ := by
              have hc : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                    ⟨h, trivial⟩ =
                  QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                    (αTop ⟨Quotient.out u, trivial⟩) := hαTop_u.symm
              have hcong := congrArg (QuotientGroup.mapExponentResidual
                (conjSubgroupMulEquiv (⊤ : Subgroup H) (α x)).toMonoidHom n) hc
              rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hcong
              have hcong2 := congrArg (QuotientGroup.mapExponentResidual
                (MulEquiv.subgroupCongr hsub_ax).toMonoidHom n) hcong
              rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hcong2
              refine hcong2.trans ?_
              congr 1; refine Subtype.ext ?_
              dsimp only [MulEquiv.coe_toMonoidHom]
              rw [MulEquiv.subgroupCongr_apply, conjSubgroupMulEquiv_coe_apply,
                conjSubgroupMulEquiv_coe_apply]
              change α x * α (Quotient.out u) * (α x)⁻¹ = α (x * Quotient.out u * x⁻¹)
              rw [← map_inv α, ← map_mul α, ← map_mul α]
            have hk12 : MulEquiv.subgroupCongr hsub_ax k₁ = k₂ := Subtype.ext hk
            change QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n) k₂ =
              QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                ⟨h, Subgroup.mem_top _⟩
            rw [← hk12, h1_map, h1_rhs, h1']⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨α.symm y, by
            rw [CyclicDualPair.mem_stabilizer_iff] at hy ⊢
            have hsub_ay : MulAut.conj (α.symm y) • (⊤ : Subgroup H) = (⊤ : Subgroup H) := by simp
            refine CyclicDualPair.ext hsub_ay fun k₁ k₂ hk h1 ↦ ?_
            have hsub_y : MulAut.conj y • (⊤ : Subgroup H) = (⊤ : Subgroup H) :=
              congrArg CyclicDualPair.subgroup hy
            have hcos_hy0 : QuotientGroup.mapExponentResidual
                  (MulEquiv.subgroupCongr hsub_y).toMonoidHom n
                  (conjExponentResidualMulEquiv y (⊤ : Subgroup H) n
                    (QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                      ⟨h, Subgroup.mem_top _⟩)) =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨h, Subgroup.mem_top _⟩ :=
              cyclicDualPair_coset_eq hy hsub_y
            have hcos_hy := congrArg (QuotientGroup.mapExponentResidual αTop.symm.toMonoidHom n)
              hcos_hy0
            rw [conjExponentResidualMulEquiv_mk, mapExponentResidual_mk', mapExponentResidual_mk',
              mapExponentResidual_mk'] at hcos_hy
            have h1' : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨α.symm (conjSubgroupMulEquiv (⊤ : Subgroup H) y ⟨h, trivial⟩).1, trivial⟩ =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  (αTop.symm ⟨h, trivial⟩) := hcos_hy
            have h1_u : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  (αTop.symm ⟨h, trivial⟩) =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨Quotient.out u, trivial⟩ := by
              have hc := congrArg (QuotientGroup.mapExponentResidual αTop.symm.toMonoidHom n)
                hαTop_u.symm
              rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hc
              dsimp only [MulEquiv.coe_toMonoidHom] at hc
              rw [αTop.symm_apply_apply] at hc
              exact hc
            rw [h1_u] at h1'
            change QuotientGroup.mk'
                (Subgroup.exponentResidual ↥(MulAut.conj (α.symm y) • (⊤ : Subgroup H)) n) k₁ =
              conjExponentResidualMulEquiv (α.symm y) (⊤ : Subgroup H) n
                (QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨Quotient.out u, Subgroup.mem_top _⟩) at h1
            rw [conjExponentResidualMulEquiv_mk] at h1
            have h1_map := congrArg (QuotientGroup.mapExponentResidual
              (MulEquiv.subgroupCongr hsub_ay).toMonoidHom n) h1
            rw [mapExponentResidual_mk', mapExponentResidual_mk'] at h1_map
            dsimp only [MulEquiv.coe_toMonoidHom] at h1_map
            have h1_rhs : QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  (MulEquiv.subgroupCongr hsub_ay
                    (conjSubgroupMulEquiv (⊤ : Subgroup H) (α.symm y)
                      ⟨Quotient.out u, Subgroup.mem_top _⟩)) =
                QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                  ⟨α.symm (conjSubgroupMulEquiv (⊤ : Subgroup H) y
                    ⟨h, Subgroup.mem_top _⟩).1, trivial⟩ := by
              have hcong := congrArg (QuotientGroup.mapExponentResidual
                (conjSubgroupMulEquiv (⊤ : Subgroup H) (α.symm y)).toMonoidHom n) h1_u.symm
              rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hcong
              have hcong2 := congrArg (QuotientGroup.mapExponentResidual
                (MulEquiv.subgroupCongr hsub_ay).toMonoidHom n) hcong
              rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hcong2
              refine hcong2.trans ?_
              congr 1; refine Subtype.ext ?_
              dsimp only [MulEquiv.coe_toMonoidHom]
              rw [MulEquiv.subgroupCongr_apply, conjSubgroupMulEquiv_coe_apply,
                conjSubgroupMulEquiv_coe_apply]
              change α.symm y * α.symm h * (α.symm y)⁻¹ = α.symm (y * h * y⁻¹)
              rw [← map_inv α.symm, ← map_mul α.symm, ← map_mul α.symm]
            have hk12 : MulEquiv.subgroupCongr hsub_ay k₁ = k₂ := Subtype.ext hk
            change QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n) k₂ =
              QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup H) n)
                ⟨Quotient.out u, Subgroup.mem_top _⟩
            rw [← hk12, h1_map, h1_rhs, h1']⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (α.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (α.apply_symm_apply y) }
    · let eL : {L : Subgroup H // L ∈ Finset.Iic (⊤ : Subgroup H)} ≃
          {L : Subgroup H // L ∈ Finset.Iic (⊤ : Subgroup H)} :=
        { toFun := fun L ↦ ⟨L.1.map α.toMonoidHom, Finset.mem_Iic.mpr le_top⟩
          invFun := fun L ↦ ⟨L.1.map α.symm.toMonoidHom, Finset.mem_Iic.mpr le_top⟩
          left_inv := fun L ↦ Subtype.ext (by
            ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
              exists_exists_and_eq_and, α.symm_apply_apply, exists_eq_right])
          right_inv := fun L ↦ Subtype.ext (by
            ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
              exists_exists_and_eq_and, α.apply_symm_apply, exists_eq_right]) }
      let eOrd : Subgroup H ≃o Subgroup H :=
        { toFun := Subgroup.map α.toMonoidHom
          invFun := Subgroup.map α.symm.toMonoidHom
          left_inv := fun L ↦ by
            ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
              exists_exists_and_eq_and, α.symm_apply_apply, exists_eq_right]
          right_inv := fun L ↦ by
            ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
              exists_exists_and_eq_and, α.apply_symm_apply, exists_eq_right]
          map_rel_iff' := fun {L₁ L₂} ↦ by
            refine ⟨fun h x hx ↦ ?_, fun h ↦ Subgroup.map_mono h⟩
            rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
            exact α.injective hyx ▸ hy }
      have htop_eOrd : eOrd ⊤ = ⊤ := by
        ext x
        simp only [eOrd, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Subgroup.mem_map, Subgroup.mem_top,
          MulEquiv.coe_toMonoidHom, true_and, iff_true]
        exact ⟨α.symm x, α.apply_symm_apply x⟩
      let eφ : ((⊤ : Subgroup H) →* ↥(Subgroup.nTorsion Kˣ n)) ≃
          ((⊤ : Subgroup H) →* ↥(Subgroup.nTorsion Kˣ n)) :=
        { toFun := fun φ ↦ φ.comp αTop.symm.toMonoidHom
          invFun := fun φ ↦ φ.comp αTop.toMonoidHom
          left_inv := fun φ ↦ MonoidHom.ext fun x ↦ congrArg φ (αTop.symm_apply_apply x)
          right_inv := fun φ ↦ MonoidHom.ext fun x ↦ congrArg φ (αTop.apply_symm_apply x) }
      refine Fintype.sum_equiv eL _ _ fun L ↦ ?_
      rw [map_sum, map_sum]
      refine Fintype.sum_equiv eφ _ _ fun φ ↦ ?_
      rw [map_smul, map_smul, indAlgMap_basis, indAlgMap_basis]
      congr 1
      · have hcardL : Nat.card ↥(eL L).1 = Nat.card ↥L.1 := by
          refine Nat.card_congr
            { toFun := fun ⟨y, hy⟩ ↦ ⟨α.symm y, by
                rcases (Subgroup.mem_map).mp hy with ⟨z, hz, rfl⟩; simpa using hz⟩
              invFun := fun ⟨z, hz⟩ ↦ ⟨α z, ⟨z, hz, rfl⟩⟩
              left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (α.apply_symm_apply y)
              right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (α.symm_apply_apply z) }
        have hmu_eq : IncidenceAlgebra.mu K (eL L).1 (⊤ : Subgroup H) =
            IncidenceAlgebra.mu K L.1 (⊤ : Subgroup H) := by
          have h1 : (eL L).1 = eOrd L.1 := rfl
          have h2 : IncidenceAlgebra.mu K (eOrd L.1) (eOrd ⊤) =
              IncidenceAlgebra.mu K L.1 (⊤ : Subgroup H) :=
            IncidenceAlgebra.mu_orderIso eOrd L.1 ⊤
          rw [htop_eOrd] at h2
          exact h1.symm ▸ h2
        have hφ_eq : eφ φ ⟨h, Subgroup.mem_top _⟩ =
            φ ⟨Quotient.out u, Subgroup.mem_top _⟩ := by
          have hker : (αTop.symm ⟨h, Subgroup.mem_top _⟩)⁻¹ *
              ⟨Quotient.out u, Subgroup.mem_top _⟩ ∈
              Subgroup.exponentResidual (⊤ : Subgroup H) n := by
            apply QuotientGroup.eq.mp
            have h1 := congrArg
              (QuotientGroup.mapExponentResidual αTop.symm.toMonoidHom n) hαTop_u.symm
            rw [mapExponentResidual_mk', mapExponentResidual_mk'] at h1
            dsimp only [MulEquiv.coe_toMonoidHom] at h1
            rw [αTop.symm_apply_apply] at h1
            exact h1
          have hle_ker : Subgroup.exponentResidual (⊤ : Subgroup H) n ≤ φ.ker :=
            (Subgroup.exponentResidual_le_ker_iff φ).mpr fun x ↦
              Subtype.ext (Subgroup.mem_nTorsion_iff.mp (φ x).2)
          have htriv : φ ((αTop.symm ⟨h, Subgroup.mem_top _⟩)⁻¹ *
              ⟨Quotient.out u, Subgroup.mem_top _⟩) = 1 :=
            MonoidHom.mem_ker.mp (hle_ker hker)
          rw [map_mul, map_inv, inv_mul_eq_one] at htriv
          exact htriv
        rw [hcardL, hmu_eq, hφ_eq]
      · congr 1
        rw [SubcharacterOrbit.mk_eq_mk_iff]
        refine ⟨g, Subcharacter.ext ?_ fun x hx₁ hx₂ ↦ ?_⟩
        · ext z
          change z ∈ MulAut.conj g • (L.1.map H.subtype) ↔
            z ∈ (L.1.map α.toMonoidHom).map H.subtype
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
            MulAut.coe_inv, MulAut.conj_symm_apply, Subgroup.mem_map, Subgroup.mem_map]
          refine ⟨fun ⟨y, hyL, hyz⟩ ↦ ⟨α y, ⟨y, hyL, rfl⟩, by
            change (g * (y : G) * g⁻¹) = z
            have hyz' : (y : G) = g⁻¹ * z * g := hyz
            rw [hyz']; group⟩, ?_⟩
          rintro ⟨_, ⟨y, hyL, rfl⟩, rfl⟩
          refine ⟨y, hyL, ?_⟩
          change (y : G) = g⁻¹ * (g * (y : G) * g⁻¹) * g
          group
        · have hx_map : g⁻¹ * x * g ∈ L.1.map H.subtype := by
            have hx1' : x ∈ MulAut.conj g • (L.1.map H.subtype) := hx₁
            simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hx1'
          rcases (Subgroup.mem_map).mp hx_map with ⟨y, hyL, hyx⟩
          have hyx' : H.subtype y = g⁻¹ * x * g := hyx
          let pL : Subcharacter H ↥(Subgroup.nTorsion Kˣ n) :=
            { subgroup := L.1
              hom := φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) }
          have hmem1 : H.subtype y ∈ L.1.map H.subtype := ⟨y, hyL, rfl⟩
          have hgx_mem : g⁻¹ * x * g ∈ L.1.map H.subtype := hyx'.symm ▸ hmem1
          have h1_sub : (⟨g⁻¹ * x * g, hgx_mem⟩ : ↥(L.1.map H.subtype)) =
              ⟨H.subtype y, hmem1⟩ := Subtype.ext hyx'.symm
          have heq1 :=
            subgroupMapEquiv_symm_apply H.subtype H.subtype_injective L.1 hyL hmem1
          have hx_lhs :
              (g • indSubcharacter H
                { subgroup := L.1
                  hom := φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) }).hom ⟨x, hx₁⟩ =
                φ ⟨y, Subgroup.mem_top y⟩ := by
            rw [Subcharacter.smul_hom_apply]
            change pL.hom ((subgroupMapEquiv H.subtype H.subtype_injective L.1).symm
              ⟨g⁻¹ * x * g, hgx_mem⟩) = φ ⟨y, Subgroup.mem_top y⟩
            rw [h1_sub, heq1]
            rfl
          let peL : Subcharacter H ↥(Subgroup.nTorsion Kˣ n) :=
            { subgroup := (eL L).1
              hom := (eφ φ).comp (Subgroup.inclusion (Finset.mem_Iic.mp (eL L).2)) }
          have hαy : α y ∈ (eL L).1 := ⟨y, hyL, rfl⟩
          have hsub_eq : H.subtype (α y) = x := by
            change (α y : G) = x
            dsimp only [α, MulEquiv.coe_mk, Equiv.coe_fn_mk]
            rw [show (y : G) = g⁻¹ * x * g from hyx]
            group
          have hmem2 : H.subtype (α y) ∈ (eL L).1.map H.subtype := ⟨α y, hαy, rfl⟩
          have hx_mem2 : x ∈ (eL L).1.map H.subtype := hsub_eq ▸ hmem2
          have h2_sub : (⟨x, hx_mem2⟩ : ↥((eL L).1.map H.subtype)) =
              ⟨H.subtype (α y), hmem2⟩ := Subtype.ext hsub_eq.symm
          have heq2 :=
            subgroupMapEquiv_symm_apply H.subtype H.subtype_injective (eL L).1 hαy hmem2
          have hx_rhs :
              (indSubcharacter H
                { subgroup := (eL L).1
                  hom := (eφ φ).comp
                    (Subgroup.inclusion (Finset.mem_Iic.mp (eL L).2)) }).hom ⟨x, hx₂⟩ =
                φ ⟨y, Subgroup.mem_top y⟩ := by
            change peL.hom ((subgroupMapEquiv H.subtype H.subtype_injective (eL L).1).symm
              ⟨x, hx_mem2⟩) = φ ⟨y, Subgroup.mem_top y⟩
            rw [h2_sub, heq2]
            change (eφ φ) ⟨α y, Subgroup.mem_top _⟩ = φ ⟨y, Subgroup.mem_top y⟩
            dsimp only [eφ, Equiv.coe_fn_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
            have hαTop_eq : (⟨α y, Subgroup.mem_top _⟩ : (⊤ : Subgroup H)) =
                αTop ⟨y, Subgroup.mem_top y⟩ := rfl
            rw [hαTop_eq, αTop.symm_apply_apply]
          exact hx_lhs.trans hx_rhs.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul K] at hind_res
  have hS_card : S.card * H.relIndex p.stabilizer =
      H.relIndex (Subgroup.normalizer (H : Set G)) := by
    have horb : S.card * Nat.card p.stabilizer =
        Nat.card (Subgroup.normalizer (H : Set G)) := by
      let normMul : Subgroup.normalizer (H : Set G) → H ≃* H := fun g ↦
        { toFun := fun k ↦ ⟨(g : G) * (k : G) * (g : G)⁻¹,
            (Subgroup.mem_normalizer_iff.mp g.2 (k : G)).mp k.2⟩
          invFun := fun k ↦ ⟨(g : G)⁻¹ * (k : G) * (g : G), by
            have h1 := (Subgroup.mem_normalizer_iff.mp g.2) ((g : G)⁻¹ * (k : G) * (g : G))
            have h2 : (g : G) * ((g : G)⁻¹ * (k : G) * (g : G)) * (g : G)⁻¹ = (k : G) := by group
            rw [h2] at h1; exact h1.mpr k.2⟩
          left_inv := fun k ↦ Subtype.ext (by group)
          right_inv := fun k ↦ Subtype.ext (by group)
          map_mul' := fun k₁ k₂ ↦ Subtype.ext (by simp [mul_assoc]) }
      let actN : Subgroup.normalizer (H : Set G) →
          (H ⧸ Subgroup.exponentResidual H n) ≃ (H ⧸ Subgroup.exponentResidual H n) :=
        fun g ↦
          { toFun := fun u ↦ QuotientGroup.mapExponentResidual (normMul g).toMonoidHom n u
            invFun := fun u ↦ QuotientGroup.mapExponentResidual (normMul g).symm.toMonoidHom n u
            left_inv := fun u ↦ QuotientGroup.induction_on u fun k ↦ by
              change QuotientGroup.mapExponentResidual (normMul g).symm.toMonoidHom n
                  (QuotientGroup.mapExponentResidual (normMul g).toMonoidHom n
                    (QuotientGroup.mk' (Subgroup.exponentResidual H n) k)) =
                QuotientGroup.mk' (Subgroup.exponentResidual H n) k
              rw [mapExponentResidual_mk', mapExponentResidual_mk']
              congr 1
              rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom]
              exact (normMul g).symm_apply_apply k
            right_inv := fun u ↦ QuotientGroup.induction_on u fun k ↦ by
              change QuotientGroup.mapExponentResidual (normMul g).toMonoidHom n
                  (QuotientGroup.mapExponentResidual (normMul g).symm.toMonoidHom n
                    (QuotientGroup.mk' (Subgroup.exponentResidual H n) k)) =
                QuotientGroup.mk' (Subgroup.exponentResidual H n) k
              rw [mapExponentResidual_mk', mapExponentResidual_mk']
              congr 1
              rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom]
              exact (normMul g).apply_symm_apply k }
      let _ : MulAction (Subgroup.normalizer (H : Set G))
          (H ⧸ Subgroup.exponentResidual H n) :=
        { smul := fun g u ↦ actN g u
          one_smul := fun u ↦ QuotientGroup.induction_on u fun k ↦ by
            change QuotientGroup.mapExponentResidual (normMul 1).toMonoidHom n
                (QuotientGroup.mk' (Subgroup.exponentResidual H n) k) =
              QuotientGroup.mk' (Subgroup.exponentResidual H n) k
            rw [mapExponentResidual_mk']
            congr 1; exact Subtype.ext (by simp [normMul])
          mul_smul := fun g₁ g₂ u ↦ QuotientGroup.induction_on u fun k ↦ by
            change QuotientGroup.mapExponentResidual (normMul (g₁ * g₂)).toMonoidHom n
                (QuotientGroup.mk' (Subgroup.exponentResidual H n) k) =
              QuotientGroup.mapExponentResidual (normMul g₁).toMonoidHom n
                (QuotientGroup.mapExponentResidual (normMul g₂).toMonoidHom n
                  (QuotientGroup.mk' (Subgroup.exponentResidual H n) k))
            rw [mapExponentResidual_mk', mapExponentResidual_mk', mapExponentResidual_mk']
            congr 1; exact Subtype.ext (by simp [normMul, mul_assoc]) }
      have hactN_mk : ∀ (g : Subgroup.normalizer (H : Set G)) (k : H),
          g • (QuotientGroup.mk' (Subgroup.exponentResidual H n) k :
            H ⧸ Subgroup.exponentResidual H n) =
          QuotientGroup.mk' (Subgroup.exponentResidual H n) (normMul g k) := fun _ _ ↦ rfl
      have horb_eq : (S : Set (H ⧸ Subgroup.exponentResidual H n)) =
          MulAction.orbit (Subgroup.normalizer (H : Set G))
            (QuotientGroup.mk' (Subgroup.exponentResidual H n) h) := by
        ext u
        simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          MulAction.mem_orbit_iff, CyclicDualPairOrbit.mk_eq_mk_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨g, hg⟩
          have hsub : MulAut.conj g • H = H := congrArg CyclicDualPair.subgroup hg
          have hgN : g ∈ Subgroup.normalizer (H : Set G) := by
            rw [Subgroup.mem_normalizer_iff]; intro x
            have hmem : g * x * g⁻¹ ∈ MulAut.conj g • H ↔ x ∈ H := by
              rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
              change (MulAut.conj g⁻¹) (g * x * g⁻¹) ∈ H ↔ _
              simp only [MulAut.conj_apply, inv_inv]; group
            rw [← hmem, hsub]
          refine ⟨⟨g⁻¹, inv_mem hgN⟩, ?_⟩
          have hcos := cyclicDualPair_coset_eq hg hsub
          induction u using QuotientGroup.induction_on with | H k =>
          change QuotientGroup.mapExponentResidual (MulEquiv.subgroupCongr hsub).toMonoidHom n
              (conjExponentResidualMulEquiv g H n
                (QuotientGroup.mk' (Subgroup.exponentResidual H n) k)) =
            QuotientGroup.mk' (Subgroup.exponentResidual H n) h at hcos
          rw [conjExponentResidualMulEquiv_mk, mapExponentResidual_mk'] at hcos
          have hcos' := congrArg (QuotientGroup.mapExponentResidual
            (normMul ⟨g⁻¹, inv_mem hgN⟩).toMonoidHom n) hcos.symm
          rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hcos'
          rw [hactN_mk]
          refine hcos'.trans ?_
          change QuotientGroup.mk' (Subgroup.exponentResidual H n) _ =
            QuotientGroup.mk' (Subgroup.exponentResidual H n) k
          congr 1; refine Subtype.ext ?_
          dsimp only [normMul, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [MulEquiv.subgroupCongr_apply, conjSubgroupMulEquiv_coe_apply]
          group
        · rintro ⟨⟨g, hgN⟩, rfl⟩
          refine ⟨g⁻¹, ?_⟩
          have hsub : MulAut.conj g⁻¹ • H = H := by
            ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
            change (g⁻¹)⁻¹ * x * g⁻¹ ∈ H ↔ x ∈ H
            have hgi := (inv_mem hgN : g⁻¹ ∈ Subgroup.normalizer (H : Set G))
            have h1 := (Subgroup.mem_normalizer_iff.mp hgi) ((g⁻¹)⁻¹ * x * g⁻¹)
            have h2 : g⁻¹ * ((g⁻¹)⁻¹ * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
            rw [h2] at h1; exact h1
          refine CyclicDualPair.ext hsub fun k₁ k₂ hk h1 ↦ ?_
          change QuotientGroup.mk'
              (Subgroup.exponentResidual ↥(MulAut.conj g⁻¹ • H) n) k₁ =
            conjExponentResidualMulEquiv g⁻¹ H n
              ((⟨g, hgN⟩ : Subgroup.normalizer (H : Set G)) •
                QuotientGroup.mk' (Subgroup.exponentResidual H n) h) at h1
          rw [hactN_mk, conjExponentResidualMulEquiv_mk] at h1
          have hmap := congrArg (QuotientGroup.mapExponentResidual
            (MulEquiv.subgroupCongr hsub).toMonoidHom n) h1
          rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hmap
          dsimp only [MulEquiv.coe_toMonoidHom] at hmap
          change QuotientGroup.mk' (Subgroup.exponentResidual H n) k₂ =
            QuotientGroup.mk' (Subgroup.exponentResidual H n) h
          have hk12 : MulEquiv.subgroupCongr hsub k₁ = k₂ := Subtype.ext hk
          rw [← hk12, hmap]
          congr 1
          exact Subtype.ext (by
            rw [MulEquiv.subgroupCongr_apply, conjSubgroupMulEquiv_coe_apply]
            dsimp only [normMul, MulEquiv.coe_mk, Equiv.coe_fn_mk]
            group)
      have hstab_card : Nat.card p.stabilizer =
          Nat.card (MulAction.stabilizer (Subgroup.normalizer (H : Set G))
            (QuotientGroup.mk' (Subgroup.exponentResidual H n) h)) := by
        refine Nat.card_congr
          { toFun := fun ⟨g, hg⟩ ↦
              ⟨⟨g, CyclicDualPair.stabilizer_le_normalizer p hg⟩, by
                rw [MulAction.mem_stabilizer_iff]
                rw [CyclicDualPair.mem_stabilizer_iff] at hg
                rw [hactN_mk]
                have hsub : MulAut.conj g • H = H := congrArg CyclicDualPair.subgroup hg
                have hmap : QuotientGroup.mapExponentResidual
                      (MulEquiv.subgroupCongr hsub).toMonoidHom n
                      (conjExponentResidualMulEquiv g H n
                        (QuotientGroup.mk' (Subgroup.exponentResidual H n) h)) =
                    QuotientGroup.mk' (Subgroup.exponentResidual H n) h :=
                  cyclicDualPair_coset_eq hg hsub
                rw [conjExponentResidualMulEquiv_mk, mapExponentResidual_mk'] at hmap
                rw [← hmap]
                congr 1⟩
            invFun := fun ⟨⟨g, hgN⟩, hg⟩ ↦
              ⟨g, by
                rw [CyclicDualPair.mem_stabilizer_iff]
                have hsub : MulAut.conj g • H = H := by
                  ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
                  change g⁻¹ * x * g ∈ H ↔ x ∈ H
                  have h1 := (Subgroup.mem_normalizer_iff.mp hgN) (g⁻¹ * x * g)
                  have h2 : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
                  rw [h2] at h1; exact h1
                refine CyclicDualPair.ext hsub fun k₁ k₂ hk h1 ↦ ?_
                rw [MulAction.mem_stabilizer_iff, hactN_mk] at hg
                change QuotientGroup.mk'
                    (Subgroup.exponentResidual ↥(MulAut.conj g • H) n) k₁ =
                  conjExponentResidualMulEquiv g H n
                    (QuotientGroup.mk' (Subgroup.exponentResidual H n) h) at h1
                rw [conjExponentResidualMulEquiv_mk] at h1
                have hmap := congrArg (QuotientGroup.mapExponentResidual
                  (MulEquiv.subgroupCongr hsub).toMonoidHom n) h1
                rw [mapExponentResidual_mk', mapExponentResidual_mk'] at hmap
                dsimp only [MulEquiv.coe_toMonoidHom] at hmap
                change QuotientGroup.mk' (Subgroup.exponentResidual H n) k₂ =
                  QuotientGroup.mk' (Subgroup.exponentResidual H n) h
                have hk12 : MulEquiv.subgroupCongr hsub k₁ = k₂ := Subtype.ext hk
                rw [← hk12, hmap, ← hg]
                congr 1⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      let _ := Fintype.ofFinite (Subgroup.normalizer (H : Set G))
      let _ := Fintype.ofFinite S
      have horb_stab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
        (Subgroup.normalizer (H : Set G)) (QuotientGroup.mk' (Subgroup.exponentResidual H n) h)
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, ← horb_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        ← hstab_card] at horb_stab
      exact horb_stab
    have h1 : H.relIndex (Subgroup.normalizer (H : Set G)) * Nat.card H =
        Nat.card (Subgroup.normalizer (H : Set G)) := by
      have hm := Subgroup.relIndex_mul_card H (Subgroup.normalizer (H : Set G))
      rwa [inf_eq_left.mpr Subgroup.le_normalizer] at hm
    have h2 : H.relIndex p.stabilizer * Nat.card H = Nat.card p.stabilizer := by
      have hm := Subgroup.relIndex_mul_card H p.stabilizer
      rwa [inf_eq_left.mpr (CyclicDualPair.subgroup_le_stabilizer p)] at hm
    have hmul_eq : (S.card * H.relIndex p.stabilizer) * Nat.card H =
        H.relIndex (Subgroup.normalizer (H : Set G)) * Nat.card H := by
      rw [mul_assoc, h2, horb, h1]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul_eq
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨QuotientGroup.mk' _ h,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hS_ne : (S.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  rw [← hS_card, Nat.cast_mul, mul_smul] at hind_res
  exact (smul_right_injective _ hS_ne hind_res).symm

end Lemma36

end Papers.arxiv_2406_14513
