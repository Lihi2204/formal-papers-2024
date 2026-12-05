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

public import Papers.arxiv_2408_16242.CentralDefs

import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Conj

/-!
# Isomorphism Invariance of Central-Subgroup Gramian Invariants

This module establishes group-isomorphism invariance of the central-subgroup invariants
(`orbitIndexCard`, `gammaPhi`, `cPhi`, `muPhi`, `kappa`) along any `e : G ≃* H`, together with
character transport `mapCentralChar` and the quotient isomorphism `quotMulEquivOfMulEquiv`.

## Main declarations

* `Papers.«arxiv-2408.16242».map_subgroup_le_center`: transport of centrality along `e : G ≃* H`.
* `Papers.«arxiv-2408.16242».mapCentralChar`: transport of `φ : Z →* ℂˣ` along `e : G ≃* H`.
* `Papers.«arxiv-2408.16242».quotMulEquivOfMulEquiv`: quotient isomorphism
  `G ⧸ Z ≃* H ⧸ Z.map e.toMonoidHom`.
* `Papers.«arxiv-2408.16242».orbitIndexCard_congr`, `gammaPhi_congr`, `cPhi_congr`,
  `muPhi_congr`, `kappa_congr`: invariance along `e : G ≃* H`.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  * Supporting isomorphism-transport lemmas used across Sections 3.3 and 4 (e.g., identifying
    quotients `G / Z ≅ D_{2n}` and central products `G / Z ≅ G₁ / H₁ × G₂ / H₂`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators

universe u v

section MulEquivInvariance

variable {G : Type u} {H : Type v} [Group G] [Group H] {Z : Subgroup G}

/-- The image `Z.map e.toMonoidHom` of a central subgroup `Z ≤ Z(G)` under `e : G ≃* H` is central
in `H`. -/
theorem map_subgroup_le_center (hZ : Z ≤ Subgroup.center G) (e : G ≃* H) :
    Z.map e.toMonoidHom ≤ Subgroup.center H := by
  rintro y ⟨z, hz, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro h
  have hc := congrArg e (Subgroup.mem_center_iff.mp (hZ hz) (e.symm h))
  simpa [map_mul] using hc

/-- The image of a normal subgroup under a group isomorphism `e : G ≃* H` is normal in `H`. -/
theorem normal_map_mulEquiv [Z.Normal] (e : G ≃* H) : (Z.map e.toMonoidHom).Normal where
  conj_mem y hy h := by
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    refine Subgroup.mem_map.mpr
      ⟨e.symm h * z * (e.symm h)⁻¹, ‹Z.Normal›.conj_mem z hz (e.symm h), ?_⟩
    simp [map_mul, map_inv]

/-- Transport of a central character `φ : Z →* ℂˣ` along `e : G ≃* H`. -/
noncomputable def mapCentralChar (Z : Subgroup G) (e : G ≃* H) (φ : Z →* ℂˣ) :
    Z.map e.toMonoidHom →* ℂˣ :=
  φ.comp (Subgroup.equivMapOfInjective Z e.toMonoidHom e.injective).symm.toMonoidHom

/-- Definitional equation for `mapCentralChar`. -/
theorem mapCentralChar_def (Z : Subgroup G) (e : G ≃* H) (φ : Z →* ℂˣ) :
    mapCentralChar Z e φ =
      φ.comp (Subgroup.equivMapOfInjective Z e.toMonoidHom e.injective).symm.toMonoidHom :=
  (rfl)

/-- Evaluation of `mapCentralChar` on `⟨e z, ...⟩`. -/
theorem mapCentralChar_apply (Z : Subgroup G) (e : G ≃* H) (φ : Z →* ℂˣ) (z : Z) :
    mapCentralChar Z e φ ⟨e z.1, Subgroup.mem_map_of_mem e.toMonoidHom z.2⟩ = φ z := by
  have hsymm : (Subgroup.equivMapOfInjective Z e.toMonoidHom e.injective).symm
      ⟨e z.1, Subgroup.mem_map_of_mem e.toMonoidHom z.2⟩ = z :=
    (Subgroup.equivMapOfInjective Z e.toMonoidHom e.injective).symm_apply_apply z
  exact congrArg φ hsymm

/-- `centralKer` commutes with `e.toMonoidHom`. -/
theorem centralKer_map_mulEquiv (hZ : Z ≤ Subgroup.center G) (e : G ≃* H) (φ : Z →* ℂˣ) :
    centralKer (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) =
      (centralKer hZ φ).map e.toMonoidHom := by
  ext y
  rw [mem_centralKer_iff]
  constructor
  · rintro ⟨hy, hφ⟩
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    refine Subgroup.mem_map.mpr ⟨z, (mem_centralKer_iff hZ φ).mpr ⟨hz, ?_⟩, rfl⟩
    rw [← mapCentralChar_apply Z e φ ⟨z, hz⟩]
    exact hφ
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨hzZ, hφ⟩ := (mem_centralKer_iff hZ φ).mp hz
    refine ⟨Subgroup.mem_map_of_mem e.toMonoidHom hzZ, ?_⟩
    exact (mapCentralChar_apply Z e φ ⟨z, hzZ⟩).trans hφ

private theorem zMulClass_map_mulEquiv (hZ : Z ≤ Subgroup.center G) (e : G ≃* H) (z : Z)
    (C : ConjClasses G) :
    zMulClass (map_subgroup_le_center hZ e) ⟨e z.1, Subgroup.mem_map_of_mem e.toMonoidHom z.2⟩
      (e.conjClassesEquiv C) = e.conjClassesEquiv (zMulClass hZ z C) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [MulEquiv.conjClassesEquiv_mk, zMulClass_mk, zMulClass_mk, MulEquiv.conjClassesEquiv_mk,
    map_mul]

/-- `annZ` commutes with `e.toMonoidHom`. -/
theorem annZ_map_mulEquiv (hZ : Z ≤ Subgroup.center G) (e : G ≃* H) (C : ConjClasses G) :
    annZ (map_subgroup_le_center hZ e) (e.conjClassesEquiv C) = (annZ hZ C).map e.toMonoidHom := by
  ext y
  rw [mem_annZ_iff]
  constructor
  · rintro ⟨hy, hyC⟩
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    refine Subgroup.mem_map.mpr
      ⟨z, (mem_annZ_iff hZ C).mpr ⟨hz, e.conjClassesEquiv.injective ?_⟩, rfl⟩
    rw [← zMulClass_map_mulEquiv hZ e ⟨z, hz⟩ C]
    exact hyC
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hy
    obtain ⟨hzZ, hzC⟩ := (mem_annZ_iff hZ C).mp hz
    refine ⟨Subgroup.mem_map_of_mem e.toMonoidHom hzZ, ?_⟩
    exact (zMulClass_map_mulEquiv hZ e ⟨z, hzZ⟩ C).trans (congrArg e.conjClassesEquiv hzC)

/-- Quotient isomorphism `G ⧸ Z ≃* H ⧸ Z.map e` induced by `e : G ≃* H`. -/
noncomputable def quotMulEquivOfMulEquiv [Z.Normal] (e : G ≃* H)
    [(Z.map e.toMonoidHom).Normal] :
    G ⧸ Z ≃* H ⧸ Z.map e.toMonoidHom :=
  QuotientGroup.congr Z (Z.map e.toMonoidHom) e rfl

/-- `orbitAnnZ` commutes with `quotMulEquivOfMulEquiv`. -/
theorem orbitAnnZ_quotMulEquiv [Z.Normal] (hZ : Z ≤ Subgroup.center G) (e : G ≃* H)
    [(Z.map e.toMonoidHom).Normal] (q : ConjClasses (G ⧸ Z)) :
    orbitAnnZ (map_subgroup_le_center hZ e) ((quotMulEquivOfMulEquiv e).conjClassesEquiv q) =
      (orbitAnnZ hZ q).map e.toMonoidHom := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  have hmk : (quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv
      (ConjClasses.mk (QuotientGroup.mk' Z g)) =
      ConjClasses.map (QuotientGroup.mk' (Z.map e.toMonoidHom))
        (e.conjClassesEquiv (ConjClasses.mk g)) := by
    rw [MulEquiv.conjClassesEquiv_mk, MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk]
    rfl
  rw [hmk, ← ConjClasses.map_mk (QuotientGroup.mk' Z) g, orbitAnnZ_map_mk, orbitAnnZ_map_mk,
    annZ_map_mulEquiv hZ e]

/-- `orbitCentralizerCard` is preserved under `e : G ≃* H`. -/
theorem orbitCentralizerCard_quotMulEquiv [Finite G] [Finite H] [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) (e : G ≃* H) [(Z.map e.toMonoidHom).Normal]
    (q : ConjClasses (G ⧸ Z)) :
    orbitCentralizerCard (map_subgroup_le_center hZ e)
        ((quotMulEquivOfMulEquiv e).conjClassesEquiv q) =
      orbitCentralizerCard hZ q := by
  obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z u
  have hmk : (quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv
      (ConjClasses.mk (QuotientGroup.mk' Z g)) =
      ConjClasses.mk (QuotientGroup.mk' (Z.map e.toMonoidHom) (e g)) := by
    rw [MulEquiv.conjClassesEquiv_mk]; rfl
  rw [hmk, orbitCentralizerCard_mk, orbitCentralizerCard_mk]
  exact Nat.card_congr
    { toFun := fun y ↦ ⟨e.symm y.1, Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]
        have hy := Subgroup.mem_centralizer_iff.mp y.2 (e g) (Set.mem_singleton (e g))
        simpa [map_mul] using congrArg e.symm hy⟩
      invFun := fun x ↦ ⟨e x.1, Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]
        have hx := Subgroup.mem_centralizer_iff.mp x.2 g (Set.mem_singleton g)
        simpa [map_mul] using congrArg e hx⟩
      left_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }

/-- **Isomorphism invariance of `orbitIndexCard`** along `e : G ≃* H`. -/
theorem orbitIndexCard_congr [Z.Normal] (hZ : Z ≤ Subgroup.center G) (e : G ≃* H)
    [(Z.map e.toMonoidHom).Normal] (N : Subgroup G) :
    orbitIndexCard (map_subgroup_le_center hZ e) (N.map e.toMonoidHom) = orbitIndexCard hZ N := by
  rw [orbitIndexCard_def, orbitIndexCard_def]
  let eQ := (quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv
  refine Nat.card_congr
    { toFun := fun r ↦ ⟨eQ.symm r.1, by
        have hr := r.2
        have heq : eQ (eQ.symm r.1) = r.1 := eQ.apply_symm_apply r.1
        rw [← heq, orbitAnnZ_quotMulEquiv hZ e] at hr
        exact Subgroup.map_injective e.injective hr⟩
      invFun := fun q ↦ ⟨eQ q.1, by rw [orbitAnnZ_quotMulEquiv hZ e, q.2]⟩
      left_inv := fun r ↦ Subtype.ext (eQ.apply_symm_apply r.1)
      right_inv := fun q ↦ Subtype.ext (eQ.symm_apply_apply q.1) }

/-- `centerAlgEquivOfMulEquiv e` carries `centralIdempotent hZ φ` to the transported central
idempotent on `H`. -/
theorem centralIdempotent_map_mulEquiv [Finite Z] (hZ : Z ≤ Subgroup.center G) (e : G ≃* H)
    [Finite (Z.map e.toMonoidHom)] (φ : Z →* ℂˣ) :
    centerAlgEquivOfMulEquiv e (centralIdempotent hZ φ) =
      centralIdempotent (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) := by
  let eZ : Z ≃* Z.map e.toMonoidHom := Subgroup.equivMapOfInjective Z e.toMonoidHom e.injective
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype (Z.map e.toMonoidHom) := Fintype.ofFinite _
  have hcard : Nat.card (Z.map e.toMonoidHom) = Nat.card Z := Nat.card_congr eZ.toEquiv.symm
  apply Subtype.ext
  rw [centerAlgEquivOfMulEquiv_coe, centralIdempotent_coe_eq_sum, centralIdempotent_coe_eq_sum,
    hcard]
  change MonoidAlgebra.mapDomainAlgHom ℂ ℂ e.toMonoidHom _ = _
  rw [map_smul, map_sum]
  congr 1
  refine (Fintype.sum_equiv eZ.toEquiv _ _ fun z ↦ ?_)
  have heZ : (eZ.toEquiv z : Z.map e.toMonoidHom) =
      ⟨e z.1, Subgroup.mem_map_of_mem e.toMonoidHom z.2⟩ := rfl
  rw [map_smul, heZ, mapCentralChar_apply Z e φ z, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.of_apply]
  rfl

private noncomputable def orbitSubEquivOfMulEquiv [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (e : G ≃* H) [(Z.map e.toMonoidHom).Normal] (φ : Z →* ℂˣ) :
    {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} ≃
      {r : ConjClasses (H ⧸ Z.map e.toMonoidHom) //
        orbitAnnZ (map_subgroup_le_center hZ e) r ≤
          centralKer (map_subgroup_le_center hZ e) (mapCentralChar Z e φ)} :=
  let eQ := (quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv
  { toFun := fun q ↦ ⟨eQ q.1, by
      rw [orbitAnnZ_quotMulEquiv hZ e, centralKer_map_mulEquiv hZ e]
      exact Subgroup.map_mono q.2⟩
    invFun := fun r ↦ ⟨eQ.symm r.1, by
      intro g hg
      have hmem : e g ∈ centralKer (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) := by
        apply r.2
        have heq : eQ (eQ.symm r.1) = r.1 := eQ.apply_symm_apply r.1
        rw [← heq, orbitAnnZ_quotMulEquiv hZ e]
        exact Subgroup.mem_map_of_mem e.toMonoidHom hg
      rw [centralKer_map_mulEquiv hZ e] at hmem
      obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp hmem
      exact e.injective hxe ▸ hx⟩
    left_inv := fun q ↦ Subtype.ext (eQ.symm_apply_apply q.1)
    right_inv := fun r ↦ Subtype.ext (eQ.apply_symm_apply r.1) }

/-- **Isomorphism invariance of `gammaPhi`** along `e : G ≃* H`. -/
theorem gammaPhi_congr [Finite G] [Finite H] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (e : G ≃* H) [(Z.map e.toMonoidHom).Normal] (φ : Z →* ℂˣ) :
    gammaPhi (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) = gammaPhi hZ φ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let _ : Fintype {r : ConjClasses (H ⧸ Z.map e.toMonoidHom) //
      orbitAnnZ (map_subgroup_le_center hZ e) r ≤
        centralKer (map_subgroup_le_center hZ e) (mapCentralChar Z e φ)} :=
    Fintype.ofFinite _
  let eQ := (quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv
  let repH : ConjClasses (H ⧸ Z.map e.toMonoidHom) → ConjClasses H :=
    fun r ↦ e.conjClassesEquiv (orbitRep hZ (eQ.symm r))
  have hrepH : ∀ r, ConjClasses.map (QuotientGroup.mk' (Z.map e.toMonoidHom)) (repH r) = r := by
    intro r
    have hmapG := map_mk_orbitRep hZ (eQ.symm r)
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep (orbitRep hZ (eQ.symm r))
    dsimp only [repH]
    rw [← hg, MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk]
    have hqG : eQ.symm r = ConjClasses.mk (QuotientGroup.mk' Z g) := by
      rw [← hmapG, ← hg, ConjClasses.map_mk]
    have hqH : r = eQ (ConjClasses.mk (QuotientGroup.mk' Z g)) := by
      rw [← hqG, eQ.apply_symm_apply]
    rw [hqH]; dsimp only [eQ]; rw [MulEquiv.conjClassesEquiv_mk]; rfl
  rw [gammaPhi_eq_gramDet_of_reps (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) repH hrepH,
    gammaPhi_eq_gramDet_of_reps hZ φ (orbitRep hZ) (map_mk_orbitRep hZ),
    ← gramDet_map_algEquiv (centerConj G) (centerConj H) (centerAlgEquivOfMulEquiv e)
      (centerAlgEquivOfMulEquiv_conj e),
    ← gramDet_reindex (centerConj H) _ (orbitSubEquivOfMulEquiv hZ e φ)]
  congr 1; funext q
  simp only [Function.comp_apply, phiBasisVec_apply, map_mul, centralIdempotent_map_mulEquiv,
    centerAlgEquivOfMulEquiv_classSumCenter]
  have heQ : eQ.symm ((orbitSubEquivOfMulEquiv hZ e φ q).1) = q.1 := eQ.symm_apply_apply q.1
  dsimp only [repH]; rw [heQ]
  congr 2
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep (orbitRep hZ q.1)
  rw [← hg, MulEquiv.conjClassesEquiv_mk, ConjClasses.map_mk]
  rfl

/-- **Isomorphism invariance of `cPhi`** along `e : G ≃* H`. -/
theorem cPhi_congr [Finite G] [Finite H] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (e : G ≃* H) [(Z.map e.toMonoidHom).Normal] (φ : Z →* ℂˣ) :
    cPhi (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) = cPhi hZ φ := by
  let _ : Fintype {q : ConjClasses (G ⧸ Z) // orbitAnnZ hZ q ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let _ : Fintype {r : ConjClasses (H ⧸ Z.map e.toMonoidHom) //
      orbitAnnZ (map_subgroup_le_center hZ e) r ≤
        centralKer (map_subgroup_le_center hZ e) (mapCentralChar Z e φ)} :=
    Fintype.ofFinite _
  rw [cPhi_eq_prod, cPhi_eq_prod]
  refine (Fintype.prod_equiv (orbitSubEquivOfMulEquiv hZ e φ) _ _ fun q ↦ ?_).symm
  change orbitCentralizerCard hZ q.1 / (Nat.card Z / Nat.card (orbitAnnZ hZ q.1)) =
    orbitCentralizerCard (map_subgroup_le_center hZ e)
      ((quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv q.1) /
      (Nat.card (Z.map e.toMonoidHom) /
        Nat.card (orbitAnnZ (map_subgroup_le_center hZ e)
          ((quotMulEquivOfMulEquiv (Z := Z) e).conjClassesEquiv q.1)))
  rw [orbitCentralizerCard_quotMulEquiv hZ e q.1, orbitAnnZ_quotMulEquiv hZ e q.1]
  have hZcard : Nat.card (Z.map e.toMonoidHom) = Nat.card Z :=
    Nat.card_congr (Subgroup.equivMapOfInjective Z e.toMonoidHom e.injective).toEquiv.symm
  have hAcard : Nat.card ((orbitAnnZ hZ q.1).map e.toMonoidHom) = Nat.card (orbitAnnZ hZ q.1) :=
    Nat.card_congr
      (Subgroup.equivMapOfInjective (orbitAnnZ hZ q.1) e.toMonoidHom e.injective).toEquiv.symm
  rw [hZcard, hAcard]

/-- **Isomorphism invariance of `muPhi`** along `e : G ≃* H`. -/
theorem muPhi_congr [Finite G] [Finite H] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (e : G ≃* H) [(Z.map e.toMonoidHom).Normal] (φ : Z →* ℂˣ) :
    muPhi (map_subgroup_le_center hZ e) (mapCentralChar Z e φ) = muPhi hZ φ := by
  rw [muPhi_def, muPhi_def, gammaPhi_congr hZ e φ, cPhi_congr hZ e φ]

/-- **Isomorphism invariance of `kappa`** along `e : G ≃* H`. -/
theorem kappa_congr [Finite G] [Finite H] [Z.Normal] (hZ : Z ≤ Subgroup.center G)
    (e : G ≃* H) [(Z.map e.toMonoidHom).Normal] (N : Subgroup G) :
    kappa (map_subgroup_le_center hZ e) (N.map e.toMonoidHom) = kappa hZ N := by
  let _ : Fintype {X : Subgroup G // X ≤ N} := Fintype.ofFinite _
  let _ : Fintype {Y : Subgroup H // Y ≤ N.map e.toMonoidHom} := Fintype.ofFinite _
  rw [kappa_eq_prod, kappa_eq_prod]
  let eSub : {X : Subgroup G // X ≤ N} ≃ {Y : Subgroup H // Y ≤ N.map e.toMonoidHom} :=
    { toFun := fun X ↦ ⟨X.1.map e.toMonoidHom, Subgroup.map_mono X.2⟩
      invFun := fun Y ↦ ⟨Y.1.comap e.toMonoidHom, fun g hg ↦ by
        obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp (Y.2 (Subgroup.mem_comap.mp hg))
        exact e.injective hxe ▸ hx⟩
      left_inv := fun X ↦ Subtype.ext (Subgroup.comap_map_eq_self_of_injective e.injective X.1)
      right_inv := fun Y ↦ Subtype.ext (Subgroup.map_comap_eq_self_of_surjective e.surjective Y.1) }
  refine (Fintype.prod_equiv eSub _ _ fun X ↦ ?_).symm
  change Nat.card X.1 ^ orbitIndexCard hZ X.1 =
    Nat.card (X.1.map e.toMonoidHom) ^
      orbitIndexCard (map_subgroup_le_center hZ e) (X.1.map e.toMonoidHom)
  have hXcard : Nat.card (X.1.map e.toMonoidHom) = Nat.card X.1 :=
    Nat.card_congr (Subgroup.equivMapOfInjective X.1 e.toMonoidHom e.injective).toEquiv.symm
  rw [hXcard, orbitIndexCard_congr hZ e X.1]

end MulEquivInvariance

end Papers.arxiv_2408_16242
