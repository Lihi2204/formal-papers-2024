module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cyclic subgroups of GL$(2, q)$",
   arXiv:2409.07244 (v1), https://arxiv.org/abs/2409.07244v1,
   DOI: https://doi.org/10.1080/00927872.2023.2179634.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_07244.CyclicAutomorphisms
public import Papers.arxiv_2409_07244.FixedSubgroups

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Init

/-!
# Conjugacy Classes of Completely Reducible Cyclic Subgroups of $\mathrm{GL}(2, q)$

This module combines the automorphism arithmetic and fixed-point characterizations to prove
the main counting results under standard Lean axioms:

1. The canonical injective map `fixSwapToMulAut` (and `fixMulSwapToMulAut`) from $\mathrm{Fix}(a)$
   (respectively $\mathrm{Fix}(da)$) into $\mathrm{Aut}(\mathbb{Z}_m)$, together with the
   bijectivity criterion $m = 2^t \cdot 3^s$ ($t \le 3$, $s \le 1$).
2. Cardinalities of $\hat{\mathcal{Y}}$, $\mathrm{Fix}(d)$, and $\mathrm{Fix}(da)$, including the
   special $2$-power case $m = 2^{\beta_0}$.
3. Burnside's orbit counting identity on $\hat{\mathcal{Y}}$ under $M(2, F)$, the intrinsic and
   prime-factorization counting formulas for $N(m)$, the bridge to completely reducible
   non-irreducible cyclic subgroups, and concrete finite-field benchmarks.

## Main declarations

* `Papers.arxiv_2409_07244.fixSwapToMulAut`,
  `Papers.arxiv_2409_07244.fixMulSwapToMulAut`,
  `Papers.arxiv_2409_07244.fixSwapToMulAut_bijective_iff`,
  `Papers.arxiv_2409_07244.fixMulSwapToMulAut_bijective_iff`: canonical maps from
  $\mathrm{Fix}(a)$ and $\mathrm{Fix}(da)$ to $\mathrm{Aut}(\mathbb{Z}_m)$ and their bijectivity
  criterion.
* `Papers.arxiv_2409_07244.card_diagCyclicSubgroups_eq_rho`,
  `Papers.arxiv_2409_07244.card_diagCyclicSubgroups_two_pow`,
  `Papers.arxiv_2409_07244.card_monomialFixedDiagCyclic_diag_eq_rho`,
  `Papers.arxiv_2409_07244.card_monomialFixedDiagCyclic_mul_swapGL_eq_delta`: cardinalities of
  $\hat{\mathcal{Y}}$, $\mathrm{Fix}(d)$, and $\mathrm{Fix}(da)$.
* `Papers.arxiv_2409_07244.burnside_orbit_formula`: Burnside orbit-counting equation over
  $D(2, F)$ and $D(2, F) \cdot a$.
* `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses_eq`,
  `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses_prime_decomp`,
  `Papers.arxiv_2409_07244.completelyReducible_not_irreducible_cyclic_eq`,
  `Papers.arxiv_2409_07244.cyclicSubgroups_eq_reducibleCyclicSubgroups`: main counting formulas
  and subgroup-family identifications.
* `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses_zmod13_twelve`,
  `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses_zmod17_eight`,
  `Papers.arxiv_2409_07244.numReducibleCyclicConjClasses_zmod31_fifteen`: concrete prime-field
  instantiations.

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`):
  Section 1 (`Theorem A`, lines 198 & 202–214), and
  Section 2 (`Lemma 2.3`, lines 316–337; `Proof of Theorem A` and
  `\label{eq: no_of_orbts}`, lines 343–373).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_07244

/-! ### Canonical map $\mathrm{Fix}(a) \to \mathrm{Aut}(\mathbb{Z}_m)$ and bijectivity -/

section FixToMulAut

variable {F : Type*} [Field F] [Finite F] {m : ℕ}

/-- Canonical map $\mathrm{Fix}(a) \to \mathrm{Aut}(\mathbb{Z}_m)$ over a finite field $F$,
sending a fixed diagonal cyclic subgroup $H = \langle \mathrm{dia}(u, u^l) \rangle$ of order
$m$ to its uniquely determined exponent automorphism $l$. -/
noncomputable def fixSwapToMulAut
    (H : monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩) :
    MulAut (Multiplicative (ZMod m)) :=
  Classical.choose ((Classical.choose_spec
    ((mem_monomialFixedDiagCyclic_swapGL_iff H.1).mp H.2)).2)

/-- Canonical map $\mathrm{Fix}(da) \to \mathrm{Aut}(\mathbb{Z}_m)$ for any $d \in D(2, F)$,
defined via $\mathrm{Fix}(da) = \mathrm{Fix}(a)$. -/
noncomputable def fixMulSwapToMulAut {d : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2)
    (H : monomialFixedDiagCyclic F m
      ⟨d * swapGL F,
        (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
          (swapGL_mem_monomialSubgroup F)⟩) :
    MulAut (Multiplicative (ZMod m)) :=
  fixSwapToMulAut ⟨H.1, (monomialFixedDiagCyclic_mul_swapGL_eq hd) ▸ H.2⟩

private theorem fixSwapToMulAut_spec
    (H : monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩) :
    ∃ u : Fˣ, orderOf u = m ∧ (fixSwapToMulAut H) ^ 2 = 1 ∧
      (H.1 : Subgroup (GL (Fin 2) F)) =
        Subgroup.zpowers (TauCeti.diagGL ![u, powAut u (fixSwapToMulAut H)]) :=
  let hspec := Classical.choose_spec ((mem_monomialFixedDiagCyclic_swapGL_iff H.1).mp H.2)
  let hspec₂ := Classical.choose_spec hspec.2
  ⟨Classical.choose ((mem_monomialFixedDiagCyclic_swapGL_iff H.1).mp H.2), hspec.1, hspec₂.1,
    hspec₂.2⟩

/-- Evaluation of `fixSwapToMulAut` on an explicit subgroup
$\langle \mathrm{dia}(u, u^l) \rangle$ with $o(u) = m$ and $l^2 = 1$. -/
@[simp]
theorem fixSwapToMulAut_zpowers_diag_powAut {u : Fˣ} (hu : orderOf u = m)
    {l : MulAut (Multiplicative (ZMod m))} (hl : l ^ 2 = 1) :
    fixSwapToMulAut
      ⟨⟨Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]),
          zpowers_diag_powAut_mem_diagCyclicSubgroups hu l⟩,
        (mem_monomialFixedDiagCyclic_swapGL_iff _).mpr ⟨u, hu, l, hl, rfl⟩⟩ = l := by
  obtain ⟨u', hu', _, hH⟩ := fixSwapToMulAut_spec
    ⟨⟨Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]),
        zpowers_diag_powAut_mem_diagCyclicSubgroups hu l⟩,
      (mem_monomialFixedDiagCyclic_swapGL_iff _).mpr ⟨u, hu, l, hl, rfl⟩⟩
  exact (zpowers_diag_powAut_eq_iff hu' hu).mp hH.symm

/-- Every automorphism in the image of `fixSwapToMulAut` has square equal to `1`. -/
theorem fixSwapToMulAut_sq_eq_one
    (H : monomialFixedDiagCyclic F m ⟨swapGL F, swapGL_mem_monomialSubgroup F⟩) :
    (fixSwapToMulAut H) ^ 2 = 1 :=
  (fixSwapToMulAut_spec H).choose_spec.2.1

/-- Over a finite field $F$, `fixSwapToMulAut` is injective on $\mathrm{Fix}(a)$. -/
theorem fixSwapToMulAut_injective :
    Function.Injective (fixSwapToMulAut (F := F) (m := m)) := by
  intro H₁ H₂ h_eq
  obtain ⟨u₁, hu₁, _, hH₁⟩ := fixSwapToMulAut_spec H₁
  obtain ⟨u₂, hu₂, _, hH₂⟩ := fixSwapToMulAut_spec H₂
  have hsub : (H₁.1 : Subgroup (GL (Fin 2) F)) = (H₂.1 : Subgroup (GL (Fin 2) F)) := by
    rw [hH₁, hH₂, (zpowers_diag_powAut_eq_iff hu₁ hu₂).mpr h_eq]
  exact Subtype.ext (Subtype.ext hsub)

/-- Over a finite field $F$, `fixMulSwapToMulAut` is injective on $\mathrm{Fix}(da)$ for every
$d \in D(2, F)$. -/
theorem fixMulSwapToMulAut_injective {d : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2) :
    Function.Injective (fixMulSwapToMulAut (F := F) (m := m) hd) := by
  intro H₁ H₂ h_eq
  have hinj := fixSwapToMulAut_injective h_eq
  exact Subtype.ext (congrArg (fun x ↦ x.1) hinj)

/-- For $m$ dividing $|F| - 1$, the canonical map `fixSwapToMulAut` from $\mathrm{Fix}(a)$ to
$\mathrm{Aut}(\mathbb{Z}_m)$ is bijective if and only if $m = 2^t \cdot 3^s$ with $0 \le t \le 3$
and $0 \le s \le 1$. -/
theorem fixSwapToMulAut_bijective_iff (hm : m ∣ Nat.card F - 1) :
    Function.Bijective (fixSwapToMulAut (F := F) (m := m)) ↔
      ∃ t ≤ 3, ∃ s ≤ 1, m = 2 ^ t * 3 ^ s := by
  have hm_pos : 0 < m := pos_of_dvd_card_sub_one hm
  rw [← forall_sq_eq_one_mulAut_zmod_iff hm_pos]
  refine ⟨fun hbij l ↦ ?_, fun hall ↦ ⟨fixSwapToMulAut_injective, fun l ↦ ?_⟩⟩
  · obtain ⟨H, rfl⟩ := hbij.2 l
    exact fixSwapToMulAut_sq_eq_one H
  · obtain ⟨u, hu⟩ := exists_unit_orderOf_eq (F := F) hm
    exact ⟨⟨⟨Subgroup.zpowers (TauCeti.diagGL ![u, powAut u l]),
        zpowers_diag_powAut_mem_diagCyclicSubgroups hu l⟩,
        (mem_monomialFixedDiagCyclic_swapGL_iff _).mpr ⟨u, hu, l, hall l, rfl⟩⟩,
      fixSwapToMulAut_zpowers_diag_powAut hu (hall l)⟩

/-- For $m$ dividing $|F| - 1$ and any $d \in D(2, F)$, the canonical map `fixMulSwapToMulAut` from
$\mathrm{Fix}(da)$ to $\mathrm{Aut}(\mathbb{Z}_m)$ is bijective if and only if
$m = 2^t \cdot 3^s$ with $0 \le t \le 3$ and $0 \le s \le 1$. -/
theorem fixMulSwapToMulAut_bijective_iff (hm : m ∣ Nat.card F - 1) {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) :
    Function.Bijective (fixMulSwapToMulAut (F := F) (m := m) hd) ↔
      ∃ t ≤ 3, ∃ s ≤ 1, m = 2 ^ t * 3 ^ s := by
  have hsurj : Function.Surjective (fixMulSwapToMulAut (F := F) (m := m) hd) ↔
      Function.Surjective (fixSwapToMulAut (F := F) (m := m)) := by
    refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩
    · obtain ⟨H, hH⟩ := h l
      exact ⟨⟨H.1, (monomialFixedDiagCyclic_mul_swapGL_eq hd) ▸ H.2⟩, hH⟩
    · obtain ⟨H, hH⟩ := h l
      exact ⟨⟨H.1, (monomialFixedDiagCyclic_mul_swapGL_eq hd).symm ▸ H.2⟩, hH⟩
  have hbij : Function.Bijective (fixMulSwapToMulAut (F := F) (m := m) hd) ↔
      Function.Bijective (fixSwapToMulAut (F := F) (m := m)) :=
    ⟨fun h ↦ ⟨fixSwapToMulAut_injective, hsurj.mp h.2⟩,
      fun h ↦ ⟨fixMulSwapToMulAut_injective hd, hsurj.mpr h.2⟩⟩
  exact hbij.trans (fixSwapToMulAut_bijective_iff hm)

end FixToMulAut

/-! ### Cardinalities of $\hat{\mathcal{Y}}$, $\mathrm{Fix}(d)$, and $\mathrm{Fix}(da)$ -/

section FixedCardinalities

variable {F : Type*} [Field F] [Finite F] {m : ℕ}

private noncomputable def diagCyclicEquivZModProd (hm : m ∣ Nat.card F - 1) :
    diagCyclicSubgroups F m ≃
      {K : Subgroup (Multiplicative (ZMod m × ZMod m)) // IsCyclic K ∧ Nat.card K = m} :=
  let hm_pos : 0 < m := pos_of_dvd_card_sub_one hm
  let hex := exists_unit_orderOf_eq (F := F) hm
  let u : Fˣ := Classical.choose hex
  let hu : orderOf u = m := Classical.choose_spec hex
  let U := diagonalTorsionSubgroup F m
  let eU : U ≃* Multiplicative (ZMod m × ZMod m) := diagonalTorsionMulEquiv hm_pos hu
  let hU_contains : ∀ K : Subgroup (TauCeti.diagonalTorus F 2),
      IsCyclic K → Nat.card K = m → K ≤ U := fun K _ hKcard x hxK ↦ by
    rw [mem_diagonalTorsionSubgroup_iff, ← hKcard]
    exact congrArg Subtype.val
      (orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard (⟨x, hxK⟩ : K)))
  let toU : diagCyclicSubgroups F m → Subgroup U :=
    fun H ↦ (H.1.subgroupOf (TauCeti.diagonalTorus F 2)).subgroupOf U
  let fromU : Subgroup U → Subgroup (GL (Fin 2) F) :=
    fun K ↦ (K.map U.subtype).map (TauCeti.diagonalTorus F 2).subtype
  { toFun := fun H ↦
      let hH : H.1 ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic H.1 ∧ Nat.card H.1 = m :=
        mem_diagCyclicSubgroups_iff.mp H.2
      let H_diag := H.1.subgroupOf (TauCeti.diagonalTorus F 2)
      let e₁ : H_diag ≃* H.1 := H.1.subgroupOfEquivOfLe hH.1
      have hH_diag_cyc : IsCyclic H_diag :=
        let _ : IsCyclic H.1 := hH.2.1
        isCyclic_of_surjective e₁.symm e₁.symm.surjective
      have hH_diag_card : Nat.card H_diag = m := (Nat.card_congr e₁.toEquiv).trans hH.2.2
      let e₂ : toU H ≃* H_diag := H_diag.subgroupOfEquivOfLe
        (hU_contains H_diag hH_diag_cyc hH_diag_card)
      let e₃ := e₂.trans e₁
      let K := (toU H).map eU.toMonoidHom
      let e₄ := eU.subgroupMap (toU H)
      have hK_cyc : IsCyclic K :=
        let _ : IsCyclic H.1 := hH.2.1
        isCyclic_of_surjective (e₃.symm.trans e₄) (e₃.symm.trans e₄).surjective
      ⟨K, hK_cyc, by
        have hK : K = (toU H).map (eU : U →* Multiplicative (ZMod m × ZMod m)) := rfl
        rw [hK, ← Nat.card_congr e₄.toEquiv, Nat.card_congr e₃.toEquiv, hH.2.2]⟩
    invFun := fun K ↦
      let K₀ := K.1.comap eU.toMonoidHom
      let e₁ : K₀ ≃* K.1 :=
        (eU.subgroupMap K₀).trans (MulEquiv.subgroupCongr (by
          ext x
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨eU.symm x, by simpa [K₀] using hx,
            eU.apply_symm_apply x⟩⟩))
      have hle_diag : fromU K₀ ≤ TauCeti.diagonalTorus F 2 := by
        rintro x ⟨y, -, rfl⟩; exact y.2
      let e₂ : K₀ ≃* K₀.map U.subtype := K₀.equivMapOfInjective U.subtype Subtype.val_injective
      let e₃ : K₀.map U.subtype ≃* fromU K₀ :=
        (K₀.map U.subtype).equivMapOfInjective
          (TauCeti.diagonalTorus F 2).subtype Subtype.val_injective
      let e := e₁.symm.trans (e₂.trans e₃)
      ⟨fromU K₀, mem_diagCyclicSubgroups_iff.mpr ⟨hle_diag,
        let _ : IsCyclic K.1 := K.2.1
        isCyclic_of_surjective e e.surjective,
        by rw [← Nat.card_congr e.toEquiv, K.2.2]⟩⟩
    left_inv := fun H ↦ by
      ext x
      have hH : H.1 ≤ TauCeti.diagonalTorus F 2 ∧ IsCyclic H.1 ∧ Nat.card H.1 = m :=
        mem_diagCyclicSubgroups_iff.mp H.2
      let H_diag := H.1.subgroupOf (TauCeti.diagonalTorus F 2)
      let e₁ : H_diag ≃* H.1 := H.1.subgroupOfEquivOfLe hH.1
      have hH_diag_cyc : IsCyclic H_diag :=
        let _ : IsCyclic H.1 := hH.2.1
        isCyclic_of_surjective e₁.symm e₁.symm.surjective
      have hH_diag_card : Nat.card H_diag = m := (Nat.card_congr e₁.toEquiv).trans hH.2.2
      have hleU : H_diag ≤ U := hU_contains H_diag hH_diag_cyc hH_diag_card
      have hcomap : ((toU H).map eU.toMonoidHom).comap eU.toMonoidHom = toU H := by
        ext y
        simp [Subgroup.mem_comap, Subgroup.mem_map]
      have hmap_U : (toU H).map U.subtype = H_diag := Subgroup.map_subgroupOf_eq_of_le hleU
      have hmap_D : H_diag.map (TauCeti.diagonalTorus F 2).subtype = H.1 :=
        Subgroup.map_subgroupOf_eq_of_le hH.1
      change x ∈ fromU (((toU H).map eU.toMonoidHom).comap eU.toMonoidHom) ↔ x ∈ H.1
      rw [hcomap]
      change x ∈ ((toU H).map U.subtype).map (TauCeti.diagonalTorus F 2).subtype ↔ x ∈ H.1
      rw [hmap_U, hmap_D]
    right_inv := fun K ↦ by
      ext x
      have hle_diag : fromU (K.1.comap eU.toMonoidHom) ≤ TauCeti.diagonalTorus F 2 := by
        rintro y ⟨z, -, rfl⟩; exact z.2
      have hmap_sub₁ :
          (fromU (K.1.comap eU.toMonoidHom)).subgroupOf (TauCeti.diagonalTorus F 2) =
            (K.1.comap eU.toMonoidHom).map U.subtype := by
        rw [← Subgroup.map_subtype_inj, Subgroup.map_subgroupOf_eq_of_le hle_diag]
      have hmap_sub₂ : ((K.1.comap eU.toMonoidHom).map U.subtype).subgroupOf U =
          K.1.comap eU.toMonoidHom := by
        rw [← Subgroup.map_subtype_inj,
          Subgroup.map_subgroupOf_eq_of_le (Subgroup.map_subtype_le _)]
      change x ∈ (toU _).map eU.toMonoidHom ↔ x ∈ K.1
      simp only [toU, hmap_sub₁, hmap_sub₂]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨eU.symm x, by simpa using hx,
        eU.apply_symm_apply x⟩⟩ }

/-- Over a finite field $F$, when $m \mid |F| - 1$, the number of diagonal cyclic subgroups of
order $m$ in $D(2, F)$ equals $\rho(m)$. -/
theorem card_diagCyclicSubgroups_eq_rho (hm : m ∣ Nat.card F - 1) :
    Nat.card (diagCyclicSubgroups F m) = rho m := by
  rw [Nat.card_congr (diagCyclicEquivZModProd hm),
    card_cyclic_subgroups_zmod_prod (pos_of_dvd_card_sub_one hm)]

/-- When $m = 2^{\beta_0}$ with $\beta_0 \ge 1$ and $2^{\beta_0} \mid |F| - 1$, the number of
diagonal cyclic subgroups of order $2^{\beta_0}$ in $D(2, F)$ equals
$2^{\beta_0} + 2^{\beta_0 - 1}$. -/
theorem card_diagCyclicSubgroups_two_pow {β₀ : ℕ} (hβ₀ : 1 ≤ β₀) (hm : 2 ^ β₀ ∣ Nat.card F - 1) :
    Nat.card (diagCyclicSubgroups F (2 ^ β₀)) = 2 ^ β₀ + 2 ^ (β₀ - 1) := by
  rw [card_diagCyclicSubgroups_eq_rho hm]
  let p : Fin 0 → ℕ := finZeroElim
  let β : Fin 0 → ℕ := finZeroElim
  have hrho := rho_eq_rhoPrimeDecomp (r := 0) (m := 2 ^ β₀) (β₀ := β₀) (p := p) (β := β)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (by simp [Finset.univ_eq_empty])
  rw [hrho, rhoPrimeDecomp_def, ite_eq_right_iff.mpr (by omega), Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]

/-- Over a finite field $F$, when $m \mid |F| - 1$, every diagonal matrix $d \in D(2, F)$ fixes
exactly $\rho(m)$ diagonal cyclic subgroups of order $m$. -/
theorem card_monomialFixedDiagCyclic_diag_eq_rho (hm : m ∣ Nat.card F - 1)
    {d : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2) :
    Nat.card (monomialFixedDiagCyclic F m ⟨d, diagonalTorus_le_monomialSubgroup F hd⟩) =
      rho m := by
  rw [monomialFixedDiagCyclic_diag_eq_univ hd, Nat.card_congr (Equiv.Set.univ _),
    card_diagCyclicSubgroups_eq_rho hm]

/-- Over a finite field $F$, when $m \mid |F| - 1$, for every $d \in D(2, F)$, the cardinality of
$\mathrm{Fix}(da)$ equals $1$ plus the number of involutions of order $2$ in
$\mathrm{Aut}(\mathbb{Z}_m)$. -/
theorem card_monomialFixedDiagCyclic_mul_swapGL_eq_one_add_card_orderOf_two
    (hm : m ∣ Nat.card F - 1) {d : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2) :
    Nat.card (monomialFixedDiagCyclic F m
        ⟨d * swapGL F,
          (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
            (swapGL_mem_monomialSubgroup F)⟩) =
      1 + Nat.card {l : MulAut (Multiplicative (ZMod m)) // orderOf l = 2} := by
  obtain ⟨u, hu⟩ := exists_unit_orderOf_eq (F := F) hm
  have hm_pos : 0 < m := pos_of_dvd_card_sub_one hm
  rw [monomialFixedDiagCyclic_mul_swapGL_eq hd,
    ← Nat.card_congr (monomialFixedDiagCyclicSwapGLEquiv hu),
    card_sq_eq_one_mulAut_zmod hm_pos,
    card_orderOf_eq_two_mulAut_zmod_eq_delta_sub_one hm_pos]
  have hpos := delta_pos m
  omega

/-- Over a finite field $F$, when $m \mid |F| - 1$, for every $d \in D(2, F)$, the cardinality of
$\mathrm{Fix}(da)$ equals $\delta(m)$. -/
theorem card_monomialFixedDiagCyclic_mul_swapGL_eq_delta (hm : m ∣ Nat.card F - 1)
    {d : GL (Fin 2) F} (hd : d ∈ TauCeti.diagonalTorus F 2) :
    Nat.card (monomialFixedDiagCyclic F m
        ⟨d * swapGL F,
          (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F hd)
            (swapGL_mem_monomialSubgroup F)⟩) =
      delta m := by
  have hm_pos : 0 < m := pos_of_dvd_card_sub_one hm
  rw [card_monomialFixedDiagCyclic_mul_swapGL_eq_one_add_card_orderOf_two hm hd,
    card_orderOf_eq_two_mulAut_zmod_eq_delta_sub_one hm_pos]
  have hpos := delta_pos m
  omega

end FixedCardinalities

/-! ### Burnside's orbit formula and Theorem A -/

section BurnsideAndMainTheorem

/-- Burnside's orbit-counting formula for $M(2, F)$ acting on $\hat{\mathcal{Y}}$ by conjugation,
split over the cosets $D(2, F)$ and $D(2, F) \cdot a$. -/
theorem burnside_orbit_formula {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    2 * Nat.card (TauCeti.diagonalTorus F 2) * numReducibleCyclicConjClasses F m =
      (∑ᶠ d : TauCeti.diagonalTorus F 2,
        Nat.card (monomialFixedDiagCyclic F m ⟨d.1, diagonalTorus_le_monomialSubgroup F d.2⟩)) +
      (∑ᶠ d : TauCeti.diagonalTorus F 2,
        Nat.card (monomialFixedDiagCyclic F m
          ⟨d.1 * swapGL F,
            (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F d.2)
              (swapGL_mem_monomialSubgroup F)⟩)) := by
  classical
  cases nonempty_fintype F
  have hfin_diag : Finite (TauCeti.diagonalTorus F 2) :=
    Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
  have hfin_mon : Finite (monomialSubgroup F) :=
    Finite.of_equiv (TauCeti.diagonalTorus F 2 × Bool) (monomialCosetEquiv F)
  have hfin_sub : Finite (diagCyclicSubgroups F m) := by
    have hcard_rho := card_diagCyclicSubgroups_eq_rho (F := F) hm
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard_rho, rho_def]
    exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
      have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
      positivity
  have hfin_quot : Finite (diagCyclicMonomialClasses F m) :=
    Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective
  let _ : Fintype (TauCeti.diagonalTorus F 2) := Fintype.ofFinite _
  let _ : Fintype (monomialSubgroup F) := Fintype.ofFinite _
  let _ : Fintype (diagCyclicSubgroups F m) := Fintype.ofFinite _
  let _ : Fintype (diagCyclicMonomialClasses F m) := Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (monomialSubgroup F) (diagCyclicSubgroups F m)
  simp only [← Nat.card_eq_fintype_card] at hburn
  have hlhs : (∑ g : monomialSubgroup F,
      Nat.card (MulAction.fixedBy (diagCyclicSubgroups F m) g)) =
      (∑ d : TauCeti.diagonalTorus F 2,
        Nat.card (monomialFixedDiagCyclic F m
          ⟨d.1, diagonalTorus_le_monomialSubgroup F d.2⟩)) +
      (∑ d : TauCeti.diagonalTorus F 2,
        Nat.card (monomialFixedDiagCyclic F m
          ⟨d.1 * swapGL F,
            (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F d.2)
              (swapGL_mem_monomialSubgroup F)⟩)) := by
    rw [← Fintype.sum_equiv (monomialCosetEquiv F)
        (fun p ↦ Nat.card (MulAction.fixedBy (diagCyclicSubgroups F m) (monomialCosetEquiv F p)))
        (fun g ↦ Nat.card (MulAction.fixedBy (diagCyclicSubgroups F m) g))
        (fun _ ↦ rfl),
      Fintype.sum_prod_type_right]
    rw [Fintype.sum_bool, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun d _ ↦ ?_
    · have hcos : monomialCosetEquiv F (d, false) =
          ⟨d.1, diagonalTorus_le_monomialSubgroup F d.2⟩ :=
        Subtype.ext (monomialCosetEquiv_false d)
      rw [hcos, ← monomialFixedDiagCyclic_def]
    · have hcos : monomialCosetEquiv F (d, true) =
          ⟨d.1 * swapGL F,
            (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F d.2)
              (swapGL_mem_monomialSubgroup F)⟩ :=
        Subtype.ext (monomialCosetEquiv_true d)
      rw [hcos, ← monomialFixedDiagCyclic_def]
  have hcard_mon :
      Nat.card (monomialSubgroup F) = 2 * Nat.card (TauCeti.diagonalTorus F 2) := by
    rw [card_monomialSubgroup, TauCeti.natCard_diagonalTorus]
  have hquot :
      Nat.card (Quotient (MulAction.orbitRel (monomialSubgroup F) (diagCyclicSubgroups F m))) =
        Nat.card (diagCyclicMonomialClasses F m) := rfl
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← hlhs, hburn, hquot,
    ← numReducibleCyclicConjClasses_eq_card_diagCyclicMonomialClasses hm, hcard_mon]
  ring

/-- Twice the number of $\mathrm{GL}(2, F)$-conjugacy classes of reducible cyclic subgroups of
order $m \mid |F| - 1$ equals $\rho(m) + \delta(m)$. -/
theorem two_mul_numReducibleCyclicConjClasses_eq {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    2 * numReducibleCyclicConjClasses F m = rho m + delta m := by
  classical
  have hfin_diag : Finite (TauCeti.diagonalTorus F 2) :=
    Finite.of_equiv (Fin 2 → Fˣ) (TauCeti.diagonalTorusEquiv F 2).toEquiv
  let _ : Fintype (TauCeti.diagonalTorus F 2) := Fintype.ofFinite _
  have hburn := burnside_orbit_formula hm
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hburn
  have hsum₁ : (∑ d : TauCeti.diagonalTorus F 2,
      Nat.card (monomialFixedDiagCyclic F m ⟨d.1, diagonalTorus_le_monomialSubgroup F d.2⟩)) =
      Nat.card (TauCeti.diagonalTorus F 2) * rho m := by
    have hcon : ∀ d : TauCeti.diagonalTorus F 2,
        Nat.card (monomialFixedDiagCyclic F m
          ⟨d.1, diagonalTorus_le_monomialSubgroup F d.2⟩) = rho m :=
      fun d ↦ card_monomialFixedDiagCyclic_diag_eq_rho hm d.2
    simp only [hcon, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hsum₂ : (∑ d : TauCeti.diagonalTorus F 2,
      Nat.card (monomialFixedDiagCyclic F m
        ⟨d.1 * swapGL F,
          (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F d.2)
            (swapGL_mem_monomialSubgroup F)⟩)) =
      Nat.card (TauCeti.diagonalTorus F 2) * delta m := by
    have hcon : ∀ d : TauCeti.diagonalTorus F 2,
        Nat.card (monomialFixedDiagCyclic F m
          ⟨d.1 * swapGL F,
            (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F d.2)
              (swapGL_mem_monomialSubgroup F)⟩) = delta m :=
      fun d ↦ card_monomialFixedDiagCyclic_mul_swapGL_eq_delta hm d.2
    simp only [hcon, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hsum₁, hsum₂, ← mul_add, mul_assoc, mul_comm (Nat.card (TauCeti.diagonalTorus F 2)),
    ← mul_assoc] at hburn
  rw [mul_comm (2 * numReducibleCyclicConjClasses F m)] at hburn
  exact Nat.eq_of_mul_eq_mul_left (card_diagonalTorus_pos F) hburn

/-- Intrinsic counting formula for the number of $\mathrm{GL}(2, F)$-conjugacy classes of
reducible cyclic subgroups of order $m \mid |F| - 1$. -/
theorem numReducibleCyclicConjClasses_eq {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    numReducibleCyclicConjClasses F m = (rho m + delta m) / 2 := by
  have h := two_mul_numReducibleCyclicConjClasses_eq hm
  omega

/-- Rational-valued counting formula for the number of $\mathrm{GL}(2, F)$-conjugacy classes of
reducible cyclic subgroups of order $m \mid |F| - 1$. -/
theorem numReducibleCyclicConjClasses_rat_eq {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    (numReducibleCyclicConjClasses F m : ℚ) = ((rho m : ℚ) + (delta m : ℚ)) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (two_mul_numReducibleCyclicConjClasses_eq hm)
  push_cast at h
  linarith

/-- Prime-power finite-field counting formula matching the prime-factorization decomposition
$m = 2^{\beta_0} \prod_{i=1}^r p_i^{\beta_i}$ dividing $q - 1$ where $|F| = q = p^k$. -/
theorem numReducibleCyclicConjClasses_prime_decomp {F : Type*} [Field F] [Finite F] {p k : ℕ}
    (hq : Nat.card F = p ^ k) {m r β₀ : ℕ} {p_odd β : Fin r → ℕ}
    (hm_dvd : m ∣ p ^ k - 1) (hp_prime : ∀ i, (p_odd i).Prime) (hp_odd : ∀ i, Odd (p_odd i))
    (hp_inj : Function.Injective p_odd) (hβ : ∀ i, 1 ≤ β i)
    (hm_eq : m = 2 ^ β₀ * ∏ i, p_odd i ^ β i) :
    numReducibleCyclicConjClasses F m =
      (rhoPrimeDecomp β₀ p_odd β + deltaPrimeDecomp r β₀) / 2 := by
  have hm : m ∣ Nat.card F - 1 := hq ▸ hm_dvd
  rw [numReducibleCyclicConjClasses_eq hm, rho_eq_rhoPrimeDecomp hp_prime hp_odd hp_inj hβ hm_eq,
    delta_eq_deltaPrimeDecomp hp_prime hp_odd hp_inj hβ hm_eq]

/-- Rational-valued prime-factorization counting formula for $N(m)$ when $|F| = p^k$ and
$m = 2^{\beta_0} \prod_{i=1}^r p_i^{\beta_i} \mid p^k - 1$. -/
theorem numReducibleCyclicConjClasses_prime_decomp_rat {F : Type*} [Field F] [Finite F] {p k : ℕ}
    (hq : Nat.card F = p ^ k) {m r β₀ : ℕ} {p_odd β : Fin r → ℕ}
    (hm_dvd : m ∣ p ^ k - 1) (hp_prime : ∀ i, (p_odd i).Prime) (hp_odd : ∀ i, Odd (p_odd i))
    (hp_inj : Function.Injective p_odd) (hβ : ∀ i, 1 ≤ β i)
    (hm_eq : m = 2 ^ β₀ * ∏ i, p_odd i ^ β i) :
    (numReducibleCyclicConjClasses F m : ℚ) =
      ((rhoPrimeDecomp β₀ p_odd β : ℚ) + (deltaPrimeDecomp r β₀ : ℚ)) / 2 := by
  have hm : m ∣ Nat.card F - 1 := hq ▸ hm_dvd
  rw [numReducibleCyclicConjClasses_rat_eq hm,
    rho_eq_rhoPrimeDecomp hp_prime hp_odd hp_inj hβ hm_eq,
    delta_eq_deltaPrimeDecomp hp_prime hp_odd hp_inj hβ hm_eq]

/-- Over a finite field $F$, when $m \mid |F| - 1$, the family of completely reducible
non-irreducible cyclic subgroups of order $m$ coincides with `reducibleCyclicSubgroups F m`. -/
theorem completelyReducible_not_irreducible_cyclic_eq {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    {H : Subgroup (GL (Fin 2) F) |
        IsCompletelyReducibleSubgroup H ∧ ¬ IsIrreducibleSubgroup H ∧ IsCyclic H ∧
          Nat.card H = m} =
      reducibleCyclicSubgroups F m := by
  ext H
  rw [Set.mem_ofPred_eq, mem_reducibleCyclicSubgroups_iff, not_isIrreducibleSubgroup_iff]
  refine ⟨fun ⟨_, hred, hcyc, hcard⟩ ↦ ⟨hred, hcyc, hcard⟩, fun ⟨hred, hcyc, hcard⟩ ↦ ?_⟩
  exact ⟨isCompletelyReducibleSubgroup_of_dvd_card_sub_one hcard hm, hred, hcyc, hcard⟩

/-- Over a finite field $F$, when $m \mid |F| - 1$, every cyclic subgroup of
$\mathrm{GL}(\mathrm{Fin}\,2, F)$ of order $m$ is reducible, so the set of all cyclic subgroups
of order $m$ coincides with `reducibleCyclicSubgroups F m`. -/
theorem cyclicSubgroups_eq_reducibleCyclicSubgroups {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    {H : Subgroup (GL (Fin 2) F) | IsCyclic H ∧ Nat.card H = m} =
      reducibleCyclicSubgroups F m := by
  ext H
  rw [Set.mem_ofPred_eq, mem_reducibleCyclicSubgroups_iff]
  exact ⟨fun ⟨hcyc, hcard⟩ ↦
      ⟨isReducibleSubgroup_of_isCyclic_of_dvd_card_sub_one hcyc hcard hm, hcyc, hcard⟩,
    fun ⟨_, hcyc, hcard⟩ ↦ ⟨hcyc, hcard⟩⟩

end BurnsideAndMainTheorem

/-! ### Concrete intended-domain benchmarks -/

section ConcreteBenchmarks

private theorem zmod_prime_card (p : ℕ) : Nat.card (ZMod p) = p ^ 1 := by
  rw [Nat.card_zmod, pow_one]

local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- Concrete prime-field instantiation at $q = 13$, $m = 12 = 2^2 \cdot 3^1$:
$N(12) = (\rho(12) + \delta(12)) / 2 = ((4+2)(3+1) + 2^2) / 2 = 14$. -/
theorem numReducibleCyclicConjClasses_zmod13_twelve :
    numReducibleCyclicConjClasses (ZMod 13) 12 = 14 := by
  let p_odd : Fin 1 → ℕ := ![3]
  let β : Fin 1 → ℕ := ![1]
  have h := numReducibleCyclicConjClasses_prime_decomp (F := ZMod 13) (p := 13) (k := 1)
    (zmod_prime_card 13) (m := 12) (r := 1) (β₀ := 2) (p_odd := p_odd) (β := β)
    (by decide) (fun i ↦ by fin_cases i; decide) (fun i ↦ by fin_cases i; decide)
    (fun i j _ ↦ Subsingleton.elim i j) (fun i ↦ by fin_cases i; decide) (by decide)
  rw [h, rhoPrimeDecomp_def, deltaPrimeDecomp_def]
  simp [p_odd, β]

/-- Concrete prime-field instantiation at $q = 17$, $m = 8 = 2^3$:
$N(8) = (\rho(8) + \delta(8)) / 2 = ((8+4) + 2^2) / 2 = 8$. -/
theorem numReducibleCyclicConjClasses_zmod17_eight :
    numReducibleCyclicConjClasses (ZMod 17) 8 = 8 := by
  let p_odd : Fin 0 → ℕ := finZeroElim
  let β : Fin 0 → ℕ := finZeroElim
  have h := numReducibleCyclicConjClasses_prime_decomp (F := ZMod 17) (p := 17) (k := 1)
    (zmod_prime_card 17) (m := 8) (r := 0) (β₀ := 3) (p_odd := p_odd) (β := β)
    (by decide) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (by simp [Finset.univ_eq_empty])
  rw [h, rhoPrimeDecomp_def, deltaPrimeDecomp_def]
  simp [Finset.univ_eq_empty]

/-- Concrete prime-field instantiation at $q = 31$, $m = 15 = 3 \cdot 5$:
$N(15) = (\rho(15) + \delta(15)) / 2 = ((3+1)(5+1) + 2^2) / 2 = 14$. -/
theorem numReducibleCyclicConjClasses_zmod31_fifteen :
    numReducibleCyclicConjClasses (ZMod 31) 15 = 14 := by
  let p_odd : Fin 2 → ℕ := ![3, 5]
  let β : Fin 2 → ℕ := ![1, 1]
  have h := numReducibleCyclicConjClasses_prime_decomp (F := ZMod 31) (p := 31) (k := 1)
    (zmod_prime_card 31) (m := 15) (r := 2) (β₀ := 0) (p_odd := p_odd) (β := β)
    (by decide) (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p_odd])
    (fun i ↦ by fin_cases i <;> decide) (by simp [p_odd, β, Fin.prod_univ_two])
  rw [h, rhoPrimeDecomp_def, deltaPrimeDecomp_def]
  simp [p_odd, β, Fin.prod_univ_two]

end ConcreteBenchmarks

end Papers.arxiv_2409_07244
