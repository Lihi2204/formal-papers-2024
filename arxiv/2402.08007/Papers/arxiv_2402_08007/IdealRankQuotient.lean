module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08007.OrderZeta

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.NumberTheory.LocalField.Monogenic

/-!
# Rank-2 Ideals, Index Scaling, and Conductor Quotient Isomorphism

This module formalizes the rank characterization of finite-index ideals in $\mathcal{O}_n$,
elementary-divisor index formulas for $[\mathcal{O}_n : \mathcal{O}_{n+1}] = q$ and
$[I : p I] = q^2$, and the conductor quotient ring isomorphism
$\psi_n : \mathcal{O}_n / p^n \mathcal{O}_0 \simeq_{+*} \mathcal{O}_K / p^n \mathcal{O}_K$
from Section 3 of Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*
(`arXiv:2402.08007v1`).

## Main declarations

- `Papers.«arxiv-2402.08007».ideal_moduleFree_and_finrank_le_two`,
  `Papers.«arxiv-2402.08007».finite_quotient_iff_finrank_eq_two`: every ideal
  of $\mathcal{O}_n$ is free over $\mathcal{O}_K$ of rank $\le 2$, with rank $2$ iff finite
  index.
- `Papers.«arxiv-2402.08007».natCard_mainOrder_quotient_succ`,
  `Papers.«arxiv-2402.08007».natCard_ideal_quotient_smul_uniformizer`,
  `Papers.«arxiv-2402.08007».natCard_mainOrder_quotient_mul_uniformizer`: index formulas
  $[\mathcal{O}_n :
  \mathcal{O}_{n+1}] = q$, $[I : \mathfrak{m}_K I] = q^2$, and $[\mathcal{O}_n : p I] =
  q^2 [\mathcal{O}_n : I]$.
- `Papers.«arxiv-2402.08007».condIdeal`, `Papers.«arxiv-2402.08007».psiHom`,
  `Papers.«arxiv-2402.08007».psiHom_surjective`, `Papers.«arxiv-2402.08007».ker_psiHom`,
  `Papers.«arxiv-2402.08007».mainOrderQuotientCondEquiv`: conductor quotient homomorphism $\psi_n$
  and isomorphism
  $\mathcal{O}_n / \mathfrak{m}_K^n \mathcal{O}_0 \simeq_{+*} \mathcal{O}_K /
  \mathfrak{m}_K^n$.

## Source correspondence

- Section 3 (`sectionarithmetic`, rank-2 ideals): `ideal_moduleFree_and_finrank_le_two`,
  `finite_quotient_iff_finrank_eq_two`, `natCard_mainOrder_quotient_succ`,
  `natCard_ideal_quotient_smul_uniformizer`, `natCard_mainOrder_quotient_mul_uniformizer`.
- Section 3 (`quotientequality`): `condIdeal`, `psiHom`, `psiHom_surjective`, `ker_psiHom`,
  `mainOrderQuotientCondEquiv`.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

section IdealRankQuotient

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {O₀ : Type*} [CommRing O₀] [Algebra 𝒪[K] O₀]

/-! ### Section 3 Prop 3.6: Ideal rank, finite index, and index formulas -/

/-- Every ideal `I` of `mainOrder K O₀ n` is a free `𝒪[K]`-module of rank at most `2`. -/
theorem ideal_moduleFree_and_finrank_le_two (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (I : Ideal (mainOrder K O₀ n)) :
    Module.Free 𝒪[K] (I.restrictScalars 𝒪[K]) ∧
      Module.finrank 𝒪[K] (I.restrictScalars 𝒪[K]) ≤ 2 := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let b := mainOrderBasis pb hdim hp n
  obtain ⟨k, bk⟩ := Submodule.basisOfPid b (I.restrictScalars 𝒪[K])
  have hfree : Module.Free 𝒪[K] (I.restrictScalars 𝒪[K]) := Module.Free.of_basis bk
  have hfin : Module.Finite 𝒪[K] (mainOrder K O₀ n) := Module.Finite.of_basis b
  have hle : Module.finrank 𝒪[K] (I.restrictScalars 𝒪[K]) ≤
      Module.finrank 𝒪[K] (mainOrder K O₀ n) :=
    Submodule.finrank_le (I.restrictScalars 𝒪[K])
  rw [mainOrder_finrank_eq_two pb hdim n] at hle
  exact ⟨hfree, hle⟩

/-- An ideal `I` of `mainOrder K O₀ n` has finite index if and only if its `𝒪[K]`-rank equals `2`.
-/
theorem finite_quotient_iff_finrank_eq_two (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (I : Ideal (mainOrder K O₀ n)) :
    Finite (mainOrder K O₀ n ⧸ I) ↔ Module.finrank 𝒪[K] (I.restrictScalars 𝒪[K]) = 2 := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let b := mainOrderBasis pb hdim hp n
  let N : Submodule 𝒪[K] (mainOrder K O₀ n) := I.restrictScalars 𝒪[K]
  have hqequiv : (mainOrder K O₀ n ⧸ I) ≃ (mainOrder K O₀ n ⧸ N) :=
    (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] I).toEquiv.symm
  have hrankM : Module.finrank 𝒪[K] (mainOrder K O₀ n) = 2 := mainOrder_finrank_eq_two pb hdim n
  constructor
  · intro hfin
    have hfinN : Finite (mainOrder K O₀ n ⧸ N) := Finite.of_equiv _ hqequiv
    obtain ⟨m, snf⟩ := Submodule.smithNormalForm b N
    have hrankN : Module.finrank 𝒪[K] N = m := by
      rw [Module.finrank_eq_card_basis snf.bN, Fintype.card_fin]
    have hmle : m ≤ 2 := by
      rw [← hrankN]
      exact (ideal_moduleFree_and_finrank_le_two pb hdim n I).2
    by_contra hne
    have hmlt : m < 2 := lt_of_le_of_ne hmle (by rwa [← hrankN])
    have hnot_surj : ¬ Function.Surjective snf.f := fun hsurj ↦ by
      have hcard := Fintype.card_le_of_surjective snf.f hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨j, hj⟩ := hnot_surj
    have hnotmem : j ∉ Set.range snf.f := by
      rintro ⟨i, hi⟩
      exact hj i hi
    have hker : N ≤ LinearMap.ker (snf.bM.coord j) := snf.le_ker_coord_of_notMem_range hnotmem
    let φ : (mainOrder K O₀ n ⧸ N) →ₗ[𝒪[K]] 𝒪[K] := Submodule.liftQ N (snf.bM.coord j) hker
    have hsurj : Function.Surjective φ := by
      intro r
      refine ⟨Submodule.Quotient.mk (r • snf.bM j), ?_⟩
      simp [φ]
    have hfinO : Finite 𝒪[K] := Finite.of_surjective φ hsurj
    exact not_finite 𝒪[K]
  · intro hrank
    have hrankEq : Module.finrank 𝒪[K] N = Module.finrank 𝒪[K] (mainOrder K O₀ n) := by
      rw [hrank, hrankM]
    let e := N.quotientEquivPiSpan b hrankEq
    have hfin_pi : Finite (∀ i : Fin 2,
        𝒪[K] ⧸ Ideal.span ({Submodule.smithNormalFormCoeffs b hrankEq i} : Set 𝒪[K])) := by
      have : ∀ i : Fin 2,
          Finite (𝒪[K] ⧸ Ideal.span ({Submodule.smithNormalFormCoeffs b hrankEq i} : Set 𝒪[K])) :=
        fun i ↦ Ring.HasFiniteQuotients.finiteQuotient (by
          rw [ne_eq, Ideal.span_singleton_eq_bot]
          exact Submodule.smithNormalFormCoeffs_ne_zero b hrankEq i)
      infer_instance
    exact Finite.of_equiv _ (e.toEquiv.symm.trans hqequiv.symm)

/-- The index `[𝒪_n : 𝒪_{n+1}]` equals `q = Nat.card 𝓀[K]`. -/
theorem natCard_mainOrder_quotient_succ (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Nat.card (mainOrder K O₀ n ⧸
      (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap.range) =
      Nat.card 𝓀[K] := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let b := mainOrderBasis pb hdim hp n
  let ιMap := (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap
  let R : Submodule 𝒪[K] (mainOrder K O₀ n) := LinearMap.range ιMap
  let φ : mainOrder K O₀ n →ₗ[𝒪[K]] (𝒪[K] ⧸ 𝓂[K]) :=
    (Ideal.Quotient.mkₐ 𝒪[K] 𝓂[K]).toLinearMap.comp (b.coord 1)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨r • b 1, ?_⟩
    change Ideal.Quotient.mkₐ 𝒪[K] 𝓂[K] (b.coord 1 (r • b 1)) = Ideal.Quotient.mk 𝓂[K] r
    rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Ideal.Quotient.mkₐ_eq_mk]
  have hker : LinearMap.ker φ = R := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hz := b.sum_repr z
    rw [Fin.sum_univ_two] at hz
    have hval : (z : O₀) =
        algebraMap 𝒪[K] O₀ (b.repr z 0) +
          algebraMap 𝒪[K] O₀ (b.repr z 1 * p ^ n) * pb.gen := by
      have h1 := congrArg (fun x : mainOrder K O₀ n ↦ (x : O₀)) hz.symm
      rw [Subalgebra.coe_add, SetLike.val_smul, SetLike.val_smul,
        mainOrderBasis_zero pb hdim hp n, mainOrderBasis_one pb hdim hp n] at h1
      simp only [Algebra.smul_def, mul_one, map_mul, mul_assoc] at h1 ⊢
      exact h1
    change Ideal.Quotient.mk 𝓂[K] (b.repr z 1) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, hp.maximalIdeal_eq, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have h1 : (z : O₀) =
          algebraMap 𝒪[K] O₀ (b.repr z 0) +
            algebraMap 𝒪[K] O₀ (c * p ^ (n + 1)) * pb.gen := by
        rw [hval, hc, pow_succ', mul_assoc, mul_left_comm p c (p ^ n)]
      have hmem : (z : O₀) ∈ mainOrder K O₀ (n + 1) := by
        rw [mem_mainOrder_iff_exists_unique pb hdim hp (n + 1)]
        refine ⟨(b.repr z 0, c), h1, ?_⟩
        rintro ⟨a', b'⟩ h'
        obtain ⟨ha, hb⟩ := mainOrder_coords_eq pb hdim hp (n + 1) (h'.symm.trans h1)
        exact Prod.ext ha hb
      exact ⟨⟨(z : O₀), hmem⟩, Subtype.ext rfl⟩
    · rintro ⟨w, hw_eq⟩
      obtain ⟨⟨a, c⟩, hw, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp (n + 1) w.1).mp w.2
      have hval_w : (w : O₀) =
          algebraMap 𝒪[K] O₀ (b.repr z 0) +
            algebraMap 𝒪[K] O₀ (b.repr z 1 * p ^ n) * pb.gen := by
        have hcoe : (w : O₀) = (z : O₀) := congrArg Subtype.val hw_eq
        exact hcoe.trans hval
      have h1 : (w : O₀) = algebraMap 𝒪[K] O₀ a +
          algebraMap 𝒪[K] O₀ ((p * c) * p ^ n) * pb.gen := by
        rw [hw, pow_succ', mul_left_comm c p (p ^ n), ← mul_assoc]
      obtain ⟨_, hsnd⟩ := mainOrder_coords_eq pb hdim hp n (hval_w.symm.trans h1)
      exact ⟨c, hsnd⟩
  have heq : (mainOrder K O₀ n ⧸ R) ≃ₗ[𝒪[K]] (𝒪[K] ⧸ 𝓂[K]) :=
    (Submodule.quotEquivOfEq R (LinearMap.ker φ) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective φ hsurj)
  exact Nat.card_congr heq.toEquiv

/-- For any `𝒪[K]`-module `M` equipped with a `Fin 2`-basis, the quotient `M / 𝓂[K] M` has
cardinality `(Nat.card 𝓀[K]) ^ 2`. -/
private lemma natCard_quotient_maximalIdeal_smul_of_basis {M : Type*} [AddCommGroup M]
    [Module 𝒪[K] M] (bM : Module.Basis (Fin 2) 𝒪[K] M) :
    Nat.card (M ⧸ Submodule.toAddSubgroup (R := 𝒪[K]) (M := M) (𝓂[K] • (⊤ : Submodule 𝒪[K] M))) =
      (Nat.card 𝓀[K]) ^ 2 := by
  let fAdd : M →+ ((𝒪[K] ⧸ 𝓂[K]) × (𝒪[K] ⧸ 𝓂[K])) :=
    { toFun := fun x ↦ (Ideal.Quotient.mk 𝓂[K] (bM.coord 0 x),
        Ideal.Quotient.mk 𝓂[K] (bM.coord 1 x))
      map_zero' := by
        rw [map_zero, map_zero, map_zero, Prod.mk_eq_zero]
        exact ⟨rfl, rfl⟩
      map_add' := fun x y ↦ by
        rw [map_add, map_add, map_add, map_add]
        rfl }
  have hsurj : Function.Surjective fAdd := by
    rintro ⟨y₀, y₁⟩
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective y₀
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
    refine ⟨r₀ • bM 0 + r₁ • bM 1, ?_⟩
    ext
    · change Ideal.Quotient.mk 𝓂[K] (bM.coord 0 (r₀ • bM 0 + r₁ • bM 1)) = _
      rw [map_add, map_smul, map_smul, bM.coord_apply, bM.coord_apply, bM.repr_self, bM.repr_self]
      simp
    · change Ideal.Quotient.mk 𝓂[K] (bM.coord 1 (r₀ • bM 0 + r₁ • bM 1)) = _
      rw [map_add, map_smul, map_smul, bM.coord_apply, bM.coord_apply, bM.repr_self, bM.repr_self]
      simp
  have hker : fAdd.ker =
      Submodule.toAddSubgroup (R := 𝒪[K]) (M := M) (𝓂[K] • (⊤ : Submodule 𝒪[K] M)) := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change (Ideal.Quotient.mk 𝓂[K] (bM.coord 0 x), Ideal.Quotient.mk 𝓂[K] (bM.coord 1 x)) = 0 ↔
      x ∈ (𝓂[K] • (⊤ : Submodule 𝒪[K] M))
    rw [Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨h0, h1⟩
      have hsum := (bM.sum_repr x).symm
      rw [Fin.sum_univ_two] at hsum
      rw [hsum]
      exact (𝓂[K] • (⊤ : Submodule 𝒪[K] M)).add_mem
        (Submodule.smul_mem_smul h0 Submodule.mem_top)
        (Submodule.smul_mem_smul h1 Submodule.mem_top)
    · intro hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr y _
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact ⟨Ideal.mul_mem_right _ _ hr, Ideal.mul_mem_right _ _ hr⟩
      · rintro y z ⟨hy0, hy1⟩ ⟨hz0, hz1⟩
        rw [map_add, map_add]
        exact ⟨𝓂[K].add_mem hy0 hz0, 𝓂[K].add_mem hy1 hz1⟩
  let e1 := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective fAdd hsurj)
  rw [Nat.card_congr e1.toEquiv, Nat.card_prod, sq]
  rfl

/-- For every finite-index ideal `I` of `mainOrder K O₀ n`, the quotient `I / 𝓂[K] I` has
cardinality `q² = (Nat.card 𝓀[K]) ^ 2`. -/
theorem natCard_ideal_quotient_smul_uniformizer (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) {I : Ideal (mainOrder K O₀ n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n)) :
    Nat.card (↥(I.restrictScalars 𝒪[K]) ⧸
      Submodule.toAddSubgroup (R := 𝒪[K]) (M := ↥(I.restrictScalars 𝒪[K]))
        (𝓂[K] • (⊤ : Submodule 𝒪[K] ↥(I.restrictScalars 𝒪[K])))) =
      (Nat.card 𝓀[K]) ^ 2 := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hfree : Module.Free 𝒪[K] ↥(I.restrictScalars 𝒪[K]) :=
    (ideal_moduleFree_and_finrank_le_two pb hdim n I).1
  have hrank : Module.finrank 𝒪[K] ↥(I.restrictScalars 𝒪[K]) = 2 :=
    (finite_quotient_iff_finrank_eq_two pb hdim n I).mp hI
  have hfin : Module.Finite 𝒪[K] ↥(I.restrictScalars 𝒪[K]) := by
    obtain ⟨k, bk⟩ := Submodule.basisOfPid (mainOrderBasis pb hdim hp n) (I.restrictScalars 𝒪[K])
    exact Module.Finite.of_basis bk
  exact natCard_quotient_maximalIdeal_smul_of_basis
    (Module.finBasisOfFinrankEq 𝒪[K] ↥(I.restrictScalars 𝒪[K]) hrank)

/-- For every finite-index ideal `I` of `mainOrder K O₀ n` and every uniformizer `p` of `𝒪[K]`,
the ideal `p • I` has index `q² * [O_n : I]` in `O_n`. -/
theorem natCard_mainOrder_quotient_mul_uniformizer (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {I : Ideal (mainOrder K O₀ n)}
    (hI : I ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n)) :
    Nat.card (mainOrder K O₀ n ⧸ (Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * I)) =
      (Nat.card 𝓀[K]) ^ 2 * Nat.card (mainOrder K O₀ n ⧸ I) := by
  let pI : Ideal (mainOrder K O₀ n) := Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * I
  have hpI_le : pI ≤ I := Ideal.mul_le_right
  let pN : Submodule 𝒪[K] (mainOrder K O₀ n) := pI.restrictScalars 𝒪[K]
  have hpN_le : pN ≤ I.restrictScalars 𝒪[K] := hpI_le
  have hcard_mul := Submodule.card_quotient_mul_card_quotient (I.restrictScalars 𝒪[K]) pN hpN_le
  have hsub : Submodule.toAddSubgroup (R := 𝒪[K]) (M := ↥(I.restrictScalars 𝒪[K]))
        (pN.comap (I.restrictScalars 𝒪[K]).subtype) =
      Submodule.toAddSubgroup (R := 𝒪[K]) (M := ↥(I.restrictScalars 𝒪[K]))
        (𝓂[K] • (⊤ : Submodule 𝒪[K] ↥(I.restrictScalars 𝒪[K]))) := by
    ext y
    change y.1 ∈ pI ↔ y ∈ 𝓂[K] • (⊤ : Submodule 𝒪[K] ↥(I.restrictScalars 𝒪[K]))
    constructor
    · intro hxp
      suffices h : ∀ z, z ∈ pI →
          ∃ hz : z ∈ I, (⟨z, hz⟩ : ↥(I.restrictScalars 𝒪[K])) ∈
            𝓂[K] • (⊤ : Submodule 𝒪[K] ↥(I.restrictScalars 𝒪[K])) from (h y.1 hxp).2
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro r hr w hw
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨s, rfl⟩ := hr
        have hsw : s * w ∈ I := I.mul_mem_left s hw
        have hmem : algebraMap 𝒪[K] (mainOrder K O₀ n) p * s * w ∈ I := I.mul_mem_left _ hw
        refine ⟨hmem, ?_⟩
        have heq : (⟨algebraMap 𝒪[K] (mainOrder K O₀ n) p * s * w, hmem⟩ :
            ↥(I.restrictScalars 𝒪[K])) =
            p • (⟨s * w, hsw⟩ : ↥(I.restrictScalars 𝒪[K])) := by
          apply Subtype.ext
          change algebraMap 𝒪[K] (mainOrder K O₀ n) p * s * w = p • (s * w)
          rw [Algebra.smul_def, mul_assoc]
        rw [heq]
        exact Submodule.smul_mem_smul
          (hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p) Submodule.mem_top
      · rintro a b ⟨haI, ha⟩ ⟨hbI, hb⟩
        exact ⟨I.add_mem haI hbI,
          (𝓂[K] • (⊤ : Submodule 𝒪[K] ↥(I.restrictScalars 𝒪[K]))).add_mem ha hb⟩
    · intro hxm
      refine Submodule.smul_induction_on hxm ?_ ?_
      · intro r hr w _
        rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hr
        obtain ⟨c, rfl⟩ := hr
        change (p * c) • w.1 ∈ pI
        rw [Algebra.smul_def, map_mul, mul_assoc]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
          (I.mul_mem_left (algebraMap 𝒪[K] (mainOrder K O₀ n) c) w.2)
      · intro a b ha hb
        exact pI.add_mem ha hb
  have hquot_card :
      Nat.card (↥(I.restrictScalars 𝒪[K]) ⧸
        Submodule.toAddSubgroup (R := 𝒪[K]) (M := ↥(I.restrictScalars 𝒪[K]))
          (pN.comap (I.restrictScalars 𝒪[K]).subtype)) =
        (Nat.card 𝓀[K]) ^ 2 := by
    rw [Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hsub).toEquiv]
    exact natCard_ideal_quotient_smul_uniformizer pb hdim n hI
  have hqI : Nat.card (mainOrder K O₀ n ⧸ I) =
      Nat.card (mainOrder K O₀ n ⧸ I.restrictScalars 𝒪[K]) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] I).toEquiv.symm
  have hqpI : Nat.card (mainOrder K O₀ n ⧸ pI) = Nat.card (mainOrder K O₀ n ⧸ pN) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] pI).toEquiv.symm
  have hqSub : Nat.card ((I.restrictScalars 𝒪[K]).map (Submodule.mkQ pN)) =
      Nat.card (↥(I.restrictScalars 𝒪[K]) ⧸
        Submodule.toAddSubgroup (R := 𝒪[K]) (M := ↥(I.restrictScalars 𝒪[K]))
          (pN.comap (I.restrictScalars 𝒪[K]).subtype)) := by
    let f : ↥(I.restrictScalars 𝒪[K]) →+ ((I.restrictScalars 𝒪[K]).map (Submodule.mkQ pN)) :=
      { toFun := fun x ↦ ⟨Submodule.Quotient.mk x.1, ⟨x.1, x.2, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero (Submodule.mkQ pN))
        map_add' := fun a b ↦ Subtype.ext (map_add (Submodule.mkQ pN) a.1 b.1) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    have hf_ker : f.ker =
        Submodule.toAddSubgroup (R := 𝒪[K]) (M := ↥(I.restrictScalars 𝒪[K]))
          (pN.comap (I.restrictScalars 𝒪[K]).subtype) := by
      ext ⟨x, hx⟩
      rw [AddMonoidHom.mem_ker]
      change (⟨Submodule.Quotient.mk (p := pN) x, _⟩ :
          (I.restrictScalars 𝒪[K]).map (Submodule.mkQ pN)) = 0 ↔ x ∈ pN
      rw [Subtype.ext_iff]
      exact Submodule.Quotient.mk_eq_zero pN
    exact Nat.card_congr ((QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hf_ker)).toEquiv
  rw [hqpI, hqI, ← hcard_mul, hqSub, hquot_card, mul_comm]

/-! ### Section 3 Prop 3.9 & Cor 3.10: Conductor ideal and quotient isomorphism -/

variable (K O₀) in
/-- The conductor ideal `𝓂[K]^n O₀` viewed as an ideal of `mainOrder K O₀ n`. -/
noncomputable def condIdeal (n : ℕ) : Ideal (mainOrder K O₀ n) :=
  ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)).comap (mainOrder K O₀ n).val

lemma condIdeal_def (n : ℕ) :
    condIdeal K O₀ n =
      ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)).comap (mainOrder K O₀ n).val := rfl

@[simp, grind =]
lemma mem_condIdeal_iff {n : ℕ} {z : mainOrder K O₀ n} :
    z ∈ condIdeal K O₀ n ↔ (z : O₀) ∈ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀) := Iff.rfl

/-- The canonical ring homomorphism `ψ_n : mainOrder K O₀ n →+* 𝒪[K] ⧸ 𝓂[K]^n` sending
`a + b p^n Δ` to `a mod 𝓂[K]^n`. -/
noncomputable def psiHom (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    mainOrder K O₀ n →+* 𝒪[K] ⧸ 𝓂[K] ^ n where
  toFun z := Ideal.Quotient.mk (𝓂[K] ^ n)
    ((pb.basis.reindex (finCongr hdim)).repr (z : O₀) 0)
  map_one' := by
    have h1 : (1 : O₀) = algebraMap 𝒪[K] O₀ 1 + algebraMap 𝒪[K] O₀ 0 * pb.gen := by simp
    change Ideal.Quotient.mk (𝓂[K] ^ n)
      ((pb.basis.reindex (finCongr hdim)).repr (1 : O₀) 0) = 1
    rw [h1, (powerBasis_repr_add_mul_gen pb hdim 1 0).1, map_one]
  map_mul' z w := by
    obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    obtain ⟨⟨a₁, b₁⟩, hz, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n z.1).mp z.2
    obtain ⟨⟨a₂, b₂⟩, hw, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n w.1).mp w.2
    have hmul : ((z * w : mainOrder K O₀ n) : O₀) =
        algebraMap 𝒪[K] O₀ (a₁ * a₂ - b₁ * b₂ * p ^ n * p ^ n * quadNorm pb hdim) +
          algebraMap 𝒪[K] O₀ (a₁ * (b₂ * p ^ n) + (b₁ * p ^ n) * a₂ +
            (b₁ * p ^ n) * (b₂ * p ^ n) * quadTrace pb hdim) * pb.gen := by
      rw [Subalgebra.coe_mul, hz, hw]
      have hsq := gen_sq_eq pb hdim
      simp only [map_sub, map_add, map_mul]
      calc
        (algebraMap 𝒪[K] O₀ a₁ + algebraMap 𝒪[K] O₀ b₁ * algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen) *
            (algebraMap 𝒪[K] O₀ a₂ +
              algebraMap 𝒪[K] O₀ b₂ * algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen)
            = algebraMap 𝒪[K] O₀ a₁ * algebraMap 𝒪[K] O₀ a₂ +
                (algebraMap 𝒪[K] O₀ a₁ * (algebraMap 𝒪[K] O₀ b₂ * algebraMap 𝒪[K] O₀ (p ^ n)) +
                  algebraMap 𝒪[K] O₀ b₁ * algebraMap 𝒪[K] O₀ (p ^ n) * algebraMap 𝒪[K] O₀ a₂) *
                  pb.gen +
                algebraMap 𝒪[K] O₀ b₁ * algebraMap 𝒪[K] O₀ (p ^ n) *
                  (algebraMap 𝒪[K] O₀ b₂ * algebraMap 𝒪[K] O₀ (p ^ n)) * pb.gen ^ 2 := by ring
        _ = _ := by rw [hsq]; ring
    change Ideal.Quotient.mk (𝓂[K] ^ n)
        ((pb.basis.reindex (finCongr hdim)).repr ((z * w : mainOrder K O₀ n) : O₀) 0) =
      Ideal.Quotient.mk (𝓂[K] ^ n) ((pb.basis.reindex (finCongr hdim)).repr (z : O₀) 0) *
        Ideal.Quotient.mk (𝓂[K] ^ n) ((pb.basis.reindex (finCongr hdim)).repr (w : O₀) 0)
    rw [hmul, hz, hw, (powerBasis_repr_add_mul_gen pb hdim _ _).1,
      (powerBasis_repr_add_mul_gen pb hdim _ _).1, (powerBasis_repr_add_mul_gen pb hdim _ _).1,
      ← map_mul, Ideal.Quotient.eq]
    have hdiff : (a₁ * a₂ - b₁ * b₂ * p ^ n * p ^ n * quadNorm pb hdim) - a₁ * a₂ =
        -(b₁ * b₂ * p ^ n * quadNorm pb hdim) * p ^ n := by ring
    rw [hdiff, hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  map_zero' := by simp
  map_add' z w := by
    change Ideal.Quotient.mk (𝓂[K] ^ n)
      ((pb.basis.reindex (finCongr hdim)).repr ((z : O₀) + (w : O₀)) 0) = _
    rw [map_add, Finsupp.coe_add, Pi.add_apply, map_add]

/-- Evaluation of `psiHom` on an element `a + b Δ` of `mainOrder K O₀ n`. -/
theorem psiHom_apply (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (z : mainOrder K O₀ n) (a b : 𝒪[K])
    (hz : (z : O₀) = algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) :
    psiHom pb hdim n z = Ideal.Quotient.mk (𝓂[K] ^ n) a := by
  change Ideal.Quotient.mk (𝓂[K] ^ n) ((pb.basis.reindex (finCongr hdim)).repr (z : O₀) 0) =
    Ideal.Quotient.mk (𝓂[K] ^ n) a
  rw [hz, (powerBasis_repr_add_mul_gen pb hdim a b).1]

/-- The homomorphism `psiHom pb hdim n` is surjective onto `𝒪[K] ⧸ 𝓂[K]^n`. -/
theorem psiHom_surjective (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Function.Surjective (psiHom pb hdim n) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap 𝒪[K] (mainOrder K O₀ n) a, ?_⟩
  exact psiHom_apply pb hdim n _ a 0 (by simp)

/-- The kernel of `psiHom pb hdim n` is `condIdeal K O₀ n = (𝓂[K]^n O₀) ∩ O_n`. -/
theorem ker_psiHom (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    RingHom.ker (psiHom pb hdim n) = condIdeal K O₀ n := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  ext z
  obtain ⟨⟨a, b⟩, hz, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n z.1).mp z.2
  rw [RingHom.mem_ker, psiHom_apply pb hdim n z a (b * p ^ n) hz, Ideal.Quotient.eq_zero_iff_mem,
    mem_condIdeal_iff, hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨algebraMap 𝒪[K] O₀ c + algebraMap 𝒪[K] O₀ b * pb.gen, ?_⟩
    rw [hz]
    simp only [map_mul]
    ring
  · rintro ⟨w, hw⟩
    obtain ⟨u, v, hwu⟩ := powerBasis_exists_decomp pb hdim w
    have h1 : (z : O₀) = algebraMap 𝒪[K] O₀ (p ^ n * u) +
        algebraMap 𝒪[K] O₀ (p ^ n * v) * pb.gen := by
      rw [hw, hwu]; simp only [map_mul]; ring
    obtain ⟨hfst, _⟩ := powerBasis_eq_iff pb hdim (hz.symm.trans h1)
    exact ⟨u, hfst⟩

/-- Canonical ring isomorphism `mainOrder K O₀ n ⧸ condIdeal K O₀ n ≃+* 𝒪[K] ⧸ 𝓂[K]^n`
induced by `psiHom`. -/
noncomputable def mainOrderQuotientCondEquiv (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) : mainOrder K O₀ n ⧸ condIdeal K O₀ n ≃+* 𝒪[K] ⧸ 𝓂[K] ^ n :=
  (Ideal.quotEquivOfEq (ker_psiHom pb hdim n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (psiHom_surjective pb hdim n))

@[simp]
lemma mainOrderQuotientCondEquiv_mk (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ)
    (z : mainOrder K O₀ n) :
    mainOrderQuotientCondEquiv pb hdim n (Ideal.Quotient.mk (condIdeal K O₀ n) z) =
      psiHom pb hdim n z := rfl


end IdealRankQuotient

end Papers.arxiv_2402_08007
