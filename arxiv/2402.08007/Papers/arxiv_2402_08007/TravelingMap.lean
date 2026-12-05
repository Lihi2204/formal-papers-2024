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

public import Papers.arxiv_2402_08007.Representatives

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Traveling Map and Nonprincipal Zeta Recurrence

This module formalizes the traveling map $T_n : \mathcal{I}_n \to \mathcal{I}_{n+1}$,
$T_n(J) = \mathfrak{m}_K J = p J$, its bijection onto finite-index nonprincipal ideals of
$\mathcal{O}_{n+1}$, and the resulting Dirichlet series recurrence for the nonprincipal part of
$\zeta_n(s)$ from Sections 3 and 4 of Malors Espinosa, *Zeta Functions of Certain Quadratic
Orders* (`arXiv:2402.08007v1`).

## Main declarations

- `Papers.«arxiv-2402.08007».travelingIdeal`,
  `Papers.«arxiv-2402.08007».mem_travelingIdeal_iff_exists_mul_uniformizer`,
  `Papers.«arxiv-2402.08007».travelingIdeal_injective`,
  `Papers.«arxiv-2402.08007».travelingIdeal_mem_finiteIndexIdeals`,
  `Papers.«arxiv-2402.08007».natCard_quotient_travelingIdeal`,
  `Papers.«arxiv-2402.08007».travelingIdeal_not_isPrincipal`: canonical traveling
  map and index scaling $[\mathcal{O}_{n+1} : T_n(J)] = q [\mathcal{O}_n : J]$.
- `Papers.«arxiv-2402.08007».nonsplitTravelingEquiv`,
  `Papers.«arxiv-2402.08007».splitTravelingEquiv`: traveling map bijections onto
  finite-index nonprincipal ideals of $\mathcal{O}_{n+1}$.
- `Papers.«arxiv-2402.08007».nonsplit_orderZetaNonprincipal_succ`,
  `Papers.«arxiv-2402.08007».split_orderZetaNonprincipal_succ`,
  `Papers.«arxiv-2402.08007».nonsplit_orderZeta_succ_of_summable`,
  `Papers.«arxiv-2402.08007».split_orderZeta_succ_of_summable`: nonprincipal
  and conditional full zeta recurrences.

## Source correspondence

- Section 3 (`sectionarithmetic`, traveling map definition, preimage uniqueness, and
  `travelingmap`): `travelingIdeal`, `mem_travelingIdeal_iff_exists_mul_uniformizer`,
  `travelingIdeal_mem_finiteIndexIdeals`, `travelingIdeal_injective`,
  `travelingIdeal_not_isPrincipal`, `nonsplit_travelingIdeal_not_isPrincipal`,
  `split_travelingIdeal_not_isPrincipal`, `nonsplit_existsUnique_travelingIdeal_eq_succ`,
  `nonsplit_existsUnique_travelingIdeal_eq`, `split_existsUnique_travelingIdeal_eq_succ`,
  `split_existsUnique_travelingIdeal_eq`, `nonsplitTravelingEquiv`, `splitTravelingEquiv`.
- Section 4 (`recurrencestatement`, nonprincipal step): `natCard_quotient_travelingIdeal`,
  `nonsplit_orderZetaNonprincipal_succ`, `split_orderZetaNonprincipal_succ`,
  `nonsplit_orderZeta_succ_of_summable`, `split_orderZeta_succ_of_summable`.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

section TravelingMapDef

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (O₀ : Type*) [CommRing O₀] [Algebra 𝒪[K] O₀]

private lemma maximalIdeal_smul_mem_mainOrder_succ {n : ℕ} {r : 𝒪[K]} (hr : r ∈ 𝓂[K])
    {y : O₀} (hy : y ∈ mainOrder K O₀ n) :
    algebraMap 𝒪[K] O₀ r * y ∈ mainOrder K O₀ (n + 1) := by
  rw [mem_mainOrder_iff] at hy ⊢
  rcases hy with ⟨a, x, hx, rfl⟩
  refine ⟨r * a, algebraMap 𝒪[K] O₀ r * x, ?_, ?_⟩
  · rw [pow_succ']
    have hr_map : algebraMap 𝒪[K] O₀ r ∈ 𝓂[K].map (algebraMap 𝒪[K] O₀) :=
      Ideal.mem_map_of_mem _ hr
    have hmul : algebraMap 𝒪[K] O₀ r * x ∈
        𝓂[K].map (algebraMap 𝒪[K] O₀) * (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀) :=
      Ideal.mul_mem_mul hr_map hx
    rwa [← Ideal.map_mul] at hmul
  · rw [map_mul, mul_add]

/-- The canonical traveling map `T_n(J) = 𝓂[K] • J`, sending an ideal `J` of `mainOrder K O₀ n`
to the ideal `(𝓂[K] • J) ∩ mainOrder K O₀ (n + 1)` of `mainOrder K O₀ (n + 1)` without choosing a
uniformizer of `𝒪[K]`. -/
noncomputable def travelingIdeal (n : ℕ) (J : Ideal (mainOrder K O₀ n)) :
    Ideal (mainOrder K O₀ (n + 1)) where
  __ := ((𝓂[K] • (J.restrictScalars 𝒪[K]).map (mainOrder K O₀ n).toSubmodule.subtype).comap
    (mainOrder K O₀ (n + 1)).toSubmodule.subtype).toAddSubmonoid
  smul_mem' u z hz := by
    let M := 𝓂[K] • (J.restrictScalars 𝒪[K]).map (mainOrder K O₀ n).toSubmodule.subtype
    have hz' : (z : O₀) ∈ M := hz
    suffices h : ∀ w ∈ M, (u : O₀) * w ∈ M from h (z : O₀) hz'
    intro w hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · rintro r hr _ ⟨y, hy, rfl⟩
      let u' : mainOrder K O₀ n := ⟨(u : O₀), mainOrder_antitone K O₀ n.le_succ u.2⟩
      have hu'y : u' * y ∈ J := J.mul_mem_left u' hy
      have heq : (u : O₀) * (r • (y : O₀)) = r • ((u' * y : mainOrder K O₀ n) : O₀) := by
        rw [Algebra.smul_def, Algebra.smul_def]
        change (u : O₀) * (algebraMap 𝒪[K] O₀ r * (y : O₀)) =
          algebraMap 𝒪[K] O₀ r * ((u : O₀) * (y : O₀))
        ring
      change (u : O₀) * (r • (y : O₀)) ∈ M
      rw [heq]
      exact Submodule.smul_mem_smul hr ⟨u' * y, hu'y, rfl⟩
    · intro a b ha hb
      rw [mul_add]
      exact M.add_mem ha hb

lemma travelingIdeal_def (n : ℕ) (J : Ideal (mainOrder K O₀ n)) :
    (travelingIdeal K O₀ n J : Set (mainOrder K O₀ (n + 1))) =
      {z : mainOrder K O₀ (n + 1) |
        (z : O₀) ∈ 𝓂[K] • (J.restrictScalars 𝒪[K]).map (mainOrder K O₀ n).toSubmodule.subtype} := by
  ext z; rfl

@[simp, grind =]
lemma mem_travelingIdeal_iff {n : ℕ} {J : Ideal (mainOrder K O₀ n)}
    {z : mainOrder K O₀ (n + 1)} :
    z ∈ travelingIdeal K O₀ n J ↔
      (z : O₀) ∈ 𝓂[K] • (J.restrictScalars 𝒪[K]).map (mainOrder K O₀ n).toSubmodule.subtype :=
  Iff.rfl

variable {K O₀} in
/-- For any uniformizer `p` of `𝒪[K]`, an element `z` of `mainOrder K O₀ (n + 1)` belongs to
`travelingIdeal K O₀ n J` if and only if `z = p * y` in `O₀` for some `y ∈ J`. -/
theorem mem_travelingIdeal_iff_exists_mul_uniformizer {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} {J : Ideal (mainOrder K O₀ n)} {z : mainOrder K O₀ (n + 1)} :
    z ∈ travelingIdeal K O₀ n J ↔ ∃ y ∈ J, (z : O₀) = algebraMap 𝒪[K] O₀ p * (y : O₀) := by
  rw [mem_travelingIdeal_iff]
  constructor
  · intro hz
    suffices h : ∀ w ∈ 𝓂[K] • (J.restrictScalars 𝒪[K]).map (mainOrder K O₀ n).toSubmodule.subtype,
        ∃ y ∈ J, w = algebraMap 𝒪[K] O₀ p * (y : O₀) from h (z : O₀) hz
    intro w hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · rintro r hr _ ⟨y₀, hy₀, rfl⟩
      rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at hr
      rcases hr with ⟨c, rfl⟩
      refine ⟨algebraMap 𝒪[K] (mainOrder K O₀ n) c * y₀, J.mul_mem_left _ hy₀, ?_⟩
      change (p * c) • (y₀ : O₀) =
        algebraMap 𝒪[K] O₀ p * (algebraMap 𝒪[K] O₀ c * (y₀ : O₀))
      rw [Algebra.smul_def, map_mul, mul_assoc]
    · rintro w₁ w₂ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by rw [Subalgebra.coe_add, mul_add]⟩
  · rintro ⟨y, hy, hzy⟩
    have hp_mem : p ∈ 𝓂[K] := hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p
    have hsmul : algebraMap 𝒪[K] O₀ p * (y : O₀) = p • (y : O₀) := (Algebra.smul_def p _).symm
    rw [hzy, hsmul]
    exact Submodule.smul_mem_smul hp_mem ⟨y, hy, rfl⟩

end TravelingMapDef

private lemma smul_right_inj_of_powerBasis {K O₀ : Type*} [Field K] [ValuativeRel K]
    [CommRing O₀] [Algebra 𝒪[K] O₀] (pb : PowerBasis 𝒪[K] O₀) {c : 𝒪[K]} (hc : c ≠ 0)
    {x y : O₀} (h : algebraMap 𝒪[K] O₀ c * x = algebraMap 𝒪[K] O₀ c * y) :
    x = y := by
  have hfree : Module.Free 𝒪[K] O₀ := Module.Free.of_basis pb.basis
  have hsmul : c • (x - y) = 0 := by
    rw [Algebra.smul_def, mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hc)

section TravelingMapPowerBasis

variable {K O₀ : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀]

/-- When `O₀` admits a power basis over `𝒪[K]`, the traveling map `travelingIdeal K O₀ n` is
injective on all ideals of `mainOrder K O₀ n`. -/
theorem travelingIdeal_injective (pb : PowerBasis 𝒪[K] O₀) (n : ℕ) :
    Function.Injective (travelingIdeal K O₀ n) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hp_mem : p ∈ 𝓂[K] := hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p
  intro J₁ J₂ hEq
  have hle : ∀ {A B : Ideal (mainOrder K O₀ n)},
      travelingIdeal K O₀ n A ≤ travelingIdeal K O₀ n B → A ≤ B := by
    intro A B hAB y hy
    let z : mainOrder K O₀ (n + 1) :=
      ⟨algebraMap 𝒪[K] O₀ p * (y : O₀), maximalIdeal_smul_mem_mainOrder_succ K O₀ hp_mem y.2⟩
    have hzA : z ∈ travelingIdeal K O₀ n A :=
      (mem_travelingIdeal_iff_exists_mul_uniformizer hp).mpr ⟨y, hy, rfl⟩
    obtain ⟨y', hy'B, hy'eq⟩ := (mem_travelingIdeal_iff_exists_mul_uniformizer hp).mp (hAB hzA)
    have hval : (y : O₀) = (y' : O₀) := smul_right_inj_of_powerBasis pb hp.ne_zero hy'eq
    rwa [Subtype.ext hval]
  exact le_antisymm (hle hEq.le) (hle hEq.ge)

private lemma mem_span_uniformizer_mul_ideal_iff {p : 𝒪[K]} {n : ℕ}
    {J : Ideal (mainOrder K O₀ n)} {w : mainOrder K O₀ n} :
    w ∈ Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J ↔
      ∃ y ∈ J, w = algebraMap 𝒪[K] (mainOrder K O₀ n) p * y := by
  constructor
  · intro hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro r hr y hy
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨s, rfl⟩
      exact ⟨s * y, J.mul_mem_left s hy, mul_assoc _ s y⟩
    · rintro w₁ w₂ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, (mul_add _ y₁ y₂).symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy

private lemma span_uniformizer_mul_le_inclusion_range {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (J : Ideal (mainOrder K O₀ n)) :
    (Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J).restrictScalars 𝒪[K] ≤
      (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap.range := by
  have hp_mem : p ∈ 𝓂[K] := hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p
  intro w hw
  rw [Submodule.restrictScalars_mem, mem_span_uniformizer_mul_ideal_iff] at hw
  rcases hw with ⟨y, _, rfl⟩
  refine ⟨⟨algebraMap 𝒪[K] O₀ p * (y : O₀),
    maximalIdeal_smul_mem_mainOrder_succ K O₀ hp_mem y.2⟩, ?_⟩
  exact Subtype.ext rfl

private noncomputable def quotientTravelingEquivMapMkQ {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ)
    (J : Ideal (mainOrder K O₀ n)) :
    (mainOrder K O₀ (n + 1) ⧸ travelingIdeal K O₀ n J) ≃+
      ((Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap.range).map
        (Submodule.mkQ
          ((Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J).restrictScalars 𝒪[K])) := by
  let P : Submodule 𝒪[K] (mainOrder K O₀ n) :=
    (Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J).restrictScalars 𝒪[K]
  let ι := (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap
  let R : Submodule 𝒪[K] (mainOrder K O₀ n) := ι.range
  let f : mainOrder K O₀ (n + 1) →+ R.map (Submodule.mkQ P) :=
    { toFun := fun z ↦ ⟨Submodule.Quotient.mk (ι z), ⟨ι z, ⟨z, rfl⟩, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, _, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, Subtype.ext rfl⟩
  have hf_ker : f.ker = (travelingIdeal K O₀ n J).toAddSubgroup := by
    ext z
    rw [AddMonoidHom.mem_ker]
    change (⟨Submodule.Quotient.mk (p := P) (ι z), _⟩ : R.map (Submodule.mkQ P)) = 0 ↔
      z ∈ travelingIdeal K O₀ n J
    rw [Subtype.ext_iff]
    change Submodule.Quotient.mk (p := P) (ι z) = 0 ↔ z ∈ travelingIdeal K O₀ n J
    rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem,
      mem_span_uniformizer_mul_ideal_iff, mem_travelingIdeal_iff_exists_mul_uniformizer hp]
    constructor
    · rintro ⟨y, hy, hzy⟩
      exact ⟨y, hy, congrArg Subtype.val hzy⟩
    · rintro ⟨y, hy, hzy⟩
      exact ⟨y, hy, Subtype.ext hzy⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hf_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj)

/-- The traveling map sends finite-index ideals of `mainOrder K O₀ n` to finite-index ideals of
`mainOrder K O₀ (n + 1)`. -/
theorem travelingIdeal_mem_finiteIndexIdeals (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) {J : Ideal (mainOrder K O₀ n)}
    (hJ : J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n)) :
    travelingIdeal K O₀ n J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ (n + 1)) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let pJ : Ideal (mainOrder K O₀ n) := Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J
  let P : Submodule 𝒪[K] (mainOrder K O₀ n) := pJ.restrictScalars 𝒪[K]
  have hcard_pJ := natCard_mainOrder_quotient_mul_uniformizer pb hdim hp n hJ
  rw [Ideal.mem_finiteIndexIdeals_iff] at hJ ⊢
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hJ_pos : 0 < Nat.card (mainOrder K O₀ n ⧸ J) := Nat.card_pos
  have hpJ_ne : Nat.card (mainOrder K O₀ n ⧸ pJ) ≠ 0 := by
    rw [hcard_pJ]
    exact Nat.ne_of_gt (Nat.mul_pos (pow_pos hq_pos 2) hJ_pos)
  have hfin_pJ : Finite (mainOrder K O₀ n ⧸ pJ) := Nat.finite_of_card_ne_zero hpJ_ne
  have hfin_P : Finite (mainOrder K O₀ n ⧸ P) :=
    Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] pJ).toEquiv.symm
  exact Finite.of_equiv _ (quotientTravelingEquivMapMkQ hp n J).symm.toEquiv

/-- Index scaling of the traveling map: for every finite-index ideal `J` of `mainOrder K O₀ n`,
`[𝒪_{n+1} : T_n(J)] = Nat.card 𝓀[K] * [𝒪_n : J]`. -/
theorem natCard_quotient_travelingIdeal (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) {J : Ideal (mainOrder K O₀ n)}
    (hJ : J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n)) :
    Nat.card (mainOrder K O₀ (n + 1) ⧸ travelingIdeal K O₀ n J) =
      Nat.card 𝓀[K] * Nat.card (mainOrder K O₀ n ⧸ J) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let pJ : Ideal (mainOrder K O₀ n) := Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J
  let P : Submodule 𝒪[K] (mainOrder K O₀ n) := pJ.restrictScalars 𝒪[K]
  let R : Submodule 𝒪[K] (mainOrder K O₀ n) :=
    (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap.range
  have hPR : P ≤ R := span_uniformizer_mul_le_inclusion_range hp n J
  have hmul := Submodule.card_quotient_mul_card_quotient R P hPR
  have hcard_R := natCard_mainOrder_quotient_succ pb hdim n
  have hcard_pJ := natCard_mainOrder_quotient_mul_uniformizer pb hdim hp n hJ
  have hcard_P : Nat.card (mainOrder K O₀ n ⧸ P) = Nat.card (mainOrder K O₀ n ⧸ pJ) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] pJ).toEquiv
  have hcard_T : Nat.card (mainOrder K O₀ (n + 1) ⧸ travelingIdeal K O₀ n J) =
      Nat.card (R.map (Submodule.mkQ P)) :=
    Nat.card_congr (quotientTravelingEquivMapMkQ hp n J).toEquiv
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  apply Nat.mul_right_cancel hq_pos
  calc
    Nat.card (mainOrder K O₀ (n + 1) ⧸ travelingIdeal K O₀ n J) * Nat.card 𝓀[K]
        = Nat.card (R.map (Submodule.mkQ P)) * Nat.card (mainOrder K O₀ n ⧸ R) := by
          rw [hcard_T, hcard_R]
    _ = Nat.card (mainOrder K O₀ n ⧸ P) := hmul
    _ = (Nat.card 𝓀[K]) ^ 2 * Nat.card (mainOrder K O₀ n ⧸ J) := by rw [hcard_P, hcard_pJ]
    _ = (Nat.card 𝓀[K] * Nat.card (mainOrder K O₀ n ⧸ J)) * Nat.card 𝓀[K] := by ring

/-- For every finite-index ideal `J` of `mainOrder K O₀ n`, its image `travelingIdeal K O₀ n J` in
`mainOrder K O₀ (n + 1)` is nonprincipal. -/
theorem travelingIdeal_not_isPrincipal (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) {J : Ideal (mainOrder K O₀ n)}
    (hJ : J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n)) :
    ¬ (travelingIdeal K O₀ n J).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  rw [Ideal.submodule_span_eq] at hg
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hp_mem : p ∈ 𝓂[K] := hp.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self p
  have hT_fin : travelingIdeal K O₀ n J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ (n + 1)) :=
    travelingIdeal_mem_finiteIndexIdeals pb hdim n hJ
  obtain ⟨c, hc_ne, hc_mem⟩ := exists_ne_zero_algebraMap_mem_of_finiteIndex hT_fin
  rw [hg, Ideal.mem_span_singleton] at hc_mem
  rcases hc_mem with ⟨u, hu⟩
  have hcu : algebraMap 𝒪[K] O₀ c = (g : O₀) * (u : O₀) := congrArg Subtype.val hu
  have hg_mem : g ∈ travelingIdeal K O₀ n J := hg ▸ Ideal.mem_span_singleton_self g
  obtain ⟨y₀, hy₀, hgy₀⟩ := (mem_travelingIdeal_iff_exists_mul_uniformizer hp).mp hg_mem
  let s : mainOrder K O₀ n := mainOrderBasis pb hdim hp n 1
  have hs_val : (s : O₀) = algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen :=
    mainOrderBasis_one pb hdim hp n
  have hsy₀ : s * y₀ ∈ J := J.mul_mem_left s hy₀
  let z : mainOrder K O₀ (n + 1) :=
    ⟨algebraMap 𝒪[K] O₀ p * ((s * y₀ : mainOrder K O₀ n) : O₀),
      maximalIdeal_smul_mem_mainOrder_succ K O₀ hp_mem (s * y₀).2⟩
  have hz_mem : z ∈ travelingIdeal K O₀ n J :=
    (mem_travelingIdeal_iff_exists_mul_uniformizer hp).mpr ⟨s * y₀, hsy₀, rfl⟩
  rw [hg, Ideal.mem_span_singleton] at hz_mem
  rcases hz_mem with ⟨r, hr⟩
  have hgr_gs : (g : O₀) * (r : O₀) = (g : O₀) * (s : O₀) := by
    calc
      (g : O₀) * (r : O₀) = (z : O₀) := (congrArg Subtype.val hr).symm
      _ = algebraMap 𝒪[K] O₀ p * ((s : O₀) * (y₀ : O₀)) := rfl
      _ = (algebraMap 𝒪[K] O₀ p * (y₀ : O₀)) * (s : O₀) := by ring
      _ = (g : O₀) * (s : O₀) := by rw [hgy₀]
  have hcr_cs : algebraMap 𝒪[K] O₀ c * (r : O₀) = algebraMap 𝒪[K] O₀ c * (s : O₀) := by
    calc
      algebraMap 𝒪[K] O₀ c * (r : O₀) = (u : O₀) * ((g : O₀) * (r : O₀)) := by rw [hcu]; ring
      _ = (u : O₀) * ((g : O₀) * (s : O₀)) := by rw [hgr_gs]
      _ = algebraMap 𝒪[K] O₀ c * (s : O₀) := by rw [hcu]; ring
  have hrs : (r : O₀) = (s : O₀) := smul_right_inj_of_powerBasis pb hc_ne hcr_cs
  have hs_in_succ : (s : O₀) ∈ mainOrder K O₀ (n + 1) := hrs ▸ r.2
  obtain ⟨⟨a, b⟩, hab, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp (n + 1) (s : O₀)).mp
    hs_in_succ
  have hdecomp0 : (s : O₀) =
      algebraMap 𝒪[K] O₀ ((0 : 𝒪[K]), (1 : 𝒪[K])).1 +
        algebraMap 𝒪[K] O₀ (((0 : 𝒪[K]), (1 : 𝒪[K])).2 * p ^ n) * pb.gen := by
    rw [hs_val]; simp
  have hdecomp1 : (s : O₀) =
      algebraMap 𝒪[K] O₀ (a, b * p).1 +
        algebraMap 𝒪[K] O₀ ((a, b * p).2 * p ^ n) * pb.gen := by
    change (s : O₀) = algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p * p ^ n) * pb.gen
    rw [hab, pow_succ', mul_assoc]
  have huniq := ((mem_mainOrder_iff_exists_unique pb hdim hp n (s : O₀)).mp s.2).unique
    hdecomp0 hdecomp1
  have hbp : 1 = b * p := congrArg Prod.snd huniq
  exact hp.not_isUnit (IsUnit.of_mul_eq_one b (mul_comm p b ▸ hbp.symm))

private lemma exists_preimage_travelingIdeal_of_rep (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {n : ℕ} {I : Ideal (mainOrder K O₀ (n + 1))}
    (hI : I ∈ finiteIndexNonprincipalIdeals (mainOrder K O₀ (n + 1)))
    {x : mainOrder K O₀ (n + 1)} (hxI : x ∈ I) (hx_nzd : (x : O₀) ∈ nonZeroDivisors O₀)
    (hx_dvd : ∀ y ∈ I, (x : O₀) ∣ (y : O₀)) :
    ∃! J : Ideal (mainOrder K O₀ n),
      J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n) ∧ travelingIdeal K O₀ n J = I := by
  rw [mem_finiteIndexNonprincipalIdeals_iff] at hI
  rcases hI with ⟨hI_fin, hI_np⟩
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨i, ⟨hi_le, hi_eq⟩, _⟩ :=
    existsUnique_ideal_eq_mul_mainOrder_of_dvd pb hdim hxI hx_nzd hx_dvd
  have hi_ne : i ≠ n + 1 := fun h ↦
    hI_np ((isPrincipal_iff_eq_of_ideal_eq_mul_mainOrder pb hdim hi_le hxI hx_nzd hx_dvd
      hi_eq).mpr h)
  have hi_le_n : i ≤ n := Nat.lt_succ_iff.mp (lt_of_le_of_ne hi_le hi_ne)
  have hx_cond : (x : O₀) ∈ (mainOrder K O₀ (i + (n + 1 - i))).conductorSubmodule
      (mainOrder K O₀ i) := by
    rw [Nat.add_sub_of_le hi_le, Subalgebra.mem_conductorSubmodule_iff]
    intro w hw
    have hmem : (x : O₀) * w ∈ ((x : O₀) * ·) '' (mainOrder K O₀ i : Set O₀) := ⟨w, hw, rfl⟩
    rw [← hi_eq] at hmem
    rcases hmem with ⟨z, _, hzw⟩
    exact hzw ▸ z.2
  rw [conductorSubmodule_mainOrder pb hdim i (n + 1 - i)] at hx_cond
  have hx_mul : ∃ y ∈ mainOrder K O₀ i,
      (x : O₀) = algebraMap 𝒪[K] O₀ (p ^ (n + 1 - i)) * y := by
    suffices h : ∀ z ∈ 𝓂[K] ^ (n + 1 - i) • (mainOrder K O₀ i).toSubmodule,
        ∃ y ∈ mainOrder K O₀ i, z = algebraMap 𝒪[K] O₀ (p ^ (n + 1 - i)) * y from h (x : O₀) hx_cond
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr w hw
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
      rcases hr with ⟨c, rfl⟩
      refine ⟨algebraMap 𝒪[K] O₀ c * w, (mainOrder K O₀ i).mul_mem (algebraMap_mem _ c) hw, ?_⟩
      rw [Algebra.smul_def, map_mul, mul_assoc]
    · rintro z₁ z₂ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, (mainOrder K O₀ i).add_mem hy₁ hy₂, (mul_add _ y₁ y₂).symm⟩
  obtain ⟨y, hy_i, hxy⟩ := hx_mul
  have hsub_succ : n + 1 - i = (n - i) + 1 := Nat.succ_sub hi_le_n
  let y₁ : O₀ := algebraMap 𝒪[K] O₀ (p ^ (n - i)) * y
  have hxy₁ : (x : O₀) = algebraMap 𝒪[K] O₀ p * y₁ := by
    rw [hxy, hsub_succ, pow_succ', map_mul, mul_assoc]
  have hy₁_mul_mem : ∀ w ∈ mainOrder K O₀ i, y₁ * w ∈ mainOrder K O₀ n := by
    intro w hw
    have hp_mem : p ^ (n - i) ∈ 𝓂[K] ^ (n - i) := by
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self _
    have hyw : y * w ∈ (mainOrder K O₀ i).toSubmodule := (mainOrder K O₀ i).mul_mem hy_i hw
    have hcond : p ^ (n - i) • (y * w) ∈
        (mainOrder K O₀ (i + (n - i))).conductorSubmodule (mainOrder K O₀ i) := by
      rw [conductorSubmodule_mainOrder pb hdim i (n - i)]
      exact Submodule.smul_mem_smul hp_mem hyw
    rw [Nat.add_sub_of_le hi_le_n, Subalgebra.mem_conductorSubmodule_iff] at hcond
    have h1 := hcond 1 (mainOrder K O₀ i).one_mem
    rwa [mul_one, Algebra.smul_def, ← mul_assoc] at h1
  let J : Ideal (mainOrder K O₀ n) :=
    { __ := AddSubmonoid.mk
        (AddSubsemigroup.mk {v : mainOrder K O₀ n | ∃ w ∈ mainOrder K O₀ i, (v : O₀) = y₁ * w}
          (by
            rintro v₁ v₂ ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩
            exact ⟨w₁ + w₂, (mainOrder K O₀ i).add_mem hw₁ hw₂,
              by rw [Subalgebra.coe_add, h₁, h₂, mul_add]⟩))
        ⟨0, (mainOrder K O₀ i).zero_mem, (mul_zero _).symm⟩
      smul_mem' := by
        rintro u v ⟨w, hw, hv⟩
        have hu_i : (u : O₀) ∈ mainOrder K O₀ i := mainOrder_antitone K O₀ hi_le_n u.2
        refine ⟨(u : O₀) * w, (mainOrder K O₀ i).mul_mem hu_i hw, ?_⟩
        change (u : O₀) * (v : O₀) = y₁ * ((u : O₀) * w)
        rw [hv, mul_left_comm] }
  have hTJ : travelingIdeal K O₀ n J = I := by
    ext z
    rw [mem_travelingIdeal_iff_exists_mul_uniformizer hp,
      mem_ideal_iff_exists_mem_mainOrder_of_image_eq hi_eq]
    constructor
    · rintro ⟨v, ⟨w, hw, hvw⟩, hzv⟩
      refine ⟨w, hw, ?_⟩
      rw [hzv, hvw, ← mul_assoc, hxy₁]
    · rintro ⟨w, hw, hzw⟩
      let v : mainOrder K O₀ n := ⟨y₁ * w, hy₁_mul_mem w hw⟩
      exact ⟨v, ⟨w, hw, rfl⟩, by rw [hzw, hxy₁, mul_assoc]⟩
  have hJ_fin : J ∈ Ideal.finiteIndexIdeals (mainOrder K O₀ n) := by
    rw [Ideal.mem_finiteIndexIdeals_iff]
    let pJ : Ideal (mainOrder K O₀ n) := Ideal.span {algebraMap 𝒪[K] (mainOrder K O₀ n) p} * J
    let P : Submodule 𝒪[K] (mainOrder K O₀ n) := pJ.restrictScalars 𝒪[K]
    let R : Submodule 𝒪[K] (mainOrder K O₀ n) :=
      (Subalgebra.inclusion (mainOrder_antitone K O₀ n.le_succ)).toLinearMap.range
    have hPR : P ≤ R := span_uniformizer_mul_le_inclusion_range hp n J
    have hmul := Submodule.card_quotient_mul_card_quotient R P hPR
    have hcard_R := natCard_mainOrder_quotient_succ pb hdim n
    have hcard_T : Nat.card (R.map (Submodule.mkQ P)) =
        Nat.card (mainOrder K O₀ (n + 1) ⧸ I) := by
      rw [← hTJ]
      exact Nat.card_congr (quotientTravelingEquivMapMkQ hp n J).symm.toEquiv
    have hP_pos : 0 < Nat.card (mainOrder K O₀ n ⧸ P) := by
      rw [← hmul, hcard_T, hcard_R]
      exact Nat.mul_pos Nat.card_pos Nat.card_pos
    have hfin_P : Finite (mainOrder K O₀ n ⧸ P) :=
      Nat.finite_of_card_ne_zero (Nat.ne_of_gt hP_pos)
    have hfin_pJ : Finite (mainOrder K O₀ n ⧸ pJ) :=
      Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv 𝒪[K] pJ).toEquiv
    exact Finite.of_surjective (Ideal.Quotient.factor (S := pJ) (T := J) Ideal.mul_le_right)
      (Ideal.Quotient.factor_surjective Ideal.mul_le_right)
  refine ⟨J, ⟨hJ_fin, hTJ⟩, ?_⟩
  rintro J' ⟨_, hTJ'⟩
  exact travelingIdeal_injective pb n (hTJ'.trans hTJ.symm)

private lemma ideal_image_val_eq_iff {m : ℕ} (A B : Ideal (mainOrder K O₀ m)) :
    (Subtype.val '' (A : Set (mainOrder K O₀ m)) =
      Subtype.val '' (B : Set (mainOrder K O₀ m))) ↔ A = B := by
  constructor
  · intro h
    ext z
    have hz := Set.ext_iff.mp h (z : O₀)
    simpa only [Set.mem_image, SetLike.mem_coe, Subtype.coe_inj, exists_eq_right] using hz
  · rintro rfl; rfl

private lemma orderZetaNonprincipal_succ_of_travelingEquiv (pb : PowerBasis 𝒪[K] O₀)
    (hdim : pb.dim = 2) (n : ℕ)
    (eqv : Ideal.finiteIndexIdeals (mainOrder K O₀ n) ≃
      finiteIndexNonprincipalIdeals (mainOrder K O₀ (n + 1)))
    (heqv : ∀ J, (eqv J : Ideal (mainOrder K O₀ (n + 1))) = travelingIdeal K O₀ n J.1)
    (s : ℂ) :
    orderZetaNonprincipal (mainOrder K O₀ (n + 1)) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K O₀ n) s := by
  rw [orderZetaNonprincipal_def, Ideal.idealZeta_def, ← eqv.tsum_eq, ← tsum_mul_left]
  congr 1
  ext J
  have hcard : Nat.card (mainOrder K O₀ (n + 1) ⧸ (eqv J).1) =
      Nat.card 𝓀[K] * Nat.card (mainOrder K O₀ n ⧸ J.1) := by
    rw [heqv J]
    exact natCard_quotient_travelingIdeal pb hdim n J.2
  rw [hcard]
  have hcast : ((Nat.card 𝓀[K] * Nat.card (mainOrder K O₀ n ⧸ J.1) : ℕ) : ℂ) =
      ((Nat.card 𝓀[K] : ℝ) : ℂ) * ((Nat.card (mainOrder K O₀ n ⧸ J.1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) s,
    mul_inv, Complex.cpow_neg]
  push_cast
  rfl

end TravelingMapPowerBasis

section NonsplitTraveling

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- In a quadratic extension `L / K`, `travelingIdeal K 𝒪[L] n J` is nonprincipal for every
finite-index ideal `J` of `mainOrder K 𝒪[L] n`. -/
theorem nonsplit_travelingIdeal_not_isPrincipal (hdeg : Module.finrank K L = 2) {n : ℕ}
    {J : Ideal (mainOrder K 𝒪[L] n)} (hJ : J ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n)) :
    ¬ (travelingIdeal K 𝒪[L] n J).IsPrincipal := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  exact travelingIdeal_not_isPrincipal pb hdim n hJ

/-- In a quadratic extension `L / K`, every finite-index nonprincipal ideal `I` of
`mainOrder K 𝒪[L] (n + 1)` is `travelingIdeal K 𝒪[L] n J` for a unique finite-index ideal `J` of
`mainOrder K 𝒪[L] n`. -/
theorem nonsplit_existsUnique_travelingIdeal_eq_succ (hdeg : Module.finrank K L = 2) {n : ℕ}
    {I : Ideal (mainOrder K 𝒪[L] (n + 1))}
    (hI : I ∈ finiteIndexNonprincipalIdeals (mainOrder K 𝒪[L] (n + 1))) :
    ∃! J : Ideal (mainOrder K 𝒪[L] n),
      J ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n) ∧ travelingIdeal K 𝒪[L] n J = I := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  obtain ⟨x, hx⟩ := exists_isNonsplitRepresentative I
  have hI_fin : I ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] (n + 1)) :=
    ((mem_finiteIndexNonprincipalIdeals_iff _).mp hI).1
  exact exists_preimage_travelingIdeal_of_rep pb hdim hI hx.1 (hx.mem_nonZeroDivisors hI_fin)
    hx.dvd

/-- In a quadratic extension `L / K`, for `1 ≤ n`, every finite-index nonprincipal ideal `I` of
`mainOrder K 𝒪[L] n` has a unique preimage `J ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] (n - 1))`
under `travelingIdeal` (with equal underlying sets in `𝒪[L]`). -/
theorem nonsplit_existsUnique_travelingIdeal_eq (hdeg : Module.finrank K L = 2) {n : ℕ}
    (hn : 1 ≤ n) {I : Ideal (mainOrder K 𝒪[L] n)}
    (hI : I ∈ finiteIndexNonprincipalIdeals (mainOrder K 𝒪[L] n)) :
    ∃! J : Ideal (mainOrder K 𝒪[L] (n - 1)),
      J ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] (n - 1)) ∧
        Subtype.val '' (travelingIdeal K 𝒪[L] (n - 1) J : Set (mainOrder K 𝒪[L] (n - 1 + 1))) =
          Subtype.val '' (I : Set (mainOrder K 𝒪[L] n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  change ∃! J : Ideal (mainOrder K 𝒪[L] m),
    J ∈ Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] m) ∧
      Subtype.val '' (travelingIdeal K 𝒪[L] m J : Set (mainOrder K 𝒪[L] (m + 1))) =
        Subtype.val '' (I : Set (mainOrder K 𝒪[L] (m + 1)))
  simpa only [ideal_image_val_eq_iff] using nonsplit_existsUnique_travelingIdeal_eq_succ hdeg hI

/-- The traveling map equivalence between finite-index ideals of `mainOrder K 𝒪[L] n` and
finite-index nonprincipal ideals of `mainOrder K 𝒪[L] (n + 1)` for a quadratic extension `L / K`.
-/
noncomputable def nonsplitTravelingEquiv (hdeg : Module.finrank K L = 2) (n : ℕ) :
    Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n) ≃
      finiteIndexNonprincipalIdeals (mainOrder K 𝒪[L] (n + 1)) :=
  Equiv.ofBijective
    (fun J ↦ ⟨travelingIdeal K 𝒪[L] n J.1, by
      obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
      rw [mem_finiteIndexNonprincipalIdeals_iff]
      exact ⟨(Ideal.mem_finiteIndexIdeals_iff _).mp
        (travelingIdeal_mem_finiteIndexIdeals pb hdim n J.2),
        travelingIdeal_not_isPrincipal pb hdim n J.2⟩⟩)
    ⟨fun J₁ J₂ hEq ↦ by
      obtain ⟨pb, _⟩ := nonsplitExistsPowerBasis K L hdeg
      exact Subtype.ext (travelingIdeal_injective pb n (congrArg Subtype.val hEq)),
     fun I ↦ by
      obtain ⟨J, ⟨hJ_fin, hTJ⟩, _⟩ := nonsplit_existsUnique_travelingIdeal_eq_succ hdeg I.2
      exact ⟨⟨J, hJ_fin⟩, Subtype.ext hTJ⟩⟩

@[simp]
lemma nonsplitTravelingEquiv_apply (hdeg : Module.finrank K L = 2) (n : ℕ)
    (J : Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] n)) :
    (nonsplitTravelingEquiv hdeg n J : Ideal (mainOrder K 𝒪[L] (n + 1))) =
      travelingIdeal K 𝒪[L] n J.1 := rfl

@[simp]
lemma travelingIdeal_nonsplitTravelingEquiv_symm (hdeg : Module.finrank K L = 2) (n : ℕ)
    (I : finiteIndexNonprincipalIdeals (mainOrder K 𝒪[L] (n + 1))) :
    travelingIdeal K 𝒪[L] n ((nonsplitTravelingEquiv hdeg n).symm I).1 = I.1 :=
  congrArg Subtype.val ((nonsplitTravelingEquiv hdeg n).apply_symm_apply I)

/-- Nonprincipal Dirichlet series identity in a quadratic extension `L / K`: for every `s : ℂ`,
`ζ_{n+1}^{np}(s) = q^{-s} ζ_n(s)`. -/
theorem nonsplit_orderZetaNonprincipal_succ (hdeg : Module.finrank K L = 2) (n : ℕ) (s : ℂ) :
    orderZetaNonprincipal (mainOrder K 𝒪[L] (n + 1)) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s := by
  obtain ⟨pb, hdim⟩ := nonsplitExistsPowerBasis K L hdeg
  exact orderZetaNonprincipal_succ_of_travelingEquiv pb hdim n
    (nonsplitTravelingEquiv hdeg n) (nonsplitTravelingEquiv_apply hdeg n) s

/-- Order zeta recurrence for a quadratic extension `L / K` at any complex argument `s` where the
Dirichlet series of `mainOrder K 𝒪[L] (n + 1)` is summable:
`ζ_{n+1}(s) = ζ_{n+1}^P(s) + q^{-s} ζ_n(s)`. -/
theorem nonsplit_orderZeta_succ_of_summable (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : Summable (fun I : Ideal.finiteIndexIdeals (mainOrder K 𝒪[L] (n + 1)) ↦
      ((Nat.card (mainOrder K 𝒪[L] (n + 1) ⧸ I.1) : ℂ) ^ s)⁻¹)) :
    Ideal.idealZeta (mainOrder K 𝒪[L] (n + 1)) s =
      orderZetaPrincipal (mainOrder K 𝒪[L] (n + 1)) s +
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s := by
  rw [idealZeta_eq_principal_add_nonprincipal _ hs, nonsplit_orderZetaNonprincipal_succ hdeg n s]

end NonsplitTraveling

section SplitTraveling

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- In the split quadratic algebra `𝒪[K] × 𝒪[K]`, `travelingIdeal K (𝒪[K] × 𝒪[K]) n J` is
nonprincipal for every finite-index ideal `J` of `mainOrder K (𝒪[K] × 𝒪[K]) n`. -/
theorem split_travelingIdeal_not_isPrincipal {n : ℕ}
    {J : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hJ : J ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    ¬ (travelingIdeal K (𝒪[K] × 𝒪[K]) n J).IsPrincipal :=
  travelingIdeal_not_isPrincipal (splitPowerBasis K) (splitPowerBasis_dim K) n hJ

/-- In the split quadratic algebra `𝒪[K] × 𝒪[K]`, every finite-index nonprincipal ideal `I` of
`mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)` is `travelingIdeal K (𝒪[K] × 𝒪[K]) n J` for a unique
finite-index ideal `J` of `mainOrder K (𝒪[K] × 𝒪[K]) n`. -/
theorem split_existsUnique_travelingIdeal_eq_succ {n : ℕ}
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1))}
    (hI : I ∈ finiteIndexNonprincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1))) :
    ∃! J : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n),
      J ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) ∧
        travelingIdeal K (𝒪[K] × 𝒪[K]) n J = I := by
  obtain ⟨x, hx⟩ := exists_isSplitRepresentative I
  have hI_fin : I ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) :=
    ((mem_finiteIndexNonprincipalIdeals_iff _).mp hI).1
  exact exists_preimage_travelingIdeal_of_rep (splitPowerBasis K) (splitPowerBasis_dim K) hI hx.1
    (hx.mem_nonZeroDivisors hI_fin) hx.dvd

/-- In the split quadratic algebra `𝒪[K] × 𝒪[K]`, for `1 ≤ n`, every finite-index nonprincipal
ideal `I` of `mainOrder K (𝒪[K] × 𝒪[K]) n` has a unique preimage
`J ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n - 1))` under `travelingIdeal` (with equal
underlying sets in `𝒪[K] × 𝒪[K]`). -/
theorem split_existsUnique_travelingIdeal_eq {n : ℕ} (hn : 1 ≤ n)
    {I : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) n)}
    (hI : I ∈ finiteIndexNonprincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    ∃! J : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) (n - 1)),
      J ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n - 1)) ∧
        Subtype.val ''
            (travelingIdeal K (𝒪[K] × 𝒪[K]) (n - 1) J :
              Set (mainOrder K (𝒪[K] × 𝒪[K]) (n - 1 + 1))) =
          Subtype.val '' (I : Set (mainOrder K (𝒪[K] × 𝒪[K]) n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  change ∃! J : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) m),
    J ∈ Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) m) ∧
      Subtype.val ''
          (travelingIdeal K (𝒪[K] × 𝒪[K]) m J :
            Set (mainOrder K (𝒪[K] × 𝒪[K]) (m + 1))) =
        Subtype.val '' (I : Set (mainOrder K (𝒪[K] × 𝒪[K]) (m + 1)))
  simpa only [ideal_image_val_eq_iff] using split_existsUnique_travelingIdeal_eq_succ hI

variable (K) in
/-- The traveling map equivalence between finite-index ideals of `mainOrder K (𝒪[K] × 𝒪[K]) n`
and finite-index nonprincipal ideals of `mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)`. -/
noncomputable def splitTravelingEquiv (n : ℕ) :
    Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n) ≃
      finiteIndexNonprincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) :=
  Equiv.ofBijective
    (fun J ↦ ⟨travelingIdeal K (𝒪[K] × 𝒪[K]) n J.1, by
      rw [mem_finiteIndexNonprincipalIdeals_iff]
      exact ⟨(Ideal.mem_finiteIndexIdeals_iff _).mp
        (travelingIdeal_mem_finiteIndexIdeals (splitPowerBasis K) (splitPowerBasis_dim K) n J.2),
        split_travelingIdeal_not_isPrincipal J.2⟩⟩)
    ⟨fun J₁ J₂ hEq ↦ Subtype.ext
      (travelingIdeal_injective (splitPowerBasis K) n (congrArg Subtype.val hEq)),
     fun I ↦ by
      obtain ⟨J, ⟨hJ_fin, hTJ⟩, _⟩ := split_existsUnique_travelingIdeal_eq_succ I.2
      exact ⟨⟨J, hJ_fin⟩, Subtype.ext hTJ⟩⟩

@[simp]
lemma splitTravelingEquiv_apply (n : ℕ)
    (J : Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) n)) :
    (splitTravelingEquiv K n J : Ideal (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1))) =
      travelingIdeal K (𝒪[K] × 𝒪[K]) n J.1 := rfl

@[simp]
lemma travelingIdeal_splitTravelingEquiv_symm (n : ℕ)
    (I : finiteIndexNonprincipalIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1))) :
    travelingIdeal K (𝒪[K] × 𝒪[K]) n ((splitTravelingEquiv K n).symm I).1 = I.1 :=
  congrArg Subtype.val ((splitTravelingEquiv K n).apply_symm_apply I)

variable (K) in
/-- Nonprincipal Dirichlet series identity in the split quadratic algebra `𝒪[K] × 𝒪[K]`: for every
`s : ℂ`, `ζ_{n+1}^{np}(s) = q^{-s} ζ_n(s)`. -/
theorem split_orderZetaNonprincipal_succ (n : ℕ) (s : ℂ) :
    orderZetaNonprincipal (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s :=
  orderZetaNonprincipal_succ_of_travelingEquiv (splitPowerBasis K) (splitPowerBasis_dim K) n
    (splitTravelingEquiv K n) (splitTravelingEquiv_apply n) s

/-- Order zeta recurrence for the split quadratic algebra `𝒪[K] × 𝒪[K]` at any complex argument `s`
where the Dirichlet series of `mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)` is summable:
`ζ_{n+1}(s) = ζ_{n+1}^P(s) + q^{-s} ζ_n(s)`. -/
theorem split_orderZeta_succ_of_summable (n : ℕ) {s : ℂ}
    (hs : Summable (fun I : Ideal.finiteIndexIdeals (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) ↦
      ((Nat.card (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1) ⧸ I.1) : ℂ) ^ s)⁻¹)) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) s =
      orderZetaPrincipal (mainOrder K (𝒪[K] × 𝒪[K]) (n + 1)) s +
        (Nat.card 𝓀[K] : ℂ) ^ (-s) * Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s := by
  rw [idealZeta_eq_principal_add_nonprincipal _ hs, split_orderZetaNonprincipal_succ K n s]

end SplitTraveling


end Papers.arxiv_2402_08007
