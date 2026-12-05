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

public import PaperLib.RingTheory.EtaleOrder.Conductor
public import PaperLib.RingTheory.EtaleOrder.ProductOrderDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.PowerBasis
public import TauCeti.RingTheory.IntegralOrder.Basic
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

import Mathlib.RingTheory.Norm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.NumberTheory.LocalField.Monogenic

/-!
# Order Zeta Functions and the Main Sequence of Quadratic Orders

This module formalizes the ideal-counting zeta function definitions of Section 2 and the algebraic
definitions, coordinate decompositions, power-basis norm formulas, and split/nonsplit power-basis
realizations of Section 3 of Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*
(`arXiv:2402.08007v1`):

1. **General ideal-counting zeta functions**: `finiteIndexPrincipalIdeals`,
   `finiteIndexNonprincipalIdeals`, `orderZetaPrincipal`, `orderZetaNonprincipal`,
   `idealZeta_eq_principal_add_nonprincipal` (for `Ideal.idealZeta` and `Ideal.finiteIndexIdeals`),
   isomorphism invariance `orderZetaPrincipal_congr`, and `IsMonogenicOrder`.
2. **Canonical main sequence of orders**: `mainOrder` ($\mathcal{O}_n = \mathcal{O}_K +
   \mathfrak{m}_K^n \mathcal{O}_0$), monogenic generation `mainOrder_eq_adjoin` and generator
   independence `adjoin_uniformizer_pow_mul_gen_eq`, unique coordinate decomposition
   `mem_mainOrder_iff_exists_unique`, rank-2 basis `mainOrderBasis`, and quadratic relation / norm
   formula (`quadTrace`, `quadNorm`, `gen_sq_eq`, `norm_add_mul_gen`).
3. **Intended-domain power bases**: `splitPowerBasis` for $\mathcal{O}_K \times \mathcal{O}_K$
   and `nonsplitExistsPowerBasis` for $\mathcal{O}_L$ of a quadratic local field extension $L/K$.

## Main declarations

- `Papers.«arxiv-2402.08007».finiteIndexPrincipalIdeals`,
  `Papers.«arxiv-2402.08007».finiteIndexNonprincipalIdeals`,
  `Papers.«arxiv-2402.08007».orderZetaPrincipal`,
  `Papers.«arxiv-2402.08007».orderZetaNonprincipal`,
  `Papers.«arxiv-2402.08007».idealZeta_eq_principal_add_nonprincipal`,
  `Papers.«arxiv-2402.08007».IsMonogenicOrder`: principal/nonprincipal zeta decomposition on
  `Ideal.idealZeta` and monogenic orders.
- `Papers.«arxiv-2402.08007».mainOrder`, `Papers.«arxiv-2402.08007».mainOrder_eq_adjoin`,
  `Papers.«arxiv-2402.08007».adjoin_uniformizer_pow_mul_gen_eq`,
  `Papers.«arxiv-2402.08007».mainOrderBasis`, `Papers.«arxiv-2402.08007».quadTrace`,
  `Papers.«arxiv-2402.08007».quadNorm`, `Papers.«arxiv-2402.08007».norm_add_mul_gen`: canonical
  quadratic order sequence and quadratic norm formula.
- `Papers.«arxiv-2402.08007».splitPowerBasis`,
  `Papers.«arxiv-2402.08007».nonsplitExistsPowerBasis`: split and nonsplit quadratic power bases.

## Source correspondence

- Section 2 (`sectionzetafunctionsoforders`, `zetafunction`): `Ideal.finiteIndexIdeals`,
  `Ideal.idealZeta`, `orderZetaPrincipal`, `orderZetaNonprincipal`,
  `idealZeta_eq_principal_add_nonprincipal`, `IsMonogenicOrder`.
- Section 3 (`sectionarithmetic`, main sequence of orders): `mainOrder`, `mainOrder_eq_adjoin`,
  `adjoin_uniformizer_pow_mul_gen_eq`, `mem_mainOrder_iff_exists_unique`, `mainOrderBasis`,
  `quadTrace`, `quadNorm`, `gen_sq_eq`, `norm_add_mul_gen`, `splitPowerBasis`,
  `nonsplitExistsPowerBasis`.
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial

namespace Papers.arxiv_2402_08007

section GeneralZeta

variable (O : Type*) [CommRing O]

/-- The set of principal ideals of finite index in a commutative ring `O`. -/
def finiteIndexPrincipalIdeals : Set (Ideal O) :=
  {I : Ideal O | I ∈ Ideal.finiteIndexIdeals O ∧ I.IsPrincipal}

lemma finiteIndexPrincipalIdeals_def :
    finiteIndexPrincipalIdeals O = {I : Ideal O | I ∈ Ideal.finiteIndexIdeals O ∧ I.IsPrincipal} :=
  rfl

@[simp, grind =]
lemma mem_finiteIndexPrincipalIdeals_iff {I : Ideal O} :
    I ∈ finiteIndexPrincipalIdeals O ↔ Finite (O ⧸ I) ∧ I.IsPrincipal := by
  rw [finiteIndexPrincipalIdeals, Set.mem_ofPred_eq, Ideal.mem_finiteIndexIdeals_iff]

/-- The set of nonprincipal ideals of finite index in a commutative ring `O`. -/
def finiteIndexNonprincipalIdeals : Set (Ideal O) :=
  {I : Ideal O | I ∈ Ideal.finiteIndexIdeals O ∧ ¬ I.IsPrincipal}

lemma finiteIndexNonprincipalIdeals_def :
    finiteIndexNonprincipalIdeals O =
      {I : Ideal O | I ∈ Ideal.finiteIndexIdeals O ∧ ¬ I.IsPrincipal} :=
  rfl

@[simp, grind =]
lemma mem_finiteIndexNonprincipalIdeals_iff {I : Ideal O} :
    I ∈ finiteIndexNonprincipalIdeals O ↔ Finite (O ⧸ I) ∧ ¬ I.IsPrincipal := by
  rw [finiteIndexNonprincipalIdeals, Set.mem_ofPred_eq, Ideal.mem_finiteIndexIdeals_iff]

/-- The principal-ideal part of the zeta function of a commutative ring `O`, summing `[O : I]^{-s}`
over all principal ideals `I` of finite index. -/
noncomputable def orderZetaPrincipal (s : ℂ) : ℂ :=
  ∑' I : finiteIndexPrincipalIdeals O, ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹

lemma orderZetaPrincipal_def (s : ℂ) :
    orderZetaPrincipal O s =
      ∑' I : finiteIndexPrincipalIdeals O, ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹ := rfl

/-- The nonprincipal-ideal part of the zeta function of a commutative ring `O`, summing
`[O : I]^{-s}` over all nonprincipal ideals `I` of finite index. -/
noncomputable def orderZetaNonprincipal (s : ℂ) : ℂ :=
  ∑' I : finiteIndexNonprincipalIdeals O, ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹

lemma orderZetaNonprincipal_def (s : ℂ) :
    orderZetaNonprincipal O s =
      ∑' I : finiteIndexNonprincipalIdeals O, ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹ := rfl

/-- Assuming summability over finite-index ideals, `Ideal.idealZeta O s` splits as the sum of its
principal and nonprincipal parts. -/
theorem idealZeta_eq_principal_add_nonprincipal {s : ℂ}
    (hs : Summable (fun I : Ideal.finiteIndexIdeals O ↦ ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹)) :
    Ideal.idealZeta O s = orderZetaPrincipal O s + orderZetaNonprincipal O s := by
  classical
  let e : finiteIndexPrincipalIdeals O ⊕ finiteIndexNonprincipalIdeals O ≃
      Ideal.finiteIndexIdeals O :=
    { toFun := Sum.elim (fun I ↦ ⟨I.1, I.2.1⟩) (fun I ↦ ⟨I.1, I.2.1⟩)
      invFun := fun I ↦
        if hP : I.1.IsPrincipal then Sum.inl ⟨I.1, I.2, hP⟩ else Sum.inr ⟨I.1, I.2, hP⟩
      left_inv := fun x ↦ by
        rcases x with ⟨I, hfin, hP⟩ | ⟨I, hfin, hNP⟩
        · simp [hP]
        · simp [hNP]
      right_inv := fun ⟨I, hfin⟩ ↦ by
        by_cases hP : I.IsPrincipal <;> simp [hP] }
  let g : Ideal.finiteIndexIdeals O → ℂ := fun I ↦ ((Nat.card (O ⧸ I.1) : ℂ) ^ s)⁻¹
  have hs_sum : Summable (g ∘ e) := hs.comp_injective e.injective
  have hsP : Summable (fun I : finiteIndexPrincipalIdeals O ↦ g (e (Sum.inl I))) :=
    hs_sum.comp_injective Sum.inl_injective
  have hsNP : Summable (fun I : finiteIndexNonprincipalIdeals O ↦ g (e (Sum.inr I))) :=
    hs_sum.comp_injective Sum.inr_injective
  rw [Ideal.idealZeta_def, orderZetaPrincipal_def, orderZetaNonprincipal_def]
  change (∑' I, g I) =
    (∑' I : finiteIndexPrincipalIdeals O, g (e (Sum.inl I))) +
      (∑' I : finiteIndexNonprincipalIdeals O, g (e (Sum.inr I)))
  rw [← e.tsum_eq g]
  exact Summable.tsum_sum hsP hsNP

end GeneralZeta

section ZetaCongr

variable {O₁ O₂ : Type*} [CommRing O₁] [CommRing O₂]

private def idealMapEquiv (e : O₁ ≃+* O₂) : Ideal O₁ ≃ Ideal O₂ where
  toFun I := I.map e.toRingHom
  invFun J := J.map e.symm.toRingHom
  left_inv I := by
    dsimp only
    rw [Ideal.map_map]
    change I.map (RingHom.comp (e.symm : O₂ →+* O₁) (e : O₁ →+* O₂)) = I
    rw [RingEquiv.symm_comp, Ideal.map_id]
  right_inv J := by
    dsimp only
    rw [Ideal.map_map]
    change J.map (RingHom.comp (e : O₁ →+* O₂) (e.symm : O₂ →+* O₁)) = J
    rw [RingEquiv.comp_symm, Ideal.map_id]

private lemma idealMapEquiv_quotientEquiv (e : O₁ ≃+* O₂) (I : Ideal O₁) :
    Nonempty ((O₁ ⧸ I) ≃+* (O₂ ⧸ I.map e.toRingHom)) :=
  ⟨Ideal.quotientEquiv I (I.map e.toRingHom) e rfl⟩

private lemma idealMapEquiv_isPrincipal_iff (e : O₁ ≃+* O₂) (I : Ideal O₁) :
    (I.map e.toRingHom).IsPrincipal ↔ I.IsPrincipal := by
  constructor
  · rintro ⟨⟨b, hb⟩⟩
    refine ⟨⟨e.symm b, ?_⟩⟩
    have h := congrArg (Ideal.map e.symm.toRingHom) hb
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton] at h
    have hcomp : Ideal.map (e.symm.toRingHom.comp e.toRingHom) I = I := by
      change I.map (RingHom.comp (e.symm : O₂ →+* O₁) (e : O₁ →+* O₂)) = I
      rw [RingEquiv.symm_comp, Ideal.map_id]
    rw [hcomp] at h
    exact h
  · rintro ⟨⟨a, ha⟩⟩
    refine ⟨⟨e a, ?_⟩⟩
    rw [ha, Ideal.map_span, Set.image_singleton]
    rfl

/-- Isomorphic commutative rings have identical principal-ideal zeta functions. -/
theorem orderZetaPrincipal_congr (e : O₁ ≃+* O₂) (s : ℂ) :
    orderZetaPrincipal O₁ s = orderZetaPrincipal O₂ s := by
  let eqv : finiteIndexPrincipalIdeals O₁ ≃ finiteIndexPrincipalIdeals O₂ :=
    Equiv.subtypeEquiv (idealMapEquiv e) fun I ↦ by
      obtain ⟨q⟩ := idealMapEquiv_quotientEquiv e I
      rw [mem_finiteIndexPrincipalIdeals_iff, mem_finiteIndexPrincipalIdeals_iff]
      exact ⟨fun ⟨hfin, hP⟩ ↦ ⟨@Finite.of_equiv _ _ hfin q.toEquiv,
          (idealMapEquiv_isPrincipal_iff e I).mpr hP⟩,
        fun ⟨hfin, hP⟩ ↦ ⟨@Finite.of_equiv _ _ hfin q.symm.toEquiv,
          (idealMapEquiv_isPrincipal_iff e I).mp hP⟩⟩
  rw [orderZetaPrincipal_def, orderZetaPrincipal_def, ← eqv.tsum_eq]
  congr 1
  ext ⟨I, hI⟩
  obtain ⟨q⟩ := idealMapEquiv_quotientEquiv e I
  change ((Nat.card (O₁ ⧸ I) : ℂ) ^ s)⁻¹ = ((Nat.card (O₂ ⧸ I.map e.toRingHom) : ℂ) ^ s)⁻¹
  rw [Nat.card_congr q.toEquiv]

end ZetaCongr

section MonogenicOrder

/-- An `𝒪[K]`-subalgebra `Λ` of a commutative `K`-algebra `L` is a monogenic order if it is an
`𝒪[K]`-order in `L` and is generated over `𝒪[K]` by a single element `Δ ∈ L`. -/
def IsMonogenicOrder (K : Type*) [Field K] [ValuativeRel K]
    {L : Type*} [CommRing L] [Algebra K L] [Algebra 𝒪[K] L]
    [IsScalarTower 𝒪[K] K L] (Λ : Subalgebra 𝒪[K] L) : Prop :=
  TauCeti.IntegralOrder.IsOrder K Λ ∧ ∃ Δ : L, Λ = Algebra.adjoin 𝒪[K] {Δ}

lemma isMonogenicOrder_def (K : Type*) [Field K] [ValuativeRel K]
    {L : Type*} [CommRing L] [Algebra K L] [Algebra 𝒪[K] L]
    [IsScalarTower 𝒪[K] K L] (Λ : Subalgebra 𝒪[K] L) :
    IsMonogenicOrder K Λ =
      (TauCeti.IntegralOrder.IsOrder K Λ ∧ ∃ Δ : L, Λ = Algebra.adjoin 𝒪[K] {Δ}) := rfl

@[simp, grind =]
lemma isMonogenicOrder_iff (K : Type*) [Field K] [ValuativeRel K]
    {L : Type*} [CommRing L] [Algebra K L] [Algebra 𝒪[K] L]
    [IsScalarTower 𝒪[K] K L] (Λ : Subalgebra 𝒪[K] L) :
    IsMonogenicOrder K Λ ↔
      TauCeti.IntegralOrder.IsOrder K Λ ∧ ∃ Δ : L, Λ = Algebra.adjoin 𝒪[K] {Δ} := Iff.rfl

end MonogenicOrder

/-! ### Part B: Canonical `𝒪[K]`-orders `mainOrder` for quadratic `𝒪[K]`-algebras -/

section MainOrderDef

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField
K]
variable (O₀ : Type*) [CommRing O₀] [Algebra 𝒪[K] O₀]

/-- The `n`-th order in the canonical main sequence `𝒪_n = 𝒪[K] + 𝓂[K]^n O₀` inside an
`𝒪[K]`-algebra `O₀`, defined via ideal gluing independently of any choice of generator. -/
noncomputable def mainOrder (n : ℕ) : Subalgebra 𝒪[K] O₀ :=
  (⊥ : Subalgebra 𝒪[K] O₀).addIdeal ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀))

lemma mainOrder_def (n : ℕ) :
    mainOrder K O₀ n =
      (⊥ : Subalgebra 𝒪[K] O₀).addIdeal ((𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀)) := rfl

@[simp, grind =]
lemma mem_mainOrder_iff {n : ℕ} {z : O₀} :
    z ∈ mainOrder K O₀ n ↔
      ∃ a : 𝒪[K], ∃ x ∈ (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀),
        algebraMap 𝒪[K] O₀ a + x = z := by
  simp only [mainOrder_def, Subalgebra.mem_addIdeal_iff, Algebra.mem_bot, Set.mem_range,
    exists_exists_eq_and]

/-- At `n = 0`, the canonical order `mainOrder K O₀ 0` is the whole ambient algebra `O₀`. -/
@[simp]
lemma mainOrder_zero : mainOrder K O₀ 0 = ⊤ := by
  rw [eq_top_iff]
  intro z _
  rw [mem_mainOrder_iff]
  refine ⟨0, z, ?_, by simp⟩
  rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
  exact Submodule.mem_top

/-- The sequence `n ↦ mainOrder K O₀ n` is antitone: `m ≤ n → mainOrder K O₀ n ≤ mainOrder K O₀
m`.
-/
lemma mainOrder_antitone : Antitone (mainOrder K O₀) := by
  intro m n hmn z hz
  rw [mem_mainOrder_iff] at hz ⊢
  rcases hz with ⟨a, x, hx, rfl⟩
  exact ⟨a, x, Ideal.map_mono (Ideal.pow_le_pow_right hmn) hx, rfl⟩

end MainOrderDef

section PowerBasisQuadratic

variable {K : Type*} [Field K] [ValuativeRel K]
variable {O₀ : Type*} [CommRing O₀] [Algebra 𝒪[K] O₀]

/-- Coordinate equality for a rank-2 power basis: `a + b Δ = a' + b' Δ` implies `a = a' ∧ b = b'`.
-/
lemma powerBasis_eq_iff (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {a b a' b' : 𝒪[K]}
    (h : algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen =
      algebraMap 𝒪[K] O₀ a' + algebraMap 𝒪[K] O₀ b' * pb.gen) :
    a = a' ∧ b = b' := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = pb.gen := by simp [B]
  have hlin : a • B 0 + b • B 1 = a' • B 0 + b' • B 1 := by
    simpa only [hB0, hB1, Algebra.smul_def, mul_one] using h
  have hrepr := congrArg B.repr hlin
  have h0 := congrArg (fun f : Fin 2 →₀ 𝒪[K] ↦ f 0) hrepr
  have h1 := congrArg (fun f : Fin 2 →₀ 𝒪[K] ↦ f 1) hrepr
  simp only [map_add, map_smul, B.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- Every element of `O₀` decomposes uniquely as `a + b * pb.gen`. -/
lemma powerBasis_exists_decomp (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (z : O₀) :
    ∃ a b : 𝒪[K], z = algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = pb.gen := by simp [B]
  refine ⟨B.repr z 0, B.repr z 1, ?_⟩
  have hsum := (B.sum_repr z).symm
  rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
  exact hsum

/-- Coordinate formula for `B.repr (a + b Δ)` on a rank-2 power basis. -/
lemma powerBasis_repr_add_mul_gen (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (a b : 𝒪[K]) :
    (pb.basis.reindex (finCongr hdim)).repr
        (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) 0 = a ∧
      (pb.basis.reindex (finCongr hdim)).repr
        (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) 1 = b := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = pb.gen := by simp [B]
  have hz : algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen = a • B 0 + b • B 1 := by
    rw [hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one]
  change B.repr _ 0 = a ∧ B.repr _ 1 = b
  rw [hz, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
  constructor
  · simp
  · simp

/-- Trace coefficient `τ` in the quadratic relation `Δ² = τ Δ - δ` of a rank-2 power basis
generator `Δ = pb.gen`. -/
noncomputable def quadTrace (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) : 𝒪[K] :=
  (pb.basis.reindex (finCongr hdim)).repr (pb.gen ^ 2) 1

/-- Norm coefficient `δ` in the quadratic relation `Δ² = τ Δ - δ` of a rank-2 power basis
generator `Δ = pb.gen`. -/
noncomputable def quadNorm (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) : 𝒪[K] :=
  -(pb.basis.reindex (finCongr hdim)).repr (pb.gen ^ 2) 0

/-- The quadratic relation `pb.gen ^ 2 = quadTrace * pb.gen - quadNorm` satisfied by the generator
of a rank-2 power basis over `𝒪[K]`. -/
theorem gen_sq_eq (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) :
    pb.gen ^ 2 =
      algebraMap 𝒪[K] O₀ (quadTrace pb hdim) * pb.gen - algebraMap 𝒪[K] O₀ (quadNorm pb hdim) := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = pb.gen := by simp [B]
  have hsum := (B.sum_repr (pb.gen ^ 2)).symm
  rw [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
  rw [hsum]
  change algebraMap 𝒪[K] O₀ (B.repr (pb.gen ^ 2) 0) +
      algebraMap 𝒪[K] O₀ (B.repr (pb.gen ^ 2) 1) * pb.gen =
    algebraMap 𝒪[K] O₀ (B.repr (pb.gen ^ 2) 1) * pb.gen -
      algebraMap 𝒪[K] O₀ (-(B.repr (pb.gen ^ 2) 0))
  rw [map_neg, sub_neg_eq_add, add_comm]

/-- Explicit quadratic norm formula for elements of an `𝒪[K]`-algebra with rank-2 power basis:
`N(a + b Δ) = a² + a b τ + b² δ`. -/
theorem norm_add_mul_gen (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (a b : 𝒪[K]) :
    Algebra.norm 𝒪[K] (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) =
      a ^ 2 + a * b * quadTrace pb hdim + b ^ 2 * quadNorm pb hdim := by
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = pb.gen := by simp [B]
  let z : O₀ := algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen
  have hsq := gen_sq_eq pb hdim
  have hz0 : z * B 0 = algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen := by
    rw [hB0, mul_one]
  have hz1 : z * B 1 =
      algebraMap 𝒪[K] O₀ (-(b * quadNorm pb hdim)) +
        algebraMap 𝒪[K] O₀ (a + b * quadTrace pb hdim) * pb.gen := by
    rw [hB1]
    simp only [z, map_neg, map_add, map_mul]
    calc
      (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) * pb.gen
          = algebraMap 𝒪[K] O₀ a * pb.gen + algebraMap 𝒪[K] O₀ b * pb.gen ^ 2 := by ring
      _ = algebraMap 𝒪[K] O₀ a * pb.gen +
            algebraMap 𝒪[K] O₀ b *
              (algebraMap 𝒪[K] O₀ (quadTrace pb hdim) * pb.gen -
                algebraMap 𝒪[K] O₀ (quadNorm pb hdim)) := by rw [hsq]
      _ = -(algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (quadNorm pb hdim)) +
            (algebraMap 𝒪[K] O₀ a +
              algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (quadTrace pb hdim)) * pb.gen := by ring
  rw [Algebra.norm_eq_matrix_det B z, Matrix.det_fin_two]
  have hmat : ∀ i j : Fin 2, Algebra.leftMulMatrix B z i j = B.repr (z * B j) i := fun i j ↦ by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [hmat 0 0, hmat 1 1, hmat 0 1, hmat 1 0, hz0, hz1,
    (powerBasis_repr_add_mul_gen pb hdim a b).1,
    (powerBasis_repr_add_mul_gen pb hdim a b).2,
    (powerBasis_repr_add_mul_gen pb hdim _ _).1,
    (powerBasis_repr_add_mul_gen pb hdim _ _).2]
  ring

lemma mainOrder_coords_eq (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {a b a' b' : 𝒪[K]}
    (h : algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen =
      algebraMap 𝒪[K] O₀ a' + algebraMap 𝒪[K] O₀ (b' * p ^ n) * pb.gen) :
    a = a' ∧ b = b' := by
  obtain ⟨ha, hb⟩ := powerBasis_eq_iff pb hdim h
  exact ⟨ha, mul_right_cancel₀ (pow_ne_zero n hp.ne_zero) hb⟩

end PowerBasisQuadratic

section PowerBasisStructure

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {O₀ : Type*} [CommRing O₀] [Algebra 𝒪[K] O₀]

private lemma map_maximalIdeal_pow_eq_span (p : 𝒪[K]) (hp : Irreducible p) (n : ℕ) :
    (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀) = Ideal.span {algebraMap 𝒪[K] O₀ (p ^ n)} := by
  rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton]

/-- Unique coordinate characterization of elements of `mainOrder K O₀ n` in terms of a uniformizer
`p` of `𝒪[K]` and a rank-2 power basis `pb` of `O₀`. -/
theorem mem_mainOrder_iff_exists_unique (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) (z : O₀) :
    z ∈ mainOrder K O₀ n ↔
      ∃! xy : 𝒪[K] × 𝒪[K],
        z = algebraMap 𝒪[K] O₀ xy.1 + algebraMap 𝒪[K] O₀ (xy.2 * p ^ n) * pb.gen := by
  constructor
  · intro hz
    rw [mem_mainOrder_iff, map_maximalIdeal_pow_eq_span p hp n] at hz
    rcases hz with ⟨a, x, hx, rfl⟩
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨w, rfl⟩
    obtain ⟨u, v, hw⟩ := powerBasis_exists_decomp pb hdim w
    have h1 : algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (p ^ n) * w =
        algebraMap 𝒪[K] O₀ (a + u * p ^ n) + algebraMap 𝒪[K] O₀ (v * p ^ n) * pb.gen := by
      rw [hw]; simp only [map_add, map_mul]; ring
    refine ⟨(a + u * p ^ n, v), h1, ?_⟩
    rintro ⟨a', v'⟩ h'
    obtain ⟨hfst, hsnd⟩ := mainOrder_coords_eq pb hdim hp n (h'.symm.trans h1)
    exact Prod.ext hfst hsnd
  · rintro ⟨⟨a, b⟩, rfl, _⟩
    rw [mem_mainOrder_iff, map_maximalIdeal_pow_eq_span p hp n]
    refine ⟨a, algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen, ?_, rfl⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨algebraMap 𝒪[K] O₀ b * pb.gen, ?_⟩
    rw [map_mul]
    ring

/-- The canonical order `mainOrder K O₀ n` is monogenic, generated over `𝒪[K]` by `p^n * pb.gen`.
-/
theorem mainOrder_eq_adjoin (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    mainOrder K O₀ n = Algebra.adjoin 𝒪[K] {algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen} := by
  have hgen_mem : algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen ∈ mainOrder K O₀ n := by
    rw [mem_mainOrder_iff_exists_unique pb hdim hp n]
    have h0 : algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen =
        algebraMap 𝒪[K] O₀ 0 + algebraMap 𝒪[K] O₀ (1 * p ^ n) * pb.gen := by simp
    refine ⟨(0, 1), h0, ?_⟩
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mainOrder_coords_eq pb hdim hp n (hab.symm.trans h0)
    exact Prod.ext ha hb
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨a, b⟩, rfl, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n z).mp hz
    have hgen : algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen ∈
        Algebra.adjoin 𝒪[K] {algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen} :=
      Algebra.subset_adjoin rfl
    have heq : algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen =
        algebraMap 𝒪[K] O₀ a +
          algebraMap 𝒪[K] O₀ b * (algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen) := by
      rw [map_mul, mul_assoc]
    rw [heq]
    exact add_mem (algebraMap_mem _ a) (mul_mem (algebraMap_mem _ b) hgen)
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hgen_mem)

/-- Linear equivalence `(Fin 2 → 𝒪[K]) ≃ₗ[𝒪[K]] mainOrder K O₀ n` sending `(a, b)` to
`a + b p^n Δ`. -/
noncomputable def mainOrderCoordEquiv (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (Fin 2 → 𝒪[K]) ≃ₗ[𝒪[K]] mainOrder K O₀ n where
  toFun c :=
    ⟨algebraMap 𝒪[K] O₀ (c 0) + algebraMap 𝒪[K] O₀ (c 1 * p ^ n) * pb.gen,
      (mem_mainOrder_iff_exists_unique pb hdim hp n _).mpr ⟨(c 0, c 1), rfl, by
        rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mainOrder_coords_eq pb hdim hp n hab.symm
        exact Prod.ext ha hb⟩⟩
  map_add' c d := Subtype.ext <| by
    simp only [Pi.add_apply, Subalgebra.coe_add, map_add, add_mul]
    ring
  map_smul' r c := Subtype.ext <| by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul]
    ring
  invFun z :=
    let xy := ((mem_mainOrder_iff_exists_unique pb hdim hp n z.1).mp z.2).choose
    ![xy.1, xy.2]
  left_inv c := by
    let z : mainOrder K O₀ n :=
      ⟨algebraMap 𝒪[K] O₀ (c 0) + algebraMap 𝒪[K] O₀ (c 1 * p ^ n) * pb.gen,
        (mem_mainOrder_iff_exists_unique pb hdim hp n _).mpr ⟨(c 0, c 1), rfl, by
          rintro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := mainOrder_coords_eq pb hdim hp n hab.symm
          exact Prod.ext ha hb⟩⟩
    have hspec := ((mem_mainOrder_iff_exists_unique pb hdim hp n z.1).mp z.2).choose_spec
    have heq := hspec.2 (c 0, c 1) rfl
    funext i
    fin_cases i
    · exact congrArg Prod.fst heq.symm
    · exact congrArg Prod.snd heq.symm
  right_inv z := Subtype.ext <| by
    have hspec := ((mem_mainOrder_iff_exists_unique pb hdim hp n z.1).mp z.2).choose_spec
    exact hspec.1.symm

/-- Explicit `𝒪[K]`-basis `(1, p^n * pb.gen)` of `mainOrder K O₀ n`. -/
noncomputable def mainOrderBasis (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    Module.Basis (Fin 2) 𝒪[K] (mainOrder K O₀ n) :=
  Module.Basis.ofEquivFun (mainOrderCoordEquiv pb hdim hp n).symm

@[simp]
lemma mainOrderBasis_zero (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    ((mainOrderBasis pb hdim hp n 0 : mainOrder K O₀ n) : O₀) = 1 := by
  rw [mainOrderBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change algebraMap 𝒪[K] O₀ ((Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 0 1) 0) +
    algebraMap 𝒪[K] O₀ ((Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 0 1) 1 * p ^ n) * pb.gen = 1
  simp

@[simp]
lemma mainOrderBasis_one (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    ((mainOrderBasis pb hdim hp n 1 : mainOrder K O₀ n) : O₀) =
      algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen := by
  rw [mainOrderBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change algebraMap 𝒪[K] O₀ ((Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 1 1) 0) +
    algebraMap 𝒪[K] O₀ ((Pi.single (M := fun _ : Fin 2 ↦ 𝒪[K]) 1 1) 1 * p ^ n) * pb.gen =
      algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen
  simp

/-- `mainOrder K O₀ n` is a free `𝒪[K]`-module whenever `O₀` has a rank-2 power basis over `𝒪[K]`.
-/
theorem mainOrder_moduleFree (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Module.Free 𝒪[K] (mainOrder K O₀ n) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact Module.Free.of_basis (mainOrderBasis pb hdim hp n)

/-- `mainOrder K O₀ n` is a finite `𝒪[K]`-module whenever `O₀` has a rank-2 power basis over `𝒪[K]`.
-/
theorem mainOrder_moduleFinite (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Module.Finite 𝒪[K] (mainOrder K O₀ n) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact Module.Finite.of_basis (mainOrderBasis pb hdim hp n)

/-- The `𝒪[K]`-rank of `mainOrder K O₀ n` is `2`. -/
theorem mainOrder_finrank_eq_two (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    Module.finrank 𝒪[K] (mainOrder K O₀ n) = 2 := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [Module.finrank_eq_card_basis (mainOrderBasis pb hdim hp n), Fintype.card_fin]


/-- Independence of $\mathcal{O}_n = \mathcal{O}_K[p^n \Delta]$ from the choice of uniformizer
$p$ of $\mathcal{O}_K$ and rank-2 power-basis generator $\Delta$ of $\mathcal{O}_0$. -/
theorem adjoin_uniformizer_pow_mul_gen_eq (pb₁ pb₂ : PowerBasis 𝒪[K] O₀)
    (hdim₁ : pb₁.dim = 2) (hdim₂ : pb₂.dim = 2)
    {p₁ p₂ : 𝒪[K]} (hp₁ : Irreducible p₁) (hp₂ : Irreducible p₂) (n : ℕ) :
    Algebra.adjoin 𝒪[K] {algebraMap 𝒪[K] O₀ (p₁ ^ n) * pb₁.gen} =
      Algebra.adjoin 𝒪[K] {algebraMap 𝒪[K] O₀ (p₂ ^ n) * pb₂.gen} := by
  rw [← mainOrder_eq_adjoin pb₁ hdim₁ hp₁ n, ← mainOrder_eq_adjoin pb₂ hdim₂ hp₂ n]

end PowerBasisStructure

section ConcretePowerBases

/-- The canonical rank-2 power basis of the split quadratic algebra `𝒪[K] × 𝒪[K]` over `𝒪[K]`,
with generator `(1, 0)`. -/
noncomputable def splitPowerBasis (K : Type*) [Field K] [ValuativeRel K] :
    PowerBasis 𝒪[K] (𝒪[K] × 𝒪[K]) where
  gen := ((1 : 𝒪[K]), (0 : 𝒪[K]))
  dim := 2
  basis :=
    Module.Basis.ofEquivFun
      ({ toFun := fun x ↦ ![x.2, x.1 - x.2]
         map_add' := fun x y ↦ by
           ext i; fin_cases i <;> simp [sub_add_sub_comm]
         map_smul' := fun r x ↦ by
           ext i; fin_cases i <;> simp [mul_sub]
         invFun := fun f ↦ (f 0 + f 1, f 0)
         left_inv := fun x ↦ by
           ext <;> simp
         right_inv := fun f ↦ by
           ext i; fin_cases i <;> simp } : (𝒪[K] × 𝒪[K]) ≃ₗ[𝒪[K]] (Fin 2 → 𝒪[K]))
  basis_eq_pow := fun i ↦ by
    fin_cases i
    · rw [Module.Basis.coe_ofEquivFun, pow_zero]
      ext <;> simp
    · rw [Module.Basis.coe_ofEquivFun, pow_one]
      ext <;> simp

@[simp]
lemma splitPowerBasis_dim (K : Type*) [Field K] [ValuativeRel K] :
    (splitPowerBasis K).dim = 2 := rfl

@[simp]
lemma splitPowerBasis_gen (K : Type*) [Field K] [ValuativeRel K] :
    (splitPowerBasis K).gen = ((1 : 𝒪[K]), (0 : 𝒪[K])) := rfl

/-- For any quadratic extension `L / K` of nonarchimedean local fields with compatible valuations,
`𝒪[L]` admits a power basis over `𝒪[K]` of dimension `2`. -/
theorem nonsplitExistsPowerBasis (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) :
    ∃ pb : PowerBasis 𝒪[K] 𝒪[L], pb.dim = 2 := by
  obtain ⟨pb, _, hdim⟩ :=
    TauCeti.exists_integerRing_powerBasis_intermediateField_adjoin_eq_top_and_dim_eq_finrank K L
  exact ⟨pb, hdim.trans hdeg⟩

end ConcretePowerBases

end Papers.arxiv_2402_08007
