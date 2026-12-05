module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Gretchen L. Matthews,
   Welington Santos, "Fractional decoding of algebraic geometry codes over extension fields",
   arXiv:2404.07201 (v1), https://arxiv.org/abs/2404.07201. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07201.ConstantExtensionEval

import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# Virtual Projections of Algebraic Geometry Codes over Constant Extensions

This module formalizes trace-dual bases of finite separable constant field extensions `F / B`,
the `B`-linear `s`-projections `sProj` mapping sections of the conorm Riemann–Roch space
`L_l(G)` into `L(G)`, the `t`-virtual projection operator `virtualProjFun` (`T_t(f)`), and the
`t`-virtual projection code `virtualProjection` (`VP_t(G, D)`).

## Main declarations

- `Papers.«arxiv-2404.07201».IsTraceDualPair`: predicate characterizing a `B`-basis `ζ : Fin l → F`
  and its trace-dual basis `ν : Fin l → F`, with trace-expansion reconstruction
  `IsTraceDualPair.eq_sum_trace_mul` and general existence `exists_isTraceDualPair`.
- `Papers.«arxiv-2404.07201».sProj`: basis-independent `s`-projection `L_l(G) →ₗ[B] L(G)`
  (`sProjLinearMap`), satisfying reconstruction `eq_sum_sProj` and pointwise trace projection
  `trace_mul_evalAtRational_eq_evalAtRational_sProj`.
- `Papers.«arxiv-2404.07201».virtualProjFun`, `Papers.«arxiv-2404.07201».virtualProjection`:
  the `t`-virtual projection function `T_t(f)` and subcode `VP_t(G, D) ⊆ C(D, G + (l - m)(p_t)_∞)`
  (`virtualProjection_le_goppaEvalCode`).

## Source correspondence

- `FDONTC.tex` (`arXiv:2404.07201v1`), Section 2.2
  (`\label{S:constant_ext}`):
  - Dual basis expansion: `IsTraceDualPair`, `IsTraceDualPair.eq_sum_trace_mul`.
  - `s`-projection definition and Fact `\label{f:s_prop}`: `sProjWithBasis`,
    `sProjWithBasis_eq_of_isTraceDualPair`, `sProj`, `sProj_add`, `sProj_smul`, `sProjLinearMap`,
    `eq_sum_sProj`.
  - Definition `\label{Tr2}`: `virtualProjFun`, `virtualProjection`.
  - Equation `\label{E:vP}` & Proposition `\label{P:subcode}` (with pole sign corrected from
    `G - (l - m)(p_t)_∞` to `G + (l - m)(p_t)_∞`): `virtualProjDivisor`,
    `virtualProjFun_mem_riemannRochSpace`, `virtualProjection_le_goppaEvalCode`.
-/

public section

namespace Papers.arxiv_2404_07201

open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

section TraceDualBases

/-- A pair of families `ζ ν : Fin l → F` is a trace-dual pair over `B` when `ζ` spans `F`
over `B` and `Tr_{F/B}(ζ_s ν_j) = δ_{s, j}` for all `s, j`. -/
class IsTraceDualPair (B : Type*) {F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} (ζ ν : Fin l → F) : Prop where
  span_eq_top : Submodule.span B (Set.range ζ) = ⊤
  trace_mul_eq : ∀ s j : Fin l, Algebra.trace B F (ζ s * ν j) = if s = j then 1 else 0

theorem IsTraceDualPair.linearIndependent_left {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) :
    LinearIndependent B ζ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have htr := congrArg (fun x ↦ Algebra.trace B F (x * ν j)) hc
  rw [zero_mul, map_zero, Finset.sum_mul] at htr
  simp only [Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul, h.trace_mul_eq,
    mul_boole] at htr
  rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right hij)
    (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl] at htr
  exact htr

/-- The left `B`-basis of `F` associated to an `IsTraceDualPair`. -/
@[expose] noncomputable def IsTraceDualPair.basisLeft {B F : Type*} [Field B] [Field F]
    [Algebra B F] {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) :
    Module.Basis (Fin l) B F :=
  Module.Basis.mk h.linearIndependent_left h.span_eq_top.ge

@[simp]
theorem IsTraceDualPair.basisLeft_apply {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) (s : Fin l) :
    h.basisLeft s = ζ s := by
  rw [IsTraceDualPair.basisLeft, Module.Basis.mk_apply]

theorem IsTraceDualPair.finrank_eq {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) :
    Module.finrank B F = l := by
  have _ : FiniteDimensional B F := Module.Finite.of_basis h.basisLeft
  rw [Module.finrank_eq_card_basis h.basisLeft, Fintype.card_fin]

private theorem IsTraceDualPair.pos {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) : 0 < l := by
  have _ : FiniteDimensional B F := Module.Finite.of_basis h.basisLeft
  rw [← h.finrank_eq]
  exact Module.finrank_pos

theorem IsTraceDualPair.linearIndependent_right {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) :
    LinearIndependent B ν := by
  rw [Fintype.linearIndependent_iff]
  intro d hd s
  have htr := congrArg (fun x ↦ Algebra.trace B F (ζ s * x)) hd
  rw [mul_zero, map_zero, Finset.mul_sum] at htr
  simp only [Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul, h.trace_mul_eq,
    mul_boole] at htr
  rw [Finset.sum_eq_single s (fun j _ hjs ↦ ite_eq_right hjs.symm)
    (fun hs ↦ absurd (Finset.mem_univ s) hs), ite_eq_left rfl] at htr
  exact htr

theorem IsTraceDualPair.span_right_eq_top {B F : Type*} [Field B] [Field F] [Algebra B F]
    {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν) :
    Submodule.span B (Set.range ν) = ⊤ := by
  have _ : FiniteDimensional B F := Module.Finite.of_basis h.basisLeft
  have _ : Nonempty (Fin l) := ⟨⟨0, h.pos⟩⟩
  have hspan := (basisOfLinearIndependentOfCardEqFinrank h.linearIndependent_right
    (by rw [Fintype.card_fin, h.finrank_eq])).span_eq
  rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hspan

/-- Trace-dual basis expansion: any `β : F` equals `∑ s, Tr_{F/B}(ζ_s β) • ν_s`. -/
theorem IsTraceDualPair.eq_sum_trace_mul {B F : Type*} [Field B] [Field F] [Algebra B F]
    [Algebra.IsSeparable B F] {l : ℕ} {ζ ν : Fin l → F} (h : IsTraceDualPair B ζ ν)
    (β : F) :
    β = ∑ s : Fin l, Algebra.trace B F (ζ s * β) • ν s := by
  have _ : FiniteDimensional B F := Module.Finite.of_basis h.basisLeft
  let β' : F := ∑ s : Fin l, Algebra.trace B F (ζ s * β) • ν s
  symm
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate B F).1 (β' - β) fun x ↦ ?_
  have hx : x ∈ Submodule.span B (Set.range ζ) := h.span_eq_top ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [Algebra.traceForm_apply, sub_mul, map_sub, sub_eq_zero, Finset.sum_mul]
    simp only [Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    have hterm : ∀ s : Fin l,
        Algebra.trace B F (ζ s * β) * Algebra.trace B F (ν s * ζ j) =
          if s = j then Algebra.trace B F (ζ j * β) else 0 := by
      intro s
      rw [mul_comm (ν s) (ζ j), h.trace_mul_eq j s]
      by_cases hsj : s = j
      · rw [hsj, mul_boole]
      · rw [ite_eq_right (Ne.symm hsj), mul_zero]
        exact (ite_eq_right hsj).symm
    simp_rw [hterm]
    rw [Finset.sum_eq_single j (fun s _ hsj ↦ ite_eq_right hsj)
      (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl, mul_comm (ζ j) β]
  | zero =>
    rw [Algebra.traceForm_apply, mul_zero, map_zero]
  | add y z _ _ ihy ihz =>
    rw [Algebra.traceForm_apply, mul_add, map_add,
      ← Algebra.traceForm_apply, ← Algebra.traceForm_apply, ihy, ihz, add_zero]
  | smul r y _ ihy =>
    rw [Algebra.traceForm_apply, mul_smul_comm, map_smul, ← Algebra.traceForm_apply,
      ihy, smul_zero]

/-- Constructing an `IsTraceDualPair` from trace orthogonality when `[F : B] = l`. -/
theorem IsTraceDualPair.of_finrank_eq {B F : Type*} [Field B] [Field F] [Algebra B F]
    [FiniteDimensional B F] {l : ℕ} {ζ ν : Fin l → F} (hfin : Module.finrank B F = l)
    (htr : ∀ s j : Fin l, Algebra.trace B F (ζ s * ν j) = if s = j then 1 else 0) :
    IsTraceDualPair B ζ ν where
  span_eq_top := by
    have hpos : 0 < l := hfin ▸ Module.finrank_pos
    have _ : Nonempty (Fin l) := ⟨⟨0, hpos⟩⟩
    have hli : LinearIndependent B ζ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congrArg (fun x ↦ Algebra.trace B F (x * ν j)) hc
      rw [zero_mul, map_zero, Finset.sum_mul] at h0
      simp only [Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul, htr, mul_boole] at h0
      rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right hij)
        (fun hj ↦ absurd (Finset.mem_univ j) hj), ite_eq_left rfl] at h0
      exact h0
    have hspan := (basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, hfin])).span_eq
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hspan
  trace_mul_eq := htr

/-- Every finite separable field extension `F / B` admits a trace-dual pair of bases. -/
theorem exists_isTraceDualPair (B F : Type*) [Field B] [Field F] [Algebra B F]
    [FiniteDimensional B F] [Algebra.IsSeparable B F] :
    ∃ ζ ν : Fin (Module.finrank B F) → F, IsTraceDualPair B ζ ν := by
  let b := Module.finBasis B F
  let ν : Fin (Module.finrank B F) → F :=
    ((Algebra.traceForm B F).dualBasis (traceForm_nondegenerate B F) b)
  refine ⟨b, ν, b.span_eq, fun s j ↦ ?_⟩
  have h := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate B F) b j s
  rw [Algebra.traceForm_apply, mul_comm] at h
  exact h

end TraceDualBases

section SProjections

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- The `s`-projection of `f ∈ L_l(G)` onto `L(G)` computed with respect to a `B`-basis `bG` of
`L(G)` and a family `ζ : Fin l → F`. -/
@[expose] noncomputable def sProjWithBasis (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ : Type*} (bG : Module.Basis κ B (riemannRochSpace G))
    {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) : riemannRochSpace G :=
  let _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  let _ : Finite κ := Module.Finite.finite_basis bG
  let _ := Fintype.ofFinite κ
  ∑ i : κ,
    Algebra.trace B F (ζ s * (riemannRochSpaceConormBasis hexK hcc hK G bG).repr f i) • bG i

theorem sProjWithBasis_def (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ : Type*} (bG : Module.Basis κ B (riemannRochSpace G))
    {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProjWithBasis hexK hcc hK bG ζ s f =
      let _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
      let _ : Finite κ := Module.Finite.finite_basis bG
      let _ := Fintype.ofFinite κ
      ∑ i : κ,
        Algebra.trace B F (ζ s * (riemannRochSpaceConormBasis hexK hcc hK G bG).repr f i) • bG i :=
  rfl

theorem sProjWithBasis_add (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ : Type*} (bG : Module.Basis κ B (riemannRochSpace G))
    {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f g : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProjWithBasis hexK hcc hK bG ζ s (f + g) =
      sProjWithBasis hexK hcc hK bG ζ s f + sProjWithBasis hexK hcc hK bG ζ s g := by
  classical
  have _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  have _ : Finite κ := Module.Finite.finite_basis bG
  let _ := Fintype.ofFinite κ
  simp only [sProjWithBasis_def, map_add, Finsupp.coe_add, Pi.add_apply, mul_add, add_smul,
    Finset.sum_add_distrib]

theorem sProjWithBasis_smul (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ : Type*} (bG : Module.Basis κ B (riemannRochSpace G))
    {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (a : B) (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProjWithBasis hexK hcc hK bG ζ s (a • f) =
      a • sProjWithBasis hexK hcc hK bG ζ s f := by
  classical
  have _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  have _ : Finite κ := Module.Finite.finite_basis bG
  let _ := Fintype.ofFinite κ
  have hsmul : a • f = algebraMap B F a • f := (algebraMap_smul F a f).symm
  simp only [sProjWithBasis_def, hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ζ s * (algebraMap B F a *
      (riemannRochSpaceConormBasis hexK hcc hK G bG).repr f i) =
      a • (ζ s * (riemannRochSpaceConormBasis hexK hcc hK G bG).repr f i) := by
    rw [Algebra.smul_def]
    ring
  rw [hmul, map_smul, smul_eq_mul, mul_smul]

/-- Reconstruction of `f ∈ L_l(G)` in `K_l` from its `sProjWithBasis` components. -/
theorem eq_sum_sProjWithBasis (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ : Type*} (bG : Module.Basis κ B (riemannRochSpace G))
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    (f : K_l) =
      ∑ s : Fin l, ν s • algebraMap K K_l (sProjWithBasis hexK hcc hK bG ζ s f : K) := by
  classical
  have _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  have _ : Finite κ := Module.Finite.finite_basis bG
  let _ := Fintype.ofFinite κ
  let bGl := riemannRochSpaceConormBasis hexK hcc hK G bG
  have hf : f = ∑ i : κ, bGl.repr f i • bGl i := by
    conv_lhs => rw [← bGl.linearCombination_repr f, Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  have hf_coe : (f : K_l) = ∑ i : κ, bGl.repr f i • algebraMap K K_l (bG i : K) := by
    conv_lhs => rw [hf]
    simp only [Submodule.coe_sum, Submodule.coe_smul, bGl, riemannRochSpaceConormBasis_apply]
  rw [hf_coe]
  calc
    ∑ i : κ, bGl.repr f i • algebraMap K K_l (bG i : K)
        = ∑ i : κ, (∑ s : Fin l, Algebra.trace B F (ζ s * bGl.repr f i) • ν s) •
            algebraMap K K_l (bG i : K) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hDual.eq_sum_trace_mul (bGl.repr f i)]
    _ = ∑ i : κ, ∑ s : Fin l,
          ν s • algebraMap K K_l
            ((Algebra.trace B F (ζ s * bGl.repr f i) • bG i : riemannRochSpace G) : K) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Submodule.coe_smul, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply B K K_l,
            ← IsScalarTower.algebraMap_apply B F K_l]
          ring
    _ = ∑ s : Fin l, ν s • algebraMap K K_l (sProjWithBasis hexK hcc hK bG ζ s f : K) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [sProjWithBasis_def, bGl, Submodule.coe_sum, map_sum, Finset.smul_sum]

/-- `sProjWithBasis` is independent of the choice of `B`-basis of `L(G)`. -/
theorem sProjWithBasis_eq_of_isTraceDualPair (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ₁ κ₂ : Type*}
    (bG₁ : Module.Basis κ₁ B (riemannRochSpace G))
    (bG₂ : Module.Basis κ₂ B (riemannRochSpace G))
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (s : Fin l) :
    sProjWithBasis hexK hcc hK bG₁ ζ s f = sProjWithBasis hexK hcc hK bG₂ ζ s f := by
  classical
  have _ : FiniteDimensional B (riemannRochSpace G) := finiteDimensional_riemannRochSpace hK G
  have _ : Finite κ₁ := Module.Finite.finite_basis bG₁
  let _ := Fintype.ofFinite κ₁
  let δ : Fin l → riemannRochSpace G :=
    fun j ↦ sProjWithBasis hexK hcc hK bG₁ ζ j f - sProjWithBasis hexK hcc hK bG₂ ζ j f
  have hsum0 : (∑ j : Fin l, ν j • algebraMap K K_l (δ j : K)) = 0 := by
    have h1 := eq_sum_sProjWithBasis hexK hcc hK bG₁ hDual f
    have h2 := eq_sum_sProjWithBasis hexK hcc hK bG₂ hDual f
    simp only [δ, Submodule.coe_sub, map_sub, smul_sub, Finset.sum_sub_distrib, ← h1, ← h2,
      sub_self]
  let bGl₁ := riemannRochSpaceConormBasis hexK hcc hK G bG₁
  have hδ_expand : ∀ j : Fin l, δ j = ∑ i : κ₁, bG₁.repr (δ j) i • bG₁ i := fun j ↦ by
    conv_lhs => rw [← bG₁.linearCombination_repr (δ j), Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  have hzero_sec : (0 : riemannRochSpace (Divisor.conorm F K_l G)) =
      ∑ i : κ₁, (∑ j : Fin l, bG₁.repr (δ j) i • ν j) • bGl₁ i := by
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← hsum0]
    simp only [Submodule.coe_sum, Submodule.coe_smul, bGl₁, riemannRochSpaceConormBasis_apply]
    calc
      ∑ j : Fin l, ν j • algebraMap K K_l (δ j : K)
          = ∑ j : Fin l, ν j • algebraMap K K_l
              ((∑ i : κ₁, bG₁.repr (δ j) i • bG₁ i : riemannRochSpace G) : K) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hδ_expand j]
      _ = ∑ j : Fin l, ∑ i : κ₁,
            (bG₁.repr (δ j) i • ν j) • algebraMap K K_l (bG₁ i : K) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply B K K_l,
              ← IsScalarTower.algebraMap_apply B F K_l]
            ring
      _ = ∑ i : κ₁, (∑ j : Fin l, bG₁.repr (δ j) i • ν j) • algebraMap K K_l (bG₁ i : K) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_smul]
  rw [← sub_eq_zero]
  change δ s = 0
  rw [hδ_expand s]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hrepr := congrArg (fun z ↦ bGl₁.repr z i) hzero_sec
  simp only [map_zero, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_boole, Finsupp.zero_apply] at hrepr
  rw [Finset.sum_eq_single i (fun k _ hki ↦ ite_eq_right hki)
    (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl] at hrepr
  have hcoeff : bG₁.repr (δ s) i = 0 :=
    (Fintype.linearIndependent_iff.mp hDual.linearIndependent_right)
      (fun j ↦ bG₁.repr (δ j) i) hrepr.symm s
  rw [hcoeff, zero_smul]

/-- The canonical basis-independent `s`-projection of `f ∈ L_l(G)` onto `L(G)`. -/
@[expose] noncomputable def sProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) : riemannRochSpace G :=
  sProjWithBasis hexK hcc hK (Module.Basis.ofVectorSpace B (riemannRochSpace G)) ζ s f

theorem sProj_def (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProj hexK hcc hK ζ s f =
      sProjWithBasis hexK hcc hK (Module.Basis.ofVectorSpace B (riemannRochSpace G)) ζ s f :=
  rfl

theorem sProj_eq_sProjWithBasis (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {κ : Type*} (bG : Module.Basis κ B (riemannRochSpace G))
    {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (s : Fin l) :
    sProj hexK hcc hK ζ s f = sProjWithBasis hexK hcc hK bG ζ s f :=
  sProjWithBasis_eq_of_isTraceDualPair hexK hcc hK
    (Module.Basis.ofVectorSpace B (riemannRochSpace G)) bG hDual f s

@[simp, grind =]
theorem sProj_add (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f g : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProj hexK hcc hK ζ s (f + g) = sProj hexK hcc hK ζ s f + sProj hexK hcc hK ζ s g :=
  sProjWithBasis_add hexK hcc hK (Module.Basis.ofVectorSpace B (riemannRochSpace G)) ζ s f g

@[simp, grind =]
theorem sProj_smul (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (a : B) (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProj hexK hcc hK ζ s (a • f) = a • sProj hexK hcc hK ζ s f :=
  sProjWithBasis_smul hexK hcc hK (Module.Basis.ofVectorSpace B (riemannRochSpace G)) ζ s a f

/-- The `s`-projection bundled as a `B`-linear map `L_l(G) →ₗ[B] L(G)`. -/
@[expose] noncomputable def sProjLinearMap (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    (G : Divisor B K) {l : ℕ} (ζ : Fin l → F) (s : Fin l) :
    riemannRochSpace (Divisor.conorm F K_l G) →ₗ[B] riemannRochSpace G where
  toFun := sProj hexK hcc hK ζ s
  map_add' := sProj_add hexK hcc hK ζ s
  map_smul' := sProj_smul hexK hcc hK ζ s

@[simp]
theorem sProjLinearMap_apply (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    (G : Divisor B K) {l : ℕ} (ζ : Fin l → F) (s : Fin l)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    sProjLinearMap hexK hcc hK G ζ s f = sProj hexK hcc hK ζ s f :=
  rfl

/-- Reconstruction of `f ∈ L_l(G)` from `{sProj ... s f : s ∈ Fin l}`. -/
theorem eq_sum_sProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    (f : K_l) =
      ∑ s : Fin l, ν s • algebraMap K K_l (sProj hexK hcc hK ζ s f : K) :=
  eq_sum_sProjWithBasis hexK hcc hK (Module.Basis.ofVectorSpace B (riemannRochSpace G)) hDual f

/-- Pointwise evaluation of `f ∈ L_l(G)` at `liftRationalPlace hK hcc hP` expands in the dual
basis `ν` with coordinates `P.evalAtRational hP (sProj ... s f)`. -/
theorem evalAtRational_eq_sum_sProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    {P : Place B K} (hP : P.degree = 1) (hG : G.coeff P = 0)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    (liftRationalPlace hK hcc hP).evalAtRational
        (degree_liftRationalPlace hK hexK hcc hP)
        ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_conorm_liftRationalPlace hK hcc hP hG) f.2⟩ =
      ∑ s : Fin l,
        algebraMap B F (P.evalAtRational hP
          ⟨(sProj hexK hcc hK ζ s f : K),
            Divisor.mem_integers_of_mem_riemannRochSpace hG
              (sProj hexK hcc hK ζ s f).2⟩) * ν s := by
  let P' := liftRationalPlace hK hcc hP
  have hsum_val : (⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_conorm_liftRationalPlace hK hcc hP hG) f.2⟩ : P'.integers) =
      ∑ s : Fin l, ν s • ⟨algebraMap K K_l (sProj hexK hcc hK ζ s f : K),
        algebraMap_mem_integers_liftRationalPlace hK hcc hP
          (Divisor.mem_integers_of_mem_riemannRochSpace hG (sProj hexK hcc hK ζ s f).2)⟩ := by
    apply Subtype.ext
    have hcoe_sum : ∀ (u : Finset (Fin l)) (g : Fin l → P'.integers),
        ((∑ s ∈ u, g s : P'.integers) : K_l) = ∑ s ∈ u, (g s : K_l) := by
      intro u g
      induction u using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hcoe_sum]
    refine (eq_sum_sProj hexK hcc hK hDual f).trans (Finset.sum_congr rfl fun s _ ↦ ?_)
    simp [Algebra.smul_def]
  rw [hsum_val, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs := evalAtRational_liftRationalPlace_smul hK hexK hcc hP (ν s)
    ⟨(sProj hexK hcc hK ζ s f : K),
      Divisor.mem_integers_of_mem_riemannRochSpace hG (sProj hexK hcc hK ζ s f).2⟩
  dsimp only [P']
  rw [mul_comm (ν s)] at hs
  exact hs

/-- Pointwise trace identity: for any rational place `P` outside `supp G` and `f ∈ L_l(G)`,
`Tr_{F/B}(ζ_s · f(P')) = f_s(P)`. -/
theorem trace_mul_evalAtRational_eq_evalAtRational_sProj (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l : ℕ} {ζ ν : Fin l → F} (hDual : IsTraceDualPair B ζ ν)
    {P : Place B K} (hP : P.degree = 1) (hG : G.coeff P = 0)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (s : Fin l) :
    Algebra.trace B F (ζ s * (liftRationalPlace hK hcc hP).evalAtRational
        (degree_liftRationalPlace hK hexK hcc hP)
        ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace
          (coeff_conorm_liftRationalPlace hK hcc hP hG) f.2⟩) =
      P.evalAtRational hP
        ⟨(sProj hexK hcc hK ζ s f : K),
          Divisor.mem_integers_of_mem_riemannRochSpace hG
            (sProj hexK hcc hK ζ s f).2⟩ := by
  have hev : (liftRationalPlace hK hcc hP).evalAtRational
      (degree_liftRationalPlace hK hexK hcc hP)
      ⟨f.1, Divisor.mem_integers_of_mem_riemannRochSpace
        (coeff_conorm_liftRationalPlace hK hcc hP hG) f.2⟩ =
      ∑ j : Fin l,
        (P.evalAtRational hP
          ⟨(sProj hexK hcc hK ζ j f : K),
            Divisor.mem_integers_of_mem_riemannRochSpace hG
              (sProj hexK hcc hK ζ j f).2⟩) • ν j := by
    have hsum := evalAtRational_eq_sum_sProj hexK hcc hK hDual hP hG f
    refine hsum.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Algebra.smul_def]
  rw [hev, Finset.mul_sum]
  simp only [Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul, hDual.trace_mul_eq,
    mul_boole]
  rw [Finset.sum_eq_single s (fun j _ hjs ↦ ite_eq_right hjs.symm)
    (fun hs ↦ absurd (Finset.mem_univ s) hs), ite_eq_left rfl]

end SProjections

section PoleDivisors

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- Pole divisor `(p)_∞` of an arbitrary function `p : K`, defined as `Divisor.poles hK u` when
`p = (u : K)` is nonzero and `0` when `p = 0`. -/
@[expose] noncomputable def poleDivisor (hK : IsFunctionField B K) (p : K) : Divisor B K := by
  classical
  exact if hp : p = 0 then 0 else Divisor.poles hK (Units.mk0 p hp)

theorem poleDivisor_def (hK : IsFunctionField B K) (p : K) :
    poleDivisor hK p =
      @dite _ (p = 0) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun hp ↦ Divisor.poles hK (Units.mk0 p hp)) :=
  rfl

@[simp]
theorem poleDivisor_zero (hK : IsFunctionField B K) : poleDivisor hK (0 : K) = 0 := by
  rw [poleDivisor_def]
  exact dite_eq_left rfl

@[simp]
theorem poleDivisor_units (hK : IsFunctionField B K) (p : Kˣ) :
    poleDivisor hK (p : K) = Divisor.poles hK p := by
  have hp : (p : K) ≠ 0 := Units.ne_zero p
  rw [poleDivisor_def, dite_eq_right hp, Units.mk0_val]

@[simp]
theorem poleDivisor_nonneg (hK : IsFunctionField B K) (p : K) : 0 ≤ poleDivisor hK p := by
  by_cases hp : p = 0
  · rw [poleDivisor_def, dite_eq_left hp]
  · rw [poleDivisor_def, dite_eq_right hp]
    exact Divisor.poles_nonneg hK _

theorem coeff_poleDivisor (hK : IsFunctionField B K) {p : K} (hp : p ≠ 0) (Q : Place B K) :
    (poleDivisor hK p).coeff Q = max (-Q.ord p) 0 := by
  rw [poleDivisor_def, dite_eq_right hp, Divisor.coeff_poles, Units.val_mk0]

/-- Expansion of `(l - m) • (p)_∞` as a sum over `supp (p)_∞` (as written in Section 2.2). -/
theorem zsmul_poleDivisor_eq_sum_support (hK : IsFunctionField B K) (p : K) (c : ℤ) :
    c • poleDivisor hK p =
      c • ∑ Q ∈ (poleDivisor hK p).support,
        (poleDivisor hK p).coeff Q • WeilDivisor.ofPoint Q := by
  classical
  congr 1
  apply WeilDivisor.ext
  intro Q
  rw [WeilDivisor.coeff, WeilDivisor.coeff, Finsupp.finsetSum_apply]
  by_cases hQ : Q ∈ (poleDivisor hK p).support
  · rw [Finset.sum_eq_single Q]
    · simp only [Finsupp.smul_apply, smul_eq_mul]
      have hself : (WeilDivisor.ofPoint Q) Q = 1 := WeilDivisor.coeff_ofPoint_self Q
      rw [hself, mul_one, WeilDivisor.coeff]
    · intro R _ hRQ
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have hne : (WeilDivisor.ofPoint R) Q = 0 := WeilDivisor.coeff_ofPoint_of_ne hRQ.symm
      rw [hne, mul_zero]
    · intro hQmem
      exact absurd hQ hQmem
  · have hQ0 : (poleDivisor hK p) Q = 0 := Finsupp.notMem_support_iff.mp hQ
    rw [hQ0]
    exact (Finset.sum_eq_zero fun R hR ↦ by
      have hRQ : R ≠ Q := fun h ↦ hQ (h ▸ hR)
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have hne : (WeilDivisor.ofPoint R) Q = 0 := WeilDivisor.coeff_ofPoint_of_ne hRQ.symm
      rw [hne, mul_zero]).symm

/-- For every `p : K` and `k ≤ N`, `p ^ k ∈ L(N • (p)_∞)`. -/
theorem pow_mem_riemannRochSpace_zsmul_poleDivisor_of_le (hK : IsFunctionField B K)
    (p : K) {k N : ℕ} (hk : k ≤ N) :
    p ^ k ∈ riemannRochSpace ((N : ℤ) • poleDivisor hK p) := by
  by_cases hp : p = 0
  · subst hp
    rw [poleDivisor_zero, smul_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [pow_zero]
      exact mem_riemannRochSpace_iff.mpr fun Q ↦ by simp
    · rw [zero_pow hkpos.ne']
      exact zero_mem _
  · rw [poleDivisor_def, dite_eq_right hp]
    simpa using pow_mem_riemannRochSpace_zsmul_poles_of_le hK (Units.mk0 p hp)
      (Int.ofNat_le.mpr hk)

end PoleDivisors

section VirtualProjections

variable {B K F K_l : Type*} [Field B] [Field K] [Field F] [Field K_l]
  [Algebra B K] [Algebra B F] [Algebra F K_l] [Algebra B K_l] [Algebra K K_l]
  [IsScalarTower B F K_l] [IsScalarTower B K K_l] [Algebra.IsSeparable B F]
  [Algebra.IsIntegral K K_l]
  [∀ P : Place B K, Finite {P' : Place F K_l // P'.restrict B K = P}]

/-- The `t`-virtual projection rational function `T_t(f) ∈ K` associated to `f ∈ L_l(G)`:
`T_t(f) = f_{l - m + t} p_t^{l - m} + ∑_{s = 0}^{l - m - 1} f_s p_t^s` (in `0`-indexed `Fin`). -/
@[expose] noncomputable def virtualProjFun (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) : K :=
  (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m) +
    ∑ s : Fin (l - m), (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K) * p t ^ s.1

theorem virtualProjFun_def (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjFun hexK hcc hK hm ζ p t f =
      (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m) +
        ∑ s : Fin (l - m), (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K) * p t ^ s.1 :=
  rfl

@[simp, grind =]
theorem virtualProjFun_add (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f g : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjFun hexK hcc hK hm ζ p t (f + g) =
      virtualProjFun hexK hcc hK hm ζ p t f + virtualProjFun hexK hcc hK hm ζ p t g := by
  simp only [virtualProjFun_def, sProj_add, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp, grind =]
theorem virtualProjFun_smul (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (a : B) (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjFun hexK hcc hK hm ζ p t (a • f) =
      a • virtualProjFun hexK hcc hK hm ζ p t f := by
  simp only [virtualProjFun_def, sProj_smul, Submodule.coe_smul, Algebra.smul_def, mul_assoc,
    ← Finset.mul_sum, ← mul_add]

/-- The ambient divisor `G + (l - m)(p_t)_∞` containing every `t`-virtual projection `T_t(f)`
for `f ∈ L_l(G)`. -/
@[expose] noncomputable def virtualProjDivisor (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : K) : Divisor B K :=
  G + ((l - m : ℕ) : ℤ) • poleDivisor hK p

theorem virtualProjDivisor_def (hK : IsFunctionField B K)
    (G : Divisor B K) (l m : ℕ) (p : K) :
    virtualProjDivisor hK G l m p = G + ((l - m : ℕ) : ℤ) • poleDivisor hK p :=
  rfl

/-- General membership criterion: if every `f_j * p_t^k` (`k ≤ l - m`) belongs to `L(H)`, then
`T_t(f) ∈ L(H)`. -/
theorem virtualProjFun_mem_riemannRochSpace_of_forall_mem (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G H : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    (htop : (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m) ∈
      riemannRochSpace H)
    (hsum : ∀ s : Fin (l - m),
      (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K) * p t ^ s.1 ∈ riemannRochSpace H) :
    virtualProjFun hexK hcc hK hm ζ p t f ∈ riemannRochSpace H := by
  rw [virtualProjFun_def]
  exact add_mem htop (Submodule.sum_mem _ fun s _ ↦ hsum s)

/-- `T_t(f)` belongs to `L(G + (l - m)(p_t)_∞)` for every `f ∈ L_l(G)` (repaired pole-divisor bound
from Equation `\label{E:vP}` and Proposition `\label{P:subcode}`). -/
theorem virtualProjFun_mem_riemannRochSpace (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    virtualProjFun hexK hcc hK hm ζ p t f ∈
      riemannRochSpace (virtualProjDivisor hK G l m (p t)) := by
  rw [virtualProjDivisor_def]
  refine virtualProjFun_mem_riemannRochSpace_of_forall_mem hexK hcc hK hm ζ p t f ?_ ?_
  · exact mul_mem_riemannRochSpace_add
      (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2
      (pow_mem_riemannRochSpace_zsmul_poleDivisor_of_le hK (p t) le_rfl)
  · intro s
    exact mul_mem_riemannRochSpace_add
      (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f).2
      (pow_mem_riemannRochSpace_zsmul_poleDivisor_of_le hK (p t) (Nat.le_of_lt s.isLt))

/-- The `t`-virtual projection bundled as a `B`-linear map `L_l(G) →ₗ[B] L(G + (l - m)(p_t)_∞)`. -/
@[expose] noncomputable def virtualProjLinearMap (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    (G : Divisor B K) {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m) :
    riemannRochSpace (Divisor.conorm F K_l G) →ₗ[B]
      riemannRochSpace (virtualProjDivisor hK G l m (p t)) where
  toFun f := ⟨virtualProjFun hexK hcc hK hm ζ p t f,
    virtualProjFun_mem_riemannRochSpace hexK hcc hK hm ζ p t f⟩
  map_add' f g := Subtype.ext (virtualProjFun_add hexK hcc hK hm ζ p t f g)
  map_smul' a f := Subtype.ext (virtualProjFun_smul hexK hcc hK hm ζ p t a f)

@[simp]
theorem coe_virtualProjLinearMap (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    (G : Divisor B K) {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) :
    (virtualProjLinearMap hexK hcc hK G hm ζ p t f : K) =
      virtualProjFun hexK hcc hK hm ζ p t f :=
  rfl

/-- Every `T_t(f)` is regular at every place `Q` where both `G` vanishes and `p_t` has no pole. -/
theorem virtualProjFun_mem_integers (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    {Q : Place B K} (hG : G.coeff Q = 0) (hpQ : p t ∈ Q.integers) :
    virtualProjFun hexK hcc hK hm ζ p t f ∈ Q.integers := by
  have hp_pole : (poleDivisor hK (p t)).coeff Q = 0 := by
    by_cases hpt0 : p t = 0
    · simp [hpt0]
    · rw [coeff_poleDivisor hK hpt0, max_eq_right_iff, neg_nonpos]
      exact (Q.mem_integers_iff_ord_nonneg).mp hpQ
  have hdiv : (virtualProjDivisor hK G l m (p t)).coeff Q = 0 := by
    rw [virtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, hG, hp_pole,
      mul_zero, add_zero]
  exact Divisor.mem_integers_of_mem_riemannRochSpace hdiv
    (virtualProjFun_mem_riemannRochSpace hexK hcc hK hm ζ p t f)

/-- Evaluation formula for `virtualProjFun`: at any rational place `P` outside `supp G` where `p_t`
is regular, `(T_t(f))(P) = f_{l - m + t}(P) p_t(P)^{l - m} + ∑_{s < l - m} f_s(P) p_t(P)^s`. -/
theorem evalAtRational_virtualProjFun (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    {P : Place B K} (hP : P.degree = 1) (hG : G.coeff P = 0) (hpP : p t ∈ P.integers) :
    P.evalAtRational hP ⟨virtualProjFun hexK hcc hK hm ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t f hG hpP⟩ =
      P.evalAtRational hP ⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K),
          Divisor.mem_integers_of_mem_riemannRochSpace hG
            (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2⟩ *
        (P.evalAtRational hP ⟨p t, hpP⟩) ^ (l - m) +
      ∑ s : Fin (l - m),
        P.evalAtRational hP ⟨(sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K),
          Divisor.mem_integers_of_mem_riemannRochSpace hG
            (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f).2⟩ *
        (P.evalAtRational hP ⟨p t, hpP⟩) ^ s.1 := by
  let ptInt : P.integers := ⟨p t, hpP⟩
  have htop : (⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m),
      mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
        (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2) (pow_mem hpP _)⟩ :
      P.integers) =
      ⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2⟩ * ptInt ^ (l - m) := rfl
  have hterm : ∀ s : Fin (l - m),
      (⟨(sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K) * p t ^ s.1,
        mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f).2) (pow_mem hpP _)⟩ :
        P.integers) =
      ⟨(sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f).2⟩ * ptInt ^ s.1 := fun s ↦ rfl
  have hsplit : (⟨virtualProjFun hexK hcc hK hm ζ p t f,
      virtualProjFun_mem_integers hexK hcc hK hm ζ p t f hG hpP⟩ : P.integers) =
      ⟨(sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f : K) * p t ^ (l - m),
        mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨l - m + t.1, by omega⟩ f).2) (pow_mem hpP _)⟩ +
      ∑ s : Fin (l - m),
        ⟨(sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f : K) * p t ^ s.1,
          mul_mem (Divisor.mem_integers_of_mem_riemannRochSpace hG
            (sProj hexK hcc hK ζ ⟨s.1, by omega⟩ f).2) (pow_mem hpP _)⟩ := by
    apply Subtype.ext
    simp [virtualProjFun_def]
  rw [hsplit, map_add, htop, map_mul, map_pow]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hterm s, map_mul, map_pow]

/-- If `m < l` and `p_t(P) = 0`, then `(T_t(f))(P) = f_0(P)`. -/
theorem evalAtRational_virtualProjFun_of_eval_eq_zero (hexK : IsIntegrallyClosedIn B K)
    (hcc : constantCompositum K F K_l = ⊤) (hK : IsFunctionField B K)
    {G : Divisor B K} {l m : ℕ} (hm : m < l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (f : riemannRochSpace (Divisor.conorm F K_l G))
    {P : Place B K} (hP : P.degree = 1) (hG : G.coeff P = 0) (hpP : p t ∈ P.integers)
    (hp0 : P.evalAtRational hP ⟨p t, hpP⟩ = 0) :
    P.evalAtRational hP ⟨virtualProjFun hexK hcc hK hm.le ζ p t f,
        virtualProjFun_mem_integers hexK hcc hK hm.le ζ p t f hG hpP⟩ =
      P.evalAtRational hP ⟨(sProj hexK hcc hK ζ ⟨0, by omega⟩ f : K),
        Divisor.mem_integers_of_mem_riemannRochSpace hG
          (sProj hexK hcc hK ζ ⟨0, by omega⟩ f).2⟩ := by
  rw [evalAtRational_virtualProjFun hexK hcc hK hm.le ζ p t f hP hG hpP, hp0]
  have hpos : l - m ≠ 0 := by omega
  rw [zero_pow hpos, mul_zero, zero_add]
  let s0 : Fin (l - m) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single s0]
  · simp [s0]
  · intro s _ hs0
    have hsne : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h)
    rw [zero_pow hsne, mul_zero]
  · intro hs0mem
    exact absurd (Finset.mem_univ s0) hs0mem

/-- The `t`-virtual projection `B`-linear evaluation map `L_l(G) →ₗ[B] (ι → B)` for a family of
rational places `P : ι → Place B K` where `p_t` has no poles. -/
@[expose] noncomputable def virtualProjEvalLinearMap {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers) :
    riemannRochSpace (Divisor.conorm F K_l G) →ₗ[B] (ι → B) where
  toFun f j := (P j).evalAtRational (hP j)
    ⟨virtualProjFun hexK hcc hK hm ζ p t f,
      virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG j) (hpP j)⟩
  map_add' f g := funext fun j ↦ by
    have hadd : (⟨virtualProjFun hexK hcc hK hm ζ p t (f + g),
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t (f + g) (hG j) (hpP j)⟩ :
        (P j).integers) =
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG j) (hpP j)⟩ +
        ⟨virtualProjFun hexK hcc hK hm ζ p t g,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t g (hG j) (hpP j)⟩ :=
      Subtype.ext (virtualProjFun_add hexK hcc hK hm ζ p t f g)
    rw [Pi.add_apply, hadd, map_add]
  map_smul' a f := funext fun j ↦ by
    have hsmul : (⟨virtualProjFun hexK hcc hK hm ζ p t (a • f),
        virtualProjFun_mem_integers hexK hcc hK hm ζ p t (a • f) (hG j) (hpP j)⟩ :
        (P j).integers) =
        a • ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG j) (hpP j)⟩ :=
      Subtype.ext (by simp [Algebra.smul_def, virtualProjFun_smul])
    rw [RingHom.id_apply, Pi.smul_apply, hsmul, AlgHom.map_smul_of_tower]

@[simp, grind =]
theorem virtualProjEvalLinearMap_apply {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers)
    (f : riemannRochSpace (Divisor.conorm F K_l G)) (j : ι) :
    virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t hpP f j =
      (P j).evalAtRational (hP j)
        ⟨virtualProjFun hexK hcc hK hm ζ p t f,
          virtualProjFun_mem_integers hexK hcc hK hm ζ p t f (hG j) (hpP j)⟩ :=
  rfl

/-- The `t`-virtual projection code `VP_t(G, D)` as a `B`-linear code in `ι → B`. -/
@[expose] noncomputable def virtualProjection {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers) : LinearCode B ι :=
  LinearMap.range (virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t hpP)

theorem virtualProjection_def {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers) :
    virtualProjection hexK hcc hK hP hG hm ζ p t hpP =
      LinearMap.range (virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t hpP) :=
  rfl

@[simp, grind =]
theorem mem_virtualProjection_iff {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers) {c : ι → B} :
    c ∈ virtualProjection hexK hcc hK hP hG hm ζ p t hpP ↔
      ∃ f : riemannRochSpace (Divisor.conorm F K_l G),
        virtualProjEvalLinearMap hexK hcc hK hP hG hm ζ p t hpP f = c :=
  LinearMap.mem_range

/-- If `T_t(f) ∈ L(H)` for every `f ∈ L_l(G)` and `H` avoids `{P_j}`, then
`VP_t(G, D) ⊆ C(D, H)`. -/
theorem virtualProjection_le_goppaEvalCode_of_forall_mem {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G H : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0) (hH : ∀ j, H.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers)
    (hmem : ∀ f : riemannRochSpace (Divisor.conorm F K_l G),
      virtualProjFun hexK hcc hK hm ζ p t f ∈ riemannRochSpace H) :
    virtualProjection hexK hcc hK hP hG hm ζ p t hpP ≤ Divisor.goppaEvalCode hP hH := by
  rintro c ⟨f, rfl⟩
  rw [Divisor.mem_goppaEvalCode_iff]
  refine ⟨⟨virtualProjFun hexK hcc hK hm ζ p t f, hmem f⟩, funext fun j ↦ ?_⟩
  rw [Divisor.goppaEvalLinearMap_apply, virtualProjEvalLinearMap_apply]

/-- Every `t`-virtual projection `VP_t(G, D)` is a subcode of the base-field algebraic geometry
code `C(D, G + (l - m)(p_t)_∞)` (repaired Proposition `\label{P:subcode}`). -/
theorem virtualProjection_le_goppaEvalCode {ι : Type*}
    (hexK : IsIntegrallyClosedIn B K) (hcc : constantCompositum K F K_l = ⊤)
    (hK : IsFunctionField B K) {P : ι → Place B K} (hP : ∀ j, (P j).degree = 1)
    {G : Divisor B K} (hG : ∀ j, G.coeff (P j) = 0)
    {l m : ℕ} (hm : m ≤ l) (ζ : Fin l → F) (p : Fin m → K) (t : Fin m)
    (hpP : ∀ j, p t ∈ (P j).integers) :
    virtualProjection hexK hcc hK hP hG hm ζ p t hpP ≤
      Divisor.goppaEvalCode (G := virtualProjDivisor hK G l m (p t)) hP (fun j ↦ by
        have hp_pole : (poleDivisor hK (p t)).coeff (P j) = 0 := by
          by_cases hpt0 : p t = 0
          · simp [hpt0]
          · rw [coeff_poleDivisor hK hpt0, max_eq_right_iff, neg_nonpos]
            exact ((P j).mem_integers_iff_ord_nonneg).mp (hpP j)
        rw [virtualProjDivisor_def, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, hG j,
          hp_pole, mul_zero, add_zero]) :=
  virtualProjection_le_goppaEvalCode_of_forall_mem hexK hcc hK hP hG _ hm ζ p t hpP
    (virtualProjFun_mem_riemannRochSpace hexK hcc hK hm ζ p t)

end VirtualProjections

end Papers.arxiv_2404_07201
