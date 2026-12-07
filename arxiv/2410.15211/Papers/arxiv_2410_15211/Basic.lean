module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Vector Fourier analysis on
   compact groups and Assiamoua spaces", arXiv:2410.15211 (v2), https://arxiv.org/abs/2410.15211v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Representation Theory of Compact Groups, Assiamoua's Formula, and Assiamoua Spaces

This module formalizes under standard Lean axioms the foundational representation-theoretic
concepts on compact topological groups together with bounded sesquilinear maps, Assiamoua's
vector-valued Fourier transform formula, and the Banach spaces $\mathscr{S}_p(\widehat{G}, A)$
($1 \le p \le \infty$) and $\mathscr{S}_0(\widehat{G}, A)$ studied by Yaogan Mensah.

## Main declarations

* `Papers.arxiv_2410_15211.IsStronglyContinuousUnitary`,
  `Papers.arxiv_2410_15211.IsInvariantSubspace`,
  `Papers.arxiv_2410_15211.IsTopologicallyIrreducible`: strongly continuous unitary
  representations, invariant subspaces, and topologically irreducible representations on arbitrary
  complex Hilbert spaces.
* `Papers.arxiv_2410_15211.finiteDimensional_of_isTopologicallyIrreducible`,
  `Papers.arxiv_2410_15211.isIrreducible_of_isTopologicallyIrreducible`: every strongly
  continuous topologically irreducible unitary representation of a compact group on a complex
  Hilbert space is finite-dimensional and algebraically irreducible.
* `Papers.arxiv_2410_15211.AreUnitarilyEquivalent`,
  `Papers.arxiv_2410_15211.UnitaryDual`,
  `Papers.arxiv_2410_15211.existsUnique_unitaryDual_of_isTopologicallyIrreducible`: unitary
  equivalence of continuous representations, the unitary dual $\widehat{G}$ with canonical
  model spaces `repSpace σ`, dimensions `repDimNat σ`, representations `repHom σ`, and orthonormal
  bases `repBasis σ`, and unique classification of topologically irreducible unitary
  representations.
* `Papers.arxiv_2410_15211.SesqMap`,
  `Papers.arxiv_2410_15211.norm_sesqMap_eq_sSup`,
  `Papers.arxiv_2410_15211.algSesqEquivSesqMap`,
  `Papers.arxiv_2410_15211.sesqMapOfMatrix`: bounded sesquilinear maps
  $\mathscr{S}(H \times H, A)$ (linear in the first variable and conjugate-linear in the second),
  unit-ball supremum norm identity, equivalence with algebraic sesquilinear maps in finite
  dimensions, and matrix-entry parameterization.
* `Papers.arxiv_2410_15211.vectorFourier`,
  `Papers.arxiv_2410_15211.vectorFourier_apply`,
  `Papers.arxiv_2410_15211.norm_vectorFourier_le`: Assiamoua's vector-valued Fourier transform
  $\widehat{f}(\sigma)(\xi, \eta) = \int_G \langle \sigma(x)^* \xi, \eta \rangle_{H_\sigma}
  f(x)\,dx$ and its $L^1$ operator-norm bound.
* `Papers.arxiv_2410_15211.MemAssiamoua`,
  `Papers.arxiv_2410_15211.AssiamouaSpace`,
  `Papers.arxiv_2410_15211.assiamouaEquivLp`,
  `Papers.arxiv_2410_15211.assiamouaInftyEquivLp`,
  `Papers.arxiv_2410_15211.assiamouaZeroSubmodule`,
  `Papers.arxiv_2410_15211.AssiamouaZeroSpace`: the Assiamoua spaces
  $\mathscr{S}_p(\widehat{G}, A)$ ($1 \le p \le \infty$) and $\mathscr{S}_0(\widehat{G}, A)$, their
  linear isometric identifications with $\ell^p$ spaces, exact norm formulas, closedness of
  $\mathscr{S}_0(\widehat{G}, A)$ in $\mathscr{S}_\infty(\widehat{G}, A)$, and completeness.

## Source correspondence

* Section 2 (lines 55–72): `IsStronglyContinuousUnitary`, `IsInvariantSubspace`,
  `IsTopologicallyIrreducible`, `finiteDimensional_of_isTopologicallyIrreducible`,
  `isIrreducible_of_isTopologicallyIrreducible`, `AreUnitarilyEquivalent`, `UnitaryDual`,
  `repDimNat`, `repSpace`, `repHom`, `repBasis`,
  `existsUnique_unitaryDual_of_isTopologicallyIrreducible`.
* Section 4, Equation (1) and Definition 4.1 (lines 114–145): `SesqMap`, `norm_sesqMap_eq_sSup`,
  `algSesqEquivSesqMap`, `sesqMapOfMatrix`, `vectorFourier`, `vectorFourier_apply`,
  `AssiamouaAmbient`, `MemAssiamoua`, `AssiamouaSpace`, `assiamouaEquivLp`,
  `assiamouaInftyEquivLp`, `norm_assiamouaSpace_of_ne_top`, `norm_assiamouaSpace_top`,
  `assiamouaZeroSubmodule`, `isClosed_assiamouaZeroSubmodule`, `AssiamouaZeroSpace`.
* Section 6, Theorem 6.1 (lines 202–205): Banach space instances `NormedAddCommGroup`,
  `NormedSpace ℂ`, and `CompleteSpace` on `AssiamouaSpace G A p`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2410_15211

/-! ### Unitary representations, irreducibility, and finite-dimensionality -/

section RepresentationTheory

variable {G H H₁ H₂ H₃ : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- A continuous representation `σ` of `G` on a complex inner-product space `H` is a strongly
continuous unitary representation when every operator `σ x` preserves the inner product and every
orbit map `x ↦ σ x ξ` is continuous. -/
def IsStronglyContinuousUnitary (σ : ContRepresentation ℂ G H) : Prop :=
  σ.IsUnitary ∧ ∀ ξ : H, Continuous fun x ↦ σ x ξ

/-- Unfolding identity for `IsStronglyContinuousUnitary`. -/
lemma isStronglyContinuousUnitary_def (σ : ContRepresentation ℂ G H) :
    IsStronglyContinuousUnitary σ = (σ.IsUnitary ∧ ∀ ξ : H, Continuous fun x ↦ σ x ξ) := by
  rw [IsStronglyContinuousUnitary]

/-- Characterization of `IsStronglyContinuousUnitary`. -/
@[simp, grind =]
lemma isStronglyContinuousUnitary_iff (σ : ContRepresentation ℂ G H) :
    IsStronglyContinuousUnitary σ ↔ σ.IsUnitary ∧ ∀ ξ : H, Continuous fun x ↦ σ x ξ := by
  rw [IsStronglyContinuousUnitary]

omit [TopologicalSpace G] in
/-- A `ℂ`-linear subspace `M` of `H` is invariant under `σ` if `σ x ξ ∈ M` for all `x : G` and
`ξ ∈ M`. -/
def IsInvariantSubspace (σ : ContRepresentation ℂ G H) (M : Submodule ℂ H) : Prop :=
  ∀ x : G, ∀ ξ ∈ M, σ x ξ ∈ M

omit [TopologicalSpace G] in
/-- Unfolding identity for `IsInvariantSubspace`. -/
lemma isInvariantSubspace_def (σ : ContRepresentation ℂ G H) (M : Submodule ℂ H) :
    IsInvariantSubspace σ M = ∀ x : G, ∀ ξ ∈ M, σ x ξ ∈ M := by
  rw [IsInvariantSubspace]

omit [TopologicalSpace G] in
/-- Characterization of `IsInvariantSubspace`. -/
@[simp, grind =]
lemma isInvariantSubspace_iff (σ : ContRepresentation ℂ G H) (M : Submodule ℂ H) :
    IsInvariantSubspace σ M ↔ ∀ x : G, ∀ ξ ∈ M, σ x ξ ∈ M := by
  rw [IsInvariantSubspace]

omit [TopologicalSpace G] in
/-- A representation `σ` on `H` is topologically irreducible when `H` is nontrivial and the only
closed `σ`-invariant subspaces of `H` are `⊥` and `⊤`. -/
def IsTopologicallyIrreducible (σ : ContRepresentation ℂ G H) : Prop :=
  Nontrivial H ∧ ∀ M : Submodule ℂ H, IsClosed (M : Set H) → IsInvariantSubspace σ M →
    M = ⊥ ∨ M = ⊤

omit [TopologicalSpace G] in
/-- Unfolding identity for `IsTopologicallyIrreducible`. -/
lemma isTopologicallyIrreducible_def (σ : ContRepresentation ℂ G H) :
    IsTopologicallyIrreducible σ =
      (Nontrivial H ∧ ∀ M : Submodule ℂ H, IsClosed (M : Set H) → IsInvariantSubspace σ M →
        M = ⊥ ∨ M = ⊤) := by
  rw [IsTopologicallyIrreducible]

omit [TopologicalSpace G] in
/-- Characterization of `IsTopologicallyIrreducible`. -/
@[simp, grind =]
lemma isTopologicallyIrreducible_iff (σ : ContRepresentation ℂ G H) :
    IsTopologicallyIrreducible σ ↔
      Nontrivial H ∧ ∀ M : Submodule ℂ H, IsClosed (M : Set H) → IsInvariantSubspace σ M →
        M = ⊥ ∨ M = ⊤ := by
  rw [IsTopologicallyIrreducible]

omit [TopologicalSpace G] in
/-- Every algebraically irreducible representation is topologically irreducible. -/
theorem isTopologicallyIrreducible_of_isIrreducible {σ : ContRepresentation ℂ G H}
    (h : σ.toRepresentation.IsIrreducible) : IsTopologicallyIrreducible σ := by
  have _ : Nontrivial H := h.nontrivial
  rw [isTopologicallyIrreducible_iff]
  refine ⟨inferInstance, fun M _ hinv ↦ ?_⟩
  let W : Subrepresentation σ.toRepresentation :=
    { toSubmodule := M, apply_mem_toSubmodule := fun g {_} hv ↦ hinv g _ hv }
  have _ : σ.toRepresentation.IsIrreducible := h
  refine (eq_bot_or_eq_top W).imp (fun hbot ↦ ?_) fun htop ↦ ?_
  · simpa [W] using congrArg Subrepresentation.toSubmodule hbot
  · simpa [W] using congrArg Subrepresentation.toSubmodule htop

/-- Every strongly continuous topologically irreducible unitary representation of a compact group
on a complex Hilbert space is finite-dimensional. -/
theorem finiteDimensional_of_isTopologicallyIrreducible
    [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace H] {σ : ContRepresentation ℂ G H}
    (hunit : IsStronglyContinuousUnitary σ) (hirr : IsTopologicallyIrreducible σ) :
    FiniteDimensional ℂ H := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Nontrivial H := hirr.1
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : H)
  let c : C(G, ℂ) := ⟨fun x ↦ ⟪σ x ξ₀, ξ₀⟫_ℂ, (hunit.2 ξ₀).inner continuous_const⟩
  have hc1 : c 1 ≠ 0 := by change ⟪σ 1 ξ₀, ξ₀⟫_ℂ ≠ 0; simp [hξ₀]
  let cLp : Lp ℂ 2 (TauCeti.haarProb G) := ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ c
  have hcLp : cLp ≠ 0 := by
    intro h0
    have hae : (c : G → ℂ) =ᵐ[TauCeti.haarProb G] (0 : C(G, ℂ)) :=
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) c).symm.trans
        (by rw [show ContinuousMap.toLp 2 (TauCeti.haarProb G) ℂ c = 0 from h0]
            exact Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G))
    exact hc1 (congrFun ((c.continuous.ae_eq_iff_eq (μ := TauCeti.haarProb G)
      (0 : C(G, ℂ)).continuous).mp hae) 1)
  obtain ⟨⟨i, b, a⟩, hidx⟩ :
      ∃ idx : Σ i : TauCeti.IrrepClass ℂ G,
        Fin (TauCeti.IrrepClass.model i).dim × Fin (TauCeti.IrrepClass.model i).dim,
        (TauCeti.stdPeterWeylBasis ℂ G).repr cLp idx ≠ 0 := by
    by_contra! H
    exact hcLp ((TauCeti.stdPeterWeylBasis ℂ G).repr.injective (by ext idx; simp [H idx]))
  let m := TauCeti.IrrepClass.model i
  have hint : ∀ w : EuclideanSpace ℂ (Fin m.dim),
      Integrable (fun x : G ↦ ⟪m.basis a, m.rep x w⟫_ℂ • (σ x⁻¹ ξ₀)) (TauCeti.haarProb G) :=
    fun w ↦ ((continuous_const.inner (m.continuous_rep.clm_apply continuous_const)).smul
      ((hunit.2 ξ₀).comp continuous_inv)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Φ : EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] H :=
    { toFun w := ∫ x : G, ⟪m.basis a, m.rep x w⟫_ℂ • (σ x⁻¹ ξ₀) ∂TauCeti.haarProb G
      map_add' w₁ w₂ := by
        simp_rw [map_add, inner_add_right, add_smul]; exact integral_add (hint w₁) (hint w₂)
      map_smul' r w := by
        simp_rw [map_smul, inner_smul_right, mul_smul, RingHom.id_apply]; exact integral_smul r _ }
  have hequiv : ∀ (g : G) (w : EuclideanSpace ℂ (Fin m.dim)), Φ (m.rep g w) = σ g (Φ w) := by
    intro g w
    change (∫ x : G, ⟪m.basis a, m.rep x (m.rep g w)⟫_ℂ • (σ x⁻¹ ξ₀) ∂TauCeti.haarProb G) =
      σ g (∫ x : G, ⟪m.basis a, m.rep x w⟫_ℂ • (σ x⁻¹ ξ₀) ∂TauCeti.haarProb G)
    rw [← (σ g).integral_comp_comm (hint w)]
    have hstep : (fun x : G ↦ ⟪m.basis a, m.rep x (m.rep g w)⟫_ℂ • (σ x⁻¹ ξ₀)) =
        fun x : G ↦ (σ g) (⟪m.basis a, m.rep (x * g) w⟫_ℂ • (σ (x * g)⁻¹ ξ₀)) := by
      ext x
      rw [map_smul]
      have hmul : m.rep (x * g) w = m.rep x (m.rep g w) := by
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hinv : σ g (σ (x * g)⁻¹ ξ₀) = σ x⁻¹ ξ₀ := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
          mul_inv_rev, mul_inv_cancel_left]
      rw [hmul, hinv]
    rw [hstep]
    exact integral_mul_right_eq_self
      (fun y : G ↦ (σ g) (⟪m.basis a, m.rep y w⟫_ℂ • (σ y⁻¹ ξ₀))) g
  have hinner_ne : ⟪ξ₀, Φ (m.basis b)⟫_ℂ ≠ 0 := by
    have hcomm := (innerSL ℂ ξ₀).integral_comp_comm (hint (m.basis b))
    dsimp only [innerSL_apply_apply] at hcomm
    have hval : ⟪ξ₀, Φ (m.basis b)⟫_ℂ =
        ∫ x : G, ⟪m.basis a, m.rep x (m.basis b)⟫_ℂ * ⟪ξ₀, σ x⁻¹ ξ₀⟫_ℂ ∂TauCeti.haarProb G := by
      change ⟪ξ₀, ∫ x : G, ⟪m.basis a, m.rep x (m.basis b)⟫_ℂ • (σ x⁻¹ ξ₀)
        ∂TauCeti.haarProb G⟫_ℂ = _
      rw [← hcomm]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_smul_right _ _ _)
    have hcoord : (TauCeti.stdPeterWeylBasis ℂ G).repr cLp ⟨i, b, a⟩ =
        (Real.sqrt m.dim : ℂ) * ⟪ξ₀, Φ (m.basis b)⟫_ℂ := by
      rw [HilbertBasis.repr_apply_apply, TauCeti.coe_stdPeterWeylBasis, L2.inner_def, hval,
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.coeFn_peterWeylFamily TauCeti.IrrepClass.model ⟨i, b, a⟩,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) c] with x hpw hc_ae
      rw [RCLike.inner_apply, hpw, hc_ae, map_mul, RCLike.conj_ofReal, inner_conj_symm]
      change ⟪σ x ξ₀, ξ₀⟫_ℂ * ((Real.sqrt m.dim : ℂ) * ⟪m.basis a, m.rep x (m.basis b)⟫_ℂ) =
        (Real.sqrt m.dim : ℂ) * (⟪m.basis a, m.rep x (m.basis b)⟫_ℂ * ⟪ξ₀, σ x⁻¹ ξ₀⟫_ℂ)
      rw [hunit.1.inner_map_left x ξ₀ ξ₀]
      ring
    intro hzero; rw [hzero, mul_zero] at hcoord; exact hidx hcoord
  have hrange_ne_bot : LinearMap.range Φ ≠ ⊥ := by
    intro hbot
    have hmem : Φ (m.basis b) ∈ LinearMap.range Φ := ⟨m.basis b, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hinner_ne (by rw [hmem, inner_zero_right])
  have hclosed : IsClosed ((LinearMap.range Φ : Submodule ℂ H) : Set H) :=
    Submodule.isClosed_of_finiteDimensional (LinearMap.range Φ)
  have hinv : IsInvariantSubspace σ (LinearMap.range Φ) := by
    rintro g _ ⟨w, rfl⟩; exact ⟨m.rep g w, hequiv g w⟩
  have htop : LinearMap.range Φ = ⊤ :=
    (hirr.2 (LinearMap.range Φ) hclosed hinv).resolve_left hrange_ne_bot
  exact Module.Finite.of_surjective Φ (LinearMap.range_eq_top.mp htop)

/-- Every strongly continuous topologically irreducible unitary representation of a compact group
on a complex Hilbert space is algebraically irreducible. -/
theorem isIrreducible_of_isTopologicallyIrreducible
    [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace H] {σ : ContRepresentation ℂ G H}
    (hunit : IsStronglyContinuousUnitary σ) (hirr : IsTopologicallyIrreducible σ) :
    σ.toRepresentation.IsIrreducible := by
  have _ : FiniteDimensional ℂ H := finiteDimensional_of_isTopologicallyIrreducible hunit hirr
  have _ : Nontrivial H := hirr.1
  refine ⟨fun W ↦ ?_⟩
  have hclosed : IsClosed (W.toSubmodule : Set H) :=
    Submodule.isClosed_of_finiteDimensional W.toSubmodule
  have hinv : IsInvariantSubspace σ W.toSubmodule := fun g _ hv ↦ W.apply_mem_toSubmodule g hv
  refine (hirr.2 W.toSubmodule hclosed hinv).imp (fun hbot ↦ ?_) fun htop ↦ ?_
  · exact Subrepresentation.toSubmodule_injective
      (hbot.trans Subrepresentation.toSubmodule_bot.symm)
  · exact Subrepresentation.toSubmodule_injective
      (htop.trans Subrepresentation.toSubmodule_top.symm)

/-! ### Unitary equivalence and the unitary dual -/

omit [TopologicalSpace G] in
/-- Two continuous representations `σ₁` and `σ₂` of `G` on complex inner-product spaces `H₁` and
`H₂` are unitarily equivalent if there exists a `ℂ`-linear isometric equivalence `S : H₁ ≃ₗᵢ[ℂ] H₂`
intertwining `σ₁ x` and `σ₂ x` for every `x : G`. -/
def AreUnitarilyEquivalent (σ₁ : ContRepresentation ℂ G H₁)
    (σ₂ : ContRepresentation ℂ G H₂) : Prop :=
  ∃ S : H₁ ≃ₗᵢ[ℂ] H₂, ∀ x : G,
    (σ₂ x).comp S.toLinearIsometry.toContinuousLinearMap =
      S.toLinearIsometry.toContinuousLinearMap.comp (σ₁ x)

omit [TopologicalSpace G] in
/-- Unfolding identity for `AreUnitarilyEquivalent`. -/
lemma areUnitarilyEquivalent_def (σ₁ : ContRepresentation ℂ G H₁)
    (σ₂ : ContRepresentation ℂ G H₂) :
    AreUnitarilyEquivalent σ₁ σ₂ =
      ∃ S : H₁ ≃ₗᵢ[ℂ] H₂, ∀ x : G,
        (σ₂ x).comp S.toLinearIsometry.toContinuousLinearMap =
          S.toLinearIsometry.toContinuousLinearMap.comp (σ₁ x) := by
  rw [AreUnitarilyEquivalent]

omit [TopologicalSpace G] in
/-- Characterization of `AreUnitarilyEquivalent`. -/
@[simp, grind =]
lemma areUnitarilyEquivalent_iff (σ₁ : ContRepresentation ℂ G H₁)
    (σ₂ : ContRepresentation ℂ G H₂) :
    AreUnitarilyEquivalent σ₁ σ₂ ↔
      ∃ S : H₁ ≃ₗᵢ[ℂ] H₂, ∀ x : G,
        (σ₂ x).comp S.toLinearIsometry.toContinuousLinearMap =
          S.toLinearIsometry.toContinuousLinearMap.comp (σ₁ x) := by
  rw [AreUnitarilyEquivalent]

omit [TopologicalSpace G] in
/-- Pointwise intertwining characterization of `AreUnitarilyEquivalent`. -/
theorem areUnitarilyEquivalent_iff_forall_apply (σ₁ : ContRepresentation ℂ G H₁)
    (σ₂ : ContRepresentation ℂ G H₂) :
    AreUnitarilyEquivalent σ₁ σ₂ ↔
      ∃ S : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (x : G) (v : H₁), σ₂ x (S v) = S (σ₁ x v) := by
  rw [areUnitarilyEquivalent_iff]
  exact exists_congr fun S ↦ forall_congr' fun x ↦ ContinuousLinearMap.ext_iff

omit [TopologicalSpace G] in
/-- Unitary equivalence of representations is reflexive. -/
@[refl]
theorem AreUnitarilyEquivalent.refl (σ : ContRepresentation ℂ G H) :
    AreUnitarilyEquivalent σ σ := by
  rw [areUnitarilyEquivalent_iff_forall_apply]
  exact ⟨LinearIsometryEquiv.refl ℂ H, fun _ _ ↦ rfl⟩

omit [TopologicalSpace G] in
/-- Unitary equivalence of representations is symmetric. -/
@[symm]
theorem AreUnitarilyEquivalent.symm {σ₁ : ContRepresentation ℂ G H₁}
    {σ₂ : ContRepresentation ℂ G H₂} (h : AreUnitarilyEquivalent σ₁ σ₂) :
    AreUnitarilyEquivalent σ₂ σ₁ := by
  rw [areUnitarilyEquivalent_iff_forall_apply] at h ⊢
  obtain ⟨S, hS⟩ := h
  refine ⟨S.symm, fun x w ↦ S.injective ?_⟩
  rw [S.apply_symm_apply, ← hS x (S.symm w), S.apply_symm_apply]

omit [TopologicalSpace G] in
/-- Unitary equivalence of representations is transitive. -/
@[trans]
theorem AreUnitarilyEquivalent.trans {σ₁ : ContRepresentation ℂ G H₁}
    {σ₂ : ContRepresentation ℂ G H₂} {σ₃ : ContRepresentation ℂ G H₃}
    (h₁₂ : AreUnitarilyEquivalent σ₁ σ₂) (h₂₃ : AreUnitarilyEquivalent σ₂ σ₃) :
    AreUnitarilyEquivalent σ₁ σ₃ := by
  rw [areUnitarilyEquivalent_iff_forall_apply] at h₁₂ h₂₃ ⊢
  obtain ⟨S₁₂, h₁₂⟩ := h₁₂
  obtain ⟨S₂₃, h₂₃⟩ := h₂₃
  refine ⟨S₁₂.trans S₂₃, fun x v ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, h₂₃, h₁₂]

end RepresentationTheory

/-- The unitary dual $\widehat{G}$ of a topological group `G`, realized as the type of unitary
equivalence classes of continuous finite-dimensional irreducible unitary representations over `ℂ`.
For compact `G`, every topologically irreducible unitary representation is finite-dimensional, so
`UnitaryDual G` classifies all topologically irreducible unitary representations up to unitary
equivalence. -/
abbrev UnitaryDual (G : Type*) [Group G] [TopologicalSpace G] : Type _ :=
  TauCeti.IrrepClass ℂ G

/-- Characterization of `AreUnitarilyEquivalent` in terms of `ContinuousLinearEquiv.congr`. -/
theorem areUnitarilyEquivalent_iff_exists_congr_eq
    {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (σ₁ : ContRepresentation ℂ G H₁) (σ₂ : ContRepresentation ℂ G H₂) :
    AreUnitarilyEquivalent σ₁ σ₂ ↔
      ∃ S : H₁ ≃ₗᵢ[ℂ] H₂, ContinuousLinearEquiv.congr S.toContinuousLinearEquiv σ₁ = σ₂ := by
  rw [areUnitarilyEquivalent_iff_forall_apply]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S, fun x v ↦ ?_⟩⟩
  · refine DFunLike.ext _ _ fun x ↦ ContinuousLinearMap.ext fun w ↦ ?_
    rw [ContinuousLinearEquiv.congr_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, ← hS x (S.symm w), S.apply_symm_apply]
  · rw [← hS, ContinuousLinearEquiv.congr_apply]
    simp

/-- The unitary dual of any topological group is nonempty, witnessed by the trivial one-dimensional
unitary representation. -/
theorem unitaryDual_nonempty (G : Type*) [Group G] [TopologicalSpace G] :
    Nonempty (UnitaryDual G) := by
  obtain ⟨σ, -⟩ := (TauCeti.isIrrepSkeleton_model ℂ G).exists_congr_eq 1
    (ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))) continuous_const
    ContRepresentation.isUnitary_trivial
    (Representation.isIrreducible_of_finrank_eq_one _ finrank_euclideanSpace_fin)
  exact ⟨σ⟩

section UnitaryDualAPI

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Scoped `Nonempty` instance for `UnitaryDual G`. -/
scoped instance instNonemptyUnitaryDual : Nonempty (UnitaryDual G) := unitaryDual_nonempty G

/-- Dimension $d_\sigma \in \mathbb{N}$ of the canonical model space associated to
`σ : UnitaryDual G`. -/
@[expose] noncomputable def repDimNat (σ : UnitaryDual G) : ℕ :=
  (TauCeti.IrrepClass.model σ).dim

/-- Unfolding identity for `repDimNat`. -/
lemma repDimNat_def (σ : UnitaryDual G) : repDimNat σ = (TauCeti.IrrepClass.model σ).dim := rfl

/-- Every element of `UnitaryDual G` has positive dimension $d_\sigma > 0$. -/
theorem repDimNat_pos (σ : UnitaryDual G) : 0 < repDimNat σ :=
  (TauCeti.IrrepClass.model σ).dim_pos

/-- The dimension $d_\sigma$ of any `σ : UnitaryDual G` is nonzero. -/
theorem repDimNat_ne_zero (σ : UnitaryDual G) : repDimNat σ ≠ 0 := (repDimNat_pos σ).ne'

/-- Canonical finite-dimensional complex Hilbert carrier $H_\sigma$ of `σ : UnitaryDual G`. -/
abbrev repSpace (σ : UnitaryDual G) : Type := EuclideanSpace ℂ (Fin (repDimNat σ))

/-- Canonical continuous irreducible unitary representation on `repSpace σ` representing
`σ : UnitaryDual G`. -/
@[expose] noncomputable def repHom (σ : UnitaryDual G) : ContRepresentation ℂ G (repSpace σ) :=
  (TauCeti.IrrepClass.model σ).rep

/-- Unfolding identity for `repHom`. -/
lemma repHom_def (σ : UnitaryDual G) : repHom σ = (TauCeti.IrrepClass.model σ).rep := rfl

/-- Canonical orthonormal basis $(\xi_1^\sigma, \dots, \xi_{d_\sigma}^\sigma)$ of `repSpace σ`. -/
@[expose] noncomputable def repBasis (σ : UnitaryDual G) :
    OrthonormalBasis (Fin (repDimNat σ)) ℂ (repSpace σ) :=
  (TauCeti.IrrepClass.model σ).basis

/-- Unfolding identity for `repBasis`. -/
lemma repBasis_def (σ : UnitaryDual G) : repBasis σ = (TauCeti.IrrepClass.model σ).basis := rfl

/-- Operator-norm continuity of `repHom σ`. -/
theorem continuous_repHom (σ : UnitaryDual G) : Continuous (repHom σ) :=
  (TauCeti.IrrepClass.model σ).continuous_rep

/-- Unitarity of `repHom σ`. -/
theorem isUnitary_repHom (σ : UnitaryDual G) : (repHom σ).IsUnitary :=
  (TauCeti.IrrepClass.model σ).isUnitary

/-- Algebraic irreducibility of `repHom σ`. -/
theorem isIrreducible_repHom (σ : UnitaryDual G) : (repHom σ).toRepresentation.IsIrreducible :=
  (TauCeti.IrrepClass.model σ).isIrreducible

/-- Every canonical representative `repHom σ` is a strongly continuous unitary representation. -/
theorem isStronglyContinuousUnitary_repHom (σ : UnitaryDual G) :
    IsStronglyContinuousUnitary (repHom σ) :=
  ⟨isUnitary_repHom σ, fun _ ↦ (continuous_repHom σ).clm_apply continuous_const⟩

/-- Every canonical representative `repHom σ` is topologically irreducible. -/
theorem isTopologicallyIrreducible_repHom (σ : UnitaryDual G) :
    IsTopologicallyIrreducible (repHom σ) :=
  isTopologicallyIrreducible_of_isIrreducible (isIrreducible_repHom σ)

/-- Every strongly continuous topologically irreducible unitary representation `τ` of a compact
group `G` on a complex Hilbert space `H` is unitarily equivalent to `repHom σ` for a unique class
`σ : UnitaryDual G`. -/
theorem existsUnique_unitaryDual_of_isTopologicallyIrreducible
    [IsTopologicalGroup G] [CompactSpace G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {τ : ContRepresentation ℂ G H}
    (hunit : IsStronglyContinuousUnitary τ) (hirr : IsTopologicallyIrreducible τ) :
    ∃! σ : UnitaryDual G, AreUnitarilyEquivalent τ (repHom σ) := by
  have _ : FiniteDimensional ℂ H := finiteDimensional_of_isTopologicallyIrreducible hunit hirr
  have hirr_alg : τ.toRepresentation.IsIrreducible :=
    isIrreducible_of_isTopologicallyIrreducible hunit hirr
  have hcont : Continuous (τ : G → H →L[ℂ] H) := continuous_clm_apply.mpr hunit.2
  let e₀ : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ H)) :=
    (stdOrthonormalBasis ℂ H).repr
  let π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (Module.finrank ℂ H))) :=
    ContinuousLinearEquiv.congr e₀.toContinuousLinearEquiv τ
  have hskel := TauCeti.isIrrepSkeleton_model ℂ G
  obtain ⟨σ, e₁, he₁⟩ := hskel.exists_congr_eq (Module.finrank ℂ H) π
    (ContinuousLinearEquiv.continuous_congr _ hcont) (hunit.1.congr e₀)
    (ContinuousLinearEquiv.isIrreducible_congr _ hirr_alg)
  have hτπ : AreUnitarilyEquivalent τ π :=
    (areUnitarilyEquivalent_iff_exists_congr_eq τ π).mpr ⟨e₀, rfl⟩
  have hπσ : AreUnitarilyEquivalent π (repHom σ) :=
    (areUnitarilyEquivalent_iff_exists_congr_eq π (repHom σ)).mpr ⟨e₁, he₁⟩
  refine ⟨σ, hτπ.trans hπσ, fun σ' hτσ' ↦ ?_⟩
  by_contra hne
  obtain ⟨S, hS⟩ := (areUnitarilyEquivalent_iff_exists_congr_eq (repHom σ') (repHom σ)).mp
    (hτσ'.symm.trans (hτπ.trans hπσ))
  have heq_equiv : Nonempty (_root_.ContRepresentation.Equiv (repHom σ') (repHom σ)) :=
    ⟨hS ▸ ContRepresentation.congrEquiv (repHom σ') S.toContinuousLinearEquiv⟩
  exact (hskel.pairwise_isEmpty_equiv hne).false heq_equiv.some

end UnitaryDualAPI

/-! ### Bounded sesquilinear maps and finite-dimensional matrix parameterization -/

/-- The space $\mathscr{S}(H \times H, A)$ of bounded sesquilinear maps from `H × H` into a complex
normed space `A`, linear in the first variable and conjugate-linear in the second variable. -/
abbrev SesqMap (H A : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  H →L[ℂ] (H →SL[starRingEnd ℂ] A)

section SesqMapAPI

variable {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Pointwise norm bound `‖ψ ξ η‖ ≤ ‖ψ‖ * ‖ξ‖ * ‖η‖` for a bounded sesquilinear map `ψ`. -/
theorem norm_sesqMap_apply_le (ψ : SesqMap H A) (ξ η : H) :
    ‖ψ ξ η‖ ≤ ‖ψ‖ * ‖ξ‖ * ‖η‖ :=
  ((ψ ξ).le_opNorm η).trans (mul_le_mul_of_nonneg_right (ψ.le_opNorm ξ) (norm_nonneg η))

/-- Operator-norm upper bound criterion for `SesqMap H A`. -/
theorem sesqMap_opNorm_le_bound {ψ : SesqMap H A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ξ η : H, ‖ψ ξ η‖ ≤ M * ‖ξ‖ * ‖η‖) : ‖ψ‖ ≤ M :=
  ψ.opNorm_le_bound hM fun ξ ↦
    (ψ ξ).opNorm_le_bound (mul_nonneg hM (norm_nonneg ξ)) (h ξ)

/-- The operator norm on `SesqMap H A` equals the supremum of `‖ψ ξ η‖` over the closed unit ball
`‖ξ‖ ≤ 1`, `‖η‖ ≤ 1`. -/
theorem norm_sesqMap_eq_sSup (ψ : SesqMap H A) :
    ‖ψ‖ = sSup {r : ℝ | ∃ ξ η : H, ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ r = ‖ψ ξ η‖} := by
  let S : Set ℝ := {r : ℝ | ∃ ξ η : H, ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ r = ‖ψ ξ η‖}
  have h0S : (0 : ℝ) ∈ S := ⟨0, 0, by simp, by simp, by simp⟩
  have hub : ∀ r ∈ S, r ≤ ‖ψ‖ := by
    rintro r ⟨ξ, η, hξ, hη, rfl⟩
    calc ‖ψ ξ η‖ ≤ ‖ψ‖ * ‖ξ‖ * ‖η‖ := norm_sesqMap_apply_le ψ ξ η
      _ ≤ ‖ψ‖ * 1 * 1 := by gcongr
      _ = ‖ψ‖ := by ring
  have hS_bdd : BddAbove S := ⟨‖ψ‖, hub⟩
  refine le_antisymm ?_ (csSup_le ⟨0, h0S⟩ hub)
  refine sesqMap_opNorm_le_bound (le_csSup hS_bdd h0S) fun ξ η ↦ ?_
  by_cases hξ0 : ξ = 0
  · simp [hξ0]
  by_cases hη0 : η = 0
  · simp [hη0]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
  let ξ' : H := ((‖ξ‖ : ℂ)⁻¹) • ξ
  let η' : H := ((‖η‖ : ℂ)⁻¹) • η
  have hξ'_norm : ‖ξ'‖ ≤ 1 := by simp [ξ', norm_smul, inv_mul_cancel₀ hξ_pos.ne']
  have hη'_norm : ‖η'‖ ≤ 1 := by simp [η', norm_smul, inv_mul_cancel₀ hη_pos.ne']
  have hle : ‖ψ ξ' η'‖ ≤ sSup S := le_csSup hS_bdd ⟨ξ', η', hξ'_norm, hη'_norm, rfl⟩
  have hscale : ‖ψ ξ' η'‖ = ‖ξ‖⁻¹ * (‖η‖⁻¹ * ‖ψ ξ η‖) := by
    simp only [ξ', η', map_smul, smul_apply, map_smulₛₗ, map_inv₀, norm_smul, norm_inv,
      RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    ring
  rw [hscale] at hle
  calc ‖ψ ξ η‖ = (‖ξ‖⁻¹ * (‖η‖⁻¹ * ‖ψ ξ η‖)) * ‖ξ‖ * ‖η‖ := by
        field_simp [hξ_pos.ne', hη_pos.ne']
    _ ≤ sSup S * ‖ξ‖ * ‖η‖ := by gcongr

private theorem continuous_conjLinear_of_finiteDimensional [FiniteDimensional ℂ H]
    (g : H →ₗ⋆[ℂ] A) : Continuous g := by
  let b := Module.finBasis ℂ H
  have hcont_coord : Continuous b.equivFun := continuous_equivFun_basis b
  have heq : (g : H → A) = fun η ↦ ∑ i, (starRingEnd ℂ (b.equivFun η i)) • g (b i) := by
    ext η; conv_lhs => rw [← b.sum_equivFun η]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smulₛₗ g _ _
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    (continuous_star.comp ((continuous_apply i).comp hcont_coord)).smul continuous_const

private noncomputable def conjLinearEquivCLM [FiniteDimensional ℂ H] :
    (H →ₗ⋆[ℂ] A) ≃ₗ[ℂ] (H →SL[starRingEnd ℂ] A) where
  toFun g := ⟨g, continuous_conjLinear_of_finiteDimensional g⟩
  invFun g := g.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- When `H` is finite-dimensional over `ℂ`, every algebraic sesquilinear map
`H →ₗ[ℂ] (H →ₗ⋆[ℂ] A)` is automatically continuous, yielding a `ℂ`-linear equivalence with
`SesqMap H A`. -/
noncomputable def algSesqEquivSesqMap [FiniteDimensional ℂ H] :
    (H →ₗ[ℂ] (H →ₗ⋆[ℂ] A)) ≃ₗ[ℂ] SesqMap H A where
  toFun Φ :=
    LinearMap.toContinuousLinearMap ((conjLinearEquivCLM (H := H) (A := A)).toLinearMap.comp Φ)
  invFun ψ :=
    { toFun ξ := (ψ ξ).toLinearMap
      map_add' ξ₁ ξ₂ := by ext η; simp
      map_smul' c ξ := by ext η; simp }
  map_add' _ _ := by ext ξ η; rfl
  map_smul' _ _ := by ext ξ η; rfl
  left_inv _ := by ext ξ η; rfl
  right_inv _ := by ext ξ η; rfl

/-- Pointwise evaluation of `algSesqEquivSesqMap`. -/
@[simp, grind =]
lemma algSesqEquivSesqMap_apply [FiniteDimensional ℂ H]
    (Φ : H →ₗ[ℂ] (H →ₗ⋆[ℂ] A)) (ξ η : H) :
    algSesqEquivSesqMap Φ ξ η = Φ ξ η := by
  rw [algSesqEquivSesqMap]; rfl

/-- Pointwise evaluation of `algSesqEquivSesqMap.symm`. -/
@[simp, grind =]
lemma algSesqEquivSesqMap_symm_apply [FiniteDimensional ℂ H]
    (ψ : SesqMap H A) (ξ η : H) :
    algSesqEquivSesqMap.symm ψ ξ η = ψ ξ η := by
  rw [algSesqEquivSesqMap]; rfl

end SesqMapAPI

section SesqMapMatrix

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Construct a bounded sesquilinear map in `SesqMap (repSpace σ) A` from its matrix of values
`M j i` on the canonical orthonormal basis pairs `(repBasis σ j, repBasis σ i)`. -/
noncomputable def sesqMapOfMatrix (σ : UnitaryDual G)
    (M : Fin (repDimNat σ) → Fin (repDimNat σ) → A) : SesqMap (repSpace σ) A :=
  algSesqEquivSesqMap
    { toFun ξ :=
        { toFun η := ∑ j : Fin (repDimNat σ), ∑ i : Fin (repDimNat σ),
              (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ) • M j i
          map_add' η₁ η₂ := by simp_rw [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' c η := by
            simp_rw [inner_smul_left, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_smul]; congr 1; ring }
      map_add' ξ₁ ξ₂ := by
        ext η; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [inner_add_right, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' c ξ := by
        ext η; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        simp_rw [inner_smul_right, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_smul, mul_assoc] }

/-- Explicit basis-coordinate expansion formula for `sesqMapOfMatrix`. -/
lemma sesqMapOfMatrix_apply (σ : UnitaryDual G)
    (M : Fin (repDimNat σ) → Fin (repDimNat σ) → A) (ξ η : repSpace σ) :
    sesqMapOfMatrix σ M ξ η =
      ∑ j : Fin (repDimNat σ), ∑ i : Fin (repDimNat σ),
        (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ) • M j i := by
  rw [sesqMapOfMatrix, algSesqEquivSesqMap_apply]; rfl

/-- Evaluating `sesqMapOfMatrix σ M` on `(repBasis σ j, repBasis σ i)` recovers `M j i`. -/
@[simp, grind =]
theorem sesqMapOfMatrix_basis (σ : UnitaryDual G)
    (M : Fin (repDimNat σ) → Fin (repDimNat σ) → A) (j i : Fin (repDimNat σ)) :
    sesqMapOfMatrix σ M (repBasis σ j) (repBasis σ i) = M j i := by
  rw [sesqMapOfMatrix_apply, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [(repBasis σ).orthonormal.1 j, (repBasis σ).orthonormal.1 i]
    · intro i' _ hne; rw [(repBasis σ).orthonormal.2 hne.symm, mul_zero, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro j' _ hne
    exact Finset.sum_eq_zero fun i' _ ↦ by
      rw [(repBasis σ).orthonormal.2 hne, zero_mul, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Expansion of an arbitrary `ψ : SesqMap (repSpace σ) A` in `repBasis σ`. -/
theorem sesqMap_apply_eq_sum_basis (σ : UnitaryDual G) (ψ : SesqMap (repSpace σ) A)
    (ξ η : repSpace σ) :
    ψ ξ η =
      ∑ j : Fin (repDimNat σ), ∑ i : Fin (repDimNat σ),
        (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ) • ψ (repBasis σ j) (repBasis σ i) := by
  conv_lhs => rw [← (repBasis σ).sum_repr' ξ, ← (repBasis σ).sum_repr' η]
  rw [map_sum ψ, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, smul_smul, ← inner_conj_symm η (repBasis σ i)]

/-- Two bounded sesquilinear maps on `repSpace σ` are equal whenever they agree on all pairs of
canonical basis vectors `(repBasis σ j, repBasis σ i)`. -/
theorem sesqMap_ext_basis {σ : UnitaryDual G} {ψ₁ ψ₂ : SesqMap (repSpace σ) A}
    (h : ∀ j i : Fin (repDimNat σ),
      ψ₁ (repBasis σ j) (repBasis σ i) = ψ₂ (repBasis σ j) (repBasis σ i)) :
    ψ₁ = ψ₂ := by
  ext ξ η
  rw [sesqMap_apply_eq_sum_basis σ ψ₁ ξ η, sesqMap_apply_eq_sum_basis σ ψ₂ ξ η]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [h j i]

/-- Reconstructing `ψ : SesqMap (repSpace σ) A` from its matrix entries in `repBasis σ` yields
`ψ`. -/
@[simp]
theorem sesqMapOfMatrix_basis_eq (σ : UnitaryDual G) (ψ : SesqMap (repSpace σ) A) :
    sesqMapOfMatrix σ (fun j i ↦ ψ (repBasis σ j) (repBasis σ i)) = ψ :=
  sesqMap_ext_basis fun j i ↦ sesqMapOfMatrix_basis σ _ j i

/-- Each matrix entry `ψ (repBasis σ j) (repBasis σ i)` has norm bounded by `‖ψ‖`. -/
theorem norm_sesqMap_basis_le (σ : UnitaryDual G) (ψ : SesqMap (repSpace σ) A)
    (j i : Fin (repDimNat σ)) :
    ‖ψ (repBasis σ j) (repBasis σ i)‖ ≤ ‖ψ‖ := by
  simpa [(repBasis σ).orthonormal.1 j, (repBasis σ).orthonormal.1 i] using
    norm_sesqMap_apply_le ψ (repBasis σ j) (repBasis σ i)

end SesqMapMatrix

/-! ### Assiamoua's vector-valued Fourier transform formula -/

section VectorFourier

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Assiamoua's vector-valued Fourier transform $\widehat{f}(\sigma) \in
\mathscr{S}(H_\sigma \times H_\sigma, A)$ of a function `f : G → A` at `σ : UnitaryDual G` with
respect to normalized Haar measure `TauCeti.haarProb G`. -/
noncomputable def vectorFourier (f : G → A) (σ : UnitaryDual G) : SesqMap (repSpace σ) A :=
  sesqMapOfMatrix σ fun j i ↦
    ∫ x : G, ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ • f x ∂TauCeti.haarProb G

/-- Unfolding identity for `vectorFourier`. -/
lemma vectorFourier_def (f : G → A) (σ : UnitaryDual G) :
    vectorFourier f σ =
      sesqMapOfMatrix σ fun j i ↦
        ∫ x : G, ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ • f x
          ∂TauCeti.haarProb G := by
  rw [vectorFourier]

/-- Evaluation of `vectorFourier f σ` on canonical orthonormal basis vectors. -/
@[simp, grind =]
lemma vectorFourier_basis (f : G → A) (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    vectorFourier f σ (repBasis σ j) (repBasis σ i) =
      ∫ x : G, ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ • f x
        ∂TauCeti.haarProb G :=
  sesqMapOfMatrix_basis σ _ j i

/-- Bochner integrability of the integrand in Assiamoua's formula for `f ∈ L¹(G, A)`. -/
theorem integrable_inner_adjoint_smul {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    Integrable (fun x : G ↦ ⟪η, (repHom σ x).adjoint ξ⟫_ℂ • f x) (TauCeti.haarProb G) := by
  have hcont : Continuous fun x : G ↦ ⟪η, (repHom σ x).adjoint ξ⟫_ℂ := by
    have heq : (fun x : G ↦ ⟪η, (repHom σ x).adjoint ξ⟫_ℂ) =
        fun x : G ↦ ⟪η, repHom σ x⁻¹ ξ⟫_ℂ :=
      funext fun x ↦ by rw [(isUnitary_repHom σ).adjoint_eq_inv]
    rw [heq]
    exact continuous_const.inner
      (((continuous_repHom σ).comp continuous_inv).clm_apply continuous_const)
  refine (hf.norm.const_mul (‖η‖ * ‖ξ‖)).mono'
    (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul]; gcongr
  calc ‖⟪η, (repHom σ x).adjoint ξ⟫_ℂ‖ ≤ ‖η‖ * ‖(repHom σ x).adjoint ξ‖ := norm_inner_le_norm _ _
    _ = ‖η‖ * ‖ξ‖ := by rw [(isUnitary_repHom σ).adjoint_eq_inv, (isUnitary_repHom σ).norm_map]

/-- Assiamoua's formula: for every Bochner-integrable `f : G → A`, `σ : UnitaryDual G`, and
`ξ η : repSpace σ`,
`vectorFourier f σ ξ η = ∫ x : G, ⟪η, (repHom σ x).adjoint ξ⟫_ℂ • f x ∂TauCeti.haarProb G`,
matching $\int_G \langle \sigma(x)^* \xi, \eta \rangle_{H_\sigma} f(x)\,dx$ under the first-slot
linear inner-product convention. -/
theorem vectorFourier_apply {f : G → A} (hf : Integrable f (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    vectorFourier f σ ξ η =
      ∫ x : G, ⟪η, (repHom σ x).adjoint ξ⟫_ℂ • f x ∂TauCeti.haarProb G := by
  rw [vectorFourier_def, sesqMapOfMatrix_apply]
  have hterm : ∀ j i : Fin (repDimNat σ),
      (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ) •
          (∫ x : G, ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ • f x
            ∂TauCeti.haarProb G) =
        ∫ x : G,
          ((⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ *
              ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ) • f x)
          ∂TauCeti.haarProb G := by
    intro j i; rw [← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ smul_smul _ _ _)
  simp_rw [hterm]
  have hint_ji : ∀ j i : Fin (repDimNat σ),
      Integrable (fun x : G ↦
        (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ *
            ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ) • f x)
        (TauCeti.haarProb G) := fun j i ↦
    ((integrable_inner_adjoint_smul hf σ (repBasis σ j) (repBasis σ i)).smul
      (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ)).congr
      (Eventually.of_forall fun x ↦ smul_smul _ _ _)
  have hsum_in : ∀ j : Fin (repDimNat σ),
      (∑ i : Fin (repDimNat σ), ∫ x : G,
          ((⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ *
              ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ) • f x)
          ∂TauCeti.haarProb G) =
        ∫ x : G, (∑ i : Fin (repDimNat σ),
          (⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ *
              ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ) • f x)
          ∂TauCeti.haarProb G :=
    fun j ↦ (integral_finsetSum Finset.univ fun i _ ↦ hint_ji j i).symm
  simp_rw [hsum_in]
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i _ ↦ hint_ji j i]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; simp_rw [← Finset.sum_smul]; congr 1
  have h_inner_i : ∀ j : Fin (repDimNat σ),
      (∑ i : Fin (repDimNat σ),
          ⟪repBasis σ j, ξ⟫_ℂ * ⟪η, repBasis σ i⟫_ℂ *
            ⟪repBasis σ i, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ) =
        ⟪repBasis σ j, ξ⟫_ℂ * ⟪η, (repHom σ x).adjoint (repBasis σ j)⟫_ℂ := by
    intro j
    conv_rhs =>
      rw [← (repBasis σ).sum_repr' ((repHom σ x).adjoint (repBasis σ j)), inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]; ring
  simp_rw [h_inner_i]
  conv_rhs => rw [← (repBasis σ).sum_repr' ξ, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right]

/-- Almost-everywhere congruence for `vectorFourier`. -/
theorem vectorFourier_congr_ae {f₁ f₂ : G → A} (h : f₁ =ᵐ[TauCeti.haarProb G] f₂)
    (σ : UnitaryDual G) : vectorFourier f₁ σ = vectorFourier f₂ σ :=
  sesqMap_ext_basis fun j i ↦ by
    rw [vectorFourier_basis, vectorFourier_basis]
    exact integral_congr_ae (h.mono fun _ hx ↦ congrArg _ hx)

/-- The vector Fourier transform of `0` is `0`. -/
@[simp, grind =]
lemma vectorFourier_zero (σ : UnitaryDual G) : vectorFourier (0 : G → A) σ = 0 :=
  sesqMap_ext_basis fun j i ↦ by simp [vectorFourier_basis]

/-- Negation compatibility of `vectorFourier`. -/
@[simp]
lemma vectorFourier_neg (f : G → A) (σ : UnitaryDual G) :
    vectorFourier (-f) σ = -vectorFourier f σ :=
  sesqMap_ext_basis fun j i ↦ by
    simp only [vectorFourier_basis, Pi.neg_apply, smul_neg, integral_neg, neg_apply]

/-- Scalar homogeneity of `vectorFourier`. -/
@[simp]
theorem vectorFourier_smul (c : ℂ) (f : G → A) (σ : UnitaryDual G) :
    vectorFourier (c • f) σ = c • vectorFourier f σ :=
  sesqMap_ext_basis fun j i ↦ by
    simp only [vectorFourier_basis, Pi.smul_apply, smul_apply]
    rw [← integral_smul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ smul_comm _ c (f x))

/-- Additivity of `vectorFourier` on Bochner-integrable functions. -/
theorem vectorFourier_add {f₁ f₂ : G → A}
    (hf₁ : Integrable f₁ (TauCeti.haarProb G)) (hf₂ : Integrable f₂ (TauCeti.haarProb G))
    (σ : UnitaryDual G) : vectorFourier (f₁ + f₂) σ = vectorFourier f₁ σ + vectorFourier f₂ σ :=
  sesqMap_ext_basis fun j i ↦ by
    simp only [vectorFourier_basis, Pi.add_apply, smul_add, add_apply]
    exact integral_add
      (integrable_inner_adjoint_smul hf₁ σ (repBasis σ j) (repBasis σ i))
      (integrable_inner_adjoint_smul hf₂ σ (repBasis σ j) (repBasis σ i))

/-- Subtraction compatibility of `vectorFourier` on Bochner-integrable functions. -/
theorem vectorFourier_sub {f₁ f₂ : G → A}
    (hf₁ : Integrable f₁ (TauCeti.haarProb G)) (hf₂ : Integrable f₂ (TauCeti.haarProb G))
    (σ : UnitaryDual G) : vectorFourier (f₁ - f₂) σ = vectorFourier f₁ σ - vectorFourier f₂ σ := by
  rw [sub_eq_add_neg, vectorFourier_add hf₁ hf₂.neg, vectorFourier_neg, ← sub_eq_add_neg]

/-- Pointwise norm estimate for Assiamoua's formula on `L¹(G, A)`. -/
theorem norm_vectorFourier_apply_le {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) (ξ η : repSpace σ) :
    ‖vectorFourier f σ ξ η‖ ≤ (∫ x : G, ‖f x‖ ∂TauCeti.haarProb G) * ‖ξ‖ * ‖η‖ := by
  rw [vectorFourier_apply hf σ ξ η]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hf.norm.const_mul (‖ξ‖ * ‖η‖)) (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · dsimp only; rw [norm_smul]; gcongr
    calc ‖⟪η, (repHom σ x).adjoint ξ⟫_ℂ‖ ≤ ‖η‖ * ‖(repHom σ x).adjoint ξ‖ := norm_inner_le_norm _ _
      _ = ‖ξ‖ * ‖η‖ := by
          rw [(isUnitary_repHom σ).adjoint_eq_inv, (isUnitary_repHom σ).norm_map, mul_comm]
  · rw [integral_const_mul]; ring

/-- Uniform operator-norm bound `‖vectorFourier f σ‖ ≤ ∫ x, ‖f x‖ ∂TauCeti.haarProb G` for
`f ∈ L¹(G, A)`. -/
theorem norm_vectorFourier_le {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) (σ : UnitaryDual G) :
    ‖vectorFourier f σ‖ ≤ ∫ x : G, ‖f x‖ ∂TauCeti.haarProb G :=
  sesqMap_opNorm_le_bound (integral_nonneg fun _ ↦ norm_nonneg _) (norm_vectorFourier_apply_le hf σ)

end VectorFourier

/-! ### Assiamoua spaces $\mathscr{S}_p(\widehat{G}, A)$ and $\mathscr{S}_0(\widehat{G}, A)$ -/

/-- Ambient product space $\mathscr{S}(\widehat{G}, A) = \prod_{\sigma \in \widehat{G}}
\mathscr{S}(H_\sigma \times H_\sigma, A)$ of sesquilinear-map families on the unitary dual. -/
abbrev AssiamouaAmbient (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  ∀ σ : UnitaryDual G, SesqMap (repSpace σ) A

/-- Membership predicate for the Assiamoua space $\mathscr{S}_p(\widehat{G}, A)$: uniform
boundedness of `σ ↦ ‖φ σ‖` when `p = ∞`, and summability of
`σ ↦ d_σ * ∑ i, ∑ j, ‖φ σ (e_j, e_i)‖ ^ p.toReal` when `p ≠ ∞`. -/
def MemAssiamoua (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (p : ℝ≥0∞) (φ : AssiamouaAmbient G A) : Prop :=
  if p = ∞ then BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖φ σ‖)
  else Summable fun σ : UnitaryDual G ↦
    (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
      ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal

section MemAssiamouaAPI

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Unfolding identity for `MemAssiamoua`. -/
lemma memAssiamoua_def (p : ℝ≥0∞) (φ : AssiamouaAmbient G A) :
    MemAssiamoua G A p φ =
      if p = ∞ then BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖φ σ‖)
      else Summable fun σ : UnitaryDual G ↦
        (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal := by
  rw [MemAssiamoua]

/-- Characterization of `MemAssiamoua G A ∞`. -/
@[simp, grind =]
lemma memAssiamoua_top_iff (φ : AssiamouaAmbient G A) :
    MemAssiamoua G A ∞ φ ↔ BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖φ σ‖) := by
  simp [MemAssiamoua]

/-- Characterization of `MemAssiamoua G A p` for `p ≠ ∞`. -/
theorem memAssiamoua_of_ne_top_iff {p : ℝ≥0∞} (hp : p ≠ ∞) (φ : AssiamouaAmbient G A) :
    MemAssiamoua G A p φ ↔
      Summable fun σ : UnitaryDual G ↦
        (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal := by
  rw [memAssiamoua_def, ite_eq_right hp]

/-- For every Bochner-integrable `f : G → A`, `vectorFourier f` belongs to
`MemAssiamoua G A ∞`. -/
theorem memAssiamoua_top_vectorFourier [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) :
    MemAssiamoua G A ∞ (vectorFourier f) := by
  rw [memAssiamoua_top_iff]
  refine ⟨∫ x : G, ‖f x‖ ∂TauCeti.haarProb G, ?_⟩
  rintro _ ⟨σ, rfl⟩; exact norm_vectorFourier_le hf σ

private noncomputable def toLpRaw (p : ℝ≥0∞) (φ : AssiamouaAmbient G A) :
    (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) → A :=
  fun idx ↦ ((repDimNat idx.1 : ℝ) ^ (1 / p.toReal)) •
    φ idx.1 (repBasis idx.1 idx.2.1) (repBasis idx.1 idx.2.2)

private noncomputable def ofLpRaw (p : ℝ≥0∞)
    (w : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) → A) :
    AssiamouaAmbient G A :=
  fun σ ↦ sesqMapOfMatrix σ fun j i ↦ ((repDimNat σ : ℝ) ^ (1 / p.toReal))⁻¹ • w ⟨σ, j, i⟩

private lemma ofLpRaw_toLpRaw (p : ℝ≥0∞) (φ : AssiamouaAmbient G A) :
    ofLpRaw p (toLpRaw p φ) = φ := by
  funext σ; refine sesqMap_ext_basis fun j i ↦ ?_
  dsimp [ofLpRaw, toLpRaw]
  rw [sesqMapOfMatrix_basis, smul_smul,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (repDimNat_pos σ)) _).ne', one_smul]

private lemma toLpRaw_ofLpRaw (p : ℝ≥0∞)
    (w : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) → A) :
    toLpRaw p (ofLpRaw p w) = w := by
  funext ⟨σ, j, i⟩; dsimp [toLpRaw, ofLpRaw]
  rw [sesqMapOfMatrix_basis, smul_smul,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (repDimNat_pos σ)) _).ne', one_smul]

private lemma norm_toLpRaw_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaAmbient G A)
    (idx : Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) :
    ‖toLpRaw p φ idx‖ ^ p.toReal =
      (repDimNat idx.1 : ℝ) *
        ‖φ idx.1 (repBasis idx.1 idx.2.1) (repBasis idx.1 idx.2.2)‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hd_pos : (0 : ℝ) < repDimNat idx.1 := Nat.cast_pos.mpr (repDimNat_pos idx.1)
  have hr_nonneg : 0 ≤ (repDimNat idx.1 : ℝ) ^ (1 / p.toReal) := Real.rpow_nonneg hd_pos.le _
  dsimp [toLpRaw]
  rw [norm_smul, Real.norm_of_nonneg hr_nonneg, Real.mul_rpow hr_nonneg (norm_nonneg _),
    ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

private lemma fiber_tsum_toLpRaw {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaAmbient G A) (σ : UnitaryDual G) :
    (∑' ji : Fin (repDimNat σ) × Fin (repDimNat σ), ‖toLpRaw p φ ⟨σ, ji⟩‖ ^ p.toReal) =
      (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [norm_toLpRaw_rpow hp φ ⟨σ, _⟩, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma memAssiamoua_iff_memℓp_toLpRaw {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaAmbient G A) :
    MemAssiamoua G A p φ ↔ Memℓp (toLpRaw p φ) p := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [memAssiamoua_of_ne_top_iff hp, memℓp_gen_iff hp_pos,
    summable_sigma_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  simp_rw [fiber_tsum_toLpRaw hp φ]
  exact ⟨fun h ↦ ⟨fun _ ↦ (hasSum_fintype _).summable, h⟩, fun h ↦ h.2⟩

private lemma tsum_toLpRaw_rpow {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaAmbient G A) (hφ : MemAssiamoua G A p φ) :
    (∑' idx : Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ),
        ‖toLpRaw p φ idx‖ ^ p.toReal) =
      ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum : Summable fun idx ↦ ‖toLpRaw p φ idx‖ ^ p.toReal :=
    (memℓp_gen_iff hp_pos).mp ((memAssiamoua_iff_memℓp_toLpRaw hp φ).mp hφ)
  rw [hsum.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr (fiber_tsum_toLpRaw hp φ)

/-- Zero belongs to `MemAssiamoua G A p`. -/
theorem zero_memAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] : MemAssiamoua G A p 0 := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memAssiamoua_top_iff, ← memℓp_infty_iff]; exact zero_memℓp
  · rw [memAssiamoua_iff_memℓp_toLpRaw hp]
    rw [show toLpRaw p (0 : AssiamouaAmbient G A) = 0 by funext idx; simp [toLpRaw]]
    exact zero_memℓp

/-- Negation preserves `MemAssiamoua G A p`. -/
theorem neg_memAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : AssiamouaAmbient G A}
    (hφ : MemAssiamoua G A p φ) : MemAssiamoua G A p (-φ) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memAssiamoua_top_iff, ← memℓp_infty_iff] at hφ ⊢; exact hφ.neg
  · rw [memAssiamoua_iff_memℓp_toLpRaw hp] at hφ ⊢
    rw [show toLpRaw p (-φ) = -toLpRaw p φ by funext idx; simp [toLpRaw]]
    exact hφ.neg

/-- Addition preserves `MemAssiamoua G A p`. -/
theorem add_memAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ₁ φ₂ : AssiamouaAmbient G A}
    (h₁ : MemAssiamoua G A p φ₁) (h₂ : MemAssiamoua G A p φ₂) :
    MemAssiamoua G A p (φ₁ + φ₂) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memAssiamoua_top_iff, ← memℓp_infty_iff] at h₁ h₂ ⊢; exact h₁.add h₂
  · rw [memAssiamoua_iff_memℓp_toLpRaw hp] at h₁ h₂ ⊢
    rw [show toLpRaw p (φ₁ + φ₂) = toLpRaw p φ₁ + toLpRaw p φ₂ by
      funext idx; simp [toLpRaw, smul_add]]
    exact h₁.add h₂

/-- Scalar multiplication preserves `MemAssiamoua G A p`. -/
theorem smul_memAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ) {φ : AssiamouaAmbient G A}
    (hφ : MemAssiamoua G A p φ) : MemAssiamoua G A p (c • φ) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [memAssiamoua_top_iff, ← memℓp_infty_iff] at hφ ⊢; exact hφ.const_smul c
  · rw [memAssiamoua_iff_memℓp_toLpRaw hp] at hφ ⊢
    rw [show toLpRaw p (c • φ) = c • toLpRaw p φ by
      funext idx; dsimp [toLpRaw]; exact smul_comm _ c _]
    exact hφ.const_smul c

end MemAssiamouaAPI

/-- The Assiamoua space $\mathscr{S}_p(\widehat{G}, A)$ ($1 \le p \le \infty$) consisting of
sesquilinear-map families `φ : ∀ σ : UnitaryDual G, SesqMap (repSpace σ) A` satisfying
`MemAssiamoua G A p φ`. -/
@[ext]
structure AssiamouaSpace (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (p : ℝ≥0∞) where
  /-- Underlying family of bounded sesquilinear maps on `UnitaryDual G`. -/
  toFun : AssiamouaAmbient G A
  /-- Proof that `toFun` satisfies the Assiamoua `p`-summability or `∞`-boundedness condition. -/
  memAssiamoua : MemAssiamoua G A p toFun

section AssiamouaSpaceAPI

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A] {p : ℝ≥0∞}

instance instDFunLikeAssiamouaSpace :
    DFunLike (AssiamouaSpace G A p) (UnitaryDual G) (fun σ ↦ SesqMap (repSpace σ) A) where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

/-- Pointwise evaluation of a constructed element of `AssiamouaSpace`. -/
@[simp, grind =]
lemma AssiamouaSpace.coe_mk (φ : AssiamouaAmbient G A) (h : MemAssiamoua G A p φ)
    (σ : UnitaryDual G) : (⟨φ, h⟩ : AssiamouaSpace G A p) σ = φ σ := rfl

noncomputable instance instZeroAssiamouaSpace [Fact (1 ≤ p)] : Zero (AssiamouaSpace G A p) :=
  ⟨⟨0, zero_memAssiamoua⟩⟩

noncomputable instance instNegAssiamouaSpace [Fact (1 ≤ p)] : Neg (AssiamouaSpace G A p) :=
  ⟨fun φ ↦ ⟨-φ.toFun, neg_memAssiamoua φ.memAssiamoua⟩⟩

noncomputable instance instAddAssiamouaSpace [Fact (1 ≤ p)] : Add (AssiamouaSpace G A p) :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁.toFun + φ₂.toFun, add_memAssiamoua φ₁.memAssiamoua φ₂.memAssiamoua⟩⟩

noncomputable instance instSubAssiamouaSpace [Fact (1 ≤ p)] : Sub (AssiamouaSpace G A p) :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁.toFun - φ₂.toFun, by
    rw [sub_eq_add_neg]; exact add_memAssiamoua φ₁.memAssiamoua (neg_memAssiamoua φ₂.memAssiamoua)⟩⟩

noncomputable instance instSMulComplexAssiamouaSpace [Fact (1 ≤ p)] :
    SMul ℂ (AssiamouaSpace G A p) :=
  ⟨fun c φ ↦ ⟨c • φ.toFun, smul_memAssiamoua c φ.memAssiamoua⟩⟩

/-- Pointwise evaluation of `0` in `AssiamouaSpace`. -/
@[simp, grind =]
lemma AssiamouaSpace.zero_apply [Fact (1 ≤ p)] (σ : UnitaryDual G) :
    (0 : AssiamouaSpace G A p) σ = 0 := rfl

/-- Pointwise evaluation of `-φ` in `AssiamouaSpace`. -/
@[simp, grind =]
lemma AssiamouaSpace.neg_apply [Fact (1 ≤ p)] (φ : AssiamouaSpace G A p) (σ : UnitaryDual G) :
    (-φ) σ = -φ σ := rfl

/-- Pointwise evaluation of `φ₁ + φ₂` in `AssiamouaSpace`. -/
@[simp, grind =]
lemma AssiamouaSpace.add_apply [Fact (1 ≤ p)] (φ₁ φ₂ : AssiamouaSpace G A p)
    (σ : UnitaryDual G) : (φ₁ + φ₂) σ = φ₁ σ + φ₂ σ := rfl

/-- Pointwise evaluation of `φ₁ - φ₂` in `AssiamouaSpace`. -/
@[simp, grind =]
lemma AssiamouaSpace.sub_apply [Fact (1 ≤ p)] (φ₁ φ₂ : AssiamouaSpace G A p)
    (σ : UnitaryDual G) : (φ₁ - φ₂) σ = φ₁ σ - φ₂ σ := rfl

/-- Pointwise evaluation of `c • φ` in `AssiamouaSpace`. -/
@[simp, grind =]
lemma AssiamouaSpace.smul_apply [Fact (1 ≤ p)] (c : ℂ) (φ : AssiamouaSpace G A p)
    (σ : UnitaryDual G) : (c • φ) σ = c • φ σ := rfl

noncomputable instance instAddCommGroupAssiamouaSpace [Fact (1 ≤ p)] :
    AddCommGroup (AssiamouaSpace G A p) where
  add_assoc φ₁ φ₂ φ₃ := DFunLike.ext _ _ fun σ ↦ add_assoc (φ₁ σ) (φ₂ σ) (φ₃ σ)
  zero_add φ := DFunLike.ext _ _ fun σ ↦ zero_add (φ σ)
  add_zero φ := DFunLike.ext _ _ fun σ ↦ add_zero (φ σ)
  add_comm φ₁ φ₂ := DFunLike.ext _ _ fun σ ↦ add_comm (φ₁ σ) (φ₂ σ)
  neg_add_cancel φ := DFunLike.ext _ _ fun σ ↦ neg_add_cancel (φ σ)
  sub_eq_add_neg φ₁ φ₂ := DFunLike.ext _ _ fun σ ↦ sub_eq_add_neg (φ₁ σ) (φ₂ σ)
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance instModuleComplexAssiamouaSpace [Fact (1 ≤ p)] :
    Module ℂ (AssiamouaSpace G A p) where
  one_smul φ := DFunLike.ext _ _ fun σ ↦ one_smul ℂ (φ σ)
  mul_smul a b φ := DFunLike.ext _ _ fun σ ↦ mul_smul a b (φ σ)
  smul_zero a := DFunLike.ext _ _ fun _ ↦ smul_zero a
  smul_add a φ₁ φ₂ := DFunLike.ext _ _ fun σ ↦ smul_add a (φ₁ σ) (φ₂ σ)
  add_smul a b φ := DFunLike.ext _ _ fun σ ↦ add_smul a b (φ σ)
  zero_smul φ := DFunLike.ext _ _ fun σ ↦ zero_smul ℂ (φ σ)

private noncomputable def assiamouaLinearEquivLp [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    AssiamouaSpace G A p ≃ₗ[ℂ]
      lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦ A) p where
  toFun φ := ⟨toLpRaw p φ.toFun, (memAssiamoua_iff_memℓp_toLpRaw hp φ.toFun).mp φ.memAssiamoua⟩
  invFun w := ⟨ofLpRaw p w, by
    rw [memAssiamoua_iff_memℓp_toLpRaw hp, toLpRaw_ofLpRaw]; exact lp.memℓp w⟩
  map_add' φ₁ φ₂ := by
    ext idx
    change toLpRaw p (φ₁.toFun + φ₂.toFun) idx = toLpRaw p φ₁.toFun idx + toLpRaw p φ₂.toFun idx
    simp only [toLpRaw, Pi.add_apply, add_apply, smul_add]
  map_smul' c φ := by
    ext idx
    change toLpRaw p (c • φ.toFun) idx = c • toLpRaw p φ.toFun idx
    simp only [toLpRaw, Pi.smul_apply, smul_apply]; exact smul_comm _ c _
  left_inv φ := DFunLike.ext _ _ fun σ ↦ congrFun (ofLpRaw_toLpRaw p φ.toFun) σ
  right_inv w := by ext idx; exact congrFun (toLpRaw_ofLpRaw p w) idx

private lemma norm_assiamouaLinearEquivLp [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaSpace G A p) :
    ‖assiamouaLinearEquivLp hp φ‖ =
      (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [lp.norm_eq_tsum_rpow hp_pos]
  exact congrArg (· ^ (1 / p.toReal)) (tsum_toLpRaw_rpow hp φ.toFun φ.memAssiamoua)

private noncomputable def assiamouaInftyLinearEquivLp :
    AssiamouaSpace G A ∞ ≃ₗ[ℂ] lp (fun σ : UnitaryDual G ↦ SesqMap (repSpace σ) A) ∞ where
  toFun φ := ⟨φ.toFun, memℓp_infty φ.memAssiamoua⟩
  invFun w := ⟨w, (memAssiamoua_top_iff _).mpr (lp.memℓp w).bddAbove⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := lp.ext rfl

private lemma norm_assiamouaInftyLinearEquivLp (φ : AssiamouaSpace G A ∞) :
    ‖assiamouaInftyLinearEquivLp φ‖ = ⨆ σ : UnitaryDual G, ‖φ σ‖ := by
  rw [lp.norm_eq_ciSup]; rfl

noncomputable instance instNormedAddCommGroupAssiamouaSpace [Fact (1 ≤ p)] :
    NormedAddCommGroup (AssiamouaSpace G A p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun φ :=
        if p = ∞ then ⨆ σ : UnitaryDual G, ‖φ σ‖
        else (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal) ^ (1 / p.toReal)
      map_zero' := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ← norm_assiamouaInftyLinearEquivLp, map_zero, norm_zero]
        · rw [ite_eq_right hp, ← norm_assiamouaLinearEquivLp hp, map_zero, norm_zero]
      neg' φ := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ite_eq_left rfl, ← norm_assiamouaInftyLinearEquivLp,
            ← norm_assiamouaInftyLinearEquivLp, map_neg, norm_neg]
        · rw [ite_eq_right hp, ite_eq_right hp, ← norm_assiamouaLinearEquivLp hp,
            ← norm_assiamouaLinearEquivLp hp, map_neg, norm_neg]
      add_le' φ₁ φ₂ := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← norm_assiamouaInftyLinearEquivLp,
            ← norm_assiamouaInftyLinearEquivLp, ← norm_assiamouaInftyLinearEquivLp, map_add]
          exact norm_add_le _ _
        · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, ← norm_assiamouaLinearEquivLp hp,
            ← norm_assiamouaLinearEquivLp hp, ← norm_assiamouaLinearEquivLp hp, map_add]
          exact norm_add_le _ _
      eq_zero_of_map_eq_zero' φ h0 := by
        rcases eq_or_ne p ∞ with rfl | hp
        · rw [ite_eq_left rfl, ← norm_assiamouaInftyLinearEquivLp, norm_eq_zero] at h0
          exact assiamouaInftyLinearEquivLp.injective (h0.trans (map_zero _).symm)
        · rw [ite_eq_right hp, ← norm_assiamouaLinearEquivLp hp, norm_eq_zero] at h0
          exact (assiamouaLinearEquivLp hp).injective (h0.trans (map_zero _).symm) }

/-- Exact norm formula on `AssiamouaSpace G A ∞`. -/
@[simp, grind =]
theorem norm_assiamouaSpace_top (φ : AssiamouaSpace G A ∞) :
    ‖φ‖ = ⨆ σ : UnitaryDual G, ‖φ σ‖ := rfl

/-- Exact norm formula on `AssiamouaSpace G A p` for `1 ≤ p < ∞`. -/
theorem norm_assiamouaSpace_of_ne_top [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaSpace G A p) :
    ‖φ‖ = (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal) ^ (1 / p.toReal) :=
  ite_eq_right hp

private lemma norm_assiamouaLinearEquivLp_eq_norm [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaSpace G A p) : ‖assiamouaLinearEquivLp hp φ‖ = ‖φ‖ :=
  (norm_assiamouaLinearEquivLp hp φ).trans (norm_assiamouaSpace_of_ne_top hp φ).symm

private lemma norm_assiamouaInftyLinearEquivLp_eq_norm (φ : AssiamouaSpace G A ∞) :
    ‖assiamouaInftyLinearEquivLp φ‖ = ‖φ‖ :=
  (norm_assiamouaInftyLinearEquivLp φ).trans (norm_assiamouaSpace_top φ).symm

noncomputable instance instNormedSpaceComplexAssiamouaSpace [Fact (1 ≤ p)] :
    NormedSpace ℂ (AssiamouaSpace G A p) where
  norm_smul_le c φ := by
    rcases eq_or_ne p ∞ with rfl | hp
    · rw [← norm_assiamouaInftyLinearEquivLp_eq_norm,
        ← norm_assiamouaInftyLinearEquivLp_eq_norm, map_smul]
      exact norm_smul_le c _
    · rw [← norm_assiamouaLinearEquivLp_eq_norm hp,
        ← norm_assiamouaLinearEquivLp_eq_norm hp, map_smul]
      exact norm_smul_le c _

/-- Linear isometric equivalence between `AssiamouaSpace G A p` ($1 \le p < \infty$) and the
weighted $\ell^p$ space on `Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)` sending `φ`
to `⟨σ, j, i⟩ ↦ (repDimNat σ : ℝ) ^ (1 / p.toReal) • φ σ (repBasis σ j) (repBasis σ i)`. -/
noncomputable def assiamouaEquivLp [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    AssiamouaSpace G A p ≃ₗᵢ[ℂ]
      lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦ A) p :=
  { assiamouaLinearEquivLp hp with norm_map' := norm_assiamouaLinearEquivLp_eq_norm hp }

/-- Coordinate evaluation of `assiamouaEquivLp`. -/
@[simp, grind =]
theorem assiamouaEquivLp_apply [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaSpace G A p) (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    assiamouaEquivLp hp φ ⟨σ, j, i⟩ =
      ((repDimNat σ : ℝ) ^ (1 / p.toReal)) • φ σ (repBasis σ j) (repBasis σ i) := by
  rw [assiamouaEquivLp]; rfl

/-- Basis evaluation of `(assiamouaEquivLp hp).symm`. -/
@[simp, grind =]
theorem assiamouaEquivLp_symm_apply_basis [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (w : lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦ A) p)
    (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    (assiamouaEquivLp hp).symm w σ (repBasis σ j) (repBasis σ i) =
      ((repDimNat σ : ℝ) ^ (1 / p.toReal))⁻¹ • w ⟨σ, j, i⟩ :=
  sesqMapOfMatrix_basis σ _ j i

/-- `p`-th power norm identity on `AssiamouaSpace G A p` for `1 ≤ p < ∞`. -/
theorem norm_assiamouaSpace_rpow_of_ne_top [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (φ : AssiamouaSpace G A p) :
    ‖φ‖ ^ p.toReal =
      ∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
        ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (repBasis σ j) (repBasis σ i)‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [← (assiamouaEquivLp hp).norm_map, lp.norm_rpow_eq_tsum hp_pos]
  exact tsum_toLpRaw_rpow hp φ.toFun φ.memAssiamoua

/-- Linear isometric equivalence between `AssiamouaSpace G A ∞` and
`lp (fun σ : UnitaryDual G ↦ SesqMap (repSpace σ) A) ∞`. -/
noncomputable def assiamouaInftyEquivLp :
    AssiamouaSpace G A ∞ ≃ₗᵢ[ℂ] lp (fun σ : UnitaryDual G ↦ SesqMap (repSpace σ) A) ∞ :=
  { assiamouaInftyLinearEquivLp with norm_map' := norm_assiamouaInftyLinearEquivLp_eq_norm }

/-- Pointwise evaluation of `assiamouaInftyEquivLp`. -/
@[simp, grind =]
theorem assiamouaInftyEquivLp_apply (φ : AssiamouaSpace G A ∞) (σ : UnitaryDual G) :
    assiamouaInftyEquivLp φ σ = φ σ := by
  rw [assiamouaInftyEquivLp]; rfl

/-- Pointwise evaluation of `assiamouaInftyEquivLp.symm`. -/
@[simp, grind =]
theorem assiamouaInftyEquivLp_symm_apply
    (w : lp (fun σ : UnitaryDual G ↦ SesqMap (repSpace σ) A) ∞) (σ : UnitaryDual G) :
    assiamouaInftyEquivLp.symm w σ = w σ := by
  rw [assiamouaInftyEquivLp]; rfl

/-- Pointwise norm bound `‖φ σ‖ ≤ ‖φ‖` for `φ : AssiamouaSpace G A ∞`. -/
theorem norm_apply_le_norm_top (φ : AssiamouaSpace G A ∞) (σ : UnitaryDual G) :
    ‖φ σ‖ ≤ ‖φ‖ := by
  rw [← assiamouaInftyEquivLp.norm_map, ← assiamouaInftyEquivLp_apply]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (assiamouaInftyEquivLp φ) σ

/-- Every Assiamoua space $\mathscr{S}_p(\widehat{G}, A)$ ($1 \le p \le \infty$) over a complex
Banach space `A` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceAssiamouaSpace [Fact (1 ≤ p)] [CompleteSpace A] :
    CompleteSpace (AssiamouaSpace G A p) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact (completeSpace_congr
      (e := (assiamouaInftyEquivLp (G := G) (A := A)).toLinearEquiv.toEquiv)
      (assiamouaInftyEquivLp (G := G) (A := A)).isometry.isUniformEmbedding).mpr inferInstance
  · exact (completeSpace_congr
      (e := (assiamouaEquivLp (G := G) (A := A) hp).toLinearEquiv.toEquiv)
      (assiamouaEquivLp (G := G) (A := A) hp).isometry.isUniformEmbedding).mpr inferInstance

end AssiamouaSpaceAPI

/-! ### The vanishing-at-infinity Assiamoua space $\mathscr{S}_0(\widehat{G}, A)$ -/

section AssiamouaZeroSpaceAPI

/-- The `ℂ`-linear subspace $\mathscr{S}_0(\widehat{G}, A)$ of `AssiamouaSpace G A ∞` consisting of
families `φ` that vanish at infinity on $\widehat{G}$ in the sense that `{σ | ε < ‖φ σ‖}` is finite
for every `ε > 0`. -/
noncomputable def assiamouaZeroSubmodule (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] : Submodule ℂ (AssiamouaSpace G A ∞) where
  carrier := {φ | ∀ ε : ℝ, 0 < ε → {σ : UnitaryDual G | ε < ‖φ σ‖}.Finite}
  zero_mem' ε hε := by
    refine Set.Finite.subset Set.finite_empty fun σ hσ ↦ ?_
    simp only [Set.mem_ofPred_eq, AssiamouaSpace.zero_apply, norm_zero] at hσ
    linarith
  add_mem' {φ₁ φ₂} h₁ h₂ ε hε := by
    refine ((h₁ (ε / 2) (half_pos hε)).union (h₂ (ε / 2) (half_pos hε))).subset fun σ hσ ↦ ?_
    simp only [Set.mem_ofPred_eq, AssiamouaSpace.add_apply] at hσ
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra! hle
    have htri : ‖φ₁ σ + φ₂ σ‖ ≤ ‖φ₁ σ‖ + ‖φ₂ σ‖ := norm_add_le _ _
    linarith [hle.1, hle.2]
  smul_mem' c {φ} hφ ε hε := by
    by_cases hc : c = 0
    · subst hc
      refine Set.Finite.subset Set.finite_empty fun σ hσ ↦ ?_
      simp only [Set.mem_ofPred_eq, zero_smul, AssiamouaSpace.zero_apply, norm_zero] at hσ
      linarith
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine (hφ (ε / ‖c‖) (div_pos hε hc_pos)).subset fun σ hσ ↦ ?_
      simp only [Set.mem_ofPred_eq, AssiamouaSpace.smul_apply, norm_smul] at hσ ⊢
      exact (div_lt_iff₀' hc_pos).mpr hσ

/-- Membership characterization for `assiamouaZeroSubmodule`. -/
@[simp, grind =]
lemma mem_assiamouaZeroSubmodule_iff {G A : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (φ : AssiamouaSpace G A ∞) :
    φ ∈ assiamouaZeroSubmodule G A ↔
      ∀ ε : ℝ, 0 < ε → {σ : UnitaryDual G | ε < ‖φ σ‖}.Finite :=
  Iff.rfl

/-- The subspace `assiamouaZeroSubmodule G A` is closed in `AssiamouaSpace G A ∞`. -/
theorem isClosed_assiamouaZeroSubmodule (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] :
    IsClosed (assiamouaZeroSubmodule G A : Set (AssiamouaSpace G A ∞)) := by
  rw [← closure_subset_iff_isClosed]
  intro φ hφ ε hε
  obtain ⟨ψ, hψ_mem, hdist⟩ := Metric.mem_closure_iff.mp hφ (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hdist
  refine (hψ_mem (ε / 2) (half_pos hε)).subset fun σ hσ ↦ ?_
  rw [Set.mem_ofPred_eq] at hσ ⊢
  by_contra! hle
  have hdiff : ‖(φ - ψ) σ‖ ≤ ‖φ - ψ‖ := norm_apply_le_norm_top (φ - ψ) σ
  have htri : ‖φ σ‖ ≤ ‖(φ - ψ) σ‖ + ‖ψ σ‖ := by
    simpa [AssiamouaSpace.sub_apply] using norm_add_le ((φ - ψ) σ) (ψ σ)
  linarith

/-- The Banach space $\mathscr{S}_0(\widehat{G}, A)$ of sesquilinear-map families on $\widehat{G}$
vanishing at infinity, realized as the closed submodule `assiamouaZeroSubmodule G A` of
`AssiamouaSpace G A ∞`. -/
abbrev AssiamouaZeroSpace (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  ↥(assiamouaZeroSubmodule G A)

/-- When `A` is complete, `AssiamouaZeroSpace G A` is a complete normed space. -/
instance instCompleteSpaceAssiamouaZeroSpace {G A : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] :
    CompleteSpace (AssiamouaZeroSpace G A) :=
  (isClosed_assiamouaZeroSubmodule G A).completeSpace_coe

end AssiamouaZeroSpaceAPI

end Papers.arxiv_2410_15211
