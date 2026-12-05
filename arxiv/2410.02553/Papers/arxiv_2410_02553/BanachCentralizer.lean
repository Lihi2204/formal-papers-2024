module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi,
   "Jordan left $\alpha$-centralizer on certain algebras", arXiv:2410.02553,
   https://arxiv.org/abs/2410.02553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02553.AlgebraCentralizer
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ApproximateUnit

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Algebra.Arens.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Jordan Left $\alpha$-Centralizers on Banach and $C^*$-Algebras

This module formalizes Section 2 (Theorem 2.4, Corollary 2.5, and Proposition 2.6) of Eisaei,
Mehdipour, and Moghimi, *Jordan left $\alpha$-centralizer on certain algebras*
(`arXiv:2410.02553`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_02553.HasBoundedApproxIdentity`,
  `Papers.arxiv_2410_02553.hasBoundedApproxIdentity_iff`: bounded approximate identity filters
  on normed algebras.
- `Papers.arxiv_2410_02553.hasBoundedApproxIdentity_cstar`,
  `Papers.arxiv_2410_02553.exists_hasBoundedApproxIdentity_cstar`: every non-unital
  $C^*$-algebra admits a bounded approximate identity.
- `Papers.arxiv_2410_02553.IsJordanLeftAlphaCentralizer.map_triple_add`: symmetric
  triple-product identity `T (x * y * z + z * y * x) = T x * α y * α z + T z * α y * α x`.
- `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_hasBoundedApproxIdentity`,
  `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_hasBoundedApproxIdentity_algHom`:
  every continuous Jordan left $\alpha$-centralizer on a Banach algebra over `ℝ` or `ℂ` with a
  bounded approximate identity is a left $\alpha$-centralizer, proved non-circularly via a
  weak* cluster point in the bidual equipped with the first Arens product.
- `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_isApproximateUnit`: general direct
  approximate-unit variant over any nontrivially normed field with `2 ≠ 0`.
- `Papers.arxiv_2410_02553.isLeftAlphaCentralizer_of_nonUnitalCStarAlgebra`: specialization to
  non-unital $C^*$-algebras.
- `Papers.arxiv_2410_02553.exists_nonzero_compact_isJordanLeftCentralizer_iff`,
  `Papers.arxiv_2410_02553.exists_nonzero_compact_isJordanLeftCentralizer_add_iff`:
  equivalence of existence of nonzero compact Jordan left centralizers and Jordan left
  $\alpha$-centralizers on unital Banach algebras for surjective continuous homomorphisms
  $\alpha$.
- `Papers.arxiv_2410_02553.matrixWitnessAlpha`,
  `Papers.arxiv_2410_02553.matrixWitnessCentralizer`,
  `Papers.arxiv_2410_02553.matrixWitness_joint`: joint non-vacuity witness on
  `Matrix (Fin 2) (Fin 2) ℂ`.

## Source correspondence

- `main.tex`:
  - Section 2, Theorem 2.4:
    `isLeftAlphaCentralizer_of_hasBoundedApproxIdentity`,
    `isLeftAlphaCentralizer_of_hasBoundedApproxIdentity_algHom`.
  - Section 2, Corollary 2.5: `isLeftAlphaCentralizer_of_nonUnitalCStarAlgebra`.
  - Section 2, Proposition 2.6:
    `exists_nonzero_compact_isJordanLeftCentralizer_iff`,
    `exists_nonzero_compact_isJordanLeftCentralizer_add_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2410_02553

open Filter Topology Metric

/-! ### 1. Bounded approximate identities and $C^*$-algebra existence -/

section BoundedApproxIdentity

/-- A filter `l` on a normed algebra `A` is a *bounded approximate identity* if it is an
approximate unit (`Filter.IsApproximateUnit l`) that is eventually norm-bounded. -/
def HasBoundedApproxIdentity {A : Type*} [TopologicalSpace A] [Mul A] [Norm A]
    (l : Filter A) : Prop :=
  l.IsApproximateUnit ∧ ∃ C : ℝ, ∀ᶠ e in l, ‖e‖ ≤ C

/-- Characterization of `HasBoundedApproxIdentity`. -/
@[simp, grind =]
theorem hasBoundedApproxIdentity_iff {A : Type*} [TopologicalSpace A] [Mul A] [Norm A]
    (l : Filter A) :
    HasBoundedApproxIdentity l ↔ l.IsApproximateUnit ∧ ∃ C : ℝ, ∀ᶠ e in l, ‖e‖ ≤ C :=
  Iff.rfl

/-- The canonical approximate unit `CStarAlgebra.approximateUnit A` in a non-unital
`C*`-algebra is a bounded approximate identity. -/
theorem hasBoundedApproxIdentity_cstar {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    HasBoundedApproxIdentity (CStarAlgebra.approximateUnit A) :=
  let h := CStarAlgebra.increasingApproximateUnit A
  ⟨h.toIsApproximateUnit, 1, h.eventually_norm⟩

/-- Every non-unital `C*`-algebra admits a bounded approximate identity, installing the canonical
spectral order locally. -/
theorem exists_hasBoundedApproxIdentity_cstar {A : Type*} [NonUnitalCStarAlgebra A] :
    ∃ l : Filter A, HasBoundedApproxIdentity l := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing (A := A)
  exact ⟨CStarAlgebra.approximateUnit A, hasBoundedApproxIdentity_cstar⟩

end BoundedApproxIdentity

/-! ### 2. Arens bidual centralizer theorem and $C^*$-algebra corollary -/

section BanachCentralizer

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

private noncomputable abbrev doubleDualIncl (𝕜 A : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] :
    A →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 A) :=
  NormedSpace.inclusionInDoubleDual 𝕜 A

private noncomputable abbrev bidualMap {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] (T : A →L[𝕜] A) :
    StrongDual 𝕜 (StrongDual 𝕜 A) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 A) :=
  ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)

private def toNonUnitalRingHom {𝕜 A : Type*} [Semiring 𝕜] [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] [Module 𝕜 A] (α : A →L[𝕜] A)
    (hα : ∀ x y : A, α (x * y) = α x * α y) : A →ₙ+* A where
  toFun := α
  map_zero' := α.map_zero
  map_add' := α.map_add
  map_mul' := hα

private def toNonUnitalAlgHom {𝕜 A : Type*} [CommSemiring 𝕜] [NonUnitalNonAssocSemiring A]
    [TopologicalSpace A] [Module 𝕜 A] (α : A →L[𝕜] A)
    (hα : ∀ x y : A, α (x * y) = α x * α y) : A →ₙₐ[𝕜] A where
  toFun := α
  map_zero' := α.map_zero
  map_add' := α.map_add
  map_smul' := α.map_smul
  map_mul' := hα

/-- Symmetric triple-product identity for Jordan left `α`-centralizers on a 2-torsion-free
associative ring: `T (x * y * z + z * y * x) = T x * α y * α z + T z * α y * α x`. -/
theorem IsJordanLeftAlphaCentralizer.map_triple_add {R : Type*} [NonUnitalRing R]
    [IsTwoTorsionFree R] {α : R →ₙ+* R} {T : R →+ R}
    (hT : IsJordanLeftAlphaCentralizer α T) (x y z : R) :
    T (x * y * z + z * y * x) = T x * α y * α z + T z * α y * α x := by
  have hxz := hT.map_mul_assoc (x + z) y
  have hlhs : T ((x + z) * y * (x + z)) =
      T (x * y * x) + T (x * y * z + z * y * x) + T (z * y * z) := by
    have hmul : (x + z) * y * (x + z) =
        x * y * x + (x * y * z + z * y * x) + z * y * z := by noncomm_ring
    rw [hmul, map_add, map_add]
  have hrhs : T (x + z) * α y * α (x + z) =
      T x * α y * α x + (T x * α y * α z + T z * α y * α x) + T z * α y * α z := by
    rw [map_add, map_add]
    noncomm_ring
  rw [hlhs, hrhs, hT.map_mul_assoc x y, hT.map_mul_assoc z y] at hxz
  exact add_left_cancel (add_right_cancel hxz)

private theorem exists_weakCluster_approxUnit
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    {l : Filter A} (hl : HasBoundedApproxIdentity l) :
    ∃ (u : WeakDual 𝕜 (StrongDual 𝕜 A)) (l' : Filter A), l'.NeBot ∧ l' ≤ l ∧
      Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
        l' (𝓝 u) := by
  classical
  have : l.NeBot := hl.1.neBot
  let ϕ : A → WeakDual 𝕜 (StrongDual 𝕜 A) :=
    fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e)
  obtain ⟨C, hC⟩ := hl.2
  let K : Set (WeakDual 𝕜 (StrongDual 𝕜 A)) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 A)) C
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall 0 C
  have hK_mem : Filter.map ϕ l ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [hC] with e he
    change StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e) ∈ K
    simp only [K, Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
    exact (NormedSpace.double_dual_bound 𝕜 A e).trans he
  obtain ⟨u, _, hu_cl⟩ := hK_cpt.exists_mapClusterPt hK_mem
  refine ⟨u, l ⊓ Filter.comap ϕ (𝓝 u), ?_, inf_le_left,
    Filter.tendsto_comap.mono_left inf_le_right⟩
  rw [Filter.inf_neBot_iff]
  intro s hs t ht
  obtain ⟨u₀, hu₀, hsub⟩ := Filter.mem_comap.mp ht
  obtain ⟨w, hw, e, he, rfl⟩ :=
    (clusterPt_iff_nonempty.mp hu_cl) hu₀ (Filter.image_mem_map hs)
  exact ⟨e, he, hsub hw⟩

private theorem tendsto_weakDual_bidual_map
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup A] [NormedSpace 𝕜 A]
    {l' : Filter A} {u : WeakDual 𝕜 (StrongDual 𝕜 A)}
    (hl'_u : Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
      l' (𝓝 u))
    (T : A →L[𝕜] A) :
    Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A (T e))) l'
      (𝓝 (StrongDual.toWeakDual
        (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) u.toStrongDual))) := by
  have hcont := (ContinuousLinearMap.continuous_toWeakDual_precomp_precomp T).tendsto u
  refine (hcont.comp hl'_u).congr fun e ↦ ?_
  change StrongDual.toWeakDual
    (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T)
      (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e)).toStrongDual) =
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A (T e))
  rw [StrongDual.toStrongDual_toWeakDual]
  congr 1

private theorem tendsto_weakDual_arensMul_right
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l' : Filter A} {u : WeakDual 𝕜 (StrongDual 𝕜 A)}
    (hl'_u : Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
      l' (𝓝 u))
    (α : A →L[𝕜] A) (w : A) :
    Tendsto
      (fun e ↦ StrongDual.toWeakDual
        (TauCeti.arensMul 𝕜 A (NormedSpace.inclusionInDoubleDual 𝕜 A w)
          (NormedSpace.inclusionInDoubleDual 𝕜 A (α e))))
      l'
      (𝓝 (StrongDual.toWeakDual
        (TauCeti.arensMul 𝕜 A (NormedSpace.inclusionInDoubleDual 𝕜 A w)
          (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 α)
            u.toStrongDual)))) := by
  let v : StrongDual 𝕜 (StrongDual 𝕜 A) := bidualMap α u.toStrongDual
  have hα := tendsto_weakDual_bidual_map hl'_u α
  have hc := (TauCeti.continuous_toWeakDual_arensMul_inclusionInDoubleDual_right
    (𝕜 := 𝕜) (A := A) w).tendsto v.toWeakDual
  refine (hc.comp hα).congr fun e ↦ ?_
  change StrongDual.toWeakDual
    (TauCeti.arensMul 𝕜 A (NormedSpace.inclusionInDoubleDual 𝕜 A w)
      (StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A (α e))).toStrongDual) = _
  rw [StrongDual.toStrongDual_toWeakDual]

private theorem arensMul_cluster_alpha_eq
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l l' : Filter A} (hl : l.IsApproximateUnit) (hl'_ne : l'.NeBot) (hl'_le : l' ≤ l)
    {u : WeakDual 𝕜 (StrongDual 𝕜 A)}
    (hl'_u : Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
      l' (𝓝 u))
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y) (z : A) :
    TauCeti.arensMul 𝕜 A
      (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 α) u.toStrongDual)
      (NormedSpace.inclusionInDoubleDual 𝕜 A (α z)) =
      NormedSpace.inclusionInDoubleDual 𝕜 A (α z) := by
  have : l'.NeBot := hl'_ne
  let j := doubleDualIncl 𝕜 A
  let v : StrongDual 𝕜 (StrongDual 𝕜 A) := bidualMap α u.toStrongDual
  have h1 :
      Tendsto (fun e ↦ StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (α e)) (j (α z)))) l'
        (𝓝 (StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A v (j (α z))))) := by
    have hc := (TauCeti.continuous_toWeakDual_arensMul_left (𝕜 := 𝕜) (A := A)
      (j (α z))).tendsto v.toWeakDual
    refine (hc.comp (tendsto_weakDual_bidual_map hl'_u α)).congr fun e ↦ ?_
    simp [StrongDual.toStrongDual_toWeakDual]; rfl
  have h2 :
      Tendsto (fun e ↦ StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (α e)) (j (α z)))) l'
        (𝓝 (StrongDual.toWeakDual (j (α z)))) := by
    have hj_cont : Continuous (fun a : A ↦ StrongDual.toWeakDual (j a)) :=
      NormedSpace.Dual.toWeakDual_continuous.comp j.continuous
    have ht :=
      ((hj_cont.comp α.continuous).tendsto z).comp ((hl.tendsto_mul_right z).mono_left hl'_le)
    refine ht.congr fun e ↦ ?_
    change StrongDual.toWeakDual (j (α (e * z))) = _
    rw [hα e z, ← TauCeti.arensMul_inclusionInDoubleDual]
  exact StrongDual.toWeakDual.injective (tendsto_nhds_unique h1 h2)

private theorem two_inclusion_map_eq_arensMul_add
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l l' : Filter A} (hl : l.IsApproximateUnit) (hl'_ne : l'.NeBot) (hl'_le : l' ≤ l)
    {u : WeakDual 𝕜 (StrongDual 𝕜 A)}
    (hl'_u : Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
      l' (𝓝 u))
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) (a : A) :
    NormedSpace.inclusionInDoubleDual 𝕜 A (T a) +
        NormedSpace.inclusionInDoubleDual 𝕜 A (T a) =
      TauCeti.arensMul 𝕜 A
          (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) u.toStrongDual)
          (NormedSpace.inclusionInDoubleDual 𝕜 A (α a)) +
        TauCeti.arensMul 𝕜 A (NormedSpace.inclusionInDoubleDual 𝕜 A (T a))
          (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 α) u.toStrongDual) := by
  have : l'.NeBot := hl'_ne
  let j := doubleDualIncl 𝕜 A
  let T2 := bidualMap T
  let α2 := bidualMap α
  have hj_cont : Continuous (fun w : A ↦ StrongDual.toWeakDual (j w)) :=
    NormedSpace.Dual.toWeakDual_continuous.comp j.continuous
  have hLHS :
      Tendsto (fun e ↦ StrongDual.toWeakDual (j (T (a * e + e * a)))) l'
        (𝓝 (StrongDual.toWeakDual (j (T a) + j (T a)))) := by
    have hsum : Tendsto (fun e ↦ a * e + e * a) l' (𝓝 (a + a)) :=
      ((hl.tendsto_mul_left a).mono_left hl'_le).add
        ((hl.tendsto_mul_right a).mono_left hl'_le)
    have ht := (hj_cont.comp T.continuous).tendsto (a + a) |>.comp hsum
    dsimp only [Function.comp_def] at ht
    have h2 : StrongDual.toWeakDual (j (T (a + a))) =
        StrongDual.toWeakDual (j (T a) + j (T a)) := by rw [map_add, map_add]
    rw [h2] at ht
    exact ht
  have hRHS1 := tendsto_weakDual_arensMul_right hl'_u α (T a)
  have hRHS2 :
      Tendsto (fun e ↦ StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T e)) (j (α a)))) l'
        (𝓝 (StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α a))))) := by
    have hc := (TauCeti.continuous_toWeakDual_arensMul_left (𝕜 := 𝕜) (A := A)
      (j (α a))).tendsto (T2 u.toStrongDual).toWeakDual
    refine (hc.comp (tendsto_weakDual_bidual_map hl'_u T)).congr fun e ↦ ?_
    simp [StrongDual.toStrongDual_toWeakDual]; rfl
  have hRHS :
      Tendsto (fun e ↦ StrongDual.toWeakDual (j (T (a * e + e * a)))) l'
        (𝓝 (StrongDual.toWeakDual
          (TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α a)) +
            TauCeti.arensMul 𝕜 A (j (T a)) (α2 u.toStrongDual)))) := by
    have hadd := hRHS2.add hRHS1
    have hsum_target :
        StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α a))) +
          StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T a)) (α2 u.toStrongDual)) =
        StrongDual.toWeakDual
          (TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α a)) +
            TauCeti.arensMul 𝕜 A (j (T a)) (α2 u.toStrongDual)) := (map_add _ _ _).symm
    rw [hsum_target] at hadd
    refine hadd.congr fun e ↦ ?_
    have ham := IsJordanLeftAlphaCentralizer.map_mul_add_mul
      (α := toNonUnitalRingHom α hα) (T := (T : A →+ A)) (fun w ↦ hT w) a e
    change T (a * e + e * a) = T a * α e + T e * α a at ham
    change StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T e)) (j (α a))) +
        StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T a)) (j (α e))) =
      StrongDual.toWeakDual (j (T (a * e + e * a)))
    rw [← map_add, TauCeti.arensMul_inclusionInDoubleDual,
      TauCeti.arensMul_inclusionInDoubleDual, ← map_add, add_comm (T e * α a), ← ham]
  exact StrongDual.toWeakDual.injective (tendsto_nhds_unique hLHS hRHS)

private theorem arensMul_T2_cluster_alpha_mul
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l l' : Filter A} (hl : l.IsApproximateUnit) (hl'_ne : l'.NeBot) (hl'_le : l' ≤ l)
    {u : WeakDual 𝕜 (StrongDual 𝕜 A)}
    (hl'_u : Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
      l' (𝓝 u))
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) (a b : A) :
    TauCeti.arensMul 𝕜 A
      (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 T) u.toStrongDual)
      (NormedSpace.inclusionInDoubleDual 𝕜 A (α (a * b))) =
      NormedSpace.inclusionInDoubleDual 𝕜 A (T a * α b) := by
  let j := doubleDualIncl 𝕜 A
  let T2 := bidualMap T
  let α2 := bidualMap α
  have h1 : TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α a)) =
      j (T a) + j (T a) - TauCeti.arensMul 𝕜 A (j (T a)) (α2 u.toStrongDual) :=
    eq_sub_of_add_eq (two_inclusion_map_eq_arensMul_add hl hl'_ne hl'_le hl'_u hα hT a).symm
  have hv := arensMul_cluster_alpha_eq hl hl'_ne hl'_le hl'_u hα b
  calc
    TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α (a * b)))
        = TauCeti.arensMul 𝕜 A (T2 u.toStrongDual)
            (TauCeti.arensMul 𝕜 A (j (α a)) (j (α b))) := by
          rw [hα a b, TauCeti.arensMul_inclusionInDoubleDual]
    _ = TauCeti.arensMul 𝕜 A (TauCeti.arensMul 𝕜 A (T2 u.toStrongDual) (j (α a))) (j (α b)) :=
        (TauCeti.arensMul_assoc _ _ _).symm
    _ = TauCeti.arensMul 𝕜 A
          (j (T a) + j (T a) - TauCeti.arensMul 𝕜 A (j (T a)) (α2 u.toStrongDual))
          (j (α b)) := by rw [h1]
    _ = (TauCeti.arensMul 𝕜 A (j (T a)) (j (α b)) +
          TauCeti.arensMul 𝕜 A (j (T a)) (j (α b))) -
          TauCeti.arensMul 𝕜 A
            (TauCeti.arensMul 𝕜 A (j (T a)) (α2 u.toStrongDual)) (j (α b)) := by
        rw [map_sub, map_add, sub_apply, add_apply]
    _ = (j (T a * α b) + j (T a * α b)) -
          TauCeti.arensMul 𝕜 A
            (j (T a)) (TauCeti.arensMul 𝕜 A (α2 u.toStrongDual) (j (α b))) := by
        rw [TauCeti.arensMul_inclusionInDoubleDual, TauCeti.arensMul_assoc]
    _ = (j (T a * α b) + j (T a * α b)) - j (T a * α b) := by
        rw [hv, TauCeti.arensMul_inclusionInDoubleDual]
    _ = j (T a * α b) := add_sub_cancel_right _ _

private theorem arensMul_map_mul_alpha_cluster
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l l' : Filter A} (hl : l.IsApproximateUnit) (hl'_ne : l'.NeBot) (hl'_le : l' ≤ l)
    {u : WeakDual 𝕜 (StrongDual 𝕜 A)}
    (hl'_u : Tendsto (fun e ↦ StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 A e))
      l' (𝓝 u))
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) (x y : A) :
    TauCeti.arensMul 𝕜 A (NormedSpace.inclusionInDoubleDual 𝕜 A (T x * α y))
        (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.precomp 𝕜 α) u.toStrongDual) =
      NormedSpace.inclusionInDoubleDual 𝕜 A (T x * α y) := by
  have : l'.NeBot := hl'_ne
  have : IsTwoTorsionFree A := isTwoTorsionFree_of_module_field (𝕜 := 𝕜)
  let j := doubleDualIncl 𝕜 A
  let T2 := bidualMap T
  let α2 := bidualMap α
  let αRing : A →ₙ+* A := toNonUnitalRingHom α hα
  have hT_ring : IsJordanLeftAlphaCentralizer αRing (T : A →+ A) := fun w ↦ hT w
  have hj_cont : Continuous (fun w : A ↦ StrongDual.toWeakDual (j w)) :=
    NormedSpace.Dual.toWeakDual_continuous.comp j.continuous
  have hLHS :
      Tendsto (fun e ↦ StrongDual.toWeakDual (j (T (x * y * e + e * y * x)))) l'
        (𝓝 (StrongDual.toWeakDual (j (T x * α y) + j (T y * α x)))) := by
    have hmul : Tendsto (fun e ↦ x * y * e + e * y * x) l' (𝓝 (x * y + y * x)) := by
      have h1 := (hl.tendsto_mul_left (x * y)).mono_left hl'_le
      have h2 : Tendsto (fun e ↦ e * y * x) l' (𝓝 (y * x)) := by
        simpa only [mul_assoc] using (hl.tendsto_mul_right (y * x)).mono_left hl'_le
      exact h1.add h2
    have ht := (hj_cont.comp T.continuous).tendsto (x * y + y * x) |>.comp hmul
    dsimp only [Function.comp_def] at ht
    have hsum :
        StrongDual.toWeakDual (j (T (x * y + y * x))) =
          StrongDual.toWeakDual (j (T x * α y) + j (T y * α x)) := by
      have h0 := hT_ring.map_mul_add_mul x y
      change T (x * y + y * x) = T x * α y + T y * α x at h0
      rw [h0, map_add]
    rw [hsum] at ht
    exact ht
  have hRHS1 := tendsto_weakDual_arensMul_right hl'_u α (T x * α y)
  have hRHS2 :
      Tendsto (fun e ↦ StrongDual.toWeakDual
          (TauCeti.arensMul 𝕜 A (j (T e)) (j (α (y * x))))) l'
        (𝓝 (StrongDual.toWeakDual (j (T y * α x)))) := by
    have hc := (TauCeti.continuous_toWeakDual_arensMul_left (𝕜 := 𝕜) (A := A)
      (j (α (y * x)))).tendsto (T2 u.toStrongDual).toWeakDual
    have ht := hc.comp (tendsto_weakDual_bidual_map hl'_u T)
    rw [StrongDual.toStrongDual_toWeakDual,
      arensMul_T2_cluster_alpha_mul hl hl'_ne hl'_le hl'_u hα hT y x] at ht
    refine ht.congr fun e ↦ ?_
    simp [StrongDual.toStrongDual_toWeakDual]; rfl
  have hRHS :
      Tendsto (fun e ↦ StrongDual.toWeakDual (j (T (x * y * e + e * y * x)))) l'
        (𝓝 (StrongDual.toWeakDual
          (TauCeti.arensMul 𝕜 A (j (T x * α y)) (α2 u.toStrongDual) + j (T y * α x)))) := by
    have hadd := hRHS1.add hRHS2
    have hsum_target :
        StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T x * α y)) (α2 u.toStrongDual)) +
          StrongDual.toWeakDual (j (T y * α x)) =
        StrongDual.toWeakDual
          (TauCeti.arensMul 𝕜 A (j (T x * α y)) (α2 u.toStrongDual) + j (T y * α x)) :=
      (map_add _ _ _).symm
    rw [hsum_target] at hadd
    refine hadd.congr fun e ↦ ?_
    have htr := hT_ring.map_triple_add x y e
    change T (x * y * e + e * y * x) = T x * α y * α e + T e * α y * α x at htr
    change StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T x * α y)) (j (α e))) +
        StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j (T e)) (j (α (y * x)))) =
      StrongDual.toWeakDual (j (T (x * y * e + e * y * x)))
    rw [← map_add, TauCeti.arensMul_inclusionInDoubleDual,
      TauCeti.arensMul_inclusionInDoubleDual, ← map_add, hα y x,
      ← mul_assoc (T e) (α y) (α x), ← htr]
  exact (add_right_cancel (StrongDual.toWeakDual.injective (tendsto_nhds_unique hLHS hRHS))).symm

private theorem inclusionInDoubleDual_sub_eq_zero_of_hasBoundedApproxIdentity
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [NeZero (2 : 𝕜)]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l : Filter A} (hl : HasBoundedApproxIdentity l)
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) (x y : A) :
    NormedSpace.inclusionInDoubleDual 𝕜 A (T (x * y) - T x * α y) = 0 := by
  obtain ⟨u, l', hl'_ne, hl'_le, hl'_u⟩ := exists_weakCluster_approxUnit (𝕜 := 𝕜) (A := A) hl
  have : l'.NeBot := hl'_ne
  let j := doubleDualIncl 𝕜 A
  let v : StrongDual 𝕜 (StrongDual 𝕜 A) := bidualMap α u.toStrongDual
  let d : A := T (x * y) - T x * α y
  have htwo_d : j d + j d = TauCeti.arensMul 𝕜 A (j d) v := by
    have h1 := two_inclusion_map_eq_arensMul_add hl.1 hl'_ne hl'_le hl'_u hα hT (x * y)
    rw [arensMul_T2_cluster_alpha_mul hl.1 hl'_ne hl'_le hl'_u hα hT x y] at h1
    have hxy_v := arensMul_map_mul_alpha_cluster hl.1 hl'_ne hl'_le hl'_u hα hT x y
    have hjd : j d = j (T (x * y)) - j (T x * α y) := map_sub j _ _
    calc
      j d + j d = (j (T (x * y)) + j (T (x * y))) - (j (T x * α y) + j (T x * α y)) := by
          rw [hjd]; abel
      _ = (j (T x * α y) + TauCeti.arensMul 𝕜 A (j (T (x * y))) v) -
            (j (T x * α y) + j (T x * α y)) := by rw [h1]
      _ = TauCeti.arensMul 𝕜 A (j (T (x * y))) v - j (T x * α y) := by
          rw [add_sub_add_left_eq_sub]
      _ = TauCeti.arensMul 𝕜 A (j (T (x * y))) v - TauCeti.arensMul 𝕜 A (j (T x * α y)) v := by
          rw [hxy_v]
      _ = TauCeti.arensMul 𝕜 A (j d) v := by
          rw [← sub_apply, ← map_sub, hjd]
  have hd_mul_alpha (z : A) : j (d * α z) = 0 := by
    have hv := arensMul_cluster_alpha_eq hl.1 hl'_ne hl'_le hl'_u hα z
    have h1 : TauCeti.arensMul 𝕜 A (j d + j d) (j (α z)) = j (d * α z) + j (d * α z) := by
      rw [map_add, add_apply, TauCeti.arensMul_inclusionInDoubleDual]
    have h2 : TauCeti.arensMul 𝕜 A (j d + j d) (j (α z)) = j (d * α z) := by
      rw [htwo_d, TauCeti.arensMul_assoc, hv, TauCeti.arensMul_inclusionInDoubleDual]
    exact add_eq_left.mp (h1.symm.trans h2)
  have hdv_zero : TauCeti.arensMul 𝕜 A (j d) v = 0 := by
    have ht1 := tendsto_weakDual_arensMul_right hl'_u α d
    have ht2 :
        Tendsto (fun e ↦ StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j d) (j (α e)))) l'
          (𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 (StrongDual 𝕜 A)))) := by
      have hzero : (fun e ↦ StrongDual.toWeakDual (TauCeti.arensMul 𝕜 A (j d) (j (α e)))) =
          fun _ ↦ StrongDual.toWeakDual (0 : StrongDual 𝕜 (StrongDual 𝕜 A)) := by
        funext e
        rw [TauCeti.arensMul_inclusionInDoubleDual, hd_mul_alpha e]
      rw [hzero]
      exact tendsto_const_nhds
    exact StrongDual.toWeakDual.injective (tendsto_nhds_unique ht1 ht2)
  rw [hdv_zero] at htwo_d
  ext f
  have hf2 : (2 : 𝕜) * (j d f) = 0 := by
    have h0 := congrArg (fun g : StrongDual 𝕜 (StrongDual 𝕜 A) ↦ g f) htwo_d
    change j d f + j d f = 0 at h0
    rwa [← two_mul] at h0
  exact (mul_eq_zero.mp hf2).resolve_left (NeZero.ne 2)

/-- Every bounded Jordan left `α`-centralizer on a normed algebra over `ℝ` or `ℂ` possessing a
bounded approximate identity is a left `α`-centralizer, proved via a weak* cluster point in the
bidual equipped with the first Arens product. -/
theorem isLeftAlphaCentralizer_of_hasBoundedApproxIdentity
    {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l : Filter A} (hl : HasBoundedApproxIdentity l)
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) :
    IsLeftAlphaCentralizer α (T : A →+ A) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike (K := 𝕜) (E := 𝕜)
  intro x y
  have h0 := inclusionInDoubleDual_sub_eq_zero_of_hasBoundedApproxIdentity hl hα hT x y
  have h1 : (NormedSpace.inclusionInDoubleDualLi (E := A) 𝕜) (T (x * y) - T x * α y) =
      (NormedSpace.inclusionInDoubleDualLi (E := A) 𝕜) 0 := by
    rw [map_zero]
    exact h0
  exact sub_eq_zero.mp ((NormedSpace.inclusionInDoubleDualLi (E := A) 𝕜).injective h1)

/-- Convenience version of `isLeftAlphaCentralizer_of_hasBoundedApproxIdentity` taking a
continuous non-unital algebra endomorphism `α : A →ₙₐ[𝕜] A`. -/
theorem isLeftAlphaCentralizer_of_hasBoundedApproxIdentity_algHom
    {𝕜 A : Type*} [RCLike 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    {l : Filter A} (hl : HasBoundedApproxIdentity l)
    {α : A →ₙₐ[𝕜] A} (hα : Continuous α)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) :
    IsLeftAlphaCentralizer α (T : A →+ A) := by
  let αL : A →L[𝕜] A :=
    { toFun := α
      map_add' := map_add α
      map_smul' := map_smul α
      cont := hα }
  exact isLeftAlphaCentralizer_of_hasBoundedApproxIdentity hl (α := αL)
    (fun x y ↦ map_mul α x y) hT

/-- Direct approximate-unit variant over any nontrivially normed field with `2 ≠ 0`, requiring
neither `RCLike` nor boundedness of the approximate unit. -/
theorem isLeftAlphaCentralizer_of_isApproximateUnit
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    {l : Filter A} (hl : l.IsApproximateUnit)
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[𝕜] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) :
    IsLeftAlphaCentralizer α (T : A →+ A) := by
  have : l.NeBot := hl.neBot
  have : IsTwoTorsionFree A := isTwoTorsionFree_of_module_field (𝕜 := 𝕜)
  let αRing : A →ₙ+* A := toNonUnitalRingHom α hα
  have hT_ring : IsJordanLeftAlphaCentralizer αRing (T : A →+ A) := fun a ↦ hT a
  have hTe_triple (a b : A) :
      Tendsto (fun e ↦ T e * α a * α b) l (𝓝 (T a * α b)) := by
    have h1 : Tendsto (fun e ↦ T (a * e + e * a) * α b) l (𝓝 ((T a + T a) * α b)) := by
      have hsum := (hl.tendsto_mul_left a).add (hl.tendsto_mul_right a)
      have hTsum := (T.continuous.tendsto (a + a)).comp hsum
      rw [map_add] at hTsum
      exact hTsum.mul_const (α b)
    have h2 : Tendsto (fun e ↦ T a * α (e * b)) l (𝓝 (T a * α b)) :=
      tendsto_const_nhds.mul ((α.continuous.tendsto b).comp (hl.tendsto_mul_right b))
    have hdiff := h1.sub h2
    have hlim : (T a + T a) * α b - T a * α b = T a * α b := by noncomm_ring
    rw [hlim] at hdiff
    refine hdiff.congr fun e ↦ ?_
    have ham := hT_ring.map_mul_add_mul a e
    change T (a * e + e * a) = T a * α e + T e * α a at ham
    change T (a * e + e * a) * α b - T a * α (e * b) = T e * α a * α b
    rw [ham, add_mul, mul_assoc, ← hα e b]
    exact add_sub_cancel_left _ _
  intro x y
  have hxy_e : Tendsto (fun e ↦ T x * α y * α e) l (𝓝 (T x * α y)) := by
    have h1 : Tendsto (fun e ↦ T (x * y * e + e * y * x)) l (𝓝 (T x * α y + T y * α x)) := by
      have hmul : Tendsto (fun e ↦ x * y * e + e * y * x) l (𝓝 (x * y + y * x)) := by
        have hL := hl.tendsto_mul_left (x * y)
        have hR : Tendsto (fun e ↦ e * y * x) l (𝓝 (y * x)) := by
          simpa only [mul_assoc] using hl.tendsto_mul_right (y * x)
        exact hL.add hR
      have hTmul := (T.continuous.tendsto (x * y + y * x)).comp hmul
      have hsum : T (x * y + y * x) = T x * α y + T y * α x := hT_ring.map_mul_add_mul x y
      rw [hsum] at hTmul
      exact hTmul
    have hdiff := h1.sub (hTe_triple y x)
    rw [add_sub_cancel_right] at hdiff
    refine hdiff.congr fun e ↦ ?_
    have htr := hT_ring.map_triple_add x y e
    change T (x * y * e + e * y * x) = T x * α y * α e + T e * α y * α x at htr
    change T (x * y * e + e * y * x) - T e * α y * α x = T x * α y * α e
    rw [htr, add_sub_cancel_right]
  have hTxy_e :
      Tendsto (fun e ↦ T (x * y) * α e) l (𝓝 (T (x * y) + T (x * y) - T x * α y)) := by
    have h1 :
        Tendsto (fun e ↦ T ((x * y) * e + e * (x * y))) l (𝓝 (T (x * y) + T (x * y))) := by
      have hsum := (hl.tendsto_mul_left (x * y)).add (hl.tendsto_mul_right (x * y))
      have hTsum := (T.continuous.tendsto (x * y + x * y)).comp hsum
      rw [map_add] at hTsum
      exact hTsum
    have hdiff := h1.sub (hTe_triple x y)
    refine hdiff.congr fun e ↦ ?_
    have ham := hT_ring.map_mul_add_mul (x * y) e
    change T ((x * y) * e + e * (x * y)) = T (x * y) * α e + T e * α (x * y) at ham
    change T ((x * y) * e + e * (x * y)) - T e * α x * α y = T (x * y) * α e
    rw [ham, hα x y, ← mul_assoc (T e), add_sub_cancel_right]
  let d : A := T (x * y) - T x * α y
  have hd_e : Tendsto (fun e ↦ d * α e) l (𝓝 (2 • d)) := by
    have hdiff := hTxy_e.sub hxy_e
    have hlim : (T (x * y) + T (x * y) - T x * α y) - T x * α y = 2 • d := by
      dsimp only [d]
      rw [two_nsmul]
      abel
    rw [hlim] at hdiff
    refine hdiff.congr fun e ↦ ?_
    dsimp only [d]
    exact (sub_mul _ _ _).symm
  have hd_mul_alpha (z : A) : d * α z = 0 := by
    have hL : Tendsto (fun e ↦ d * α e * α z) l (𝓝 (2 • (d * α z))) := by
      simpa only [two_nsmul, add_mul] using hd_e.mul_const (α z)
    have hR : Tendsto (fun e ↦ d * α e * α z) l (𝓝 (d * α z)) := by
      have ht := (tendsto_const_nhds (x := d)).mul
        ((α.continuous.tendsto z).comp (hl.tendsto_mul_right z))
      refine ht.congr fun e ↦ ?_
      change d * α (e * z) = d * α e * α z
      rw [hα e z, mul_assoc]
    have hdouble : 2 • (d * α z) = d * α z := tendsto_nhds_unique hL hR
    rw [two_nsmul] at hdouble
    exact add_eq_left.mp hdouble
  have hd_zero_lim : Tendsto (fun e ↦ d * α e) l (𝓝 0) := by
    have hzero : (fun e ↦ d * α e) = fun _ ↦ 0 := funext hd_mul_alpha
    rw [hzero]
    exact tendsto_const_nhds
  have h2d : 2 • d = 0 := tendsto_nhds_unique hd_e hd_zero_lim
  exact sub_eq_zero.mp (eq_zero_of_two_nsmul_eq_zero h2d)

/-- Every bounded Jordan left `α`-centralizer on a non-unital `C*`-algebra for a continuous
`ℂ`-linear endomorphism `α` is a left `α`-centralizer. -/
theorem isLeftAlphaCentralizer_of_nonUnitalCStarAlgebra
    {A : Type*} [NonUnitalCStarAlgebra A]
    {α : A →L[ℂ] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →L[ℂ] A} (hT : IsJordanLeftAlphaCentralizer α (T : A →+ A)) :
    IsLeftAlphaCentralizer α (T : A →+ A) := by
  obtain ⟨l, hl⟩ := exists_hasBoundedApproxIdentity_cstar (A := A)
  exact isLeftAlphaCentralizer_of_hasBoundedApproxIdentity hl hα hT

end BanachCentralizer

/-! ### 3. Compact Jordan left $\alpha$-centralizers on unital Banach algebras -/

section CompactCentralizer

private noncomputable def unitalJordanToCLM {𝕜 A : Type*} [NontriviallyNormedField 𝕜]
    [NeZero (2 : 𝕜)] [NormedRing A] [NormedAlgebra 𝕜 A]
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    {T : A →+ A} (hT : IsJordanLeftAlphaCentralizer α T) : A →L[𝕜] A where
  toFun := T
  map_add' := T.map_add
  map_smul' c x := by
    let αAlg : A →ₙₐ[𝕜] A := toNonUnitalAlgHom α hα
    have hT' : IsJordanLeftAlphaCentralizer αAlg T := fun y ↦ hT y
    have h1 := eq_mul_of_isJordanLeftAlphaCentralizer_unital hT' (c • x)
    have h2 := eq_mul_of_isJordanLeftAlphaCentralizer_unital hT' x
    simp only [RingHom.id_apply]
    rw [h1, h2]
    change T 1 * α (c • x) = c • (T 1 * α x)
    rw [map_smul, mul_smul_comm]
  cont := by
    let αAlg : A →ₙₐ[𝕜] A := toNonUnitalAlgHom α hα
    have hT' : IsJordanLeftAlphaCentralizer αAlg T := fun y ↦ hT y
    exact continuous_of_isJordanLeftAlphaCentralizer_of_unital_normedAlgebra α.continuous hT'

/-- On a unital Banach algebra `A` over a nontrivially normed field with `2 ≠ 0`, a continuous
surjective algebra endomorphism `α` admits a nonzero compact Jordan left `α`-centralizer if and
only if `A` admits a nonzero compact Jordan left centralizer. -/
theorem exists_nonzero_compact_isJordanLeftCentralizer_iff
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    (hsurj : Function.Surjective α) :
    (∃ T : A →L[𝕜] A, T ≠ 0 ∧ IsCompactOperator T ∧
        IsJordanLeftAlphaCentralizer id (T : A →+ A)) ↔
      (∃ T : A →L[𝕜] A, T ≠ 0 ∧ IsCompactOperator T ∧
        IsJordanLeftAlphaCentralizer α (T : A →+ A)) := by
  constructor
  · rintro ⟨T, hT_ne, hT_cpt, hT⟩
    refine ⟨T.comp α, ?_, hT_cpt.comp_clm α, ?_⟩
    · intro hzero
      obtain ⟨a₀, ha₀⟩ := DFunLike.ne_iff.mp hT_ne
      obtain ⟨x₀, rfl⟩ := hsurj a₀
      exact ha₀ (DFunLike.congr_fun hzero x₀)
    · intro x
      change T (α (x * x)) = T (α x) * α x
      rw [hα x x]
      exact hT (α x)
  · rintro ⟨T, hT_ne, hT_cpt, hT⟩
    let αAlg : A →ₙₐ[𝕜] A := toNonUnitalAlgHom α hα
    have hT' : IsJordanLeftAlphaCentralizer αAlg (T : A →+ A) := fun y ↦ hT y
    have hT_eq : ∀ x : A, T x = T 1 * α x :=
      eq_mul_of_isJordanLeftAlphaCentralizer_unital hT'
    let S : A →L[𝕜] A :=
      { toFun := fun x ↦ T 1 * x
        map_add' := fun x y ↦ mul_add (T 1) x y
        map_smul' := fun c x ↦ mul_smul_comm c (T 1) x
        cont := continuous_const.mul continuous_id }
    refine ⟨S, ?_, ?_, ?_⟩
    · intro hzero
      apply hT_ne
      ext x
      have hT1 : T 1 = 0 := by
        simpa [S] using DFunLike.congr_fun hzero 1
      simp [hT_eq x, hT1]
    · obtain ⟨C, hC_pos, hpre⟩ := α.exists_preimage_norm_le hsurj
      obtain ⟨K, hK_cpt, hTK⟩ :=
        IsCompactOperator.image_closedBall_subset_compact (f := (T : A →ₗ[𝕜] A)) hT_cpt C
      refine (isCompactOperator_iff_image_closedBall_subset_compact
        (f := (S : A →ₗ[𝕜] A)) zero_lt_one).mpr ⟨K, hK_cpt, ?_⟩
      rintro z ⟨y, hy, rfl⟩
      obtain ⟨x, rfl, hx⟩ := hpre y
      have hx_mem : x ∈ closedBall (0 : A) C := by
        rw [mem_closedBall_zero_iff] at hy ⊢
        exact hx.trans (by simpa using mul_le_mul_of_nonneg_left hy hC_pos.le)
      exact hTK ⟨x, hx_mem, hT_eq x⟩
    · intro x
      change T 1 * (x * x) = (T 1 * x) * x
      exact (mul_assoc (T 1) x x).symm

/-- Additive-map formulation of `exists_nonzero_compact_isJordanLeftCentralizer_iff`, upgrading
any additive Jordan left `α`-centralizer on a unital Banach algebra to a continuous linear
operator. -/
theorem exists_nonzero_compact_isJordanLeftCentralizer_add_iff
    {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NeZero (2 : 𝕜)]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]
    {α : A →L[𝕜] A} (hα : ∀ x y : A, α (x * y) = α x * α y)
    (hsurj : Function.Surjective α) :
    (∃ T : A →+ A, T ≠ 0 ∧ IsCompactOperator (T : A → A) ∧
        IsJordanLeftAlphaCentralizer id T) ↔
      (∃ T : A →+ A, T ≠ 0 ∧ IsCompactOperator (T : A → A) ∧
        IsJordanLeftAlphaCentralizer α T) := by
  have hiff := exists_nonzero_compact_isJordanLeftCentralizer_iff hα hsurj
  constructor
  · rintro ⟨T, hT_ne, hT_cpt, hT⟩
    let T_clm : A →L[𝕜] A :=
      unitalJordanToCLM (α := ContinuousLinearMap.id 𝕜 A) (fun _ _ ↦ rfl) hT
    have hT_clm_ne : T_clm ≠ 0 := by
      intro hzero
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hT_ne
      exact hx (DFunLike.congr_fun hzero x)
    obtain ⟨S, hS_ne, hS_cpt, hS⟩ := hiff.mp ⟨T_clm, hT_clm_ne, hT_cpt, hT⟩
    refine ⟨(S : A →+ A), ?_, hS_cpt, hS⟩
    intro hzero
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hS_ne
    exact hx (DFunLike.congr_fun hzero x)
  · rintro ⟨T, hT_ne, hT_cpt, hT⟩
    let T_clm : A →L[𝕜] A := unitalJordanToCLM hα hT
    have hT_clm_ne : T_clm ≠ 0 := by
      intro hzero
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hT_ne
      exact hx (DFunLike.congr_fun hzero x)
    obtain ⟨S, hS_ne, hS_cpt, hS⟩ := hiff.mpr ⟨T_clm, hT_clm_ne, hT_cpt, hT⟩
    refine ⟨(S : A →+ A), ?_, hS_cpt, hS⟩
    intro hzero
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hS_ne
    exact hx (DFunLike.congr_fun hzero x)

end CompactCentralizer

/-! ### 4. Joint non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℂ` -/

section MatrixWitness

open scoped Matrix.Norms.L2Operator

/-- Conjugation matrix `diag(1, -1)` over `ℂ` (`U * U = 1`). -/
def matrixWitnessConjMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Left-multiplier projection matrix `E₀₀` over `ℂ`. -/
def matrixWitnessProjMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Nontrivial conjugation automorphism `X ↦ U * X * U` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def matrixWitnessAlpha :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := matrixWitnessConjMat * X * matrixWitnessConjMat
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp
  cont := (continuous_const.mul continuous_id).mul continuous_const

/-- Nonzero compact Jordan left `matrixWitnessAlpha`-centralizer `X ↦ E₀₀ * α(X)` on
`Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def matrixWitnessCentralizer :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := matrixWitnessProjMat * matrixWitnessAlpha X
  map_add' X Y := by simp [map_add, mul_add]
  map_smul' c X := by simp [map_smul]
  cont := continuous_const.mul matrixWitnessAlpha.continuous

/-- Evaluation of `matrixWitnessAlpha`. -/
@[simp, grind =]
theorem matrixWitnessAlpha_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixWitnessAlpha X = matrixWitnessConjMat * X * matrixWitnessConjMat := rfl

/-- Evaluation of `matrixWitnessCentralizer`. -/
@[simp, grind =]
theorem matrixWitnessCentralizer_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixWitnessCentralizer X = matrixWitnessProjMat * matrixWitnessAlpha X := rfl

private theorem matrixWitnessConjMat_mul_self :
    matrixWitnessConjMat * matrixWitnessConjMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixWitnessConjMat, Matrix.mul_apply]

/-- `matrixWitnessAlpha` is multiplicative. -/
theorem matrixWitnessAlpha_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixWitnessAlpha (X * Y) = matrixWitnessAlpha X * matrixWitnessAlpha Y := by
  simp only [matrixWitnessAlpha_apply]
  calc
    matrixWitnessConjMat * (X * Y) * matrixWitnessConjMat
        = matrixWitnessConjMat * X * 1 * Y * matrixWitnessConjMat := by
          simp only [mul_assoc, mul_one]
    _ = matrixWitnessConjMat * X * (matrixWitnessConjMat * matrixWitnessConjMat) * Y *
          matrixWitnessConjMat := by rw [matrixWitnessConjMat_mul_self]
    _ = (matrixWitnessConjMat * X * matrixWitnessConjMat) *
          (matrixWitnessConjMat * Y * matrixWitnessConjMat) := by
          simp only [mul_assoc]

/-- `matrixWitnessAlpha` is surjective (indeed an involution). -/
theorem matrixWitnessAlpha_surjective : Function.Surjective matrixWitnessAlpha := by
  intro Y
  refine ⟨matrixWitnessAlpha Y, ?_⟩
  simp only [matrixWitnessAlpha_apply]
  calc
    matrixWitnessConjMat * (matrixWitnessConjMat * Y * matrixWitnessConjMat) *
        matrixWitnessConjMat
        = (matrixWitnessConjMat * matrixWitnessConjMat) * Y *
            (matrixWitnessConjMat * matrixWitnessConjMat) := by
          simp only [mul_assoc]
    _ = Y := by rw [matrixWitnessConjMat_mul_self, one_mul, mul_one]

/-- `matrixWitnessAlpha` is distinct from the identity operator. -/
theorem matrixWitnessAlpha_ne_id :
    matrixWitnessAlpha ≠ ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
    (DFunLike.congr_fun h E01)
  simp [E01, matrixWitnessConjMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- `matrixWitnessCentralizer` is nonzero, compact, and a Jordan left
`matrixWitnessAlpha`-centralizer, yielding a left centralizer via the `C*`-algebra theorem and
a nonzero compact classical Jordan left centralizer via the unital equivalence. -/
theorem matrixWitness_joint :
    (∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X) ∧
      matrixWitnessAlpha ≠ ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ) ∧
      matrixWitnessCentralizer ≠ 0 ∧
      IsCompactOperator (matrixWitnessCentralizer :
        Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsLeftAlphaCentralizer matrixWitnessAlpha (matrixWitnessCentralizer :
        Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∃ S : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        S ≠ 0 ∧ IsCompactOperator S ∧ IsJordanLeftAlphaCentralizer id (S :
          Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hnc : ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
    let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    refine ⟨E01, E10, ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [E01, E10, Matrix.mul_apply] at h00
  have hT_ne : matrixWitnessCentralizer ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
      (DFunLike.congr_fun h 1)
    simp [matrixWitnessProjMat, matrixWitnessConjMat, Matrix.mul_apply] at h00
  have : ProperSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    FiniteDimensional.proper_rclike ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  have hT_cpt : IsCompactOperator (matrixWitnessCentralizer :
      Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom matrixWitnessCentralizer
  have hT_jordan : IsJordanLeftAlphaCentralizer matrixWitnessAlpha
      (matrixWitnessCentralizer : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ) := by
    intro X
    change matrixWitnessProjMat * matrixWitnessAlpha (X * X) =
      (matrixWitnessProjMat * matrixWitnessAlpha X) * matrixWitnessAlpha X
    rw [matrixWitnessAlpha_mul, mul_assoc]
  have hT_left : IsLeftAlphaCentralizer matrixWitnessAlpha
      (matrixWitnessCentralizer : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ) :=
    isLeftAlphaCentralizer_of_nonUnitalCStarAlgebra matrixWitnessAlpha_mul hT_jordan
  have hS := (exists_nonzero_compact_isJordanLeftCentralizer_iff
    matrixWitnessAlpha_mul matrixWitnessAlpha_surjective).mpr
      ⟨matrixWitnessCentralizer, hT_ne, hT_cpt, hT_jordan⟩
  exact ⟨hnc, matrixWitnessAlpha_ne_id, hT_ne, hT_cpt, hT_left, hS⟩

end MatrixWitness

end Papers.arxiv_2410_02553
