module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Papers.arxiv_2410_12282.Defs
public import TauCeti.Geometry.Lie.Subgroup.Torus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Exponential.Surjectivity
import TauCeti.Geometry.Manifold.Algebra.Quotient
import TauCeti.RepresentationTheory.Compact.Character.Basis

/-!
# Torus Characters, Rank Gap, and Trigonometric Polynomial L² Lower Bounds

Section 3 abelian Lie group results (Proposition 3.7 and the rank gap `2 ≤ d - r`) of Garge and
Sharma (`arXiv:2410.12282`), with `(Fin k → Circle) ≃ₜ* CompactTorus k`, `(Fin k → ℤ) ≃
IrrepClass ℂ (CompactTorus k)`, infiniteness of `IrrepClass ℂ G` for infinite compact Hausdorff
groups, and the `L²` lower bound on open boxes for finite trigonometric polynomials.

## Main declarations

* `Papers.«arxiv-2410.12282».piCircleEquivCompactTorus`,
  `Papers.«arxiv-2410.12282».isFiniteDimRealLieGroup_compactTorus`,
  `Papers.«arxiv-2410.12282».nonempty_continuousMulEquiv_compactTorus`: compact torus coordinates.
* `Papers.«arxiv-2410.12282».torusIrrepClass_bijective`,
  `Papers.«arxiv-2410.12282».torusIrrepClassEquiv`: Pontryagin bijection on `CompactTorus k`.
* `Papers.«arxiv-2410.12282».infinite_irrepClass_of_infinite_compact`: infinite dual of infinite
  compact Hausdorff groups.
* `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_compactTorus_one`,
  `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_compactTorus_ne_one`,
  `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_compactTorus_one_l1`,
  `Papers.arxiv_2410_12282.tendsto_frobeniusCharSum_compactTorus_ne_one_l1`,
  `Papers.arxiv_2410_12282.torusIrrepBallOn`, `Papers.arxiv_2410_12282.torusIrrepL1BallOn`,
  `Papers.arxiv_2410_12282.prop37_connected_compact_abelian_lie`,
  `Papers.arxiv_2410_12282.prop37_connected_compact_abelian_lie_l1`: Proposition 3.7 (`ℓ^∞`, `ℓ¹`).
* `Papers.arxiv_2410_12282.two_le_finrank_sub_rank_of_nonabelian`: rank gap `2 ≤ d - r`.
* `Papers.arxiv_2410_12282.exists_pos_sum_norm_sq_le_setIntegral_trigPoly`: `L²` lower bound
  on open boxes for finite trigonometric polynomials.

## Source correspondence

* `main.tex` (`arXiv:2410.12282v1`):
  * Section 3, lines 302–303: `two_le_finrank_sub_rank_of_nonabelian`.
  * Section 3, Proposition 3.7 (`lines 307–334`): `nonempty_continuousMulEquiv_compactTorus`,
    `tendsto_frobeniusCharSum_compactTorus_one`, `tendsto_frobeniusCharSum_compactTorus_ne_one`,
    `tendsto_frobeniusCharSum_compactTorus_one_l1`,
    `tendsto_frobeniusCharSum_compactTorus_ne_one_l1`, `prop37_connected_compact_abelian_lie`,
    `prop37_connected_compact_abelian_lie_l1`.

-/

public section

namespace Papers.arxiv_2410_12282

open Filter Function MeasureTheory TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

/-- Topological group isomorphism `(Fin k → Circle) ≃ₜ* CompactTorus k` via `homeomorphCircle`. -/
noncomputable def piCircleEquivCompactTorus (k : ℕ) : (Fin k → Circle) ≃ₜ* CompactTorus k :=
  let h := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  { toFun := fun z j ↦ Multiplicative.ofAdd (h.symm (z j))
    invFun := fun t j ↦ h (Multiplicative.toAdd (t j))
    left_inv := fun z ↦ funext fun j ↦ h.apply_symm_apply (z j)
    right_inv := fun _ ↦ funext fun _ ↦ congrArg Multiplicative.ofAdd (h.symm_apply_apply _)
    map_mul' := fun z₁ z₂ ↦ funext fun j ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, ← ofAdd_add]
      refine congrArg Multiplicative.ofAdd (AddCircle.injective_toCircle one_ne_zero ?_)
      rw [AddCircle.toCircle_add, ← AddCircle.homeomorphCircle_apply one_ne_zero,
        ← AddCircle.homeomorphCircle_apply one_ne_zero,
        ← AddCircle.homeomorphCircle_apply one_ne_zero,
        h.apply_symm_apply, h.apply_symm_apply, h.apply_symm_apply]
    continuous_toFun := continuous_pi fun j ↦
      continuous_ofAdd.comp (h.symm.continuous.comp (continuous_apply j))
    continuous_invFun := continuous_pi fun j ↦
      h.continuous.comp (continuous_toAdd.comp (continuous_apply j)) }

/-- Pointwise evaluation of `piCircleEquivCompactTorus`. -/
@[simp] theorem piCircleEquivCompactTorus_apply (k : ℕ) (z : Fin k → Circle) (j : Fin k) :
    piCircleEquivCompactTorus k z j =
      Multiplicative.ofAdd ((AddCircle.homeomorphCircle one_ne_zero).symm (z j)) := by
  rw [piCircleEquivCompactTorus]; rfl

/-- Pointwise evaluation of `(piCircleEquivCompactTorus k).symm`. -/
@[simp] theorem piCircleEquivCompactTorus_symm_apply (k : ℕ) (t : CompactTorus k) (j : Fin k) :
    (piCircleEquivCompactTorus k).symm t j = AddCircle.toCircle (Multiplicative.toAdd (t j)) := by
  rw [piCircleEquivCompactTorus]; exact AddCircle.homeomorphCircle_apply one_ne_zero _

/-- `CompactTorus k` is a Hausdorff finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_compactTorus (k : ℕ) :
    TopologicalGroup.IsFiniteDimRealLieGroup (CompactTorus k) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℤ (Set.range b)
  let Q := AddAction.orbitRel.Quotient L (EuclideanSpace ℝ (Fin k))
  let e₁ : Q ≃ₜ+ UnitAddTorus (Fin k) :=
    (ZLattice.basisSpanOrthonormalBasis b).orbitRelQuotientLatticeEquiv
  let _ : T2Space Q := e₁.toHomeomorph.symm.t2Space
  let _ : LieAddGroup (𝓡 k) ∞ Q := Submodule.instLieAddGroupOrbitRelQuotient L
  let toAddH : Multiplicative Q ≃ₜ Q := ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_toAdd, continuous_ofAdd⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin k)) (Multiplicative Q) :=
    toAddH.pullbackChartedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) (Multiplicative Q) := cs
  let φ := toAddH.pullbackDiffeomorph (𝓡 k) ∞
  have hmul : ContMDiff ((𝓡 k).prod (𝓡 k)) (𝓡 k) ∞
      (fun p : Multiplicative Q × Multiplicative Q ↦ p.1 * p.2) := by
    have heq : (fun p : Multiplicative Q × Multiplicative Q ↦ p.1 * p.2) =
        fun p ↦ φ.symm (φ p.1 + φ p.2) := funext fun ⟨_, _⟩ ↦ by simp [φ, toAddH]
    exact heq ▸ φ.symm.contMDiff.comp ((contMDiff_add (𝓡 k) ∞).comp
      ((φ.contMDiff.comp contMDiff_fst).prodMk (φ.contMDiff.comp contMDiff_snd)))
  have hinv : ContMDiff (𝓡 k) (𝓡 k) ∞ (fun x : Multiplicative Q ↦ x⁻¹) := by
    have heq : (fun x : Multiplicative Q ↦ x⁻¹) = fun x ↦ φ.symm (-φ x) :=
      funext fun _ ↦ by simp [φ, toAddH]
    exact heq ▸ φ.symm.contMDiff.comp ((contMDiff_neg (𝓡 k) ∞).comp φ.contMDiff)
  refine TopologicalGroup.IsFiniteDimRealLieGroup.of_continuousMulEquiv
    ⟨toAddH.symm.t2Space, k, cs,
      { toAddH.pullback_isManifold (𝓡 k) ∞ with contMDiff_mul := hmul, contMDiff_inv := hinv }⟩
    { toFun := fun t ↦ Multiplicative.ofAdd (e₁.symm (fun j ↦ Multiplicative.toAdd (t j)))
      invFun := fun q j ↦ Multiplicative.ofAdd (e₁ (Multiplicative.toAdd q) j)
      left_inv := fun t ↦ funext fun j ↦ by
        change Multiplicative.ofAdd (e₁ (e₁.symm (fun i ↦ Multiplicative.toAdd (t i))) j) = t j
        rw [e₁.apply_symm_apply]; rfl
      right_inv := fun _ ↦ congrArg Multiplicative.ofAdd (e₁.symm_apply_apply _)
      map_mul' := fun t₁ t₂ ↦ by
        have hadd : (fun j ↦ Multiplicative.toAdd (t₁ j * t₂ j)) =
            (fun j ↦ Multiplicative.toAdd (t₁ j)) + (fun j ↦ Multiplicative.toAdd (t₂ j)) :=
          funext fun _ ↦ toAdd_mul _ _
        change Multiplicative.ofAdd (e₁.symm (fun j ↦ Multiplicative.toAdd (t₁ j * t₂ j))) = _
        rw [hadd, map_add, ofAdd_add]
      continuous_toFun := continuous_ofAdd.comp (e₁.symm.continuous.comp
        (continuous_pi fun j ↦ continuous_toAdd.comp (continuous_apply j)))
      continuous_invFun := continuous_pi fun j ↦
        continuous_ofAdd.comp ((continuous_apply j).comp (e₁.continuous.comp continuous_toAdd)) }

/-- Connected compact abelian real Lie groups are isomorphic to `CompactTorus k`. -/
theorem nonempty_continuousMulEquiv_compactTorus {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] [IsMulCommutative G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ k : ℕ, Nonempty (G ≃ₜ* CompactTorus k) := by
  obtain ⟨ht2, d, cs, hlie⟩ := hG
  let _ := cs; have _ := ht2; have _ : LieGroup (𝓡 d) ∞ G := hlie
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨e₀⟩ := TauCeti.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d) (G := G)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  exact ⟨d, ⟨(e₀.trans
    { toFun := fun f j ↦ f (Fin.cast hdim.symm j), invFun := fun f j ↦ f (Fin.cast hdim j)
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ rfl, continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun _ ↦ continuous_apply _ }).trans
    (piCircleEquivCompactTorus d)⟩⟩

private noncomputable def congrToRepEquiv {𝕜 G V W : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    π.toRepresentation.Equiv (ContinuousLinearEquiv.congr e π).toRepresentation :=
  let φ := π.congrEquiv e
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ congr($(φ.isIntertwining g) v)

private lemma irrepClass_eq_of_character_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {i j : IrrepClass ℂ G}
    (hchar : ∀ g : G, ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep g =
      ContRepresentation.character (IrrepClass.model j).rep
        (IrrepClass.model j).continuous_rep g) : i = j := by
  classical
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let b := stdCharacterBasis ℂ G
  have hbi : b i = b j := Subtype.ext <| by
    rw [coe_stdCharacterBasis, coe_characterFamily, coe_characterFamily,
      ContRepresentation.characterLp_def, ContRepresentation.characterLp_def]
    exact congrArg (ContinuousMap.toLp 2 (haarProb G) ℂ) (ContinuousMap.ext hchar)
  by_contra hne
  have h1 : ⟪b i, b i⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp b.orthonormal i i
  have h0 : ⟪b i, b j⟫_ℂ = 0 := by simpa [hne] using orthonormal_iff_ite.mp b.orthonormal i j
  rw [hbi] at h1 h0; exact one_ne_zero (h1.symm.trans h0)

/-- Surjectivity of `torusIrrepClass k : (Fin k → ℤ) → IrrepClass ℂ (CompactTorus k)`. -/
theorem torusIrrepClass_surjective (k : ℕ) : Function.Surjective (torusIrrepClass k) := by
  intro i
  let M := IrrepClass.model i
  have _ : M.rep.toRepresentation.IsIrreducible := M.isIrreducible
  have h1 : Module.finrank ℂ (EuclideanSpace ℂ (Fin M.dim)) = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative M.rep.toRepresentation
  obtain ⟨e⟩ : Nonempty (EuclideanSpace ℂ (Fin M.dim) ≃L[ℂ] ℂ) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [h1])
  let π : ContRepresentation ℂ (CompactTorus k) ℂ := ContinuousLinearEquiv.congr e M.rep
  have hπ : Continuous π := ContinuousLinearEquiv.continuous_congr e M.continuous_rep
  let ι : Fin k → Multiplicative (AddCircle (1 : ℝ)) →* CompactTorus k := fun j ↦
    { toFun := fun x ↦ Pi.mulSingle j x, map_one' := Pi.mulSingle_one j
      map_mul' := fun _ _ ↦ funext fun l ↦ by
        by_cases h : l = j
        · subst h; simp
        · simp [Pi.mulSingle_eq_of_ne h] }
  choose m hm using fun j : Fin k ↦ ContRepresentation.exists_fourierRep_eq
    (ContRepresentation.ofMonoidHom (π.toMonoidHom.comp (ι j)))
    (hπ.comp <| continuous_pi fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa [ι] using continuous_id'
      · simp [ι, Pi.mulSingle_eq_of_ne hlj, continuous_const])
  let χ : CompactTorus k →* ℂ :=
    { toFun := fun t ↦ π t 1, map_one' := by simp
      map_mul' := fun t₁ t₂ ↦ by
        change π (t₁ * t₂) 1 = (π t₁ 1) * (π t₂ 1)
        rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, mul_comm]
        simpa using (π t₁).map_smul (π t₂ 1) (1 : ℂ) }
  have hπ_eq : π = torusFourierRep k m :=
    DFunLike.ext _ _ fun t ↦ ContinuousLinearMap.ext fun z ↦ by
    have ht_prod : t = ∏ j : Fin k, Pi.mulSingle j (t j) := funext fun l ↦ by
      rw [Finset.prod_apply, Finset.prod_eq_single l
        (fun _ _ hjl ↦ Pi.mulSingle_eq_of_ne hjl.symm _)
        (fun hl ↦ absurd (Finset.mem_univ l) hl), Pi.mulSingle_eq_same]
    have hval : χ t = ∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) := by
      conv_lhs => rw [ht_prod]
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := congrArg (fun f : ContRepresentation ℂ _ ℂ ↦ f (t j) 1) (hm j).symm
      rwa [fourierRep_apply, mul_one] at hj
    rw [show π t z = z * χ t by simpa [χ] using (π t).map_smul z (1 : ℂ), hval,
      torusFourierRep_apply, mul_comm]
  refine ⟨m, irrepClass_eq_of_character_eq fun t ↦ ?_⟩
  rw [character_torusIrrepClass_apply, ContRepresentation.coe_character,
    congrFun (Representation.char_iso (congrToRepEquiv e M.rep)) t]
  change _ = π.toRepresentation.character t
  rw [hπ_eq, ← ContRepresentation.coe_character (hπ := continuous_torusFourierRep k m),
    ContRepresentation.character_apply,
    show (torusFourierRep k m t : ℂ →ₗ[ℂ] ℂ) =
      (∏ j : Fin k, fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j))) • LinearMap.id from
        LinearMap.ext fun _ ↦ by simp,
    map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Bijectivity of `torusIrrepClass k : (Fin k → ℤ) → IrrepClass ℂ (CompactTorus k)`. -/
theorem torusIrrepClass_bijective (k : ℕ) : Function.Bijective (torusIrrepClass k) :=
  ⟨torusIrrepClass_injective k, torusIrrepClass_surjective k⟩

/-- Canonical bijection `(Fin k → ℤ) ≃ IrrepClass ℂ (CompactTorus k)`. -/
noncomputable def torusIrrepClassEquiv (k : ℕ) : (Fin k → ℤ) ≃ IrrepClass ℂ (CompactTorus k) :=
  Equiv.ofBijective (torusIrrepClass k) (torusIrrepClass_bijective k)

/-- Existence of `(Fin k → ℤ) ≃ IrrepClass ℂ (CompactTorus k)`. -/
theorem nonempty_torusIrrepClassEquiv (k : ℕ) :
    Nonempty ((Fin k → ℤ) ≃ IrrepClass ℂ (CompactTorus k)) := ⟨torusIrrepClassEquiv k⟩

/-- Infinite compact Hausdorff groups have infinitely many irreducible unitary classes. -/
theorem infinite_irrepClass_of_infinite_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Infinite G] :
    Infinite (IrrepClass ℂ G) := by
  by_contra hnot; rw [not_infinite_iff_finite] at hnot
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let _ : Fintype (Σ i : IrrepClass ℂ G,
      Fin (IrrepClass.model i).dim × Fin (IrrepClass.model i).dim) := Fintype.ofFinite _
  let _ : FiniteDimensional ℂ (Lp ℂ 2 (haarProb G)) :=
    Module.Finite.of_basis (stdPeterWeylBasis ℂ G).toOrthonormalBasis.toBasis
  let N := Module.finrank ℂ (Lp ℂ 2 (haarProb G))
  let x : Fin (N + 1) ↪ G := Fin.valEmbedding.trans (Infinite.natEmbedding G)
  have hsep : ∀ p : {q : Fin (N + 1) × Fin (N + 1) // q.1 < q.2},
      ∃ U V : Set G, IsOpen U ∧ IsOpen V ∧ x p.1.1 ∈ U ∧ x p.1.2 ∈ V ∧ Disjoint U V :=
    fun ⟨⟨_, _⟩, hij⟩ ↦ t2_separation (x.injective.ne hij.ne)
  let W : Fin (N + 1) → Set G := fun i ↦
    (⋂ j : Fin (N + 1), ⋂ (h : i < j), (hsep ⟨(i, j), h⟩).choose) ∩
      (⋂ j : Fin (N + 1), ⋂ (h : j < i), (hsep ⟨(j, i), h⟩).choose_spec.choose)
  have hW_open : ∀ i, IsOpen (W i) := fun i ↦
    (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦
      (hsep ⟨(i, j), h⟩).choose_spec.choose_spec.1).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦
        (hsep ⟨(j, i), h⟩).choose_spec.choose_spec.2.1)
  have hxW : ∀ i, x i ∈ W i := fun i ↦
    ⟨Set.mem_iInter₂.mpr fun j h ↦ (hsep ⟨(i, j), h⟩).choose_spec.choose_spec.2.2.1,
     Set.mem_iInter₂.mpr fun j h ↦ (hsep ⟨(j, i), h⟩).choose_spec.choose_spec.2.2.2.1⟩
  have hW_disj : Pairwise (Disjoint on W) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Set.disjoint_of_subset (Set.inter_subset_left.trans (Set.iInter₂_subset j hlt))
        (Set.inter_subset_right.trans (Set.iInter₂_subset i hlt))
        (hsep ⟨(i, j), hlt⟩).choose_spec.choose_spec.2.2.2.2
    · exact Set.disjoint_of_subset (Set.inter_subset_right.trans (Set.iInter₂_subset j hgt))
        (Set.inter_subset_left.trans (Set.iInter₂_subset i hgt))
        (hsep ⟨(j, i), hgt⟩).choose_spec.choose_spec.2.2.2.2.symm
  let v : Fin (N + 1) → Lp ℂ 2 (haarProb G) := fun i ↦
    indicatorConstLp 2 (hW_open i).measurableSet (measure_ne_top (haarProb G) _) (1 : ℂ)
  have hv_ne : ∀ i, v i ≠ 0 := fun i hzero ↦ by
    have hpos : 0 < haarProb G (W i) := (hW_open i).measure_pos (haarProb G) ⟨x i, hxW i⟩
    have hinner := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
      (hW_open i).measurableSet (hW_open i).measurableSet
      (measure_ne_top (haarProb G) _) (measure_ne_top (haarProb G) _)
    change ⟪v i, v i⟫_ℂ = _ at hinner
    rw [hzero, inner_zero_left, Set.inter_self, eq_comm] at hinner
    exact hpos.ne' ((measureReal_eq_zero_iff (measure_ne_top (haarProb G) _)).mp
      (Complex.ofReal_eq_zero.mp hinner))
  have hv_ortho : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    dsimp only
    have hinner := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
      (hW_open i).measurableSet (hW_open j).measurableSet
      (measure_ne_top (haarProb G) _) (measure_ne_top (haarProb G) _)
    change ⟪v i, v j⟫_ℂ = _ at hinner
    rw [hinner, (hW_disj hij).inter_eq, measureReal_empty]; simp
  have hle : N + 1 ≤ N := by
    simpa only [Fintype.card_fin] using
      (linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_ortho).fintype_card_le_finrank
  omega

/-- Limit of normalized Frobenius character sums at the identity `1 : CompactTorus k`. -/
theorem tendsto_frobeniusCharSum_compactTorus_one (k : ℕ) :
    Tendsto (fun n ↦ (1 / ((torusIrrepBall k n).card : ℂ)) *
        frobeniusCharSum (torusIrrepBall k n) (1 : CompactTorus k)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun n ↦ by
    rw [frobeniusCharSum_one, one_div_mul_cancel
      (by rw [card_torusIrrepBall]; exact Nat.cast_ne_zero.mpr (by positivity))]

private lemma norm_sum_Icc_fourier_le {z : Multiplicative (AddCircle (1 : ℝ))} (hz : z ≠ 1) :
    let ζ : ℂ := fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd z)
    0 < ‖ζ - 1‖ ∧
      ∀ M : ℕ, ‖∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        fourier (T := (1 : ℝ)) a (Multiplicative.toAdd z)‖ ≤ 2 / ‖ζ - 1‖ := by
  intro ζ
  have hζ_norm : ‖ζ‖ = 1 := by simp [ζ, fourier_apply, Circle.norm_coe]
  have hζ_sub_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ hz <|
    toAdd_eq_zero.mp <| AddCircle.injective_toCircle one_ne_zero <|
      (Subtype.ext (by simpa [ζ, fourier_apply] using h)).trans AddCircle.toCircle_zero.symm
  have hζ_ne0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ_norm
  refine ⟨hζ_sub_pos, fun M ↦ ?_⟩
  have hpow : ∀ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      fourier (T := (1 : ℝ)) a (Multiplicative.toAdd z) = ζ ^ a := fun _ _ ↦ by
    simp [ζ, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  have hsum_eq : ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      fourier (T := (1 : ℝ)) a (Multiplicative.toAdd z) =
      ζ ^ (-(M : ℤ)) * ∑ i ∈ Finset.range (2 * M + 1), ζ ^ i := by
    rw [Finset.sum_congr rfl hpow, Finset.mul_sum]
    exact (Finset.sum_nbij' (s := Finset.range (2 * M + 1))
      (t := Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun i ↦ -(M : ℤ) + (i : ℤ)) (fun a ↦ (a + M).toNat)
      (fun _ hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun _ ha ↦ by rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega)
      (fun _ hi ↦ by rw [Finset.mem_range] at hi; omega)
      (fun _ ha ↦ by rw [Finset.mem_Icc] at ha; omega)
      (fun _ _ ↦ by rw [← zpow_natCast, ← zpow_add₀ hζ_ne0])).symm
  have hmul : (ζ - 1) * ∑ i ∈ Finset.range (2 * M + 1), ζ ^ i = ζ ^ (2 * M + 1) - 1 := by
    rw [mul_comm]; exact geom_sum_mul ζ (2 * M + 1)
  refine (le_div_iff₀' hζ_sub_pos).mpr ?_
  rw [hsum_eq, ← norm_mul, ← mul_assoc, mul_comm (ζ - 1) (ζ ^ (-(M : ℤ))), mul_assoc, hmul,
    norm_mul, norm_zpow, hζ_norm, one_zpow, one_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, hζ_norm, one_pow, norm_one]; norm_num)

/-- **Proposition 3.7 (`arXiv:2410.12282`, Section 3) on `CompactTorus k`:** for `t ≠ 1`,
`(1 / |Irr(T)_n|) * ∑_{χ ∈ Irr(T)_n} χ(t) / χ(1) → 0` as `n → ∞`. -/
theorem tendsto_frobeniusCharSum_compactTorus_ne_one (k : ℕ) {t : CompactTorus k} (ht : t ≠ 1) :
    Tendsto (fun n ↦ (1 / ((torusIrrepBall k n).card : ℂ)) *
        frobeniusCharSum (torusIrrepBall k n) t) atTop (𝓝 0) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, t j₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact ht (funext hall)
  obtain ⟨hζ_sub_pos, hdirichlet⟩ := norm_sum_Icc_fourier_le hj₀
  have hbound : ∀ n : ℕ,
      ‖(1 / ((torusIrrepBall k n).card : ℂ)) * frobeniusCharSum (torusIrrepBall k n) t‖ ≤
        (2 / ‖fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd (t j₀)) - 1‖) /
          ((2 * n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [frobeniusCharSum_torusIrrepBall, torusWeightBox_def,
      ← Finset.prod_univ_sum (fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))
        (fun j a ↦ fourier (T := (1 : ℝ)) a (Multiplicative.toAdd (t j))),
      norm_mul, one_div, norm_inv, Complex.norm_natCast, card_torusIrrepBall, Nat.cast_pow,
      norm_prod]
    let gNorm : Fin k → ℝ := fun j ↦
      ‖∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        fourier (T := (1 : ℝ)) a (Multiplicative.toAdd (t j))‖
    have hother : ∀ j ∈ Finset.univ.erase j₀, gNorm j ≤ ((2 * n + 1 : ℕ) : ℝ) := fun j _ ↦ by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ‖fourier (T := (1 : ℝ)) a (Multiplicative.toAdd (t j))‖ = 1 :=
        fun _ _ ↦ by simp [fourier_apply, Circle.norm_coe]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
      exact le_of_eq (congrArg Nat.cast (by omega : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1))
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Fin.elim0 j₀)
    have hsplit : ∏ j : Fin k, gNorm j ≤
        (2 / ‖fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd (t j₀)) - 1‖) *
          ((2 * n + 1 : ℕ) : ℝ) ^ (k - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ gNorm (Finset.mem_univ j₀)]
      refine mul_le_mul (hdirichlet n) ?_
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hother).trans_eq ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
    have hpow_eq : ((2 * n + 1 : ℕ) : ℝ) ^ k =
        ((2 * n + 1 : ℕ) : ℝ) ^ (k - 1) * ((2 * n + 1 : ℕ) : ℝ) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk_pos).symm]
      exact pow_succ _ _
    refine (mul_le_mul_of_nonneg_left hsplit (by positivity)).trans_eq ?_
    rw [hpow_eq]; field_simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_const_nhds.div_atTop ?_)
  exact (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two).atTop_add
    tendsto_const_nhds).congr fun _ ↦ by push_cast; rfl

/-- Limit of normalized Frobenius character sums at `1 : CompactTorus k` over the `ℓ¹` weight-sum
ball `torusIrrepL1Ball k n`. -/
theorem tendsto_frobeniusCharSum_compactTorus_one_l1 (k : ℕ) :
    Tendsto (fun n ↦ (1 / ((torusIrrepL1Ball k n).card : ℂ)) *
        frobeniusCharSum (torusIrrepL1Ball k n) (1 : CompactTorus k)) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun n ↦ by
    rw [frobeniusCharSum_one, one_div_mul_cancel
      (Nat.cast_ne_zero.mpr (card_torusIrrepL1Ball_pos k n).ne')]

/-- **Proposition 3.7 (`arXiv:2410.12282`, Section 3) on `CompactTorus k` for `ℓ¹` weight-sum
balls:** for `t ≠ 1`, `(1 / |Irr(T)_n^{ℓ¹}|) * ∑_{χ ∈ Irr(T)_n^{ℓ¹}} χ(t) / χ(1) → 0` as
`n → ∞`. -/
theorem tendsto_frobeniusCharSum_compactTorus_ne_one_l1 (k : ℕ) {t : CompactTorus k}
    (ht : t ≠ 1) :
    Tendsto (fun n ↦ (1 / ((torusIrrepL1Ball k n).card : ℂ)) *
        frobeniusCharSum (torusIrrepL1Ball k n) t) atTop (𝓝 0) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, t j₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact ht (funext hall)
  have hk_ne : k ≠ 0 := by rintro rfl; exact Fin.elim0 j₀
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  obtain ⟨hζ_sub_pos, hdirichlet⟩ := norm_sum_Icc_fourier_le hj₀
  let C : ℝ := 2 / ‖fourier (T := (1 : ℝ)) 1 (Multiplicative.toAdd (t j₀)) - 1‖
  have hC_nonneg : 0 ≤ C := by positivity
  let M : (Fin k' → ℤ) → ℕ → ℕ := fun m' n ↦ ((n : ℤ) - ∑ l : Fin k', |m' l|).toNat
  have hbound : ∀ n : ℕ,
      ‖(1 / ((torusIrrepL1Ball (k' + 1) n).card : ℂ)) *
          frobeniusCharSum (torusIrrepL1Ball (k' + 1) n) t‖ ≤
        (C * ((2 * (k' + 1) : ℕ) : ℝ) ^ k') / ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) := by
    intro n
    have hsplit_sum :
        frobeniusCharSum (torusIrrepL1Ball (k' + 1) n) t =
          ∑ m' ∈ torusWeightL1Ball k' n,
            (∏ l : Fin k',
                fourier (T := (1 : ℝ)) (m' l) (Multiplicative.toAdd (t (j₀.succAbove l)))) *
              ∑ a ∈ Finset.Icc (-(M m' n : ℤ)) (M m' n : ℤ),
                fourier (T := (1 : ℝ)) a (Multiplicative.toAdd (t j₀)) := by
      rw [frobeniusCharSum_torusIrrepL1Ball]
      let S := (torusWeightL1Ball k' n).sigma fun m' ↦
        Finset.Icc (-(M m' n : ℤ)) (M m' n : ℤ)
      have hbij :
          ∑ m ∈ torusWeightL1Ball (k' + 1) n,
              ∏ j : Fin (k' + 1), fourier (T := (1 : ℝ)) (m j) (Multiplicative.toAdd (t j)) =
            ∑ p ∈ S,
              (∏ l : Fin k',
                  fourier (T := (1 : ℝ)) (p.1 l) (Multiplicative.toAdd (t (j₀.succAbove l)))) *
                fourier (T := (1 : ℝ)) p.2 (Multiplicative.toAdd (t j₀)) := by
        refine Finset.sum_nbij'
          (fun m ↦ (⟨fun l ↦ m (j₀.succAbove l), m j₀⟩ : Σ _ : Fin k' → ℤ, ℤ))
          (fun p ↦ j₀.insertNth p.2 p.1)
          (fun m hm ↦ ?_) (fun p hp ↦ ?_) (fun m _ ↦ ?_) (fun p _ ↦ ?_) (fun m _ ↦ ?_)
        · rw [mem_torusWeightL1Ball_iff, Fin.sum_univ_succAbove _ j₀] at hm
          have hsub : (∑ l : Fin k', |m (j₀.succAbove l)|) ≤ (n : ℤ) :=
            le_trans (le_add_of_nonneg_left (abs_nonneg _)) hm
          have hM : (M (fun l ↦ m (j₀.succAbove l)) n : ℤ) =
              (n : ℤ) - ∑ l : Fin k', |m (j₀.succAbove l)| :=
            Int.toNat_of_nonneg (sub_nonneg.mpr hsub)
          refine Finset.mem_sigma.mpr ⟨mem_torusWeightL1Ball_iff.mpr hsub,
            Finset.mem_Icc.mpr ?_⟩
          rw [hM]; constructor <;> linarith [le_abs_self (m j₀), neg_le_abs (m j₀)]
        · rw [Finset.mem_sigma, mem_torusWeightL1Ball_iff, Finset.mem_Icc] at hp
          have hM : (M p.1 n : ℤ) = (n : ℤ) - ∑ l : Fin k', |p.1 l| :=
            Int.toNat_of_nonneg (sub_nonneg.mpr hp.1)
          rw [mem_torusWeightL1Ball_iff, Fin.sum_univ_succAbove _ j₀, Fin.insertNth_apply_same]
          simp only [Fin.insertNth_apply_succAbove]
          have hab : |p.2| ≤ (M p.1 n : ℤ) := abs_le.mpr hp.2
          linarith
        · ext j
          by_cases hj : j = j₀
          · subst hj; exact Fin.insertNth_apply_same _ _ _
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
            exact Fin.insertNth_apply_succAbove _ _ _ l
        · refine Sigma.ext
            (funext fun l ↦ by dsimp only; exact Fin.insertNth_apply_succAbove _ _ _ l)
            (heq_of_eq (by dsimp only; exact Fin.insertNth_apply_same _ _ _))
        · rw [Fin.prod_univ_succAbove _ j₀, mul_comm]
      rw [hbij, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun m' _ ↦ by dsimp only; rw [Finset.mul_sum]
    have hnum_le : ‖frobeniusCharSum (torusIrrepL1Ball (k' + 1) n) t‖ ≤
        C * ((2 * n + 1 : ℕ) : ℝ) ^ k' := by
      rw [hsplit_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ m' ∈ torusWeightL1Ball k' n,
          ‖(∏ l : Fin k',
              fourier (T := (1 : ℝ)) (m' l) (Multiplicative.toAdd (t (j₀.succAbove l)))) *
            ∑ a ∈ Finset.Icc (-(M m' n : ℤ)) (M m' n : ℤ),
              fourier (T := (1 : ℝ)) a (Multiplicative.toAdd (t j₀))‖ ≤ C := fun m' _ ↦ by
        rw [norm_mul, norm_prod, Finset.prod_eq_one (fun l _ ↦ by
          simp [fourier_apply, Circle.norm_coe]), one_mul]
        exact hdirichlet (M m' n)
      calc (∑ m' ∈ torusWeightL1Ball k' n,
              ‖(∏ l : Fin k',
                  fourier (T := (1 : ℝ)) (m' l) (Multiplicative.toAdd (t (j₀.succAbove l)))) *
                ∑ a ∈ Finset.Icc (-(M m' n : ℤ)) (M m' n : ℤ),
                  fourier (T := (1 : ℝ)) a (Multiplicative.toAdd (t j₀))‖)
          ≤ ∑ _m' ∈ torusWeightL1Ball k' n, C := Finset.sum_le_sum hterm
        _ = ((torusWeightL1Ball k' n).card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((torusWeightBox k' n).card : ℝ) * C :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (torusWeightL1Ball_subset_torusWeightBox k' n)))
              hC_nonneg
        _ = C * ((2 * n + 1 : ℕ) : ℝ) ^ k' := by
            rw [card_torusWeightBox, Nat.cast_pow, mul_comm]
    have hden_ge : ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) ^ (k' + 1) ≤
        ((torusIrrepL1Ball (k' + 1) n).card : ℝ) := by
      rw [card_torusIrrepL1Ball, ← Nat.cast_pow, ← card_torusWeightBox]
      exact Nat.cast_le.mpr
        (Finset.card_le_card (torusWeightBox_div_subset_torusWeightL1Ball (k' + 1) n))
    have hden_pos : (0 : ℝ) < ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) := by positivity
    have hden_pow_pos : (0 : ℝ) < ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) ^ (k' + 1) := by positivity
    have hcard_pos : (0 : ℝ) < ((torusIrrepL1Ball (k' + 1) n).card : ℝ) :=
      Nat.cast_pos.mpr (card_torusIrrepL1Ball_pos (k' + 1) n)
    have hnat_le : 2 * n + 1 ≤ (2 * (k' + 1)) * (2 * (n / (k' + 1)) + 1) := by
      have hlt : n < (k' + 1) * (n / (k' + 1) + 1) := Nat.lt_mul_div_succ n (Nat.succ_pos k')
      have hmul : (k' + 1) * (n / (k' + 1) + 1) ≤ (k' + 1) * (2 * (n / (k' + 1)) + 1) :=
        Nat.mul_le_mul_left (k' + 1) (by omega)
      calc 2 * n + 1 ≤ 2 * ((k' + 1) * (n / (k' + 1) + 1)) := by omega
        _ ≤ 2 * ((k' + 1) * (2 * (n / (k' + 1)) + 1)) := by omega
        _ = (2 * (k' + 1)) * (2 * (n / (k' + 1)) + 1) := (Nat.mul_assoc _ _ _).symm
    have hrhs_le : ((2 * n + 1 : ℕ) : ℝ) ^ k' ≤
        ((2 * (k' + 1) : ℕ) : ℝ) ^ k' * ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) ^ k' := by
      rw [← mul_pow, ← Nat.cast_mul]
      exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hnat_le) k'
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
    calc ((torusIrrepL1Ball (k' + 1) n).card : ℝ)⁻¹ *
            ‖frobeniusCharSum (torusIrrepL1Ball (k' + 1) n) t‖
        ≤ ((torusIrrepL1Ball (k' + 1) n).card : ℝ)⁻¹ * (C * ((2 * n + 1 : ℕ) : ℝ) ^ k') :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ ≤ (((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) ^ (k' + 1))⁻¹ *
            (C * ((2 * n + 1 : ℕ) : ℝ) ^ k') :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hcard_pos hden_pow_pos).mpr hden_ge)
            (by positivity)
      _ ≤ (((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) ^ (k' + 1))⁻¹ *
            (C * (((2 * (k' + 1) : ℕ) : ℝ) ^ k' * ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) ^ k')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs_le hC_nonneg) (by positivity)
      _ = (C * ((2 * (k' + 1) : ℕ) : ℝ) ^ k') / ((2 * (n / (k' + 1)) + 1 : ℕ) : ℝ) := by
          rw [pow_succ]; field_simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_const_nhds.div_atTop ?_)
  have hdiv_top : Tendsto (fun n : ℕ ↦ n / (k' + 1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * (k' + 1), fun n hn ↦
      (Nat.le_div_iff_mul_le (Nat.succ_pos k')).mpr hn⟩
  exact ((((tendsto_natCast_atTop_atTop (R := ℝ)).comp hdiv_top).const_mul_atTop
    zero_lt_two).atTop_add tendsto_const_nhds).congr fun _ ↦ by push_cast; rfl

section Pullback
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H)

private noncomputable def pullbackIrrepModel (m : IrrepModel ℂ H) : IrrepModel ℂ G where
  dim := m.dim
  rep := ContRepresentation.ofMonoidHom (m.rep.toMonoidHom.comp e.toMulEquiv.toMonoidHom)
  continuous_rep := m.continuous_rep.comp e.continuous
  isUnitary := (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦
    m.isUnitary.norm_map (e g) v
  isIrreducible := by
    let ρG : Representation ℂ G (EuclideanSpace ℂ (Fin m.dim)) :=
      (ContRepresentation.ofMonoidHom
        (m.rep.toMonoidHom.comp e.toMulEquiv.toMonoidHom)).toRepresentation
    exact OrderIso.isSimpleOrder_iff
      { toFun := fun (W : Subrepresentation ρG) ↦ ⟨W.toSubmodule, fun h v hv ↦ by
          have hg := W.apply_mem_toSubmodule (e.symm h) hv
          change m.rep (e (e.symm h)) v ∈ W.toSubmodule at hg; rwa [e.apply_symm_apply] at hg⟩
        invFun := fun W ↦ ⟨W.toSubmodule, fun g _ hv ↦ W.apply_mem_toSubmodule (e g) hv⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      |>.mpr m.isIrreducible

private lemma exists_irrepClass_pullback (i : IrrepClass ℂ H) :
    ∃ (j : IrrepClass ℂ G)
      (u : EuclideanSpace ℂ (Fin (IrrepClass.model i).dim) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin (IrrepClass.model j).dim)),
      ContinuousLinearEquiv.congr u.toContinuousLinearEquiv
        (pullbackIrrepModel e (IrrepClass.model i)).rep = (IrrepClass.model j).rep :=
  (isIrrepSkeleton_model ℂ G).exists_congr_eq (IrrepClass.model i).dim
    (pullbackIrrepModel e (IrrepClass.model i)).rep
    (pullbackIrrepModel e (IrrepClass.model i)).continuous_rep
    (pullbackIrrepModel e (IrrepClass.model i)).isUnitary
    (pullbackIrrepModel e (IrrepClass.model i)).isIrreducible

private noncomputable def pullbackIrrepClass (i : IrrepClass ℂ H) : IrrepClass ℂ G :=
  (exists_irrepClass_pullback e i).choose

private lemma model_pullbackIrrepClass_equiv (i : IrrepClass ℂ H) :
    Nonempty ((IrrepClass.model (pullbackIrrepClass e i)).rep.toRepresentation.Equiv
      (pullbackIrrepModel e (IrrepClass.model i)).rep.toRepresentation) := by
  obtain ⟨u, hu⟩ := (exists_irrepClass_pullback e i).choose_spec
  have hcongr := congrToRepEquiv u.toContinuousLinearEquiv
    (pullbackIrrepModel e (IrrepClass.model i)).rep
  rw [hu] at hcongr; exact ⟨hcongr.symm⟩

private lemma pullbackIrrepClass_symm_comp (i : IrrepClass ℂ H) :
    pullbackIrrepClass e.symm (pullbackIrrepClass e i) = i := by
  refine irrepClass_eq_of_nonempty_repEquiv ?_
  obtain ⟨φ₁⟩ := model_pullbackIrrepClass_equiv e.symm (pullbackIrrepClass e i)
  obtain ⟨φ₂⟩ := model_pullbackIrrepClass_equiv e i
  let M₁ := pullbackIrrepModel e.symm (IrrepClass.model (pullbackIrrepClass e i))
  let M₂ := pullbackIrrepModel e.symm (pullbackIrrepModel e (IrrepClass.model i))
  have ψ₁ : M₁.rep.toRepresentation.Equiv M₂.rep.toRepresentation :=
    Representation.Equiv.mk φ₂.toLinearEquiv fun h ↦
      φ₂.toIntertwiningMap.isIntertwining' (e.symm h)
  have ψ₂ : M₂.rep.toRepresentation.Equiv (IrrepClass.model i).rep.toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun h ↦ LinearMap.ext fun v ↦ by
      change (IrrepClass.model i).rep (e (e.symm h)) v = (IrrepClass.model i).rep h v
      rw [e.apply_symm_apply]
  exact ⟨(φ₁.trans ψ₁).trans ψ₂⟩

private noncomputable def pullbackIrrepClassEquiv : IrrepClass ℂ H ≃ IrrepClass ℂ G :=
  ⟨pullbackIrrepClass e, pullbackIrrepClass e.symm,
    pullbackIrrepClass_symm_comp e, pullbackIrrepClass_symm_comp e.symm⟩

private lemma character_pullbackIrrepClass (i : IrrepClass ℂ H) (g : G) :
    ContRepresentation.character (IrrepClass.model (pullbackIrrepClass e i)).rep
        (IrrepClass.model (pullbackIrrepClass e i)).continuous_rep g =
      ContRepresentation.character (IrrepClass.model i).rep
        (IrrepClass.model i).continuous_rep (e g) := by
  obtain ⟨φ⟩ := model_pullbackIrrepClass_equiv e i
  rw [ContRepresentation.coe_character, ContRepresentation.coe_character,
    congrFun (Representation.char_iso φ) g]; rfl

private lemma dim_pullbackIrrepClass (i : IrrepClass ℂ H) :
    (IrrepClass.model (pullbackIrrepClass e i)).dim = (IrrepClass.model i).dim := by
  have hc := character_irrepClass_model_one (pullbackIrrepClass e i)
  rw [character_pullbackIrrepClass, map_one, character_irrepClass_model_one] at hc
  exact_mod_cast hc.symm
end Pullback

/-- Weight-bounded irreducible ball on `G` induced via `e : G ≃ₜ* CompactTorus k`. -/
noncomputable def torusIrrepBallOn {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (e : G ≃ₜ* CompactTorus k) (n : ℕ) : Finset (IrrepClass ℂ G) :=
  (torusIrrepBall k n).map (pullbackIrrepClassEquiv e).toEmbedding

/-- Cardinality of `torusIrrepBallOn e n`. -/
@[simp] theorem card_torusIrrepBallOn {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (e : G ≃ₜ* CompactTorus k) (n : ℕ) : (torusIrrepBallOn e n).card = (2 * n + 1) ^ k := by
  rw [torusIrrepBallOn, Finset.card_map, card_torusIrrepBall]

/-- Transport of `frobeniusCharSum (torusIrrepBallOn e n) g` to `CompactTorus k`. -/
theorem frobeniusCharSum_torusIrrepBallOn {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (e : G ≃ₜ* CompactTorus k) (n : ℕ) (g : G) :
    frobeniusCharSum (torusIrrepBallOn e n) g = frobeniusCharSum (torusIrrepBall k n) (e g) := by
  rw [frobeniusCharSum_def, torusIrrepBallOn, Finset.sum_map, frobeniusCharSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ContRepresentation.character (IrrepClass.model (pullbackIrrepClass e i)).rep
      (IrrepClass.model (pullbackIrrepClass e i)).continuous_rep g /
    ((IrrepClass.model (pullbackIrrepClass e i)).dim : ℂ) = _
  rw [character_pullbackIrrepClass, dim_pullbackIrrepClass]

/-- **Proposition 3.7 (`arXiv:2410.12282`, Section 3):** on any connected compact abelian
finite-dimensional real Lie group `G`, there exists `e : G ≃ₜ* CompactTorus k` such that the
normalized Frobenius character sum over `torusIrrepBallOn e n` converges to `1` at `g = 1` and to
`0` at every `g ≠ 1`. -/
theorem prop37_connected_compact_abelian_lie {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] [IsMulCommutative G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (k : ℕ) (e : G ≃ₜ* CompactTorus k),
      (∀ g : G, g = 1 → Tendsto (fun n ↦ (1 / ((torusIrrepBallOn e n).card : ℂ)) *
          frobeniusCharSum (torusIrrepBallOn e n) g) atTop (𝓝 1)) ∧
      (∀ g : G, g ≠ 1 → Tendsto (fun n ↦ (1 / ((torusIrrepBallOn e n).card : ℂ)) *
          frobeniusCharSum (torusIrrepBallOn e n) g) atTop (𝓝 0)) := by
  obtain ⟨k, ⟨e⟩⟩ := nonempty_continuousMulEquiv_compactTorus hG
  refine ⟨k, e, fun _ hg ↦ ?_, fun g hg ↦ ?_⟩
  · subst hg
    refine (tendsto_frobeniusCharSum_compactTorus_one k).congr fun n ↦ ?_
    rw [card_torusIrrepBallOn, ← card_torusIrrepBall, frobeniusCharSum_torusIrrepBallOn, map_one]
  · refine (tendsto_frobeniusCharSum_compactTorus_ne_one k
      (fun h ↦ hg (e.injective (h.trans (map_one e).symm)))).congr fun n ↦ ?_
    rw [card_torusIrrepBallOn, ← card_torusIrrepBall, frobeniusCharSum_torusIrrepBallOn]

/-- `ℓ¹` weight-sum irreducible ball on `G` induced via `e : G ≃ₜ* CompactTorus k`. -/
noncomputable def torusIrrepL1BallOn {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (e : G ≃ₜ* CompactTorus k) (n : ℕ) : Finset (IrrepClass ℂ G) :=
  (torusIrrepL1Ball k n).map (pullbackIrrepClassEquiv e).toEmbedding

/-- Cardinality of `torusIrrepL1BallOn e n`. -/
@[simp] theorem card_torusIrrepL1BallOn {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (e : G ≃ₜ* CompactTorus k) (n : ℕ) :
    (torusIrrepL1BallOn e n).card = (torusIrrepL1Ball k n).card := by
  rw [torusIrrepL1BallOn, Finset.card_map]

/-- Transport of `frobeniusCharSum (torusIrrepL1BallOn e n) g` to `CompactTorus k`. -/
theorem frobeniusCharSum_torusIrrepL1BallOn {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    (e : G ≃ₜ* CompactTorus k) (n : ℕ) (g : G) :
    frobeniusCharSum (torusIrrepL1BallOn e n) g =
      frobeniusCharSum (torusIrrepL1Ball k n) (e g) := by
  rw [frobeniusCharSum_def, torusIrrepL1BallOn, Finset.sum_map, frobeniusCharSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ContRepresentation.character (IrrepClass.model (pullbackIrrepClass e i)).rep
      (IrrepClass.model (pullbackIrrepClass e i)).continuous_rep g /
    ((IrrepClass.model (pullbackIrrepClass e i)).dim : ℂ) = _
  rw [character_pullbackIrrepClass, dim_pullbackIrrepClass]

/-- **Proposition 3.7 (`arXiv:2410.12282`, Section 3) for `ℓ¹` weight-sum balls:** on any
connected compact abelian finite-dimensional real Lie group `G`, there exists
`e : G ≃ₜ* CompactTorus k` such that the normalized Frobenius character sum over
`torusIrrepL1BallOn e n` converges to `1` at `g = 1` and to `0` at every `g ≠ 1`. -/
theorem prop37_connected_compact_abelian_lie_l1 {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ConnectedSpace G] [IsMulCommutative G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (k : ℕ) (e : G ≃ₜ* CompactTorus k),
      (∀ g : G, g = 1 → Tendsto (fun n ↦ (1 / ((torusIrrepL1BallOn e n).card : ℂ)) *
          frobeniusCharSum (torusIrrepL1BallOn e n) g) atTop (𝓝 1)) ∧
      (∀ g : G, g ≠ 1 → Tendsto (fun n ↦ (1 / ((torusIrrepL1BallOn e n).card : ℂ)) *
          frobeniusCharSum (torusIrrepL1BallOn e n) g) atTop (𝓝 0)) := by
  obtain ⟨k, ⟨e⟩⟩ := nonempty_continuousMulEquiv_compactTorus hG
  refine ⟨k, e, fun _ hg ↦ ?_, fun g hg ↦ ?_⟩
  · subst hg
    refine (tendsto_frobeniusCharSum_compactTorus_one_l1 k).congr fun n ↦ ?_
    rw [card_torusIrrepL1BallOn, frobeniusCharSum_torusIrrepL1BallOn, map_one]
  · refine (tendsto_frobeniusCharSum_compactTorus_ne_one_l1 k
      (fun h ↦ hg (e.injective (h.trans (map_one e).symm)))).congr fun n ↦ ?_
    rw [card_torusIrrepL1BallOn, frobeniusCharSum_torusIrrepL1BallOn]

/-- **Rank gap (`arXiv:2410.12282`, Section 3, lines 302–303):** if `G` is a connected compact
nonabelian Lie group of dimension `d` with maximal torus `T` of rank `r = dim Lie(T)`, then
`2 ≤ d - r`. -/
theorem two_le_finrank_sub_rank_of_nonabelian {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G] [ConnectedSpace G]
    [LieGroup (𝓡 d) ∞ G] (hnonab : Subgroup.center G ≠ ⊤) {T : Subgroup G}
    (hT : TauCeti.Lie.IsMaximalTorus T) :
    let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
    2 ≤ d - Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T) := by
  let _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞; dsimp only
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have hint := ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation hint
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let 𝔱 := Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T
  have hdim_g : Module.finrank ℝ 𝔤 = d := by
    simpa [𝔤, finrank_euclideanSpace_fin] using
      finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓡 d) (G := G) hint
  have hr_le : Module.finrank ℝ 𝔱 ≤ d := (Submodule.finrank_le 𝔱.toSubmodule).trans_eq hdim_g
  have hne0 : Module.finrank ℝ 𝔱 ≠ d := fun hrd ↦ by
    have htop_lie : 𝔱.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (hrd.trans hdim_g.symm)
    have himage := hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓡 d)
    have hset : (𝔱 : Set 𝔤) = Set.univ := Set.ext fun X ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      change X ∈ 𝔱.toSubmodule; rw [htop_lie]; exact Submodule.mem_top⟩
    rw [hset, Set.image_univ,
      (Lie.lieExp_surjective_of_compact_connected (I := 𝓡 d) (G := G)).range_eq] at himage
    have hT_top : T = ⊤ := Subgroup.ext fun g ↦
      ⟨fun _ ↦ Subgroup.mem_top g, fun _ ↦ SetLike.mem_coe.mp (himage ▸ Set.mem_univ g)⟩
    have _ := hT.isTorus.isMulCommutative
    exact hnonab (eq_top_iff.mpr fun x _ ↦ Subgroup.mem_center_iff.mpr fun y ↦
      congrArg Subtype.val
        (mul_comm' (⟨y, hT_top ▸ Subgroup.mem_top y⟩ : T) ⟨x, hT_top ▸ Subgroup.mem_top x⟩))
  have hne1 : Module.finrank ℝ 𝔱 + 1 ≠ d := fun hr1 ↦ by
    obtain ⟨B, -, hB_pos, hB_inv⟩ := Lie.exists_isSymm_bilinForm_Ad_invariant (I := 𝓡 d) (G := G)
    have hB_ad : ∀ (g : G) (X Y : 𝔤), B (Lie.Ad (I := 𝓡 d) g X) (Lie.Ad (I := 𝓡 d) g Y) = B X Y :=
      fun g X Y ↦ by
        rw [← Lie.continuousAdjointRepresentation_apply (I := 𝓡 d) g X,
          ← Lie.continuousAdjointRepresentation_apply (I := 𝓡 d) g Y]
        exact hB_inv.apply g X Y
    let Φ : 𝔤 →ₗ[ℝ] (𝔱 →ₗ[ℝ] ℝ) :=
      { toFun := fun X ↦ ⟨⟨fun Y ↦ B X Y.1, fun Y₁ Y₂ ↦ B.add_right X Y₁.1 Y₂.1⟩,
          fun c Y ↦ B.smul_right c X Y.1⟩
        map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ B.add_left X₁ X₂ Y.1
        map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ B.smul_left c X Y.1 }
    have hΦ_inj_t : Function.Injective (Φ.comp 𝔱.toSubmodule.subtype) := fun X₁ X₂ h ↦ by
      by_contra hne
      have h0 : B (X₁.1 - X₂.1) (X₁.1 - X₂.1) = 0 := by
        simpa [Φ, sub_eq_zero] using congrArg (fun f : 𝔱 →ₗ[ℝ] ℝ ↦ f (X₁ - X₂)) h
      exact (hB_pos _ (Subtype.coe_ne_coe.mpr (sub_ne_zero.mpr hne))).ne' h0
    have hrange_eq : Module.finrank ℝ (LinearMap.range Φ) = Module.finrank ℝ 𝔱 :=
      le_antisymm ((Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_linearMap, Module.finrank_self, mul_one]))
        ((LinearMap.finrank_range_of_inj hΦ_inj_t).symm.le.trans
          (Submodule.finrank_mono fun _ ⟨X, hX⟩ ↦ ⟨X.1, hX⟩))
    have hrank_null := LinearMap.finrank_range_add_finrank_ker Φ
    have hW_dim : Module.finrank ℝ (LinearMap.ker Φ) = 1 := by omega
    have _ : Nontrivial (LinearMap.ker Φ) :=
      (Module.finrank_pos_iff (R := ℝ)).mp (by rw [hW_dim]; exact Nat.one_pos)
    obtain ⟨⟨X₀, hX₀W⟩, hX₀_ne⟩ := exists_ne (0 : LinearMap.ker Φ)
    have hB_X₀_pos : 0 < B X₀ X₀ := hB_pos X₀ fun h ↦ hX₀_ne (Subtype.ext h)
    have _ := hT.isTorus.isMulCommutative
    have hAd_pm : ∀ t ∈ T, Lie.Ad (I := 𝓡 d) t X₀ = X₀ ∨ Lie.Ad (I := 𝓡 d) t X₀ = -X₀ :=
      fun t ht ↦ by
        have hAd_W : Lie.Ad (I := 𝓡 d) t X₀ ∈ LinearMap.ker Φ := by
          rw [LinearMap.mem_ker]; ext ⟨Y, hY⟩
          change B (Lie.Ad (I := 𝓡 d) t X₀) Y = 0
          rw [← Lie.Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (I := 𝓡 d) ht hY,
            hB_ad t X₀ Y]
          exact congrArg (fun f : 𝔱 →ₗ[ℝ] ℝ ↦ f ⟨Y, hY⟩) (LinearMap.mem_ker.mp hX₀W)
        have htop : Submodule.span ℝ {(⟨X₀, hX₀W⟩ : LinearMap.ker Φ)} = ⊤ :=
          Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hX₀_ne).trans hW_dim.symm)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
          (htop ▸ Submodule.mem_top : (⟨Lie.Ad (I := 𝓡 d) t X₀, hAd_W⟩ : _) ∈ _)
        have hce : Lie.Ad (I := 𝓡 d) t X₀ = c • X₀ := congrArg Subtype.val hc.symm
        have hsq : c ^ 2 * B X₀ X₀ = B X₀ X₀ := by
          calc c ^ 2 * B X₀ X₀ = B (c • X₀) (c • X₀) := by rw [B.smul_left, B.smul_right]; ring
            _ = B (Lie.Ad (I := 𝓡 d) t X₀) (Lie.Ad (I := 𝓡 d) t X₀) := by rw [← hce]
            _ = B X₀ X₀ := hB_ad t X₀ X₀
        rcases sq_eq_one_iff.mp (mul_right_cancel₀ hB_X₀_pos.ne' (by linarith)) with rfl | rfl
        · exact Or.inl (by simpa using hce)
        · exact Or.inr (by simpa using hce)
    let _ : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.isTorus.isConnected
    let ψ : T → ℝ := fun t ↦ B (Lie.Ad (I := 𝓡 d) t.1 X₀) X₀ / B X₀ X₀
    let ψLin : 𝔤 →ₗ[ℝ] ℝ :=
      { toFun := fun Z ↦ B Z X₀ / B X₀ X₀, map_add' := fun _ _ ↦ by rw [B.add_left, add_div]
        map_smul' := fun _ _ ↦ by simp only [B.smul_left, RingHom.id_apply, smul_eq_mul,
          mul_div_assoc] }
    have hψ_cont : Continuous ψ := ψLin.continuous_of_finiteDimensional.comp
      ((Lie.contMDiff_Ad_apply (I := 𝓡 d) (G := G)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const))
    have hsub_uv : (Set.univ : Set T) ⊆ ψ ⁻¹' Set.Ioi (0 : ℝ) ∪ ψ ⁻¹' Set.Iio (0 : ℝ) :=
      fun t _ ↦ (hAd_pm t.1 t.2).imp (fun h ↦ by simp [ψ, h, hB_X₀_pos.ne'])
        (fun h ↦ by simp [ψ, h, neg_div, div_self hB_X₀_pos.ne'])
    have hAd_fix : ∀ t ∈ T, Lie.Ad (I := 𝓡 d) t X₀ = X₀ := fun t ht ↦
      (hAd_pm t ht).resolve_right fun h ↦ by
        obtain ⟨_, -, hxu, hxv⟩ := isPreconnected_univ _ _
          (isOpen_Ioi.preimage hψ_cont) (isOpen_Iio.preimage hψ_cont) hsub_uv
          ⟨1, Set.mem_univ 1, by simp [ψ, Lie.Ad_one, hB_X₀_pos.ne']⟩
          ⟨⟨t, ht⟩, Set.mem_univ _, by simp [ψ, h, neg_div, div_self hB_X₀_pos.ne']⟩
        exact lt_asymm hxu hxv
    have hX₀_comm : ∀ Y ∈ 𝔱, ⁅X₀, Y⁆ = 0 := fun Y hY ↦ by
      have horbit : (fun s : ℝ ↦ Lie.Ad (I := 𝓡 d) (lieExp (I := 𝓡 d) (s • Y)) X₀) = fun _ ↦ X₀ :=
        funext fun s ↦ hAd_fix _
          (Lie.lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup hT.isTorus.isClosed hY s)
      have hderiv := Lie.hasDerivAt_Ad_lieExp_smul_apply_zero (I := 𝓡 d) Y X₀
      rw [horbit] at hderiv; rw [← lie_skew X₀ Y, hderiv.unique (hasDerivAt_const 0 X₀), neg_zero]
    exact hB_X₀_pos.ne' (congrArg
      (fun f : 𝔱 →ₗ[ℝ] ℝ ↦ f ⟨X₀, hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero hX₀_comm⟩)
      (LinearMap.mem_ker.mp hX₀W))
  change 2 ≤ d - Module.finrank ℝ 𝔱; omega

private lemma iteratedDeriv_cexp_const_mul (α : ℂ) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (α * (s : ℂ))) =
      fun s : ℝ ↦ α ^ m * Complex.exp (α * (s : ℂ)) := by
  induction m with
  | zero => funext s; simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]; funext t
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
      simpa only [mul_one] using hc.const_mul α
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)))
        (α * Complex.exp (α * (t : ℂ))) t := by
      simpa only [mul_comm (Complex.exp _) α] using hlin.cexp
    rw [(hd.const_mul (α ^ m)).deriv, pow_succ']; ring

private lemma trigPoly_eq_zero_on_box_imp : ∀ (k n : ℕ) (a b : Fin k → ℝ) (_ : ∀ j, a j < b j)
    (c : torusWeightBox k n → ℂ),
    (∀ θ ∈ Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)),
      ∑ m : torusWeightBox k n, c m *
        ∏ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((m.1 j : ℝ) : ℂ) * (θ j : ℂ)) = 0) →
    c = 0
  | 0, n, _, _, _, c, hc => by
    let θ₀ : Fin 0 → ℝ := Fin.elim0
    have hsum := hc θ₀ (fun j _ ↦ Fin.elim0 j); ext m
    rwa [show ∑ m' : torusWeightBox 0 n, c m' * ∏ j : Fin 0,
        Complex.exp (2 * Real.pi * Complex.I * ((m'.1 j : ℝ) : ℂ) * (θ₀ j : ℂ)) = c m by
      simp only [Fin.prod_univ_zero, mul_one]
      exact Finset.sum_eq_single m
        (fun _ _ hm' ↦ absurd (Subtype.ext (funext fun j ↦ Fin.elim0 j)) hm')
        (fun hm ↦ absurd (Finset.mem_univ m) hm)] at hsum
  | k + 1, n, a, b, hab, c, hc => by
    let consBox (r : ℤ) (hr : r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ))
        (m' : torusWeightBox k n) : torusWeightBox (k + 1) n :=
      ⟨Fin.cons r m'.1, mem_torusWeightBox_iff.mpr fun j ↦ Fin.cases
        (by simpa [Finset.mem_Icc, abs_le] using hr) (mem_torusWeightBox_iff.mp m'.2) j⟩
    let coeff (r : ℤ) (hr : r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) (θ' : Fin k → ℝ) : ℂ :=
      ∑ m' : torusWeightBox k n, c (consBox r hr m') *
        ∏ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((m'.1 j : ℝ) : ℂ) * (θ' j : ℂ))
    have hcoeff_zero : ∀ (r : ℤ) (hr : r ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) (θ' : Fin k → ℝ),
        θ' ∈ Set.pi Set.univ (fun j ↦ Set.Ioo (a j.succ) (b j.succ)) →
        coeff r hr θ' = 0 := fun r hr θ' hθ' ↦ by
      let g : ℝ → ℂ := fun t ↦ ∑ s ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).attach,
        coeff s.1 s.2 θ' * Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (t : ℂ))
      have hg_zero : ∀ t ∈ Set.Ioo (a 0) (b 0), g t = 0 := fun t ht ↦ by
        let θ : Fin (k + 1) → ℝ := Fin.cons t θ'
        let e : ({x : ℤ // x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)} × torusWeightBox k n) ≃
            torusWeightBox (k + 1) n :=
          { toFun := fun p ↦ consBox p.1.1 p.1.2 p.2
            invFun := fun m ↦ ⟨⟨m.1 0, by
                simpa [Finset.mem_Icc, abs_le] using mem_torusWeightBox_iff.mp m.2 0⟩,
              ⟨Fin.tail m.1, mem_torusWeightBox_iff.mpr fun j ↦
                mem_torusWeightBox_iff.mp m.2 j.succ⟩⟩
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp [consBox]
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [consBox]) }
        have hsplit : g t = ∑ m : torusWeightBox (k + 1) n, c m * ∏ j : Fin (k + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((m.1 j : ℝ) : ℂ) * (θ j : ℂ)) := by
          simp only [g, coeff, Finset.sum_mul, ← Finset.univ_eq_attach]
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv e _ _ fun ⟨⟨_, _⟩, _⟩ ↦ ?_
          rw [Fin.prod_univ_succ]
          simp only [e, θ, Equiv.coe_fn_mk, consBox, Fin.cons_zero, Fin.cons_succ]
          push_cast; ring
        exact hsplit.trans (hc θ fun j _ ↦ Fin.cases ht (fun j' ↦ hθ' j' (Set.mem_univ j')) j)
      let t₀ : ℝ := (a 0 + b 0) / 2
      have ht₀ : t₀ ∈ Set.Ioo (a 0) (b 0) :=
        ⟨by dsimp [t₀]; linarith [hab 0], by dsimp [t₀]; linarith [hab 0]⟩
      have hderiv_zero : ∀ s : ℕ, iteratedDeriv s g t₀ = 0 := fun s ↦ by
        have heq_nhds : g =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℂ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) hg_zero
        rw [heq_nhds.iteratedDeriv_eq s]; simp
      have hderiv_eval : ∀ s : ℕ, iteratedDeriv s g t₀ =
          ∑ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).attach,
            (coeff x.1 x.2 θ' * Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (t₀ : ℂ))) *
              (2 * Real.pi * Complex.I * (x.1 : ℂ)) ^ s := fun s ↦ by
        have hcd : ∀ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).attach,
            ContDiffAt ℝ s (fun t : ℝ ↦ coeff x.1 x.2 θ' *
              Complex.exp (2 * Real.pi * Complex.I * (x.1 : ℂ) * (t : ℂ))) t₀ := fun _ _ ↦
          (((contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
            : ContDiff ℝ ⊤ _).of_le le_top).contDiffAt
        rw [iteratedDeriv_fun_sum (I := (Finset.Icc (-(n : ℤ)) (n : ℤ)).attach) hcd]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]; ring
      let idxEquiv : Fin (2 * n + 1) ≃ {x : ℤ // x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)} :=
        { toFun := fun i ↦ ⟨-(n : ℤ) + (i : ℤ), by
            have := i.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          invFun := fun x ↦ ⟨(x.1 + n).toNat, by have := Finset.mem_Icc.mp x.2; omega⟩
          left_inv := fun i ↦ Fin.ext (by simp only; omega)
          right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            simp only; have := Finset.mem_Icc.mp hx; omega) }
      let f : Fin (2 * n + 1) → ℂ := fun i ↦ 2 * Real.pi * Complex.I * ((idxEquiv i).1 : ℂ)
      let v : Fin (2 * n + 1) → ℂ := fun i ↦
        coeff (idxEquiv i).1 (idxEquiv i).2 θ' *
          Complex.exp (2 * Real.pi * Complex.I * ((idxEquiv i).1 : ℂ) * (t₀ : ℂ))
      have hf_inj : Function.Injective f := fun _ _ h ↦ idxEquiv.injective <| Subtype.ext <|
        Int.cast_injective <| mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) h
      have hv_sum : ∀ s : Fin (2 * n + 1), ∑ i : Fin (2 * n + 1), v i * f i ^ (s : ℕ) = 0 :=
        fun s ↦ by
          have h0 := (hderiv_eval s.1).symm.trans (hderiv_zero s.1)
          rw [← Finset.univ_eq_attach] at h0
          exact (Fintype.sum_equiv idxEquiv _ _ (fun _ ↦ rfl)).trans h0
      have hi₀ := congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hv_sum)
        (idxEquiv.symm ⟨r, hr⟩)
      simp only [v, idxEquiv.apply_symm_apply, Pi.zero_apply] at hi₀
      exact (mul_eq_zero.mp hi₀).resolve_right (Complex.exp_ne_zero _)
    ext m
    have hm0 : m.1 0 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simpa [Finset.mem_Icc, abs_le] using mem_torusWeightBox_iff.mp m.2 0
    let m' : torusWeightBox k n :=
      ⟨Fin.tail m.1, mem_torusWeightBox_iff.mpr fun j ↦ mem_torusWeightBox_iff.mp m.2 j.succ⟩
    exact (Subtype.ext (by simp [consBox, m']) : consBox (m.1 0) hm0 m' = m) ▸
      congrFun (trigPoly_eq_zero_on_box_imp k n (fun j ↦ a j.succ) (fun j ↦ b j.succ)
        (fun j ↦ hab j.succ) (fun m'' ↦ c (consBox (m.1 0) hm0 m'')) (hcoeff_zero (m.1 0) hm0)) m'

/-- **Trigonometric-polynomial `L²` lower bound on open boxes:** on `∏ j, (a j, b j) ⊆ ℝ^k`, the
squared `ℓ²` coefficient norm of a trigonometric polynomial of degree `≤ n` is bounded by `C > 0`
times its `L²` integral over the box. -/
theorem exists_pos_sum_norm_sq_le_setIntegral_trigPoly (k n : ℕ) {a b : Fin k → ℝ}
    (hab : ∀ j, a j < b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : torusWeightBox k n → ℂ,
      ∑ m : torusWeightBox k n, ‖c m‖ ^ 2 ≤
        C * ∫ θ in Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)),
          ‖∑ m : torusWeightBox k n, c m *
            ∏ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((m.1 j : ℝ) : ℂ) *
              (θ j : ℂ))‖ ^ 2 ∂MeasureTheory.volume := by
  let B : Set (Fin k → ℝ) := Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j))
  let P : (torusWeightBox k n → ℂ) → (Fin k → ℝ) → ℂ := fun c θ ↦
    ∑ m : torusWeightBox k n, c m *
      ∏ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * ((m.1 j : ℝ) : ℂ) * (θ j : ℂ))
  have hP_uncurry : Continuous (Function.uncurry fun c θ ↦ ‖P c θ‖ ^ 2) := by
    dsimp [Function.uncurry, P]; fun_prop
  let F : (torusWeightBox k n → ℂ) → ℝ := fun c ↦ ∫ θ in B, ‖P c θ‖ ^ 2 ∂MeasureTheory.volume
  have hF_cont : Continuous F := by
    have hBK_ae : B =ᵐ[MeasureTheory.volume] Set.Icc a b := by
      rw [MeasureTheory.volume_pi]
      exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin k ↦ volume) (f := a) (g := b)
    rw [show F = fun c ↦ ∫ θ in Set.Icc a b, ‖P c θ‖ ^ 2 ∂volume from
      funext fun _ ↦ setIntegral_congr_set hBK_ae]
    exact continuous_parametric_integral_of_continuous hP_uncurry isCompact_Icc
  have hF_pos : ∀ c : torusWeightBox k n → ℂ, c ≠ 0 → 0 < F c := fun c hc ↦ by
    obtain ⟨θ₀, hθ₀B, hP_ne⟩ : ∃ θ₀ ∈ B, P c θ₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hc (trigPoly_eq_zero_on_box_imp k n a b hab c hall)
    have hP_cont : Continuous fun θ ↦ ‖P c θ‖ ^ 2 :=
      hP_uncurry.comp (continuous_const.prodMk continuous_id)
    have hint_B : IntegrableOn (fun θ ↦ ‖P c θ‖ ^ 2) B :=
      (hP_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set fun _ hθ ↦
        ⟨fun j ↦ (hθ j (Set.mem_univ j)).1.le, fun j ↦ (hθ j (Set.mem_univ j)).2.le⟩
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_B]
    exact ((hP_cont.isOpen_preimage _ isOpen_compl_singleton).inter
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)).measure_pos _
      ⟨θ₀, pow_ne_zero 2 (norm_ne_zero_iff.mpr hP_ne), hθ₀B⟩
  let m₀ : torusWeightBox k n := ⟨0, mem_torusWeightBox_iff.mpr fun _ ↦ by simp⟩
  let c₁ : torusWeightBox k n → ℂ := fun m ↦ if m = m₀ then 1 else 0
  have hS_ne : (Metric.sphere (0 : torusWeightBox k n → ℂ) 1).Nonempty := ⟨c₁, by
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m ↦ ?_)
      (by simpa [c₁] using norm_le_pi_norm c₁ m₀)
    by_cases hm : m = m₀ <;> simp [c₁, hm]⟩
  obtain ⟨c₀, hc₀S, hc₀_min⟩ :=
    (isCompact_sphere (0 : torusWeightBox k n → ℂ) 1).exists_isMinOn hS_ne hF_cont.continuousOn
  have hc₀_norm : ‖c₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hc₀S
  have hm_pos : 0 < F c₀ := hF_pos c₀ fun h ↦ by simp [h] at hc₀_norm
  have hcard_pos : 0 < (((2 * n + 1) ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  refine ⟨(((2 * n + 1) ^ k : ℕ) : ℝ) * (F c₀)⁻¹, mul_pos hcard_pos (inv_pos.mpr hm_pos),
    fun c ↦ ?_⟩
  have hsum_le : ∑ m : torusWeightBox k n, ‖c m‖ ^ 2 ≤ (((2 * n + 1) ^ k : ℕ) : ℝ) * ‖c‖ ^ 2 :=
    (Finset.sum_le_sum fun m _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c m) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_torusWeightBox,
            nsmul_eq_mul])
  by_cases hc0 : c = 0
  · subst hc0; simp [F]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    let c' : torusWeightBox k n → ℂ := ((‖c‖⁻¹ : ℝ) : ℂ) • c
    have hP_scale : ∀ θ, ‖P c' θ‖ ^ 2 = (‖c‖ ^ 2)⁻¹ * ‖P c θ‖ ^ 2 := fun θ ↦ by
      have hP_eq : P c' θ = ((‖c‖⁻¹ : ℝ) : ℂ) * P c θ := by
        simp only [P, c', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hP_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
        mul_pow, inv_pow]
    have hmin_le : F c₀ ≤ (‖c‖ ^ 2)⁻¹ * F c :=
      (by simp only [F, hP_scale]; exact integral_const_mul _ _ : F c' = _) ▸
        hc₀_min (by simp [c', norm_smul, inv_mul_cancel₀ hc_pos.ne'])
    have hmul : F c₀ * ‖c‖ ^ 2 ≤ F c := by
      have h := mul_le_mul_of_nonneg_left hmin_le (pow_nonneg hc_pos.le 2)
      rwa [mul_comm (‖c‖ ^ 2), ← mul_assoc (‖c‖ ^ 2),
        mul_inv_cancel₀ (pow_ne_zero 2 hc_pos.ne'), one_mul] at h
    have hnorm_le : ‖c‖ ^ 2 ≤ (F c₀)⁻¹ * F c := by
      calc ‖c‖ ^ 2 = (F c₀)⁻¹ * (F c₀ * ‖c‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        _ ≤ (F c₀)⁻¹ * F c := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm_pos.le)
    exact (hsum_le.trans (mul_le_mul_of_nonneg_left hnorm_le hcard_pos.le)).trans_eq
      (mul_assoc _ _ _).symm

end Papers.arxiv_2410_12282
