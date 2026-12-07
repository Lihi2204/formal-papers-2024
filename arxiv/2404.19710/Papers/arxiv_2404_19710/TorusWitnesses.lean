module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19710.ClassifyingSpaces
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Sphere.Puncture
public import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Concrete Subspace Witnesses on $T^2$ for Appendix Section 6.4

This module constructs explicit closed subspaces of the 2-torus `torus2` $= S^1 \times S^1$
verifying the regimes of Equation (15) and Appendix Tables 1–3 of Beshkov and Einevoll
(`arXiv:2404.19710v3`) under standard Lean axioms:

1. **Points, canonical loops, and contractible patches**: explicit points `eastPoint`,
   `westPoint`, singletons `torus2Singleton`, inner and outer meridian/longitude loops
   `torus2InnerLoop q` and `torus2OuterLoop p`, contractible punctured product charts
   `torus2OpenPatch u v`, exact homologies and image ranks $r_1 = 1$, and the general rank-$2$
   criterion `subspaceH₁ImageRank_eq_two_of_inner_outer` whenever $A$ contains both an inner loop
   and an outer loop.
2. **Contractible circle, Table 1 $(3, 1)$ witness, and Table 2 $(1, 1)$ witness**: the smooth
   nullhomotopic circle `smallCircleRange` inside `torus2OpenPatch westPoint westPoint` (giving
   $(0, 2, 2, 0, \dots)$), the disjoint union of $3$ points and `smallCircleRange`
   (`table1Witness31`, realizing the repaired Table 1 $(3, 1)$ profile $(0, 5, 2, 0, \dots)$), and
   `table2Witness11` $= \mathrm{smallCircleRange} \cup \mathrm{torus2InnerLoop}(\mathrm{westPoint})$
   (realizing Table 2 $(1, 1)$ profile $(0, 2, 2, 0, \dots)$).
3. **Table 3 $(1, 1)$ one-point bouquet witness**: `torus2Bouquet11` $= L_{\mathrm{in}} \cup
   L_{\mathrm{out}} \cong S^1 \vee S^1$ computed by an explicit radial-segment deformation
   retraction and Mayer–Vietoris, realizing $(0, 1)$.

## Main declarations

* `Papers.arxiv_2404_19710.eastPoint`, `Papers.arxiv_2404_19710.westPoint`,
  `Papers.arxiv_2404_19710.torus2InnerLoop`, `Papers.arxiv_2404_19710.torus2OuterLoop`,
  `Papers.arxiv_2404_19710.torus2OpenPatch`
* `Papers.arxiv_2404_19710.subspaceH₁ImageRank_eq_two_of_inner_outer`
* `Papers.arxiv_2404_19710.relativeHomologyRankProfile_torus2_singleton`,
  `Papers.arxiv_2404_19710.relativeHomologyRankProfile_torus2_innerLoop`,
  `Papers.arxiv_2404_19710.relativeHomologyRankProfile_torus2_outerLoop`
* `Papers.arxiv_2404_19710.smallCircleRange`,
  `Papers.arxiv_2404_19710.relativeHomologyRankProfile_torus2_smallCircle`
* `Papers.arxiv_2404_19710.table1Witness31`,
  `Papers.arxiv_2404_19710.table1_3_1_concrete_witness`
* `Papers.arxiv_2404_19710.table2Witness11`,
  `Papers.arxiv_2404_19710.table2_1_1_concrete_witness`
* `Papers.arxiv_2404_19710.torus2Bouquet11`,
  `Papers.arxiv_2404_19710.torus2Bouquet11_relativeHomologyRankProfile`

## Source correspondence

* Appendix Section 6.4, Equation (15) and Tables 1–3 (lines 414–471): concrete geometric witnesses
  for `TopPair.ofSubset` on `torus2`.
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology Metric NormedSpace
open scoped unitInterval EuclideanSpace

/-! ### 1. Circle Coordinates, Torus Projections, Loops, and Image Ranks -/

/-- A point on $S^1 = \mathrm{TopCat.sphere}\, 1$ given by planar coordinates $(x, y)$ satisfying
$x^2 + y^2 = 1$. -/
noncomputable def circlePoint (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : TopCat.sphere.{0} 1 :=
  ⟨⟨!₂[x, y], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖!₂[x, y]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, h]
    nlinarith [norm_nonneg (!₂[x, y] : EuclideanSpace ℝ (Fin 2))]⟩⟩

@[simp]
theorem circlePoint_down_val_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    (circlePoint x y h).down.1 0 = x := by rfl

@[simp]
theorem circlePoint_down_val_one (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    (circlePoint x y h).down.1 1 = y := by rfl

theorem sphere_down_val_sq_sum (z : TopCat.sphere.{0} 1) :
    (z.down.1 0) ^ 2 + (z.down.1 1) ^ 2 = 1 := by
  have hn : ‖z.down.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.down.2
  have hsq : ‖z.down.1‖ ^ 2 = 1 := by rw [hn]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- The basepoint $(1, 0) \in S^1$. -/
noncomputable def eastPoint : TopCat.sphere.{0} 1 := circlePoint 1 0 (by norm_num)

/-- The antipodal point $(-1, 0) \in S^1$. -/
noncomputable def westPoint : TopCat.sphere.{0} 1 := circlePoint (-1) 0 (by norm_num)

theorem westPoint_ne_eastPoint : westPoint ≠ eastPoint := by
  intro h
  have h0 := congrArg (fun p : TopCat.sphere.{0} 1 ↦ p.down.1 0) h
  simp [westPoint, eastPoint] at h0
  norm_num at h0

theorem eastPoint_ne_westPoint : eastPoint ≠ westPoint := westPoint_ne_eastPoint.symm

/-- First coordinate projection $T^2 = S^1 \times S^1 \to S^1$. -/
noncomputable def torus2Pr0 : torus2 ⟶ TopCat.sphere.{0} 1 :=
  TopCat.ofHom ⟨fun f ↦ f 0, continuous_apply 0⟩

/-- Second coordinate projection $T^2 = S^1 \times S^1 \to S^1$. -/
noncomputable def torus2Pr1 : torus2 ⟶ TopCat.sphere.{0} 1 :=
  TopCat.ofHom ⟨fun f ↦ f 1, continuous_apply 1⟩

/-- A singleton $\{p\} \subseteq T^2$ (degenerate $I^2$). -/
def torus2Singleton (p : torus2) : Set torus2 := {p}

/-- An inner loop $S^1 \times \{q\} \subseteq T^2$ at a fixed second coordinate $q \in S^1$. -/
def torus2InnerLoop (q : TopCat.sphere.{0} 1) : Set torus2 := {f | f 1 = q}

/-- An outer loop $\{p\} \times S^1 \subseteq T^2$ at a fixed first coordinate $p \in S^1$. -/
def torus2OuterLoop (p : TopCat.sphere.{0} 1) : Set torus2 := {f | f 0 = p}

@[simp]
theorem mem_torus2InnerLoop_iff (q : TopCat.sphere.{0} 1) (f : torus2) :
    f ∈ torus2InnerLoop q ↔ f 1 = q := Iff.rfl

@[simp]
theorem mem_torus2OuterLoop_iff (p : TopCat.sphere.{0} 1) (f : torus2) :
    f ∈ torus2OuterLoop p ↔ f 0 = p := Iff.rfl

/-- Open contractible product chart $(S^1 \setminus \{u\}) \times (S^1 \setminus \{v\}) \subseteq
T^2$. -/
def torus2OpenPatch (u v : TopCat.sphere.{0} 1) : Set torus2 := {f | f 0 ≠ u ∧ f 1 ≠ v}

theorem isClosed_torus2InnerLoop (q : TopCat.sphere.{0} 1) : IsClosed (torus2InnerLoop q) := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  exact isClosed_eq (continuous_apply 1) continuous_const

theorem isClosed_torus2OuterLoop (p : TopCat.sphere.{0} 1) : IsClosed (torus2OuterLoop p) := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  exact isClosed_eq (continuous_apply 0) continuous_const

/-- Homeomorphism $S^1 \times \{q\} \simeq_t S^1$ via first coordinate projection. -/
noncomputable def torus2InnerLoopHomeomorph (q : TopCat.sphere.{0} 1) :
    torus2InnerLoop q ≃ₜ TopCat.sphere.{0} 1 where
  toFun f := f.1 0
  invFun x := ⟨![x, q], rfl⟩
  left_inv f := by
    ext i
    fin_cases i
    · rfl
    · exact f.2.symm
  right_inv x := rfl
  continuous_toFun := (continuous_apply 0).comp continuous_subtype_val
  continuous_invFun :=
    (continuous_pi fun i ↦
      by fin_cases i <;> [exact continuous_id; exact continuous_const]).subtype_mk _

/-- Homeomorphism $\{p\} \times S^1 \simeq_t S^1$ via second coordinate projection. -/
noncomputable def torus2OuterLoopHomeomorph (p : TopCat.sphere.{0} 1) :
    torus2OuterLoop p ≃ₜ TopCat.sphere.{0} 1 where
  toFun f := f.1 1
  invFun y := ⟨![p, y], rfl⟩
  left_inv f := by
    ext i
    fin_cases i
    · exact f.2.symm
    · rfl
  right_inv y := rfl
  continuous_toFun := (continuous_apply 1).comp continuous_subtype_val
  continuous_invFun :=
    (continuous_pi fun i ↦
      by fin_cases i <;> [exact continuous_const; exact continuous_id]).subtype_mk _

/-- Every open product patch $(S^1 \setminus \{u\}) \times (S^1 \setminus \{v\}) \subseteq T^2$ is
contractible. -/
theorem torus2OpenPatch_contractible (u v : TopCat.sphere.{0} 1) :
    ContractibleSpace (torus2OpenPatch u v) := by
  have : ContractibleSpace ({u.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton u.down
  have : ContractibleSpace ({v.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    TauCeti.contractibleSpace_sphere_compl_singleton v.down
  let e : torus2OpenPatch u v ≃ₜ
      ({u.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ×
        ({v.down}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    { toFun := fun f ↦
        (⟨(f.1 0).down, fun h ↦ f.2.1 (ULift.ext (Subtype.ext (congrArg Subtype.val h)))⟩,
          ⟨(f.1 1).down, fun h ↦ f.2.2 (ULift.ext (Subtype.ext (congrArg Subtype.val h)))⟩)
      invFun := fun p ↦
        ⟨![⟨p.1.1⟩, ⟨p.2.1⟩],
          ⟨fun h ↦ p.1.2 (congrArg ULift.down h), fun h ↦ p.2.2 (congrArg ULift.down h)⟩⟩
      left_inv := fun f ↦ by
        ext i
        fin_cases i <;> rfl
      right_inv := fun p ↦ by
        ext <;> rfl
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_uliftDown.comp ((continuous_apply 0).comp
            continuous_subtype_val)).subtype_mk _
        · exact (continuous_uliftDown.comp ((continuous_apply 1).comp
            continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        refine (continuous_pi fun i ↦ ?_).subtype_mk _
        fin_cases i
        · exact continuous_uliftUp.comp (continuous_subtype_val.comp continuous_fst)
        · exact continuous_uliftUp.comp (continuous_subtype_val.comp continuous_snd) }
  exact e.contractibleSpace

/-- Any subspace $A \subseteq X$ homeomorphic to $S^1$ has $b_0(A) = 1$, $b_1(A) = 1$, and
$H_k(A; K) = 0$ for all $k \ge 2$. -/
theorem subspaceHomology_of_homeomorph_sphere {X : TopCat.{0}} (A : Set X)
    (e : A ≃ₜ TopCat.sphere.{0} 1) (K : Type) [Field K] :
    Module.Finite K (subspaceHomology K A 0) ∧
      Module.finrank K (subspaceHomology K A 0) = 1 ∧
      Module.Finite K (subspaceHomology K A 1) ∧
      Module.finrank K (subspaceHomology K A 1) = 1 ∧
      (∀ k ≥ 2, IsZero (subspaceHomology K A k)) := by
  let iso0 : subspaceHomology K A 0 ≅
      ((singularHomologyFunctor (ModuleCat.{0} K) 0).obj (ModuleCat.of K K)).obj
        (TopCat.sphere.{0} 1) :=
    e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of K K) 0
  let iso1 : subspaceHomology K A 1 ≅
      ((singularHomologyFunctor (ModuleCat.{0} K) 1).obj (ModuleCat.of K K)).obj
        (TopCat.sphere.{0} 1) :=
    e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of K K) 1
  refine ⟨Module.Finite.equiv iso0.symm.toLinearEquiv, ?_,
    Module.Finite.equiv iso1.symm.toLinearEquiv, ?_, ?_⟩
  · rw [iso0.toLinearEquiv.finrank_eq, finrank_singularHomology_circle_zero]
  · rw [iso1.toLinearEquiv.finrank_eq, finrank_singularHomology_circle_one]
  · intro k hk
    exact (isZero_singularHomology_circle_of_ge_two K hk).of_iso
      (e.toHomotopyEquiv.singularHomologyIso (ModuleCat.of K K) k)

section

universe u

/-- If $A \subseteq U \subseteq X$ and $U$ is contractible, then $\iota_1^* : H_1(A; K) \to
H_1(X; K)$ is zero. -/
theorem subspaceInclusionHomologyMap_eq_zero_of_subset_contractible
    (K : Type u) [Field K] {X : TopCat.{u}} {A U : Set X} (hAU : A ⊆ U)
    [ContractibleSpace U] :
    subspaceInclusionHomologyMap K A 1 = 0 := by
  let R := ModuleCat.of K K
  let F := (singularHomologyFunctor (ModuleCat.{u} K) 1).obj R
  let j : TopCat.of A ⟶ TopCat.of U := TopCat.ofHom (ContinuousMap.inclusion hAU)
  have hiA : subspaceInclusionHomologyMap K A 1 =
      F.map (TopCat.ofHom (ContinuousMap.subtypeVal A)) := by rfl
  have hiU : subspaceInclusionHomologyMap K U 1 =
      F.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) := by rfl
  have hcomp : subspaceInclusionHomologyMap K A 1 =
      F.map j ≫ subspaceInclusionHomologyMap K U 1 := by
    rw [hiA, hiU, ← F.map_comp]
    congr 1
  rw [hcomp, (isZero_subspaceHomology_of_contractible K U).2.2.2, comp_zero]

/-- Any constant continuous map induces zero on singular homology in degree $k \ge 1$. -/
theorem singularHomologyFunctor_map_const_eq_zero (K : Type u) [CommRing K]
    {X Y : TopCat.{u}} (y₀ : Y) {k : ℕ} (hk : 1 ≤ k) :
    ((singularHomologyFunctor (ModuleCat.{u} K) k).obj (ModuleCat.of K K)).map
      (TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩ : X ⟶ Y) = 0 := by
  let R := ModuleCat.of K K
  let F := (singularHomologyFunctor (ModuleCat.{u} K) k).obj R
  let f₁ : X ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let f₂ : TopCat.of PUnit.{u + 1} ⟶ Y := TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩
  have hfac : (TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩ : X ⟶ Y) = f₁ ≫ f₂ := by
    ext x; rfl
  have : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) := inferInstance
  have hZ : IsZero (F.obj (TopCat.of PUnit.{u + 1})) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} K) k R
      (TopCat.of PUnit.{u + 1}) (by omega)
  rw [hfac, F.map_comp, hZ.eq_of_tgt (F.map f₁) 0, zero_comp]

end

private theorem subspaceH₁ImageRank_eq_one_of_proj_homeomorph
    (K : Type) [Field K] (A : Set torus2) (e : A ≃ₜ TopCat.sphere.{0} 1)
    (pr : torus2 ⟶ TopCat.sphere.{0} 1) (hpr : ∀ x : A, pr x.1 = e x)
    (hb₁ : Module.finrank K (subspaceHomology K A 1) = 1) :
    subspaceH₁ImageRank K A = 1 := by
  let R := ModuleCat.of K K
  let F := (singularHomologyFunctor (ModuleCat.{0} K) 1).obj R
  let incl : TopCat.of A ⟶ torus2 := TopCat.ofHom (ContinuousMap.subtypeVal A)
  let iso := e.toHomotopyEquiv.singularHomologyIso R 1
  have hcomp : subspaceInclusionHomologyMap K A 1 ≫ F.map pr = iso.hom := by
    have hiso : iso.hom = F.map (TopCat.ofHom (e : C(A, TopCat.sphere.{0} 1))) :=
      e.toHomotopyEquiv.singularHomologyIso_hom R 1
    have hiA : subspaceInclusionHomologyMap K A 1 = F.map incl := by rfl
    rw [hiso, hiA, ← F.map_comp]
    congr 1
    ext x
    exact hpr x
  have hinj : Function.Injective (subspaceInclusionHomologyMap K A 1).hom := by
    have hcompInj : Function.Injective
        ((subspaceInclusionHomologyMap K A 1 ≫ F.map pr).hom) := by
      rw [hcomp]
      exact (ModuleCat.mono_iff_injective iso.hom).mp inferInstance
    intro a b hab
    exact hcompInj (by simp [ModuleCat.hom_comp, hab])
  change Module.finrank K (LinearMap.range (subspaceInclusionHomologyMap K A 1).hom) = 1
  rw [(LinearEquiv.ofInjective _ hinj).finrank_eq.symm, hb₁]

/-- Homology of an inner loop $S^1 \times \{q\} \subseteq T^2$. -/
theorem torus2InnerLoop_homology (K : Type) [Field K] (q : TopCat.sphere.{0} 1) :
    Module.Finite K (subspaceHomology K (torus2InnerLoop q) 0) ∧
      Module.finrank K (subspaceHomology K (torus2InnerLoop q) 0) = 1 ∧
      Module.Finite K (subspaceHomology K (torus2InnerLoop q) 1) ∧
      Module.finrank K (subspaceHomology K (torus2InnerLoop q) 1) = 1 ∧
      (∀ k ≥ 2, IsZero (subspaceHomology K (torus2InnerLoop q) k)) :=
  subspaceHomology_of_homeomorph_sphere (torus2InnerLoop q) (torus2InnerLoopHomeomorph q) K

/-- Homology of an outer loop $\{p\} \times S^1 \subseteq T^2$. -/
theorem torus2OuterLoop_homology (K : Type) [Field K] (p : TopCat.sphere.{0} 1) :
    Module.Finite K (subspaceHomology K (torus2OuterLoop p) 0) ∧
      Module.finrank K (subspaceHomology K (torus2OuterLoop p) 0) = 1 ∧
      Module.Finite K (subspaceHomology K (torus2OuterLoop p) 1) ∧
      Module.finrank K (subspaceHomology K (torus2OuterLoop p) 1) = 1 ∧
      (∀ k ≥ 2, IsZero (subspaceHomology K (torus2OuterLoop p) k)) :=
  subspaceHomology_of_homeomorph_sphere (torus2OuterLoop p) (torus2OuterLoopHomeomorph p) K

/-- Every inner loop `torus2InnerLoop q` has $r_1 = \mathrm{rank}(\mathrm{im}\, \iota_1^*) = 1$. -/
theorem torus2InnerLoop_subspaceH₁ImageRank (K : Type) [Field K] (q : TopCat.sphere.{0} 1) :
    subspaceH₁ImageRank K (torus2InnerLoop q) = 1 :=
  subspaceH₁ImageRank_eq_one_of_proj_homeomorph K (torus2InnerLoop q)
    (torus2InnerLoopHomeomorph q) torus2Pr0 (fun _ ↦ rfl)
    (torus2InnerLoop_homology K q).2.2.2.1

/-- Every outer loop `torus2OuterLoop p` has $r_1 = \mathrm{rank}(\mathrm{im}\, \iota_1^*) = 1$. -/
theorem torus2OuterLoop_subspaceH₁ImageRank (K : Type) [Field K] (p : TopCat.sphere.{0} 1) :
    subspaceH₁ImageRank K (torus2OuterLoop p) = 1 :=
  subspaceH₁ImageRank_eq_one_of_proj_homeomorph K (torus2OuterLoop p)
    (torus2OuterLoopHomeomorph p) torus2Pr1 (fun _ ↦ rfl)
    (torus2OuterLoop_homology K p).2.2.2.1

/-- **Full-image-rank criterion on $T^2$**: any subspace $A \subseteq T^2$ containing both an
inner loop $S^1 \times \{q_0\}$ and an outer loop $\{p_0\} \times S^1$ satisfies
$r_1 = \dim_K(\mathrm{im}\, \iota_1^*) = 2$. -/
theorem subspaceH₁ImageRank_eq_two_of_inner_outer (K : Type) [Field K]
    (A : Set torus2) {q₀ p₀ : TopCat.sphere.{0} 1}
    (hin : torus2InnerLoop q₀ ⊆ A) (hout : torus2OuterLoop p₀ ⊆ A) :
    subspaceH₁ImageRank K A = 2 := by
  let R := ModuleCat.of K K
  let F := (singularHomologyFunctor (ModuleCat.{0} K) 1).obj R
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  let H1T2 := F.obj torus2
  let i₁ : subspaceHomology K A 1 ⟶ H1T2 := subspaceInclusionHomologyMap K A 1
  let pmap : H1T2 →ₗ[K] H1S1 × H1S1 :=
    (F.map torus2Pr0).hom.prod (F.map torus2Pr1).hom
  let rng := LinearMap.range i₁.hom
  let res : rng →ₗ[K] H1S1 × H1S1 := pmap.domRestrict rng
  have hsurj : Function.Surjective res := by
    rintro ⟨u, v⟩
    let ein : TopCat.sphere.{0} 1 ⟶ TopCat.of (torus2InnerLoop q₀) :=
      TopCat.ofHom ((torus2InnerLoopHomeomorph q₀).symm :
        C(TopCat.sphere.{0} 1, torus2InnerLoop q₀))
    let jin : TopCat.of (torus2InnerLoop q₀) ⟶ TopCat.of A :=
      TopCat.ofHom (ContinuousMap.inclusion hin)
    let eout : TopCat.sphere.{0} 1 ⟶ TopCat.of (torus2OuterLoop p₀) :=
      TopCat.ofHom ((torus2OuterLoopHomeomorph p₀).symm :
        C(TopCat.sphere.{0} 1, torus2OuterLoop p₀))
    let jout : TopCat.of (torus2OuterLoop p₀) ⟶ TopCat.of A :=
      TopCat.ofHom (ContinuousMap.inclusion hout)
    let inclA : TopCat.of A ⟶ torus2 := TopCat.ofHom (ContinuousMap.subtypeVal A)
    have hidIn : (ein ≫ jin) ≫ inclA ≫ torus2Pr0 = 𝟙 (TopCat.sphere.{0} 1) := by ext x; rfl
    have hconstIn : (ein ≫ jin) ≫ inclA ≫ torus2Pr1 =
        TopCat.ofHom ⟨fun _ ↦ q₀, continuous_const⟩ := by ext x; rfl
    have hconstOut : (eout ≫ jout) ≫ inclA ≫ torus2Pr0 =
        TopCat.ofHom ⟨fun _ ↦ p₀, continuous_const⟩ := by ext y; rfl
    have hidOut : (eout ≫ jout) ≫ inclA ≫ torus2Pr1 = 𝟙 (TopCat.sphere.{0} 1) := by ext y; rfl
    let α : subspaceHomology K A 1 := (F.map (ein ≫ jin)).hom u
    let β : subspaceHomology K A 1 := (F.map (eout ≫ jout)).hom v
    refine ⟨⟨i₁.hom (α + β), ⟨α + β, rfl⟩⟩, ?_⟩
    have hiA : i₁ = F.map inclA := by rfl
    have h0in : F.map (ein ≫ jin) ≫ i₁ ≫ F.map torus2Pr0 = 𝟙 H1S1 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hidIn, F.map_id]
    have h1in : F.map (ein ≫ jin) ≫ i₁ ≫ F.map torus2Pr1 = 0 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hconstIn]
      exact singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) K q₀ le_rfl
    have h0out : F.map (eout ≫ jout) ≫ i₁ ≫ F.map torus2Pr0 = 0 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hconstOut]
      exact singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) K p₀ le_rfl
    have h1out : F.map (eout ≫ jout) ≫ i₁ ≫ F.map torus2Pr1 = 𝟙 H1S1 := by
      rw [hiA, ← F.map_comp, ← F.map_comp, hidOut, F.map_id]
    have hp0a : (F.map torus2Pr0).hom (i₁.hom α) = u := by
      have h := congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h0in
      simpa [α, ModuleCat.hom_comp] using h
    have hp1a : (F.map torus2Pr1).hom (i₁.hom α) = 0 := by
      have h := congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h1in
      simpa [α, ModuleCat.hom_comp] using h
    have hp0b : (F.map torus2Pr0).hom (i₁.hom β) = 0 := by
      have h := congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h0out
      simpa [β, ModuleCat.hom_comp] using h
    have hp1b : (F.map torus2Pr1).hom (i₁.hom β) = v := by
      have h := congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h1out
      simpa [β, ModuleCat.hom_comp] using h
    ext
    · change (F.map torus2Pr0).hom (i₁.hom (α + β)) = u
      rw [map_add, map_add, hp0a, hp0b, add_zero]
    · change (F.map torus2Pr1).hom (i₁.hom (α + β)) = v
      rw [map_add, map_add, hp1a, hp1b, zero_add]
  have hfinT2 : Module.Finite K H1T2 := inferInstance
  have hfinRng : Module.Finite K rng := inferInstance
  have hdim : Module.finrank K H1T2 = 2 := finrank_singularHomology_torus2_one K
  have hle : Module.finrank K rng ≤ 2 := by
    rw [← hdim]
    exact Submodule.finrank_le rng
  have hge : 2 ≤ Module.finrank K rng := by
    have hr := LinearMap.finrank_range_le res
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      finrank_singularHomology_circle_one K] at hr
    exact hr
  change Module.finrank K rng = 2
  omega

private theorem contractibleSpace_singleton {X : Type*} [TopologicalSpace X] (p : X) :
    ContractibleSpace ({p} : Set X) := by
  let e : ({p} : Set X) ≃ₜ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨p, rfl⟩
      left_inv := fun x ↦ Subtype.ext x.2.symm
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact e.contractibleSpace

/-- Concrete witness for $(T^2, \{p\})$ (Equation (15), Case 1 with $n = 1$):
`relativeHomologyRankProfile K torus2 (torus2Singleton p) = torusRankProfile 1 0 0`. -/
theorem relativeHomologyRankProfile_torus2_singleton (K : Type) [Field K] (p : torus2) :
    relativeHomologyRankProfile K torus2 (torus2Singleton p) = torusRankProfile 1 0 0 := by
  have : ContractibleSpace (torus2Singleton p) := contractibleSpace_singleton p
  rcases isZero_subspaceHomology_of_contractible K (torus2Singleton p) with
    ⟨hH₀fin, hH₀, hHpos, _⟩
  exact (torus_eq15_case1_disks K (torus2Singleton p) (Set.singleton_nonempty p)
    hH₀fin hH₀ hHpos).2.1

/-- Concrete witness for an inner loop $(T^2, S^1 \times \{q\})$ (Equation (15), Case 3 with
$n = 1$): `relativeHomologyRankProfile K torus2 (torus2InnerLoop q) = torusRankProfile 1 1 1`. -/
theorem relativeHomologyRankProfile_torus2_innerLoop (K : Type) [Field K]
    (q : TopCat.sphere.{0} 1) :
    relativeHomologyRankProfile K torus2 (torus2InnerLoop q) = torusRankProfile 1 1 1 := by
  rcases torus2InnerLoop_homology K q with ⟨h0f, h0, h1f, h1, h2⟩
  exact (torus_eq15_case3_parallelLoops K (torus2InnerLoop q)
    ⟨![eastPoint, q], rfl⟩ h0f h0 h1f h1 h2 (torus2InnerLoop_subspaceH₁ImageRank K q)).2.1

/-- Concrete witness for an outer loop $(T^2, \{p\} \times S^1)$ (Equation (15), Case 3 with
$n = 1$): `relativeHomologyRankProfile K torus2 (torus2OuterLoop p) = torusRankProfile 1 1 1`. -/
theorem relativeHomologyRankProfile_torus2_outerLoop (K : Type) [Field K]
    (p : TopCat.sphere.{0} 1) :
    relativeHomologyRankProfile K torus2 (torus2OuterLoop p) = torusRankProfile 1 1 1 := by
  rcases torus2OuterLoop_homology K p with ⟨h0f, h0, h1f, h1, h2⟩
  exact (torus_eq15_case3_parallelLoops K (torus2OuterLoop p)
    ⟨![p, eastPoint], rfl⟩ h0f h0 h1f h1 h2 (torus2OuterLoop_subspaceH₁ImageRank K p)).2.1

/-! ### 2. Contractible Circle, Table 1 $(3, 1)$, and Table 2 $(1, 1)$ Witnesses -/

private noncomputable def arcCirclePoint (t : ℝ) (ht : t ^ 2 ≤ 1) : TopCat.sphere.{0} 1 :=
  circlePoint (Real.sqrt (1 - t ^ 2)) t (by rw [Real.sq_sqrt (by linarith)]; ring)

private theorem arcCirclePoint_pos {t : ℝ} (ht : t ^ 2 < 1) :
    0 < (arcCirclePoint t ht.le).down.1 0 :=
  Real.sqrt_pos.mpr (by linarith)

/-- Smooth embedding $S^1 \hookrightarrow (S^1 \setminus \{\mathrm{westPoint}\})^2 \subset T^2$
sending $(x, y) \in S^1$ to $(\mathrm{arc}(x/2), \mathrm{arc}(y/2))$. -/
noncomputable def smallCircleMap (z : TopCat.sphere.{0} 1) : torus2 :=
  let hx : (z.down.1 0 / 2) ^ 2 ≤ 1 := by
    have := sphere_down_val_sq_sum z
    nlinarith [sq_nonneg (z.down.1 1)]
  let hy : (z.down.1 1 / 2) ^ 2 ≤ 1 := by
    have := sphere_down_val_sq_sum z
    nlinarith [sq_nonneg (z.down.1 0)]
  ![arcCirclePoint (z.down.1 0 / 2) hx, arcCirclePoint (z.down.1 1 / 2) hy]

/-- Concrete contractible circle $S^1 \subset T^2$ lying inside `torus2OpenPatch westPoint
westPoint`. -/
noncomputable def smallCircleRange : Set torus2 := Set.range smallCircleMap

private theorem continuous_arcCirclePoint_comp {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) (hbd : ∀ x, (g x) ^ 2 ≤ 1) :
    Continuous (fun x ↦ arcCirclePoint (g x) (hbd x)) := by
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  fin_cases j
  · exact Real.continuous_sqrt.comp (continuous_const.sub (hg.pow 2))
  · exact hg

private theorem continuous_smallCircleMap : Continuous smallCircleMap := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_arcCirclePoint_comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_uliftDown)).div_const 2)
      (fun z ↦ by
        have hsq := sphere_down_val_sq_sum z
        change (z.down.1 0 / 2) ^ 2 ≤ 1
        nlinarith [sq_nonneg (z.down.1 1)])
  · exact continuous_arcCirclePoint_comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp continuous_uliftDown)).div_const 2)
      (fun z ↦ by
        have hsq := sphere_down_val_sq_sum z
        change (z.down.1 1 / 2) ^ 2 ≤ 1
        nlinarith [sq_nonneg (z.down.1 0)])

private theorem injective_smallCircleMap : Function.Injective smallCircleMap := by
  intro z₁ z₂ h
  have h0 := congrArg (fun f : torus2 ↦ (f 0).down.1 1) h
  have h1 := congrArg (fun f : torus2 ↦ (f 1).down.1 1) h
  simp only [smallCircleMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    arcCirclePoint, circlePoint_down_val_one] at h0 h1
  have hx : z₁.down.1 0 = z₂.down.1 0 := by linarith
  have hy : z₁.down.1 1 = z₂.down.1 1 := by linarith
  apply ULift.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx
  · exact hy

private theorem isClosedEmbedding_smallCircleMap :
    Topology.IsClosedEmbedding smallCircleMap := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact continuous_smallCircleMap.isClosedEmbedding injective_smallCircleMap

/-- Homeomorphism $S^1 \simeq_t \mathrm{smallCircleRange}$ induced by `smallCircleMap`. -/
noncomputable def smallCircleRangeHomeomorph :
    TopCat.sphere.{0} 1 ≃ₜ smallCircleRange :=
  isClosedEmbedding_smallCircleMap.isEmbedding.toHomeomorph

theorem isClosed_smallCircleRange : IsClosed smallCircleRange :=
  isClosedEmbedding_smallCircleMap.isClosed_range

private theorem smallCircleRange_coord_pos {f : torus2} (hf : f ∈ smallCircleRange)
    (i : Fin 2) : 0 < (f i).down.1 0 := by
  rcases hf with ⟨z, rfl⟩
  have hsq : (z.down.1 0) ^ 2 + (z.down.1 1) ^ 2 = 1 := sphere_down_val_sq_sum z
  fin_cases i
  · have hlt : (z.down.1 0 / 2) ^ 2 < 1 := by nlinarith [sq_nonneg (z.down.1 1)]
    exact arcCirclePoint_pos hlt
  · have hlt : (z.down.1 1 / 2) ^ 2 < 1 := by nlinarith [sq_nonneg (z.down.1 0)]
    exact arcCirclePoint_pos hlt

theorem smallCircleRange_subset_openPatch :
    smallCircleRange ⊆ torus2OpenPatch westPoint westPoint := by
  intro f hf
  have h0 : 0 < (f 0).down.1 0 := smallCircleRange_coord_pos hf 0
  have h1 : 0 < (f 1).down.1 0 := smallCircleRange_coord_pos hf 1
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · rw [hw] at h0; simp [westPoint] at h0; linarith
  · rw [hw] at h1; simp [westPoint] at h1; linarith

theorem smallCircleRange_homology (K : Type) [Field K] :
    Module.Finite K (subspaceHomology K smallCircleRange 0) ∧
      Module.finrank K (subspaceHomology K smallCircleRange 0) = 1 ∧
      Module.Finite K (subspaceHomology K smallCircleRange 1) ∧
      Module.finrank K (subspaceHomology K smallCircleRange 1) = 1 ∧
      (∀ k ≥ 2, IsZero (subspaceHomology K smallCircleRange k)) :=
  subspaceHomology_of_homeomorph_sphere smallCircleRange smallCircleRangeHomeomorph.symm K

theorem smallCircleRange_inclusion_eq_zero (K : Type) [Field K] :
    subspaceInclusionHomologyMap K smallCircleRange 1 = 0 := by
  have : ContractibleSpace (torus2OpenPatch westPoint westPoint) :=
    torus2OpenPatch_contractible westPoint westPoint
  exact subspaceInclusionHomologyMap_eq_zero_of_subset_contractible K
    smallCircleRange_subset_openPatch

/-- Concrete witness for a contractible loop $(T^2, S^1)$ (Equation (15), Case 2 with $n = 1$):
`relativeHomologyRankProfile K torus2 smallCircleRange = torusRankProfile 1 1 0`. -/
theorem relativeHomologyRankProfile_torus2_smallCircle (K : Type) [Field K] :
    relativeHomologyRankProfile K torus2 smallCircleRange = torusRankProfile 1 1 0 := by
  rcases smallCircleRange_homology K with ⟨h0f, h0, h1f, h1, h2⟩
  exact (torus_eq15_case2_trivialCircles K smallCircleRange ⟨smallCircleMap eastPoint, ⟨_, rfl⟩⟩
    h0f h0 h1f h1 h2 (smallCircleRange_inclusion_eq_zero K)).2.1

private noncomputable def table1Pt0 : torus2 := ![westPoint, eastPoint]
private noncomputable def table1Pt1 : torus2 := ![circlePoint 0 1 (by norm_num), eastPoint]
private noncomputable def table1Pt2 : torus2 := ![circlePoint 0 (-1) (by norm_num), eastPoint]

private theorem table1Pt_ne :
    table1Pt0 ≠ table1Pt1 ∧ table1Pt0 ≠ table1Pt2 ∧ table1Pt1 ≠ table1Pt2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun f : torus2 ↦ (f 0).down.1 0) h
    simp [table1Pt0, table1Pt1, westPoint] at h0
  · have h0 := congrArg (fun f : torus2 ↦ (f 0).down.1 0) h
    simp [table1Pt0, table1Pt2, westPoint] at h0
  · have h0 := congrArg (fun f : torus2 ↦ (f 0).down.1 1) h
    simp [table1Pt1, table1Pt2] at h0; norm_num at h0

/-- Three distinct points in `torus2` all having first coordinate `(f 0).down.1 0 ≤ 0`, hence
disjoint from `smallCircleRange`. -/
noncomputable def table1Pts3 : Set torus2 :=
  ({table1Pt0} : Set torus2) ∪ ({table1Pt1} ∪ {table1Pt2})

/-- Concrete geometric witness for the $(n, m) = (3, 1)$ cell of Table 1 (`table1Pts3 ∪
smallCircleRange`), consisting of $3$ disjoint points and $1$ trivial circle in $T^2$. -/
noncomputable def table1Witness31 : Set torus2 := table1Pts3 ∪ smallCircleRange

private theorem isClosed_singleton_torus2 (p : torus2) : IsClosed ({p} : Set torus2) := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact isClosed_singleton

private theorem table1Pts3_props (K : Type) [Field K] :
    IsClosed table1Pts3 ∧ Disjoint table1Pts3 smallCircleRange ∧
      Module.Finite K (subspaceHomology K table1Pts3 0) ∧
      Module.finrank K (subspaceHomology K table1Pts3 0) = 3 ∧
      (∀ k ≥ 1, IsZero (subspaceHomology K table1Pts3 k)) ∧
      subspaceInclusionHomologyMap K table1Pts3 1 = 0 := by
  have hC0 : IsClosed ({table1Pt0} : Set torus2) := isClosed_singleton_torus2 table1Pt0
  have hC1 : IsClosed ({table1Pt1} : Set torus2) := isClosed_singleton_torus2 table1Pt1
  have hC2 : IsClosed ({table1Pt2} : Set torus2) := isClosed_singleton_torus2 table1Pt2
  have hD12 : Disjoint ({table1Pt1} : Set torus2) {table1Pt2} :=
    Set.disjoint_singleton.mpr table1Pt_ne.2.2
  have hD0_12 : Disjoint ({table1Pt0} : Set torus2) ({table1Pt1} ∪ {table1Pt2}) := by
    rw [Set.disjoint_union_right]
    exact ⟨Set.disjoint_singleton.mpr table1Pt_ne.1, Set.disjoint_singleton.mpr table1Pt_ne.2.1⟩
  have hDisjSC : Disjoint table1Pts3 smallCircleRange := by
    rw [Set.disjoint_left]
    intro x hx hxSC
    have hpos := smallCircleRange_coord_pos hxSC 0
    rcases hx with rfl | rfl | rfl
    · simp [table1Pt0, westPoint] at hpos; linarith
    · simp [table1Pt1] at hpos
    · simp [table1Pt2] at hpos
  have : ContractibleSpace ({table1Pt0} : Set torus2) := contractibleSpace_singleton table1Pt0
  have : ContractibleSpace ({table1Pt1} : Set torus2) := contractibleSpace_singleton table1Pt1
  have : ContractibleSpace ({table1Pt2} : Set torus2) := contractibleSpace_singleton table1Pt2
  rcases isZero_subspaceHomology_of_contractible K ({table1Pt0} : Set torus2) with
    ⟨h0f, h0, h0pos, h0ι⟩
  rcases isZero_subspaceHomology_of_contractible K ({table1Pt1} : Set torus2) with
    ⟨h1f, h1, h1pos, h1ι⟩
  rcases isZero_subspaceHomology_of_contractible K ({table1Pt2} : Set torus2) with
    ⟨h2f, h2, h2pos, h2ι⟩
  rcases finrank_subspaceHomology_union_of_isClosed_disjoint K hC1 hC2 hD12 0 with ⟨h12f, h12⟩
  have h12pos : ∀ k ≥ 1, IsZero (subspaceHomology K ({table1Pt1} ∪ {table1Pt2}) k) := fun k hk ↦
    isZero_subspaceHomology_union_of_isClosed_disjoint K hC1 hC2 hD12 k (h1pos k hk) (h2pos k hk)
  have h12ι : subspaceInclusionHomologyMap K ({table1Pt1} ∪ {table1Pt2}) 1 = 0 :=
    subspaceInclusionHomologyMap_union_eq_zero K hC1 hC2 hD12 h1ι h2ι
  let r012 := finrank_subspaceHomology_union_of_isClosed_disjoint K hC0 (hC1.union hC2) hD0_12 0
  have h012f : Module.Finite K (subspaceHomology K table1Pts3 0) := r012.1
  have h012 : Module.finrank K (subspaceHomology K table1Pts3 0) =
      Module.finrank K (subspaceHomology K ({table1Pt0} : Set torus2) 0) +
        Module.finrank K (subspaceHomology K ({table1Pt1} ∪ {table1Pt2}) 0) := r012.2
  have h012pos : ∀ k ≥ 1, IsZero (subspaceHomology K table1Pts3 k) := fun k hk ↦
    isZero_subspaceHomology_union_of_isClosed_disjoint K hC0 (hC1.union hC2) hD0_12 k
      (h0pos k hk) (h12pos k hk)
  have h012ι : subspaceInclusionHomologyMap K table1Pts3 1 = 0 :=
    subspaceInclusionHomologyMap_union_eq_zero K hC0 (hC1.union hC2) hD0_12 h0ι h12ι
  refine ⟨hC0.union (hC1.union hC2), hDisjSC, h012f, ?_, h012pos, h012ι⟩
  rw [h012, h0, h12, h1, h2]

/-- **Concrete Table 1 $(3, 1)$ witness**: `table1Witness31` ($3$ disjoint points plus $1$
trivial circle in $T^2$) has $(H_1, H_2) = (5, 2) \ne (5, 1)$. -/
theorem table1_3_1_concrete_witness (K : Type) [Field K] :
    relativeHomologyRankProfile K torus2 table1Witness31 = torusRankProfile (3 + 1) 1 0 ∧
      (relativeHomologyRankProfile K torus2 table1Witness31 1,
        relativeHomologyRankProfile K torus2 table1Witness31 2) = (5, 2) ∧
      (relativeHomologyRankProfile K torus2 table1Witness31 1,
        relativeHomologyRankProfile K torus2 table1Witness31 2) ≠ (5, 1) := by
  rcases table1Pts3_props K with ⟨hCpts, hDisj, hPts0f, hPts0, hPtsPos, hPtsι⟩
  rcases smallCircleRange_homology K with ⟨hSC0f, hSC0, hSC1f, hSC1, hSC2⟩
  let r0 := finrank_subspaceHomology_union_of_isClosed_disjoint K hCpts isClosed_smallCircleRange
    hDisj 0
  have h0f : Module.Finite K (subspaceHomology K table1Witness31 0) := r0.1
  have h0 : Module.finrank K (subspaceHomology K table1Witness31 0) =
      Module.finrank K (subspaceHomology K table1Pts3 0) +
        Module.finrank K (subspaceHomology K smallCircleRange 0) := r0.2
  have : Subsingleton (subspaceHomology K table1Pts3 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (hPtsPos 1 le_rfl)
  have hPts1f : Module.Finite K (subspaceHomology K table1Pts3 1) := Module.Finite.of_finite
  have hPts1 : Module.finrank K (subspaceHomology K table1Pts3 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  let r1 := finrank_subspaceHomology_union_of_isClosed_disjoint K hCpts isClosed_smallCircleRange
    hDisj 1
  have h1f : Module.Finite K (subspaceHomology K table1Witness31 1) := r1.1
  have h1 : Module.finrank K (subspaceHomology K table1Witness31 1) =
      Module.finrank K (subspaceHomology K table1Pts3 1) +
        Module.finrank K (subspaceHomology K smallCircleRange 1) := r1.2
  have h2 : ∀ k ≥ 2, IsZero (subspaceHomology K table1Witness31 k) := fun k hk ↦
    isZero_subspaceHomology_union_of_isClosed_disjoint K hCpts isClosed_smallCircleRange hDisj k
      (hPtsPos k (by omega)) (hSC2 k hk)
  have hι : subspaceInclusionHomologyMap K table1Witness31 1 = 0 :=
    subspaceInclusionHomologyMap_union_eq_zero K hCpts isClosed_smallCircleRange hDisj hPtsι
      (smallCircleRange_inclusion_eq_zero K)
  refine torus_table1_row3_col1_corrected K table1Witness31
    ⟨table1Pt0, Or.inl (Or.inl rfl)⟩ h0f ?_ h1f ?_ h2 hι
  · rw [h0, hPts0, hSC0]
  · rw [h1, hPts1, hSC1, zero_add]

/-- Concrete geometric witness for the $(n, m) = (1, 1)$ cell of Table 2: disjoint union of
$1$ trivial circle `smallCircleRange` and $1$ inner loop `torus2InnerLoop westPoint` inside $T^2$.
-/
noncomputable def table2Witness11 : Set torus2 :=
  smallCircleRange ∪ torus2InnerLoop westPoint

/-- **Concrete Table 2 $(1, 1)$ witness**: `table2Witness11` realizes $(0, 2, 2, 0, \dots)$. -/
theorem table2_1_1_concrete_witness (K : Type) [Field K] :
    relativeHomologyRankProfile K torus2 table2Witness11 = torusRankProfile (1 + 1) (1 + 1) 1 ∧
      (relativeHomologyRankProfile K torus2 table2Witness11 1,
        relativeHomologyRankProfile K torus2 table2Witness11 2) = (2, 2) := by
  have hDisj : Disjoint smallCircleRange (torus2InnerLoop westPoint) := by
    rw [Set.disjoint_left]
    intro f hfSC hfIn
    have hpos := smallCircleRange_coord_pos hfSC 1
    change f 1 = westPoint at hfIn
    rw [hfIn] at hpos
    simp [westPoint] at hpos
    linarith
  have hCin := isClosed_torus2InnerLoop westPoint
  rcases smallCircleRange_homology K with ⟨hSC0f, hSC0, hSC1f, hSC1, hSC2⟩
  rcases torus2InnerLoop_homology K westPoint with ⟨hI0f, hI0, hI1f, hI1, hI2⟩
  let r0 := finrank_subspaceHomology_union_of_isClosed_disjoint K isClosed_smallCircleRange hCin
    hDisj 0
  have h0f : Module.Finite K (subspaceHomology K table2Witness11 0) := r0.1
  have h0 : Module.finrank K (subspaceHomology K table2Witness11 0) =
      Module.finrank K (subspaceHomology K smallCircleRange 0) +
        Module.finrank K (subspaceHomology K (torus2InnerLoop westPoint) 0) := r0.2
  let r1 := finrank_subspaceHomology_union_of_isClosed_disjoint K isClosed_smallCircleRange hCin
    hDisj 1
  have h1f : Module.Finite K (subspaceHomology K table2Witness11 1) := r1.1
  have h1 : Module.finrank K (subspaceHomology K table2Witness11 1) =
      Module.finrank K (subspaceHomology K smallCircleRange 1) +
        Module.finrank K (subspaceHomology K (torus2InnerLoop westPoint) 1) := r1.2
  have h2 : ∀ k ≥ 2, IsZero (subspaceHomology K table2Witness11 k) := fun k hk ↦
    isZero_subspaceHomology_union_of_isClosed_disjoint K isClosed_smallCircleRange hCin hDisj k
      (hSC2 k hk) (hI2 k hk)
  have hr₁ : subspaceH₁ImageRank K table2Witness11 = 1 := by
    rw [table2Witness11, subspaceH₁ImageRank_union_eq_right_of_left_zero K isClosed_smallCircleRange
      hCin hDisj (smallCircleRange_inclusion_eq_zero K), torus2InnerLoop_subspaceH₁ImageRank]
  refine torus_table2_trivialCircles_and_innerLoops K table2Witness11
    ⟨![eastPoint, westPoint], Or.inr rfl⟩ 1 1 le_rfl h0f ?_ h1f ?_ h2 hr₁
  · rw [h0, hSC0, hI0]
  · rw [h1, hSC1, hI1]

/-! ### 3. Mayer–Vietoris Degree-1 Rank Step and Table 3 One-Point Bouquet Witness -/

section

universe u

/-- Transfer finite-dimensionality, `finrank` in degrees $0, 1$, and higher vanishing along a
homotopy equivalence $X \simeq_h Y$. -/
theorem subspaceHomology_of_homotopyEquiv {K : Type u} [Field K] {Z : TopCat.{u}}
    {A : Set Z} {Y : Type u} [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv A Y)
    {b₀ b₁ : ℕ}
    (hY0f : Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of Y)))
    (hY0 : Module.finrank K (((singularHomologyFunctor (ModuleCat.{u} K) 0).obj
      (ModuleCat.of K K)).obj (TopCat.of Y)) = b₀)
    (hY1f : Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) 1).obj
      (ModuleCat.of K K)).obj (TopCat.of Y)))
    (hY1 : Module.finrank K (((singularHomologyFunctor (ModuleCat.{u} K) 1).obj
      (ModuleCat.of K K)).obj (TopCat.of Y)) = b₁)
    (hYge2 : ∀ k ≥ 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} K) k).obj
      (ModuleCat.of K K)).obj (TopCat.of Y))) :
    Module.Finite K (subspaceHomology K A 0) ∧
      Module.finrank K (subspaceHomology K A 0) = b₀ ∧
      Module.Finite K (subspaceHomology K A 1) ∧
      Module.finrank K (subspaceHomology K A 1) = b₁ ∧
      (∀ k ≥ 2, IsZero (subspaceHomology K A k)) := by
  let R := ModuleCat.of K K
  let iso0 := e.singularHomologyIso R 0
  let iso1 := e.singularHomologyIso R 1
  refine ⟨Module.Finite.equiv iso0.symm.toLinearEquiv, ?_,
    Module.Finite.equiv iso1.symm.toLinearEquiv, ?_, ?_⟩
  · rw [iso0.toLinearEquiv.finrank_eq, hY0]
  · rw [iso1.toLinearEquiv.finrank_eq, hY1]
  · intro k hk
    exact (hYge2 k hk).of_iso (e.singularHomologyIso R k)

end

theorem pathConnectedSpace_union_of_nonempty_inter {X : Type*} [TopologicalSpace X]
    {A B : Set X} [PathConnectedSpace A] [PathConnectedSpace B] (hab : (A ∩ B).Nonempty) :
    PathConnectedSpace ↥(A ∪ B) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  have hA : IsPathConnected A := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hB : IsPathConnected B := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  exact hA.union hB hab

section MayerVietorisStep

universe u v

private theorem isZero_moduleCat_biprod {K : Type*} [Ring K] {M N : ModuleCat.{v} K}
    (hM : IsZero M) (hN : IsZero N) : IsZero (M ⊞ N) := by
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  have : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp hN
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (ModuleCat.biprodIsoProd M N).toLinearEquiv.toEquiv.subsingleton

private theorem module_finite_of_isZero {K : Type*} [Ring K] (M : ModuleCat.{v} K)
    (hM : IsZero M) : Module.Finite K M := by
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  exact Module.Finite.of_finite

private theorem finrank_eq_zero_of_isZero {K : Type*} [Field K] (M : ModuleCat.{v} K)
    (hM : IsZero M) : Module.finrank K M = 0 := by
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  exact Module.finrank_zero_of_subsingleton

private theorem module_finite_biprod {K : Type*} [Ring K] (M N : ModuleCat.{v} K)
    [Module.Finite K M] [Module.Finite K N] : Module.Finite K ↥(M ⊞ N) :=
  Module.Finite.equiv (ModuleCat.biprodIsoProd M N).symm.toLinearEquiv

/-- **Mayer–Vietoris degree-1 homology step**: if $Y$ is path-connected and covered by open sets
$U, V \subseteq Y$ with $H_{\ge 1}(U \cap V) = 0$ and $H_{\ge 2}(U) = H_{\ge 2}(V) = 0$, then
$b_0(Y) = 1$, $H_{\ge 2}(Y) = 0$, and $b_1(Y) = b_1(U) + b_1(V) + b_0(U \cap V) + 1 - (b_0(U) +
b_0(V))$. -/
theorem singularHomology_mayerVietoris_rank_step
    (K : Type u) [Field K] {Y : TopCat.{u}} [PathConnectedSpace Y]
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {b₀UV b₀U b₀V b₁U b₁V : ℕ} (hle : b₀U + b₀V ≤ b₁U + b₁V + b₀UV + 1)
    (h0UVf : Module.Finite K (subspaceHomology K (U ∩ V) 0))
    (h0UV : Module.finrank K (subspaceHomology K (U ∩ V) 0) = b₀UV)
    (hZ_UV : ∀ k ≥ 1, IsZero (subspaceHomology K (U ∩ V) k))
    (h0Uf : Module.Finite K (subspaceHomology K U 0))
    (h0U : Module.finrank K (subspaceHomology K U 0) = b₀U)
    (h1Uf : Module.Finite K (subspaceHomology K U 1))
    (h1U : Module.finrank K (subspaceHomology K U 1) = b₁U)
    (hZ_U : ∀ k ≥ 2, IsZero (subspaceHomology K U k))
    (h0Vf : Module.Finite K (subspaceHomology K V 0))
    (h0V : Module.finrank K (subspaceHomology K V 0) = b₀V)
    (h1Vf : Module.Finite K (subspaceHomology K V 1))
    (h1V : Module.finrank K (subspaceHomology K V 1) = b₁V)
    (hZ_V : ∀ k ≥ 2, IsZero (subspaceHomology K V k)) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) 0).obj
      (ModuleCat.of K K)).obj Y) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{u} K) 0).obj
        (ModuleCat.of K K)).obj Y) = 1 ∧
      Module.Finite K (((singularHomologyFunctor (ModuleCat.{u} K) 1).obj
        (ModuleCat.of K K)).obj Y) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{u} K) 1).obj
        (ModuleCat.of K K)).obj Y) = b₁U + b₁V + b₀UV + 1 - (b₀U + b₀V) ∧
      (∀ k ≥ 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} K) k).obj
        (ModuleCat.of K K)).obj Y)) := by
  let R := ModuleCat.of K K
  let F := fun n : ℕ ↦ (singularHomologyFunctor (ModuleCat.{u} K) n).obj R
  have hfinI : ∀ n, Module.Finite K ((F n).obj (TopCat.of ↥(U ∩ V))) := fun n ↦ by
    rcases n with _ | k
    · exact h0UVf
    · exact module_finite_of_isZero _ (hZ_UV (k + 1) (by omega))
  have hfinU : ∀ n, Module.Finite K ((F n).obj (TopCat.of ↥U)) := fun n ↦ by
    rcases n with _ | _ | k
    · exact h0Uf
    · exact h1Uf
    · exact module_finite_of_isZero _ (hZ_U (k + 2) (by omega))
  have hfinV : ∀ n, Module.Finite K ((F n).obj (TopCat.of ↥V)) := fun n ↦ by
    rcases n with _ | _ | k
    · exact h0Vf
    · exact h1Vf
    · exact module_finite_of_isZero _ (hZ_V (k + 2) (by omega))
  have hZ_Y : ∀ k ≥ 2, IsZero ((F k).obj Y) := fun k hk ↦ by
    have hEx := TopCat.mayerVietoris_exact₃ R hU hV hUV k (k - 1) (by omega)
    have hL : IsZero ((TopCat.toSSet.obj (TopCat.of ↥U)).homology R k ⊞
        (TopCat.toSSet.obj (TopCat.of ↥V)).homology R k) :=
      isZero_moduleCat_biprod (hZ_U k hk) (hZ_V k hk)
    have hR : IsZero ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R (k - 1)) :=
      hZ_UV (k - 1) (by omega)
    exact isZero_of_shortComplex_exact_of_isZero hEx hL hR
  have hZ_red : IsZero ((TauCeti.reducedSingularHomologyFunctor R 0).obj Y) :=
    TauCeti.isZero_reducedSingularHomologyFunctor_zero R Y
  have : Subsingleton ((TauCeti.reducedSingularHomologyFunctor R 0).obj Y) :=
    ModuleCat.isZero_iff_subsingleton.mp hZ_red
  have : Module.Finite K ((TauCeti.reducedSingularHomologyFunctor R 0).obj Y) :=
    Module.Finite.of_finite
  have hY0f : Module.Finite K ((F 0).obj Y) :=
    ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology R 0
  have hY0 : Module.finrank K ((F 0).obj Y) = 1 := by
    rw [ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
      Module.finrank_zero_of_subsingleton, zero_add]
    simp [R, Module.finrank_self]
  have hY1f : Module.Finite K ((F 1).obj Y) := by
    have hEx := TopCat.mayerVietoris_exact₃ R hU hV hUV 1 0 rfl
    have : Module.Finite K ↥((TopCat.toSSet.obj (TopCat.of ↥U)).homology R 1) := h1Uf
    have : Module.Finite K ↥((TopCat.toSSet.obj (TopCat.of ↥V)).homology R 1) := h1Vf
    have : Module.Finite K ↥((TopCat.toSSet.obj (TopCat.of ↥U)).homology R 1 ⊞
        (TopCat.toSSet.obj (TopCat.of ↥V)).homology R 1) :=
      module_finite_biprod _ _
    have : Module.Finite K ↥((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R 0) := h0UVf
    exact module_finite_of_shortComplex_exact hEx
  have hfinY : ∀ n, Module.Finite K ((F n).obj Y) := fun n ↦ by
    rcases n with _ | _ | k
    · exact hY0f
    · exact hY1f
    · exact module_finite_of_isZero _ (hZ_Y (k + 2) (by omega))
  have hsuppI : (Function.support fun n ↦
      Module.finrank K ((F n).obj (TopCat.of ↥(U ∩ V)))).Finite := by
    refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
    by_contra hne
    have hne0 : n ≠ 0 := by simpa [Set.mem_singleton_iff] using hne
    exact hn (finrank_eq_zero_of_isZero _ (hZ_UV n (by omega)))
  have hec := TauCeti.finsum_finrank_singularHomology_mayerVietoris hU hV hUV K hsuppI
  have hsum : finsum (fun n : ℕ ↦ (-1 : ℤ) ^ n *
      (↑(Module.finrank K ((F n).obj (TopCat.of ↥(U ∩ V)))) -
        ↑(Module.finrank K ((F n).obj (TopCat.of ↥U)) +
          Module.finrank K ((F n).obj (TopCat.of ↥V))) +
        ↑(Module.finrank K ((F n).obj Y)))) =
      ∑ n ∈ Finset.range 2, (-1 : ℤ) ^ n *
        (↑(Module.finrank K ((F n).obj (TopCat.of ↥(U ∩ V)))) -
          ↑(Module.finrank K ((F n).obj (TopCat.of ↥U)) +
            Module.finrank K ((F n).obj (TopCat.of ↥V))) +
          ↑(Module.finrank K ((F n).obj Y))) := by
    refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    have hn2 : 2 ≤ n := by omega
    have hi0 : Module.finrank K ((F n).obj (TopCat.of ↥(U ∩ V))) = 0 :=
      finrank_eq_zero_of_isZero _ (hZ_UV n (by omega))
    have hu0 : Module.finrank K ((F n).obj (TopCat.of ↥U)) = 0 :=
      finrank_eq_zero_of_isZero _ (hZ_U n hn2)
    have hv0 : Module.finrank K ((F n).obj (TopCat.of ↥V)) = 0 :=
      finrank_eq_zero_of_isZero _ (hZ_V n hn2)
    have hy0 := finrank_eq_zero_of_isZero _ (hZ_Y n hn2)
    exact hn (by simp [hi0, hu0, hv0, hy0])
  change finsum (fun n : ℕ ↦ (-1 : ℤ) ^ n *
      (↑(Module.finrank K ((F n).obj (TopCat.of ↥(U ∩ V)))) -
        ↑(Module.finrank K ((F n).obj (TopCat.of ↥U)) +
          Module.finrank K ((F n).obj (TopCat.of ↥V))) +
        ↑(Module.finrank K ((F n).obj Y)))) = 0 at hec
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one] at hec
  have h1UV0 : Module.finrank K ((F 1).obj (TopCat.of ↥(U ∩ V))) = 0 :=
    finrank_eq_zero_of_isZero _ (hZ_UV 1 le_rfl)
  change Module.finrank K ((F 0).obj (TopCat.of ↥(U ∩ V))) = b₀UV at h0UV
  change Module.finrank K ((F 0).obj (TopCat.of ↥U)) = b₀U at h0U
  change Module.finrank K ((F 1).obj (TopCat.of ↥U)) = b₁U at h1U
  change Module.finrank K ((F 0).obj (TopCat.of ↥V)) = b₀V at h0V
  change Module.finrank K ((F 1).obj (TopCat.of ↥V)) = b₁V at h1V
  rw [h0UV, h0U, h0V, hY0, h1UV0, h1U, h1V] at hec
  simp only [pow_zero, one_mul, pow_one, neg_one_mul, Nat.cast_zero, zero_sub] at hec
  have hY1 : Module.finrank K ((F 1).obj Y) = b₁U + b₁V + b₀UV + 1 - (b₀U + b₀V) := by omega
  exact ⟨hY0f, hY0, hY1f, hY1, hZ_Y⟩

end MayerVietorisStep

private noncomputable def torusPair (x y : TopCat.sphere.{0} 1) : torus2 := ![x, y]

private theorem torusPair_zero (x y : TopCat.sphere.{0} 1) : torusPair x y 0 = x := by rfl

private theorem torusPair_one (x y : TopCat.sphere.{0} 1) : torusPair x y 1 = y := by rfl

private theorem continuous_torusPair {α : Type*} [TopologicalSpace α]
    {f g : α → TopCat.sphere.{0} 1} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ torusPair (f a) (g a)) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg

private theorem continuous_sphereDownVec :
    Continuous (fun z : ↥(TopCat.sphere.{0} 1) ↦ z.down.1) :=
  continuous_subtype_val.comp continuous_uliftDown

private noncomputable def puncturedCircleVec (t : unitInterval) (z : TopCat.sphere.{0} 1) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - (t : ℝ)) • z.down.1 + (t : ℝ) • eastPoint.down.1

private theorem continuous_puncturedCircleVec :
    Continuous (fun p : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint} ↦
      puncturedCircleVec p.1 p.2.1) := by
  have ht : Continuous (fun p : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint} ↦
      (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun p : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint} ↦
      p.2.1.down.1) :=
    continuous_sphereDownVec.comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_const.sub ht).smul hz).add (ht.smul continuous_const)

private theorem puncturedCircleVec_ne_zero (t : unitInterval) (z : TopCat.sphere.{0} 1)
    (hz : z ≠ westPoint) : puncturedCircleVec t z ≠ 0 := by
  intro h0
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  simp only [puncturedCircleVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply, eastPoint, circlePoint_down_val_zero, circlePoint_down_val_one,
    mul_one, mul_zero, add_zero] at hc0 hc1
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · rw [ht1] at hc0; norm_num at hc0
  · have hsub : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr ht1.ne'
    have hz1 : z.down.1 1 = 0 := (mul_eq_zero.mp hc1).resolve_left hsub
    have hsq := sphere_down_val_sq_sum z
    rw [hz1] at hsq
    have hz0 : z.down.1 0 = 1 ∨ z.down.1 0 = -1 := by
      have : (z.down.1 0 - 1) * (z.down.1 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hz0 with hx | hx
    · rw [hx] at hc0; linarith
    · apply hz
      apply ULift.ext; apply Subtype.ext; ext i
      fin_cases i
      · exact hx
      · simpa [westPoint] using hz1

private noncomputable def puncturedCircleMap :
    C(unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint},
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  TauCeti.normalizeToSphere
    (fun p : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint} ↦
      puncturedCircleVec p.1 p.2.1)
    continuous_puncturedCircleVec
    (fun p ↦ puncturedCircleVec_ne_zero p.1 p.2.1 p.2.2)

private noncomputable def puncturedCircleRetract (t : unitInterval) (z : TopCat.sphere.{0} 1)
    (hz : z ≠ westPoint) : TopCat.sphere.{0} 1 :=
  ⟨puncturedCircleMap (t, ⟨z, hz⟩)⟩

private theorem puncturedCircleRetract_down_val (t : unitInterval) (z : TopCat.sphere.{0} 1)
    (hz : z ≠ westPoint) :
    (puncturedCircleRetract t z hz).down.1 = normalize (puncturedCircleVec t z) := by
  dsimp [puncturedCircleRetract, puncturedCircleMap]
  exact TauCeti.coe_normalizeToSphere_apply
    (fun p : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint} ↦
      puncturedCircleVec p.1 p.2.1)
    continuous_puncturedCircleVec
    (fun p ↦ puncturedCircleVec_ne_zero p.1 p.2.1 p.2.2)
    (t, ⟨z, hz⟩)

private theorem puncturedCircleRetract_ne_west (t : unitInterval) (z : TopCat.sphere.{0} 1)
    (hz : z ≠ westPoint) : puncturedCircleRetract t z hz ≠ westPoint := by
  intro hw
  have hv := congrArg (fun p : TopCat.sphere.{0} 1 ↦ p.down.1) hw
  rw [puncturedCircleRetract_down_val] at hv
  have hnorm_pos : 0 < ‖puncturedCircleVec t z‖ :=
    norm_pos_iff.mpr (puncturedCircleVec_ne_zero t z hz)
  have hvec : puncturedCircleVec t z = ‖puncturedCircleVec t z‖ • westPoint.down.1 := by
    calc
      puncturedCircleVec t z = ‖puncturedCircleVec t z‖ • normalize (puncturedCircleVec t z) :=
        (norm_smul_normalize (puncturedCircleVec t z)).symm
      _ = ‖puncturedCircleVec t z‖ • westPoint.down.1 := by rw [hv]
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
  simp only [puncturedCircleVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    eastPoint, westPoint, circlePoint_down_val_zero, circlePoint_down_val_one,
    mul_one, mul_zero, add_zero, mul_neg] at hc0 hc1 hnorm_pos
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · rw [ht1] at hc0 hnorm_pos; linarith
  · have hsub : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr ht1.ne'
    have hz1 : z.down.1 1 = 0 := (mul_eq_zero.mp hc1).resolve_left hsub
    have hsq := sphere_down_val_sq_sum z
    rw [hz1] at hsq
    have hz0 : z.down.1 0 = 1 ∨ z.down.1 0 = -1 := by
      have : (z.down.1 0 - 1) * (z.down.1 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hz0 with hx | hx
    · rw [hx] at hc0; linarith
    · apply hz
      apply ULift.ext; apply Subtype.ext; ext i
      fin_cases i
      · exact hx
      · simpa [westPoint] using hz1

private theorem puncturedCircleRetract_zero (z : TopCat.sphere.{0} 1) (hz : z ≠ westPoint) :
    puncturedCircleRetract 0 z hz = z := by
  apply ULift.ext; apply Subtype.ext
  rw [puncturedCircleRetract_down_val]
  have hvec : puncturedCircleVec 0 z = z.down.1 := by
    simp [puncturedCircleVec]
  rw [hvec]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp z.down.2)

private theorem puncturedCircleRetract_one (z : TopCat.sphere.{0} 1) (hz : z ≠ westPoint) :
    puncturedCircleRetract 1 z hz = eastPoint := by
  apply ULift.ext; apply Subtype.ext
  rw [puncturedCircleRetract_down_val]
  have hvec : puncturedCircleVec 1 z = eastPoint.down.1 := by
    simp [puncturedCircleVec]
  rw [hvec]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp eastPoint.down.2)

private theorem puncturedCircleRetract_east (t : unitInterval) :
    puncturedCircleRetract t eastPoint eastPoint_ne_westPoint = eastPoint := by
  apply ULift.ext; apply Subtype.ext
  rw [puncturedCircleRetract_down_val]
  have hvec : puncturedCircleVec t eastPoint = eastPoint.down.1 := by
    simp [puncturedCircleVec, ← add_smul]
  rw [hvec]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp eastPoint.down.2)

/-- Concrete geometric witness for the $(1, 1)$ bouquet entry of Table 3: union of the inner
loop $S^1 \times \{e\}$ and the outer loop $\{e\} \times S^1$ meeting at $(e, e) \in T^2$,
homeomorphic to $S^1 \vee S^1$. -/
noncomputable def torus2Bouquet11 : Set torus2 :=
  torus2InnerLoop eastPoint ∪ torus2OuterLoop eastPoint

private def bouquetU : Set (TopCat.of ↥torus2Bouquet11) :=
  {y | y.1 ≠ torusPair eastPoint westPoint}

private def bouquetV : Set (TopCat.of ↥torus2Bouquet11) :=
  {y | y.1 ≠ torusPair westPoint eastPoint}

private theorem isOpen_bouquetU : IsOpen bouquetU := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl

private theorem isOpen_bouquetV : IsOpen bouquetV := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact (isClosed_singleton.preimage continuous_subtype_val).isOpen_compl

private theorem bouquetU_union_bouquetV : bouquetU ∪ bouquetV = Set.univ := by
  ext y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  by_contra h
  simp only [Set.mem_union, bouquetU, bouquetV, Set.mem_ofPred_eq, not_or, not_ne_iff] at h
  have h0 := congrArg (fun f : torus2 ↦ f 0) (h.1.symm.trans h.2)
  exact eastPoint_ne_westPoint h0

private theorem bouquetU_coord1_ne_west (y : bouquetU) : y.1.1 1 ≠ westPoint := by
  intro hw
  rcases y.1.2 with hIn | hOut
  · exact eastPoint_ne_westPoint (hIn.symm.trans hw)
  · apply y.2
    ext i; fin_cases i <;> [exact hOut; exact hw]

private theorem bouquetV_coord0_ne_west (y : bouquetV) : y.1.1 0 ≠ westPoint := by
  intro hw
  rcases y.1.2 with hIn | hOut
  · apply y.2
    ext i; fin_cases i <;> [exact hw; exact hIn]
  · exact eastPoint_ne_westPoint (hOut.symm.trans hw)

private theorem bouquet_mem_of_retract1 {f : torus2} (hf : f ∈ torus2Bouquet11)
    {t : unitInterval} (h1 : f 1 ≠ westPoint) :
    torusPair (f 0) (puncturedCircleRetract t (f 1) h1) ∈ torus2Bouquet11 := by
  rcases hf with hIn | hOut
  · refine Or.inl ?_
    change puncturedCircleRetract t (f 1) h1 = eastPoint
    have heq : (⟨f 1, h1⟩ : {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint}) =
        ⟨eastPoint, eastPoint_ne_westPoint⟩ := Subtype.ext hIn
    change puncturedCircleRetract t _ _ = eastPoint
    simpa [puncturedCircleRetract, heq] using puncturedCircleRetract_east t
  · exact Or.inr hOut

private theorem bouquet_mem_of_retract0 {f : torus2} (hf : f ∈ torus2Bouquet11)
    {t : unitInterval} (h0 : f 0 ≠ westPoint) :
    torusPair (puncturedCircleRetract t (f 0) h0) (f 1) ∈ torus2Bouquet11 := by
  rcases hf with hIn | hOut
  · exact Or.inl hIn
  · refine Or.inr ?_
    change puncturedCircleRetract t (f 0) h0 = eastPoint
    have heq : (⟨f 0, h0⟩ : {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint}) =
        ⟨eastPoint, eastPoint_ne_westPoint⟩ := Subtype.ext hOut
    simpa [puncturedCircleRetract, heq] using puncturedCircleRetract_east t

private noncomputable def bouquetUHomotopyEquiv :
    ContinuousMap.HomotopyEquiv ↥bouquetU ↥(torus2InnerLoop eastPoint) where
  toFun :=
    ⟨fun y ↦ ⟨torusPair (y.1.1 0) eastPoint, rfl⟩,
      (continuous_torusPair
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val))
        continuous_const).subtype_mk _⟩
  invFun :=
    ⟨fun a ↦ ⟨⟨a.1, Or.inl a.2⟩,
      fun h ↦ eastPoint_ne_westPoint (a.2.symm.trans (congrArg (· 1) h))⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  left_inv := ⟨by
    have hcont : Continuous (fun p : unitInterval × ↥bouquetU ↦
        (⟨⟨torusPair (p.2.1.1 0) (puncturedCircleRetract p.1 (p.2.1.1 1)
            (bouquetU_coord1_ne_west p.2)),
          bouquet_mem_of_retract1 p.2.1.2 (bouquetU_coord1_ne_west p.2)⟩, fun h ↦
          puncturedCircleRetract_ne_west p.1 _ (bouquetU_coord1_ne_west p.2)
            (congrArg (· 1) h)⟩ : ↥bouquetU)) := by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      refine continuous_torusPair ?_ ?_
      · exact (continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      · refine continuous_uliftUp.comp (puncturedCircleMap.continuous.comp ?_)
        refine Continuous.prodMk continuous_fst ?_
        exact ((continuous_apply 1).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    exact (ContinuousMap.Homotopy.mk ⟨_, hcont⟩
      (fun y ↦ by
        ext i
        fin_cases i <;> dsimp
        · exact torusPair_zero _ _
        · exact (torusPair_one _ _).trans (puncturedCircleRetract_zero _ _))
      (fun y ↦ by
        ext i
        fin_cases i <;> dsimp
        · exact torusPair_zero _ _
        · exact (torusPair_one _ _).trans (puncturedCircleRetract_one _ _))).symm⟩
  right_inv := ⟨ContinuousMap.Homotopy.mk
    ⟨fun p ↦ p.2, continuous_snd⟩
    (fun a ↦ by
      ext i
      fin_cases i <;> dsimp
      · exact (torusPair_zero _ _).symm
      · exact a.2.trans (torusPair_one _ _).symm)
    (fun _ ↦ rfl)⟩

private noncomputable def bouquetVHomotopyEquiv :
    ContinuousMap.HomotopyEquiv ↥bouquetV ↥(torus2OuterLoop eastPoint) where
  toFun :=
    ⟨fun y ↦ ⟨torusPair eastPoint (y.1.1 1), rfl⟩,
      (continuous_torusPair continuous_const
        ((continuous_apply 1).comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
  invFun :=
    ⟨fun a ↦ ⟨⟨a.1, Or.inr a.2⟩,
      fun h ↦ eastPoint_ne_westPoint (a.2.symm.trans (congrArg (· 0) h))⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  left_inv := ⟨by
    have hcont : Continuous (fun p : unitInterval × ↥bouquetV ↦
        (⟨⟨torusPair (puncturedCircleRetract p.1 (p.2.1.1 0) (bouquetV_coord0_ne_west p.2))
            (p.2.1.1 1),
          bouquet_mem_of_retract0 p.2.1.2 (bouquetV_coord0_ne_west p.2)⟩, fun h ↦
          puncturedCircleRetract_ne_west p.1 _ (bouquetV_coord0_ne_west p.2)
            (congrArg (· 0) h)⟩ : ↥bouquetV)) := by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      refine continuous_torusPair ?_ ?_
      · refine continuous_uliftUp.comp (puncturedCircleMap.continuous.comp ?_)
        refine Continuous.prodMk continuous_fst ?_
        exact ((continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      · exact (continuous_apply 1).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact (ContinuousMap.Homotopy.mk ⟨_, hcont⟩
      (fun y ↦ by
        ext i
        fin_cases i <;> dsimp
        · exact (torusPair_zero _ _).trans (puncturedCircleRetract_zero _ _)
        · exact torusPair_one _ _)
      (fun y ↦ by
        ext i
        fin_cases i <;> dsimp
        · exact (torusPair_zero _ _).trans (puncturedCircleRetract_one _ _)
        · exact torusPair_one _ _)).symm⟩
  right_inv := ⟨ContinuousMap.Homotopy.mk
    ⟨fun p ↦ p.2, continuous_snd⟩
    (fun a ↦ by
      ext i
      fin_cases i <;> dsimp
      · exact a.2.trans (torusPair_zero _ _).symm
      · exact (torusPair_one _ _).symm)
    (fun _ ↦ rfl)⟩

private theorem contractibleSpace_bouquetUV :
    ContractibleSpace ↥(bouquetU ∩ bouquetV) := by
  let pt : ↥(bouquetU ∩ bouquetV) :=
    ⟨⟨torusPair eastPoint eastPoint, Or.inl rfl⟩,
      fun h ↦ eastPoint_ne_westPoint (congrArg (· 1) h),
      fun h ↦ eastPoint_ne_westPoint (congrArg (· 0) h)⟩
  have hmem : ∀ (t : unitInterval) (y : ↥(bouquetU ∩ bouquetV)),
      torusPair
        (puncturedCircleRetract t (y.1.1 0) (bouquetV_coord0_ne_west ⟨y.1, y.2.2⟩))
        (puncturedCircleRetract t (y.1.1 1) (bouquetU_coord1_ne_west ⟨y.1, y.2.1⟩)) ∈
        torus2Bouquet11 := fun t y ↦ by
    rcases y.1.2 with hIn | hOut
    · refine Or.inl ?_
      change puncturedCircleRetract t (y.1.1 1) _ = eastPoint
      have heq : (⟨y.1.1 1, bouquetU_coord1_ne_west ⟨y.1, y.2.1⟩⟩ :
          {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint}) =
          ⟨eastPoint, eastPoint_ne_westPoint⟩ := Subtype.ext hIn
      simpa [puncturedCircleRetract, heq] using puncturedCircleRetract_east t
    · refine Or.inr ?_
      change puncturedCircleRetract t (y.1.1 0) _ = eastPoint
      have heq : (⟨y.1.1 0, bouquetV_coord0_ne_west ⟨y.1, y.2.2⟩⟩ :
          {z : ↥(TopCat.sphere.{0} 1) // z ≠ westPoint}) =
          ⟨eastPoint, eastPoint_ne_westPoint⟩ := Subtype.ext hOut
      simpa [puncturedCircleRetract, heq] using puncturedCircleRetract_east t
  have hcont : Continuous (fun p : unitInterval × ↥(bouquetU ∩ bouquetV) ↦
      (⟨⟨torusPair
            (puncturedCircleRetract p.1 (p.2.1.1 0) (bouquetV_coord0_ne_west ⟨p.2.1, p.2.2.2⟩))
            (puncturedCircleRetract p.1 (p.2.1.1 1) (bouquetU_coord1_ne_west ⟨p.2.1, p.2.2.1⟩)),
          hmem p.1 p.2⟩,
        fun h ↦ puncturedCircleRetract_ne_west p.1 _ _ (congrArg (· 1) h),
        fun h ↦ puncturedCircleRetract_ne_west p.1 _ _ (congrArg (· 0) h)⟩ :
        ↥(bouquetU ∩ bouquetV))) := by
    refine (Continuous.subtype_mk ?_ _).subtype_mk _
    refine continuous_torusPair ?_ ?_
    · refine continuous_uliftUp.comp (puncturedCircleMap.continuous.comp ?_)
      refine Continuous.prodMk continuous_fst ?_
      exact ((continuous_apply 0).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    · refine continuous_uliftUp.comp (puncturedCircleMap.continuous.comp ?_)
      refine Continuous.prodMk continuous_fst ?_
      exact ((continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let e : ContinuousMap.HomotopyEquiv ↥(bouquetU ∩ bouquetV) Unit :=
    { toFun := ContinuousMap.const _ ()
      invFun := ContinuousMap.const _ pt
      left_inv := ⟨(ContinuousMap.Homotopy.mk ⟨_, hcont⟩
        (fun y ↦ by
          ext i
          fin_cases i <;> dsimp
          · exact (torusPair_zero _ _).trans (puncturedCircleRetract_zero _ _)
          · exact (torusPair_one _ _).trans (puncturedCircleRetract_zero _ _))
        (fun y ↦ by
          ext i
          fin_cases i <;> dsimp
          · exact (torusPair_zero _ _).trans (puncturedCircleRetract_one _ _)
          · exact (torusPair_one _ _).trans (puncturedCircleRetract_one _ _))).symm⟩
      right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }
  exact ⟨⟨e⟩⟩

/-- **Concrete Table 3 $(1, 1)$ one-point bouquet witness**: `torus2Bouquet11`
$= (S^1 \times \{e\}) \cup (\{e\} \times S^1) \simeq_t S^1 \vee S^1$ has
$b_0 = 1$, $b_1 = 2$, $H_{\ge 2} = 0$, $r_1 = 2$, and relative homology rank profile
`torusRankProfile 1 2 2` with $(H_1, H_2) = (0, 1)$. -/
theorem torus2Bouquet11_relativeHomologyRankProfile (K : Type) [Field K] :
    Module.Finite K (subspaceHomology K torus2Bouquet11 0) ∧
      Module.finrank K (subspaceHomology K torus2Bouquet11 0) = 1 ∧
      Module.Finite K (subspaceHomology K torus2Bouquet11 1) ∧
      Module.finrank K (subspaceHomology K torus2Bouquet11 1) = 2 ∧
      (∀ k ≥ 2, IsZero (subspaceHomology K torus2Bouquet11 k)) ∧
      subspaceH₁ImageRank K torus2Bouquet11 = 2 ∧
      relativeHomologyRankProfile K torus2 torus2Bouquet11 = torusRankProfile 1 (1 + 1) 2 ∧
      (relativeHomologyRankProfile K torus2 torus2Bouquet11 1,
        relativeHomologyRankProfile K torus2 torus2Bouquet11 2) = (0, 1) := by
  have : PathConnectedSpace (torus2InnerLoop eastPoint) :=
    (torus2InnerLoopHomeomorph eastPoint).symm.pathConnectedSpace
  have : PathConnectedSpace (torus2OuterLoop eastPoint) :=
    (torus2OuterLoopHomeomorph eastPoint).symm.pathConnectedSpace
  have : PathConnectedSpace (TopCat.of ↥torus2Bouquet11) :=
    pathConnectedSpace_union_of_nonempty_inter
      ⟨![eastPoint, eastPoint], ⟨rfl, rfl⟩⟩
  have : ContractibleSpace ↥(bouquetU ∩ bouquetV) := contractibleSpace_bouquetUV
  rcases isZero_subspaceHomology_of_contractible K (bouquetU ∩ bouquetV) with
    ⟨h0UVf, h0UV, hZ_UV, _⟩
  rcases torus2InnerLoop_homology K eastPoint with ⟨hI0f, hI0, hI1f, hI1, hI2⟩
  rcases torus2OuterLoop_homology K eastPoint with ⟨hO0f, hO0, hO1f, hO1, hO2⟩
  rcases subspaceHomology_of_homotopyEquiv (K := K) bouquetUHomotopyEquiv
      hI0f hI0 hI1f hI1 hI2 with
    ⟨h0Uf, h0U, h1Uf, h1U, hZ_U⟩
  rcases subspaceHomology_of_homotopyEquiv (K := K) bouquetVHomotopyEquiv
      hO0f hO0 hO1f hO1 hO2 with
    ⟨h0Vf, h0V, h1Vf, h1V, hZ_V⟩
  rcases singularHomology_mayerVietoris_rank_step K isOpen_bouquetU isOpen_bouquetV
      bouquetU_union_bouquetV (by omega) h0UVf h0UV hZ_UV h0Uf h0U h1Uf h1U hZ_U
      h0Vf h0V h1Vf h1V hZ_V with
    ⟨h0f, h0, h1f, h1, h2⟩
  have h1' : Module.finrank K (subspaceHomology K torus2Bouquet11 1) = 2 := by
    rw [h1]
  have hr₁ : subspaceH₁ImageRank K torus2Bouquet11 = 2 :=
    subspaceH₁ImageRank_eq_two_of_inner_outer K torus2Bouquet11
      Set.subset_union_left Set.subset_union_right
  rcases torus_table3_bouquet_of_homological K torus2Bouquet11
      ⟨![eastPoint, eastPoint], Or.inl rfl⟩ 1 1 le_rfl le_rfl h0f h0 h1f h1' h2 hr₁ with
    ⟨hprof, hpair⟩
  exact ⟨h0f, h0, h1f, h1', h2, hr₁, hprof, hpair⟩

end Papers.arxiv_2404_19710

