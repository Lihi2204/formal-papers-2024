module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Apruzzi, Sakura Schafer-Nameki,
   Alison Warman, "Non-Invertible Symmetries in 6d from Green-Schwarz Automorphisms",
   arXiv:2411.09674 (v1), https://arxiv.org/abs/2411.09674v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import Papers.arxiv_2411_09674.HalfSpaceGauging
public import Papers.arxiv_2411_09674.SymTFTAlgebra
public import Papers.arxiv_2411_09674.SymTFTTwistAndBoundary
public import TauCeti.AlgebraicTopology.Disk

import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.Kunneth
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Nontrivial 6-Manifold Witness $S^3 \times S^3$ and Source-Discrepancy Disproofs

Formalization of:
1. A nontrivial closed $\mathbb{Z}_2$-Poincaré duality 6-manifold witness $M_6 = S^3 \times S^3$
   (`TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3`), computing all mod-2 cohomology cardinalities,
   the alternating non-zero intersection pairing on $H^3(S^3 \times S^3; \mathbb{Z}_2)$, and
   unconditional non-vacuity of the 6d defect, Fourier, faithfulness, boundary-fusion, and
   collar-Lefschetz theorems (`arXiv:2411.09674v1`).
2. Standard-Lean-axiom disproofs of literal source typographical discrepancies in `eq:GS2C`
   (`main.tex:1308`) and Appendix C (`main.tex:2375-2379, 2426, 2427, 2436`).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology AlgebraicTopology

namespace Papers.arxiv_2411_09674

local notation "Z2Mod" => ModuleCat.of (ZMod 2) (ZMod 2)

/-! ## 1. Mod-2 Homology and Cohomology of $S^3$ and $S^3 \times S^3$ -/

section Sphere3ProdWitness

private abbrev s3Space : TopCat.{0} := TopCat.sphere.{0} 3
private abbrev s3ProdSpace : TopCat.{0} := TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)

private lemma pathConnectedSpace_s3 : PathConnectedSpace s3Space :=
  TauCeti.TopCat.pathConnectedSpace_diskBoundary (n := 4) (by omega)

private lemma pathConnectedSpace_s3Prod : PathConnectedSpace s3ProdSpace := by
  let _ := pathConnectedSpace_s3
  exact inferInstanceAs (PathConnectedSpace (s3Space × s3Space))

private def cohZeroIsoZMod2 (X : TopCat.{0}) [PathConnectedSpace X] :
    X.singularCohomology Z2Mod (ZMod 2) Z2Mod 0 ≃ₗ[ZMod 2] ZMod 2 :=
  let x₀ : X := Classical.arbitrary X
  let sIso : Z2Mod ≅ ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj Z2Mod).obj X :=
    { hom := TauCeti.singularHomology₀Section Z2Mod x₀
      inv := X.singularHomology₀ε Z2Mod
      hom_inv_id := TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀
      inv_hom_id := TauCeti.singularHomology₀ε_singularHomology₀Section _ x₀ }
  (LinearEquiv.ofBijective (X.singularKronecker (ZMod 2) 0)
      (X.singularKronecker_bijective_zero (ZMod 2))).trans
    ((Linear.homCongr (ZMod 2) sIso.symm (Iso.refl Z2Mod)).trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf (ZMod 2) (ZMod 2) (ZMod 2))))

private lemma cohZeroIsoZMod2_constOne (X : TopCat.{0}) [PathConnectedSpace X] :
    cohZeroIsoZMod2 X ((X.singularCochainComplex Z2Mod (ZMod 2) Z2Mod).homologyπ 0
      (X.constSingularCocycle (ZMod 2) (𝟙 Z2Mod))) = 1 := by
  have hk : X.singularKronecker (ZMod 2) 0
      ((X.singularCochainComplex Z2Mod (ZMod 2) Z2Mod).homologyπ 0
        (X.constSingularCocycle (ZMod 2) (𝟙 Z2Mod))) = X.singularHomology₀ε Z2Mod := by
    refine TauCeti.singularHomology₀_hom_ext Z2Mod fun x ↦ ?_
    rw [TauCeti.singularHomology₀Section_singularHomology₀ε]
    let σ := TopCat.toSSetObj₀Equiv.symm x
    have hsec := TauCeti.singularHomology₀Section_def Z2Mod x
    have hι := SSet.ιHomology₀_def Z2Mod σ
    have hkr := X.singularKronecker_homologyπ (ZMod 2) 0
      (X.constSingularCocycle (ZMod 2) (𝟙 Z2Mod))
    have h1 := ((TopCat.toSSet.obj X).chainComplex Z2Mod).liftCycles_i
      ((TopCat.toSSet.obj X).ιChainComplex σ) 0 (by simp) (by simp)
    have h2 := X.iCycles_constSingularCocycle (ZMod 2) (𝟙 Z2Mod)
    have h3 := SSet.ιChainComplex_constCochain (TopCat.toSSet.obj X) (𝟙 Z2Mod) σ
    exact (congrArg (· ≫ _) (hsec.trans hι)).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hkr).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h1).trans <|
      (congrArg (_ ≫ ·) h2).trans h3
  simp only [cohZeroIsoZMod2, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    Linear.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, hk,
    TauCeti.singularHomology₀Section_singularHomology₀ε]
  rfl

private def s3HomologyZeroIso :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 0).obj Z2Mod).obj s3Space ≅ Z2Mod :=
  let _ := pathConnectedSpace_s3
  let x₀ : s3Space := Classical.arbitrary s3Space
  { hom := s3Space.singularHomology₀ε Z2Mod
    inv := TauCeti.singularHomology₀Section Z2Mod x₀
    hom_inv_id := TauCeti.singularHomology₀ε_singularHomology₀Section _ x₀
    inv_hom_id := TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀ }

private def s3HomologyThreeIso :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj s3Space ≅ Z2Mod :=
  ((TauCeti.reducedSingularHomologySuccIso Z2Mod 2).app s3Space).symm ≪≫
    TauCeti.reducedSingularHomologyTopCatSphereIso Z2Mod 3

private lemma finrank_singularHomology_s3 (p : ℕ) :
    Module.finrank (ZMod 2)
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) p).obj Z2Mod).obj s3Space) =
      if p = 0 ∨ p = 3 then 1 else 0 := by
  rcases p with _ | q
  · simp [s3HomologyZeroIso.toLinearEquiv.finrank_eq]
  · by_cases hq : q + 1 = 3
    · obtain rfl : q = 2 := by omega
      simp [s3HomologyThreeIso.toLinearEquiv.finrank_eq]
    · have hz := TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne Z2Mod (n := 3) hq
      have _ := ModuleCat.subsingleton_of_isZero hz
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Module.finrank_zero_of_subsingleton]

private lemma finite_singularHomology_s3 (p : ℕ) :
    Module.Finite (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) p).obj Z2Mod).obj s3Space) := by
  rcases p with _ | q
  · exact .equiv s3HomologyZeroIso.symm.toLinearEquiv
  · by_cases hq : q + 1 = 3
    · obtain rfl : q = 2 := by omega
      exact .equiv s3HomologyThreeIso.symm.toLinearEquiv
    · have hz := TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne Z2Mod (n := 3) hq
      have _ := ModuleCat.subsingleton_of_isZero hz
      infer_instance

private lemma finite_singularHomology_s3Prod (k : ℕ) :
    Module.Finite (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj s3ProdSpace) := by
  have _ := finite_singularHomology_s3
  have eIso : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj (Z2Mod ⊗ Z2Mod)).obj
      (s3Space ⊗ s3Space) ≅
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj s3ProdSpace :=
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).mapIso (λ_ Z2Mod)).app s3ProdSpace
  exact .equiv eIso.toLinearEquiv

private lemma finrank_singularHomology_s3Prod (k : ℕ) :
    Module.finrank (ZMod 2)
        (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj s3ProdSpace) =
      if k = 0 ∨ k = 6 then 1 else if k = 3 then 2 else 0 := by
  have _ := finite_singularHomology_s3
  have eIso : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj (Z2Mod ⊗ Z2Mod)).obj
      (s3Space ⊗ s3Space) ≅
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj s3ProdSpace :=
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).mapIso (λ_ Z2Mod)).app s3ProdSpace
  rw [← eIso.toLinearEquiv.finrank_eq,
    TopCat.finrank_singularHomology_tensor s3Space s3Space Z2Mod Z2Mod k]
  simp_rw [finrank_singularHomology_s3]
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 = 0 ∨ x.1 = 3
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1), zero_mul]

private lemma finite_of_moduleFinite_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] : Finite V :=
  let b := Module.finBasis (ZMod 2) V
  Finite.of_equiv _ b.equivFun.toEquiv.symm

/-- In every degree $k$, the mod-2 singular cohomology $H^k(S^3 \times S^3; \mathbb{Z}_2)$ is
finite. -/
theorem finite_singularCohomology_sphere3_prod_sphere3 (k : ℕ) :
    Finite ((TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)).singularCohomology
      Z2Mod (ZMod 2) Z2Mod k) := by
  have _ := finite_singularHomology_s3Prod k
  have _ : Finite (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj
      s3ProdSpace) := finite_of_moduleFinite_zmod2
  have _ : Finite (Module.Dual (ZMod 2)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj s3ProdSpace)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Finite.of_equiv _ (s3ProdSpace.singularCohomologyDualEquiv (k := ZMod 2) k).symm.toEquiv

private lemma finrank_singularCohomology_s3Prod (k : ℕ) :
    Module.finrank (ZMod 2)
        (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod k) =
      if k = 0 ∨ k = 6 then 1 else if k = 3 then 2 else 0 := by
  have _ := finite_singularHomology_s3Prod k
  rw [(s3ProdSpace.singularCohomologyDualEquiv (k := ZMod 2) k).finrank_eq,
    Subspace.dual_finrank_eq, finrank_singularHomology_s3Prod]

private lemma card_zmod2_vec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {d : ℕ} (hr : Module.finrank (ZMod 2) V = d) : Fintype.card V = 2 ^ d := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V), ZMod.card, hr]

private lemma natCard_zmod2_vec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {d : ℕ} (hr : Module.finrank (ZMod 2) V = d) : Nat.card V = 2 ^ d := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, card_zmod2_vec hr]

/-- Exact mod-2 cohomology cardinalities of $S^3 \times S^3$: $|H^0| = |H^6| = 2$, $|H^3| = 4$, and
$|H^k| = 1$ for all other $k \in \mathbb{N}$. -/
theorem modTwoCohCard_sphere3_prod_sphere3 (k : ℕ) :
    modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) k =
      if k = 0 ∨ k = 6 then 2 else if k = 3 then 4 else 1 := by
  have _ := finite_singularCohomology_sphere3_prod_sphere3 k
  rw [modTwoCohCard_eq_natCard, natCard_zmod2_vec (finrank_singularCohomology_s3Prod k)]
  split_ifs <;> norm_num

/-- On $S^3 \times S^3$, the 6d gauging normalization is $N_{(S^3 \times S^3, \mathbb{Z}_2)} =
1/2$ and the Euler counterterm is $\chi_{(S^3 \times S^3, \mathbb{Z}_2)} = 1$. -/
theorem gaugingNorm6_and_eulerCounterterm6_sphere3_prod_sphere3 :
    gaugingNorm6 (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) = 1 / 2 ∧
    eulerCounterterm6 (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) = 1 := by
  have hg : gaugingNorm6 (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) =
      (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 1 : ℚ) /
        ((modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 2 : ℚ) *
          (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 0 : ℚ)) :=
    rfl
  have he : eulerCounterterm6 (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) =
      ((modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 0 : ℚ) *
          (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 2 : ℚ) *
          (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 4 : ℚ) *
          (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 6 : ℚ)) /
        ((modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 1 : ℚ) *
          (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 3 : ℚ) *
          (modTwoCohCard (TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) 5 : ℚ)) :=
    rfl
  rw [hg, he]
  simp only [modTwoCohCard_sphere3_prod_sphere3]
  norm_num

/-- $H^3(S^3 \times S^3; \mathbb{Z}_2)$ is nontrivial (of cardinality `4`). -/
theorem nontrivial_singularCohomology3_sphere3_prod_sphere3 :
    Nontrivial ((TopCat.of (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)).singularCohomology
      Z2Mod (ZMod 2) Z2Mod 3) := by
  have _ := finite_singularCohomology_sphere3_prod_sphere3 3
  let _ := Fintype.ofFinite (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 3)
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [card_zmod2_vec (finrank_singularCohomology_s3Prod 3)]
  norm_num

private def s3GenHom :
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj Z2Mod).obj s3Space :=
  TauCeti.singularHomologyTopCatSphereGenerator (ZMod 2) 2

private def s3GenCoh : s3Space.singularCohomology Z2Mod (ZMod 2) Z2Mod 3 :=
  TauCeti.singularCohomologyTopCatSphereGenerator (ZMod 2) 2

private def pr1S3 : s3ProdSpace ⟶ s3Space := CartesianMonoidalCategory.fst s3Space s3Space
private def pr2S3 : s3ProdSpace ⟶ s3Space := CartesianMonoidalCategory.snd s3Space s3Space

private def s3ProdE1 : s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 3 :=
  TopCat.singularCohomologyMap pr1S3 3 s3GenCoh

private def s3ProdE2 : s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 3 :=
  TopCat.singularCohomologyMap pr2S3 3 s3GenCoh

private def s3ProdTopCoh : s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 6 :=
  s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 3 6 rfl s3ProdE1 s3ProdE2

private def s3ProdOne0 : s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 0 :=
  (s3ProdSpace.singularCochainComplex Z2Mod (ZMod 2) Z2Mod).homologyπ 0
    (s3ProdSpace.constSingularCocycle (ZMod 2) (𝟙 Z2Mod))

private lemma exists_s3Prod_fund_pairing :
    ∃ μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 6).obj Z2Mod).obj s3ProdSpace,
      s3ProdSpace.singularKronecker (ZMod 2) 6 s3ProdTopCoh μ = 1 := by
  obtain ⟨μ, hμ⟩ := TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul (k := ZMod 2)
    s3Space s3Space (p := 3) (q := 3) (n := 6) rfl s3GenCoh s3GenCoh s3GenHom s3GenHom
  refine ⟨μ, hμ.trans ?_⟩
  rw [s3GenCoh, s3GenHom, TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator,
    mul_one]

private lemma s3Prod_e1_cup_e1 :
    s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 3 6 rfl s3ProdE1 s3ProdE1 =
      0 := by
  have hc := TopCat.singularCup_naturality pr1S3 (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom
    3 3 6 rfl s3GenCoh s3GenCoh
  have _ := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) Z2Mod 3 5 (by decide))
  refine hc.trans ?_
  rw [Subsingleton.elim (s3Space.singularCup _ _ _ _ _ _ _ _ _) 0, map_zero]

private lemma s3Prod_e2_cup_e2 :
    s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 3 6 rfl s3ProdE2 s3ProdE2 =
      0 := by
  have hc := TopCat.singularCup_naturality pr2S3 (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom
    3 3 6 rfl s3GenCoh s3GenCoh
  have _ := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_topCatSphere_of_ne (ZMod 2) Z2Mod 3 5 (by decide))
  refine hc.trans ?_
  rw [Subsingleton.elim (s3Space.singularCup _ _ _ _ _ _ _ _ _) 0, map_zero]

private lemma s3Prod_coh3_span (φ : s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 3) :
    ∃ r₁ r₂ : ZMod 2, φ = r₁ • s3ProdE2 + r₂ • s3ProdE1 := by
  have _ := pathConnectedSpace_s3
  let x₀ : s3Space := Classical.arbitrary s3Space
  let bc := TopCat.singularCohomologySphereProdSlantEquiv Z2Mod s3Space x₀ 0 φ
  have hφ : (TopCat.singularCohomologySphereProdSlantEquiv Z2Mod s3Space x₀ 0).symm bc = φ :=
    (TopCat.singularCohomologySphereProdSlantEquiv Z2Mod s3Space x₀ 0).symm_apply_apply φ
  rw [TopCat.singularCohomologySphereProdSlantEquiv_symm_apply] at hφ
  let r₁ : ZMod 2 := TauCeti.singularCohomologyTopCatSphereEquiv (ZMod 2) Z2Mod 2 bc.1
  let r₂ : ZMod 2 := cohZeroIsoZMod2 s3Space bc.2
  have h1 : TauCeti.singularCohomologyTopCatSphereEquiv (ZMod 2) Z2Mod 2 s3GenCoh = 1 :=
    (TauCeti.singularCohomologyTopCatSphereEquiv_apply (ZMod 2) Z2Mod 2 s3GenCoh).trans
      (TauCeti.singularKronecker_singularCohomologyTopCatSphereGenerator (ZMod 2) 2)
  have hbc1 : bc.1 = r₁ • s3GenCoh :=
    (TauCeti.singularCohomologyTopCatSphereEquiv (ZMod 2) Z2Mod 2).injective
      (by rw [map_smul, h1, smul_eq_mul, mul_one])
  let s3One0 : s3Space.singularCohomology Z2Mod (ZMod 2) Z2Mod 0 :=
    (s3Space.singularCochainComplex Z2Mod (ZMod 2) Z2Mod).homologyπ 0
      (s3Space.constSingularCocycle (ZMod 2) (𝟙 Z2Mod))
  have hbc2 : bc.2 = r₂ • s3One0 :=
    (cohZeroIsoZMod2 s3Space).injective (by
      rw [map_smul, cohZeroIsoZMod2_constOne, smul_eq_mul, mul_one])
  change TopCat.singularCohomologyMap pr2S3 3 bc.1 +
      s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 0 3 (add_comm 3 0)
        s3ProdE1 (TopCat.singularCohomologyMap pr2S3 0 bc.2) = φ at hφ
  have hs3One : TopCat.singularCohomologyMap pr2S3 0 s3One0 = s3ProdOne0 :=
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle _ (ZMod 2) (𝟙 Z2Mod)
  have hr : s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 0 3
      (add_comm 3 0) s3ProdE1 s3ProdOne0 = s3ProdE1 :=
    s3ProdSpace.singularCup_constSingularCocycle_right (ZMod 2)
      (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (S := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (N := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (u := (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
      (μ := (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom)
      (e := 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2)))) (η := 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2))))
      (by rw [MonoidalCategory.unitors_inv_equal])
      (by rw [MonoidalCategory.unitors_equal, whiskerLeft_id, Category.id_comp])
      (add_comm 3 0) s3ProdE1
  refine ⟨r₁, r₂, hφ.symm.trans ?_⟩
  rw [hbc1, hbc2, map_smul, map_smul, map_smul, hs3One, hr]
  rfl

private lemma s3Prod_cup_one0 (α : s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 6) :
    s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 6 0 6 rfl α s3ProdOne0 = α :=
  s3ProdSpace.singularCup_constSingularCocycle_right (ZMod 2)
    (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (S := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (M := 𝟙_ (ModuleCat.{0} (ZMod 2))) (N := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (u := (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv)
    (μ := (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom)
    (e := 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2)))) (η := 𝟙 (𝟙_ (ModuleCat.{0} (ZMod 2))))
    (by rw [MonoidalCategory.unitors_inv_equal])
    (by rw [MonoidalCategory.unitors_equal, whiskerLeft_id, Category.id_comp]) rfl α

private lemma zmod2_one_dim_eq_zero_or_basis {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (hr : Module.finrank (ZMod 2) V = 1) {v : V} (hv : v ≠ 0) (x : V) :
    x = 0 ∨ x = v := by
  classical
  let _ := Fintype.ofFinite V
  have hcard : Fintype.card V = 2 := by rw [card_zmod2_vec hr]; norm_num
  have hset : (Finset.univ : Finset V) = {0, v} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hv.symm, Finset.card_univ, hcard]
  have hx : x ∈ ({0, v} : Finset V) := hset ▸ Finset.mem_univ x
  simpa using hx

private lemma isPoincareDualitySpace_s3Prod_aux :
    ∃ μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 6).obj Z2Mod).obj s3ProdSpace,
      (∀ p q : ℕ, ∀ hpq : p + q = 6,
        Function.Bijective (s3ProdSpace.singularCapWith (ZMod 2) p q 6 hpq μ)) ∧
      (∀ k : ℕ, 6 < k →
        IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj Z2Mod).obj
          s3ProdSpace) ∧
        IsZero (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod k)) := by
  obtain ⟨μ, hμ⟩ := exists_s3Prod_fund_pairing
  refine ⟨μ, fun p q hpq ↦ ?_, fun k hk ↦ ?_⟩
  · have _ := finite_singularCohomology_sphere3_prod_sphere3 p
    have _ := finite_singularHomology_s3Prod q
    have _ : Finite (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) q).obj Z2Mod).obj
        s3ProdSpace) := finite_of_moduleFinite_zmod2
    let _ := Fintype.ofFinite (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod p)
    let _ := Fintype.ofFinite
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) q).obj Z2Mod).obj s3ProdSpace)
    have hcard : Fintype.card (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod p) =
        Fintype.card (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) q).obj Z2Mod).obj
          s3ProdSpace) := by
      rw [card_zmod2_vec (finrank_singularCohomology_s3Prod p),
        card_zmod2_vec (finrank_singularHomology_s3Prod q)]
      have hfin : (if p = 0 ∨ p = 6 then 1 else if p = 3 then 2 else 0) =
          if q = 0 ∨ q = 6 then 1 else if q = 3 then 2 else 0 := by
        have hq : q = 6 - p := by omega
        subst hq
        rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hfin]
    refine (Fintype.bijective_iff_injective_and_card
      (s3ProdSpace.singularCapWith (ZMod 2) p q 6 hpq μ)).mpr ⟨?_, hcard⟩
    refine (injective_iff_map_eq_zero _).mpr fun α hα ↦ ?_
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : q = 6 := by omega
      have h10 : s3ProdOne0 ≠ 0 := fun h0 ↦ by
        have _ := pathConnectedSpace_s3Prod
        have he := cohZeroIsoZMod2_constOne s3ProdSpace
        change cohZeroIsoZMod2 s3ProdSpace s3ProdOne0 = 1 at he
        rw [h0, map_zero] at he
        exact zero_ne_one he
      rcases zmod2_one_dim_eq_zero_or_basis (finrank_singularCohomology_s3Prod 0) h10 α with
        rfl | rfl
      · rfl
      · have hcap := s3ProdSpace.singularCapWith_constSingularCocycle_one (ZMod 2) 6 hpq μ
        change s3ProdSpace.singularCapWith (ZMod 2) 0 6 6 hpq μ s3ProdOne0 = μ at hcap
        rw [hcap] at hα
        rw [hα, map_zero] at hμ
        exact absurd hμ zero_ne_one
    · have _ : Module.Finite (ZMod 2) (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 1) :=
        Module.Finite.of_finite
      have _ := Module.finrank_zero_iff.mp (finrank_singularCohomology_s3Prod 1)
      exact Subsingleton.elim α 0
    · have _ : Module.Finite (ZMod 2) (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 2) :=
        Module.Finite.of_finite
      have _ := Module.finrank_zero_iff.mp (finrank_singularCohomology_s3Prod 2)
      exact Subsingleton.elim α 0
    · obtain rfl : q = 3 := by omega
      obtain ⟨r₁, r₂, rfl⟩ := s3Prod_coh3_span α
      have h_e1 : r₁ = 0 := by
        have hk := congrArg (s3ProdSpace.singularKronecker (ZMod 2) 3 s3ProdE1) hα
        rw [map_zero, s3ProdSpace.singularKronecker_singularCapWith] at hk
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply] at hk
        rw [s3Prod_e1_cup_e1, map_zero, smul_zero, add_zero,
          singularCup_zmod2_comm s3ProdSpace hpq] at hk
        change r₁ • s3ProdSpace.singularKronecker (ZMod 2) 6 s3ProdTopCoh μ = 0 at hk
        rw [hμ, smul_eq_mul, mul_one] at hk
        exact hk
      have h_e2 : r₂ = 0 := by
        have hk := congrArg (s3ProdSpace.singularKronecker (ZMod 2) 3 s3ProdE2) hα
        rw [map_zero, s3ProdSpace.singularKronecker_singularCapWith] at hk
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply] at hk
        rw [s3Prod_e2_cup_e2, map_zero, smul_zero, zero_add] at hk
        change r₂ • s3ProdSpace.singularKronecker (ZMod 2) 6 s3ProdTopCoh μ = 0 at hk
        rw [hμ, smul_eq_mul, mul_one] at hk
        exact hk
      rw [h_e1, h_e2, zero_smul, zero_smul, add_zero]
    · have _ : Module.Finite (ZMod 2) (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 4) :=
        Module.Finite.of_finite
      have _ := Module.finrank_zero_iff.mp (finrank_singularCohomology_s3Prod 4)
      exact Subsingleton.elim α 0
    · have _ : Module.Finite (ZMod 2) (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod 5) :=
        Module.Finite.of_finite
      have _ := Module.finrank_zero_iff.mp (finrank_singularCohomology_s3Prod 5)
      exact Subsingleton.elim α 0
    · obtain rfl : q = 0 := by omega
      have htop : s3ProdTopCoh ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hμ
        simp at hμ
      rcases zmod2_one_dim_eq_zero_or_basis (finrank_singularCohomology_s3Prod 6) htop α with
        rfl | rfl
      · rfl
      · have hk := congrArg (s3ProdSpace.singularKronecker (ZMod 2) 0 s3ProdOne0) hα
        rw [map_zero, s3ProdSpace.singularKronecker_singularCapWith, s3Prod_cup_one0, hμ] at hk
        exact absurd hk one_ne_zero
  · have _ := finite_singularHomology_s3Prod k
    have _ := finite_singularCohomology_sphere3_prod_sphere3 k
    have _ : Module.Finite (ZMod 2) (s3ProdSpace.singularCohomology Z2Mod (ZMod 2) Z2Mod k) :=
      Module.Finite.of_finite
    have _ := Module.finrank_zero_iff.mp ((finrank_singularHomology_s3Prod k).trans
      (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]))
    have _ := Module.finrank_zero_iff.mp ((finrank_singularCohomology_s3Prod k).trans
      (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]))
    exact ⟨ModuleCat.isZero_of_subsingleton _, ModuleCat.isZero_of_subsingleton _⟩

/-- $S^3 \times S^3$ is a $\mathbb{Z}_2$-oriented Poincaré duality space of formal dimension `6`. -/
scoped instance isPoincareDualitySpace_sphere3_prod_sphere3 :
    TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6
      (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3) :=
  (TopologicalSpace.isPoincareDualitySpace_iff (ZMod 2) 6
    (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)).2 isPoincareDualitySpace_s3Prod_aux

private lemma fundamentalClass_s3Prod_eq :
    ∃ μ : ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 6).obj Z2Mod).obj s3ProdSpace,
      TopologicalSpace.fundamentalClass (ZMod 2) 6
        (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3) = μ ∧
      s3ProdSpace.singularKronecker (ZMod 2) 6 s3ProdTopCoh μ = 1 := by
  obtain ⟨μ, hμ⟩ := exists_s3Prod_fund_pairing
  have hμne : μ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hμ; exact zero_ne_one hμ
  have hfc_ne : TopologicalSpace.fundamentalClass (ZMod 2) 6
      (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3) ≠ 0 := fun h0 ↦ by
    have hbij := TopologicalSpace.IsPoincareDualitySpace.bijective_singularCapWith
      (ZMod 2) 6 (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3) (p := 0) (q := 6) rfl
    rw [h0, TopCat.singularCapWith_zero] at hbij
    obtain ⟨α, hα⟩ := hbij.2 μ
    exact hμne (by simpa using hα.symm)
  have _ := finite_singularHomology_s3Prod 6
  have _ : Finite (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 6).obj Z2Mod).obj
      s3ProdSpace) := finite_of_moduleFinite_zmod2
  rcases zmod2_one_dim_eq_zero_or_basis (finrank_singularHomology_s3Prod 6) hμne
      (TopologicalSpace.fundamentalClass (ZMod 2) 6
        (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) with h0 | hEq
  · exact absurd h0 hfc_ne
  · exact ⟨μ, hEq, hμ⟩

/-- The mod-2 intersection pairing on $H^3(S^3 \times S^3; \mathbb{Z}_2)$ is alternating. -/
theorem modTwoIntersectionPairing_sphere3_prod_sphere3_alt :
    ∀ x, modTwoIntersectionPairing (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3) x x = 0 := by
  intro x
  obtain ⟨r₁, r₂, hx⟩ := s3Prod_coh3_span x
  simp only [modTwoIntersectionPairing_def, TopCat.singularIntersectionPairing_apply]
  change s3ProdSpace.singularKronecker (ZMod 2) 6
      (s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 3 6 rfl x x)
      (TopologicalSpace.fundamentalClass (ZMod 2) 6
        (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) = 0
  have hcup : s3ProdSpace.singularCup (ZMod 2) (λ_ Z2Mod).inv (λ_ Z2Mod).hom 3 3 6 rfl x x = 0 := by
    rw [hx]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      s3Prod_e1_cup_e1, s3Prod_e2_cup_e2, smul_zero, zero_add, add_zero]
    rw [singularCup_zmod2_comm s3ProdSpace (by decide)]
    rw [smul_smul, smul_smul, ← add_smul, mul_comm r₂ r₁, CharTwo.add_self_eq_zero, zero_smul]
  rw [hcup, map_zero]
  rfl

/-- The mod-2 intersection pairing on $H^3(S^3 \times S^3; \mathbb{Z}_2)$ is non-zero. -/
theorem modTwoIntersectionPairing_sphere3_prod_sphere3_ne_zero :
    modTwoIntersectionPairing (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3) ≠ 0 := by
  intro h0
  obtain ⟨μ, hfc, hμ⟩ := fundamentalClass_s3Prod_eq
  have h12 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe h0) s3ProdE1))
    s3ProdE2
  rw [LinearMap.zero_apply, LinearMap.zero_apply, modTwoIntersectionPairing_def,
    TopCat.singularIntersectionPairing_apply] at h12
  change s3ProdSpace.singularKronecker (ZMod 2) 6 s3ProdTopCoh
      (TopologicalSpace.fundamentalClass (ZMod 2) 6
        (TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3)) = 0 at h12
  rw [hfc, hμ] at h12
  exact one_ne_zero h12

/-- Unconditional non-vacuity witness on $M_6 = S^3 \times S^3$ (`TopCat.sphere.{0} 3 ×
TopCat.sphere.{0} 3`) and `(S^3 × S^3, diskBoundaryPair 6)`, instantiating quadratic refinements,
6d defect fusions `(4.37)` and `(4.46)-(4.47)`, Fourier $\sigma^2$ and $\mathcal{Z}_Y^2$
identities, faithfulness of `symtftS3Hom`, all 8 boundary fusion laws `(4.70)`, and the
collar–Lefschetz normalization identity. -/
theorem nonvacuity_manifold6_s3_prod_s3 :
    let M₆ := TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3
    let V₁ := (TopCat.of M₆).singularCohomology Z2Mod (ZMod 2) Z2Mod 3
    let B₁ := modTwoIntersectionPairing M₆
    let N : ℂ := (gaugingNorm6 (TopCat.of M₆) : ℂ)
    let χinv : ℂ := (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹
    ∃ (q : QuadraticForm (ZMod 2) V₁) (_ : Fintype V₁)
      (hq : ∀ x y, QuadraticMap.polar q x y = B₁ x y),
      Nontrivial V₁ ∧
      (∀ I : TrialityLabel, d6Op B₁ N q I * d6Op B₁ N q I = χinv • 1) ∧
      ((∀ J, d6Op B₁ N q J * t6Op B₁ N q = χinv • d6Op B₁ N q (gs3BarPerm J)) ∧
        (∀ J, d6Op B₁ N q J * t6BarOp B₁ N q = χinv • d6Op B₁ N q (gs3Perm J)) ∧
        (∀ J, t6Op B₁ N q * d6Op B₁ N q J = χinv • d6Op B₁ N q (gs3Perm J)) ∧
        (∀ J, t6BarOp B₁ N q * d6Op B₁ N q J = χinv • d6Op B₁ N q (gs3BarPerm J)) ∧
        t6Op B₁ N q * t6BarOp B₁ N q = χinv ^ 2 • 1 ∧
        t6BarOp B₁ N q * t6Op B₁ N q = χinv ^ 2 • 1 ∧
        t6Op B₁ N q * t6Op B₁ N q = χinv • t6BarOp B₁ N q ∧
        t6BarOp B₁ N q * t6BarOp B₁ N q = χinv • t6Op B₁ N q) ∧
      (∀ (Z : V₁ → ℂ), gaugeOp B₁ N (gaugeOp B₁ N Z) = χinv • Z) ∧
      (arfKervairePartition N q ^ 2 = χinv) ∧
      Function.Injective (symtftS3Hom B₁ (modTwoIntersectionPairing_nondegenerate M₆) q hq) ∧
      (∀ (p : PolarizationPair),
        let I := p.magnetic; let J := p.electric; let K := thirdLabel J I
        let B₀ : LinearMap.BilinForm (ZMod 2) (ZMod 2) := 0
        let N₀ : ℂ := (1 / 2 : ℂ)
        (stackedDualityTwist B₀ B₁ (N₀ * N) N q p *
            stackedDualityTwistTail B₀ B₁ N q p = condensationDefect5 B₀ B₁ N₀ K) ∧
        (stackedTrialityBarTwist B₀ B₁ (N₀ * N) N q I J *
            stackedTrialityTwistTail B₀ B₁ N q I J = condensationDefect5Pair B₀ B₁ N₀ J I) ∧
        (stackedTrialityTwist B₀ B₁ (N₀ * N) N q I J *
            stackedTrialityBarTwistTail B₀ B₁ N q I J = condensationDefect5Pair B₀ B₁ N₀ I J) ∧
        (stackedTrialityTwist B₀ B₁ (N₀ * N) N q I J *
            stackedTrialityTwistTail B₀ B₁ N q I J =
          arfKervairePartition N q •
            (condensationDefect5Pair B₀ B₁ N₀ I J * stackedTrialityBarTwistTail B₀ B₁ N q I J)) ∧
        (stackedTrialityBarTwist B₀ B₁ (N₀ * N) N q I J *
            stackedTrialityBarTwistTail B₀ B₁ N q I J =
          arfKervairePartition N q •
            (condensationDefect5Pair B₀ B₁ N₀ J I * stackedTrialityTwistTail B₀ B₁ N q I J)) ∧
        (stackedDualityTwist B₀ B₁ (N₀ * N) N q p *
            stackedTrialityBarTwistTail B₀ B₁ N q I J =
          condensationDefect5 B₀ B₁ N₀ K * dualityTwistD6Tail B₀ B₁ N J) ∧
        (stackedTrialityTwist B₀ B₁ (N₀ * N) N q I J *
            stackedDualityTwistTail B₀ B₁ N q p =
          condensationDefect5Pair B₀ B₁ N₀ K I * dualityTwistD6Tail B₀ B₁ N J) ∧
        (N₀ * (Fintype.card (ZMod 2) : ℂ) = 1 →
          dirichletBoundaryHom B₁ p
              (stackedDualityTwist (V₀ := ZMod 2) 0 B₁ (N₀ * N) N q p *
                stackedTrialityTwistTail (V₀ := ZMod 2) 0 B₁ N q I J) =
            dirichletBoundaryHom B₁ p
              (stackedTrialityBarTwist (V₀ := ZMod 2) 0 B₁ (N₀ * N) N q I J *
                stackedDualityTwistTail (V₀ := ZMod 2) 0 B₁ N q p))) ∧
      (relGaugingNorm6 (collarPair M₆) = gaugingNorm5 (TopCat.of M₆) ∧
        modTwoRelCohCard (collarPair M₆) 3 = modTwoCohCard (TopCat.of M₆) 2 ∧
        relGaugingNorm6 (TauCeti.diskBoundaryPair.{0} 6) ^ 2 *
          (modTwoRelCohCard (TauCeti.diskBoundaryPair.{0} 6) 3 : ℚ) =
          (eulerCounterterm6 (TauCeti.diskBoundaryPair.{0} 6).fst)⁻¹ *
            (relGaugingNorm6 (TauCeti.diskBoundaryPair.{0} 6) /
              gaugingNorm6 (TauCeti.diskBoundaryPair.{0} 6).fst)) := by
  classical
  have _ := finite_singularCohomology_sphere3_prod_sphere3 3
  let M₆ := TopCat.sphere.{0} 3 × TopCat.sphere.{0} 3
  let V₁ := (TopCat.of M₆).singularCohomology Z2Mod (ZMod 2) Z2Mod 3
  let B₁ := modTwoIntersectionPairing M₆
  obtain ⟨q, hq⟩ := exists_quadraticForm_modTwoIntersectionPairing M₆
    modTwoIntersectionPairing_sphere3_prod_sphere3_alt
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  have _ : Nontrivial V₁ := nontrivial_singularCohomology3_sphere3_prod_sphere3
  have hB₁_alt : B₁.IsAlt := modTwoIntersectionPairing_sphere3_prod_sphere3_alt
  have hB₁_nd : B₁.Nondegenerate := modTwoIntersectionPairing_nondegenerate M₆
  have hnorm₁ : (gaugingNorm6 (TopCat.of M₆) : ℂ) ^ 2 * (Fintype.card V₁ : ℂ) = 1 := by
    have hgn := gaugingNorm6_and_eulerCounterterm6_sphere3_prod_sphere3.1
    have hcard : Fintype.card V₁ = 4 := card_zmod2_vec (finrank_singularCohomology_s3Prod 3)
    rw [hgn, hcard]
    norm_num
  have hdisk : ∀ k ≤ 6, Finite ((TauCeti.diskBoundaryPair.{0} 6).fst.singularCohomology
      Z2Mod (ZMod 2) Z2Mod k) := fun k _ ↦ by
    rcases k with _ | n
    · have : PathConnectedSpace (TauCeti.diskBoundaryPair.{0} 6).fst :=
        inferInstanceAs (PathConnectedSpace (TopCat.disk.{0} 6))
      exact Finite.of_equiv (ZMod 2)
        (cohZeroIsoZMod2 (TauCeti.diskBoundaryPair.{0} 6).fst).symm.toEquiv
    · have : ContractibleSpace (TauCeti.diskBoundaryPair.{0} 6).fst :=
        inferInstanceAs (ContractibleSpace (TopCat.disk.{0} 6))
      have _ := ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_contractibleSpace Z2Mod (ZMod 2) Z2Mod
          (TauCeti.diskBoundaryPair.{0} 6).fst (Nat.succ_ne_zero n))
      infer_instance
  refine ⟨q, inferInstance, hq, inferInstance,
    fun I ↦ d6Op_mul_self_manifold6 M₆ hq I,
    defect_fusions_manifold6 M₆ hq,
    fun Z ↦ gaugeOp_comp_gaugeOp_manifold6 M₆ hB₁_nd (modTwoIntersectionPairing_isSymm M₆) Z,
    arfKervairePartition_sq_manifold6 M₆ hB₁_nd hq,
    symtftS3Hom_injective hB₁_nd hq,
    fun p ↦ boundary_fusions_4_70 (fun _ ↦ rfl) hB₁_alt hB₁_nd hq hnorm₁ p,
    collar_lefschetz_twist_norm M₆ (TauCeti.diskBoundaryPair.{0} 6)
      disk6Boundary_isLefschetzDualityPair hdisk⟩

end Sphere3ProdWitness

/-! ## 2. Literal Source-Discrepancy Disproofs -/

section SourceDiscrepancies

private lemma thirdLabel_apply (a b : TrialityLabel) :
    thirdLabel a b = match a, b with
      | .S, .C | .C, .S => .V | .S, .V | .V, .S => .C | .C, .V | .V, .C => .S
      | .S, .S => .C | .C, .C => .V | .V, .V => .S := by cases a <;> cases b <;> rfl

/-- For distinct $J \neq I$, `thirdLabel J I` differs from $I$. -/
theorem thirdLabel_ne_right {J I : TrialityLabel} (h : J ≠ I) : thirdLabel J I ≠ I := by
  cases J <;> cases I <;> solve | exact absurd rfl h | decide

/-- Literal `eq:GS2C` (`main.tex:1308`) writes $c_3^{(C)} \leftrightarrow c_3^{(V)}$, which fails
since the true reflection $\mathrm{GS2}^{(C)}$ fixes $c_3^{(C)}$. -/
theorem eq_gs2c_literal_disproof :
    ∃ c : TrialityLabel → ZMod 2, gsFieldTransform (gs2Perm .C) c .C ≠ c .V := by
  refine ⟨fun x ↦ match x with | .C => 1 | _ => 0, ?_⟩
  decide

/-- Literal Appendix C line 2426 (`main.tex:2426`) asserts $D_6^{(I)}(L_J, \overline{L}_I) =
(L_J, \overline{L}_K) = \tau(L_J, \overline{L}_I)$, which is false for every polarization pair. -/
theorem appC_gs2I_literal_disproof :
    ∀ p : PolarizationPair, gs2Perm p.magnetic • p ≠ tauOp p := by
  intro ⟨J, I, hne⟩
  cases J <;> cases I <;> first | exact absurd rfl hne |
    simp [PolarizationPair.ext_iff, tauOp_def, thirdLabel_apply]

/-- Literal Appendix C line 2427 (`main.tex:2427`) asserts $D_6^{(J)}(L_J, \overline{L}_I) =
(L_K, \overline{L}_I)$, which is false for every polarization pair. -/
theorem appC_gs2J_literal_disproof :
    ∀ p : PolarizationPair, gs2Perm p.electric • p ≠
      ⟨thirdLabel p.electric p.magnetic, p.magnetic, thirdLabel_ne_right p.ne⟩ := by
  intro ⟨J, I, hne⟩
  cases J <;> cases I <;> first | exact absurd rfl hne |
    simp [PolarizationPair.ext_iff, thirdLabel_apply]

/-- Literal Appendix C line 2436 (`main.tex:2436`) lists $D_6^{(I)} \tau$ and $D_6^{(J)}
\tau\sigma\tau$ as closed loops fixing every boundary polarization, whereas both fail on every
polarization pair. -/
theorem appC_closed_loops_literal_disproof :
    ∀ p : PolarizationPair,
      gs2Perm p.magnetic • tauOp p ≠ p ∧
      gs2Perm p.electric • tauOp (sigmaOp (tauOp p)) ≠ p := by
  intro ⟨J, I, hne⟩
  cases J <;> cases I <;> first | exact absurd rfl hne |
    simp [PolarizationPair.ext_iff, tauOp_def, sigmaOp_def, thirdLabel_apply]

/-- Literal Appendix C eq. (C.2) (`main.tex:2375-2379`) writes the skew-symmetric $K$-matrix
`!![0, 2; -2, 0]`, which is not symmetric. -/
theorem bosonicDWKMatrix_not_isSymm : ¬ bosonicDWKMatrix.IsSymm := by
  intro h
  have h01 := h.apply 0 1
  revert h01
  decide

end SourceDiscrepancies

end Papers.arxiv_2411_09674
